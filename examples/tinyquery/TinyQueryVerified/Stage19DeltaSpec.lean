import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import TinyQueryVerified.Stage19DeltaCaptured

namespace TinyQueryVerified.Stage19DeltaSpec

open LeadinTrusted

-- ============================================================
-- Heap state & framing contracts for `decode_delta_binary_packed_raw`
-- ============================================================

/-- The output `[]i64` slice `(out.1, out.2)` points to a valid live block in `h`
with enough backing bytes for `out.2` little-endian `i64` elements and no
64-bit byte-offset overflow. -/
def outSliceReady (h : SepHeap) (out : Ptr × I64) : Prop :=
  0 ≤ out.2.toInt ∧
  0 ≤ out.1.offset.toInt ∧
  out.1.offset.toInt + out.2.toInt * 8 ≤ i64MaxInt ∧
  ∃ blk, h out.1.alloc = some blk ∧
    out.1.offset.toInt + out.2.toInt * 8 ≤ (blk.size : Int)

/-- Disjoint separation-heap precondition for `decode_delta_binary_packed_raw`:
`pos` holds `posVal`, `out` is a live `[]i64` backing slice, `stackBase` is free
for the `[1024]u8` bitwidth scratch array, and the three allocations are
pairwise disjoint. -/
def deltaHeapInv (h : SepHeap) (stackBase : AllocId) (pos : Ptr)
    (out : Ptr × I64) (posVal : I64) : Prop :=
  readI64LE h pos = .ok posVal ∧
  outSliceReady h out ∧
  pos.alloc ≠ out.1.alloc ∧
  pos.alloc ≠ stackBase ∧
  out.1.alloc ≠ stackBase ∧
  h stackBase = none

-- ============================================================
-- Pure reference LEB128 varint & ZigZag codec
-- ============================================================

/-- Encode `v : U64` as canonical unsigned LEB128 bytes (1..10 bytes). -/
def encodeUvarintAux : Nat → U64 → List U8
  | 0, _ => []
  | fuel + 1, v =>
    let lo : U8 := u64ToU8 (v &&& (0x7F : U64))
    let rest : U64 := v >>> (7 : U64)
    if rest == (0 : U64) then [lo]
    else (lo ||| (0x80 : U8)) :: encodeUvarintAux fuel rest

def encodeUvarint (v : U64) : Array U8 :=
  (encodeUvarintAux 10 v).toArray

/-- Reference unsigned LEB128 decoder matching Parquet/TinyQuery `uvarint`
(up to 10 bytes, `shift = i * 7 ≤ 63`). Returns `(value, nextPos)`. -/
def decodeUvarintAux (data : OdinSlice U8) (pos : Nat) : Nat → U64 → Option (U64 × Nat)
  | k, acc =>
    if hk : k < 10 then
      if hp : pos + k < data.size then
        let b := data[pos + k]'hp
        let acc' := acc ||| (u8ToU64 (b &&& (127 : U8)) <<< UInt64.ofNat (k * 7))
        if b < (128 : U8) then some (acc', pos + k + 1)
        else decodeUvarintAux data pos (k + 1) acc'
      else none
    else none
termination_by k => 10 - k

def decodeUvarintAt (data : OdinSlice U8) (pos : Nat) : Option (U64 × Nat) :=
  decodeUvarintAux data pos 0 (0 : U64)

/-- Canonical 64-bit ZigZag encoding: `(n << 1) ^ (n >> 63)`. -/
def zigzagEncode (n : I64) : U64 :=
  (i64ToU64 n <<< (1 : U64)) ^^^ (i64ToU64 (n >>> (63 : I64)))

/-- Canonical 64-bit ZigZag decoding: `i64(u >> 1) ^ -i64(u & 1)`. -/
def zigzagDecode (u : U64) : I64 :=
  u64ToI64 (u >>> (1 : U64)) ^^^ (-(u64ToI64 (u &&& (1 : U64))))

def encodeZigzag (n : I64) : Array U8 :=
  encodeUvarint (zigzagEncode n)

def decodeZigzagAt (data : OdinSlice U8) (pos : Nat) : Option (I64 × Nat) :=
  match decodeUvarintAt data pos with
  | none => none
  | some (u, pos') => some (zigzagDecode u, pos')

-- ============================================================
-- Pure reference LSB-first bit-packing / bit-unpacking
-- ============================================================

def byteOrZero (data : OdinSlice U8) (idx : Nat) : U8 :=
  if h : idx < data.size then data[idx]'h else (0 : U8)

def sliceBitAt (data : OdinSlice U8) (bitIdx : Nat) : Bool :=
  Nat.testBit (byteOrZero data (bitIdx / 8)).toNat (bitIdx % 8)

def readBitsRefAux (data : OdinSlice U8) (bitPos : Nat) : Nat → U64
  | 0 => (0 : U64)
  | j + 1 =>
    let rest := readBitsRefAux data bitPos j
    if sliceBitAt data (bitPos + j) then rest ||| ((1 : U64) <<< UInt64.ofNat j)
    else rest

/-- Reference LSB-first unsigned bit-field reader (width ∈ `0..64`). -/
def readBitsRef (data : OdinSlice U8) (bitPos width : Nat) : U64 :=
  readBitsRefAux data bitPos width

/-- Zero-padded byte value at index `idx` of `data`. -/
def byteNat (data : OdinSlice U8) (idx : Nat) : Nat :=
  if h : idx < data.size then (data[idx]'h).toNat else 0

/-- Little-endian unsigned value of `k` zero-padded bytes starting at `n`. -/
def lePartial (data : OdinSlice U8) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => lePartial data n k + byteNat data (n + k) * 256 ^ k

/-- Single byte `byteIdx` of an LSB-first bit-packed miniblock of `deltas` at
bit-width `width`. Padding slots beyond `deltas.size` are zero. -/
def packByteBitsAux (deltas : Array U64) (width byteIdx : Nat) : Nat → U8
  | 0 => (0 : U8)
  | b + 1 =>
    let prev := packByteBitsAux deltas width byteIdx b
    let absBit := 8 * byteIdx + b
    let bitSet :=
      if width = 0 then false
      else
        let k := absBit / width
        let j := absBit % width
        if hk : k < deltas.size then Nat.testBit (deltas[k]'hk).toNat j else false
    if bitSet then prev ||| ((1 : U8) <<< UInt8.ofNat b) else prev

def packMiniblockByte (deltas : Array U64) (width byteIdx : Nat) : U8 :=
  packByteBitsAux deltas width byteIdx 8

/-- Reference LSB-first Parquet miniblock bit-packer: emits `(valsPerMini * width) / 8`
bytes containing `deltas` packed at `width` bits per entry, zero-padded to `valsPerMini`. -/
def packMiniblockBits (deltas : Array U64) (valsPerMini width : Nat) : Array U8 :=
  Array.ofFn (n := (valsPerMini * width) / 8) fun i => packMiniblockByte deltas width i.val

-- ============================================================
-- Pure reference Parquet DELTA_BINARY_PACKED decoder
-- ============================================================

/-- Sign-extend low 32 bits of an `I64` when `isI32 = true`. -/
def normalizeVal (isI32 : Bool) (v : I64) : I64 :=
  if isI32 then i32ToI64 (i64ToI32 v) else v

/-- Step one delta accumulation (wrapping 32-bit + sign-ext if `isI32`, wrapping 64-bit otherwise). -/
def stepDelta (isI32 : Bool) (cur minDelta : I64) (rawBits : U64) : I64 :=
  if isI32 then
    let c32 := i64ToU32 cur + (i64ToU32 minDelta + u64ToU32 rawBits)
    i32ToI64 (u32ToI32 c32)
  else
    let c64 := i64ToU64 cur + (i64ToU64 minDelta + rawBits)
    u64ToI64 c64

/-- Unpack `take` deltas from `mini` at bit-width `w`, appending decoded values to `acc`. -/
def decodeMiniAux (isI32 : Bool) (minDelta : I64) (mini : OdinSlice U8) (w take : Nat) :
    Nat → I64 → Array I64 → I64 × Array I64
  | k, cur, acc =>
    if k < take then
      let cur' := stepDelta isI32 cur minDelta (readBitsRef mini (k * w) w)
      decodeMiniAux isI32 minDelta mini w take (k + 1) cur' (acc.push cur')
    else (cur, acc)
termination_by k => take - k

/-- Decode the miniblocks of one block given its validated bitwidths array `bws`. -/
def decodeBlockMinis (data : OdinSlice U8) (isI32 : Bool) (want valsPerMini miniCount : Nat)
    (minDelta : I64) (bws : Array U8) :
    Nat → Nat → I64 → Array I64 → Option (Nat × I64 × Array I64)
  | m, pos, cur, acc =>
    if m < miniCount then
      if acc.size ≥ want then some (pos, cur, acc)
      else
        let w := (if hbw : m < bws.size then (bws[m]'hbw).toNat else 0)
        let miniBytes := (valsPerMini * w) / 8
        if pos + miniBytes > data.size then none
        else
          let mini := data.extract pos (pos + miniBytes)
          let take := min valsPerMini (want - acc.size)
          let (cur', acc') := decodeMiniAux isI32 minDelta mini w take 0 cur acc
          decodeBlockMinis data isI32 want valsPerMini miniCount minDelta bws
            (m + 1) (pos + miniBytes) cur' acc'
    else some (pos, cur, acc)
termination_by m => miniCount - m

/-- Read `miniCount` bitwidth bytes from `data` at `pos`, rejecting any byte `> maxBw`. -/
def readBitWidthsAux (data : OdinSlice U8) (pos miniCount maxBw : Nat) :
    Nat → Array U8 → Option (Array U8)
  | m, acc =>
    if m < miniCount then
      if hp : pos + m < data.size then
        let bw := data[pos + m]'hp
        if bw.toNat > maxBw then none
        else readBitWidthsAux data pos miniCount maxBw (m + 1) (acc.push bw)
      else none
    else some acc
termination_by m => miniCount - m

/-- Decode blocks until `acc.size ≥ want` (bounded structurally by `rem` blocks). -/
def decodeBlocksAux (data : OdinSlice U8) (isI32 : Bool) (want valsPerMini miniCount : Nat) :
    Nat → Nat → I64 → Array I64 → Option (Array I64 × Nat)
  | 0, pos, _, acc =>
    if acc.size ≥ want then some (acc, pos) else none
  | rem + 1, pos, cur, acc =>
    if acc.size ≥ want then some (acc, pos)
    else
      match decodeZigzagAt data pos with
      | none => none
      | some (minDelta, pos1) =>
        if pos1 + miniCount > data.size then none
        else
          let maxBw := if isI32 then 32 else 64
          match readBitWidthsAux data pos1 miniCount maxBw 0 #[] with
          | none => none
          | some bws =>
            let pos2 := pos1 + miniCount
            match decodeBlockMinis data isI32 want valsPerMini miniCount minDelta bws 0 pos2 cur acc with
            | none => none
            | some (pos3, cur', acc') =>
              decodeBlocksAux data isI32 want valsPerMini miniCount rem pos3 cur' acc'

/-- Header safety predicate: excludes the two signed-overflow domains where
unmodified TinyQuery `encodings.odin` exhibits UB/corruption (`block_size_u ≥ 2^63`
and `(vals_per_mini * maxBw) > i64MaxInt` / `data.size + mini_bytes > i64MaxInt`). -/
def safeHeaderRange (data : OdinSlice U8) (pos0 : Nat) (isI32 : Bool) : Prop :=
  match decodeUvarintAt data pos0 with
  | none => True
  | some (bsU, p1) =>
    match decodeUvarintAt data p1 with
    | none => True
    | some (mcU, _) =>
      bsU.toNat ≤ i64MaxInt.toNat ∧
      (mcU.toNat > 0 →
        let vpm := bsU.toNat / mcU.toNat
        let maxBw := if isI32 then 32 else 64
        vpm * maxBw ≤ i64MaxInt.toNat ∧
        data.size + (vpm * maxBw) / 8 + 1024 ≤ i64MaxInt.toNat)

/-- Reference Parquet `DELTA_BINARY_PACKED` decoder.
Returns `some (decodedValues, endPos)` iff the stream at `pos0` is valid. -/
def decodeDeltaRef (data : OdinSlice U8) (pos0 want : Nat) (isI32 : Bool) :
    Option (Array I64 × Nat) :=
  match decodeUvarintAt data pos0 with
  | none => none
  | some (bsU, p1) =>
    match decodeUvarintAt data p1 with
    | none => none
    | some (mcU, p2) =>
      match decodeUvarintAt data p2 with
      | none => none
      | some (totU, p3) =>
        match decodeZigzagAt data p3 with
        | none => none
        | some (firstVal, p4) =>
          if bsU == 0 || mcU == 0 || mcU > 1024 then none
          else
            let bs := bsU.toNat
            let mc := mcU.toNat
            if bs % mc ≠ 0 || (u64ToI64 totU).toInt ≠ (want : Int) then none
            else
              let vpm := bs / mc
              if vpm == 0 || vpm % 8 ≠ 0 then none
              else if want == 0 then some (#[], p4)
              else
                let cur0 := normalizeVal isI32 firstVal
                decodeBlocksAux data isI32 want vpm mc want p4 cur0 #[cur0]

-- ============================================================
-- Pure reference Parquet DELTA_BINARY_PACKED encoder
-- ============================================================

/-- Minimal bit-width `w ∈ 0..64` such that `v.toNat < 2^w`. -/
def bitWidthU64Aux (v : U64) : Nat → Nat
  | 0 => 0
  | w + 1 =>
    if (v >>> UInt64.ofNat w) != (0 : U64) then w + 1
    else bitWidthU64Aux v w

def bitWidthU64 (v : U64) : Nat :=
  bitWidthU64Aux v 64

/-- Signed delta between consecutive values for selecting a block's `min_delta`. -/
def rawDeltaI64 (isI32 : Bool) (prev cur : I64) : I64 :=
  if isI32 then i32ToI64 (u32ToI32 (i64ToU32 cur - i64ToU32 prev))
  else u64ToI64 (i64ToU64 cur - i64ToU64 prev)

/-- Adjusted non-negative delta modulo `2^32` (for `isI32`) or `2^64` (for `i64`):
always satisfies `stepDelta isI32 prev minDelta (adjDelta isI32 minDelta prev cur) = normalizeVal isI32 cur`. -/
def adjDelta (isI32 : Bool) (minDelta prev cur : I64) : U64 :=
  if isI32 then u32ToU64 ((i64ToU32 cur - i64ToU32 prev) - i64ToU32 minDelta)
  else (i64ToU64 cur - i64ToU64 prev) - i64ToU64 minDelta

/-- Choose `min_delta` for a block (minimum signed delta across the block's values). -/
def blockMinDeltaAux (isI32 : Bool) (vals : Array I64) (stop : Nat) :
    Nat → I64 → I64 → I64
  | i, prev, best =>
    if hi : i < stop ∧ i < vals.size then
      let v := vals[i]'hi.2
      let d := rawDeltaI64 isI32 prev v
      let best' := if d < best then d else best
      blockMinDeltaAux isI32 vals stop (i + 1) v best'
    else best
termination_by i => stop - i

def blockMinDelta (isI32 : Bool) (vals : Array I64) (start stop : Nat) (prev : I64) : I64 :=
  if h : start < stop ∧ start < vals.size then
    let v0 := vals[start]'h.2
    blockMinDeltaAux isI32 vals stop (start + 1) v0 (rawDeltaI64 isI32 prev v0)
  else (0 : I64)

/-- Build adjusted deltas and max bitwidth for one miniblock `[start .. start + take)`. -/
def collectMiniDeltasAux (isI32 : Bool) (minDelta : I64) (vals : Array I64) (stop : Nat) :
    Nat → I64 → Array U64 → Nat → I64 × Array U64 × Nat
  | i, prev, acc, maxW =>
    if hi : i < stop ∧ i < vals.size then
      let v := vals[i]'hi.2
      let adj := adjDelta isI32 minDelta prev v
      let w := max maxW (bitWidthU64 adj)
      collectMiniDeltasAux isI32 minDelta vals stop (i + 1) v (acc.push adj) w
    else (prev, acc, maxW)
termination_by i => stop - i

/-- Encode all miniblocks of one block: returns `(bws, payloadBytes, nextIdx, nextPrev)`. -/
def encodeBlockMinisAux (isI32 : Bool) (minDelta : I64) (vals : Array I64)
    (valsPerMini miniCount : Nat) :
    Nat → Nat → I64 → Array U8 → Array U8 → Array U8 × Array U8 × Nat × I64
  | m, idx, prev, bws, payload =>
    if m < miniCount then
      if idx ≥ vals.size then
        encodeBlockMinisAux isI32 minDelta vals valsPerMini miniCount
          (m + 1) idx prev (bws.push (0 : U8)) payload
      else
        let stop := min (idx + valsPerMini) vals.size
        let (prev', deltas, w) := collectMiniDeltasAux isI32 minDelta vals stop idx prev #[] 0
        let packed := packMiniblockBits deltas valsPerMini w
        encodeBlockMinisAux isI32 minDelta vals valsPerMini miniCount
          (m + 1) stop prev' (bws.push (UInt8.ofNat w)) (payload ++ packed)
    else (bws, payload, idx, prev)
termination_by m => miniCount - m

/-- Encode all blocks of `vals[1..]` starting at index `idx = 1`. -/
def encodeBlocksAux (isI32 : Bool) (vals : Array I64) (blockSize valsPerMini miniCount : Nat) :
    Nat → Nat → I64 → Array U8 → Array U8
  | 0, _, _, out => out
  | rem + 1, idx, prev, out =>
    if idx ≥ vals.size then out
    else
      let stop := min (idx + blockSize) vals.size
      let md := blockMinDelta isI32 vals idx stop prev
      let (bws, payload, idx', prev') :=
        encodeBlockMinisAux isI32 md vals valsPerMini miniCount 0 idx prev #[] #[]
      let out' := out ++ encodeZigzag md ++ bws ++ payload
      encodeBlocksAux isI32 vals blockSize valsPerMini miniCount rem idx' prev' out'

/-- Valid encoder geometry parameters. -/
def validDeltaParams (blockSize miniCount : Nat) : Prop :=
  0 < blockSize ∧
  0 < miniCount ∧
  miniCount ≤ 1024 ∧
  blockSize % miniCount = 0 ∧
  0 < blockSize / miniCount ∧
  (blockSize / miniCount) % 8 = 0 ∧
  blockSize ≤ i64MaxInt.toNat ∧
  (blockSize / miniCount) * 64 ≤ i64MaxInt.toNat

/-- Reference Parquet `DELTA_BINARY_PACKED` encoder. -/
def encodeDeltaRef (blockSize miniCount : Nat) (isI32 : Bool) (vals : Array I64) :
    OdinSlice U8 :=
  let firstVal : I64 := if h : 0 < vals.size then vals[0]'h else (0 : I64)
  let header :=
    encodeUvarint (UInt64.ofNat blockSize) ++
    encodeUvarint (UInt64.ofNat miniCount) ++
    encodeUvarint (UInt64.ofNat vals.size) ++
    encodeZigzag firstVal
  if 0 < vals.size then
    let vpm := blockSize / miniCount
    encodeBlocksAux isI32 vals blockSize vpm miniCount vals.size 1 (normalizeVal isI32 firstVal) header
  else header

-- ============================================================
-- Concrete counterexample & wraparound vectors for unmodified `encodings.odin`
-- ============================================================

/-- Bug 1a: `block_size_u = 2^64 - 8` (`int(block_size_u) = -8`), `mini_count = 1`,
`total = 2`, `first_val = 0`, `min_delta = 0`, `bw = 1`.
Passes all header checks, computes `mini_bytes = -1`, and crashes with
`.ub "slice low > high"` at `encodings.odin:77`. -/
def bugNegBlockSizeSubsliceInput : OdinSlice U8 :=
  #[248, 255, 255, 255, 255, 255, 255, 255, 255, 1, 1, 2, 0, 0, 1]

/-- Bug 1b (SILENT UNINITIALIZED-OUTPUT BYPASS):
`block_size_u = 0xC000000000000000` (`int(block_size_u) = -2^62`, divisible by 8),
`mini_count = 1`, `total = 2`, `first_val = 42` (zigzag `84`), followed by three empty
blocks (`min_delta = 0, bw = 0`).
Because `take = min(vals_per_mini, want - emitted)` is negative in all three blocks,
the inner write loop executes 0 times while `emitted` underflows and wraps mod `2^64`:
`1 → 1 - 2^62 → 1 - 2^63 → 2 (= want)`. The decoder returns `true` while leaving
`out[1]` completely untouched (stale/uninitialized memory)! -/
def bugNegBlockSizeWrapInput : OdinSlice U8 :=
  #[128, 128, 128, 128, 128, 128, 128, 128, 192, 1, 1, 2, 84, 0, 0, 0, 0, 0, 0]

/-- Bug 2a (MEMORY SAFETY / `#no_bounds_check` OOB READ):
Positive `block_size_u = 0x7bdef7bdef7bdef8` (`vals_per_mini = 8925843906633654008 > 0`,
divisible by 8), `mini_count = 1`, `total = 3`, `first_val = 0`, `min_delta = 0`, `bw = 62`,
followed by only 2 payload bytes `[0, 0]`.
Signed 64-bit multiplication `(vals_per_mini * 62)` wraps to `+16`, so `mini_bytes = 2`
passes `pos^ + mini_bytes > len(data)`! Then at `k = 1`, `read_bits_u64(mini, 62, 62)`
executes `mini[15]` on the 2-byte slice inside `#no_bounds_check` (`encodings.odin:40,85`),
triggering `.ub "slice index out of bounds"`! -/
def bugMulOverflowOobReadInput : OdinSlice U8 :=
  #[248, 189, 239, 251, 222, 247, 189, 239, 123, 1, 3, 0, 0, 62, 0, 0]

/-- Bug 2b (SILENT CORRUPTION):
Positive `block_size_u = 2^61`, `mini_count = 1`, `total = 3`, `first_val = 42`,
`min_delta = 10`, `bw = 64`, with ZERO payload bytes after `bw`!
`(2^61 * 64)` wraps mod `2^64` to `0`, so `mini_bytes = 0` passes bounds check,
returning `true` and silently fabricating `[42, 52, 62]` from an empty miniblock! -/
def bugMulOverflowSilentCorruptInput : OdinSlice U8 :=
  #[128, 128, 128, 128, 128, 128, 128, 128, 32, 1, 3, 84, 20, 64]

/-- Concrete stream demonstrating `is_i32` 32-bit wraparound vs 64-bit exact accumulation:
`block_size = 8`, `mini_count = 1`, `total = 2`, `first_val = 2147483647` (`INT32_MAX`,
zigzag `4294967294`), `min_delta = 1` (zigzag `2`), `bw = 0`.
Decodes to `[2147483647, -2147483648]` when `is_i32 = true`, and
`[2147483647, 2147483648]` when `is_i32 = false`. -/
def i32WraparoundStream : OdinSlice U8 :=
  #[8, 1, 2, 254, 255, 255, 255, 15, 2, 0]

end TinyQueryVerified.Stage19DeltaSpec
