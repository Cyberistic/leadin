import LeadinTrusted.Semantics
import TinyQueryVerified.Stage22ParquetPlainCaptured

open LeadinTrusted
open TinyQueryVerified.Stage22ParquetPlainCaptured

namespace TinyQueryVerified.Stage22ParquetPlainSpec

/-- Exact Boolean specification of `chunk_has_nulls`. -/
def chunkHasNullsSpec (leaf : Leaf) (meta_ : Column_Meta) : Bool :=
  leaf.optional && !(meta_.has_stats && meta_.stats.has_null_count && meta_.stats.null_count == (0 : I64))

/-- Exact row count specification of `vector_rows`. -/
def vectorRowsSpec (v : Vector) : Nat :=
  match v.kind with
  | .INT    => v.ints.size
  | .FLOAT  => v.floats.size
  | .BOOL   => v.bools.size
  | .STRING => v.strs.size
  | .NULL   => v.valid.size

/-- Exact logical-over-physical vector kind mapping of `vector_kind`. -/
def vectorKindSpec (leaf : Leaf) : eval_Kind :=
  if leaf.converted == (5 : I32) then .FLOAT
  else if leaf.converted == (6 : I32) then .INT
  else if leaf.converted == (9 : I32) || leaf.converted == (10 : I32) then .STRING
  else
    match leaf.typ with
    | .BOOLEAN => .BOOL
    | .INT32 | .INT64 => .INT
    | .FLOAT | .DOUBLE => .FLOAT
    | .BYTE_ARRAY | .INT96 | .FIXED_LEN_BYTE_ARRAY => .STRING

/-- Exact supported Parquet compression codec predicate (`UNCOMPRESSED=0, SNAPPY=1, GZIP=2, ZSTD=6`). -/
def supportedCodecSpec (codec : I32) : Bool :=
  codec == (0 : I32) || codec == (1 : I32) || codec == (2 : I32) || codec == (6 : I32)

/-- Exact V1/V2 data-page header extraction spec for `data_page_info`. -/
def dataPageInfoSpec (ph : Page_Header) : I64 × I32 × Bool :=
  if ph.typ == (0 : I32) then
    (i32ToI64 ph.data.num_values, ph.data.encoding, true)
  else if ph.typ == (3 : I32) then
    (i32ToI64 ph.data_v2.num_values, ph.data_v2.encoding, true)
  else
    ((0 : I64), (0 : I32), false)

/-- Exact unbounded-integer chunk start offset for `chunk_span`. -/
def chunkSpanStart (meta_ : Column_Meta) : Int :=
  if 0 < meta_.dictionary_page_offset.toInt &&
      meta_.dictionary_page_offset.toInt < meta_.data_page_offset.toInt then
    meta_.dictionary_page_offset.toInt
  else
    meta_.data_page_offset.toInt

/-- Exact unbounded-integer specification of `chunk_span` (free of signed `start + n` wraparound). -/
def chunkSpanSpec (meta_ : Column_Meta) (fileSize : Int) : Int × Int × Bool :=
  let start := chunkSpanStart meta_
  let n := meta_.total_compressed.toInt
  if 0 ≤ start && 0 < n && start ≤ fileSize && n ≤ fileSize - start then
    (start, start + n, true)
  else
    (0, 0, false)

/-- Exact Parquet PLAIN little-endian 32-bit unsigned integer decoding at byte offset `off`. -/
def leU32At (b : OdinSlice U8) (off : Nat) (h : off + 4 ≤ b.size) : U32 :=
  UInt32.ofNat (
    (b[off]'(by omega)).toNat +
    (b[off + 1]'(by omega)).toNat * 256 +
    (b[off + 2]'(by omega)).toNat * 65536 +
    (b[off + 3]'(by omega)).toNat * 16777216)

/-- Exact Parquet PLAIN little-endian 64-bit unsigned integer decoding at byte offset `off`. -/
def leU64At (b : OdinSlice U8) (off : Nat) (h : off + 8 ≤ b.size) : U64 :=
  UInt64.ofNat (
    (b[off]'(by omega)).toNat +
    (b[off + 1]'(by omega)).toNat * 256 +
    (b[off + 2]'(by omega)).toNat * 65536 +
    (b[off + 3]'(by omega)).toNat * 16777216 +
    (b[off + 4]'(by omega)).toNat * 4294967296 +
    (b[off + 5]'(by omega)).toNat * 1099511627776 +
    (b[off + 6]'(by omega)).toNat * 281474976710656 +
    (b[off + 7]'(by omega)).toNat * 72057594037927936)

/-- Exact big-endian unsigned integer value of a byte list. -/
def beUnsignedNat : List U8 → Nat
  | [] => 0
  | bytes => bytes.foldl (fun acc byte => acc * 256 + byte.toNat) 0

/-- Exact big-endian two's-complement signed integer value of a non-empty byte list
    (Parquet `DECIMAL` on `BYTE_ARRAY` / `FIXED_LEN_BYTE_ARRAY`). -/
def beSignedInt (bytes : List U8) : Int :=
  match bytes with
  | [] => 0
  | b0 :: _ =>
    let u : Int := (beUnsignedNat bytes : Int)
    if (b0 &&& (0x80 : U8)) != (0 : U8) then
      u - ((2 ^ (8 * bytes.length) : Nat) : Int)
    else
      u

/-- Exact recursive specification of Parquet PLAIN `BYTE_ARRAY` length-prefixed string scanning:
    reads `count` `[u32le len][len bytes]` records starting at `pos`, returning `some endPos`
    on success or `none` on truncation. -/
def scanPlainStrsSpec (page : OdinSlice U8) (pos : Nat) : Nat → Option Nat
  | 0 => some pos
  | count + 1 =>
    if h4 : pos + 4 ≤ page.size then
      let slen := (leU32At page pos h4).toNat
      if pos + 4 + slen ≤ page.size then
        scanPlainStrsSpec page (pos + 4 + slen) count
      else
        none
    else
      none

/-- Exact unbounded-integer specification of `safe_pack_groups` (total over all `I64` inputs). -/
def safePackGroupsSpec (dataLen pos bw groups remVals : Int) : Int :=
  if bw ≤ 0 || groups ≤ 0 || remVals < 8 || pos < 0 || dataLen < pos || dataLen - pos < 8 then
    0
  else
    min (min groups ((dataLen - pos - 8).tdiv bw + 1)) (remVals.tdiv 8)

/-- Sortedness predicate for `sel[lo ..< sel.size]` (non-decreasing). -/
def IsSortedFrom (sel : OdinSlice I32) (lo : Nat) : Prop :=
  ∀ (i j : Nat), lo ≤ i → (hij : i ≤ j) → ∀ (hj : j < sel.size),
    (sel[i]'(Nat.lt_of_le_of_lt hij hj)).toInt ≤ (sel[j]'hj).toInt

/-- Lower-bound postcondition for `sel_upper_bound`:
    `idx ∈ [lo, sel.size]`, every element in `[lo, idx)` is `< limit`,
    and every element in `[idx, sel.size)` is `≥ limit`. -/
def IsLowerBound (sel : OdinSlice I32) (lo : Nat) (limit : Int) (idx : Nat) : Prop :=
  lo ≤ idx ∧ idx ≤ sel.size ∧
  (∀ i : Nat, lo ≤ i → i < idx → ∀ (hi : i < sel.size), (sel[i]'hi).toInt < limit) ∧
  (∀ i : Nat, idx ≤ i → ∀ (hi : i < sel.size), limit ≤ (sel[i]'hi).toInt)

/-- Pure specification of Snappy varint header skipping (at most 10 bytes). -/
def snappySkipVarintAux (src : OdinSlice U8) (p : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : p < src.size then
      if (src[p]'h &&& (0x80 : U8)) == (0 : U8) then some (p + 1)
      else if p + 1 ≥ 10 then none
      else snappySkipVarintAux src (p + 1) rem
    else
      some p

/-- Exact little-endian `extra`-byte (`1 ≤ extra ≤ 4`) unsigned integer assembly for Snappy literals. -/
def snappyExtraLenAux (src : OdinSlice U8) (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let prev := snappyExtraLenAux src p k
    let b := if h : p + k < src.size then (src[p + k]'h).toNat else 0
    prev + b * 2 ^ (8 * k)

/-- Exact pure specification of `snappy_peek_u32`: returns `some v` iff `src` starts with a
    valid ≤10-byte varint followed by a literal tag (`tag & 3 = 0`) of length `≥ 4` with at
    least 4 payload bytes present, where `v` is the little-endian `u32` at the start of the literal. -/
def snappyPeekU32Spec (src : OdinSlice U8) : Option U32 :=
  match snappySkipVarintAux src 0 10 with
  | none => none
  | some p0 =>
    if htag : p0 < src.size then
      let tag := src[p0]'htag
      let p1 := p0 + 1
      if (tag &&& (3 : U8)) != (0 : U8) then none
      else
        let code := (tag >>> (2 : U8)).toNat
        if code < 60 then
          let litLen := code + 1
          if h4 : litLen ≥ 4 ∧ p1 + 4 ≤ src.size then
            some (leU32At src p1 h4.2)
          else none
        else
          let extra := code - 59
          if p1 + extra > src.size then none
          else
            let litLen := snappyExtraLenAux src p1 extra + 1
            let p2 := p1 + extra
            if h4 : litLen ≥ 4 ∧ p2 + 4 ≤ src.size then
              some (leU32At src p2 h4.2)
            else none
    else none

/-- Lift `scanPlainStrsSpec` into the `Result (I64 × OdinBool)` return convention of `scan_plain_strs`. -/
def scanPlainStrsResult (page : OdinSlice U8) (pos count : Nat) : Result (I64 × OdinBool) :=
  match scanPlainStrsSpec page pos count with
  | some endPos => .ok (Int64.ofInt endPos, true)
  | none        => .ok ((0 : I64), false)

/-- Lift `snappyPeekU32Spec` into the `Result (U32 × OdinBool)` return convention of `snappy_peek_u32`. -/
def snappyPeekU32Result (src : OdinSlice U8) : Result (U32 × OdinBool) :=
  match snappyPeekU32Spec src with
  | some v => .ok (v, true)
  | none   => .ok ((0 : U32), false)

end TinyQueryVerified.Stage22ParquetPlainSpec
