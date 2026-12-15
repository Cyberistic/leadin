import LeadinTrusted.Semantics
import TinyQueryVerified.Stage19ZstdCaptured

namespace TinyQueryVerified.Stage19ZstdSpec

open LeadinTrusted
open TinyQueryVerified.Stage19ZstdCaptured

/-! ### Byte and bit-level helpers (RFC 8878 §3–§4) -/

/-- Byte at `idx` in `data`, or `0` when out of bounds. -/
def byteOrZero (data : OdinSlice U8) (idx : Nat) : U8 :=
  if h : idx < data.size then data[idx]'h else (0 : U8)

/-- Bit `bitIdx % 8` of byte `bitIdx / 8` (LSB-first within each byte), `false` out of bounds. -/
def sliceBitAt (data : OdinSlice U8) (bitIdx : Nat) : Bool :=
  Nat.testBit (byteOrZero data (bitIdx / 8)).toNat (bitIdx % 8)

/-- Little-endian 16-bit unsigned integer at byte offset `pos`. -/
def u16leSpec (data : OdinSlice U8) (pos : Nat) : U16 :=
  UInt16.ofNat ((byteOrZero data pos).toNat + (byteOrZero data (pos + 1)).toNat * 256)

/-- Little-endian 64-bit unsigned integer at byte offset `off`. -/
def u64leSpec (data : OdinSlice U8) (off : Nat) : U64 :=
  UInt64.ofNat (
    (byteOrZero data off).toNat +
    (byteOrZero data (off + 1)).toNat * 256 +
    (byteOrZero data (off + 2)).toNat * 65536 +
    (byteOrZero data (off + 3)).toNat * 16777216 +
    (byteOrZero data (off + 4)).toNat * 4294967296 +
    (byteOrZero data (off + 5)).toNat * 1099511627776 +
    (byteOrZero data (off + 6)).toNat * 281474976710656 +
    (byteOrZero data (off + 7)).toNat * 72057594037927936)

/-- Exact floor(log2(v)) for nonzero `U8`, computed as `7 - u8Clz v`. -/
def highestBit8 (v : U8) : Nat :=
  7 - (u8Clz v).toNat

/-- Value of `n` bits read MSB-first downward from bit position `bitPos - 1` down to `bitPos - n`. -/
def revBitsVal (data : OdinSlice U8) (bitPos : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let b := if sliceBitAt data (bitPos - 1 - n) then 1 else 0
    revBitsVal data bitPos n * 2 + b

/-- RFC 8878 reverse bit-reader buffer invariant:
    the top `avail` bits of `r.buf` (MSB `63` downward) match `r.data` from `r.bit_pos - 1`
    downward, and all lower bits below `64 - avail` are zero. -/
def revBufValid (r : Rev_Bits) : Prop :=
  0 ≤ r.avail.toInt ∧
  r.avail.toInt ≤ 64 ∧
  r.avail.toInt ≤ r.bit_pos.toInt ∧
  (∀ j : Nat, j < r.avail.toInt.toNat →
    Nat.testBit r.buf.toNat (63 - j) = sliceBitAt r.data (r.bit_pos.toInt.toNat - 1 - j)) ∧
  (∀ j : Nat, r.avail.toInt.toNat ≤ j → j < 64 →
    Nat.testBit r.buf.toNat (63 - j) = false)

/-! ### RFC 8878 FSE Table Well-Formedness and Predefined Distributions -/

/-- An FSE table with accuracy log `log` is well-formed (for max symbol `maxSym`) when:
    - `0 ≤ log ≤ 9` and `tbl.log = log`,
    - every state `i < 2^log` has `sym ≤ maxSym`, `num_bits ≤ log`, and every reachable next
      state `baseline + bits` (for `bits < 2^num_bits`) lies strictly inside `[0, 2^log)`. -/
def fseTableValid (tbl : FSE_Table) (log : Nat) (maxSym : Nat) : Prop :=
  log ≤ 9 ∧
  tbl.log.toInt = ↑log ∧
  ∀ i : Nat, i < 2 ^ log →
    ∃ hi : i < 512,
      let e := tbl.entries[i]'hi
      e.sym.toNat ≤ maxSym ∧
      e.num_bits.toNat ≤ log ∧
      e.baseline.toNat + 2 ^ e.num_bits.toNat ≤ 2 ^ log

/-- Number of entries in `tbl.entries[0 ..< size]` tagged with symbol `sym`. -/
def fseCountSymAux (tbl : FSE_Table) (sym : U8) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let hit := if h : k < 512 then (if (tbl.entries[k]'h).sym == sym then 1 else 0) else 0
    fseCountSymAux tbl sym k + hit

/-- RFC 8878 §3.1.1.3.2.2 predefined Literal Length default distribution (`log = 6`, 36 symbols). -/
def llDefaultNorm : OdinSlice I16 := #[
  4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1, 1, 1,
  -1, -1, -1, -1
]

/-- RFC 8878 §3.1.1.3.2.2 predefined Offset default distribution (`log = 5`, 29 symbols). -/
def ofDefaultNorm : OdinSlice I16 := #[
  1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1
]

/-- RFC 8878 §3.1.1.3.2.2 predefined Match Length default distribution (`log = 6`, 53 symbols). -/
def mlDefaultNorm : OdinSlice I16 := #[
  1, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1,
  -1, -1, -1, -1, -1
]

/-- Expected table-slot count for normalized probability `c` (`-1` occupies 1 slot, `c > 0` occupies `c`). -/
def normSlotCount (c : I16) : Nat :=
  if c == (-1 : I16) then 1
  else if c > (0 : I16) then c.toInt.toNat
  else 0

/-! ### RFC 8878 Huffman Weight-Sum (Kraft Equality) and Table Well-Formedness -/

/-- Exact weight sum $\sum_{i < k, w_i > 0} 2^{w_i - 1}$ over the first `k` elements of `weights`. -/
def weightSumAux (weights : OdinSlice U8) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let term :=
      if h : k < weights.size then
        let w := (weights[k]'h).toNat
        if w > 0 then 2 ^ (w - 1) else 0
      else 0
    weightSumAux weights k + term

/-- Total RFC 8878 weight sum $\sum_{w > 0} 2^{w - 1}$ for `weights`. -/
def weightSum (weights : OdinSlice U8) : Nat :=
  weightSumAux weights weights.size

/-- Count of symbols in `weights[0 ..< k]` with exact weight `target`. -/
def rankCountAux (weights : OdinSlice U8) (target : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let hit :=
      if h : k < weights.size then
        if (weights[k]'h).toNat == target then 1 else 0
      else 0
    rankCountAux weights target k + hit

/-- A Huffman decoding table is well-formed for `numExplicit` explicit weights when:
    - `h.ready = true`, `1 ≤ h.max_bits ≤ 11`,
    - every entry `idx < 2 ^ max_bits` has `1 ≤ num_bits ≤ max_bits` and `sym ≤ numExplicit`. -/
def huffTableValid (h : Huff_Table) (numExplicit : Nat) : Prop :=
  h.ready = true ∧
  1 ≤ h.max_bits.toInt ∧
  h.max_bits.toInt ≤ 11 ∧
  ∀ idx : Nat, idx < 2 ^ h.max_bits.toInt.toNat →
    ∃ hidx : idx < 2048,
      let e := h.entries[idx]'hidx
      1 ≤ e.num_bits.toNat ∧
      e.num_bits.toNat ≤ h.max_bits.toInt.toNat ∧
      e.sym.toNat ≤ numExplicit

/-! ### Concrete RFC 8878 Test Vectors -/

/-- RFC 8878 FSE table header vector: `log = 5` (size 32), two symbols with equal count `[16, 16]`.
    Bit stream (LSB-first):
    - 4 bits: `accuracy_log - 5 = 0` (`0000`)
    - `remaining = 33, threshold = 32, bit_count = 6, max_val = 30`:
      sym 0 has `prob = 16`, `count = 17 < 30` -> 5 bits `10001` (value 17).
      `remaining = 17, threshold = 16, bit_count = 5, max_val = 14`:
    - sym 1 has `prob = 16`, `count = 17 >= 16` -> raw `17 + 14 = 31` -> 5 bits `11111` (value 31).
      `remaining = 1`.
    Total 14 bits -> 2 bytes:
    byte 0 = `0b0001_0000` (`0x10`), byte 1 = `0b00_11111_1` (`0x3F`). -/
def fseHeaderUniform2Vec : OdinSlice U8 := #[0x10, 0x3F]

/-- RFC 8878 direct Huffman table vector (`hb = 130 = 128 + 3 - 1`):
    3 explicit weights `[2, 2, 2]` (packed high-nibble first: `0x22, 0x20`),
    weight_sum = `2 + 2 + 2 = 6`, `max_bits = 3`, `leftover = 2 = 2^1`, `last_w = 2`.
    Produces 4 symbols `{0, 1, 2, 3}`, each 2 bits long (2 slots each in the 8-entry table). -/
def huffDirect4SymVec : OdinSlice U8 := #[130, 0x22, 0x20]

/-- RFC 8878 direct Huffman table vector with invalid Kraft leftover (`hb = 130`):
    3 explicit weights `[2, 2, 1]` -> `weight_sum = 2 + 2 + 1 = 5`, `max_bits = 3`,
    `leftover = 3` (not a power of 2) -> must be rejected! -/
def huffDirectBadKraftVec : OdinSlice U8 := #[130, 0x22, 0x10]

/-- RFC 8878 FSE-compressed Huffman weight table vector (`hb = 4 < 128`):
    - 2-byte FSE header (`log = 5`, symbols `0` and `1` with probabilities `[16, 16]`): `[0x10, 0x3F]`.
    - Wait: we want Huffman weights `2` (for 3 explicit symbols `[2, 2, 2]` -> Kraft sum `6 + 2 = 8`).
    For an FSE table with `log = 5`, `norm = [0, 0, 32]` (only symbol `2`, probability `32`):
    - 4 bits: `log - 5 = 0` (`0000`)
    - sym 0: `prob = 0`, `count = 1 < 30` -> 5 bits `00001` (prev_zero = true)
    - repeat count for 1 zero (sym 1 = 0): 2 bits `01` (sym becomes 2)
    - sym 2: `prob = 32`, `count = 33 >= 32` -> raw `33 + 30 = 63` -> 6 bits `111111` (`remaining = 1`)
    Total header = `4 + 5 + 2 + 6 = 17` bits -> 3 bytes:
      bits 0..7:  `0000` + `0001` = `0x10`
      bits 8..15: `0` + `01` + `11111` = `0b11111_01_0 = 0xFA`
      bits 16..23: `1` (bit 16) = `0x01`
    Now in the reverse FSE bitstream (2 bytes, `log = 5`):
    All states have `sym = 2`, `num_bits = 5` (wait: `sym_next[2]` goes `32..63`, `highest_bit_u32(32..63) = 5`,
    so `nb = 5 - 5 = 0`!! Wait: if `nb = 0`, `r.bit_pos < 0` never triggers!).
    Instead use `norm = [0, 16, 16]` (symbols `1` and `2`, each prob `16`, `nb = 1` for all states!):
    - 4 bits: `0000` (`log = 5`)
    - sym 0: `prob = 0`, `count = 1 < 30` -> 5 bits `00001` (prev_zero = true)
    - repeat count `0` (0 extra zeros): 2 bits `00` (sym stays 1)
    - sym 1: `prob = 16`, `count = 17 < 30` -> 5 bits `10001` (`remaining = 17, threshold = 16, bit_count = 5, max_val = 14`)
    - sym 2: `prob = 16`, `count = 17 >= 16` -> raw `31` -> 5 bits `11111` (`remaining = 1`)
    Total header = `4 + 5 + 2 + 5 + 5 = 21` bits -> 3 bytes:
      bits 0..7:   `0000` (0..3), `1000` (4..7 of `00001` LSB-first: bit4=1,5=0,6=0,7=0) -> `0x10`
      bits 8..15:  bit8=0 (msb of sym0), bit9..10=`00` (rep=0), bit11..15=`10001` (sym1=17: b11=1,b12=0,b13=0,b14=0,b15=1) -> `0b10001_00_0 = 0x88`
      bits 16..20: `11111` (sym2=31) -> `0x1F`
    Now reverse FSE stream: `s1` (5 bits) + `s2` (5 bits) + 1 update bit (`0`) = 11 payload bits + 1 sentinel bit = 12 bits (2 bytes):
    Pick `s1 = 0` (sym 1), `s2 = 1` (let's pick states giving `[2, 2, 2]` or `[1, 2, 2]`? Wait: `[2, 2, 2]` has weight_sum 6 -> valid Kraft!).
    Let's pack 11 payload bits + sentinel at bit 11 (`0x08` in high byte):
    - `s1` = top 5 bits (bits 10..6)
    - `s2` = next 5 bits (bits 5..1)
    - 1 update bit (bit 0) -> after 1 update of `s1`, `r.bit_pos = 0 < 1 = e2.num_bits`, so loop emits `s1, s2, s1'` = 3 weights!
    We choose states `s1`, `s2`, `s1'` that all map to weight `2` (or `[1, 1, 2]` -> `weight_sum = 1 + 1 + 2 = 4`, `max_bits = 3`, `leftover = 4 = 2^2`, `last_w = 3`!).
    Even simpler: with `[1, 1]` (only 2 weights, 10 payload bits + sentinel = 11 bits, 0 update bits!):
    `s1` emits weight `w1`, then `r.bit_pos = 0 < 1 = e1.num_bits`, so it emits `s2`'s weight `w2` and breaks!
    If `w1 = 1, w2 = 1`: `weight_sum = 1 + 1 = 2`, `max_bits = 2`, `leftover = 2 = 2^1`, `last_w = 2` -> 3 symbols with weights `[1, 1, 2]` (`Kraft = 1/4 + 1/4 + 1/2 = 1`)!
    In `fse_build` with `log = 5`, `norm = [0, 16, 16]`:
    `step = 16 + 4 + 3 = 23`. First 16 slots visited (`pos = (k * 23) % 32` for `k = 0..15`) get `sym = 1`;
    in particular `k = 0 -> pos = 0` has `sym = 1`!
    So `s1 = 0` (5 bits `00000`), `s2 = 0` (5 bits `00000`), sentinel at bit 10 (`0x04` in byte 1):
    reverse stream = `#[0x00, 0x04]` (`bit_pos = 10`, `s1 = 0`, `s2 = 0`, emits weights `[1, 1]`, builds valid `max_bits = 2` Huffman table)!
    Full `huff_read_table` input: `hb = 5` (3-byte FSE header + 2-byte reverse stream), bytes = `#[5, 0x10, 0x88, 0x1F, 0x00, 0x04]`! -/
def huffFseCompressedVec : OdinSlice U8 := #[5, 0x10, 0x88, 0x1F, 0x00, 0x04]

end TinyQueryVerified.Stage19ZstdSpec
