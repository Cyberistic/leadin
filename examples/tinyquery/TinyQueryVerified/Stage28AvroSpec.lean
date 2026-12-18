import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28AvroCaptured

open LeadinTrusted
open TinyQueryVerified.Stage28AvroCaptured

namespace TinyQueryVerified.Stage28AvroSpec

def errUnexpectedEof : OdinString :=
  #[(97 : U8), (118 : U8), (114 : U8), (111 : U8), (58 : U8), (32 : U8),
    (117 : U8), (110 : U8), (101 : U8), (120 : U8), (112 : U8), (101 : U8),
    (99 : U8), (116 : U8), (101 : U8), (100 : U8), (32 : U8),
    (69 : U8), (79 : U8), (70 : U8)]

def errTruncatedBytes : OdinString :=
  #[(97 : U8), (118 : U8), (114 : U8), (111 : U8), (58 : U8), (32 : U8),
    (116 : U8), (114 : U8), (117 : U8), (110 : U8), (99 : U8), (97 : U8),
    (116 : U8), (101 : U8), (100 : U8), (32 : U8),
    (98 : U8), (121 : U8), (116 : U8), (101 : U8), (115 : U8)]

def errVarintOverflow : OdinString :=
  #[(97 : U8), (118 : U8), (114 : U8), (111 : U8), (58 : U8), (32 : U8),
    (118 : U8), (97 : U8), (114 : U8), (105 : U8), (110 : U8), (116 : U8),
    (32 : U8), (111 : U8), (118 : U8), (101 : U8), (114 : U8), (102 : U8),
    (108 : U8), (111 : U8), (119 : U8)]

/-- Pure 64-bit Avro ZigZag encoder: `(u64(v) << 1) ^ u64(v >> 63)`. -/
def zigzagEncode (v : I64) : U64 :=
  (v.toUInt64 <<< (1 : U64)) ^^^ (Int64.ofInt (if v.toInt < 0 then -1 else 0)).toUInt64

/-- Pure 64-bit Avro ZigZag decoder: `i64(u >> 1) ^ -i64(u & 1)`. -/
def zigzagDecode (u : U64) : I64 :=
  (u >>> (1 : U64)).toInt64 ^^^ (-((u &&& (1 : U64)).toInt64))

/-- Canonical unsigned LEB128 byte list (1 to 10 bytes for all `u < 2^64`). -/
def uleb128EncodeAux (fuel : Nat) (n : Nat) : List U8 :=
  match fuel with
  | 0 => []
  | f + 1 =>
    let low := n % 128
    let rest := n / 128
    if rest == 0 then [UInt8.ofNat low]
    else UInt8.ofNat (low + 128) :: uleb128EncodeAux f rest

def uleb128EncodeU64 (u : U64) : List U8 :=
  uleb128EncodeAux 10 u.toNat

/-- Pure Avro `ar_byte` specification for all `r : Avro_Reader` (arbitrary `r.pos` and sticky `r.err`). -/
def arByteSpec (r : Avro_Reader) : U8 × Avro_Reader :=
  if r.err != #[] then
    ((0 : U8), r)
  else if h : 0 ≤ r.pos.toInt ∧ r.pos.toInt.toNat < r.data.size then
    (r.data[r.pos.toInt.toNat]'h.2, { r with pos := r.pos + (1 : I64) })
  else
    ((0 : U8), { r with err := errUnexpectedEof })

/-- Pure Avro `ar_bytes` specification for all `r : Avro_Reader` and `n : I64` (overflow-safe). -/
def arBytesSpec (r : Avro_Reader) (n : I64) : OdinSlice U8 × Avro_Reader :=
  if r.err != #[] then
    (#[], r)
  else if n.toInt < 0 || r.pos.toInt < 0 || n.toInt > (r.data.size : Int) - r.pos.toInt then
    (#[], { r with err := errTruncatedBytes })
  else
    let lo := r.pos.toInt.toNat
    let hi := lo + n.toInt.toNat
    (r.data.extract lo hi, { r with pos := r.pos + n })

def u16LEAt (src : OdinSlice U8) (pos : Nat) : Nat :=
  if h : pos + 2 ≤ src.size then
    (src[pos]'(by omega)).toNat + (src[pos + 1]'(by omega)).toNat * 256
  else 0

def u32LEAt (src : OdinSlice U8) (pos : Nat) : Nat :=
  if h : pos + 4 ≤ src.size then
    (src[pos]'(by omega)).toNat +
    (src[pos + 1]'(by omega)).toNat * 256 +
    (src[pos + 2]'(by omega)).toNat * 65536 +
    (src[pos + 3]'(by omega)).toNat * 16777216
  else 0

def u64LEAt (src : OdinSlice U8) (pos : Nat) : Nat :=
  if h : pos + 8 ≤ src.size then
    (src[pos]'(by omega)).toNat +
    (src[pos + 1]'(by omega)).toNat * 256 +
    (src[pos + 2]'(by omega)).toNat * 65536 +
    (src[pos + 3]'(by omega)).toNat * 16777216 +
    (src[pos + 4]'(by omega)).toNat * 4294967296 +
    (src[pos + 5]'(by omega)).toNat * 1099511627776 +
    (src[pos + 6]'(by omega)).toNat * 281474976710656 +
    (src[pos + 7]'(by omega)).toNat * 72057594037927936
  else 0

def zstdDictFieldSize (dictFlag : Nat) : Nat :=
  match dictFlag with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 4

/-- Exact RFC 8878 §3.1.1.1 Frame_Content_Size decoder matching `zstd_frame_content_size`
(rejecting reserved bit 3 and bit-63 signed overflow). -/
def zstdFcsSpec (src : OdinSlice U8) : I64 × OdinBool :=
  if h6 : src.size < 6 then ((0 : I64), false)
  else if u32LEAt src 0 != 0xFD2FB528 then ((0 : I64), false)
  else
    let fhd := (src[4]'(by omega)).toNat
    if (fhd / 8) % 2 != 0 then ((0 : I64), false)
    else
      let fcsFlag := fhd / 64
      let singleSeg := (fhd / 32) % 2 != 0
      let dictFlag := fhd % 4
      let pos := 5 + (if singleSeg then 0 else 1) + zstdDictFieldSize dictFlag
      match fcsFlag with
      | 0 =>
        if h : singleSeg ∧ pos + 1 ≤ src.size then
          (Int64.ofInt (Int.ofNat (src[pos]'(by omega)).toNat), true)
        else ((0 : I64), false)
      | 1 =>
        if pos + 2 ≤ src.size then
          (Int64.ofInt (Int.ofNat (u16LEAt src pos + 256)), true)
        else ((0 : I64), false)
      | 2 =>
        if pos + 4 ≤ src.size then
          (Int64.ofInt (Int.ofNat (u32LEAt src pos)), true)
        else ((0 : I64), false)
      | 3 =>
        if pos + 8 ≤ src.size then
          let v := u64LEAt src pos
          if v > i64MaxInt.toNat then ((0 : I64), false)
          else (Int64.ofInt (Int.ofNat v), true)
        else ((0 : I64), false)
      | _ => ((0 : I64), false)

end TinyQueryVerified.Stage28AvroSpec
