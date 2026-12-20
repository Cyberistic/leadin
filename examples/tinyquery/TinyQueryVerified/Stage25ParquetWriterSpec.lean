import LeadinTrusted.Semantics
import TinyQueryVerified.Stage25ParquetWriterCaptured

open LeadinTrusted
open TinyQueryVerified.Stage25ParquetWriterCaptured

namespace TinyQueryVerified.Stage25ParquetWriterSpec

/-- Safe invariant for a Thrift Compact Protocol `CWriter`:
    struct nesting depth lies in `[1, 32]` so `w.last[w.depth - 1]` is in-bounds. -/
def validWriter (w : CWriter) : Prop :=
  1 ≤ w.depth.toInt ∧ w.depth.toInt ≤ 32

/-- Exact 4-byte little-endian encoding of a `U32`. -/
def encodeU32LE (n : U32) : Array U8 :=
  #[n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]

/-- Exact 4-byte little-endian decoding of 4 bytes into a `U32`. -/
def decodeU32LE (b0 b1 b2 b3 : U8) : U32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

/-- Exact 8-byte little-endian encoding of a `U64`. -/
def encodeU64LE (v : U64) : Array U8 :=
  #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
    (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8]

/-- Exact 8-byte little-endian decoding of 8 bytes into a `U64`. -/
def decodeU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : U8) : U64 :=
  b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)

/-- Canonical unsigned LEB128 varint encoder (1..10 bytes, structurally bounded). -/
def encodeVarintAux : Nat → U64 → List U8
  | 0, _ => []
  | k + 1, u =>
    let lo : U8 := (u &&& (127 : U64)).toUInt8
    let rest : U64 := u >>> (7 : U64)
    if rest == (0 : U64) then [lo]
    else (lo ||| (128 : U8)) :: encodeVarintAux k rest

def encodeVarintSpec (u : U64) : Array U8 :=
  (encodeVarintAux 10 u).toArray

/-- Mathematical Thrift ZigZag encoding from `I64` into `U64`:
    `v ≥ 0 ↦ 2 * v`, `v < 0 ↦ 2 * (-v - 1) + 1`. -/
def zigzagEncodeSpec (x : I64) : U64 :=
  if x.toInt ≥ 0 then UInt64.ofNat (2 * x.toInt.toNat)
  else UInt64.ofNat (2 * (-x.toInt - 1).toNat + 1)

/-- Canonical Thrift binary encoding: LEB128 varint length prefix + raw bytes. -/
def encodeBinarySpec (payload : OdinString) : Array U8 :=
  encodeVarintSpec (UInt64.ofNat payload.size) ++ payload

/-- Wire type nibble (`0..12`) for each Thrift Compact `CType`. -/
def ctypeCode : CType → U8
  | .STOP   => 0
  | .TRUE   => 1
  | .FALSE  => 2
  | .BYTE   => 3
  | .I16    => 4
  | .I32    => 5
  | .I64    => 6
  | .DOUBLE => 7
  | .BINARY => 8
  | .LIST   => 9
  | .SET    => 10
  | .MAP    => 11
  | .STRUCT => 12

/-- Exact bytes emitted by `w_field` given previous field id `prevId`, new `id`, and `typ`
    (using exact non-wrapping `I64` delta `i32ToI64 id - i32ToI64 prevId`). -/
def encodeFieldBytes (prevId id : I32) (typ : CType) : Array U8 :=
  let delta : I64 := i32ToI64 id - i32ToI64 prevId
  if delta > (0 : I64) && delta <= (15 : I64) then
    #[(i64ToU8 (delta <<< (4 : I64))) ||| ctypeCode typ]
  else
    #[ctypeCode typ] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 id))

/-- Exact list-header suffix bytes emitted by `w_list_header` after `w_field(id, .LIST)`. -/
def encodeListTailBytes (count : I64) (elem : CType) : Array U8 :=
  if count < (15 : I64) then
    #[((i64ToU8 (count <<< (4 : I64))) ||| ctypeCode elem)]
  else
    #[(240 : U8) ||| ctypeCode elem] ++ encodeVarintSpec (i64ToU64 count)

/-- Exact Snappy literal-tag + payload bytes emitted by `snappy_emit_literal`. -/
def snappyEmitLiteralSpec (lit : OdinSlice U8) : Array U8 :=
  if lit.size == 0 then
    #[]
  else
    let n1 : I64 := Int64.ofInt (lit.size : Int) - (1 : I64)
    let hdr : Array U8 :=
      if n1 < (60 : I64) then
        #[i64ToU8 (n1 <<< (2 : I64))]
      else if n1 < (256 : I64) then
        #[i64ToU8 ((60 : I64) <<< (2 : I64)), i64ToU8 n1]
      else if n1 < (65536 : I64) then
        #[i64ToU8 ((61 : I64) <<< (2 : I64)), i64ToU8 n1, i64ToU8 (n1 >>> (8 : I64))]
      else if n1 < (16777216 : I64) then
        #[i64ToU8 ((62 : I64) <<< (2 : I64)), i64ToU8 n1, i64ToU8 (n1 >>> (8 : I64)), i64ToU8 (n1 >>> (16 : I64))]
      else
        #[i64ToU8 ((63 : I64) <<< (2 : I64)), i64ToU8 n1, i64ToU8 (n1 >>> (8 : I64)),
          i64ToU8 (n1 >>> (16 : I64)), i64ToU8 (n1 >>> (24 : I64))]
    hdr ++ lit

/-- Exact Snappy wire output produced by `snappy_encode` on short inputs (`data.size < 16`). -/
def snappyEncodeSpec (data : OdinSlice U8) : Array U8 :=
  encodeVarintSpec (UInt64.ofNat data.size) ++ snappyEmitLiteralSpec data

/-- Exact Thrift Compact bytes emitted by `encode_dictionary_header`. -/
def encodeDictHeaderSpec (values page_len uncompressed_len : I64) : Array U8 :=
  #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (2 : I32))) ++
  #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 uncompressed_len))) ++
  #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 page_len))) ++
  #[0x4c] ++
  #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 values))) ++
  #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (0 : I32))) ++
  #[0x00, 0x00]

/-- Exact Thrift Compact bytes emitted by `encode_page_header`. -/
def encodePageHeaderSpec (rows page_len uncompressed_len encoding : I64) : Array U8 :=
  #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (0 : I32))) ++
  #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 uncompressed_len))) ++
  #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 page_len))) ++
  #[0x2c] ++
  #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 rows))) ++
  #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 encoding))) ++
  #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (3 : I32))) ++
  #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (3 : I32))) ++
  #[0x00, 0x00]

end TinyQueryVerified.Stage25ParquetWriterSpec
