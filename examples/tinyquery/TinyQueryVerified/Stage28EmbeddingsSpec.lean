import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28EmbeddingsCaptured

open LeadinTrusted
open TinyQueryVerified.Stage28EmbeddingsCaptured

namespace TinyQueryVerified.Stage28EmbeddingsSpec

/-- 4-byte binary pgvector header `"PGV4"`. -/
def pgvMagic : OdinString := #[(80 : U8), (71 : U8), (86 : U8), (52 : U8)]

/-- Reference specification of `embeddings.odin:pgvector_pack_f32`. -/
def pgvectorPackSpec (v : OdinSlice OdinFloat32) : OdinString :=
  if v.size = 0 then #[]
  else pgvMagic ++ sliceReinterpretF32ToBytes v

/-- Reference specification of `embeddings.odin:pgvector_unpack_f32`. -/
def pgvectorUnpackSpec (raw : OdinString) : OdinSlice OdinFloat32 × OdinBool :=
  if raw.size = 0 then (#[], false)
  else if raw.size ≥ 8 && raw.extract 0 4 == pgvMagic then
    let payload := raw.extract 4 raw.size
    if payload.size = 0 || payload.size % 4 != 0 then (#[], false)
    else (sliceBytesToF32 payload, true)
  else
    let trimmed := odinStringTrimSpace raw
    if h : 0 < trimmed.size then
      if trimmed[0]'h == (91 : U8) then (#[], false)
      else if raw.size % 4 != 0 then (#[], false)
      else (sliceBytesToF32 raw, true)
    else if raw.size % 4 != 0 then (#[], false)
    else (sliceBytesToF32 raw, true)

/-- Reference specification of `embeddings.odin:quantize_bits_f64` loop. -/
def quantizeBitsLoop (v : OdinSlice OdinFloat64) (idx : Nat) (buf : OdinSlice U8) : Nat → OdinSlice U8
  | 0 => buf
  | rem + 1 =>
    if hi : idx < v.size then
      let buf' :=
        if v[idx]'hi > (0.0 : OdinFloat64) then
          if hb : idx / 8 < buf.size then
            let mask : U8 := (1 : U8) <<< UInt8.ofNat (idx % 8)
            buf.set (idx / 8) ((buf[idx / 8]'hb) ||| mask) hb
          else buf
        else buf
      quantizeBitsLoop v (idx + 1) buf' rem
    else buf

/-- Reference specification of `embeddings.odin:quantize_bits_f64`. -/
def quantizeBitsSpec (v : OdinSlice OdinFloat64) : OdinString :=
  if v.size = 0 then #[]
  else quantizeBitsLoop v 0 (Array.replicate ((v.size + 7) / 8) (0 : U8)) v.size

/-- Reference specification of `embeddings.odin:is_finite`. -/
def isFiniteSpec (v : OdinFloat64) : OdinBool :=
  !v.isNaN && !v.isInf

/-- Reference specification of `embeddings.odin:knn_worse`. -/
def knnWorseSpec (a b : Knn_Hit) : OdinBool :=
  decide (a.dist > b.dist) || (a.dist == b.dist && decide (a.row > b.row))

/-- ASCII predicate for `odinStringEqualFold`. -/
def isAsciiStr (s : OdinString) : Prop :=
  s.any (fun b => b >= (128 : U8)) = false

def equalFoldBool (u v : OdinString) : Bool :=
  if u.size != v.size then false
  else odinAsciiEqualFoldAux u v 0 u.size

def strOfBytes (bs : List U8) : OdinString := bs.toArray

def mCosine       : OdinString := strOfBytes [99, 111, 115, 105, 110, 101]
def mCos          : OdinString := strOfBytes [99, 111, 115]
def mL2           : OdinString := strOfBytes [108, 50]
def mEuclidean    : OdinString := strOfBytes [101, 117, 99, 108, 105, 100, 101, 97, 110]
def mIp           : OdinString := strOfBytes [105, 112]
def mInnerProduct : OdinString := strOfBytes [105, 110, 110, 101, 114, 95, 112, 114, 111, 100, 117, 99, 116]
def mDot          : OdinString := strOfBytes [100, 111, 116]
def mL1           : OdinString := strOfBytes [108, 49]
def mManhattan    : OdinString := strOfBytes [109, 97, 110, 104, 97, 116, 116, 97, 110]

/-- Reference specification of `embeddings.odin:parse_metric`. -/
def parseMetricSpec (s : OdinString) : Vec_Metric × OdinBool :=
  if equalFoldBool s mCosine || equalFoldBool s mCos then (.COSINE, true)
  else if equalFoldBool s mL2 || equalFoldBool s mEuclidean then (.L2, true)
  else if equalFoldBool s mIp || equalFoldBool s mInnerProduct || equalFoldBool s mDot then (.IP, true)
  else if equalFoldBool s mL1 || equalFoldBool s mManhattan then (.L1, true)
  else (.COSINE, false)

/-- Reference specification of `embeddings.odin:is_ident_char`. -/
def isIdentCharSpec (b : U8) : OdinBool :=
  ((97 : U8) ≤ b && b ≤ (122 : U8)) ||
  ((65 : U8) ≤ b && b ≤ (90 : U8)) ||
  ((48 : U8) ≤ b && b ≤ (57 : U8)) ||
  b == (95 : U8)

/-- Pure recursive model of `skip_sql_quoted` starting at index `i` after `quote`. -/
def skipSqlQuotedLoop (sql : OdinString) (quote : U8) (i : Nat) : Nat → Nat
  | 0 => sql.size
  | rem + 1 =>
    if h : i < sql.size then
      if sql[i]'h == quote then
        if h2 : i + 1 < sql.size then
          if sql[i + 1]'h2 == quote then
            skipSqlQuotedLoop sql quote (i + 2) rem
          else i + 1
        else i + 1
      else skipSqlQuotedLoop sql quote (i + 1) rem
    else sql.size

/-- Concrete test vectors for `pgvector_unpack_f32`. -/
def wNullStr      : OdinString := strOfBytes [110, 117, 108, 108] -- "null"
def wBracketStr   : OdinString := strOfBytes [32, 91, 49, 44, 50, 93] -- " [1,2]"

end TinyQueryVerified.Stage28EmbeddingsSpec
