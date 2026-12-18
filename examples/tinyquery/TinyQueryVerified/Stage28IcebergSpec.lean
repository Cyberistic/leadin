import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28IcebergCaptured

open LeadinTrusted
open TinyQueryVerified.Stage28IcebergCaptured

namespace TinyQueryVerified.Stage28IcebergSpec

/-- ASCII byte array helper for readable Iceberg type names. -/
def strOfBytes (bs : List U8) : OdinString := bs.toArray

def typBoolean     : OdinString := strOfBytes [98, 111, 111, 108, 101, 97, 110]
def typInt         : OdinString := strOfBytes [105, 110, 116]
def typDate        : OdinString := strOfBytes [100, 97, 116, 101]
def typLong        : OdinString := strOfBytes [108, 111, 110, 103]
def typTime        : OdinString := strOfBytes [116, 105, 109, 101]
def typTimestamp   : OdinString := strOfBytes [116, 105, 109, 101, 115, 116, 97, 109, 112]
def typTimestamptz : OdinString := strOfBytes [116, 105, 109, 101, 115, 116, 97, 109, 112, 116, 122]
def typFloat       : OdinString := strOfBytes [102, 108, 111, 97, 116]
def typDouble      : OdinString := strOfBytes [100, 111, 117, 98, 108, 101]
def typString      : OdinString := strOfBytes [115, 116, 114, 105, 110, 103]

/-- Exact 4-byte little-endian encoding of a `U32`. -/
def encodeU32LESpec (u : U32) : OdinSlice U8 :=
  #[(u &&& 0xFF).toUInt8,
    ((u >>> 8) &&& 0xFF).toUInt8,
    ((u >>> 16) &&& 0xFF).toUInt8,
    ((u >>> 24) &&& 0xFF).toUInt8]

/-- Exact 8-byte little-endian encoding of a `U64`. -/
def encodeU64LESpec (u : U64) : OdinSlice U8 :=
  #[(u &&& 0xFF).toUInt8,
    ((u >>> 8) &&& 0xFF).toUInt8,
    ((u >>> 16) &&& 0xFF).toUInt8,
    ((u >>> 24) &&& 0xFF).toUInt8,
    ((u >>> 32) &&& 0xFF).toUInt8,
    ((u >>> 40) &&& 0xFF).toUInt8,
    ((u >>> 48) &&& 0xFF).toUInt8,
    ((u >>> 56) &&& 0xFF).toUInt8]

/-- Reference specification of `iceberg_encode_i32`. -/
def encodeI32Spec (v : I32) : OdinSlice U8 :=
  encodeU32LESpec v.toUInt32

/-- Reference specification of `iceberg_encode_i64`. -/
def encodeI64Spec (v : I64) : OdinSlice U8 :=
  encodeU64LESpec v.toUInt64

/-- Reference specification of `iceberg_encode_f64`. -/
def encodeF64Spec (v : OdinFloat64) : OdinSlice U8 :=
  encodeU64LESpec v.toBits

/-- Reference specification of `iceberg.odin:iceberg_decode_bound` enforcing
exact Iceberg v2 Appendix D wire byte lengths. -/
def decodeBoundSpec (typ : OdinString) (b : OdinSlice U8) : cell_Value × OdinBool :=
  if h0 : b.size = 0 then
    if typ == typString then (.of_OdinString #[], true)
    else (.of_uop_Null {}, false)
  else if typ == typBoolean then
    if b.size == 1 then
      let b0 := b[0]'(by omega)
      (.of_I64 (if b0 != (0 : U8) then (1 : I64) else (0 : I64)), true)
    else (.of_uop_Null {}, false)
  else if typ == typInt || typ == typDate then
    if b.size == 4 then
      let (v, ok) := endianGetI32LE b
      if ok then (.of_I64 (i32ToI64 v), true) else (.of_uop_Null {}, false)
    else (.of_uop_Null {}, false)
  else if typ == typLong || typ == typTime || typ == typTimestamp || typ == typTimestamptz then
    if b.size == 8 then
      let (v, ok) := endianGetI64LE b
      if ok then (.of_I64 v, true) else (.of_uop_Null {}, false)
    else (.of_uop_Null {}, false)
  else if typ == typFloat then
    if b.size == 4 then
      let (v, ok) := endianGetF32LE b
      if ok then (.of_OdinFloat64 (f32ToF64 v), true) else (.of_uop_Null {}, false)
    else (.of_uop_Null {}, false)
  else if typ == typDouble then
    if b.size == 8 then
      let (v, ok) := endianGetF64LE b
      if ok then (.of_OdinFloat64 v, true) else (.of_uop_Null {}, false)
    else (.of_uop_Null {}, false)
  else if typ == typString then
    (.of_OdinString b, true)
  else
    (.of_uop_Null {}, false)

/-- Pure ASCII case-fold equality on two byte arrays. -/
def isAsciiStr (s : OdinString) : Prop :=
  s.any (fun b => b >= (128 : U8)) = false

def equalFoldBool (u v : OdinString) : Bool :=
  if u.size != v.size then false
  else odinAsciiEqualFoldAux u v 0 u.size

/-- First index in `names` matching `want` under ASCII case-insensitive equality. -/
def findColCiAux (names : OdinSlice OdinString) (want : OdinString) (i : Nat) : Nat → I64
  | 0 => (-1 : I64)
  | rem + 1 =>
    if h : i < names.size then
      if equalFoldBool (names[i]'h) want then Int64.ofInt i
      else findColCiAux names want (i + 1) rem
    else (-1 : I64)

/-- Reference specification of `lake.odin:find_col_ci`. -/
def findColCiSpec (names : OdinSlice OdinString) (want : OdinString) : I64 :=
  findColCiAux names want 0 names.size

/-- Cell constructors for readable theorem statements. -/
def nullCell : eval_Cell := { kind := .NULL }
def intCell (v : I64) : eval_Cell := { kind := .INT, i := v }
def floatCell (v : OdinFloat64) : eval_Cell := { kind := .FLOAT, f := v }
def boolCell (v : OdinBool) : eval_Cell := { kind := .BOOL, b := v }
def strCell (v : OdinString) : eval_Cell := { kind := .STRING, s := v }

/-- Reference specification of `lake.odin:eval_cell_eq`. -/
def evalCellEqSpec (a b : eval_Cell) : OdinBool :=
  if a.kind != b.kind then
    if a.kind == .INT && b.kind == .FLOAT then i64ToF64 a.i == b.f
    else if a.kind == .FLOAT && b.kind == .INT then a.f == i64ToF64 b.i
    else false
  else
    match a.kind with
    | .NULL   => true
    | .INT    => a.i == b.i
    | .FLOAT  => a.f == b.f
    | .BOOL   => a.b == b.b
    | .STRING => a.s == b.s

end TinyQueryVerified.Stage28IcebergSpec
