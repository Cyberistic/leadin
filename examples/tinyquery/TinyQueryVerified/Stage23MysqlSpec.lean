import LeadinTrusted.Semantics
import TinyQueryVerified.Stage23MysqlCaptured

open LeadinTrusted
open TinyQueryVerified.Stage23MysqlCaptured

namespace TinyQueryVerified.Stage23MysqlSpec

/-- ASCII-only string predicate. -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Pure ASCII lowercase string conversion. -/
def asciiToLowerStr (s : OdinString) : OdinString :=
  s.map odinAsciiToLower

/-- Reference specification of `strings.has_suffix`. -/
def hasSuffixSpec (s suffix : OdinString) : Bool :=
  if s.size ≥ suffix.size then
    s.extract (s.size - suffix.size) s.size == suffix
  else false

/-- First index of byte `c` in `s`, if any. -/
def firstByteIndexAux (s : OdinString) (c : U8) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h == c then some i
      else firstByteIndexAux s c (i + 1) rem
    else none

def firstByteIndex (s : OdinString) (c : U8) : Option Nat :=
  firstByteIndexAux s c 0 s.size

def sProbeTable : OdinString := #[116, 113, 95, 116, 121, 112, 101, 95, 112, 114, 111, 98, 101]
def sDataMarker : OdinString := #[95, 95, 84, 81, 95, 68, 65, 84, 65, 95, 95]
def sTsPart0 : OdinString := #[67, 82, 69, 65, 84, 69, 32, 84, 69, 77, 80, 79, 82, 65, 82, 89, 32, 84, 65, 66, 76, 69, 32]
def sTsPart2 : OdinString := #[32, 65, 83, 32, 83, 69, 76, 69, 67, 84, 32, 42, 32, 70, 82, 79, 77, 32, 40]
def sTsPart4 : OdinString := #[41, 32, 65, 83, 32, 116, 113, 95, 115, 117, 98, 32, 76, 73, 77, 73, 84, 32, 48, 59, 32, 68, 69, 83, 67, 82, 73, 66, 69, 32]
def sTsPart6 : OdinString := #[59, 32, 83, 69, 76, 69, 67, 84, 32, 39]
def sTsPart8 : OdinString := #[39, 59, 32]
def sSemi : OdinString := #[59]
def sSpaceUnsigned : OdinString := #[32, 117, 110, 115, 105, 103, 110, 101, 100]
def sTabUnsigned : OdinString := #[9, 117, 110, 115, 105, 103, 110, 101, 100]
def sSpaceZerofill : OdinString := #[32, 122, 101, 114, 111, 102, 105, 108, 108]
def sTabZerofill : OdinString := #[9, 122, 101, 114, 111, 102, 105, 108, 108]
def sSpaceSigned : OdinString := #[32, 115, 105, 103, 110, 101, 100]
def sTabSigned : OdinString := #[9, 115, 105, 103, 110, 101, 100]
def sDoublePrecision : OdinString := #[100, 111, 117, 98, 108, 101, 32, 112, 114, 101, 99, 105, 115, 105, 111, 110]
def sSemiCutset : OdinString := #[59, 32, 9, 13, 10]
def sTinyint : OdinString := #[116, 105, 110, 121, 105, 110, 116]
def sSmallint : OdinString := #[115, 109, 97, 108, 108, 105, 110, 116]
def sMediumint : OdinString := #[109, 101, 100, 105, 117, 109, 105, 110, 116]
def sInt : OdinString := #[105, 110, 116]
def sInteger : OdinString := #[105, 110, 116, 101, 103, 101, 114]
def sBigint : OdinString := #[98, 105, 103, 105, 110, 116]
def sBit : OdinString := #[98, 105, 116]
def sYear : OdinString := #[121, 101, 97, 114]
def sFloat : OdinString := #[102, 108, 111, 97, 116]
def sDouble : OdinString := #[100, 111, 117, 98, 108, 101]
def sReal : OdinString := #[114, 101, 97, 108]
def sDecimal : OdinString := #[100, 101, 99, 105, 109, 97, 108]
def sVarchar : OdinString := #[118, 97, 114, 99, 104, 97, 114]
def wInt11Unsigned : OdinString := #[73, 78, 84, 40, 49, 49, 41, 32, 85, 78, 83, 73, 71, 78, 69, 68]
def wBigintSpaced : OdinString := #[32, 32, 66, 73, 71, 73, 78, 84, 32, 32]
def wTinyint1 : OdinString := #[84, 73, 78, 89, 73, 78, 84, 40, 49, 41]
def wYear4 : OdinString := #[89, 69, 65, 82, 40, 52, 41]
def wFloat74 : OdinString := #[70, 76, 79, 65, 84, 40, 55, 44, 52, 41]
def wDoubleUnsigned : OdinString := #[68, 79, 85, 66, 76, 69, 32, 85, 78, 83, 73, 71, 78, 69, 68]
def wDecimal102 : OdinString := #[68, 69, 67, 73, 77, 65, 76, 40, 49, 48, 44, 50, 41]
def wVarchar255 : OdinString := #[86, 65, 82, 67, 72, 65, 82, 40, 50, 53, 53, 41]
def wSelect1 : OdinString := #[83, 69, 76, 69, 67, 84, 32, 49]
def wSelect1SemiSpaced : OdinString := #[32, 32, 83, 69, 76, 69, 67, 84, 32, 49, 32, 59, 32, 32]
def wSelect1DoubleSemi : OdinString := #[83, 69, 76, 69, 67, 84, 32, 49, 59, 59]
def wSelect1SingleSemi : OdinString := #[83, 69, 76, 69, 67, 84, 32, 49, 59]
def wIntUnsignedZerofill : OdinString := #[105, 110, 116, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 122, 101, 114, 111, 102, 105, 108, 108]
def wIntUnsigned : OdinString := #[105, 110, 116, 32, 117, 110, 115, 105, 103, 110, 101, 100]
def wFloatUnsignedZerofill : OdinString := #[102, 108, 111, 97, 116, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 122, 101, 114, 111, 102, 105, 108, 108]
def wFloatUnsigned : OdinString := #[102, 108, 111, 97, 116, 32, 117, 110, 115, 105, 103, 110, 101, 100]
def wDoublePrecisionUpper : OdinString := #[68, 79, 85, 66, 76, 69, 32, 80, 82, 69, 67, 73, 83, 73, 79, 78]
def wDoublePrecisionLower : OdinString := #[100, 111, 117, 98, 108, 101, 32, 112, 114, 101, 99, 105, 115, 105, 111, 110]
def wIntSigned : OdinString := #[105, 110, 116, 32, 115, 105, 103, 110, 101, 100]
def wIntTabUnsigned : OdinString := #[105, 110, 116, 9, 117, 110, 115, 105, 103, 110, 101, 100]
def wIntUpper : OdinString := #[73, 78, 84]
def wFloatUpper : OdinString := #[70, 76, 79, 65, 84]

/-- Reference specification of `mysql.odin:base_type` (patched). -/
def baseTypeSpec (t : OdinString) : OdinString :=
  let b0 := asciiToLowerStr (odinStringTrimSpace t)
  let b1 :=
    match firstByteIndex b0 (40 : U8) with
    | some idx => b0.extract 0 idx
    | none => b0
  let b2 := odinStringTrimSpace b1
  let b3 :=
    if hasSuffixSpec b2 sSpaceZerofill || hasSuffixSpec b2 sTabZerofill then
      odinStringTrimSpace (b2.extract 0 (b2.size - 9))
    else b2
  let b4 :=
    if hasSuffixSpec b3 sSpaceUnsigned || hasSuffixSpec b3 sTabUnsigned then
      odinStringTrimSpace (b3.extract 0 (b3.size - 9))
    else if hasSuffixSpec b3 sSpaceSigned || hasSuffixSpec b3 sTabSigned then
      odinStringTrimSpace (b3.extract 0 (b3.size - 7))
    else b3
  if b4 == sDoublePrecision then b4.extract 0 6 else b4

/-- Reference specification of `mysql.odin:is_int_type` (patched: trimmed & case-insensitive). -/
def isIntTypeSpec (t : OdinString) : Bool :=
  let s := asciiToLowerStr (odinStringTrimSpace t)
  s == sTinyint || s == sSmallint || s == sMediumint || s == sInt ||
  s == sInteger || s == sBigint || s == sBit || s == sYear

/-- Reference specification of `mysql.odin:is_float_type` (patched: trimmed, case-insensitive, includes `double precision`). -/
def isFloatTypeSpec (t : OdinString) : Bool :=
  let s := asciiToLowerStr (odinStringTrimSpace t)
  s == sFloat || s == sDouble || s == sDoublePrecision || s == sReal

/-- Stripped query body computed by `mysql.odin:typed_script` (patched: trims all trailing `;` & whitespace). -/
def typedScriptBody (sql : OdinString) : OdinString :=
  let b0 := odinStringTrimSpace sql
  odinStringTrimRightAux b0 sSemiCutset b0.size

/-- Fixed framing chunks of `mysql.odin:typed_script`. -/
def sTypedPrefix : OdinString := sTsPart0 ++ sProbeTable ++ sTsPart2
def sTypedMiddle : OdinString := sTsPart4 ++ sProbeTable ++ sTsPart6 ++ sDataMarker ++ sTsPart8

/-- Reference specification of `mysql.odin:typed_script`. -/
def typedScriptSpec (sql : OdinString) : OdinString :=
  let body := typedScriptBody sql
  sTypedPrefix ++ body ++ sTypedMiddle ++ body ++ sSemi

end TinyQueryVerified.Stage23MysqlSpec
