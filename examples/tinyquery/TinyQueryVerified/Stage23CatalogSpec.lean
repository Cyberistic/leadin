import LeadinTrusted.Semantics
import TinyQueryVerified.Stage23CatalogCaptured

open LeadinTrusted
open TinyQueryVerified.Stage23CatalogCaptured

namespace TinyQueryVerified.Stage23CatalogSpec

/-! ## SQL literal escaping reference specification -/

/-- Pure byte-level dual ANSI + MySQL SQL string escaper: strips NUL (`0x00`),
doubles every `\` (`92 : U8`), and doubles every `'` (`39 : U8`). -/
def escSqlBytes : List U8 → List U8
  | [] => []
  | b :: bs =>
    if b == (0 : U8) then escSqlBytes bs
    else if b == (92 : U8) then (92 : U8) :: (92 : U8) :: escSqlBytes bs
    else if b == (39 : U8) then (39 : U8) :: (39 : U8) :: escSqlBytes bs
    else b :: escSqlBytes bs

/-- Reference specification of `catalog.odin:esc_sql_str`. -/
def escSqlStrSpec (s : OdinString) : OdinString :=
  (escSqlBytes s.toList).toArray

/-- ANSI SQL single-quote safety: every `'` in a string body occurs in a doubled `''` pair. -/
def noUnescapedSingleQuote : List U8 → Prop
  | [] => True
  | [b] => b ≠ (39 : U8)
  | b1 :: b2 :: rest =>
    if b1 == (39 : U8) then b2 = (39 : U8) ∧ noUnescapedSingleQuote rest
    else noUnescapedSingleQuote (b2 :: rest)

/-- MySQL backslash-escape safety: every `\` in a string body occurs in a doubled `\\` pair,
so no backslash can ever escape a following quote delimiter. -/
def noUnescapedBackslash : List U8 → Prop
  | [] => True
  | [b] => b ≠ (92 : U8)
  | b1 :: b2 :: rest =>
    if b1 == (92 : U8) then b2 = (92 : U8) ∧ noUnescapedBackslash rest
    else noUnescapedBackslash (b2 :: rest)

/-- Exact dual SQL unescaper (left inverse of `escSqlBytes` on NUL-free byte lists). -/
def unescapeSqlBytes : List U8 → Option (List U8)
  | [] => some []
  | [b] => if b == (0 : U8) || b == (39 : U8) || b == (92 : U8) then none else some [b]
  | b1 :: b2 :: rest =>
    if b1 == (0 : U8) then none
    else if b1 == (92 : U8) then
      if b2 == (92 : U8) then (unescapeSqlBytes rest).map ((92 : U8) :: ·)
      else none
    else if b1 == (39 : U8) then
      if b2 == (39 : U8) then (unescapeSqlBytes rest).map ((39 : U8) :: ·)
      else none
    else
      (unescapeSqlBytes (b2 :: rest)).map (b1 :: ·)

/-! ## Exact SQL query framing constants -/

def sColsPrefix : OdinString := #[83, 69, 76, 69, 67, 84, 32, 99, 111, 108, 117, 109, 110, 95, 110, 97, 109, 101, 44, 32, 100, 97, 116, 97, 95, 116, 121, 112, 101, 44, 32, 105, 115, 95, 110, 117, 108, 108, 97, 98, 108, 101, 32, 70, 82, 79, 77, 32, 105, 110, 102, 111, 114, 109, 97, 116, 105, 111, 110, 95, 115, 99, 104, 101, 109, 97, 46, 99, 111, 108, 117, 109, 110, 115, 32, 87, 72, 69, 82, 69, 32, 116, 97, 98, 108, 101, 95, 110, 97, 109, 101, 32, 61, 32, 39]
def sColsSuffix : OdinString := #[39, 32, 79, 82, 68, 69, 82, 32, 66, 89, 32, 111, 114, 100, 105, 110, 97, 108, 95, 112, 111, 115, 105, 116, 105, 111, 110]
def sPkPrefix : OdinString := #[83, 69, 76, 69, 67, 84, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 110, 97, 109, 101, 44, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 116, 121, 112, 101, 44, 32, 107, 99, 117, 46, 99, 111, 108, 117, 109, 110, 95, 110, 97, 109, 101, 32, 70, 82, 79, 77, 32, 105, 110, 102, 111, 114, 109, 97, 116, 105, 111, 110, 95, 115, 99, 104, 101, 109, 97, 46, 116, 97, 98, 108, 101, 95, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 115, 32, 116, 99, 32, 74, 79, 73, 78, 32, 105, 110, 102, 111, 114, 109, 97, 116, 105, 111, 110, 95, 115, 99, 104, 101, 109, 97, 46, 107, 101, 121, 95, 99, 111, 108, 117, 109, 110, 95, 117, 115, 97, 103, 101, 32, 107, 99, 117, 32, 79, 78, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 99, 97, 116, 97, 108, 111, 103, 32, 61, 32, 107, 99, 117, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 99, 97, 116, 97, 108, 111, 103, 32, 65, 78, 68, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 115, 99, 104, 101, 109, 97, 32, 61, 32, 107, 99, 117, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 115, 99, 104, 101, 109, 97, 32, 65, 78, 68, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 110, 97, 109, 101, 32, 61, 32, 107, 99, 117, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 110, 97, 109, 101, 32, 65, 78, 68, 32, 116, 99, 46, 116, 97, 98, 108, 101, 95, 110, 97, 109, 101, 32, 61, 32, 107, 99, 117, 46, 116, 97, 98, 108, 101, 95, 110, 97, 109, 101, 32, 87, 72, 69, 82, 69, 32, 116, 99, 46, 116, 97, 98, 108, 101, 95, 110, 97, 109, 101, 32, 61, 32, 39]
def sPkSuffix : OdinString := #[39, 32, 65, 78, 68, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 116, 121, 112, 101, 32, 73, 78, 32, 40, 39, 80, 82, 73, 77, 65, 82, 89, 32, 75, 69, 89, 39, 44, 32, 39, 85, 78, 73, 81, 85, 69, 39, 41, 32, 79, 82, 68, 69, 82, 32, 66, 89, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 110, 97, 109, 101, 44, 32, 107, 99, 117, 46, 111, 114, 100, 105, 110, 97, 108, 95, 112, 111, 115, 105, 116, 105, 111, 110]
def sFkPrefix : OdinString := #[83, 69, 76, 69, 67, 84, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 110, 97, 109, 101, 44, 32, 107, 99, 117, 46, 99, 111, 108, 117, 109, 110, 95, 110, 97, 109, 101, 44, 32, 117, 107, 99, 117, 46, 116, 97, 98, 108, 101, 95, 110, 97, 109, 101, 32, 70, 82, 79, 77, 32, 105, 110, 102, 111, 114, 109, 97, 116, 105, 111, 110, 95, 115, 99, 104, 101, 109, 97, 46, 116, 97, 98, 108, 101, 95, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 115, 32, 116, 99, 32, 74, 79, 73, 78, 32, 105, 110, 102, 111, 114, 109, 97, 116, 105, 111, 110, 95, 115, 99, 104, 101, 109, 97, 46, 107, 101, 121, 95, 99, 111, 108, 117, 109, 110, 95, 117, 115, 97, 103, 101, 32, 107, 99, 117, 32, 79, 78, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 99, 97, 116, 97, 108, 111, 103, 32, 61, 32, 107, 99, 117, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 99, 97, 116, 97, 108, 111, 103, 32, 65, 78, 68, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 115, 99, 104, 101, 109, 97, 32, 61, 32, 107, 99, 117, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 115, 99, 104, 101, 109, 97, 32, 65, 78, 68, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 110, 97, 109, 101, 32, 61, 32, 107, 99, 117, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 110, 97, 109, 101, 32, 65, 78, 68, 32, 116, 99, 46, 116, 97, 98, 108, 101, 95, 110, 97, 109, 101, 32, 61, 32, 107, 99, 117, 46, 116, 97, 98, 108, 101, 95, 110, 97, 109, 101, 32, 74, 79, 73, 78, 32, 105, 110, 102, 111, 114, 109, 97, 116, 105, 111, 110, 95, 115, 99, 104, 101, 109, 97, 46, 114, 101, 102, 101, 114, 101, 110, 116, 105, 97, 108, 95, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 115, 32, 114, 99, 32, 79, 78, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 99, 97, 116, 97, 108, 111, 103, 32, 61, 32, 114, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 99, 97, 116, 97, 108, 111, 103, 32, 65, 78, 68, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 115, 99, 104, 101, 109, 97, 32, 61, 32, 114, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 115, 99, 104, 101, 109, 97, 32, 65, 78, 68, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 110, 97, 109, 101, 32, 61, 32, 114, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 110, 97, 109, 101, 32, 74, 79, 73, 78, 32, 105, 110, 102, 111, 114, 109, 97, 116, 105, 111, 110, 95, 115, 99, 104, 101, 109, 97, 46, 107, 101, 121, 95, 99, 111, 108, 117, 109, 110, 95, 117, 115, 97, 103, 101, 32, 117, 107, 99, 117, 32, 79, 78, 32, 114, 99, 46, 117, 110, 105, 113, 117, 101, 95, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 99, 97, 116, 97, 108, 111, 103, 32, 61, 32, 117, 107, 99, 117, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 99, 97, 116, 97, 108, 111, 103, 32, 65, 78, 68, 32, 114, 99, 46, 117, 110, 105, 113, 117, 101, 95, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 115, 99, 104, 101, 109, 97, 32, 61, 32, 117, 107, 99, 117, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 115, 99, 104, 101, 109, 97, 32, 65, 78, 68, 32, 114, 99, 46, 117, 110, 105, 113, 117, 101, 95, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 110, 97, 109, 101, 32, 61, 32, 117, 107, 99, 117, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 110, 97, 109, 101, 32, 65, 78, 68, 32, 117, 107, 99, 117, 46, 111, 114, 100, 105, 110, 97, 108, 95, 112, 111, 115, 105, 116, 105, 111, 110, 32, 61, 32, 107, 99, 117, 46, 112, 111, 115, 105, 116, 105, 111, 110, 95, 105, 110, 95, 117, 110, 105, 113, 117, 101, 95, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 32, 87, 72, 69, 82, 69, 32, 116, 99, 46, 116, 97, 98, 108, 101, 95, 110, 97, 109, 101, 32, 61, 32, 39]
def sFkSuffix : OdinString := #[39, 32, 65, 78, 68, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 116, 121, 112, 101, 32, 61, 32, 39, 70, 79, 82, 69, 73, 71, 78, 32, 75, 69, 89, 39, 32, 79, 82, 68, 69, 82, 32, 66, 89, 32, 116, 99, 46, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 95, 110, 97, 109, 101, 44, 32, 107, 99, 117, 46, 111, 114, 100, 105, 110, 97, 108, 95, 112, 111, 115, 105, 116, 105, 111, 110]

/-- Reference specification of `catalog.odin:columns_sql`. -/
def columnsSqlSpec (table : OdinString) : OdinString :=
  sColsPrefix ++ escSqlStrSpec table ++ sColsSuffix

/-- Reference specification of `catalog.odin:keys_sql`. -/
def keysSqlSpec (table : OdinString) : OdinString × OdinString :=
  (sPkPrefix ++ escSqlStrSpec table ++ sPkSuffix,
   sFkPrefix ++ escSqlStrSpec table ++ sFkSuffix)

/-! ## `schema.normalize`, `information_schema_column`, and `constraint_kind` specs -/

/-- ASCII-only string predicate. -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Pure ASCII uppercase string conversion. -/
def asciiToUpperStr (s : OdinString) : OdinString :=
  s.map odinAsciiToUpper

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

def sINT : OdinString := #[73, 78, 84]
def sINTEGER : OdinString := #[73, 78, 84, 69, 71, 69, 82]
def sSMALLINT : OdinString := #[83, 77, 65, 76, 76, 73, 78, 84]
def sTINYINT : OdinString := #[84, 73, 78, 89, 73, 78, 84]
def sINT2 : OdinString := #[73, 78, 84, 50]
def sINT4 : OdinString := #[73, 78, 84, 52]
def sSERIAL : OdinString := #[83, 69, 82, 73, 65, 76]
def sBIGINT : OdinString := #[66, 73, 71, 73, 78, 84]
def sINT8 : OdinString := #[73, 78, 84, 56]
def sBIGSERIAL : OdinString := #[66, 73, 71, 83, 69, 82, 73, 65, 76]
def sINT64 : OdinString := #[73, 78, 84, 54, 52]
def sREAL : OdinString := #[82, 69, 65, 76]
def sFLOAT : OdinString := #[70, 76, 79, 65, 84]
def sFLOAT4 : OdinString := #[70, 76, 79, 65, 84, 52]
def sFLOAT8 : OdinString := #[70, 76, 79, 65, 84, 56]
def sDOUBLE : OdinString := #[68, 79, 85, 66, 76, 69]
def sDOUBLE_PRECISION : OdinString := #[68, 79, 85, 66, 76, 69, 32, 80, 82, 69, 67, 73, 83, 73, 79, 78]
def sDECIMAL : OdinString := #[68, 69, 67, 73, 77, 65, 76]
def sNUMERIC : OdinString := #[78, 85, 77, 69, 82, 73, 67]
def sNUMBER : OdinString := #[78, 85, 77, 66, 69, 82]
def sBOOL : OdinString := #[66, 79, 79, 76]
def sBOOLEAN : OdinString := #[66, 79, 79, 76, 69, 65, 78]
def sDATE : OdinString := #[68, 65, 84, 69]
def sDATETIME : OdinString := #[68, 65, 84, 69, 84, 73, 77, 69]
def sTIMESTAMP : OdinString := #[84, 73, 77, 69, 83, 84, 65, 77, 80]
def sTIMESTAMPTZ : OdinString := #[84, 73, 77, 69, 83, 84, 65, 77, 80, 84, 90]
def sTIMESTAMP_TZ : OdinString := #[84, 73, 77, 69, 83, 84, 65, 77, 80, 32, 87, 73, 84, 72, 32, 84, 73, 77, 69, 32, 90, 79, 78, 69]
def sTIMESTAMP_NTZ : OdinString := #[84, 73, 77, 69, 83, 84, 65, 77, 80, 32, 87, 73, 84, 72, 79, 85, 84, 32, 84, 73, 77, 69, 32, 90, 79, 78, 69]
def sDATETIME64 : OdinString := #[68, 65, 84, 69, 84, 73, 77, 69, 54, 52]
def sUUID : OdinString := #[85, 85, 73, 68]
def sBYTEA : OdinString := #[66, 89, 84, 69, 65]
def sBLOB : OdinString := #[66, 76, 79, 66]
def sBINARY : OdinString := #[66, 73, 78, 65, 82, 89]
def sVARBINARY : OdinString := #[86, 65, 82, 66, 73, 78, 65, 82, 89]
def sBYTES : OdinString := #[66, 89, 84, 69, 83]
def sJSON : OdinString := #[74, 83, 79, 78]
def sJSONB : OdinString := #[74, 83, 79, 78, 66]
def sENUM : OdinString := #[69, 78, 85, 77]
def sTEXT : OdinString := #[84, 69, 88, 84]
def sSTRING : OdinString := #[83, 84, 82, 73, 78, 71]
def sCHAR : OdinString := #[67, 72, 65, 82]
def sVARCHAR : OdinString := #[86, 65, 82, 67, 72, 65, 82]
def sTIME : OdinString := #[84, 73, 77, 69]
def sYES : OdinString := #[89, 69, 83]
def sNO : OdinString := #[78, 79]
def sPRIMARY_KEY : OdinString := #[80, 82, 73, 77, 65, 82, 89, 32, 75, 69, 89]
def sUNIQUE : OdinString := #[85, 78, 73, 81, 85, 69]
def sFOREIGN_KEY : OdinString := #[70, 79, 82, 69, 73, 71, 78, 32, 75, 69, 89]

/-- Reference type classifier on normalized bare uppercase type name. -/
def classifyTypeName (name : OdinString) : schema_Type :=
  if name == sINT || name == sINTEGER || name == sSMALLINT || name == sTINYINT ||
     name == sINT2 || name == sINT4 || name == sSERIAL then
    .INT
  else if name == sBIGINT || name == sINT8 || name == sBIGSERIAL || name == sINT64 then
    .BIGINT
  else if name == sREAL || name == sFLOAT || name == sFLOAT4 || name == sFLOAT8 ||
          name == sDOUBLE || name == sDOUBLE_PRECISION then
    .FLOAT
  else if name == sDECIMAL || name == sNUMERIC || name == sNUMBER then
    .DECIMAL
  else if name == sBOOL || name == sBOOLEAN then
    .BOOL
  else if name == sDATE then
    .DATE
  else if name == sDATETIME || name == sTIMESTAMP || name == sTIMESTAMPTZ ||
          name == sTIMESTAMP_TZ || name == sTIMESTAMP_NTZ || name == sDATETIME64 then
    .TIMESTAMP
  else if name == sUUID then
    .UUID
  else if name == sBYTEA || name == sBLOB || name == sBINARY ||
          name == sVARBINARY || name == sBYTES then
    .BYTES
  else if name == sJSON || name == sJSONB then
    .JSON
  else if name == sENUM then
    .ENUM
  else
    .TEXT

/-- Reference specification of `schema.odin:normalize`. -/
def schemaNormalizeSpec (t : OdinString) : schema_Type :=
  let u := asciiToUpperStr (odinStringTrimSpace t)
  let name :=
    match firstByteIndex u (40 : U8) with
    | some openIdx => odinStringTrimRightSpace (u.extract 0 openIdx)
    | none => u
  classifyTypeName name

/-- Pure ASCII case-insensitive equality matching `odinStringEqualFold` on ASCII inputs. -/
def asciiEqualFold (u v : OdinString) : Bool :=
  u.size == v.size && odinAsciiEqualFoldAux u v 0 u.size

/-- Reference specification of `catalog.odin:information_schema_column`. -/
def informationSchemaColumnSpec (name data_type null_flag : OdinString) : schema_Column :=
  { name := name, typ := schemaNormalizeSpec data_type,
    nullable := asciiEqualFold (odinStringTrimSpace null_flag) sYES }

/-- Reference specification of `catalog.odin:constraint_kind`. -/
def constraintKindSpec (constraint_type : OdinString) : schema_Key_Kind × OdinBool :=
  let t := odinStringTrimSpace constraint_type
  if asciiEqualFold t sPRIMARY_KEY then (.PRIMARY, true)
  else if asciiEqualFold t sUNIQUE then (.UNIQUE, true)
  else if asciiEqualFold t sFOREIGN_KEY then (.FOREIGN, true)
  else (.PRIMARY, false)

/-! ## Concrete golden & fix-correctness witnesses -/

def wColId : OdinString := #[105, 100]
def wUsers : OdinString := #[117, 115, 101, 114, 115]
def wUserQuote : OdinString := #[111, 39, 114, 101, 105, 108, 108, 121]
def wUserQuoteEsc : OdinString := #[111, 39, 39, 114, 101, 105, 108, 108, 121]
def wMysqlBackslashPayload : OdinString := #[92, 39, 32, 79, 82, 32, 49, 61, 49, 32, 45, 45, 32]
def wMysqlBackslashFixed : OdinString := #[92, 92, 39, 39, 32, 79, 82, 32, 49, 61, 49, 32, 45, 45, 32]
def wNulTable : OdinString := #[117, 115, 101, 114, 115, 0, 39]
def wNulTableFixed : OdinString := #[117, 115, 101, 114, 115, 39, 39]
def wYesLower : OdinString := #[121, 101, 115]
def wYesMixed : OdinString := #[89, 101, 115]
def wYesSpaced : OdinString := #[32, 89, 69, 83, 32]
def wVarchar255 : OdinString := #[118, 97, 114, 99, 104, 97, 114, 40, 50, 53, 53, 41]
def wNumeric10_2 : OdinString := #[32, 32, 78, 117, 109, 101, 114, 105, 99, 32, 40, 49, 48, 44, 32, 50, 41, 32, 32]
def wInt11 : OdinString := #[105, 110, 116, 40, 49, 49, 41]
def wDoublePrecLower : OdinString := #[100, 111, 117, 98, 108, 101, 32, 112, 114, 101, 99, 105, 115, 105, 111, 110]
def wTimestampTz : OdinString := #[116, 105, 109, 101, 115, 116, 97, 109, 112, 40, 54, 41, 32, 119, 105, 116, 104, 32, 116, 105, 109, 101, 32, 122, 111, 110, 101]
def wIntUnsigned : OdinString := #[105, 110, 116, 32, 117, 110, 115, 105, 103, 110, 101, 100]
def wBigintUnsigned : OdinString := #[98, 105, 103, 105, 110, 116, 32, 117, 110, 115, 105, 103, 110, 101, 100]
def wMediumint : OdinString := #[109, 101, 100, 105, 117, 109, 105, 110, 116]
def wInt32 : OdinString := #[105, 110, 116, 51, 50]
def wUint64 : OdinString := #[117, 105, 110, 116, 54, 52]
def wPrimaryKeyLower : OdinString := #[112, 114, 105, 109, 97, 114, 121, 32, 107, 101, 121]

end TinyQueryVerified.Stage23CatalogSpec
