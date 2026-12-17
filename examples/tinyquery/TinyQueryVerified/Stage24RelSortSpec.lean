import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24RelSortCaptured

open LeadinTrusted
open TinyQueryVerified.Stage24RelSortCaptured

namespace TinyQueryVerified.Stage24RelSortSpec

def kindOrd : Kind → I64
  | .NULL => 0
  | .INT => 1
  | .FLOAT => 2
  | .BOOL => 3
  | .STRING => 4

def nullCell : Cell := { kind := .NULL }
def intCell (v : I64) : Cell := { kind := .INT, i := v }
def floatCell (v : OdinFloat64) : Cell := { kind := .FLOAT, f := v }
def boolCell (v : OdinBool) : Cell := { kind := .BOOL, b := v }
def strCell (v : OdinString) : Cell := { kind := .STRING, s := v }

/-- Reference specification of `eval.odin:order_cmp`. -/
def orderCmpSpec (a b : Cell) : I64 :=
  if a.kind == .NULL || b.kind == .NULL then
    if a.kind == b.kind then (0 : I64)
    else if a.kind == .NULL then (-1 : I64) else (1 : I64)
  else if a.kind == .INT && b.kind == .INT then
    if a.i < b.i then (-1 : I64) else if a.i > b.i then (1 : I64) else (0 : I64)
  else if (a.kind == .INT || a.kind == .FLOAT) && (b.kind == .INT || b.kind == .FLOAT) then
    let af := if a.kind == .FLOAT then a.f else i64ToF64 a.i
    let bf := if b.kind == .FLOAT then b.f else i64ToF64 b.i
    if af < bf then (-1 : I64) else if af > bf then (1 : I64) else (0 : I64)
  else if a.kind == .STRING && b.kind == .STRING then
    odinStringCompare a.s b.s
  else if a.kind == .BOOL && b.kind == .BOOL then
    boolToI64 a.b - boolToI64 b.b
  else
    kindOrd a.kind - kindOrd b.kind

/-- Reference specification of `rel_sort.odin:cell_order_less`. -/
def cellOrderLessSpec (x y : Cell) (desc nulls_first : Bool) : Bool × Bool :=
  if x.kind == .NULL || y.kind == .NULL then
    if x.kind == y.kind then (false, false)
    else (if x.kind == .NULL then nulls_first else !nulls_first, true)
  else
    let c := orderCmpSpec x y
    if c != (0 : I64) then
      (if desc then decide (c > (0 : I64)) else decide (c < (0 : I64)), true)
    else
      (false, false)

/-- Reference specification of `core:strings.has_suffix`. -/
def hasSuffixSpec (s suffix : OdinString) : Bool :=
  if s.size ≥ suffix.size then
    s.extract (s.size - suffix.size) s.size == suffix
  else false

/-- Last index of byte `46` (`'.'`) in `s`, structurally recursive. -/
def lastDotIndexAux (s : OdinString) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if h : k < s.size then
      if s[k]'h == (46 : U8) then some k
      else lastDotIndexAux s k
    else lastDotIndexAux s k

def lastDotIndex (s : OdinString) : Option Nat :=
  lastDotIndexAux s s.size

/-- Reference specification of `rel_group.odin:last_segment`. -/
def lastSegmentSpec (name : OdinString) : OdinString :=
  match lastDotIndex name with
  | some idx => name.extract (idx + 1) name.size
  | none => name

/-- First index of exact match `names[i] == name`, if any. -/
def findExactAux (names : OdinSlice OdinString) (name : OdinString) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < names.size then
      if names[i]'h == name then some i
      else findExactAux names name (i + 1) rem
    else none

/-- Unique index `i` where `names[i]` ends with `'.' ++ name` (returns `-1` on 0 or ≥2 matches). -/
def isDotSuffix (n name : OdinString) : Bool :=
  if h : n.size > name.size then
    hasSuffixSpec n name && (n[n.size - name.size - 1]'(by omega) == (46 : U8))
  else false

def findSuffixAux (names : OdinSlice OdinString) (name : OdinString) (i : Nat) (found : Int64) : Nat → Int64
  | 0 => found
  | rem + 1 =>
    if h : i < names.size then
      if isDotSuffix (names[i]'h) name then
        if found >= (0 : I64) then (-1 : I64)
        else findSuffixAux names name (i + 1) (Int64.ofInt i) rem
      else findSuffixAux names name (i + 1) found rem
    else found

/-- Whether `name` contains byte `46` (`'.'`). -/
def hasDotAux (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h == (46 : U8) then true
      else hasDotAux s (i + 1) rem
    else false

def hasDot (s : OdinString) : Bool :=
  hasDotAux s 0 s.size

/-- Reference specification of `eval.odin:find`. -/
def findSpec (names : OdinSlice OdinString) (name : OdinString) : I64 :=
  match findExactAux names name 0 names.size with
  | some i => Int64.ofInt i
  | none =>
    if hasDot name then (-1 : I64)
    else findSuffixAux names name 0 (-1 : I64) names.size

/-- Unique index `i` where `names[i] == bare` (returns `-1` on 0 or ≥2 matches). -/
def findUniqueBareAux (names : OdinSlice OdinString) (bare : OdinString) (i : Nat) (found : Int64) : Nat → Int64
  | 0 => found
  | rem + 1 =>
    if h : i < names.size then
      if names[i]'h == bare then
        if found >= (0 : I64) then (-1 : I64)
        else findUniqueBareAux names bare (i + 1) (Int64.ofInt i) rem
      else findUniqueBareAux names bare (i + 1) found rem
    else found

/-- Pure check that every byte in `s[i ..< i + rem]` is an ASCII decimal digit `'0'..'9'`. -/
def isAllAsciiDigitsAux (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h < (48 : U8) || s[i]'h > (57 : U8) then false
      else isAllAsciiDigitsAux s (i + 1) rem
    else true

/-- Pure check that `s` is non-empty and consists solely of ASCII decimal digits `'0'..'9'`. -/
def isAllAsciiDigits (s : OdinString) : Bool :=
  decide (s.size > 0) && isAllAsciiDigitsAux s 0 s.size

/-- Pure decimal parse specification matching `odinStrconvParseInt name 10`. -/
def parsePos10 (name : OdinString) : I64 × Bool :=
  if name.size == 0 then ((0 : I64), false)
  else
    let (neg, start) : Bool × Nat :=
      if h : 1 < name.size then
        if name[0] == (45 : U8) then (true, 1)
        else if name[0] == (43 : U8) then (false, 1)
        else (false, 0)
      else (false, 0)
    odinParseIntLoop name 10 neg start 0 0 (name.size - start)

/-- Reference specification of `rel_sort.odin:find_col_or_pos`. -/
def findColOrPosSpec (names : OdinSlice OdinString) (name : OdinString) : I64 :=
  let j := findSpec names name
  if j >= (0 : I64) then j
  else
    let bare := lastSegmentSpec name
    let bareFound :=
      if bare != name then findUniqueBareAux names bare 0 (-1 : I64) names.size
      else (-1 : I64)
    if bareFound >= (0 : I64) then bareFound
    else if isAllAsciiDigits name then
      let (pos, ok) := parsePos10 name
      if ok && pos >= (1 : I64) && pos.toInt ≤ (names.size : Int) then
        pos - (1 : I64)
      else (-1 : I64)
    else (-1 : I64)

/-- Concrete witnesses for bug proofs in `rel_sort.odin` / `eval.odin`. -/
def wA : OdinString := #[97] -- "a"
def wB : OdinString := #[98] -- "b"
def wId : OdinString := #[105, 100] -- "id"
def wAge : OdinString := #[97, 103, 101] -- "age"
def wAgeUpper : OdinString := #[65, 71, 69] -- "AGE"
def wAId : OdinString := #[97, 46, 105, 100] -- "a.id"
def wBId : OdinString := #[98, 46, 105, 100] -- "b.id"
def wTId : OdinString := #[116, 46, 105, 100] -- "t.id"
def wWrongId : OdinString := #[119, 114, 111, 110, 103, 46, 105, 100] -- "wrong.id"
def wLeadingDotId : OdinString := #[46, 105, 100] -- ".id"
def wTrailingDotT : OdinString := #[116, 46] -- "t."
def wPlus1 : OdinString := #[43, 49] -- "+1"
def wUnder1 : OdinString := #[95, 49] -- "_1"
def wOneUnderZero : OdinString := #[49, 95, 48] -- "1_0"
def wSpaced1 : OdinString := #[32, 49, 32] -- " 1 "
def wOne : OdinString := #[49] -- "1"
def wT1 : OdinString := #[116, 46, 49] -- "t.1"
def wU1 : OdinString := #[117, 46, 49] -- "u.1"
def wTenCols : OdinSlice OdinString :=
  #[wA, wB, wId, wAge, wA, wB, wId, wAge, wA, wB]

end TinyQueryVerified.Stage24RelSortSpec
