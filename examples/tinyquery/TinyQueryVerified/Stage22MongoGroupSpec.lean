import LeadinTrusted.Semantics
import TinyQueryVerified.Stage22MongoGroupCaptured

open LeadinTrusted
open TinyQueryVerified.Stage22MongoGroupCaptured

namespace TinyQueryVerified.Stage22MongoGroupSpec

/-- Canonical byte strings used by `mongo_group.odin`. -/
def sCOUNT      : OdinString := #[67, 79, 85, 78, 84]
def sSUM        : OdinString := #[83, 85, 77]
def sMIN        : OdinString := #[77, 73, 78]
def sMAX        : OdinString := #[77, 65, 88]
def sAVG        : OdinString := #[65, 86, 71]
def sAS         : OdinString := #[32, 65, 83, 32]
def sLParen     : OdinString := #[40]
def sRParen     : OdinString := #[41]
def sStar       : OdinString := #[42]
def sDistinct   : OdinString := #[68, 73, 83, 84, 73, 78, 67, 84]

/-- Whitespace separator accepted after `DISTINCT` (`' '`, `'\t'`, `'\n'`, `'\r'`). -/
def isDistinctSep (b : U8) : Bool :=
  b == (32 : U8) || b == (9 : U8) || b == (10 : U8) || b == (13 : U8)

/-- ASCII-only byte-string predicate (`< 128`). -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Pure `Option Nat` specification of `strings.index(s, sub)`. -/
def firstSubIndexAux (s sub : OdinString) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if i + sub.size ≤ s.size then
      if odinStringMatchAt s sub i sub.size then some i
      else firstSubIndexAux s sub (i + 1) rem
    else none

def firstSubIndex (s sub : OdinString) : Option Nat :=
  if sub.size == 0 then some 0
  else if sub.size > s.size then none
  else firstSubIndexAux s sub 0 (s.size - sub.size + 1)

/-- Pure suffix-match specification for `core:strings.has_suffix`. -/
def hasSuffixSpec (s suffix : OdinString) : Bool :=
  if s.size ≥ suffix.size then
    s.extract (s.size - suffix.size) s.size == suffix
  else
    false

/-- Pure specification of `uop.split_alias`. -/
def splitAliasSpec (name : OdinString) : OdinString × OdinString :=
  match firstSubIndex name sAS with
  | some idx => (name.extract 0 idx, name.extract (idx + 4) name.size)
  | none => (name, #[])

/-- Pure ASCII case-insensitive equality. -/
def asciiEqualFold (u v : OdinString) : Bool :=
  u.size == v.size && odinAsciiEqualFoldAux u v 0 u.size

/-- Pure ASCII uppercase conversion (kernel-reducible via `List.map`). -/
def asciiToUpperStr (s : OdinString) : OdinString :=
  (s.toList.map odinAsciiToUpper).toArray

/-- Pure specification of `is_aggregate_name`. -/
def isAggregateNameSpec (name : OdinString) : Bool :=
  asciiEqualFold name sCOUNT || asciiEqualFold name sSUM ||
  asciiEqualFold name sMIN || asciiEqualFold name sMAX ||
  asciiEqualFold name sAVG

/-- Pure specification of `is_call_text`. -/
def isCallTextSpec (name : OdinString) : Bool :=
  match firstSubIndex name sLParen with
  | some i => i > 0
  | none => false

/-- Pure specification of the `DISTINCT` prefix check inside `parse_agg`. -/
def parseDistinctSpec (inner0 : OdinString) : Option (OdinString × Bool) :=
  if hge8 : 8 ≤ inner0.size then
    if asciiEqualFold (inner0.extract 0 8) sDistinct then
      if heq8 : inner0.size = 8 then
        none
      else
        let sep := inner0[8]'(by omega)
        if isDistinctSep sep then
          some (odinStringTrimSpace (inner0.extract 9 inner0.size), true)
        else
          some (inner0, false)
    else
      some (inner0, false)
  else
    some (inner0, false)

/-- Pure specification of `mongo_group.odin:parse_agg` on ASCII inputs. -/
def parseAggSpec (spec : OdinString) : Agg × Bool :=
  let (expr0, alias0) := splitAliasSpec spec
  let expr := odinStringTrimSpace expr0
  let alias := odinStringTrimSpace alias0
  match firstSubIndex expr sLParen with
  | none => ({}, false)
  | some lp =>
    if lp == 0 || !hasSuffixSpec expr sRParen || firstSubIndex expr sRParen != some (expr.size - 1) then
      ({}, false)
    else
      let fn := asciiToUpperStr (odinStringTrimSpace (expr.extract 0 lp))
      if !isAggregateNameSpec fn then
        ({}, false)
      else
        let inner0 := odinStringTrimSpace (expr.extract (lp + 1) (expr.size - 1))
        match parseDistinctSpec inner0 with
        | none => ({}, false)
        | some (inner, isDistinct) =>
          if inner == #[] then
            ({}, false)
          else
            ({ fn := fn
               col := inner
               expr := expr
               name := if alias != #[] then alias else expr
               star := inner == sStar
               dedupe := isDistinct }, true)

/-- Canonical uppercase aggregate name predicate. -/
def isCanonicalAggFn (fn : OdinString) : Prop :=
  fn = sCOUNT ∨ fn = sSUM ∨ fn = sMIN ∨ fn = sMAX ∨ fn = sAVG

-- Concrete ASCII witnesses for valid aggregates, malformed rejections, and parsing bugs.
def strCountStar        : OdinString := #[67, 79, 85, 78, 84, 40, 42, 41]                                                       -- "COUNT(*)"
def strLowerCountX      : OdinString := #[99, 111, 117, 110, 116, 40, 120, 41]                                                  -- "count(x)"
def strSumAlias         : OdinString := #[83, 85, 77, 40, 97, 109, 116, 41, 32, 65, 83, 32, 116, 111, 116]                      -- "SUM(amt) AS tot"
def strAvgSpaced        : OdinString := #[65, 86, 71, 40, 32, 112, 32, 41]                                                      -- "AVG( p )"
def strMinQual          : OdinString := #[109, 105, 110, 40, 97, 46, 98, 41]                                                    -- "min(a.b)"
def strMaxV             : OdinString := #[77, 65, 88, 40, 118, 41]                                                              -- "MAX(v)"
def strCountDistinctAs  : OdinString := #[67, 79, 85, 78, 84, 40, 68, 73, 83, 84, 73, 78, 67, 84, 32, 117, 41, 32, 65, 83, 32, 110] -- "COUNT(DISTINCT u) AS n"
def strLowerDistinct    : OdinString := #[99, 111, 117, 110, 116, 40, 100, 105, 115, 116, 105, 110, 99, 116, 32, 32, 120, 41]   -- "count(distinct  x)"

-- Malformed inputs.
def strBareCount        : OdinString := #[67, 79, 85, 78, 84]                                                                   -- "COUNT"
def strEmptyParens      : OdinString := #[40, 41]                                                                               -- "()"
def strParenX           : OdinString := #[40, 120, 41]                                                                          -- "(x)"
def strFooX             : OdinString := #[70, 79, 79, 40, 120, 41]                                                              -- "FOO(x)"
def strUnclosedCount    : OdinString := #[67, 79, 85, 78, 84, 40, 120]                                                          -- "COUNT(x"
def strReversedParens   : OdinString := #[67, 79, 85, 78, 84, 41, 120, 40]                                                      -- "COUNT)x("
def strCoalesce         : OdinString := #[67, 79, 65, 76, 69, 83, 67, 69, 40, 97, 44, 98, 41]                                   -- "COALESCE(a,b)"
def strLowerAs          : OdinString := #[67, 79, 85, 78, 84, 40, 120, 41, 32, 97, 115, 32, 99]                                 -- "COUNT(x) as c"

-- Fix-verification witnesses (former Stage 22 bug witnesses).
def strCompoundAgg      : OdinString := #[67, 79, 85, 78, 84, 40, 97, 41, 32, 43, 32, 83, 85, 77, 40, 98, 41]                   -- "COUNT(a) + SUM(b)"
def strSumPlusParen     : OdinString := #[83, 85, 77, 40, 97, 41, 32, 43, 32, 40, 98, 41]                                       -- "SUM(a) + (b)"
def strLeadSpaceCount   : OdinString := #[32, 67, 79, 85, 78, 84, 40, 42, 41]                                                   -- " COUNT(*)"
def strTrailSpaceCount  : OdinString := #[67, 79, 85, 78, 84, 40, 42, 41, 32]                                                   -- "COUNT(*) "
def strDoubleSpaceAs    : OdinString := #[67, 79, 85, 78, 84, 40, 42, 41, 32, 32, 65, 83, 32, 99]                               -- "COUNT(*)  AS c"
def strDistinctTab      : OdinString := #[67, 79, 85, 78, 84, 40, 68, 73, 83, 84, 73, 78, 67, 84, 9, 120, 41]                   -- "COUNT(DISTINCT\tx)"
def strEmptyArgCount    : OdinString := #[67, 79, 85, 78, 84, 40, 41]                                                           -- "COUNT()"
def strDistinctEmpty    : OdinString := #[67, 79, 85, 78, 84, 40, 68, 73, 83, 84, 73, 78, 67, 84, 32, 41]                       -- "COUNT(DISTINCT )"

end TinyQueryVerified.Stage22MongoGroupSpec
