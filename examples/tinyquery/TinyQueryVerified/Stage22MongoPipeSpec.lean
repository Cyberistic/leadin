import LeadinTrusted.Semantics
import TinyQueryVerified.Stage22MongoPipeCaptured

open LeadinTrusted
open TinyQueryVerified.Stage22MongoPipeCaptured

namespace TinyQueryVerified.Stage22MongoPipeSpec

def sDot        : OdinString := #[46]
def sCOUNT      : OdinString := #[67, 79, 85, 78, 84]
def sSUM        : OdinString := #[83, 85, 77]
def sMIN        : OdinString := #[77, 73, 78]
def sMAX        : OdinString := #[77, 65, 88]
def sAVG        : OdinString := #[65, 86, 71]
def sAS         : OdinString := #[32, 65, 83, 32]
def sLParen     : OdinString := #[40]
def sRParen     : OdinString := #[41]
def sStar       : OdinString := #[42]
def sDistinctSp : OdinString := #[68, 73, 83, 84, 73, 78, 67, 84, 32]

/-- ASCII-only byte-string predicate (`< 128`). -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Absence of a specific byte in an `OdinString`. -/
def hasNoByte (s : OdinString) (b : U8) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj ≠ b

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

/-- Pure `Option Nat` specification of `strings.last_index(s, sub)`. -/
def lastSubIndexAux (s sub : OdinString) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if odinStringMatchAt s sub k sub.size then some k
    else lastSubIndexAux s sub k

def lastSubIndex (s sub : OdinString) : Option Nat :=
  if sub.size == 0 then some s.size
  else if sub.size > s.size then none
  else lastSubIndexAux s sub (s.size - sub.size + 1)

/-- Pure specification of `mongo_expr.odin:qualifier`. -/
def qualifierSpec (name : OdinString) : OdinString :=
  match firstSubIndex name sDot with
  | some i => name.extract 0 i
  | none => #[]

/-- Pure specification of `mongo_pipeline.odin:correlation_sides`. -/
def correlationSidesSpec (lc rc sub_alias : OdinString) : OdinString × OdinString × Bool :=
  let ql := qualifierSpec lc
  let qr := qualifierSpec rc
  let ls := ql == sub_alias
  let rs := qr == sub_alias
  if ls && !rs then (lc, rc, true)
  else if rs && !ls then (rc, lc, true)
  else if !ls && !rs then
    if ql == #[] && qr != #[] then (lc, rc, true)
    else if qr == #[] && ql != #[] then (rc, lc, true)
    else (#[], #[], false)
  else (#[], #[], false)

/-- Pure specification of `parse_subquery.odin:col_key`. -/
def colKeySpec (name : OdinString) : OdinString :=
  match lastSubIndex name sDot with
  | some i => name.extract (i + 1) name.size
  | none => name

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

/-- Pure ASCII uppercase conversion (kernel-reducible). -/
def asciiToUpperStr (s : OdinString) : OdinString :=
  (s.toList.map odinAsciiToUpper).toArray

/-- Pure specification of `is_aggregate_name`. -/
def isAggregateNameSpec (name : OdinString) : Bool :=
  asciiEqualFold name sCOUNT || asciiEqualFold name sSUM ||
  asciiEqualFold name sMIN || asciiEqualFold name sMAX ||
  asciiEqualFold name sAVG

/-- Pure specification of `parse_agg`. -/
def parseAggSpec (spec : OdinString) : Agg × Bool :=
  let (expr, alias) := splitAliasSpec spec
  match firstSubIndex expr sLParen with
  | none => ({}, false)
  | some lp =>
    if lp == 0 || !hasSuffixSpec expr sRParen then
      ({}, false)
    else
      let fn := asciiToUpperStr (odinStringTrimSpace (expr.extract 0 lp))
      if !isAggregateNameSpec fn then
        ({}, false)
      else
        let inner0 := odinStringTrimSpace (expr.extract (lp + 1) (expr.size - 1))
        let isDistinct := inner0.size ≥ 9 && asciiEqualFold (inner0.extract 0 9) sDistinctSp
        let inner := if isDistinct then odinStringTrimSpace (inner0.extract 9 inner0.size) else inner0
        ({ fn := fn
           col := inner
           expr := expr
           name := if alias != #[] then alias else expr
           star := inner == sStar
           dedupe := isDistinct }, true)

/-- Pure specification of `mongo_pipeline.odin:projected_name`. -/
def projectedNameSpec (c : OdinString) : OdinString :=
  let (expr, alias) := splitAliasSpec c
  if alias != #[] then alias
  else
    let (agg, isAgg) := parseAggSpec c
    if isAgg then agg.expr
    else colKeySpec expr

-- Concrete witnesses for `correlation_sides` & `projected_name`.
def strSub          : OdinString := #[115, 117, 98]                                                         -- "sub"
def strSubId        : OdinString := #[115, 117, 98, 46, 105, 100]                                           -- "sub.id"
def strUpperSubId   : OdinString := #[83, 85, 66, 46, 105, 100]                                             -- "SUB.id"
def strOId          : OdinString := #[111, 46, 105, 100]                                                    -- "o.id"
def strId           : OdinString := #[105, 100]                                                             -- "id"
def strLeadDotId    : OdinString := #[46, 105, 100]                                                         -- ".id"
def strTrailDotSub  : OdinString := #[115, 117, 98, 46]                                                     -- "sub."
def strSchemaSubId  : OdinString := #[100, 98, 46, 115, 117, 98, 46, 105, 100]                              -- "db.sub.id"
def strDb           : OdinString := #[100, 98]                                                              -- "db"
def strTAasX        : OdinString := #[116, 46, 97, 32, 65, 83, 32, 120]                                     -- "t.a AS x"
def strTCol         : OdinString := #[116, 46, 99, 111, 108]                                                -- "t.col"
def strCountTId     : OdinString := #[67, 79, 85, 78, 84, 40, 116, 46, 105, 100, 41]                        -- "COUNT(t.id)"
def strCountTIdAs   : OdinString := #[67, 79, 85, 78, 84, 40, 116, 46, 105, 100, 41, 32, 65, 83, 32, 99, 110, 116] -- "COUNT(t.id) AS cnt"
def strCountTIdSp   : OdinString := #[67, 79, 85, 78, 84, 40, 116, 46, 105, 100, 41, 32]                    -- "COUNT(t.id) "
def strCorruptIdSp  : OdinString := #[105, 100, 41, 32]                                                     -- "id) "

end TinyQueryVerified.Stage22MongoPipeSpec
