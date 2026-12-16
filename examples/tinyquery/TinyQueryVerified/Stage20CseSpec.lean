import LeadinTrusted.Semantics
import TinyQueryVerified.Stage20CseCaptured

namespace TinyQueryVerified.Stage20CseSpec

open LeadinTrusted

/-- Pure ASCII byte string predicate (all bytes `< 128`). -/
def isAsciiString (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), (s[i]'hi) < (128 : U8)

/-- ASCII lowercase mapping on a single byte. -/
def asciiLowerByte (b : U8) : U8 :=
  if b >= (65 : U8) && b <= (90 : U8) then b + (32 : U8) else b

/-- ASCII uppercase mapping on a single byte. -/
def asciiUpperByte (b : U8) : U8 :=
  if b >= (97 : U8) && b <= (122 : U8) then b - (32 : U8) else b

/-- Convert all ASCII uppercase letters in `s` to lowercase. -/
def toLowerAscii (s : OdinString) : OdinString :=
  s.map asciiLowerByte

/-- Convert all ASCII lowercase letters in `s` to uppercase. -/
def toUpperAscii (s : OdinString) : OdinString :=
  s.map asciiUpperByte

/-- Case-insensitive ASCII byte equality. -/
def asciiCaseEq (u v : OdinString) : Bool :=
  if u.size != v.size then false
  else odinAsciiEqualFoldAux u v 0 u.size

/-- The 14 certified pure scalar functions in `uop/cse.odin:is_pure_func`. -/
def pureFuncNames : List OdinString := [
  #[(76 : U8), 79, 87, 69, 82],                                                             -- LOWER
  #[(85 : U8), 80, 80, 69, 82],                                                             -- UPPER
  #[(76 : U8), 69, 78, 71, 84, 72],                                                         -- LENGTH
  #[(83 : U8), 84, 82, 76, 69, 78],                                                         -- STRLEN
  #[(83 : U8), 85, 66, 83, 84, 82],                                                         -- SUBSTR
  #[(83 : U8), 85, 66, 83, 84, 82, 73, 78, 71],                                             -- SUBSTRING
  #[(82 : U8), 69, 80, 76, 65, 67, 69],                                                     -- REPLACE
  #[(84 : U8), 82, 73, 77],                                                                 -- TRIM
  #[(65 : U8), 66, 83],                                                                     -- ABS
  #[(82 : U8), 79, 85, 78, 68],                                                             -- ROUND
  #[(69 : U8), 88, 84, 82, 65, 67, 84],                                                     -- EXTRACT
  #[(68 : U8), 65, 84, 69, 95, 84, 82, 85, 78, 67],                                         -- DATE_TRUNC
  #[(82 : U8), 69, 71, 69, 88, 80, 95, 82, 69, 80, 76, 65, 67, 69],                         -- REGEXP_REPLACE
  #[(82 : U8), 69, 71, 69, 88, 80, 95, 77, 65, 84, 67, 72, 69, 83]                          -- REGEXP_MATCHES
]

/-- The 5 certified deterministic SQL aggregates in `uop/cse.odin:is_core_agg`. -/
def coreAggNames : List OdinString := [
  #[(67 : U8), 79, 85, 78, 84], -- COUNT
  #[(83 : U8), 85, 77],         -- SUM
  #[(65 : U8), 86, 71],         -- AVG
  #[(77 : U8), 73, 78],         -- MIN
  #[(77 : U8), 65, 88]          -- MAX
]

/-- Exact specification of `cse.is_pure_func` on ASCII inputs. -/
def isPureFuncSpec (name : OdinString) : Bool :=
  pureFuncNames.any (fun n => asciiCaseEq name n)

/-- Exact specification of `cse.is_core_agg` on ASCII inputs. -/
def isCoreAggSpec (name : OdinString) : Bool :=
  coreAggNames.any (fun n => asciiCaseEq name n)

/-- Valid ASCII identifier start byte: `[a-zA-Z_]`. -/
def isIdentStart (b : U8) : Bool :=
  ((b >= (97 : U8)) && (b <= (122 : U8))) ||
  ((b >= (65 : U8)) && (b <= (90 : U8))) ||
  (b == (95 : U8))

/-- Valid ASCII identifier continuation byte: `[a-zA-Z0-9_]`. -/
def isIdentCont (b : U8) : Bool :=
  isIdentStart b || ((b >= (48 : U8)) && (b <= (57 : U8)))

/-- Propositional specification of `cse.is_ident_name`. -/
def isIdentNameProp (s : OdinString) : Prop :=
  ∃ h : 0 < s.size,
    isIdentStart (s[0]'h) = true ∧
    ∀ i (hi : i < s.size), 1 ≤ i → isIdentCont (s[i]'hi) = true

/-- Boolean specification of `cse.is_ident_name`. -/
def isIdentContFrom (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < s.size then
      if isIdentCont (s[i]'h) then isIdentContFrom s (i + 1) rem else false
    else true

def isIdentNameSpec (s : OdinString) : Bool :=
  if h : 0 < s.size then
    if isIdentStart (s[0]'h) then isIdentContFrom s 1 (s.size - 1) else false
  else false

end TinyQueryVerified.Stage20CseSpec
