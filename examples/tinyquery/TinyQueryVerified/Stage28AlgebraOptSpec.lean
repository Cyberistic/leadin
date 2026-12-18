import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28AlgebraOptCaptured

namespace TinyQueryVerified.Stage28AlgebraOptSpec

open LeadinTrusted
open TinyQueryVerified.Stage28AlgebraOptCaptured

/-- Exact specification of `algebra_opt.is_safe_const_val`:
    non-nil `Expr` whose `kind` is `CONST_INT`, `CONST_FLOAT`, or `CONST_BOOL`
    (explicitly excluding `CONST_STR`, `NULL`, `CONST_PARAM`, `COLUMN`, etc.). -/
def isSafeConstValSpec (e : Option Expr) : Bool :=
  match e with
  | none => false
  | some ex =>
    match ex.kind with
    | .CONST_INT | .CONST_FLOAT | .CONST_BOOL => true
    | _ => false

/-- Exact suffix-match specification for `core:strings.has_suffix`. -/
def hasSuffixSpec (s suffix : OdinString) : Bool :=
  if s.size ≥ suffix.size then
    s.extract (s.size - suffix.size) s.size == suffix
  else false

/-- Index of the last occurrence of byte `c` in `s`, if any. -/
def lastByteIndexAux (s : OdinString) (c : U8) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    if h : n < s.size then
      if s[n]'h == c then some n
      else lastByteIndexAux s c n
    else lastByteIndexAux s c n

def lastByteIndex (s : OdinString) (c : U8) : Option Nat :=
  lastByteIndexAux s c s.size

/-- True iff byte `c` does not appear anywhere in `s`. -/
def hasNoByte (s : OdinString) (c : U8) : Prop :=
  ∀ i (hi : i < s.size), s[i]'hi ≠ c

/-- Exact specification of `shape.last_segment`: substring after the last `'.'` (46), or `s`. -/
def lastSegmentSpec (s : OdinString) : OdinString :=
  match lastByteIndex s (46 : U8) with
  | some i => s.extract (i + 1) s.size
  | none => s

/-- Exact specification of `algebra_opt.col_matches_name`:
    identical strings, OR equal last `.`-segment when at least one side has no `'.'`. -/
def colMatchesNameSpec (specCol target : OdinString) : Bool :=
  if specCol == target then true
  else (lastSegmentSpec specCol == lastSegmentSpec target) &&
    (!(specCol.contains (46 : U8)) || !(target.contains (46 : U8)))

/-- Every byte of `s` is 7-bit ASCII (`< 128`). -/
def isAsciiBytes (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), s[i]'hi < (128 : U8)

/-- ASCII uppercase mapping matching `strings.to_upper` on ASCII inputs. -/
def asciiUpperSpec (s : OdinString) : OdinString :=
  (s.toList.map odinAsciiToUpper).toArray

def sufNullsFirst : OdinString := #[(32 : U8), 78, 85, 76, 76, 83, 32, 70, 73, 82, 83, 84]
def sufNullsLast  : OdinString := #[(32 : U8), 78, 85, 76, 76, 83, 32, 76, 65, 83, 84]
def sufDesc       : OdinString := #[(32 : U8), 68, 69, 83, 67]
def sufAsc        : OdinString := #[(32 : U8), 65, 83, 67]

/-- One iteration of `algebra_opt.sort_term_col`'s trailing-modifier stripping loop.
    Returns `some s'` if a trailing `" NULLS FIRST"`, `" NULLS LAST"`, `" DESC"`, or `" ASC"`
    was stripped and trimmed, or `none` if the loop breaks. -/
def sortTermColStep (s : OdinString) : Option OdinString :=
  let u := asciiUpperSpec s
  if hasSuffixSpec u sufNullsFirst then
    some (odinStringTrimSpace (s.extract 0 (s.size - 12)))
  else if hasSuffixSpec u sufNullsLast then
    some (odinStringTrimSpace (s.extract 0 (s.size - 11)))
  else if hasSuffixSpec u sufDesc then
    some (odinStringTrimSpace (s.extract 0 (s.size - 5)))
  else if hasSuffixSpec u sufAsc then
    some (odinStringTrimSpace (s.extract 0 (s.size - 4)))
  else
    none

/-- Fuel-indexed loop model of `algebra_opt.sort_term_col`. -/
def sortTermColLoop : Nat → OdinString → Result OdinString
  | 0, _ => .ub "loop fuel exhausted"
  | fuel + 1, s =>
    match sortTermColStep s with
    | some s' => sortTermColLoop fuel s'
    | none => .ok s

/-- Exact fuel-indexed specification of `algebra_opt.sort_term_col`. -/
def sortTermColSpec (fuel : Nat) (spec : OdinString) : Result OdinString :=
  sortTermColLoop fuel (odinStringTrimSpace spec)

/-- Total (fuel-free) fixpoint specification of `algebra_opt.sort_term_col`
    using the exact termination bound `s.size / 4 + 1` steps. -/
def sortTermColTotalAux : Nat → OdinString → OdinString
  | 0, s => s
  | n + 1, s =>
    match sortTermColStep s with
    | some s' => sortTermColTotalAux n s'
    | none => s

def sortTermColTotal (spec : OdinString) : OdinString :=
  let s0 := odinStringTrimSpace spec
  sortTermColTotalAux (s0.size / 4 + 1) s0

/-- Concrete ASCII byte witnesses for bug & golden-vector proofs (100% kernel-reducible). -/
abbrev wEmpty        : OdinString := #[]
abbrev wDot          : OdinString := #[(46 : U8)]
abbrev wTDot         : OdinString := #[(116 : U8), 46]
abbrev wId           : OdinString := #[(105 : U8), 100]
abbrev wIdUpper      : OdinString := #[(73 : U8), 68]
abbrev wDotId        : OdinString := #[(46 : U8), 105, 100]
abbrev wSpaceId      : OdinString := #[(32 : U8), 105, 100]
abbrev wT1Id         : OdinString := #[(116 : U8), 49, 46, 105, 100]
abbrev wT2Id         : OdinString := #[(116 : U8), 50, 46, 105, 100]
abbrev wTIdUpper     : OdinString := #[(116 : U8), 46, 73, 68]
abbrev wX            : OdinString := #[(120 : U8)]
abbrev wXTabAsc      : OdinString := #[(120 : U8), 9, 65, 83, 67]
abbrev wXTabDesc     : OdinString := #[(120 : U8), 9, 68, 69, 83, 67]
abbrev wXTabNF       : OdinString := #[(120 : U8), 9, 78, 85, 76, 76, 83, 32, 70, 73, 82, 83, 84]
abbrev wXTwoSpNF     : OdinString := #[(120 : U8), 32, 78, 85, 76, 76, 83, 32, 32, 70, 73, 82, 83, 84]
abbrev wXTabNL       : OdinString := #[(120 : U8), 32, 78, 85, 76, 76, 83, 9, 76, 65, 83, 84]
abbrev wXAscDesc     : OdinString := #[(120 : U8), 32, 65, 83, 67, 32, 68, 69, 83, 67]
abbrev wXNlDesc      : OdinString := #[(120 : U8), 32, 78, 85, 76, 76, 83, 32, 76, 65, 83, 84, 32, 68, 69, 83, 67]
abbrev wIdDescNlPad  : OdinString := #[(32 : U8), 32, 105, 100, 32, 32, 32, 100, 101, 115, 99, 32, 32, 32, 110, 117, 108, 108, 115, 32, 108, 97, 115, 116, 32, 32]
abbrev wTTsAscNf     : OdinString := #[(116 : U8), 46, 116, 115, 32, 97, 115, 99, 32, 110, 117, 108, 108, 115, 32, 102, 105, 114, 115, 116]
abbrev wTTs          : OdinString := #[(116 : U8), 46, 116, 115]
abbrev wBareDesc     : OdinString := #[(68 : U8), 69, 83, 67]

end TinyQueryVerified.Stage28AlgebraOptSpec
