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

/-- Exact specification of `algebra_opt.is_valid_col_name`:
    non-empty, does not start with `'.'` (46), and does not end with `'.'` (46). -/
def isValidColNameSpec (s : OdinString) : Bool :=
  if h : 0 < s.size then
    s[0]'h != (46 : U8) && s[s.size - 1]'(by omega) != (46 : U8)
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
    both sides must be valid column names (non-empty, no leading/trailing `'.'`), and either
    identical OR equal last `.`-segment when at least one side has no `'.'`. -/
def colMatchesNameSpec (specCol target : OdinString) : Bool :=
  if !isValidColNameSpec specCol || !isValidColNameSpec target then false
  else if specCol == target then true
  else (lastSegmentSpec specCol == lastSegmentSpec target) &&
    (!(specCol.contains (46 : U8)) || !(target.contains (46 : U8)))

/-- Every byte of `s` is 7-bit ASCII (`< 128`). -/
def isAsciiBytes (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), s[i]'hi < (128 : U8)

/-- ASCII sort-modifier separator whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`). -/
def isSortSep (b : U8) : Bool :=
  b == (32 : U8) || b == (9 : U8) || b == (10 : U8) || b == (13 : U8)

/-- Pure ASCII case-insensitive equality matching `odinStringEqualFold` on ASCII inputs. -/
def asciiEqualFoldSpec (u v : OdinString) : Bool :=
  if u.size != v.size then false
  else odinAsciiEqualFoldAux u v 0 u.size

/-- Exact specification of `algebra_opt.strip_sort_kw`:
    strips a trailing ASCII case-insensitive keyword preceded by whitespace (`' '`/`'\t'`/`'\n'`/`'\r'`)
    and trims surrounding whitespace. -/
def stripSortKwSpec (s kw : OdinString) : OdinString × Bool :=
  if h : kw.size < s.size then
    let pos := s.size - kw.size
    let sep := s[pos - 1]'(by omega)
    if !isSortSep sep then (s, false)
    else if !asciiEqualFoldSpec (s.extract pos s.size) kw then (s, false)
    else (odinStringTrimSpace (s.extract 0 (pos - 1)), true)
  else (s, false)

abbrev kwFirst : OdinString := #[(70 : U8), 73, 82, 83, 84]
abbrev kwLast  : OdinString := #[(76 : U8), 65, 83, 84]
abbrev kwNulls : OdinString := #[(78 : U8), 85, 76, 76, 83]
abbrev kwDesc  : OdinString := #[(68 : U8), 69, 83, 67]
abbrev kwAsc   : OdinString := #[(65 : U8), 83, 67]

/-- One iteration of `algebra_opt.sort_term_col`'s trailing-modifier stripping loop.
    Returns `some s'` if a trailing `NULLS FIRST`, `NULLS LAST`, `DESC`, or `ASC`
    (separated by any spaces/tabs/newlines) was stripped and trimmed, or `none` if the loop breaks. -/
def sortTermColStep (s : OdinString) : Option OdinString :=
  let r1 := stripSortKwSpec s kwFirst
  let b1 := stripSortKwSpec r1.1 kwNulls
  if r1.2 && b1.2 then some b1.1
  else
    let r2 := stripSortKwSpec s kwLast
    let b2 := stripSortKwSpec r2.1 kwNulls
    if r2.2 && b2.2 then some b2.1
    else
      let b3 := stripSortKwSpec s kwDesc
      if b3.2 then some b3.1
      else
        let b4 := stripSortKwSpec s kwAsc
        if b4.2 then some b4.1
        else none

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

/-- Concrete ASCII byte witnesses for post-fix safety & golden-vector proofs (100% kernel-reducible). -/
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
abbrev wXMixedWS     : OdinString := #[(120 : U8), 9, 68, 69, 83, 67, 9, 78, 85, 76, 76, 83, 9, 32, 32, 70, 73, 82, 83, 84]
abbrev wXFirstOnly   : OdinString := #[(120 : U8), 32, 70, 73, 82, 83, 84]
abbrev wXAscDesc     : OdinString := #[(120 : U8), 32, 65, 83, 67, 32, 68, 69, 83, 67]
abbrev wXNlDesc      : OdinString := #[(120 : U8), 32, 78, 85, 76, 76, 83, 32, 76, 65, 83, 84, 32, 68, 69, 83, 67]
abbrev wIdDescNlPad  : OdinString := #[(32 : U8), 32, 105, 100, 32, 32, 32, 100, 101, 115, 99, 32, 32, 32, 110, 117, 108, 108, 115, 32, 108, 97, 115, 116, 32, 32]
abbrev wTTsAscNf     : OdinString := #[(116 : U8), 46, 116, 115, 32, 97, 115, 99, 32, 110, 117, 108, 108, 115, 32, 102, 105, 114, 115, 116]
abbrev wTTs          : OdinString := #[(116 : U8), 46, 116, 115]
abbrev wBareDesc     : OdinString := #[(68 : U8), 69, 83, 67]

end TinyQueryVerified.Stage28AlgebraOptSpec
