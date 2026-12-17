import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24GuardCaptured

open LeadinTrusted
open TinyQueryVerified.Stage24GuardCaptured

namespace TinyQueryVerified.Stage24GuardSpec

/-- Reference specification of `guard.odin:default_guard_policy`. -/
def defaultGuardPolicySpec : Guard_Policy :=
  { enabled := true
  , topk := (3 : I64)
  , margin := (0.15 : OdinFloat64)
  , min_seconds := (0.20 : OdinFloat64)
  , budget_mult := (2.0 : OdinFloat64)
  , drift_mult := (1.5 : OdinFloat64)
  , drift_limit := (3 : I64) }

/-- Reference specification of `guard.odin:normalize_guard_policy`. -/
def normalizeGuardPolicySpec (p : Guard_Policy) : Guard_Policy :=
  let topk := if p.topk ≤ (0 : I64) then (3 : I64) else p.topk
  let m0 := if !(decide (p.margin > (0.0 : OdinFloat64))) then (0.15 : OdinFloat64) else p.margin
  let margin := if !(decide (m0 < (1.0 : OdinFloat64))) then (0.95 : OdinFloat64) else m0
  let min_seconds := if !(decide (p.min_seconds ≥ (0.0 : OdinFloat64)) && decide (p.min_seconds ≤ (1e18 : OdinFloat64))) then (0.0 : OdinFloat64) else p.min_seconds
  let budget_mult := if !(decide (p.budget_mult > (0.0 : OdinFloat64)) && decide (p.budget_mult ≤ (1e18 : OdinFloat64))) then (2.0 : OdinFloat64) else p.budget_mult
  let drift_mult := if !(decide (p.drift_mult > (1.0 : OdinFloat64)) && decide (p.drift_mult ≤ (1e18 : OdinFloat64))) then (1.5 : OdinFloat64) else p.drift_mult
  let drift_limit := if p.drift_limit ≤ (0 : I64) then (3 : I64) else p.drift_limit
  { enabled := p.enabled
  , topk := topk
  , margin := margin
  , min_seconds := min_seconds
  , budget_mult := budget_mult
  , drift_mult := drift_mult
  , drift_limit := drift_limit }

/-- Standard IEEE-754 ordering facts for the numeric constants used by `guard.odin`. -/
def StandardGuardFloatOrder : Prop :=
  ((0.15 : OdinFloat64) > (0.0 : OdinFloat64)) ∧
  ((0.15 : OdinFloat64) < (1.0 : OdinFloat64)) ∧
  ((0.95 : OdinFloat64) > (0.0 : OdinFloat64)) ∧
  ((0.95 : OdinFloat64) < (1.0 : OdinFloat64)) ∧
  ((0.0 : OdinFloat64) ≥ (0.0 : OdinFloat64)) ∧
  ((0.0 : OdinFloat64) ≤ (1e18 : OdinFloat64)) ∧
  ((0.20 : OdinFloat64) ≥ (0.0 : OdinFloat64)) ∧
  ((0.20 : OdinFloat64) ≤ (1e18 : OdinFloat64)) ∧
  ((2.0 : OdinFloat64) > (0.0 : OdinFloat64)) ∧
  ((2.0 : OdinFloat64) ≤ (1e18 : OdinFloat64)) ∧
  ((1.5 : OdinFloat64) > (1.0 : OdinFloat64)) ∧
  ((1.5 : OdinFloat64) ≤ (1e18 : OdinFloat64))

/-- IEEE-754 NaN unorderedness property against the guard clamp thresholds. -/
def isNanLike (x : OdinFloat64) : Prop :=
  ¬(x > (0.0 : OdinFloat64)) ∧
  ¬(x < (1.0 : OdinFloat64)) ∧
  ¬(x ≥ (0.0 : OdinFloat64)) ∧
  ¬(x > (1.0 : OdinFloat64)) ∧
  ¬(x ≤ (1e18 : OdinFloat64))

/-- IEEE-754 `+Inf` ordering property against the guard clamp thresholds. -/
def isPosInfLike (x : OdinFloat64) : Prop :=
  (x > (0.0 : OdinFloat64)) ∧
  ¬(x < (1.0 : OdinFloat64)) ∧
  (x ≥ (0.0 : OdinFloat64)) ∧
  (x > (1.0 : OdinFloat64)) ∧
  ¬(x ≤ (1e18 : OdinFloat64))

/-- Exact substring match at byte offset `i`. -/
def matchAtProp (s sub : OdinString) (i : Nat) : Prop :=
  ∃ h : i + sub.size ≤ s.size, ∀ k (hk : k < sub.size), s[i + k]'(by omega) = sub[k]'hk

/-- Existential substring containment predicate. -/
def containsSubstrProp (s sub : OdinString) : Prop :=
  ∃ i, matchAtProp s sub i

/-- Pure boolean substring containment specification (independent of `odinStringIndex`). -/
def matchAtBoolAux (s sub : OdinString) (i k : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h1 : i + k < s.size then
      if h2 : k < sub.size then
        if s[i + k]'h1 == sub[k]'h2 then matchAtBoolAux s sub i (k + 1) rem
        else false
      else true
    else false

def matchAtBool (s sub : OdinString) (i : Nat) : Bool :=
  if i + sub.size ≤ s.size then matchAtBoolAux s sub i 0 sub.size else false

def containsSubstrBoolAux (s sub : OdinString) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if matchAtBool s sub i then true
    else containsSubstrBoolAux s sub (i + 1) rem

def containsSubstrBool (s sub : OdinString) : Bool :=
  if sub.size == 0 then true
  else if sub.size > s.size then false
  else containsSubstrBoolAux s sub 0 (s.size - sub.size + 1)

def sMarkerStmtTimeout : OdinString := #[115, 116, 97, 116, 101, 109, 101, 110, 116, 32, 116, 105, 109, 101, 111, 117, 116]
def sMarkerMaxExec : OdinString := #[109, 97, 120, 105, 109, 117, 109, 32, 115, 116, 97, 116, 101, 109, 101, 110, 116, 32, 101, 120, 101, 99, 117, 116, 105, 111, 110]
def sMarkerExecExceeded : OdinString := #[101, 120, 101, 99, 117, 116, 105, 111, 110, 32, 116, 105, 109, 101, 32, 101, 120, 99, 101, 101, 100, 101, 100]

def wPgTimeout : OdinString := #[69, 82, 82, 79, 82, 58, 32, 99, 97, 110, 99, 101, 108, 105, 110, 103, 32, 115, 116, 97, 116, 101, 109, 101, 110, 116, 32, 100, 117, 101, 32, 116, 111, 32, 115, 116, 97, 116, 101, 109, 101, 110, 116, 32, 116, 105, 109, 101, 111, 117, 116]
def wMysqlMaxExec : OdinString := #[81, 117, 101, 114, 121, 32, 101, 120, 101, 99, 117, 116, 105, 111, 110, 32, 119, 97, 115, 32, 105, 110, 116, 101, 114, 114, 117, 112, 116, 101, 100, 44, 32, 109, 97, 120, 105, 109, 117, 109, 32, 115, 116, 97, 116, 101, 109, 101, 110, 116, 32, 101, 120, 101, 99, 117, 116, 105, 111, 110, 32, 116, 105, 109, 101, 32, 101, 120, 99, 101, 101, 100, 101, 100]
def wMysqlExecExceeded : OdinString := #[69, 82, 82, 79, 82, 32, 51, 48, 50, 52, 58, 32, 101, 120, 101, 99, 117, 116, 105, 111, 110, 32, 116, 105, 109, 101, 32, 101, 120, 99, 101, 101, 100, 101, 100]
def wSyntaxErr : OdinString := #[115, 121, 110, 116, 97, 120, 32, 101, 114, 114, 111, 114]
def wConnRefused : OdinString := #[99, 111, 110, 110, 101, 99, 116, 105, 111, 110, 32, 114, 101, 102, 117, 115, 101, 100]
def wUpperStmtTimeout : OdinString := #[83, 84, 65, 84, 69, 77, 69, 78, 84, 32, 84, 73, 77, 69, 79, 85, 84]
def wTitleStmtTimeout : OdinString := #[83, 116, 97, 116, 101, 109, 101, 110, 116, 32, 84, 105, 109, 101, 111, 117, 116]
def wTitleMaxExec : OdinString := #[77, 97, 120, 105, 109, 117, 109, 32, 83, 116, 97, 116, 101, 109, 101, 110, 116, 32, 69, 120, 101, 99, 117, 116, 105, 111, 110]
def wTitleExecExceeded : OdinString := #[69, 120, 101, 99, 117, 116, 105, 111, 110, 32, 84, 105, 109, 101, 32, 69, 120, 99, 101, 101, 100, 101, 100]
def wSyntaxMentionTimeout : OdinString := #[115, 121, 110, 116, 97, 120, 32, 101, 114, 114, 111, 114, 32, 110, 101, 97, 114, 32, 115, 116, 97, 116, 101, 109, 101, 110, 116, 32, 116, 105, 109, 101, 111, 117, 116]

/-- Pure ASCII predicate for strings accepted by `strings.to_lower`. -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), s[i]'hi < (128 : U8)

/-- Pure ASCII lowercase mapping matching `odinStringToLower`. -/
def asciiToLowerStr (s : OdinString) : OdinString :=
  (s.toList.map odinAsciiToLower).toArray

/-- Reference specification of `guard.odin:is_timeout_error` (boolean, ASCII case-insensitive). -/
def isTimeoutErrorSpec (err : OdinString) : Bool :=
  let low := asciiToLowerStr err
  containsSubstrBool low sMarkerStmtTimeout ||
  containsSubstrBool low sMarkerMaxExec ||
  containsSubstrBool low sMarkerExecExceeded

/-- Propositional specification of `guard.odin:is_timeout_error` (ASCII case-insensitive). -/
def isTimeoutErrorProp (err : OdinString) : Prop :=
  let low := asciiToLowerStr err
  containsSubstrProp low sMarkerStmtTimeout ∨
  containsSubstrProp low sMarkerMaxExec ∨
  containsSubstrProp low sMarkerExecExceeded

end TinyQueryVerified.Stage24GuardSpec
