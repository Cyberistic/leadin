import LeadinTrusted.Semantics
import LeadinTrusted.IEEE754
import TinyQueryVerified.Stage30CutBeamCaptured

open LeadinTrusted
open TinyQueryVerified.Stage30CutBeamCaptured

namespace TinyQueryVerified.Stage30CutBeamSpec

/-- Clamp non-negative finite field (`rtt_ms`): rejects `< 0`, `NaN`, and `±Inf`. -/
def clampNonNegFinite (x d : OdinFloat64) : OdinFloat64 :=
  if (!decide (x >= (0.0 : OdinFloat64))) || odinFloatIsInf x (0 : I64) then d else x

/-- Clamp strictly positive finite field: rejects `<= 0`, `NaN`, and `±Inf`. -/
def clampPosFinite (x d : OdinFloat64) : OdinFloat64 :=
  if (!decide (x > (0.0 : OdinFloat64))) || odinFloatIsInf x (0 : I64) then d else x

/-- Exact specification of patched `cut_beam.odin:normalize_cut_cost`. -/
def normalizeCutCostSpec (c : Cut_Cost_Model) : Cut_Cost_Model := {
  rtt_ms              := clampNonNegFinite c.rtt_ms (0.0 : OdinFloat64)
  stmt_plan_ms        := clampPosFinite c.stmt_plan_ms (0.08 : OdinFloat64)
  json_pack_ms        := clampPosFinite c.json_pack_ms (0.25 : OdinFloat64)
  mqo_scan_save_ms    := clampPosFinite c.mqo_scan_save_ms (0.80 : OdinFloat64)
  entity_pool_save_ms := clampPosFinite c.entity_pool_save_ms (0.40 : OdinFloat64)
  parallel_wire       := c.parallel_wire
}

/-- Default clamped `Cut_Cost_Model` emitted when every numeric field is NaN / `±Inf` / invalid. -/
def defaultCutCostModel (pw : OdinBool) : Cut_Cost_Model := {
  rtt_ms              := (0.0 : OdinFloat64)
  stmt_plan_ms        := (0.08 : OdinFloat64)
  json_pack_ms        := (0.25 : OdinFloat64)
  mqo_scan_save_ms    := (0.80 : OdinFloat64)
  entity_pool_save_ms := (0.40 : OdinFloat64)
  parallel_wire       := pw
}

/-- IEEE-754 finite-number comparison laws against `0.0` and the four positive default constants
used by `normalize_cut_cost`, plus total-preorder laws needed for `slice.sort_by` SWO. -/
structure CutCostFloatLaws (Finite : OdinFloat64 → Prop) : Prop where
  not_inf     : ∀ a, Finite a → a.isInf = false
  ge_iff_not_lt : ∀ a b, Finite a → Finite b → ((a >= b) ↔ ¬(a < b))
  gt_iff_lt   : ∀ a b : OdinFloat64, (a > b) ↔ (b < a)
  lt_irrefl   : ∀ a, Finite a → ¬(a < a)
  lt_asym     : ∀ a b, Finite a → Finite b → a < b → ¬(b < a)
  lt_trans    : ∀ a b c, Finite a → Finite b → Finite c → a < b → b < c → a < c
  eq_refl     : ∀ a, Finite a → (a == a) = true
  eq_symm     : ∀ a b, Finite a → Finite b → (a == b) = true → (b == a) = true
  eq_trans    : ∀ a b c, Finite a → Finite b → Finite c → (a == b) = true → (b == c) = true → (a == c) = true
  lt_of_eq_l  : ∀ a b c, Finite a → Finite b → Finite c → (a == b) = true → b < c → a < c
  lt_of_eq_r  : ∀ a b c, Finite a → Finite b → Finite c → a < b → (b == c) = true → a < c
  lt_not_eq   : ∀ a b, Finite a → Finite b → a < b → (a == b) = false
  trichotomy  : ∀ a b, Finite a → Finite b → a < b ∨ (a == b) = true ∨ b < a
  finite_of_ge_zero_not_inf : ∀ x, x >= (0.0 : OdinFloat64) → x.isInf = false → Finite x
  finite_of_gt_zero_not_inf : ∀ x, x > (0.0 : OdinFloat64) → x.isInf = false → Finite x
  finite_zero : Finite (0.0 : OdinFloat64)
  finite_plan : Finite (0.08 : OdinFloat64)
  finite_json : Finite (0.25 : OdinFloat64)
  finite_mqo  : Finite (0.80 : OdinFloat64)
  finite_pool : Finite (0.40 : OdinFloat64)
  pos_plan    : (0.0 : OdinFloat64) < (0.08 : OdinFloat64)
  pos_json    : (0.0 : OdinFloat64) < (0.25 : OdinFloat64)
  pos_mqo     : (0.0 : OdinFloat64) < (0.80 : OdinFloat64)
  pos_pool    : (0.0 : OdinFloat64) < (0.40 : OdinFloat64)

/-- IEEE-754 NaN comparison predicate: unordered against every `f64`. -/
def FloatIsNaN (x : OdinFloat64) : Prop :=
  ∀ y : OdinFloat64,
    ¬(x < y) ∧ ¬(y < x) ∧ ¬(x <= y) ∧ ¬(y <= x) ∧ ¬(x >= y) ∧ ¬(x > y) ∧
    (x == y) = false ∧ (y == x) = false

/-- IEEE-754 infinity predicate (`+Inf` or `-Inf`). -/
def FloatIsInf (x : OdinFloat64) : Prop :=
  x.isInf = true

/-- Exact model of the comparator passed to `slice.sort_by` at `uop/cut_beam.odin:236-240`:
```odin
if a.est_latency_ms != b.est_latency_ms { return a.est_latency_ms < b.est_latency_ms }
if a.est_rtts != b.est_rtts { return a.est_rtts < b.est_rtts }
return a.mode < b.mode
``` -/
structure CutFinalistModel where
  est_latency_ms : OdinFloat64
  est_rtts       : I64
  mode           : U8

def cutFinalistLess (a b : CutFinalistModel) : Bool :=
  if a.est_latency_ms != b.est_latency_ms then decide (a.est_latency_ms < b.est_latency_ms)
  else if a.est_rtts != b.est_rtts then decide (a.est_rtts < b.est_rtts)
  else decide (a.mode < b.mode)

end TinyQueryVerified.Stage30CutBeamSpec
