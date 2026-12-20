import LeadinTrusted.Semantics
import LeadinTrusted.IEEE754
import TinyQueryVerified.Stage30CutBeamCaptured

open LeadinTrusted
open TinyQueryVerified.Stage30CutBeamCaptured

namespace TinyQueryVerified.Stage30CutBeamSpec

/-- Exact specification of `cut_beam.odin:normalize_cut_cost`. -/
def normalizeCutCostSpec (c : Cut_Cost_Model) : Cut_Cost_Model := {
  rtt_ms              := if decide (c.rtt_ms < (0.0 : OdinFloat64)) then (0.0 : OdinFloat64) else c.rtt_ms
  stmt_plan_ms        := if decide (c.stmt_plan_ms <= (0.0 : OdinFloat64)) then (0.08 : OdinFloat64) else c.stmt_plan_ms
  json_pack_ms        := if decide (c.json_pack_ms <= (0.0 : OdinFloat64)) then (0.25 : OdinFloat64) else c.json_pack_ms
  mqo_scan_save_ms    := if decide (c.mqo_scan_save_ms <= (0.0 : OdinFloat64)) then (0.80 : OdinFloat64) else c.mqo_scan_save_ms
  entity_pool_save_ms := if decide (c.entity_pool_save_ms <= (0.0 : OdinFloat64)) then (0.40 : OdinFloat64) else c.entity_pool_save_ms
  parallel_wire       := c.parallel_wire
}

/-- IEEE-754 non-NaN comparison laws against `0.0` and the four positive default constants
used by `normalize_cut_cost`. -/
structure CutCostFloatLaws (Ord : OdinFloat64 → Prop) : Prop where
  le_iff      : ∀ a b, Ord a → Ord b → ((a <= b) ↔ (a < b ∨ (a == b) = true))
  lt_irrefl   : ∀ a, Ord a → ¬(a < a)
  lt_asym     : ∀ a b, Ord a → Ord b → a < b → ¬(b < a)
  eq_refl     : ∀ a, Ord a → (a == a) = true
  eq_symm     : ∀ a b, Ord a → Ord b → (a == b) = true → (b == a) = true
  lt_not_eq   : ∀ a b, Ord a → Ord b → a < b → (a == b) = false
  trichotomy  : ∀ a b, Ord a → Ord b → a < b ∨ (a == b) = true ∨ b < a
  ord_zero    : Ord (0.0 : OdinFloat64)
  ord_plan    : Ord (0.08 : OdinFloat64)
  ord_json    : Ord (0.25 : OdinFloat64)
  ord_mqo     : Ord (0.80 : OdinFloat64)
  ord_pool    : Ord (0.40 : OdinFloat64)
  pos_plan    : (0.0 : OdinFloat64) < (0.08 : OdinFloat64)
  pos_json    : (0.0 : OdinFloat64) < (0.25 : OdinFloat64)
  pos_mqo     : (0.0 : OdinFloat64) < (0.80 : OdinFloat64)
  pos_pool    : (0.0 : OdinFloat64) < (0.40 : OdinFloat64)

/-- IEEE-754 NaN comparison predicate for `Cut_Cost_Model` / `slice.sort_by` bug witnesses. -/
def FloatIsNaN (x : OdinFloat64) : Prop :=
  ∀ y : OdinFloat64,
    ¬(x < y) ∧ ¬(y < x) ∧ ¬(x <= y) ∧ ¬(y <= x) ∧ (x == y) = false ∧ (y == x) = false

/-- IEEE-754 `+Inf` predicate relative to `0.0`: positive, never `< 0.0` or `<= 0.0`. -/
def FloatIsPosInf (x : OdinFloat64) : Prop :=
  ¬(x < (0.0 : OdinFloat64)) ∧ ¬(x <= (0.0 : OdinFloat64)) ∧ (0.0 : OdinFloat64) < x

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
