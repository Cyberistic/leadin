import LeadinTrusted.Semantics
import LeadinTrusted.IEEE754
import TinyQueryVerified.Stage30CutBeamCaptured
import TinyQueryVerified.Stage30CutBeamSpec

open LeadinTrusted
open TinyQueryVerified.Stage30CutBeamCaptured
open TinyQueryVerified.Stage30CutBeamSpec

namespace TinyQueryVerified.Stage30CutBeamProof

/-- Total UB-freedom & exact specification for `cut_beam.odin:normalize_cut_cost`:
for every `Cut_Cost_Model` input (including negative, zero, NaN, or `±Inf` fields),
`normalize_cut_cost c` never produces UB, returns `.ok (normalizeCutCostSpec c)`,
and preserves `parallel_wire` unchanged. -/
theorem normalize_cut_cost_exact (c : Cut_Cost_Model) :
    normalize_cut_cost c = .ok (normalizeCutCostSpec c) ∧
    (normalizeCutCostSpec c).parallel_wire = c.parallel_wire := by
  refine ⟨?_, rfl⟩
  unfold normalize_cut_cost normalizeCutCostSpec
  dsimp only [bind, pure]
  by_cases h1 : c.rtt_ms < (0.0 : OdinFloat64) <;>
  by_cases h2 : c.stmt_plan_ms <= (0.0 : OdinFloat64) <;>
  by_cases h3 : c.json_pack_ms <= (0.0 : OdinFloat64) <;>
  by_cases h4 : c.mqo_scan_save_ms <= (0.0 : OdinFloat64) <;>
  by_cases h5 : c.entity_pool_save_ms <= (0.0 : OdinFloat64) <;>
  simp [h1, h2, h3, h4, h5]

private theorem clampPos_spec {Ord : OdinFloat64 → Prop} (hl : CutCostFloatLaws Ord)
    (x d : OdinFloat64) (hx : Ord x) (hd : Ord d) (hdp : (0.0 : OdinFloat64) < d) :
    let y := if decide (x <= (0.0 : OdinFloat64)) then d else x
    Ord y ∧ (0.0 : OdinFloat64) < y ∧ ¬(y <= (0.0 : OdinFloat64)) := by
  dsimp only
  by_cases hle : x <= (0.0 : OdinFloat64)
  · simp only [hle, decide_true, ↓reduceIte]
    refine ⟨hd, hdp, ?_⟩
    intro hdle
    rcases (hl.le_iff d (0.0 : OdinFloat64) hd hl.ord_zero).mp hdle with hlt | heq
    · exact hl.lt_asym (0.0 : OdinFloat64) d hl.ord_zero hd hdp hlt
    · have hne := hl.lt_not_eq (0.0 : OdinFloat64) d hl.ord_zero hd hdp
      have hsym := hl.eq_symm d (0.0 : OdinFloat64) hd hl.ord_zero heq
      rw [hne] at hsym
      exact Bool.false_ne_true hsym
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hgt : (0.0 : OdinFloat64) < x := by
      rcases hl.trichotomy x (0.0 : OdinFloat64) hx hl.ord_zero with hlt | heq | hgt
      · exact absurd ((hl.le_iff x (0.0 : OdinFloat64) hx hl.ord_zero).mpr (Or.inl hlt)) hle
      · exact absurd ((hl.le_iff x (0.0 : OdinFloat64) hx hl.ord_zero).mpr (Or.inr heq)) hle
      · exact hgt
    exact ⟨hx, hgt, not_false⟩

/-- Positivity, non-negativity, identity on positive models, and idempotence of
`cut_beam.odin:normalize_cut_cost` on all non-NaN IEEE-754 inputs (`Ord`). -/
theorem normalize_cut_cost_bounds_and_idempotent
    {Ord : OdinFloat64 → Prop} (hl : CutCostFloatLaws Ord)
    (c : Cut_Cost_Model)
    (hrtt : Ord c.rtt_ms) (hplan : Ord c.stmt_plan_ms) (hjson : Ord c.json_pack_ms)
    (hmqo : Ord c.mqo_scan_save_ms) (hpool : Ord c.entity_pool_save_ms) :
    let out := normalizeCutCostSpec c
    (¬(out.rtt_ms < (0.0 : OdinFloat64))) ∧
    ((0.0 : OdinFloat64) < out.stmt_plan_ms) ∧
    ((0.0 : OdinFloat64) < out.json_pack_ms) ∧
    ((0.0 : OdinFloat64) < out.mqo_scan_save_ms) ∧
    ((0.0 : OdinFloat64) < out.entity_pool_save_ms) ∧
    (normalize_cut_cost out = .ok out) ∧
    ((¬(c.rtt_ms < (0.0 : OdinFloat64)) ∧ ¬(c.stmt_plan_ms <= (0.0 : OdinFloat64)) ∧
      ¬(c.json_pack_ms <= (0.0 : OdinFloat64)) ∧ ¬(c.mqo_scan_save_ms <= (0.0 : OdinFloat64)) ∧
      ¬(c.entity_pool_save_ms <= (0.0 : OdinFloat64))) →
      normalize_cut_cost c = .ok c) := by
  have h1 : ¬((normalizeCutCostSpec c).rtt_ms < (0.0 : OdinFloat64)) := by
    unfold normalizeCutCostSpec
    by_cases h : c.rtt_ms < (0.0 : OdinFloat64)
    · simp only [h, decide_true, ↓reduceIte]
      exact hl.lt_irrefl (0.0 : OdinFloat64) hl.ord_zero
    · simp [h]
  have h2 := clampPos_spec hl c.stmt_plan_ms (0.08 : OdinFloat64) hplan hl.ord_plan hl.pos_plan
  have h3 := clampPos_spec hl c.json_pack_ms (0.25 : OdinFloat64) hjson hl.ord_json hl.pos_json
  have h4 := clampPos_spec hl c.mqo_scan_save_ms (0.80 : OdinFloat64) hmqo hl.ord_mqo hl.pos_mqo
  have h5 := clampPos_spec hl c.entity_pool_save_ms (0.40 : OdinFloat64) hpool hl.ord_pool hl.pos_pool
  refine ⟨h1, h2.2.1, h3.2.1, h4.2.1, h5.2.1, ?_, ?_⟩
  · rw [(normalize_cut_cost_exact (normalizeCutCostSpec c)).1]
    congr 1
    unfold normalizeCutCostSpec at h1 ⊢
    simp only [h1, h2.2.2, h3.2.2, h4.2.2, h5.2.2, decide_false, Bool.false_eq_true, ↓reduceIte]
  · rintro ⟨hr, hp, hj, hm, he⟩
    rw [(normalize_cut_cost_exact c).1]
    cases c with
    | mk r p j m e pw =>
      simp [normalizeCutCostSpec, hr, hp, hj, hm, he]

/-- **Machine-proven TinyQuery Bug C1 (`uop/cut_beam.odin:51-59` & `236-240`)**:
1. **NaN bypass**: Because `normalize_cut_cost` uses `if out.f < 0` and `if out.f <= 0`,
   an IEEE-754 `NaN` in ANY (or all 5) `f64` fields bypasses every guard and is returned
   unclamped (`out == c`), poisoning `est_latency_ms` downstream.
2. **`+Inf` bypass**: An IEEE-754 `+Inf` likewise bypasses every guard unchanged,
   allowing `+Inf - +Inf = NaN` in `plan_miss_cuts_bounded:188,200,217`.
3. **Strict-weak-ordering violation in `slice.sort_by` (`cut_beam.odin:236-240`)**:
   When `mqo_scan_save_ms = NaN` passes through `normalize_cut_cost`, `SHREDDED_RR`
   (`x`) and `FUSED_PACK_1RTT` (`y` with `x < y`) remain finite while `FUSED_MQO_FILTER`
   gets `NaN`, violating transitivity of incomparability (`¬less(PACK, MQO)`,
   `¬less(MQO, PACK)`, `¬less(MQO, SHREDDED)`, `¬less(SHREDDED, MQO)`, yet
   `less(SHREDDED, PACK) = true`) — violating Odin's `core:slice.sort_by` SWO precondition. -/
theorem bug_c1_normalize_cut_cost_nan_inf_and_sort_swo_violation
    (nan posInf x y : OdinFloat64)
    (hnan : FloatIsNaN nan)
    (hinf : FloatIsPosInf posInf)
    (hxy : x < y) (hxy_ne : (x == y) = false)
    (pw : OdinBool) :
    let cNan : Cut_Cost_Model := {
      rtt_ms := nan, stmt_plan_ms := nan, json_pack_ms := nan,
      mqo_scan_save_ms := nan, entity_pool_save_ms := nan, parallel_wire := pw
    }
    let cInf : Cut_Cost_Model := {
      rtt_ms := posInf, stmt_plan_ms := posInf, json_pack_ms := posInf,
      mqo_scan_save_ms := posInf, entity_pool_save_ms := posInf, parallel_wire := pw
    }
    let fShred : CutFinalistModel := { est_latency_ms := x, est_rtts := 1, mode := 0 }
    let fPack  : CutFinalistModel := { est_latency_ms := y, est_rtts := 1, mode := 1 }
    let fMqo   : CutFinalistModel := { est_latency_ms := nan, est_rtts := 1, mode := 2 }
    (normalize_cut_cost cNan = .ok cNan) ∧
    (normalize_cut_cost cInf = .ok cInf) ∧
    (cutFinalistLess fPack fMqo = false ∧ cutFinalistLess fMqo fPack = false ∧
     cutFinalistLess fMqo fShred = false ∧ cutFinalistLess fShred fMqo = false ∧
     cutFinalistLess fShred fPack = true) := by
  have hnan0 := hnan (0.0 : OdinFloat64)
  refine ⟨?_, ?_, ?_⟩
  · rw [(normalize_cut_cost_exact _).1]
    simp [normalizeCutCostSpec, hnan0.1, hnan0.2.2.1]
  · rw [(normalize_cut_cost_exact _).1]
    simp [normalizeCutCostSpec, hinf.1, hinf.2.1]
  · have hnx := hnan x
    have hny := hnan y
    have hne_yx : (y == nan) = false := hny.2.2.2.2.2
    have hne_nx : (nan == x) = false := hnx.2.2.2.2.1
    have hne_xn : (x == nan) = false := hnx.2.2.2.2.2
    have hne_ny : (nan == y) = false := hny.2.2.2.2.1
    simp [cutFinalistLess, bne, hne_yx, hne_ny, hne_nx, hne_xn, hxy_ne,
          hny.1, hny.2.1, hnx.1, hnx.2.1, hxy]

/-- Bit-exact IEEE-754 non-vacuity witness via `LeadinTrusted.F64Bits`:
confirms `F64Bits.qNaN` satisfies every NaN law (`¬ieeeLt`, `¬ieeeLe`, `¬ieeeEq`)
and `F64Bits.posInf` satisfies `+Inf > +0.0` (`¬posInf.ieeeLt posZero`, `¬posInf.ieeeLe posZero`). -/
theorem ieee754_qnan_and_posinf_bits_witness :
    (∀ y : F64Bits,
      F64Bits.qNaN.ieeeLt y = false ∧ y.ieeeLt F64Bits.qNaN = false ∧
      F64Bits.qNaN.ieeeLe y = false ∧ y.ieeeLe F64Bits.qNaN = false ∧
      F64Bits.qNaN.ieeeEq y = false ∧ y.ieeeEq F64Bits.qNaN = false) ∧
    (F64Bits.posInf.ieeeLt F64Bits.posZero = false ∧
     F64Bits.posInf.ieeeLe F64Bits.posZero = false ∧
     F64Bits.posZero.ieeeLt F64Bits.posInf = true) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro y
  have hq : F64Bits.qNaN.isNaN = true := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F64Bits.ieeeLt, hq]
  · simp [F64Bits.ieeeLt, hq]
  · simp [F64Bits.ieeeLe, F64Bits.ieeeLt, F64Bits.ieeeEq, hq]
  · simp [F64Bits.ieeeLe, F64Bits.ieeeLt, F64Bits.ieeeEq, hq]
  · simp [F64Bits.ieeeEq, hq]
  · simp [F64Bits.ieeeEq, hq]

end TinyQueryVerified.Stage30CutBeamProof
