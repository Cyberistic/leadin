import LeadinTrusted.Semantics
import LeadinTrusted.IEEE754
import TinyQueryVerified.Stage30CutBeamCaptured
import TinyQueryVerified.Stage30CutBeamSpec

open LeadinTrusted
open TinyQueryVerified.Stage30CutBeamCaptured
open TinyQueryVerified.Stage30CutBeamSpec

namespace TinyQueryVerified.Stage30CutBeamProof

/-- Total UB-freedom & exact specification for patched `cut_beam.odin:normalize_cut_cost`:
for every `Cut_Cost_Model` input (including negative, zero, NaN, or `±Inf` fields),
`normalize_cut_cost c` never produces UB, returns `.ok (normalizeCutCostSpec c)`,
and preserves `parallel_wire` unchanged. -/
theorem normalize_cut_cost_exact (c : Cut_Cost_Model) :
    normalize_cut_cost c = .ok (normalizeCutCostSpec c) ∧
    (normalizeCutCostSpec c).parallel_wire = c.parallel_wire := by
  refine ⟨?_, rfl⟩
  unfold normalize_cut_cost normalizeCutCostSpec clampNonNegFinite clampPosFinite
  dsimp only [bind, pure]
  by_cases h1 : (!decide (c.rtt_ms >= (0.0 : OdinFloat64))) || odinFloatIsInf c.rtt_ms (0 : I64) <;>
  by_cases h2 : (!decide (c.stmt_plan_ms > (0.0 : OdinFloat64))) || odinFloatIsInf c.stmt_plan_ms (0 : I64) <;>
  by_cases h3 : (!decide (c.json_pack_ms > (0.0 : OdinFloat64))) || odinFloatIsInf c.json_pack_ms (0 : I64) <;>
  by_cases h4 : (!decide (c.mqo_scan_save_ms > (0.0 : OdinFloat64))) || odinFloatIsInf c.mqo_scan_save_ms (0 : I64) <;>
  by_cases h5 : (!decide (c.entity_pool_save_ms > (0.0 : OdinFloat64))) || odinFloatIsInf c.entity_pool_save_ms (0 : I64) <;>
  simp [h1, h2, h3, h4, h5]

private theorem odinFloatIsInf_zero (x : OdinFloat64) :
    odinFloatIsInf x (0 : I64) = x.isInf := by
  unfold odinFloatIsInf
  have h1 : ¬((0 : I64) > (0 : I64)) := by decide
  simp [h1]

private theorem clampNonNegFinite_spec {Finite : OdinFloat64 → Prop} (hl : CutCostFloatLaws Finite)
    (x : OdinFloat64) :
    let y := clampNonNegFinite x (0.0 : OdinFloat64)
    Finite y ∧ ¬(y < (0.0 : OdinFloat64)) ∧ y.isInf = false ∧
    ((!decide (y >= (0.0 : OdinFloat64))) || odinFloatIsInf y (0 : I64)) = false := by
  dsimp only [clampNonNegFinite]
  have hge0 : (0.0 : OdinFloat64) >= (0.0 : OdinFloat64) :=
    (hl.ge_iff_not_lt _ _ hl.finite_zero hl.finite_zero).mpr (hl.lt_irrefl _ hl.finite_zero)
  have hinf0 : (0.0 : OdinFloat64).isInf = false := hl.not_inf _ hl.finite_zero
  by_cases hc : ((!decide (x >= (0.0 : OdinFloat64))) || odinFloatIsInf x (0 : I64)) = true
  · simp only [hc, ↓reduceIte]
    refine ⟨hl.finite_zero, hl.lt_irrefl _ hl.finite_zero, hinf0, ?_⟩
    rw [odinFloatIsInf_zero]
    simp [hge0, hinf0]
  · simp only [hc]
    have hfalse : ((!decide (x >= (0.0 : OdinFloat64))) || odinFloatIsInf x (0 : I64)) = false :=
      Bool.eq_false_iff.mpr hc
    have hparts := Bool.or_eq_false_iff.mp hfalse
    have hge : x >= (0.0 : OdinFloat64) := by
      have h1 : decide (x >= (0.0 : OdinFloat64)) = true := by
        cases h : decide (x >= (0.0 : OdinFloat64))
        · simp [h] at hparts
        · rfl
      exact of_decide_eq_true h1
    have hni : x.isInf = false := by
      rw [odinFloatIsInf_zero] at hparts
      exact hparts.2
    have hfin : Finite x := hl.finite_of_ge_zero_not_inf x hge hni
    have hnlt : ¬(x < (0.0 : OdinFloat64)) :=
      (hl.ge_iff_not_lt x (0.0 : OdinFloat64) hfin hl.finite_zero).mp hge
    exact ⟨hfin, hnlt, hni, hfalse⟩

private theorem clampPosFinite_spec {Finite : OdinFloat64 → Prop} (hl : CutCostFloatLaws Finite)
    (x d : OdinFloat64) (hd : Finite d) (hdp : (0.0 : OdinFloat64) < d) :
    let y := clampPosFinite x d
    Finite y ∧ (0.0 : OdinFloat64) < y ∧ y.isInf = false ∧
    ((!decide (y > (0.0 : OdinFloat64))) || odinFloatIsInf y (0 : I64)) = false := by
  dsimp only [clampPosFinite]
  have hgtd : d > (0.0 : OdinFloat64) := (hl.gt_iff_lt d (0.0 : OdinFloat64)).mpr hdp
  have hinfd : d.isInf = false := hl.not_inf d hd
  by_cases hc : ((!decide (x > (0.0 : OdinFloat64))) || odinFloatIsInf x (0 : I64)) = true
  · simp only [hc, ↓reduceIte]
    refine ⟨hd, hdp, hinfd, ?_⟩
    rw [odinFloatIsInf_zero]
    simp [hgtd, hinfd]
  · simp only [hc]
    have hfalse : ((!decide (x > (0.0 : OdinFloat64))) || odinFloatIsInf x (0 : I64)) = false :=
      Bool.eq_false_iff.mpr hc
    have hparts := Bool.or_eq_false_iff.mp hfalse
    have hgt : x > (0.0 : OdinFloat64) := by
      have h1 : decide (x > (0.0 : OdinFloat64)) = true := by
        cases h : decide (x > (0.0 : OdinFloat64))
        · simp [h] at hparts
        · rfl
      exact of_decide_eq_true h1
    have hni : x.isInf = false := by
      rw [odinFloatIsInf_zero] at hparts
      exact hparts.2
    have hfin : Finite x := hl.finite_of_gt_zero_not_inf x hgt hni
    have hpos : (0.0 : OdinFloat64) < x := (hl.gt_iff_lt x (0.0 : OdinFloat64)).mp hgt
    exact ⟨hfin, hpos, hni, hfalse⟩

/-- Total finiteness, strict positivity, non-negativity, identity on valid finite models,
and idempotence of patched `cut_beam.odin:normalize_cut_cost` over ALL `Cut_Cost_Model` inputs
(including arbitrary NaN and `±Inf` fields!). -/
theorem normalize_cut_cost_finite_bounds_and_idempotent
    {Finite : OdinFloat64 → Prop} (hl : CutCostFloatLaws Finite)
    (c : Cut_Cost_Model) :
    let out := normalizeCutCostSpec c
    (Finite out.rtt_ms ∧ ¬(out.rtt_ms < (0.0 : OdinFloat64))) ∧
    (Finite out.stmt_plan_ms ∧ (0.0 : OdinFloat64) < out.stmt_plan_ms) ∧
    (Finite out.json_pack_ms ∧ (0.0 : OdinFloat64) < out.json_pack_ms) ∧
    (Finite out.mqo_scan_save_ms ∧ (0.0 : OdinFloat64) < out.mqo_scan_save_ms) ∧
    (Finite out.entity_pool_save_ms ∧ (0.0 : OdinFloat64) < out.entity_pool_save_ms) ∧
    (normalize_cut_cost out = .ok out) ∧
    ((c.rtt_ms >= (0.0 : OdinFloat64) ∧ c.rtt_ms.isInf = false ∧
      c.stmt_plan_ms > (0.0 : OdinFloat64) ∧ c.stmt_plan_ms.isInf = false ∧
      c.json_pack_ms > (0.0 : OdinFloat64) ∧ c.json_pack_ms.isInf = false ∧
      c.mqo_scan_save_ms > (0.0 : OdinFloat64) ∧ c.mqo_scan_save_ms.isInf = false ∧
      c.entity_pool_save_ms > (0.0 : OdinFloat64) ∧ c.entity_pool_save_ms.isInf = false) →
      normalize_cut_cost c = .ok c) := by
  have h1 := clampNonNegFinite_spec hl c.rtt_ms
  have h2 := clampPosFinite_spec hl c.stmt_plan_ms (0.08 : OdinFloat64) hl.finite_plan hl.pos_plan
  have h3 := clampPosFinite_spec hl c.json_pack_ms (0.25 : OdinFloat64) hl.finite_json hl.pos_json
  have h4 := clampPosFinite_spec hl c.mqo_scan_save_ms (0.80 : OdinFloat64) hl.finite_mqo hl.pos_mqo
  have h5 := clampPosFinite_spec hl c.entity_pool_save_ms (0.40 : OdinFloat64) hl.finite_pool hl.pos_pool
  refine ⟨⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩, ⟨h3.1, h3.2.1⟩, ⟨h4.1, h4.2.1⟩, ⟨h5.1, h5.2.1⟩, ?_, ?_⟩
  · rw [(normalize_cut_cost_exact (normalizeCutCostSpec c)).1]
    congr 1
    have hnn : ∀ y d, ((!decide (y >= (0.0 : OdinFloat64))) || odinFloatIsInf y (0 : I64)) = false →
        clampNonNegFinite y d = y := fun y d h => by unfold clampNonNegFinite; rw [h]; rfl
    have hps : ∀ y d, ((!decide (y > (0.0 : OdinFloat64))) || odinFloatIsInf y (0 : I64)) = false →
        clampPosFinite y d = y := fun y d h => by unfold clampPosFinite; rw [h]; rfl
    simp only [normalizeCutCostSpec, hnn _ _ h1.2.2.2, hps _ _ h2.2.2.2, hps _ _ h3.2.2.2,
               hps _ _ h4.2.2.2, hps _ _ h5.2.2.2]
  · rintro ⟨hr, hri, hp, hpi, hj, hji, hm, hmi, he, hei⟩
    rw [(normalize_cut_cost_exact c).1]
    cases c with
    | mk r p j m e pw =>
      simp only [normalizeCutCostSpec, clampNonNegFinite, clampPosFinite, odinFloatIsInf_zero]
      simp [hr, hri, hp, hpi, hj, hji, hm, hmi, he, hei]

/-- Post-fix C1 soundness:
1. Any `NaN` or `±Inf` in `Cut_Cost_Model` is clamped cleanly to finite positive defaults
   (`defaultCutCostModel pw`), eliminating all NaN/`+Inf - +Inf` latency poisoning.
2. On all finite `CutFinalistModel`s, `cutFinalistLess` is a genuine **strict weak ordering**
   (irreflexive, asymmetric, transitive, and transitive incomparability) — satisfying
   Odin's `core:slice.sort_by` precondition. -/
theorem normalize_cut_cost_clamps_nan_inf_and_finite_sort_swo
    {Finite : OdinFloat64 → Prop} (hl : CutCostFloatLaws Finite)
    (nan inf : OdinFloat64)
    (hnan : FloatIsNaN nan) (hinf : FloatIsInf inf) (pw : OdinBool) :
    let cNan : Cut_Cost_Model := {
      rtt_ms := nan, stmt_plan_ms := nan, json_pack_ms := nan,
      mqo_scan_save_ms := nan, entity_pool_save_ms := nan, parallel_wire := pw
    }
    let cInf : Cut_Cost_Model := {
      rtt_ms := inf, stmt_plan_ms := inf, json_pack_ms := inf,
      mqo_scan_save_ms := inf, entity_pool_save_ms := inf, parallel_wire := pw
    }
    (normalize_cut_cost cNan = .ok (defaultCutCostModel pw)) ∧
    (normalize_cut_cost cInf = .ok (defaultCutCostModel pw)) ∧
    (∀ a : CutFinalistModel, Finite a.est_latency_ms →
      cutFinalistLess a a = false) ∧
    (∀ a b : CutFinalistModel, Finite a.est_latency_ms → Finite b.est_latency_ms →
      cutFinalistLess a b = true → cutFinalistLess b a = false) ∧
    (∀ a b c : CutFinalistModel,
      Finite a.est_latency_ms → Finite b.est_latency_ms → Finite c.est_latency_ms →
      cutFinalistLess a b = true → cutFinalistLess b c = true → cutFinalistLess a c = true) ∧
    (∀ a b c : CutFinalistModel,
      Finite a.est_latency_ms → Finite b.est_latency_ms → Finite c.est_latency_ms →
      cutFinalistLess a b = false → cutFinalistLess b a = false →
      cutFinalistLess b c = false → cutFinalistLess c b = false →
      cutFinalistLess a c = false ∧ cutFinalistLess c a = false) := by
  have hnan0 := hnan (0.0 : OdinFloat64)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(normalize_cut_cost_exact _).1]
    simp [normalizeCutCostSpec, defaultCutCostModel, clampNonNegFinite, clampPosFinite,
          hnan0.2.2.2.2.1, hnan0.2.2.2.2.2.1]
  · rw [(normalize_cut_cost_exact _).1]
    simp only [normalizeCutCostSpec, defaultCutCostModel, clampNonNegFinite, clampPosFinite,
               odinFloatIsInf_zero, FloatIsInf] at hinf ⊢
    simp [hinf]
  · intro a ha
    unfold cutFinalistLess
    simp [bne, hl.eq_refl a.est_latency_ms ha]
  · intro a b ha hb hab
    unfold cutFinalistLess at hab ⊢
    rcases hl.trichotomy a.est_latency_ms b.est_latency_ms ha hb with hlt | heq | hgt
    · have hne_ba : (b.est_latency_ms == a.est_latency_ms) = false := by
        cases h : (b.est_latency_ms == a.est_latency_ms)
        · rfl
        · have hs := hl.eq_symm _ _ hb ha h
          rw [hl.lt_not_eq _ _ ha hb hlt] at hs; cases hs
      simp [bne, hne_ba, hl.lt_asym _ _ ha hb hlt]
    · have heq_ba := hl.eq_symm _ _ ha hb heq
      simp only [bne, heq, heq_ba, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hab ⊢
      by_cases hr : a.est_rtts = b.est_rtts
      · simp only [hr, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab
        simp only [hr, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
        intro hlt_ba
        exact Nat.lt_asymm (UInt8.lt_iff_toNat_lt.mp hab) (UInt8.lt_iff_toNat_lt.mp hlt_ba)
      · have h1 : (a.est_rtts == b.est_rtts) = false := beq_false_of_ne hr
        have h2 : (b.est_rtts == a.est_rtts) = false := beq_false_of_ne (Ne.symm hr)
        simp only [h1, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hab
        simp only [h2, Bool.not_false, ↓reduceIte, decide_eq_false_iff_not]
        intro hlt_ba
        exact (Int64.lt_iff_toInt_lt.mp hab |> Int.lt_asymm) (Int64.lt_iff_toInt_lt.mp hlt_ba)
    · have hne_ab : (a.est_latency_ms == b.est_latency_ms) = false := by
        cases h : (a.est_latency_ms == b.est_latency_ms)
        · rfl
        · have hs := hl.eq_symm _ _ ha hb h
          rw [hl.lt_not_eq _ _ hb ha hgt] at hs; cases hs
      simp [bne, hne_ab, hl.lt_asym _ _ hb ha hgt] at hab
  · intro a b c ha hb hc hab hbc
    unfold cutFinalistLess at hab hbc ⊢
    rcases hl.trichotomy a.est_latency_ms b.est_latency_ms ha hb with hlt_ab | heq_ab | hgt_ab
    · rcases hl.trichotomy b.est_latency_ms c.est_latency_ms hb hc with hlt_bc | heq_bc | hgt_bc
      · have hlt_ac := hl.lt_trans _ _ _ ha hb hc hlt_ab hlt_bc
        simp [bne, hl.lt_not_eq _ _ ha hc hlt_ac, hlt_ac]
      · have hlt_ac := hl.lt_of_eq_r _ _ _ ha hb hc hlt_ab heq_bc
        simp [bne, hl.lt_not_eq _ _ ha hc hlt_ac, hlt_ac]
      · have hne_bc : (b.est_latency_ms == c.est_latency_ms) = false := by
          cases h : (b.est_latency_ms == c.est_latency_ms)
          · rfl
          · have hs := hl.eq_symm _ _ hb hc h
            rw [hl.lt_not_eq _ _ hc hb hgt_bc] at hs; cases hs
        simp [bne, hne_bc, hl.lt_asym _ _ hc hb hgt_bc] at hbc
    · rcases hl.trichotomy b.est_latency_ms c.est_latency_ms hb hc with hlt_bc | heq_bc | hgt_bc
      · have hlt_ac := hl.lt_of_eq_l _ _ _ ha hb hc heq_ab hlt_bc
        simp [bne, hl.lt_not_eq _ _ ha hc hlt_ac, hlt_ac]
      · have heq_ac := hl.eq_trans _ _ _ ha hb hc heq_ab heq_bc
        simp only [bne, heq_ab, heq_bc, heq_ac, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hab hbc ⊢
        by_cases hr1 : a.est_rtts = b.est_rtts <;> by_cases hr2 : b.est_rtts = c.est_rtts
        · simp only [hr1, hr2, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab hbc ⊢
          exact UInt8.lt_iff_toNat_lt.mpr (Nat.lt_trans (UInt8.lt_iff_toNat_lt.mp hab) (UInt8.lt_iff_toNat_lt.mp hbc))
        · have hne_ac : (a.est_rtts == c.est_rtts) = false := beq_false_of_ne (hr1 ▸ hr2)
          have hne_bc : (b.est_rtts == c.est_rtts) = false := beq_false_of_ne hr2
          simp only [hne_bc, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hbc
          simp only [hne_ac, Bool.not_false, ↓reduceIte, decide_eq_true_eq]
          rw [hr1]; exact hbc
        · have hne_ab : (a.est_rtts == b.est_rtts) = false := beq_false_of_ne hr1
          have hne_ac : (a.est_rtts == c.est_rtts) = false := beq_false_of_ne (hr2 ▸ hr1)
          simp only [hne_ab, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hab
          simp only [hne_ac, Bool.not_false, ↓reduceIte, decide_eq_true_eq]
          rw [← hr2]; exact hab
        · have hne_ab : (a.est_rtts == b.est_rtts) = false := beq_false_of_ne hr1
          have hne_bc : (b.est_rtts == c.est_rtts) = false := beq_false_of_ne hr2
          simp only [hne_ab, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hab
          simp only [hne_bc, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hbc
          have hlt_ac : a.est_rtts < c.est_rtts :=
            Int64.lt_iff_toInt_lt.mpr (Int.lt_trans (Int64.lt_iff_toInt_lt.mp hab) (Int64.lt_iff_toInt_lt.mp hbc))
          have hne_ac : (a.est_rtts == c.est_rtts) = false := beq_false_of_ne (by
            intro heq; rw [heq] at hlt_ac; exact Int.lt_irrefl _ (Int64.lt_iff_toInt_lt.mp hlt_ac))
          simp [hne_ac, hlt_ac]
      · have hne_bc : (b.est_latency_ms == c.est_latency_ms) = false := by
          cases h : (b.est_latency_ms == c.est_latency_ms)
          · rfl
          · have hs := hl.eq_symm _ _ hb hc h
            rw [hl.lt_not_eq _ _ hc hb hgt_bc] at hs; cases hs
        simp [bne, hne_bc, hl.lt_asym _ _ hc hb hgt_bc] at hbc
    · have hne_ab : (a.est_latency_ms == b.est_latency_ms) = false := by
        cases h : (a.est_latency_ms == b.est_latency_ms)
        · rfl
        · have hs := hl.eq_symm _ _ ha hb h
          rw [hl.lt_not_eq _ _ hb ha hgt_ab] at hs; cases hs
      simp [bne, hne_ab, hl.lt_asym _ _ hb ha hgt_ab] at hab
  · intro a b c ha hb hc hab hba hbc hcb
    -- Incomparability forces float equality + rtts equality + mode equality.
    have eq_of_incomp : ∀ x y : CutFinalistModel,
        Finite x.est_latency_ms → Finite y.est_latency_ms →
        cutFinalistLess x y = false → cutFinalistLess y x = false →
        (x.est_latency_ms == y.est_latency_ms) = true ∧ x.est_rtts = y.est_rtts ∧ x.mode = y.mode := by
      intro x y hx hy hxy hyx
      unfold cutFinalistLess at hxy hyx
      rcases hl.trichotomy x.est_latency_ms y.est_latency_ms hx hy with hlt | heq | hgt
      · simp [bne, hl.lt_not_eq _ _ hx hy hlt, hlt] at hxy
      · have heq_yx := hl.eq_symm _ _ hx hy heq
        simp only [bne, heq, heq_yx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hxy hyx
        have hreq : x.est_rtts = y.est_rtts := by
          by_cases hr : x.est_rtts = y.est_rtts
          · exact hr
          · have h1 : (x.est_rtts == y.est_rtts) = false := beq_false_of_ne hr
            have h2 : (y.est_rtts == x.est_rtts) = false := beq_false_of_ne (Ne.symm hr)
            simp only [h1, Bool.not_false, ↓reduceIte, decide_eq_false_iff_not] at hxy
            simp only [h2, Bool.not_false, ↓reduceIte, decide_eq_false_iff_not] at hyx
            have hlt1 : ¬(x.est_rtts.toInt < y.est_rtts.toInt) := fun h => hxy (Int64.lt_iff_toInt_lt.mpr h)
            have hlt2 : ¬(y.est_rtts.toInt < x.est_rtts.toInt) := fun h => hyx (Int64.lt_iff_toInt_lt.mpr h)
            exact absurd (Int64.toInt_inj.mp (by omega)) hr
        simp only [hreq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hxy hyx
        have hmeq : x.mode = y.mode := by
          have h1 : ¬(x.mode.toNat < y.mode.toNat) := fun h => hxy (UInt8.lt_iff_toNat_lt.mpr h)
          have h2 : ¬(y.mode.toNat < x.mode.toNat) := fun h => hyx (UInt8.lt_iff_toNat_lt.mpr h)
          exact UInt8.toNat_inj.mp (by omega)
        exact ⟨heq, hreq, hmeq⟩
      · simp [bne, hl.lt_not_eq _ _ hy hx hgt, hgt] at hyx
    rcases eq_of_incomp a b ha hb hab hba with ⟨heq1, hr1, hm1⟩
    rcases eq_of_incomp b c hb hc hbc hcb with ⟨heq2, hr2, hm2⟩
    have heq_ac := hl.eq_trans _ _ _ ha hb hc heq1 heq2
    have heq_ca := hl.eq_symm _ _ ha hc heq_ac
    unfold cutFinalistLess
    simp [bne, heq_ac, heq_ca, hr1, hr2, hm1, hm2]

/-- Bit-exact IEEE-754 non-vacuity witness via `LeadinTrusted.F64Bits`:
confirms `F64Bits.qNaN` satisfies every NaN law (`¬ieeeLt`, `¬ieeeLe`, `¬ieeeEq`),
`F64Bits.posInf` & `F64Bits.negInf` satisfy `isInf = true`, and `posZero` is finite. -/
theorem ieee754_qnan_and_inf_bits_witness :
    (∀ y : F64Bits,
      F64Bits.qNaN.ieeeLt y = false ∧ y.ieeeLt F64Bits.qNaN = false ∧
      F64Bits.qNaN.ieeeLe y = false ∧ y.ieeeLe F64Bits.qNaN = false ∧
      F64Bits.qNaN.ieeeEq y = false ∧ y.ieeeEq F64Bits.qNaN = false) ∧
    (F64Bits.posInf.isInf = true ∧ F64Bits.negInf.isInf = true ∧
     F64Bits.posZero.isInf = false ∧ F64Bits.posZero.isNaN = false) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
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
