import LeadinTrusted.Semantics
import LeadinTrusted.IEEE754
import TinyQueryVerified.Stage28KernelBoundsCaptured
import TinyQueryVerified.Stage28KernelBoundsSpec

open LeadinTrusted
open TinyQueryVerified.Stage28KernelBoundsCaptured
open TinyQueryVerified.Stage28KernelBoundsSpec

namespace TinyQueryVerified.Stage28KernelBoundsProof

private theorem result_pure_eq {α : Type} (x : α) :
    (pure x : Result α) = Result.ok x := rfl

private theorem result_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

private theorem i64_toInt_range (x : I64) : i64MinInt ≤ x.toInt ∧ x.toInt ≤ i64MaxInt := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  unfold i64MinInt i64MaxInt
  omega

private theorem i64_ofInt_toInt_eq {z : Int} (hlo : i64MinInt ≤ z) (hhi : z ≤ i64MaxInt) :
    (Int64.ofInt z).toInt = z := by
  rw [Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 2 ^ 64 := rfl
  unfold i64MinInt at hlo
  unfold i64MaxInt at hhi
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64_add_toInt {a b : I64}
    (hlo : i64MinInt ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt ≤ i64MaxInt) :
    (a + b).toInt = a.toInt + b.toInt := by
  have h : a + b = Int64.ofInt (a.toInt + b.toInt) := by
    rw [Int64.ofInt_add, Int64.ofInt_toInt, Int64.ofInt_toInt]
  rw [h]
  exact i64_ofInt_toInt_eq hlo hhi

private theorem i64_sub_toInt {a b : I64}
    (hlo : i64MinInt ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt ≤ i64MaxInt) :
    (a - b).toInt = a.toInt - b.toInt := by
  have h : a - b = Int64.ofInt (a.toInt - b.toInt) := by
    rw [Int64.ofInt_sub, Int64.ofInt_toInt, Int64.ofInt_toInt]
  rw [h]
  exact i64_ofInt_toInt_eq hlo hhi

private theorem i64_mul_toInt {a b : I64}
    (hlo : i64MinInt ≤ a.toInt * b.toInt) (hhi : a.toInt * b.toInt ≤ i64MaxInt) :
    (a * b).toInt = a.toInt * b.toInt := by
  have h : a * b = Int64.ofInt (a.toInt * b.toInt) := by
    rw [Int64.ofInt_mul, Int64.ofInt_toInt, Int64.ofInt_toInt]
  rw [h]
  exact i64_ofInt_toInt_eq hlo hhi

private theorem odinMaxI64_zero_toInt (x : I64) :
    (odinMaxI64 x (0 : I64)).toInt = max x.toInt 0 := by
  unfold odinMaxI64
  by_cases h : x ≥ (0 : I64)
  · simp only [h, ↓reduceIte]
    have hge : (0 : Int) ≤ x.toInt := Int64.le_iff_toInt_le.mp h
    omega
  · simp only [h, ↓reduceIte]
    have hlt : x.toInt < 0 := by
      have : ¬((0 : I64) ≤ x) := h
      rw [Int64.le_iff_toInt_le] at this
      have hz : (0 : I64).toInt = 0 := rfl
      omega
    have hz : (0 : I64).toInt = 0 := rfl
    omega

private theorem odinMaxI64_zero_of_le (x : I64) (hx : x ≤ (0 : I64)) :
    odinMaxI64 x (0 : I64) = (0 : I64) := by
  unfold odinMaxI64
  by_cases h : x ≥ (0 : I64)
  · simp only [h, ↓reduceIte]
    apply Int64.toInt_inj.mp
    have h1 := Int64.le_iff_toInt_le.mp hx
    have h2 := Int64.le_iff_toInt_le.mp h
    omega
  · simp only [h, ↓reduceIte]

/-! ## Section 1: `kernel_bound_bytes` exact spec, safe aggregate bounds, monotonicity, and signed `i64` overflow bugs -/

/-- Exact specification of `kernel.odin:kernel_bound_bytes`, together with exact per-kind element sizes. -/
theorem kernel_bound_bytes_exact :
    (∀ spec in_rows est_groups,
      kernel_bound_bytes spec in_rows est_groups = .ok (kernelBoundBytesSpec spec in_rows est_groups)) ∧
    elemBytesSpec Kind.INT = (9 : I64) ∧
    elemBytesSpec Kind.FLOAT = (9 : I64) ∧
    elemBytesSpec Kind.BOOL = (2 : I64) ∧
    elemBytesSpec Kind.STRING = (33 : I64) ∧
    elemBytesSpec Kind.NULL = (48 : I64) ∧
    (∀ k : Kind, (2 : Int) ≤ (elemBytesSpec k).toInt ∧ (elemBytesSpec k).toInt ≤ (48 : Int)) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro spec in_rows est_groups
    unfold kernel_bound_bytes kernelBoundBytesSpec elemBytesSpec
    cases hkind : spec.out_kind <;> rfl
  · intro k
    cases k <;> decide

/-- For `.AGGREGATE` kernels:
    (1) when the mathematical bound fits in signed `i64` (`≤ i64MaxInt`), `kernel_bound_bytes`
        matches `kernelBoundBytesAggMath` exactly and is non-negative;
    (2) negative `in_rows` or `est_groups` are clamped to `0` (and both `≤ 0` yields `.ok 0`);
    (3) the bound is monotone in `(in_rows, est_groups, scratch_bytes_per_row, state_bytes_per_group)`
        whenever the larger configuration fits in `i64`. -/
theorem kernel_bound_bytes_aggregate_safe_and_monotone :
    (∀ (spec : Kernel_Spec) (in_rows est_groups : I64),
      spec.kind = Kernel_Kind.AGGREGATE →
      kernelBoundBytesAggMath spec.out_kind in_rows.toInt est_groups.toInt
        spec.contract.scratch_bytes_per_row.toInt spec.contract.state_bytes_per_group.toInt ≤ i64MaxInt →
      ∃ b : I64,
        kernel_bound_bytes spec in_rows est_groups = .ok b ∧
        b.toInt = kernelBoundBytesAggMath spec.out_kind in_rows.toInt est_groups.toInt
          spec.contract.scratch_bytes_per_row.toInt spec.contract.state_bytes_per_group.toInt ∧
        (0 : Int) ≤ b.toInt) ∧
    (∀ (spec : Kernel_Spec) (in_rows est_groups : I64),
      spec.kind = Kernel_Kind.AGGREGATE →
      (in_rows ≤ (0 : I64) → kernel_bound_bytes spec in_rows est_groups = kernel_bound_bytes spec (0 : I64) est_groups) ∧
      (est_groups ≤ (0 : I64) → kernel_bound_bytes spec in_rows est_groups = kernel_bound_bytes spec in_rows (0 : I64)) ∧
      (in_rows ≤ (0 : I64) → est_groups ≤ (0 : I64) → kernel_bound_bytes spec in_rows est_groups = .ok (0 : I64))) ∧
    (∀ (s1 s2 : Kernel_Spec) (r1 r2 g1 g2 : I64),
      s1.kind = Kernel_Kind.AGGREGATE →
      s2.kind = Kernel_Kind.AGGREGATE →
      s1.out_kind = s2.out_kind →
      r1 ≤ r2 →
      g1 ≤ g2 →
      s1.contract.scratch_bytes_per_row ≤ s2.contract.scratch_bytes_per_row →
      s1.contract.state_bytes_per_group ≤ s2.contract.state_bytes_per_group →
      kernelBoundBytesAggMath s2.out_kind r2.toInt g2.toInt
        s2.contract.scratch_bytes_per_row.toInt s2.contract.state_bytes_per_group.toInt ≤ i64MaxInt →
      ∃ b1 b2 : I64,
        kernel_bound_bytes s1 r1 g1 = .ok b1 ∧
        kernel_bound_bytes s2 r2 g2 = .ok b2 ∧
        b1 ≤ b2) := by
  have hagg : ∀ (spec : Kernel_Spec) (in_rows est_groups : I64),
      spec.kind = Kernel_Kind.AGGREGATE →
      kernelBoundBytesAggMath spec.out_kind in_rows.toInt est_groups.toInt
        spec.contract.scratch_bytes_per_row.toInt spec.contract.state_bytes_per_group.toInt ≤ i64MaxInt →
      (kernelBoundBytesSpec spec in_rows est_groups).toInt =
        kernelBoundBytesAggMath spec.out_kind in_rows.toInt est_groups.toInt
          spec.contract.scratch_bytes_per_row.toInt spec.contract.state_bytes_per_group.toInt ∧
      (0 : Int) ≤ (kernelBoundBytesSpec spec in_rows est_groups).toInt := by
    intro spec in_rows est_groups hkind hfit
    unfold kernelBoundBytesSpec kernelBoundBytesAggMath at hfit ⊢
    simp only [hkind, beq_self_eq_true, ↓reduceIte]
    have hrows := odinMaxI64_zero_toInt in_rows
    have hgroups := odinMaxI64_zero_toInt est_groups
    have hscr := odinMaxI64_zero_toInt spec.contract.scratch_bytes_per_row
    have hst := odinMaxI64_zero_toInt spec.contract.state_bytes_per_group
    have helem : (2 : Int) ≤ (elemBytesSpec spec.out_kind).toInt := (kernel_bound_bytes_exact.2.2.2.2.2.2 spec.out_kind).1
    have hmin : i64MinInt ≤ 0 := by unfold i64MinInt; omega
    have hr0 : (0 : Int) ≤ (odinMaxI64 in_rows (0 : I64)).toInt := by omega
    have hg0 : (0 : Int) ≤ (odinMaxI64 est_groups (0 : I64)).toInt := by omega
    have hsc0 : (0 : Int) ≤ (odinMaxI64 spec.contract.scratch_bytes_per_row (0 : I64)).toInt := by omega
    have hst0 : (0 : Int) ≤ (odinMaxI64 spec.contract.state_bytes_per_group (0 : I64)).toInt := by omega
    have hp1_nn : (0 : Int) ≤ (odinMaxI64 est_groups (0 : I64)).toInt * (elemBytesSpec spec.out_kind).toInt :=
      Int.mul_nonneg hg0 (by omega)
    have hp2_nn : (0 : Int) ≤ (odinMaxI64 in_rows (0 : I64)).toInt *
        (odinMaxI64 spec.contract.scratch_bytes_per_row (0 : I64)).toInt :=
      Int.mul_nonneg hr0 hsc0
    have hp3_nn : (0 : Int) ≤ (odinMaxI64 est_groups (0 : I64)).toInt *
        (odinMaxI64 spec.contract.state_bytes_per_group (0 : I64)).toInt :=
      Int.mul_nonneg hg0 hst0
    have hsum_fit :
        (odinMaxI64 est_groups (0 : I64)).toInt * (elemBytesSpec spec.out_kind).toInt +
        (odinMaxI64 in_rows (0 : I64)).toInt * (odinMaxI64 spec.contract.scratch_bytes_per_row (0 : I64)).toInt +
        (odinMaxI64 est_groups (0 : I64)).toInt * (odinMaxI64 spec.contract.state_bytes_per_group (0 : I64)).toInt ≤ i64MaxInt := by
      rw [hgroups, hrows, hscr, hst]; exact hfit
    have hm1 := i64_mul_toInt (a := odinMaxI64 est_groups 0) (b := elemBytesSpec spec.out_kind) (by omega) (by omega)
    have hm2 := i64_mul_toInt (a := odinMaxI64 in_rows 0) (b := odinMaxI64 spec.contract.scratch_bytes_per_row 0) (by omega) (by omega)
    have hm3 := i64_mul_toInt (a := odinMaxI64 est_groups 0) (b := odinMaxI64 spec.contract.state_bytes_per_group 0) (by omega) (by omega)
    have ha1 := i64_add_toInt
      (a := odinMaxI64 est_groups 0 * elemBytesSpec spec.out_kind)
      (b := odinMaxI64 in_rows 0 * odinMaxI64 spec.contract.scratch_bytes_per_row 0)
      (by omega) (by omega)
    have ha2 := i64_add_toInt
      (a := odinMaxI64 est_groups 0 * elemBytesSpec spec.out_kind +
            odinMaxI64 in_rows 0 * odinMaxI64 spec.contract.scratch_bytes_per_row 0)
      (b := odinMaxI64 est_groups 0 * odinMaxI64 spec.contract.state_bytes_per_group 0)
      (by omega) (by omega)
    rw [ha2, ha1, hm1, hm2, hm3, hgroups, hrows, hscr, hst]
    exact ⟨rfl, by rw [← hgroups, ← hrows, ← hscr, ← hst]; omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro spec in_rows est_groups hkind hfit
    refine ⟨kernelBoundBytesSpec spec in_rows est_groups, kernel_bound_bytes_exact.1 spec in_rows est_groups, ?_⟩
    exact hagg spec in_rows est_groups hkind hfit
  · intro spec in_rows est_groups hkind
    refine ⟨?_, ?_, ?_⟩
    · intro hr
      rw [kernel_bound_bytes_exact.1, kernel_bound_bytes_exact.1]
      unfold kernelBoundBytesSpec
      simp only [hkind, beq_self_eq_true, ↓reduceIte, odinMaxI64_zero_of_le in_rows hr]
      rfl
    · intro hg
      rw [kernel_bound_bytes_exact.1, kernel_bound_bytes_exact.1]
      unfold kernelBoundBytesSpec
      simp only [hkind, beq_self_eq_true, ↓reduceIte, odinMaxI64_zero_of_le est_groups hg]
      rfl
    · intro hr hg
      rw [kernel_bound_bytes_exact.1]
      unfold kernelBoundBytesSpec
      simp only [hkind, beq_self_eq_true, ↓reduceIte,
        odinMaxI64_zero_of_le in_rows hr, odinMaxI64_zero_of_le est_groups hg]
      apply congrArg Result.ok
      apply Int64.toInt_inj.mp
      have h0 : (0 : I64).toInt = 0 := rfl
      have hmul0 : ∀ x : I64, ((0 : I64) * x).toInt = 0 := by
        intro x
        rw [i64_mul_toInt (by unfold i64MinInt; simp [h0]) (by unfold i64MaxInt; simp [h0])]
        simp [h0]
      rw [i64_add_toInt (by rw [i64_add_toInt (by rw [hmul0, hmul0]; unfold i64MinInt; omega) (by rw [hmul0, hmul0]; unfold i64MaxInt; omega), hmul0, hmul0, hmul0]; unfold i64MinInt; omega)
                         (by rw [i64_add_toInt (by rw [hmul0, hmul0]; unfold i64MinInt; omega) (by rw [hmul0, hmul0]; unfold i64MaxInt; omega), hmul0, hmul0, hmul0]; unfold i64MaxInt; omega)]
      rw [i64_add_toInt (by rw [hmul0, hmul0]; unfold i64MinInt; omega) (by rw [hmul0, hmul0]; unfold i64MaxInt; omega)]
      rw [hmul0, hmul0, hmul0]; rfl
  · intro s1 s2 r1 r2 g1 g2 hk1 hk2 hout hr hg hsc hst hfit2
    have hr' : r1.toInt ≤ r2.toInt := Int64.le_iff_toInt_le.mp hr
    have hg' : g1.toInt ≤ g2.toInt := Int64.le_iff_toInt_le.mp hg
    have hsc' : s1.contract.scratch_bytes_per_row.toInt ≤ s2.contract.scratch_bytes_per_row.toInt :=
      Int64.le_iff_toInt_le.mp hsc
    have hst' : s1.contract.state_bytes_per_group.toInt ≤ s2.contract.state_bytes_per_group.toInt :=
      Int64.le_iff_toInt_le.mp hst
    have hle_math :
        kernelBoundBytesAggMath s1.out_kind r1.toInt g1.toInt
          s1.contract.scratch_bytes_per_row.toInt s1.contract.state_bytes_per_group.toInt ≤
        kernelBoundBytesAggMath s2.out_kind r2.toInt g2.toInt
          s2.contract.scratch_bytes_per_row.toInt s2.contract.state_bytes_per_group.toInt := by
      unfold kernelBoundBytesAggMath
      rw [hout]
      have helem : (0 : Int) ≤ (elemBytesSpec s2.out_kind).toInt := by
        have := (kernel_bound_bytes_exact.2.2.2.2.2.2 s2.out_kind).1; omega
      have hp1 : max g1.toInt 0 * (elemBytesSpec s2.out_kind).toInt ≤
          max g2.toInt 0 * (elemBytesSpec s2.out_kind).toInt :=
        Int.mul_le_mul_of_nonneg_right (by omega) helem
      have hp2 : max r1.toInt 0 * max s1.contract.scratch_bytes_per_row.toInt 0 ≤
          max r2.toInt 0 * max s2.contract.scratch_bytes_per_row.toInt 0 := by
        have hstep1 : max r1.toInt 0 * max s1.contract.scratch_bytes_per_row.toInt 0 ≤
            max r2.toInt 0 * max s1.contract.scratch_bytes_per_row.toInt 0 :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have hstep2 : max r2.toInt 0 * max s1.contract.scratch_bytes_per_row.toInt 0 ≤
            max r2.toInt 0 * max s2.contract.scratch_bytes_per_row.toInt 0 :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hp3 : max g1.toInt 0 * max s1.contract.state_bytes_per_group.toInt 0 ≤
          max g2.toInt 0 * max s2.contract.state_bytes_per_group.toInt 0 := by
        have hstep1 : max g1.toInt 0 * max s1.contract.state_bytes_per_group.toInt 0 ≤
            max g2.toInt 0 * max s1.contract.state_bytes_per_group.toInt 0 :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have hstep2 : max g2.toInt 0 * max s1.contract.state_bytes_per_group.toInt 0 ≤
            max g2.toInt 0 * max s2.contract.state_bytes_per_group.toInt 0 :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      dsimp only
      omega
    have ⟨heq1, _⟩ := hagg s1 r1 g1 hk1 (by omega)
    have ⟨heq2, _⟩ := hagg s2 r2 g2 hk2 hfit2
    refine ⟨kernelBoundBytesSpec s1 r1 g1, kernelBoundBytesSpec s2 r2 g2,
      kernel_bound_bytes_exact.1 s1 r1 g1, kernel_bound_bytes_exact.1 s2 r2 g2, ?_⟩
    exact Int64.le_iff_toInt_le.mpr (by omega)

/-- REAL LIVE BUGS in unmodified `kernel.odin:161-163` (`kernel_bound_bytes`):
    All three products and both additions use unchecked wrapping signed `i64` arithmetic!
    Consequently, large valid inputs wrap to **NEGATIVE** byte bounds (or even `0`!),
    silently bypassing `uop/bounds` memory budget checks:
    1. `out_rows * elem_bytes` mul overflow (`.INT`, `9 * 2^60` -> `-8070450532247928832 < 0`).
    2. `out_rows * elem_bytes` mul overflow (`.NULL` `size_of(Cell)=48`, `48 * 2^58` -> `-4611686018427387904 < 0`).
    3. `rows * scratch` mul overflow (`2^32 * 2^31` -> `-9223372036854775808 = i64Min < 0`).
    4. `groups * state` mul overflow (`2^32 * 2^31` -> `-9223372036854775808 = i64Min < 0`).
    5. First addition overflow even when EVERY product is non-negative and `≤ i64Max`
       (`(2^62 - 1) * 2 + 1 * 2 = 2^63` -> `-9223372036854775808 < 0`).
    6. Second addition overflow even when EVERY product is non-negative and `≤ i64Max`
       (`(2^62 - 1) * 2 + (2^62 - 1) * 1` -> `-4611686018427387907 < 0`).
    7. Full wrap-around to `0` bytes for `2^62` groups and `2^32` rows (`-2^63 + -2^63 = 0`)! -/
theorem kernel_bound_bytes_signed_overflow_bugs :
    (kernel_bound_bytes wAggIntZero (0 : I64) (1152921504606846976 : I64) =
      .ok (-8070450532247928832 : I64) ∧ (-8070450532247928832 : I64) < (0 : I64)) ∧
    (kernel_bound_bytes wAggNullZero (0 : I64) (288230376151711744 : I64) =
      .ok (-4611686018427387904 : I64) ∧ (-4611686018427387904 : I64) < (0 : I64)) ∧
    (kernel_bound_bytes wAggIntScratch2p31 (4294967296 : I64) (0 : I64) =
      .ok (-9223372036854775808 : I64) ∧ (-9223372036854775808 : I64) < (0 : I64)) ∧
    (kernel_bound_bytes wAggIntState2p31 (0 : I64) (4294967296 : I64) =
      .ok (-9223371998200070144 : I64) ∧ (-9223371998200070144 : I64) < (0 : I64)) ∧
    (kernel_bound_bytes wAggBoolScratch2 (1 : I64) (4611686018427387903 : I64) =
      .ok (-9223372036854775808 : I64) ∧ (-9223372036854775808 : I64) < (0 : I64)) ∧
    (kernel_bound_bytes wAggBoolState1 (0 : I64) (4611686018427387903 : I64) =
      .ok (-4611686018427387907 : I64) ∧ (-4611686018427387907 : I64) < (0 : I64)) ∧
    (kernel_bound_bytes wAggBoolScratch2p31 (4294967296 : I64) (4611686018427387904 : I64) =
      .ok (0 : I64)) := by
  simp only [kernel_bound_bytes_exact.1]
  decide +kernel

/-- Non-`.AGGREGATE` (`SCALAR`/`TABLE_FN`/`OPERATOR`) behavior of `kernel_bound_bytes`:
    1. When `¬(row_mult_max > 0.0)` (including `0.0`, negative, and `NaN`), `mult` falls back to `1.0`.
    2. When `row_mult_max > 0.0` (including `+Inf`, which passes `> 0.0` with no finiteness guard!),
       `kernel_bound_bytes` passes `row_mult_max` directly into `i64(math.ceil(f64(rows) * row_mult_max))`.
    3. Negative `in_rows` is clamped to `0` before conversion to `f64`. -/
theorem kernel_bound_bytes_non_agg_mult_and_clamping (spec : Kernel_Spec) (in_rows est_groups : I64)
    (hnonagg : spec.kind ≠ Kernel_Kind.AGGREGATE) :
    (¬(spec.contract.row_mult_max > (0.0 : OdinFloat64)) →
      kernel_bound_bytes spec in_rows est_groups =
        .ok ((f64ToI64 (odinFloatCeil (i64ToF64 (odinMaxI64 in_rows (0 : I64)) * (1.0 : OdinFloat64))) *
              elemBytesSpec spec.out_kind +
              odinMaxI64 in_rows (0 : I64) * odinMaxI64 spec.contract.scratch_bytes_per_row (0 : I64)) +
             odinMaxI64 est_groups (0 : I64) * odinMaxI64 spec.contract.state_bytes_per_group (0 : I64))) ∧
    ((spec.contract.row_mult_max > (0.0 : OdinFloat64)) →
      kernel_bound_bytes spec in_rows est_groups =
        .ok ((f64ToI64 (odinFloatCeil (i64ToF64 (odinMaxI64 in_rows (0 : I64)) * spec.contract.row_mult_max)) *
              elemBytesSpec spec.out_kind +
              odinMaxI64 in_rows (0 : I64) * odinMaxI64 spec.contract.scratch_bytes_per_row (0 : I64)) +
             odinMaxI64 est_groups (0 : I64) * odinMaxI64 spec.contract.state_bytes_per_group (0 : I64))) ∧
    (in_rows ≤ (0 : I64) →
      kernel_bound_bytes spec in_rows est_groups = kernel_bound_bytes spec (0 : I64) est_groups) := by
  have hne : (spec.kind == Kernel_Kind.AGGREGATE) = false := beq_eq_false_iff_ne.mpr hnonagg
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    rw [kernel_bound_bytes_exact.1]
    unfold kernelBoundBytesSpec
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hle]
  · intro hgt
    rw [kernel_bound_bytes_exact.1]
    unfold kernelBoundBytesSpec
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hgt]
  · intro hr
    rw [kernel_bound_bytes_exact.1, kernel_bound_bytes_exact.1]
    unfold kernelBoundBytesSpec
    simp only [hne, Bool.false_eq_true, ↓reduceIte, odinMaxI64_zero_of_le in_rows hr]
    rfl

/-! ## Section 2: `asof_bsearch_num` (`#no_bounds_check` UB-freedom + exact backward/forward specs) -/

private theorem i64_shr_one_toInt (x : I64) (_hx : 0 ≤ x.toInt) :
    (x >>> (1 : I64)).toInt = x.toInt / 2 := by
  have hbv : (x >>> (1 : I64)).toBitVec = BitVec.sshiftRight x.toBitVec 1 := by
    rw [Int64.toBitVec_shiftRight]
    rfl
  rw [Int64.toInt, hbv, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  rfl

private theorem i64Shr_one_ok (x : I64) :
    i64Shr x (1 : I64) = .ok (x >>> (1 : I64)) := by
  unfold i64Shr
  have h1 : (1 : I64).toInt = 1 := rfl
  simp only [h1]
  rfl

private theorem sliceLen_ok_of_le {α : Type} (s : Array α) (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hng : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hng, ↓reduceIte]

private theorem sliceGet_ok_of_toInt {α : Type} (s : Array α) (idx : I64) (k : Nat)
    (hk : idx.toInt = (k : Int)) (hlt : k < s.size) :
    sliceGet s idx = .ok (s[k]'hlt) := by
  unfold sliceGet
  have hnn : ¬(idx.toInt < 0) := by omega
  have htn : idx.toInt.toNat = k := by omega
  simp only [hnn, ↓reduceDIte, htn, hlt]

private theorem bsearch_step_halves {rem k : Nat} (_hgt : 1 < rem) (hle : rem ≤ 2 ^ (k + 1)) :
    rem - rem / 2 ≤ 2 ^ k := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  omega

/-- Generic bounds-safety & termination induction for the backward loop (works on ARBITRARY `ts`). -/
private theorem bsearch_back_loop_ub_free (ts : OdinSlice I64) (key : I64)
    (hs : (ts.size : Int) ≤ i64MaxInt) :
    ∀ (k fuel : Nat) (lo n rem : I64),
      k + 1 ≤ fuel →
      0 ≤ lo.toInt →
      1 ≤ rem.toInt →
      lo.toInt + rem.toInt ≤ (ts.size : Int) →
      rem.toInt.toNat ≤ 2 ^ k →
      ∃ lo' : I64,
        whileLoop fuel
          (fun (__cst_14 : I64 × I64 × I64) => pure (decide (__cst_14.2.2 > (1 : I64))))
          (fun (__bst_15 : I64 × I64 × I64) => do
            let half ← i64Shr __bst_15.2.2 (1 : I64)
            let v ← sliceGet ts (__bst_15.1 + half)
            if v <= key then
              pure (LoopStep.cont (ρ := I64) (__bst_15.1 + half, __bst_15.2.1, __bst_15.2.2 - half))
            else
              pure (LoopStep.cont (ρ := I64) (__bst_15.1, __bst_15.2.1, __bst_15.2.2 - half)))
          (lo, n, rem) = .ok (LoopOut.done (ρ := I64) (lo', n, (1 : I64))) ∧
        lo.toInt ≤ lo'.toInt ∧ lo'.toInt < lo.toInt + rem.toInt := by
  intro k
  induction k with
  | zero =>
    intro fuel lo n rem hfuel hlo hrem hbound hpow
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold whileLoop
      have hrem1 : rem.toInt = 1 := by simp only [Nat.pow_zero] at hpow; omega
      have h1 : (1 : I64).toInt = 1 := rfl
      have hng : ¬(rem > (1 : I64)) := by
        intro h
        have hlt := Int64.lt_iff_toInt_lt.mp h
        omega
      have hreq : rem = (1 : I64) := Int64.toInt_inj.mp hrem1
      simp only [hreq]
      exact ⟨lo, rfl, Int.le_refl _, by omega⟩
  | succ k ih =>
    intro fuel lo n rem hfuel hlo hrem hbound hpow
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold whileLoop
      by_cases hgt : rem > (1 : I64)
      · simp only [result_pure_eq, result_bind_ok, hgt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrem_gt : (1 : Int) < rem.toInt := by
          have hlt := Int64.lt_iff_toInt_lt.mp hgt
          have h1 : (1 : I64).toInt = 1 := rfl
          omega
        have hshr_ok : i64Shr rem (1 : I64) = .ok (rem >>> (1 : I64)) := i64Shr_one_ok rem
        have hhalf_toInt : (rem >>> (1 : I64)).toInt = rem.toInt / 2 := i64_shr_one_toInt rem (by omega)
        have hmin : i64MinInt ≤ 0 := by unfold i64MinInt; omega
        have hmid_toInt : (lo + (rem >>> (1 : I64))).toInt = lo.toInt + rem.toInt / 2 := by
          have := i64_add_toInt (a := lo) (b := rem >>> (1 : I64)) (by omega) (by omega); omega
        have hrem'_toInt : (rem - (rem >>> (1 : I64))).toInt = rem.toInt - rem.toInt / 2 := by
          have := i64_sub_toInt (a := rem) (b := rem >>> (1 : I64)) (by omega) (by omega); omega
        have hmid_lt : (lo + (rem >>> (1 : I64))).toInt.toNat < ts.size := by omega
        have hget := sliceGet_ok_of_toInt ts (lo + (rem >>> (1 : I64)))
          (lo + (rem >>> (1 : I64))).toInt.toNat (by omega) hmid_lt
        rw [hshr_ok, result_bind_ok, hget, result_bind_ok]
        have hpow' : (rem - (rem >>> (1 : I64))).toInt.toNat ≤ 2 ^ k := by
          have h1 : (rem - (rem >>> (1 : I64))).toInt.toNat = rem.toInt.toNat - rem.toInt.toNat / 2 := by omega
          rw [h1]
          exact bsearch_step_halves (by omega) hpow
        by_cases hcmp : ts[(lo + (rem >>> (1 : I64))).toInt.toNat]'hmid_lt <= key
        · simp only [hcmp, ↓reduceIte, result_bind_ok]
          obtain ⟨lo', hloop, hlo_le, hlo_lt⟩ := ih fuel (lo + (rem >>> (1 : I64))) n (rem - (rem >>> (1 : I64)))
            (by omega) (by omega) (by omega) (by omega) hpow'
          exact ⟨lo', hloop, by omega, by omega⟩
        · simp only [hcmp, ↓reduceIte, result_bind_ok]
          obtain ⟨lo', hloop, hlo_le, hlo_lt⟩ := ih fuel lo n (rem - (rem >>> (1 : I64)))
            (by omega) (by omega) (by omega) (by omega) hpow'
          exact ⟨lo', hloop, by omega, by omega⟩
      · have h1 : (1 : I64).toInt = 1 := rfl
        have hrem1 : rem.toInt = 1 := by
          have hle : rem.toInt ≤ 1 := Int.not_lt.mp (fun hc => hgt (Int64.lt_iff_toInt_lt.mpr (by omega)))
          omega
        have hreq : rem = (1 : I64) := Int64.toInt_inj.mp hrem1
        simp only [hreq]
        exact ⟨lo, rfl, Int.le_refl _, by omega⟩

/-- Generic bounds-safety & termination induction for the forward loop (works on ARBITRARY `ts`). -/
private theorem bsearch_fwd_loop_ub_free (ts : OdinSlice I64) (key : I64)
    (hs : (ts.size : Int) ≤ i64MaxInt) :
    ∀ (k fuel : Nat) (lo n rem : I64),
      k + 1 ≤ fuel →
      0 ≤ lo.toInt →
      1 ≤ rem.toInt →
      lo.toInt + rem.toInt ≤ (ts.size : Int) →
      rem.toInt.toNat ≤ 2 ^ k →
      ∃ lo' : I64,
        whileLoop fuel
          (fun (__cst_23 : I64 × I64 × I64) => pure (decide (__cst_23.2.2 > (1 : I64))))
          (fun (__bst_24 : I64 × I64 × I64) => do
            let half ← i64Shr __bst_24.2.2 (1 : I64)
            let v ← sliceGet ts (__bst_24.1 + half - (1 : I64))
            if v < key then
              pure (LoopStep.cont (ρ := I64) (__bst_24.1 + half, __bst_24.2.1, __bst_24.2.2 - half))
            else
              pure (LoopStep.cont (ρ := I64) (__bst_24.1, __bst_24.2.1, __bst_24.2.2 - half)))
          (lo, n, rem) = .ok (LoopOut.done (ρ := I64) (lo', n, (1 : I64))) ∧
        lo.toInt ≤ lo'.toInt ∧ lo'.toInt < lo.toInt + rem.toInt := by
  intro k
  induction k with
  | zero =>
    intro fuel lo n rem hfuel hlo hrem hbound hpow
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold whileLoop
      have hrem1 : rem.toInt = 1 := by simp only [Nat.pow_zero] at hpow; omega
      have h1 : (1 : I64).toInt = 1 := rfl
      have hng : ¬(rem > (1 : I64)) := by
        intro h
        have hlt := Int64.lt_iff_toInt_lt.mp h
        omega
      have hreq : rem = (1 : I64) := Int64.toInt_inj.mp hrem1
      simp only [hreq]
      exact ⟨lo, rfl, Int.le_refl _, by omega⟩
  | succ k ih =>
    intro fuel lo n rem hfuel hlo hrem hbound hpow
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold whileLoop
      by_cases hgt : rem > (1 : I64)
      · simp only [result_pure_eq, result_bind_ok, hgt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrem_gt : (1 : Int) < rem.toInt := by
          have hlt := Int64.lt_iff_toInt_lt.mp hgt
          have h1 : (1 : I64).toInt = 1 := rfl
          omega
        have hshr_ok : i64Shr rem (1 : I64) = .ok (rem >>> (1 : I64)) := i64Shr_one_ok rem
        have hhalf_toInt : (rem >>> (1 : I64)).toInt = rem.toInt / 2 := i64_shr_one_toInt rem (by omega)
        have hmin : i64MinInt ≤ 0 := by unfold i64MinInt; omega
        have hmid_toInt : (lo + (rem >>> (1 : I64))).toInt = lo.toInt + rem.toInt / 2 := by
          have := i64_add_toInt (a := lo) (b := rem >>> (1 : I64)) (by omega) (by omega); omega
        have hmid1_toInt : (lo + (rem >>> (1 : I64)) - (1 : I64)).toInt = lo.toInt + rem.toInt / 2 - 1 := by
          have h1 : (1 : I64).toInt = 1 := rfl
          have := i64_sub_toInt (a := lo + (rem >>> (1 : I64))) (b := (1 : I64)) (by omega) (by omega)
          omega
        have hrem'_toInt : (rem - (rem >>> (1 : I64))).toInt = rem.toInt - rem.toInt / 2 := by
          have := i64_sub_toInt (a := rem) (b := rem >>> (1 : I64)) (by omega) (by omega); omega
        have hmid1_lt : (lo + (rem >>> (1 : I64)) - (1 : I64)).toInt.toNat < ts.size := by omega
        have hget := sliceGet_ok_of_toInt ts (lo + (rem >>> (1 : I64)) - (1 : I64))
          (lo + (rem >>> (1 : I64)) - (1 : I64)).toInt.toNat (by omega) hmid1_lt
        rw [hshr_ok, result_bind_ok, hget, result_bind_ok]
        have hpow' : (rem - (rem >>> (1 : I64))).toInt.toNat ≤ 2 ^ k := by
          have h1 : (rem - (rem >>> (1 : I64))).toInt.toNat = rem.toInt.toNat - rem.toInt.toNat / 2 := by omega
          rw [h1]
          exact bsearch_step_halves (by omega) hpow
        by_cases hcmp : ts[(lo + (rem >>> (1 : I64)) - (1 : I64)).toInt.toNat]'hmid1_lt < key
        · simp only [hcmp, ↓reduceIte, result_bind_ok]
          obtain ⟨lo', hloop, hlo_le, hlo_lt⟩ := ih fuel (lo + (rem >>> (1 : I64))) n (rem - (rem >>> (1 : I64)))
            (by omega) (by omega) (by omega) (by omega) hpow'
          exact ⟨lo', hloop, by omega, by omega⟩
        · simp only [hcmp, ↓reduceIte, result_bind_ok]
          obtain ⟨lo', hloop, hlo_le, hlo_lt⟩ := ih fuel lo n (rem - (rem >>> (1 : I64)))
            (by omega) (by omega) (by omega) (by omega) hpow'
          exact ⟨lo', hloop, by omega, by omega⟩
      · have h1 : (1 : I64).toInt = 1 := rfl
        have hrem1 : rem.toInt = 1 := by
          have hle : rem.toInt ≤ 1 := Int.not_lt.mp (fun hc => hgt (Int64.lt_iff_toInt_lt.mpr (by omega)))
          omega
        have hreq : rem = (1 : I64) := Int64.toInt_inj.mp hrem1
        simp only [hreq]
        exact ⟨lo, rfl, Int.le_refl _, by omega⟩

/-- `#no_bounds_check` certification for `kernel.odin:738` (`asof_bsearch_num`):
    For ANY slice `ts` (even unsorted!) with `ts.size ≤ i64MaxInt` and any `fuel ≥ 64`,
    `asof_bsearch_num` is completely UB-free (every `sliceGet` and `i64Shr` is in bounds)
    and returns either `-1` or a valid slice index `0 ≤ idx < ts.size`. -/
theorem asof_bsearch_num_ub_free_and_bounds (ts : OdinSlice I64) (key : I64) (forward : OdinBool)
    (fuel : Nat) (hs : (ts.size : Int) ≤ i64MaxInt) (hfuel : 64 ≤ fuel) :
    ∃ idx : I64,
      asof_bsearch_num fuel ts key forward = .ok idx ∧
      (idx = (-1 : I64) ∨ (0 ≤ idx.toInt ∧ idx.toInt < (ts.size : Int))) := by
  unfold asof_bsearch_num
  rw [sliceLen_ok_of_le ts hs, result_bind_ok]
  have hmin : i64MinInt ≤ 0 := by unfold i64MinInt; omega
  have hlen_toInt : (Int64.ofInt (ts.size : Int)).toInt = (ts.size : Int) :=
    i64_ofInt_toInt_eq (by omega) hs
  have hpow63 : ts.size ≤ 2 ^ 63 := by
    have h63 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
    unfold i64MaxInt at hs; omega
  by_cases hzero : ts.size = 0
  · have hbeq : (Int64.ofInt (ts.size : Int) == (0 : I64)) = true := by
      apply beq_iff_eq.mpr; apply Int64.toInt_inj.mp; have hz : (0 : I64).toInt = 0 := rfl; rw [hlen_toInt, hz]; omega
    simp only [hbeq, ↓reduceIte, result_pure_eq]
    exact ⟨(-1 : I64), rfl, Or.inl rfl⟩
  · have hpos : 0 < ts.size := Nat.pos_of_ne_zero hzero
    have hbeq : (Int64.ofInt (ts.size : Int) == (0 : I64)) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      have := congrArg Int64.toInt heq
      rw [hlen_toInt] at this
      have hz : (0 : I64).toInt = 0 := rfl
      omega
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases forward with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hget0 : sliceGet ts (0 : I64) = .ok (ts[0]'hpos) :=
        sliceGet_ok_of_toInt ts (0 : I64) 0 rfl hpos
      rw [hget0, result_bind_ok]
      by_cases hlt0 : key < ts[0]'hpos
      · simp only [hlt0, ↓reduceIte, result_pure_eq]
        exact ⟨(-1 : I64), rfl, Or.inl rfl⟩
      · simp only [hlt0, ↓reduceIte]
        obtain ⟨lo', hloop, hlo_ge, hlo_lt⟩ := bsearch_back_loop_ub_free ts key hs 63 fuel
          (0 : I64) (Int64.ofInt (ts.size : Int)) (Int64.ofInt (ts.size : Int))
          (by omega) (by decide) (by rw [hlen_toInt]; omega)
          (by have hz : (0 : I64).toInt = 0 := rfl; rw [hz, hlen_toInt]; omega)
          (by rw [hlen_toInt]; omega)
        rw [hloop, result_bind_ok]
        have hz : (0 : I64).toInt = 0 := rfl
        exact ⟨lo', rfl, Or.inr ⟨by omega, by rw [hz, hlen_toInt] at hlo_lt; omega⟩⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hn1_toInt : (Int64.ofInt (ts.size : Int) - (1 : I64)).toInt = (ts.size : Int) - 1 := by
        have h1 : (1 : I64).toInt = 1 := rfl
        have := i64_sub_toInt (a := Int64.ofInt (ts.size : Int)) (b := (1 : I64))
          (by rw [hlen_toInt, h1]; omega) (by rw [hlen_toInt, h1]; omega)
        rw [hlen_toInt, h1] at this; exact this
      have hgetn : sliceGet ts (Int64.ofInt (ts.size : Int) - (1 : I64)) = .ok (ts[ts.size - 1]'(by omega)) :=
        sliceGet_ok_of_toInt ts _ (ts.size - 1) (by omega) (by omega)
      rw [hgetn, result_bind_ok]
      by_cases hgt : key > ts[ts.size - 1]'(by omega)
      · simp only [hgt, ↓reduceIte, result_pure_eq]
        exact ⟨(-1 : I64), rfl, Or.inl rfl⟩
      · simp only [hgt, ↓reduceIte]
        obtain ⟨lo', hloop, hlo_ge, hlo_lt⟩ := bsearch_fwd_loop_ub_free ts key hs 63 fuel
          (0 : I64) (Int64.ofInt (ts.size : Int)) (Int64.ofInt (ts.size : Int))
          (by omega) (by decide) (by rw [hlen_toInt]; omega)
          (by have hz : (0 : I64).toInt = 0 := rfl; rw [hz, hlen_toInt]; omega)
          (by rw [hlen_toInt]; omega)
        rw [hloop, result_bind_ok]
        have hz : (0 : I64).toInt = 0 := rfl
        exact ⟨lo', rfl, Or.inr ⟨by omega, by rw [hz, hlen_toInt] at hlo_lt; omega⟩⟩

/-- Correctness invariant induction for the backward binary search loop on sorted slices. -/
private theorem bsearch_back_loop_exact (ts : OdinSlice I64) (key : I64)
    (hsort : isSortedI64 ts) (hs : (ts.size : Int) ≤ i64MaxInt) :
    ∀ (k fuel : Nat) (lo n rem : I64),
      k + 1 ≤ fuel →
      0 ≤ lo.toInt →
      1 ≤ rem.toInt →
      lo.toInt + rem.toInt ≤ (ts.size : Int) →
      rem.toInt.toNat ≤ 2 ^ k →
      (∀ (hlo_lt : lo.toInt.toNat < ts.size), ts[lo.toInt.toNat]'hlo_lt ≤ key) →
      (∀ j (hj : j < ts.size), (lo.toInt + rem.toInt).toNat ≤ j → key < ts[j]'hj) →
      ∃ lo' : I64,
        whileLoop fuel
          (fun (__cst_14 : I64 × I64 × I64) => pure (decide (__cst_14.2.2 > (1 : I64))))
          (fun (__bst_15 : I64 × I64 × I64) => do
            let half ← i64Shr __bst_15.2.2 (1 : I64)
            let v ← sliceGet ts (__bst_15.1 + half)
            if v <= key then
              pure (LoopStep.cont (ρ := I64) (__bst_15.1 + half, __bst_15.2.1, __bst_15.2.2 - half))
            else
              pure (LoopStep.cont (ρ := I64) (__bst_15.1, __bst_15.2.1, __bst_15.2.2 - half)))
          (lo, n, rem) = .ok (LoopOut.done (ρ := I64) (lo', n, (1 : I64))) ∧
        0 ≤ lo'.toInt ∧ lo'.toInt < (ts.size : Int) ∧
        (∀ (h : lo'.toInt.toNat < ts.size), ts[lo'.toInt.toNat]'h ≤ key) ∧
        (∀ j (hj : j < ts.size), lo'.toInt.toNat < j → key < ts[j]'hj) := by
  intro k
  induction k with
  | zero =>
    intro fuel lo n rem hfuel hlo hrem hbound hpow hinv1 hinv2
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold whileLoop
      have hrem1 : rem.toInt = 1 := by simp only [Nat.pow_zero] at hpow; omega
      have hng : ¬(rem > (1 : I64)) := by
        intro h; have hlt := Int64.lt_iff_toInt_lt.mp h; have h1 : (1 : I64).toInt = 1 := rfl; omega
      have hreq : rem = (1 : I64) := Int64.toInt_inj.mp hrem1
      simp only [hreq]
      refine ⟨lo, rfl, hlo, by omega, hinv1, ?_⟩
      intro j hj hgt
      exact hinv2 j hj (by omega)
  | succ k ih =>
    intro fuel lo n rem hfuel hlo hrem hbound hpow hinv1 hinv2
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold whileLoop
      by_cases hgt : rem > (1 : I64)
      · simp only [result_pure_eq, result_bind_ok, hgt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrem_gt : (1 : Int) < rem.toInt := by
          have hlt := Int64.lt_iff_toInt_lt.mp hgt; have h1 : (1 : I64).toInt = 1 := rfl; omega
        have hshr_ok : i64Shr rem (1 : I64) = .ok (rem >>> (1 : I64)) := i64Shr_one_ok rem
        have hhalf_toInt : (rem >>> (1 : I64)).toInt = rem.toInt / 2 := i64_shr_one_toInt rem (by omega)
        have hmin : i64MinInt ≤ 0 := by unfold i64MinInt; omega
        have hmid_toInt : (lo + (rem >>> (1 : I64))).toInt = lo.toInt + rem.toInt / 2 := by
          have := i64_add_toInt (a := lo) (b := rem >>> (1 : I64)) (by omega) (by omega); omega
        have hrem'_toInt : (rem - (rem >>> (1 : I64))).toInt = rem.toInt - rem.toInt / 2 := by
          have := i64_sub_toInt (a := rem) (b := rem >>> (1 : I64)) (by omega) (by omega); omega
        have hmid_lt : (lo + (rem >>> (1 : I64))).toInt.toNat < ts.size := by omega
        have hget := sliceGet_ok_of_toInt ts (lo + (rem >>> (1 : I64)))
          (lo + (rem >>> (1 : I64))).toInt.toNat (by omega) hmid_lt
        rw [hshr_ok, result_bind_ok, hget, result_bind_ok]
        have hpow' : (rem - (rem >>> (1 : I64))).toInt.toNat ≤ 2 ^ k := by
          have h1 : (rem - (rem >>> (1 : I64))).toInt.toNat = rem.toInt.toNat - rem.toInt.toNat / 2 := by omega
          rw [h1]; exact bsearch_step_halves (by omega) hpow
        by_cases hcmp : ts[(lo + (rem >>> (1 : I64))).toInt.toNat]'hmid_lt <= key
        · simp only [hcmp, ↓reduceIte, result_bind_ok]
          exact ih fuel (lo + (rem >>> (1 : I64))) n (rem - (rem >>> (1 : I64)))
            (by omega) (by omega) (by omega) (by omega) hpow'
            (fun _ => hcmp)
            (fun j hj hge => hinv2 j hj (by omega))
        · simp only [hcmp, ↓reduceIte, result_bind_ok]
          have hkey_lt_mid : key < ts[(lo + (rem >>> (1 : I64))).toInt.toNat]'hmid_lt := by
            rw [Int64.lt_iff_toInt_lt]
            have : ¬(ts[(lo + (rem >>> (1 : I64))).toInt.toNat]'hmid_lt ≤ key) := hcmp
            rw [Int64.le_iff_toInt_le] at this
            omega
          exact ih fuel lo n (rem - (rem >>> (1 : I64)))
            (by omega) hlo (by omega) (by omega) hpow'
            hinv1
            (fun j hj hge => by
              have hmid_le_j : (lo + (rem >>> (1 : I64))).toInt.toNat ≤ j := by omega
              have hle := hsort _ j hmid_lt hj hmid_le_j
              rw [Int64.lt_iff_toInt_lt] at hkey_lt_mid ⊢
              rw [Int64.le_iff_toInt_le] at hle
              omega)
      · have hrem1 : rem.toInt = 1 := by
          have h1 : (1 : I64).toInt = 1 := rfl
          have hle : rem.toInt ≤ 1 := Int.not_lt.mp (fun hc => hgt (Int64.lt_iff_toInt_lt.mpr (by omega)))
          omega
        have hreq : rem = (1 : I64) := Int64.toInt_inj.mp hrem1
        simp only [hreq]
        exact ⟨lo, rfl, hlo, by omega, hinv1, fun j hj hgt' => hinv2 j hj (by omega)⟩

/-- Correctness invariant induction for the forward binary search loop on sorted slices. -/
private theorem bsearch_fwd_loop_exact (ts : OdinSlice I64) (key : I64)
    (hsort : isSortedI64 ts) (hs : (ts.size : Int) ≤ i64MaxInt) :
    ∀ (k fuel : Nat) (lo n rem : I64),
      k + 1 ≤ fuel →
      0 ≤ lo.toInt →
      1 ≤ rem.toInt →
      lo.toInt + rem.toInt ≤ (ts.size : Int) →
      rem.toInt.toNat ≤ 2 ^ k →
      (∀ i (hi : i < ts.size), i < lo.toInt.toNat → ts[i]'hi < key) →
      (∀ (hhi : (lo.toInt + rem.toInt - 1).toNat < ts.size),
        key ≤ ts[(lo.toInt + rem.toInt - 1).toNat]'hhi) →
      ∃ lo' : I64,
        whileLoop fuel
          (fun (__cst_23 : I64 × I64 × I64) => pure (decide (__cst_23.2.2 > (1 : I64))))
          (fun (__bst_24 : I64 × I64 × I64) => do
            let half ← i64Shr __bst_24.2.2 (1 : I64)
            let v ← sliceGet ts (__bst_24.1 + half - (1 : I64))
            if v < key then
              pure (LoopStep.cont (ρ := I64) (__bst_24.1 + half, __bst_24.2.1, __bst_24.2.2 - half))
            else
              pure (LoopStep.cont (ρ := I64) (__bst_24.1, __bst_24.2.1, __bst_24.2.2 - half)))
          (lo, n, rem) = .ok (LoopOut.done (ρ := I64) (lo', n, (1 : I64))) ∧
        0 ≤ lo'.toInt ∧ lo'.toInt < (ts.size : Int) ∧
        (∀ (h : lo'.toInt.toNat < ts.size), key ≤ ts[lo'.toInt.toNat]'h) ∧
        (∀ i (hi : i < ts.size), i < lo'.toInt.toNat → ts[i]'hi < key) := by
  intro k
  induction k with
  | zero =>
    intro fuel lo n rem hfuel hlo hrem hbound hpow hinv1 hinv2
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold whileLoop
      have hrem1 : rem.toInt = 1 := by simp only [Nat.pow_zero] at hpow; omega
      have hng : ¬(rem > (1 : I64)) := by
        intro h; have hlt := Int64.lt_iff_toInt_lt.mp h; have h1 : (1 : I64).toInt = 1 := rfl; omega
      have hreq : rem = (1 : I64) := Int64.toInt_inj.mp hrem1
      simp only [hreq]
      refine ⟨lo, rfl, hlo, by omega, ?_, hinv1⟩
      intro hlt
      have heq : (lo.toInt + rem.toInt - 1).toNat = lo.toInt.toNat := by omega
      have h2 := hinv2 (by omega)
      simpa only [heq] using h2
  | succ k ih =>
    intro fuel lo n rem hfuel hlo hrem hbound hpow hinv1 hinv2
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold whileLoop
      by_cases hgt : rem > (1 : I64)
      · simp only [result_pure_eq, result_bind_ok, hgt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrem_gt : (1 : Int) < rem.toInt := by
          have hlt := Int64.lt_iff_toInt_lt.mp hgt; have h1 : (1 : I64).toInt = 1 := rfl; omega
        have hshr_ok : i64Shr rem (1 : I64) = .ok (rem >>> (1 : I64)) := i64Shr_one_ok rem
        have hhalf_toInt : (rem >>> (1 : I64)).toInt = rem.toInt / 2 := i64_shr_one_toInt rem (by omega)
        have hmin : i64MinInt ≤ 0 := by unfold i64MinInt; omega
        have hmid_toInt : (lo + (rem >>> (1 : I64))).toInt = lo.toInt + rem.toInt / 2 := by
          have := i64_add_toInt (a := lo) (b := rem >>> (1 : I64)) (by omega) (by omega); omega
        have hmid1_toInt : (lo + (rem >>> (1 : I64)) - (1 : I64)).toInt = lo.toInt + rem.toInt / 2 - 1 := by
          have h1 : (1 : I64).toInt = 1 := rfl
          have := i64_sub_toInt (a := lo + (rem >>> (1 : I64))) (b := (1 : I64)) (by omega) (by omega)
          omega
        have hrem'_toInt : (rem - (rem >>> (1 : I64))).toInt = rem.toInt - rem.toInt / 2 := by
          have := i64_sub_toInt (a := rem) (b := rem >>> (1 : I64)) (by omega) (by omega); omega
        have hmid1_lt : (lo + (rem >>> (1 : I64)) - (1 : I64)).toInt.toNat < ts.size := by omega
        have hget := sliceGet_ok_of_toInt ts (lo + (rem >>> (1 : I64)) - (1 : I64))
          (lo + (rem >>> (1 : I64)) - (1 : I64)).toInt.toNat (by omega) hmid1_lt
        rw [hshr_ok, result_bind_ok, hget, result_bind_ok]
        have hpow' : (rem - (rem >>> (1 : I64))).toInt.toNat ≤ 2 ^ k := by
          have h1 : (rem - (rem >>> (1 : I64))).toInt.toNat = rem.toInt.toNat - rem.toInt.toNat / 2 := by omega
          rw [h1]; exact bsearch_step_halves (by omega) hpow
        by_cases hcmp : ts[(lo + (rem >>> (1 : I64)) - (1 : I64)).toInt.toNat]'hmid1_lt < key
        · simp only [hcmp, ↓reduceIte, result_bind_ok]
          exact ih fuel (lo + (rem >>> (1 : I64))) n (rem - (rem >>> (1 : I64)))
            (by omega) (by omega) (by omega) (by omega) hpow'
            (fun i hi hlt => by
              have hle_mid1 : i ≤ (lo + (rem >>> (1 : I64)) - (1 : I64)).toInt.toNat := by omega
              have hle := hsort i _ hi hmid1_lt hle_mid1
              rw [Int64.lt_iff_toInt_lt] at hcmp ⊢
              rw [Int64.le_iff_toInt_le] at hle
              omega)
            (fun hhi => by
              have heq : ((lo + (rem >>> (1 : I64))).toInt + (rem - (rem >>> (1 : I64))).toInt - 1).toNat =
                  (lo.toInt + rem.toInt - 1).toNat := by omega
              have h2 := hinv2 (by omega)
              simpa only [heq] using h2)
        · simp only [hcmp, ↓reduceIte, result_bind_ok]
          have hkey_le_mid1 : key ≤ ts[(lo + (rem >>> (1 : I64)) - (1 : I64)).toInt.toNat]'hmid1_lt := by
            rw [Int64.le_iff_toInt_le]
            have : ¬(ts[(lo + (rem >>> (1 : I64)) - (1 : I64)).toInt.toNat]'hmid1_lt < key) := hcmp
            rw [Int64.lt_iff_toInt_lt] at this
            omega
          exact ih fuel lo n (rem - (rem >>> (1 : I64)))
            (by omega) hlo (by omega) (by omega) hpow'
            hinv1
            (fun hhi => by
              have hmid1_le : (lo + (rem >>> (1 : I64)) - (1 : I64)).toInt.toNat ≤
                  (lo.toInt + (rem - (rem >>> (1 : I64))).toInt - 1).toNat := by omega
              have hle := hsort _ _ hmid1_lt hhi hmid1_le
              rw [Int64.le_iff_toInt_le] at hkey_le_mid1 hle ⊢
              omega)
      · have hrem1 : rem.toInt = 1 := by
          have h1 : (1 : I64).toInt = 1 := rfl
          have hle : rem.toInt ≤ 1 := Int.not_lt.mp (fun hc => hgt (Int64.lt_iff_toInt_lt.mpr (by omega)))
          omega
        have hreq : rem = (1 : I64) := Int64.toInt_inj.mp hrem1
        simp only [hreq]
        refine ⟨lo, rfl, hlo, by omega, ?_, hinv1⟩
        intro hlt
        have heq : (lo.toInt + rem.toInt - 1).toNat = lo.toInt.toNat := by omega
        have h2 := hinv2 (by omega)
        simpa only [heq] using h2

/-- Exact backward ASOF search specification (`forward = false`):
    On any sorted `ts` (`ts.size ≤ i64MaxInt`, `fuel ≥ 64`):
    - returns `-1` if `ts` is empty or `key < ts[0]`;
    - otherwise returns the unique greatest index `idx` such that `ts[idx] ≤ key`
      (and every `j > idx` satisfies `key < ts[j]`). -/
theorem asof_bsearch_num_backward_exact (ts : OdinSlice I64) (key : I64) (fuel : Nat)
    (hsort : isSortedI64 ts) (hs : (ts.size : Int) ≤ i64MaxInt) (hfuel : 64 ≤ fuel) :
    (ts.size = 0 → asof_bsearch_num fuel ts key false = .ok (-1 : I64)) ∧
    (∀ hpos : 0 < ts.size, key < ts[0]'hpos → asof_bsearch_num fuel ts key false = .ok (-1 : I64)) ∧
    (∀ hpos : 0 < ts.size, ts[0]'hpos ≤ key →
      ∃ idx : I64,
        asof_bsearch_num fuel ts key false = .ok idx ∧
        0 ≤ idx.toInt ∧ idx.toInt < (ts.size : Int) ∧
        (∀ h : idx.toInt.toNat < ts.size, ts[idx.toInt.toNat]'h ≤ key) ∧
        (∀ j (hj : j < ts.size), idx.toInt.toNat < j → key < ts[j]'hj)) := by
  have hmin : i64MinInt ≤ 0 := by unfold i64MinInt; omega
  have hlen_toInt : (Int64.ofInt (ts.size : Int)).toInt = (ts.size : Int) :=
    i64_ofInt_toInt_eq (by omega) hs
  have hpow63 : ts.size ≤ 2 ^ 63 := by
    have h63 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
    unfold i64MaxInt at hs; omega
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    unfold asof_bsearch_num
    rw [sliceLen_ok_of_le ts hs, result_bind_ok]
    have hbeq : (Int64.ofInt (ts.size : Int) == (0 : I64)) = true := by
      apply beq_iff_eq.mpr; apply Int64.toInt_inj.mp; have hz : (0 : I64).toInt = 0 := rfl; rw [hlen_toInt, hz]; omega
    simp only [hbeq, ↓reduceIte, result_pure_eq]
  · intro hpos hlt0
    unfold asof_bsearch_num
    rw [sliceLen_ok_of_le ts hs, result_bind_ok]
    have hbeq : (Int64.ofInt (ts.size : Int) == (0 : I64)) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq; have := congrArg Int64.toInt heq; rw [hlen_toInt] at this
      have hz : (0 : I64).toInt = 0 := rfl; omega
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [sliceGet_ok_of_toInt ts (0 : I64) 0 rfl hpos, result_bind_ok]
    simp only [hlt0, ↓reduceIte, result_pure_eq]
  · intro hpos hle0
    unfold asof_bsearch_num
    rw [sliceLen_ok_of_le ts hs, result_bind_ok]
    have hbeq : (Int64.ofInt (ts.size : Int) == (0 : I64)) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq; have := congrArg Int64.toInt heq; rw [hlen_toInt] at this
      have hz : (0 : I64).toInt = 0 := rfl; omega
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [sliceGet_ok_of_toInt ts (0 : I64) 0 rfl hpos, result_bind_ok]
    have hnotlt : ¬(key < ts[0]'hpos) := by
      rw [Int64.lt_iff_toInt_lt]; rw [Int64.le_iff_toInt_le] at hle0; omega
    simp only [hnotlt, ↓reduceIte]
    have hz : (0 : I64).toInt = 0 := rfl
    obtain ⟨lo', hloop, hge0, hlt_sz, hle_k, hgt_k⟩ := bsearch_back_loop_exact ts key hsort hs 63 fuel
      (0 : I64) (Int64.ofInt (ts.size : Int)) (Int64.ofInt (ts.size : Int))
      (by omega) (by omega) (by rw [hlen_toInt]; omega) (by rw [hz, hlen_toInt]; omega)
      (by rw [hlen_toInt]; omega)
      (fun _ => hle0)
      (fun j hj hge => by rw [hz, hlen_toInt] at hge; omega)
    rw [hloop, result_bind_ok]
    exact ⟨lo', rfl, hge0, hlt_sz, hle_k, hgt_k⟩

/-- Exact forward ASOF search specification (`forward = true`):
    On any sorted `ts` (`ts.size ≤ i64MaxInt`, `fuel ≥ 64`):
    - returns `-1` if `ts` is empty or `ts[n - 1] < key`;
    - otherwise returns the unique least index `idx` such that `key ≤ ts[idx]`
      (and every `i < idx` satisfies `ts[i] < key`). -/
theorem asof_bsearch_num_forward_exact (ts : OdinSlice I64) (key : I64) (fuel : Nat)
    (hsort : isSortedI64 ts) (hs : (ts.size : Int) ≤ i64MaxInt) (hfuel : 64 ≤ fuel) :
    (ts.size = 0 → asof_bsearch_num fuel ts key true = .ok (-1 : I64)) ∧
    (∀ hpos : 0 < ts.size, ts[ts.size - 1]'(Nat.sub_lt hpos Nat.one_pos) < key →
      asof_bsearch_num fuel ts key true = .ok (-1 : I64)) ∧
    (∀ hpos : 0 < ts.size, key ≤ ts[ts.size - 1]'(Nat.sub_lt hpos Nat.one_pos) →
      ∃ idx : I64,
        asof_bsearch_num fuel ts key true = .ok idx ∧
        0 ≤ idx.toInt ∧ idx.toInt < (ts.size : Int) ∧
        (∀ h : idx.toInt.toNat < ts.size, key ≤ ts[idx.toInt.toNat]'h) ∧
        (∀ i (hi : i < ts.size), i < idx.toInt.toNat → ts[i]'hi < key)) := by
  have hmin : i64MinInt ≤ 0 := by unfold i64MinInt; omega
  have hlen_toInt : (Int64.ofInt (ts.size : Int)).toInt = (ts.size : Int) :=
    i64_ofInt_toInt_eq (by omega) hs
  have hpow63 : ts.size ≤ 2 ^ 63 := by
    have h63 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
    unfold i64MaxInt at hs; omega
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    unfold asof_bsearch_num
    rw [sliceLen_ok_of_le ts hs, result_bind_ok]
    have hbeq : (Int64.ofInt (ts.size : Int) == (0 : I64)) = true := by
      apply beq_iff_eq.mpr; apply Int64.toInt_inj.mp; have hz : (0 : I64).toInt = 0 := rfl; rw [hlen_toInt, hz]; omega
    simp only [hbeq, ↓reduceIte, result_pure_eq]
  · intro hpos hgt
    unfold asof_bsearch_num
    rw [sliceLen_ok_of_le ts hs, result_bind_ok]
    have hbeq : (Int64.ofInt (ts.size : Int) == (0 : I64)) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq; have := congrArg Int64.toInt heq; rw [hlen_toInt] at this
      have hz : (0 : I64).toInt = 0 := rfl; omega
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    have hn1_toInt : (Int64.ofInt (ts.size : Int) - (1 : I64)).toInt = (ts.size : Int) - 1 := by
      have h1 : (1 : I64).toInt = 1 := rfl
      have := i64_sub_toInt (a := Int64.ofInt (ts.size : Int)) (b := (1 : I64))
        (by rw [hlen_toInt, h1]; omega) (by rw [hlen_toInt, h1]; omega)
      rw [hlen_toInt, h1] at this; exact this
    rw [sliceGet_ok_of_toInt ts _ (ts.size - 1) (by omega) (by omega), result_bind_ok]
    have hgt' : key > ts[ts.size - 1]'(by omega) := hgt
    simp only [hgt', ↓reduceIte, result_pure_eq]
  · intro hpos hle
    unfold asof_bsearch_num
    rw [sliceLen_ok_of_le ts hs, result_bind_ok]
    have hbeq : (Int64.ofInt (ts.size : Int) == (0 : I64)) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq; have := congrArg Int64.toInt heq; rw [hlen_toInt] at this
      have hz : (0 : I64).toInt = 0 := rfl; omega
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    have hn1_toInt : (Int64.ofInt (ts.size : Int) - (1 : I64)).toInt = (ts.size : Int) - 1 := by
      have h1 : (1 : I64).toInt = 1 := rfl
      have := i64_sub_toInt (a := Int64.ofInt (ts.size : Int)) (b := (1 : I64))
        (by rw [hlen_toInt, h1]; omega) (by rw [hlen_toInt, h1]; omega)
      rw [hlen_toInt, h1] at this; exact this
    rw [sliceGet_ok_of_toInt ts _ (ts.size - 1) (by omega) (by omega), result_bind_ok]
    have hnotgt : ¬(key > ts[ts.size - 1]'(by omega)) := by
      intro hc
      have hlt := Int64.lt_iff_toInt_lt.mp hc
      have hle' := Int64.le_iff_toInt_le.mp hle
      omega
    simp only [hnotgt, ↓reduceIte]
    have hz : (0 : I64).toInt = 0 := rfl
    obtain ⟨lo', hloop, hge0, hlt_sz, hle_k, hlt_k⟩ := bsearch_fwd_loop_exact ts key hsort hs 63 fuel
      (0 : I64) (Int64.ofInt (ts.size : Int)) (Int64.ofInt (ts.size : Int))
      (by omega) (by omega) (by rw [hlen_toInt]; omega) (by rw [hz, hlen_toInt]; omega)
      (by rw [hlen_toInt]; omega)
      (fun i _ hlt => by rw [hz] at hlt; omega)
      (fun hhi => by
        have heq : ((0 : I64).toInt + (Int64.ofInt (ts.size : Int)).toInt - 1).toNat = ts.size - 1 := by
          rw [hz, hlen_toInt]; omega
        simpa only [heq] using hle)
    rw [hloop, result_bind_ok]
    exact ⟨lo', rfl, hge0, hlt_sz, hle_k, hlt_k⟩

/-- Golden vectors for `asof_bsearch_num`: empty, singleton, duplicates (backward returns rightmost match,
    forward returns leftmost match), out-of-range keys, and negative timestamps. -/
theorem asof_bsearch_num_golden_vectors :
    asof_bsearch_num 8 wEmptySlice (10 : I64) false = .ok (-1 : I64) ∧
    asof_bsearch_num 8 wEmptySlice (10 : I64) true = .ok (-1 : I64) ∧
    asof_bsearch_num 8 wSingleSlice (41 : I64) false = .ok (-1 : I64) ∧
    asof_bsearch_num 8 wSingleSlice (42 : I64) false = .ok (0 : I64) ∧
    asof_bsearch_num 8 wSingleSlice (43 : I64) true = .ok (-1 : I64) ∧
    asof_bsearch_num 8 wSingleSlice (42 : I64) true = .ok (0 : I64) ∧
    asof_bsearch_num 8 wSorted5 (5 : I64) false = .ok (-1 : I64) ∧
    asof_bsearch_num 8 wSorted5 (25 : I64) false = .ok (1 : I64) ∧
    asof_bsearch_num 8 wSorted5 (50 : I64) false = .ok (4 : I64) ∧
    asof_bsearch_num 8 wSorted5 (25 : I64) true = .ok (2 : I64) ∧
    asof_bsearch_num 8 wSorted5 (55 : I64) true = .ok (-1 : I64) ∧
    asof_bsearch_num 8 wSortedDups6 (20 : I64) false = .ok (3 : I64) ∧
    asof_bsearch_num 8 wSortedDups6 (20 : I64) true = .ok (1 : I64) ∧
    asof_bsearch_num 8 wSortedNeg3 (-50 : I64) false = .ok (0 : I64) ∧
    asof_bsearch_num 8 wSortedNeg3 (-50 : I64) true = .ok (1 : I64) := by
  decide +kernel

/-! ## Section 3: `f64_total_cmp` and `f64_key_bits` -/

/-- Exact specification and strict weak ordering properties of `kernel.odin:f64_total_cmp`:
    - exact match with `f64TotalCmpSpec`, output always in `{-1, 0, 1}`;
    - under `StandardF64Order`: reflexive, antisymmetric, transitive on `<` and `≤`,
      NaN is the unique maximum equivalence class, and `-0.0` compares equal to `+0.0`. -/
theorem f64_total_cmp_exact_and_swo :
    (∀ a b : OdinFloat64,
      f64_total_cmp a b = .ok (f64TotalCmpSpec a b) ∧
      (f64TotalCmpSpec a b = (-1 : I64) ∨ f64TotalCmpSpec a b = (0 : I64) ∨ f64TotalCmpSpec a b = (1 : I64))) ∧
    (StandardF64Order →
      (∀ a : OdinFloat64, f64TotalCmpSpec a a = (0 : I64)) ∧
      (∀ a b : OdinFloat64, f64TotalCmpSpec a b = -(f64TotalCmpSpec b a)) ∧
      (∀ a b c : OdinFloat64,
        f64TotalCmpSpec a b = (-1 : I64) → f64TotalCmpSpec b c = (-1 : I64) →
        f64TotalCmpSpec a c = (-1 : I64)) ∧
      (∀ a b c : OdinFloat64,
        f64TotalCmpSpec a b ≤ (0 : I64) → f64TotalCmpSpec b c ≤ (0 : I64) →
        f64TotalCmpSpec a c ≤ (0 : I64)) ∧
      (∀ a b : OdinFloat64, odinFloatIsNaN a = true → odinFloatIsNaN b = false →
        f64TotalCmpSpec a b = (1 : I64)) ∧
      (∀ a b : OdinFloat64, odinFloatIsNaN a = true → odinFloatIsNaN b = true →
        f64TotalCmpSpec a b = (0 : I64)) ∧
      f64TotalCmpSpec (-0.0 : OdinFloat64) (0.0 : OdinFloat64) = (0 : I64)) := by
  have hexact : ∀ a b : OdinFloat64, f64_total_cmp a b = .ok (f64TotalCmpSpec a b) := by
    intro a b
    unfold f64_total_cmp f64TotalCmpSpec
    by_cases h1 : a < b
    · simp only [h1, ↓reduceIte, result_pure_eq]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : a > b
      · simp only [h2, ↓reduceIte, result_pure_eq]
      · simp only [h2, ↓reduceIte, result_pure_eq]
  refine ⟨fun a b => ⟨hexact a b, ?_⟩, ?_⟩
  · unfold f64TotalCmpSpec
    by_cases h1 : a < b
    · simp only [h1, ↓reduceIte]; exact Or.inl trivial
    · simp only [h1, ↓reduceIte]
      by_cases h2 : a > b
      · simp only [h2, ↓reduceIte]; exact Or.inr (Or.inr trivial)
      · simp only [h2, ↓reduceIte]
        cases ha : odinFloatIsNaN a <;> cases hb : odinFloatIsNaN b <;> decide
  · intro hord
    have hcmp_neg1_iff : ∀ a b, f64TotalCmpSpec a b = (-1 : I64) ↔
        a < b ∨ (odinFloatIsNaN a = false ∧ odinFloatIsNaN b = true) := by
      intro a b
      unfold f64TotalCmpSpec
      by_cases h1 : a < b
      · simp only [h1, ↓reduceIte, true_or]
      · simp only [h1, ↓reduceIte, false_or]
        by_cases h2 : a > b
        · simp only [h2, ↓reduceIte]
          have hba : b < a := (hord.gt_iff_lt a b).mp h2
          constructor
          · intro hc; cases hc
          · intro ⟨_, hnb⟩; exact absurd hba (hord.nan_not_lt_left b a hnb)
        · simp only [h2, ↓reduceIte]
          cases ha : odinFloatIsNaN a <;> cases hb : odinFloatIsNaN b <;> decide
    have hcmp_le0_iff : ∀ a b, f64TotalCmpSpec a b ≤ (0 : I64) ↔
        (odinFloatIsNaN b = true ∨ (odinFloatIsNaN a = false ∧ ¬(b < a))) := by
      intro a b
      unfold f64TotalCmpSpec
      by_cases h1 : a < b
      · simp only [h1, ↓reduceIte]
        have hnba : ¬(b < a) := hord.lt_asym a b h1
        have hna : odinFloatIsNaN a = false := by
          cases ha : odinFloatIsNaN a
          · rfl
          · exact absurd h1 (hord.nan_not_lt_left a b ha)
        simp only [hna, hnba, not_false_eq_true, and_self, or_true, iff_true]
        decide
      · simp only [h1, ↓reduceIte]
        by_cases h2 : a > b
        · simp only [h2, ↓reduceIte]
          have hba : b < a := (hord.gt_iff_lt a b).mp h2
          have hnb : odinFloatIsNaN b = false := by
            cases hb : odinFloatIsNaN b
            · rfl
            · exact absurd hba (hord.nan_not_lt_left b a hb)
          simp only [hnb, Bool.false_eq_true, not_true_eq_false, and_false, or_false, iff_false]
          decide
        · simp only [h2, ↓reduceIte]
          have hnba : ¬(b < a) := fun hba => h2 ((hord.gt_iff_lt a b).mpr hba)
          cases ha : odinFloatIsNaN a <;> cases hb : odinFloatIsNaN b <;>
            simp <;> decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      unfold f64TotalCmpSpec
      have h1 : ¬(a < a) := hord.lt_irrefl a
      simp only [h1, ↓reduceIte, beq_self_eq_true]
    · intro a b
      unfold f64TotalCmpSpec
      by_cases h1 : a < b
      · have hnot_ba : ¬(b < a) := hord.lt_asym a b h1
        simp only [h1, hnot_ba, ↓reduceIte]
      · by_cases h2 : a > b
        · simp only [h1, h2, ↓reduceIte]
          decide
        · simp only [h1, h2, ↓reduceIte]
          cases ha : odinFloatIsNaN a <;> cases hb : odinFloatIsNaN b <;> decide
    · intro a b c hab hbc
      rw [hcmp_neg1_iff] at hab hbc ⊢
      rcases hab with hab | ⟨hna, hnb⟩
      · rcases hbc with hbc | ⟨_, hnc⟩
        · exact Or.inl (hord.lt_trans a b c hab hbc)
        · have hna : odinFloatIsNaN a = false := by
            cases ha : odinFloatIsNaN a
            · rfl
            · exact absurd hab (hord.nan_not_lt_left a b ha)
          exact Or.inr ⟨hna, hnc⟩
      · rcases hbc with hbc | ⟨hnb', _⟩
        · exact absurd hbc (hord.nan_not_lt_left b c hnb)
        · rw [hnb] at hnb'; cases hnb'
    · intro a b c hab hbc
      rw [hcmp_le0_iff] at hab hbc ⊢
      rcases hbc with hnc | ⟨hnb, hncb⟩
      · exact Or.inl hnc
      · rcases hab with hnb' | ⟨hna, hnba⟩
        · rw [hnb] at hnb'; cases hnb'
        · refine Or.inr ⟨hna, ?_⟩
          intro hca
          have hnc : odinFloatIsNaN c = false := by
            cases hc : odinFloatIsNaN c
            · rfl
            · exact absurd hca (hord.nan_not_lt_left c a hc)
          by_cases hab' : a < b
          · have hcb : c < b := hord.lt_trans c a b hca hab'
            exact hncb hcb
          · by_cases hbc' : b < c
            · have hba : b < a := hord.lt_trans b c a hbc' hca
              exact hnba hba
            · have ⟨_, hnca⟩ := hord.non_nan_eq_trans a b c hna hnb hnc hab' hnba hbc' hncb
              exact hnca hca
    · intro a b ha hb
      unfold f64TotalCmpSpec
      have h1 : ¬(a < b) := hord.nan_not_lt_left a b ha
      have h2 : ¬(a > b) := fun h => hord.nan_not_lt_right b a ha ((hord.gt_iff_lt a b).mp h)
      simp only [h1, h2, ha, hb, ↓reduceIte]
      decide
    · intro a b ha hb
      unfold f64TotalCmpSpec
      have h1 : ¬(a < b) := hord.nan_not_lt_left a b ha
      have h2 : ¬(a > b) := fun h => hord.nan_not_lt_right b a ha ((hord.gt_iff_lt a b).mp h)
      simp only [h1, h2, ha, hb, ↓reduceIte]
      decide
    · unfold f64TotalCmpSpec
      have h1 : ¬((-0.0 : OdinFloat64) < (0.0 : OdinFloat64)) := hord.negZero_not_lt_posZero
      have h2 : ¬((-0.0 : OdinFloat64) > (0.0 : OdinFloat64)) :=
        fun h => hord.posZero_not_lt_negZero ((hord.gt_iff_lt _ _).mp h)
      simp only [h1, h2, hord.negZero_not_nan, hord.posZero_not_nan, ↓reduceIte, beq_self_eq_true]

/-- Exact specification and canonicalization invariants of `kernel.odin:f64_key_bits`:
    - exact match with `f64KeyBitsSpec` (total, UB-free);
    - every NaN maps to the canonical quiet NaN bit pattern `0x7ff8_0000_0000_0000` (which satisfies `F64Bits.isNaN`);
    - every signed zero (`¬isNaN ∧ v == 0.0`) maps to `0 : U64`;
    - every non-NaN, non-zero value maps to its raw IEEE-754 `u64` bits. -/
theorem f64_key_bits_exact_and_canonical :
    (∀ v : OdinFloat64, f64_key_bits v = .ok (f64KeyBitsSpec v)) ∧
    (F64Bits.mk canonicalNaNBits).isNaN = true ∧
    (∀ v : OdinFloat64, odinFloatIsNaN v = true → f64_key_bits v = .ok canonicalNaNBits) ∧
    (∀ v : OdinFloat64, odinFloatIsNaN v = false → (v == (0.0 : OdinFloat64)) = true →
      f64_key_bits v = .ok (0 : U64)) ∧
    (∀ v : OdinFloat64, odinFloatIsNaN v = false → (v == (0.0 : OdinFloat64)) = false →
      f64_key_bits v = .ok (f64ToU64Bits v)) := by
  have hexact : ∀ v : OdinFloat64, f64_key_bits v = .ok (f64KeyBitsSpec v) := by
    intro v
    unfold f64_key_bits f64KeyBitsSpec canonicalNaNBits
    cases h : odinFloatIsNaN v <;> rfl
  refine ⟨hexact, ?_, ?_, ?_, ?_⟩
  · exact F64Bits.qNaN_isNaN
  · intro v hnan
    rw [hexact v]; unfold f64KeyBitsSpec; simp only [hnan, ↓reduceIte]
  · intro v hnotnan hz
    rw [hexact v]; unfold f64KeyBitsSpec; simp only [hnotnan, Bool.false_eq_true, ↓reduceIte, hz]
  · intro v hnotnan hnz
    rw [hexact v]; unfold f64KeyBitsSpec; simp only [hnotnan, Bool.false_eq_true, ↓reduceIte, hnz]

end TinyQueryVerified.Stage28KernelBoundsProof
