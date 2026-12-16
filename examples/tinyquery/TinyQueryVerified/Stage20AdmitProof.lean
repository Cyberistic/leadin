import LeadinTrusted.Semantics
import TinyQueryVerified.Stage20AdmitCaptured
import TinyQueryVerified.Stage20AdmitSpec

open LeadinTrusted
open TinyQueryVerified.Stage20AdmitCaptured
open TinyQueryVerified.Stage20AdmitSpec

namespace TinyQueryVerified.Stage20AdmitProof

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (Result.ok a >>= f) = f a := rfl

private theorem i64_le_iff (a b : I64) : (a ≤ b) ↔ a.toInt ≤ b.toInt := by
  exact Int64.le_iff_toInt_le

private theorem i64_lt_iff (a b : I64) : (a < b) ↔ a.toInt < b.toInt := by
  exact Int64.lt_iff_toInt_lt

private theorem i64_ofInt_toInt_of_range {x : Int}
    (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (Int64.ofInt x).toInt = x := by
  rw [Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 2 ^ 64 := by decide
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64_mul_toInt_of_range {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt * b.toInt)
    (hhi : a.toInt * b.toInt < 2 ^ 63) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [Int64.toInt_mul]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64Div_pos_max (w : I64) (hw : 0 < w.toInt) :
    i64Div (Int64.ofInt i64MaxInt) w =
      Result.ok (Int64.ofInt (i64MaxInt / w.toInt)) := by
  unfold i64Div
  have hw_ne0 : (w == (0 : I64)) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro h
    subst h
    simp at hw
  have hmax_toInt : (Int64.ofInt i64MaxInt).toInt = i64MaxInt := by decide
  have hmin_ne : (i64MaxInt == i64MinInt) = false := by decide
  simp only [hw_ne0, Bool.false_eq_true, ↓reduceIte, hmax_toInt, hmin_ne, Bool.false_and]
  have htdiv : Int.tdiv i64MaxInt w.toInt = i64MaxInt / w.toInt := by
    exact Int.tdiv_eq_ediv_of_nonneg (by unfold i64MaxInt; omega)
  rw [htdiv]

private theorem int_mul_le_iff_le_ediv_pos {r w m : Int} (hw : 0 < w) (hm : 0 ≤ m) :
    r * w ≤ m ↔ r ≤ m / w := by
  constructor
  · intro h
    have hq := Int.ediv_le_ediv hw h
    have hmul : (r * w) / w = r := Int.mul_ediv_cancel r (by omega)
    omega
  · intro h
    have h1 : r * w ≤ (m / w) * w := Int.mul_le_mul_of_nonneg_right h (by omega)
    have h2 : (m / w) * w ≤ m := Int.ediv_mul_le m (by omega)
    omega

/-- `key_kind_name` matches the exact ASCII label for every `Key_Kind` constructor
    (and is always UB-free). -/
theorem key_kind_name_exact (k : Key_Kind) :
    key_kind_name k = Result.ok (expectedKeyKindName k) := by
  cases k <;> rfl

/-- `key_kind_name` is injective on `Key_Kind` and never produces an empty name. -/
theorem key_kind_name_injective :
    (∀ k1 k2 : Key_Kind, key_kind_name k1 = key_kind_name k2 → k1 = k2) ∧
    (∀ k : Key_Kind, ∃ s, key_kind_name k = Result.ok s ∧ s.size > 0) := by
  constructor
  · intro k1 k2 h
    cases k1 <;> cases k2
    · rfl
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · rfl
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · rfl
  · intro k
    cases k
    · exact ⟨primaryBytes, rfl, by decide⟩
    · exact ⟨foreignBytes, rfl, by decide⟩
    · exact ⟨uniqueBytes, rfl, by decide⟩

/-- `table_rewrite_bytes` returns `0` whenever `st.rows ≤ 0`, regardless of `avg_row_bytes`. -/
theorem table_rewrite_bytes_nonpos_rows (st : Table_Stat)
    (h : st.rows.toInt ≤ 0) :
    table_rewrite_bytes st = Result.ok (0 : I64) := by
  unfold table_rewrite_bytes
  have hle : st.rows ≤ (0 : I64) := (i64_le_iff st.rows 0).mpr (by simpa using h)
  simp [hle, result_pure]

private theorem table_rewrite_bytes_pos_width (st : Table_Stat) (w : I64)
    (hrows : 0 < st.rows.toInt) (hw : 0 < w.toInt) (hw_eq : w.toInt = effectiveWidthInt st) :
    ∃ r : I64,
      (do
        if (st.rows > (← i64Div (Int64.ofInt i64MaxInt) w)) then do
          return (Int64.ofInt i64MaxInt)
        return (st.rows * w)) = Result.ok r ∧
      r.toInt = expectedRewriteBytesSatInt st ∧
      0 < r.toInt := by
  rw [i64Div_pos_max w hw]
  simp only [result_bind_ok]
  have hq_nonneg : 0 ≤ i64MaxInt / w.toInt := Int.ediv_nonneg (by unfold i64MaxInt; omega) (by omega)
  have hq_le : i64MaxInt / w.toInt ≤ i64MaxInt := by
    have := Int.ediv_le_self w.toInt (show (0 : Int) ≤ i64MaxInt by unfold i64MaxInt; omega)
    exact this
  have hq_toInt : (Int64.ofInt (i64MaxInt / w.toInt)).toInt = i64MaxInt / w.toInt :=
    i64_ofInt_toInt_of_range (by omega) (by
      have hm : i64MaxInt = 2 ^ 63 - 1 := rfl
      omega)
  have hmax_toInt : (Int64.ofInt i64MaxInt).toInt = i64MaxInt := by decide
  have hle_rows : ¬ (st.rows.toInt ≤ 0) := by omega
  have hexp : expectedRewriteBytesInt st = st.rows.toInt * w.toInt := by
    simp [expectedRewriteBytesInt, hle_rows, hw_eq]
  by_cases hov : st.rows.toInt > i64MaxInt / w.toInt
  · have hcond : st.rows > Int64.ofInt (i64MaxInt / w.toInt) := by
      rw [gt_iff_lt, i64_lt_iff, hq_toInt]
      exact hov
    simp only [hcond, ↓reduceIte, result_pure]
    have hmul_gt : st.rows.toInt * w.toInt > i64MaxInt := by
      have hiff := int_mul_le_iff_le_ediv_pos (r := st.rows.toInt) (w := w.toInt) (m := i64MaxInt)
        hw (by unfold i64MaxInt; omega)
      omega
    refine ⟨Int64.ofInt i64MaxInt, rfl, ?_, ?_⟩
    · rw [hmax_toInt]
      unfold expectedRewriteBytesSatInt
      rw [hexp]
      omega
    · rw [hmax_toInt]; unfold i64MaxInt; omega
  · have hcond : ¬ (st.rows > Int64.ofInt (i64MaxInt / w.toInt)) := by
      rw [gt_iff_lt, i64_lt_iff, hq_toInt]
      omega
    simp only [hcond, ↓reduceIte, result_pure]
    have hmul_le : st.rows.toInt * w.toInt ≤ i64MaxInt :=
      (int_mul_le_iff_le_ediv_pos hw (by unfold i64MaxInt; omega)).mpr (by omega)
    have hmul_pos : 0 < st.rows.toInt * w.toInt := Int.mul_pos hrows hw
    have hmul_toInt : (st.rows * w).toInt = st.rows.toInt * w.toInt :=
      i64_mul_toInt_of_range (by omega) (by unfold i64MaxInt at hmul_le; omega)
    refine ⟨st.rows * w, rfl, ?_, ?_⟩
    · rw [hmul_toInt]
      unfold expectedRewriteBytesSatInt
      rw [hexp]
      omega
    · rw [hmul_toInt]; exact hmul_pos

/-- Universal fix-correctness theorem: for ALL `Table_Stat` inputs (with NO overflow precondition!),
    `table_rewrite_bytes` is UB-free, computes exact saturating `min(expectedRewriteBytesInt st, i64MaxInt)`,
    is always non-negative, and is strictly positive whenever `st.rows > 0` (eliminating all signed wrap-around
    budget bypasses in `certify`). -/
theorem table_rewrite_bytes_exact_saturating (st : Table_Stat) :
    ∃ r : I64,
      table_rewrite_bytes st = Result.ok r ∧
      r.toInt = expectedRewriteBytesSatInt st ∧
      0 ≤ r.toInt ∧
      (0 < st.rows.toInt → 0 < r.toInt) := by
  unfold table_rewrite_bytes
  by_cases hle : st.rows.toInt ≤ 0
  · have hcond : st.rows ≤ (0 : I64) := (i64_le_iff st.rows 0).mpr (by simpa using hle)
    refine ⟨(0 : I64), ?_, ?_, by decide, ?_⟩
    · simp [hcond, result_pure]
    · unfold expectedRewriteBytesSatInt expectedRewriteBytesInt i64MaxInt
      simp [hle]
      decide
    · intro hpos; omega
  · have hpos : 0 < st.rows.toInt := by omega
    have hcond : ¬ (st.rows ≤ (0 : I64)) := by
      intro hc
      have := (i64_le_iff st.rows 0).mp hc
      simp at this
      omega
    simp only [hcond, ↓reduceIte]
    by_cases hw : 0 < st.avg_row_bytes.toInt
    · have hwcond : st.avg_row_bytes > (0 : I64) :=
        (i64_lt_iff 0 st.avg_row_bytes).mpr (by simpa using hw)
      simp only [hwcond, ↓reduceIte]
      have hw_eq : st.avg_row_bytes.toInt = effectiveWidthInt st := by
        simp [effectiveWidthInt, hw]
      obtain ⟨r, hres, hval, hrpos⟩ := table_rewrite_bytes_pos_width st st.avg_row_bytes hpos hw hw_eq
      exact ⟨r, hres, hval, by omega, fun _ => hrpos⟩
    · have hwcond : ¬ (st.avg_row_bytes > (0 : I64)) := by
        intro hc
        have := (i64_lt_iff 0 st.avg_row_bytes).mp hc
        simp at this
        omega
      simp only [hwcond, ↓reduceIte]
      have h64_pos : 0 < (64 : I64).toInt := by decide
      have h64_eq : (64 : I64).toInt = effectiveWidthInt st := by
        have h64 : (64 : I64).toInt = 64 := by decide
        simp [effectiveWidthInt, hw, h64]
      obtain ⟨r, hres, hval, hrpos⟩ := table_rewrite_bytes_pos_width st (64 : I64) hpos h64_pos h64_eq
      exact ⟨r, hres, hval, by omega, fun _ => hrpos⟩

/-- Exactness when the mathematical cost fits in `i64`: `table_rewrite_bytes` equals
    `expectedRewriteBytesInt st` exactly. -/
theorem table_rewrite_bytes_exact_no_overflow (st : Table_Stat)
    (hfit : expectedRewriteBytesInt st ≤ i64MaxInt) :
    ∃ r : I64,
      table_rewrite_bytes st = Result.ok r ∧
      r.toInt = expectedRewriteBytesInt st ∧
      0 ≤ r.toInt := by
  obtain ⟨r, hres, hval, hnn, _⟩ := table_rewrite_bytes_exact_saturating st
  refine ⟨r, hres, ?_, hnn⟩
  rw [hval]
  unfold expectedRewriteBytesSatInt
  omega

/-- Default width fallback: when `st.rows > 0`, `st.avg_row_bytes ≤ 0`, and `st.rows * 64 ≤ i64MaxInt`,
    `table_rewrite_bytes` charges exactly `64 * st.rows > 0` bytes. -/
theorem table_rewrite_bytes_default_width (st : Table_Stat)
    (hrows : 0 < st.rows.toInt) (havg : st.avg_row_bytes.toInt ≤ 0)
    (hfit : st.rows.toInt * 64 ≤ i64MaxInt) :
    ∃ r : I64,
      table_rewrite_bytes st = Result.ok r ∧
      r.toInt = st.rows.toInt * 64 ∧
      0 < r.toInt := by
  have hfit' : expectedRewriteBytesInt st ≤ i64MaxInt := by
    have h1 : ¬ (st.rows.toInt ≤ 0) := by omega
    have h2 : ¬ (st.avg_row_bytes.toInt > 0) := by omega
    simp [expectedRewriteBytesInt, effectiveWidthInt, h1, h2]
    exact hfit
  obtain ⟨r, hres, hval, _⟩ := table_rewrite_bytes_exact_no_overflow st hfit'
  have hexp : expectedRewriteBytesInt st = st.rows.toInt * 64 := by
    have h1 : ¬ (st.rows.toInt ≤ 0) := by omega
    have h2 : ¬ (st.avg_row_bytes.toInt > 0) := by omega
    simp [expectedRewriteBytesInt, effectiveWidthInt, h1, h2]
  rw [hexp] at hval
  exact ⟨r, hres, hval, by omega⟩

/-- Universal monotonicity (NO overflow precondition!): non-decreasing `rows` and `effectiveWidthInt`
    ALWAYS yield non-decreasing `table_rewrite_bytes`. -/
theorem table_rewrite_bytes_monotone (a b : Table_Stat)
    (hrows : a.rows.toInt ≤ b.rows.toInt)
    (hwidth : effectiveWidthInt a ≤ effectiveWidthInt b) :
    ∃ ra rb : I64,
      table_rewrite_bytes a = Result.ok ra ∧
      table_rewrite_bytes b = Result.ok rb ∧
      ra.toInt ≤ rb.toInt := by
  obtain ⟨ra, ha_eq, ha_val, _, _⟩ := table_rewrite_bytes_exact_saturating a
  obtain ⟨rb, hb_eq, hb_val, _, _⟩ := table_rewrite_bytes_exact_saturating b
  refine ⟨ra, rb, ha_eq, hb_eq, ?_⟩
  rw [ha_val, hb_val]
  unfold expectedRewriteBytesSatInt
  have hexp_le : expectedRewriteBytesInt a ≤ expectedRewriteBytesInt b := by
    by_cases ha0 : a.rows.toInt ≤ 0
    · have hb_nonneg : 0 ≤ expectedRewriteBytesInt b := by
        unfold expectedRewriteBytesInt effectiveWidthInt
        split
        · omega
        · split
          · exact Int.mul_nonneg (by omega) (by omega)
          · omega
      simp [expectedRewriteBytesInt, ha0]
      exact hb_nonneg
    · have hb0 : ¬ (b.rows.toInt ≤ 0) := by omega
      simp only [expectedRewriteBytesInt, ha0, hb0, ↓reduceIte]
      have hwa_pos : 0 < effectiveWidthInt a := by
        unfold effectiveWidthInt
        split <;> omega
      have h1 : a.rows.toInt * effectiveWidthInt a ≤ b.rows.toInt * effectiveWidthInt a :=
        Int.mul_le_mul_of_nonneg_right hrows (by omega)
      have h2 : b.rows.toInt * effectiveWidthInt a ≤ b.rows.toInt * effectiveWidthInt b :=
        Int.mul_le_mul_of_nonneg_left hwidth (by omega)
      omega
  omega

/-- Fix-correctness theorem for all three former Stage 20 overflow counterexamples (`admit.odin:78`):
    `overflowNegStat` (`2^57 * 64 = 2^63`), `overflowZeroStat` (`2^58 * 64 = 2^64`), and
    `overflowCustomWidthStat` (`10^12 * 10^7 = 10^19`) all now saturate cleanly to `Int64.ofInt i64MaxInt`
    (`9223372036854775807 > 0`), never wrapping negative or zero. -/
theorem table_rewrite_bytes_overflow_saturates_fix :
    table_rewrite_bytes overflowNegStat = Result.ok (Int64.ofInt i64MaxInt) ∧
    table_rewrite_bytes overflowZeroStat = Result.ok (Int64.ofInt i64MaxInt) ∧
    table_rewrite_bytes overflowCustomWidthStat = Result.ok (Int64.ofInt i64MaxInt) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

end TinyQueryVerified.Stage20AdmitProof
