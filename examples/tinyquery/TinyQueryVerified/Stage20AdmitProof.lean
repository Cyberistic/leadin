import LeadinTrusted.Semantics
import TinyQueryVerified.Stage20AdmitCaptured
import TinyQueryVerified.Stage20AdmitSpec

open LeadinTrusted
open TinyQueryVerified.Stage20AdmitCaptured
open TinyQueryVerified.Stage20AdmitSpec

namespace TinyQueryVerified.Stage20AdmitProof

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem i64_le_iff (a b : I64) : (a ≤ b) ↔ a.toInt ≤ b.toInt := by
  exact Int64.le_iff_toInt_le

private theorem i64_lt_iff (a b : I64) : (a < b) ↔ a.toInt < b.toInt := by
  exact Int64.lt_iff_toInt_lt

private theorem i64_mul_toInt_of_range {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt * b.toInt)
    (hhi : a.toInt * b.toInt < 2 ^ 63) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [Int64.toInt_mul]
  exact Int.bmod_eq_of_le (by omega) (by omega)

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

/-- `table_rewrite_bytes` is always UB-free and computes `rows * width` modulo `2^64`
    (exact in `i64` whenever `expectedRewriteBytesInt st ≤ i64MaxInt`). -/
theorem table_rewrite_bytes_exact_no_overflow (st : Table_Stat)
    (hfit : expectedRewriteBytesInt st ≤ i64MaxInt) :
    ∃ r : I64,
      table_rewrite_bytes st = Result.ok r ∧
      r.toInt = expectedRewriteBytesInt st ∧
      0 ≤ r.toInt := by
  unfold table_rewrite_bytes
  by_cases hle : st.rows.toInt ≤ 0
  · have hcond : st.rows ≤ (0 : I64) := (i64_le_iff st.rows 0).mpr (by simpa using hle)
    refine ⟨(0 : I64), ?_, ?_, ?_⟩
    · simp [hcond, result_pure]
    · simp [expectedRewriteBytesInt, hle]
    · decide
  · have hpos : 0 < st.rows.toInt := by omega
    have hcond : ¬ (st.rows ≤ (0 : I64)) := by
      intro hc
      have := (i64_le_iff st.rows 0).mp hc
      simp at this
      omega
    simp only [hcond, ↓reduceIte, pure]
    by_cases hw : 0 < st.avg_row_bytes.toInt
    · have hwcond : st.avg_row_bytes > (0 : I64) :=
        (i64_lt_iff 0 st.avg_row_bytes).mpr (by simpa using hw)
      simp only [hwcond, ↓reduceIte]
      have hexp : expectedRewriteBytesInt st = st.rows.toInt * st.avg_row_bytes.toInt := by
        simp [expectedRewriteBytesInt, effectiveWidthInt, hle, hw]
      have hprod_pos : 0 ≤ st.rows.toInt * st.avg_row_bytes.toInt := Int.mul_nonneg (by omega) (by omega)
      have hprod_hi : st.rows.toInt * st.avg_row_bytes.toInt < 2 ^ 63 := by
        unfold i64MaxInt at hfit
        omega
      refine ⟨st.rows * st.avg_row_bytes, rfl, ?_, ?_⟩
      · rw [hexp]
        exact i64_mul_toInt_of_range (by omega) hprod_hi
      · rw [i64_mul_toInt_of_range (by omega) hprod_hi]
        exact hprod_pos
    · have hwcond : ¬ (st.avg_row_bytes > (0 : I64)) := by
        intro hc
        have := (i64_lt_iff 0 st.avg_row_bytes).mp hc
        simp at this
        omega
      simp only [hwcond, ↓reduceIte]
      have hexp : expectedRewriteBytesInt st = st.rows.toInt * 64 := by
        simp [expectedRewriteBytesInt, effectiveWidthInt, hle, hw]
      have hprod_pos : 0 ≤ st.rows.toInt * (64 : I64).toInt := by
        have h64 : (64 : I64).toInt = 64 := by decide
        rw [h64]
        omega
      have hprod_hi : st.rows.toInt * (64 : I64).toInt < 2 ^ 63 := by
        have h64 : (64 : I64).toInt = 64 := by decide
        rw [h64]
        unfold i64MaxInt at hfit
        omega
      refine ⟨st.rows * (64 : I64), rfl, ?_, ?_⟩
      · have h64 : (64 : I64).toInt = 64 := by decide
        rw [hexp, i64_mul_toInt_of_range (by omega) hprod_hi, h64]
      · rw [i64_mul_toInt_of_range (by omega) hprod_hi]
        exact hprod_pos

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

/-- Monotonicity under the no-overflow bound: non-decreasing `rows` and `effectiveWidthInt`
    yield non-decreasing `table_rewrite_bytes`. -/
theorem table_rewrite_bytes_monotone (a b : Table_Stat)
    (hrows : a.rows.toInt ≤ b.rows.toInt)
    (hwidth : effectiveWidthInt a ≤ effectiveWidthInt b)
    (hfitA : expectedRewriteBytesInt a ≤ i64MaxInt)
    (hfitB : expectedRewriteBytesInt b ≤ i64MaxInt) :
    ∃ ra rb : I64,
      table_rewrite_bytes a = Result.ok ra ∧
      table_rewrite_bytes b = Result.ok rb ∧
      ra.toInt ≤ rb.toInt := by
  obtain ⟨ra, ha_eq, ha_val, _⟩ := table_rewrite_bytes_exact_no_overflow a hfitA
  obtain ⟨rb, hb_eq, hb_val, _⟩ := table_rewrite_bytes_exact_no_overflow b hfitB
  refine ⟨ra, rb, ha_eq, hb_eq, ?_⟩
  rw [ha_val, hb_val]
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

/-- REAL BUG #1a (`admit.odin:78`): signed `i64` multiplication overflow wraps positive cost to `-2^63`!
    On `overflowNegStat` (`rows = 2^57 > 0`, `avg_row_bytes = 0` -> default width 64), the true byte cost
    is `2^63` bytes, yet `table_rewrite_bytes` returns `Int64.minValue = -9223372036854775808 < 0`,
    silently bypassing `certify`'s `rep.total_rewrite > budget.max_rewrite_bytes` check (`admit.odin:205`)
    and SQLite's `a.rewrite_bytes > 0` rebuild-dedup guard (`admit.odin:180`). -/
theorem table_rewrite_bytes_signed_overflow_neg_bug :
    overflowNegStat.rows.toInt > 0 ∧
    expectedRewriteBytesInt overflowNegStat = 2 ^ 63 ∧
    ∃ r : I64,
      table_rewrite_bytes overflowNegStat = Result.ok r ∧
      r.toInt = -(2 ^ 63) ∧
      r.toInt < 0 := by
  refine ⟨by decide, by decide, Int64.ofInt (-(2 ^ 63)), ?_, by decide, by decide⟩
  decide

/-- REAL BUG #1b (`admit.odin:78`): signed `i64` multiplication overflow wraps `2^58 * 64 = 2^64`
    exactly to `0`, silently certifying a 16 EiB table rewrite as 0 bytes! -/
theorem table_rewrite_bytes_signed_overflow_zero_bug :
    overflowZeroStat.rows.toInt > 0 ∧
    expectedRewriteBytesInt overflowZeroStat = 2 ^ 64 ∧
    table_rewrite_bytes overflowZeroStat = Result.ok (0 : I64) := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-- REAL BUG #1c (`admit.odin:78`): explicit positive `avg_row_bytes` (`10^12` rows × `10^7` B/row = `10^19` B)
    also wraps negative (`-8446744073709551616 < 0`), bypassing any positive `Migration_Budget.max_rewrite_bytes`. -/
theorem table_rewrite_bytes_custom_width_overflow_bug :
    overflowCustomWidthStat.rows.toInt > 0 ∧
    overflowCustomWidthStat.avg_row_bytes.toInt > 0 ∧
    expectedRewriteBytesInt overflowCustomWidthStat = 10000000000000000000 ∧
    ∃ r : I64,
      table_rewrite_bytes overflowCustomWidthStat = Result.ok r ∧
      r.toInt = -8446744073709551616 ∧
      r.toInt < 0 := by
  refine ⟨by decide, by decide, by decide, Int64.ofInt (-8446744073709551616), ?_, by decide, by decide⟩
  decide

end TinyQueryVerified.Stage20AdmitProof
