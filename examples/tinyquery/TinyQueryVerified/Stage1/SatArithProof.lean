import TinyQueryVerified.Stage1.SatArithCaptured
import TinyQueryVerified.Stage1.SatArithSpec
import LeadinTheory

namespace TinyQueryVerified.Stage1.SatArithProof

open LeadinTrusted
open TinyQueryVerified.Stage1.SatArithCaptured
open TinyQueryVerified.Stage1.SatArithSpec

theorem sat_add_matches_spec (a b : I64) :
    sat_add a b = .ok (expectedSatAdd a b) := by
  simp only [sat_add, i64SaturatingAdd, expectedSatAdd, clampI64]
  split <;> try rfl
  split <;> rfl

theorem sat_add_no_ub (a b : I64) :
    ∃ r : I64, sat_add a b = .ok r :=
  ⟨expectedSatAdd a b, sat_add_matches_spec a b⟩

theorem sat_add_comm (a b : I64) :
    sat_add a b = sat_add b a := by
  rw [sat_add_matches_spec, sat_add_matches_spec]
  unfold expectedSatAdd
  rw [Int.add_comm a.toInt b.toInt]

theorem sat_add_nonneg_sound (a b : I64) (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    ∃ r : I64, sat_add a b = .ok r ∧
      r.toInt = min (a.toInt + b.toInt) i64MaxInt := by
  refine ⟨expectedSatAdd a b, sat_add_matches_spec a b, ?_⟩
  unfold expectedSatAdd clampI64
  have hmax : i64MaxInt = 9223372036854775807 := by decide
  have hmin : i64MinInt = -9223372036854775808 := by decide
  by_cases hgt : a.toInt + b.toInt > i64MaxInt
  · simp only [hgt, ↓reduceIte]
    have hmax_val : (Int64.ofInt i64MaxInt).toInt = i64MaxInt := by decide
    rw [hmax_val]
    omega
  · have hnlt : ¬(a.toInt + b.toInt < i64MinInt) := by omega
    simp only [hgt, hnlt, ↓reduceIte]
    rw [Int64.toInt_ofInt_of_le (by omega) (by omega)]
    omega

theorem sat_add_ge_left (a b : I64) (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    ∃ r : I64, sat_add a b = .ok r ∧ a.toInt ≤ r.toInt := by
  obtain ⟨r, hr, hval⟩ := sat_add_nonneg_sound a b ha hb
  have hmax : i64MaxInt = 9223372036854775807 := by decide
  have halt := Int64.toInt_lt a
  have hale : a.toInt ≤ i64MaxInt := by omega
  exact ⟨r, hr, by omega⟩

theorem sat_mul_matches_spec (a b : I64) :
    sat_mul a b = .ok (expectedSatMul a b) := by
  unfold sat_mul i64OverflowMul expectedSatMul
  rfl

theorem sat_mul_no_ub (a b : I64) :
    ∃ r : I64, sat_mul a b = .ok r :=
  ⟨expectedSatMul a b, sat_mul_matches_spec a b⟩

theorem sat_mul_nonneg_sound (a b : I64) (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    ∃ r : I64, sat_mul a b = .ok r ∧
      r.toInt = min (a.toInt * b.toInt) i64MaxInt := by
  refine ⟨expectedSatMul a b, sat_mul_matches_spec a b, ?_⟩
  unfold expectedSatMul
  have hprod_nonneg : 0 ≤ a.toInt * b.toInt := Int.mul_nonneg ha hb
  have hmin : i64MinInt = -9223372036854775808 := by decide
  have hmax : i64MaxInt = 9223372036854775807 := by decide
  by_cases hgt : a.toInt * b.toInt > i64MaxInt
  · have hcond : (decide (a.toInt * b.toInt > i64MaxInt) || decide (a.toInt * b.toInt < i64MinInt)) = true := by
      simp [hgt]
    simp only [hcond, ↓reduceIte]
    have hmax_val : (Int64.ofInt i64MaxInt).toInt = i64MaxInt := by decide
    rw [hmax_val]
    omega
  · have hnlt : ¬(a.toInt * b.toInt < i64MinInt) := by omega
    have hcond : (decide (a.toInt * b.toInt > i64MaxInt) || decide (a.toInt * b.toInt < i64MinInt)) = false := by
      simp [hgt, hnlt]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [Int64.toInt_ofInt_of_le (by omega) (by omega)]
    omega

theorem peak_charged_no_ub (p : Peak_Bound) :
    ∃ r : I64, peak_charged p = .ok r := by
  unfold peak_charged
  by_cases hu : (p.unbounded || (p.bytes == Int64.ofInt i64MaxInt)) = true
  · exact ⟨Int64.ofInt i64MaxInt, by simp [hu]⟩
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : p.mapped ≤ 0
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : p.working ≤ 0
      · simp only [h2, ↓reduceIte]
        exact sat_add_no_ub (p.bytes - p.mapped) p.mapped
      · simp only [h2, ↓reduceIte]
        exact sat_add_no_ub (p.bytes - p.mapped) p.working

theorem peak_charged_unmapped (p : Peak_Bound) (h : p.mapped ≤ 0) (hb : p.unbounded = false) :
    peak_charged p = .ok p.bytes := by
  unfold peak_charged
  rw [hb, Bool.false_or]
  by_cases hmax : (p.bytes == Int64.ofInt i64MaxInt) = true
  · have heq : p.bytes = Int64.ofInt i64MaxInt := beq_iff_eq.mp hmax
    simp [hmax, heq]
  · simp [hmax, h]

theorem peak_charged_mapped_ge_working (p : Peak_Bound)
    (hm : 0 < p.mapped.toInt) (hw : 0 < p.working.toInt)
    (hbytes : 0 ≤ (p.bytes - p.mapped).toInt) :
    ∃ r : I64, peak_charged p = .ok r ∧ p.working.toInt ≤ r.toInt := by
  unfold peak_charged
  by_cases hu : (p.unbounded || (p.bytes == Int64.ofInt i64MaxInt)) = true
  · refine ⟨Int64.ofInt i64MaxInt, by simp [hu], ?_⟩
    have hmax_val : (Int64.ofInt i64MaxInt).toInt = i64MaxInt := by decide
    have hmax_eq : i64MaxInt = 9223372036854775807 := by decide
    have hwlt := Int64.toInt_lt p.working
    omega
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    have h0 : (0 : I64).toInt = 0 := rfl
    have hm' : ¬(p.mapped ≤ 0) := by
      intro h
      have := Int64.le_iff_toInt_le.mp h
      omega
    have hw' : ¬(p.working ≤ 0) := by
      intro h
      have := Int64.le_iff_toInt_le.mp h
      omega
    simp only [hm', ↓reduceIte, hw']
    have hbm : (p.bytes - p.mapped).toInt ≥ 0 := hbytes
    obtain ⟨r, hr, hge⟩ := sat_add_ge_left p.working (p.bytes - p.mapped) (Int.le_of_lt hw) hbm
    rw [sat_add_comm] at hr
    exact ⟨r, hr, hge⟩

end TinyQueryVerified.Stage1.SatArithProof
