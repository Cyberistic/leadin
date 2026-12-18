import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28TimezonesCaptured
import TinyQueryVerified.Stage28TimezonesSpec

namespace TinyQueryVerified.Stage28TimezonesProof

open LeadinTrusted
open TinyQueryVerified.Stage28TimezonesCaptured
open TinyQueryVerified.Stage28TimezonesSpec

/-! ## Common Int64 / Int8 / Int32 / Result Helpers -/

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (Result.ok a >>= f) = f a := rfl

private theorem result_pure_eq {α : Type} (a : α) : (pure a : Result α) = Result.ok a := rfl

private theorem int64_toInt_ofInt_bounds {x : Int}
    (hlo : i64MinInt ≤ x) (hhi : x ≤ i64MaxInt) :
    (Int64.ofInt x).toInt = x := by
  unfold i64MinInt at hlo
  unfold i64MaxInt at hhi
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem int64_ofInt_toInt_eq (x : I64) : Int64.ofInt x.toInt = x :=
  Int64.ofInt_toInt x

private theorem int64_eq_of_toInt_eq {a b : I64} (h : a.toInt = b.toInt) : a = b :=
  Int64.toInt_inj.mp h

private theorem int64_add_ofInt (a b : Int) :
    Int64.ofInt a + Int64.ofInt b = Int64.ofInt (a + b) := by
  apply Int64.toBitVec_inj.mp
  simp [Int64.toBitVec_add, Int64.toBitVec_ofInt]

private theorem int64_sub_ofInt (a b : Int) :
    Int64.ofInt a - Int64.ofInt b = Int64.ofInt (a - b) := by
  apply Int64.toBitVec_inj.mp
  simp [Int64.toBitVec_sub, Int64.toBitVec_ofInt]

private theorem int64_mul_ofInt (a b : Int) :
    Int64.ofInt a * Int64.ofInt b = Int64.ofInt (a * b) := by
  apply Int64.toBitVec_inj.mp
  simp [Int64.toBitVec_mul, Int64.toBitVec_ofInt]

private theorem int8_toInt_ofInt_bounds {x : Int} (hlo : -128 ≤ x) (hhi : x ≤ 127) :
    (Int8.ofInt x).toInt = x :=
  Int8.toInt_ofInt_of_le (by omega) (by omega)

private theorem i8_to_i64_ofInt {x : Int} (hlo : -128 ≤ x) (hhi : x ≤ 127) :
    i8ToI64 (Int8.ofInt x) = Int64.ofInt x := by
  apply Int64.toInt_inj.mp
  unfold i8ToI64
  rw [Int8.toInt_toInt64, int8_toInt_ofInt_bounds hlo hhi,
      int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]

private theorem i64_to_i8_ofInt {x : Int} (hlo : -128 ≤ x) (hhi : x ≤ 127) :
    i64ToI8 (Int64.ofInt x) = Int8.ofInt x := by
  apply Int8.toInt_inj.mp
  unfold i64ToI8
  rw [Int64.toInt_toInt8, int8_toInt_ofInt_bounds hlo hhi,
      int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
  have h := int8_toInt_ofInt_bounds hlo hhi
  rw [Int8.toInt_ofInt] at h
  exact h

private theorem int32_toInt_ofInt_bounds {x : Int}
    (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    (Int32.ofInt x).toInt = x :=
  Int32.toInt_ofInt_of_le (by omega) (by omega)

private theorem u8_to_i64_toInt (b : U8) : (u8ToI64 b).toInt = (b.toNat : Int) := by
  unfold u8ToI64
  have hlt : b.toNat < 256 := b.toNat_lt
  change (Int64.ofInt (b.toNat : Int)).toInt = (b.toNat : Int)
  exact int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)

private theorem i32_to_i64_toInt (x : I32) : (i32ToI64 x).toInt = x.toInt := by
  unfold i32ToI64
  exact Int32.toInt_toInt64 x

/-! ## Section 1: Gregorian Calendar Bijection (`days_from_civil` ↔ `civil_from_days`) -/

private theorem tmod_zero_iff_emod_zero (y k : Int) (hk : 0 < k) :
    (y.tmod k == 0) = (y % k == 0) := by
  have hiff : y.tmod k = 0 ↔ y % k = 0 := by
    constructor
    · intro h; exact Int.emod_eq_zero_of_dvd (Int.dvd_of_tmod_eq_zero h)
    · intro h; exact Int.tmod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero h)
  cases ht : (y.tmod k == 0) <;> cases he : (y % k == 0) <;> simp_all

private theorem leap_year_eq (y : Int) :
    odinDatetimeIsLeapYear y = isGregorianLeapYear y := by
  unfold odinDatetimeIsLeapYear isGregorianLeapYear
  simp only [bne, tmod_zero_iff_emod_zero y 4 (by omega),
      tmod_zero_iff_emod_zero y 100 (by omega),
      tmod_zero_iff_emod_zero y 400 (by omega)]

private theorem month_days_eq (y m : Int) (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    (if m == 2 && odinDatetimeIsLeapYear y then 29 else odinDatetimeMonthDays m) =
    gregorianDaysInMonth y m := by
  rw [leap_year_eq]
  unfold odinDatetimeMonthDays gregorianDaysInMonth
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
                m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem gregorianDaysInMonth_bounds (y m : Int) (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    28 ≤ gregorianDaysInMonth y m ∧ gregorianDaysInMonth y m ≤ 31 := by
  unfold gregorianDaysInMonth
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
                m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (try cases isGregorianLeapYear y) <;> simp

private theorem hinnant_era_identity (z : Int) :
    let era := z / 400
    let yoe := z - era * 400
    era * 146097 + yoe * 365 + yoe / 4 - yoe / 100 =
      365 * z + z / 4 - z / 100 + z / 400 := by
  dsimp only; omega

private theorem leap_year_div_diff (y : Int) :
    (y / 4 - (y - 1) / 4) - (y / 100 - (y - 1) / 100) + (y / 400 - (y - 1) / 400) =
      if isGregorianLeapYear y then 1 else 0 := by
  unfold isGregorianLeapYear
  by_cases h4 : y % 4 = 0 <;> by_cases h100 : y % 100 = 0 <;> by_cases h400 : y % 400 = 0 <;>
    simp [h4, h100, h400] <;> omega

private theorem fdiv_pos_eq_ediv (a b : Int) (hb : 0 ≤ b) : Int.fdiv a b = a / b :=
  Int.fdiv_eq_ediv_of_nonneg a hb

private theorem fmod_pos_eq_emod (a b : Int) (hb : 0 ≤ b) : Int.fmod a b = a % b :=
  Int.fmod_eq_emod_of_nonneg a hb

/-- Algebraic identity between Reingold-Dershowitz's year-1 ordinal formula (minus `719163`)
and Howard Hinnant's March-shifted 400-year-era formula for EVERY Gregorian date `(y, m, d)`. -/
private theorem reingold_eq_hinnant (y m d : Int) (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    (365 * (y - 1) + Int.fdiv (y - 1) 4 - Int.fdiv (y - 1) 100 + Int.fdiv (y - 1) 400 +
      Int.fdiv (367 * m - 362) 12 +
      (if m ≤ 2 then 0 else if isGregorianLeapYear y then -1 else -2) + d) - 719163 =
    hinnantDaysFromCivil y m d := by
  unfold hinnantDaysFromCivil
  simp only [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 4),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 5),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 12),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 100),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 400)]
  have hera0 := hinnant_era_identity (y - 1)
  have hera1 := hinnant_era_identity y
  dsimp only at hera0 hera1
  have hleap := leap_year_div_diff y
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
                  m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [show ((1 : Int) ≤ 2) by omega, show ¬((1 : Int) > 2) by omega, ↓reduceIte]; omega
  · simp only [show ((2 : Int) ≤ 2) by omega, show ¬((2 : Int) > 2) by omega, ↓reduceIte]; omega
  all_goals
    (simp only [show ¬((3 : Int) ≤ 2) by omega, show ¬((4 : Int) ≤ 2) by omega,
       show ¬((5 : Int) ≤ 2) by omega, show ¬((6 : Int) ≤ 2) by omega,
       show ¬((7 : Int) ≤ 2) by omega, show ¬((8 : Int) ≤ 2) by omega,
       show ¬((9 : Int) ≤ 2) by omega, show ¬((10 : Int) ≤ 2) by omega,
       show ¬((11 : Int) ≤ 2) by omega, show ¬((12 : Int) ≤ 2) by omega,
       show ((3 : Int) > 2) by omega, show ((4 : Int) > 2) by omega,
       show ((5 : Int) > 2) by omega, show ((6 : Int) > 2) by omega,
       show ((7 : Int) > 2) by omega, show ((8 : Int) > 2) by omega,
       show ((9 : Int) > 2) by omega, show ((10 : Int) > 2) by omega,
       show ((11 : Int) > 2) by omega, show ((12 : Int) > 2) by omega,
       ↓reduceIte];
     cases hly : isGregorianLeapYear y <;> simp [hly] at hleap ⊢ <;> omega)

/-- Helper: exact `yoe` and `doy` properties of Howard Hinnant's `civil_from_days` within a 400-year era. -/
private theorem hinnant_era_yoe_doy (doe : Int) (h0 : 0 ≤ doe) (h1 : doe ≤ 146096) :
    let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
    let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
    0 ≤ yoe ∧ yoe ≤ 399 ∧ 0 ≤ doy ∧ doy ≤ 365 ∧
    (doy = 365 → (yoe + 1) % 4 = 0 ∧ ((yoe + 1) % 100 ≠ 0 ∨ (yoe + 1) % 400 = 0)) := by
  dsimp only
  -- Decompose doe into century c ∈ {0,1,2,3} (plus day 146096 = end of year 399) and 4-year block f ∈ [0..24]
  by_cases hlast : doe = 146096
  · subst hlast; omega
  · have hlt : doe < 146096 := by omega
    have hdiv_last : doe / 146096 = 0 := by omega
    let c := doe / 36524
    let s := doe % 36524
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    have hdoe_cs : doe = 36524 * c + s := by omega
    have hs_b : 0 ≤ s ∧ s < 36524 := by omega
    let f := s / 1461
    let u := s % 1461
    have hf_b : 0 ≤ f ∧ f ≤ 24 := by omega
    have hu_b : 0 ≤ u ∧ u < 1461 := by omega
    have hdoe_cfu : doe = 36524 * c + 1461 * f + u := by omega
    -- Relate doe / 1460 cleanly using c, f, u: 36524 = 25*1460 + 24, 1461 = 1460 + 1
    have hdiv1460 : doe / 1460 = 25 * c + f + (if 24 * c + f + u ≥ 1460 then 1 else 0) := by
      have h1 : doe = 1460 * (25 * c + f) + (24 * c + f + u) := by omega
      have h2 : 0 ≤ 24 * c + f + u ∧ 24 * c + f + u < 2920 := by omega
      by_cases hg : 24 * c + f + u ≥ 1460
      · simp only [hg, ↓reduceIte]; omega
      · simp only [hg, ↓reduceIte]; omega
    have hdiv36524 : doe / 36524 = c := rfl
    have hyoe_formula :
        (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 =
        100 * c + 4 * f + (if u = 1460 then 3 else u / 365) := by
      rw [hdiv1460, hdiv36524, hdiv_last]
      by_cases hg : 24 * c + f + u ≥ 1460 <;> by_cases hu1460 : u = 1460 <;>
        simp only [hg, hu1460, ↓reduceIte] <;> omega
    rw [hyoe_formula]
    generalize hr_eq : (if u = 1460 then (3 : Int) else u / 365) = r
    have hr_b : 0 ≤ r ∧ r ≤ 3 := by
      rw [← hr_eq]; by_cases hu1460 : u = 1460 <;> simp only [hu1460, ↓reduceIte] <;> omega
    have hrem_u : 0 ≤ u - 365 * r ∧ u - 365 * r ≤ 365 ∧ (u - 365 * r = 365 → u = 1460 ∧ r = 3) := by
      by_cases hu1460 : u = 1460
      · have hr3 : r = 3 := by rw [← hr_eq, if_pos hu1460]
        omega
      · have hrq : r = u / 365 := by rw [← hr_eq, if_neg hu1460]
        omega
    have hdiv4 : (100 * c + 4 * f + r) / 4 = 25 * c + f := by omega
    have hdiv100 : (100 * c + 4 * f + r) / 100 = c := by omega
    rw [hdiv4, hdiv100]
    have hdoy_eq : doe - (365 * (100 * c + 4 * f + r) + (25 * c + f) - c) = u - 365 * r := by omega
    rw [hdoy_eq]
    refine ⟨by omega, by omega, hrem_u.1, hrem_u.2.1, ?_⟩
    intro h365
    have ⟨hu1460, hr3⟩ := hrem_u.2.2 h365
    have hf_lt : f < 24 := by omega
    omega

/-- Pure mathematical right-inverse + validity of Howard Hinnant's calendar bijection on ALL `z : Int`. -/
private theorem hinnant_civil_from_days_spec (z : Int) :
    let (y, m, d) := hinnantCivilFromDays z
    isValidGregorianDate y m d ∧ hinnantDaysFromCivil y m d = z := by
  unfold hinnantCivilFromDays
  simp only [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 146097),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 1460),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 36524),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 146096),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 365),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 4),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 100),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 153),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 5)]
  let z' := z + 719468
  let era := z' / 146097
  let doe := z' - era * 146097
  have hdoe_bounds : 0 ≤ doe ∧ doe ≤ 146096 := by omega
  have hyoe_spec := hinnant_era_yoe_doy doe hdoe_bounds.1 hdoe_bounds.2
  dsimp only at hyoe_spec
  generalize hyoe_eq : (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 = yoe at hyoe_spec ⊢
  rcases hyoe_spec with ⟨hyoe_lo, hyoe_hi, hdoy_lo, hdoy_hi, hdoy_365_yoe⟩
  generalize hdoy_eq : doe - (365 * yoe + yoe / 4 - yoe / 100) = doy at hdoy_lo hdoy_hi hdoy_365_yoe ⊢
  have hdoy_365 : doy = 365 → isGregorianLeapYear (yoe + era * 400 + 1) = true := by
    intro h365
    have hmod := hdoy_365_yoe h365
    unfold isGregorianLeapYear
    have h4 : (yoe + era * 400 + 1) % 4 = 0 := by omega
    rcases hmod.2 with h100 | h400
    · have h100' : (yoe + era * 400 + 1) % 100 ≠ 0 := by omega
      simp [h4, h100']
    · have h400' : (yoe + era * 400 + 1) % 400 = 0 := by omega
      simp [h4, h400']
  generalize hmp_eq : (5 * doy + 2) / 153 = mp
  have hmp_cases : mp = 0 ∨ mp = 1 ∨ mp = 2 ∨ mp = 3 ∨ mp = 4 ∨ mp = 5 ∨
                   mp = 6 ∨ mp = 7 ∨ mp = 8 ∨ mp = 9 ∨ mp = 10 ∨ mp = 11 := by omega
  constructor
  · unfold isValidGregorianDate gregorianDaysInMonth
    rcases hmp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, by decide, by omega, ?_⟩; change _ ≤ 31; omega
    · refine ⟨by decide, by decide, by omega, ?_⟩; change _ ≤ 30; omega
    · refine ⟨by decide, by decide, by omega, ?_⟩; change _ ≤ 31; omega
    · refine ⟨by decide, by decide, by omega, ?_⟩; change _ ≤ 30; omega
    · refine ⟨by decide, by decide, by omega, ?_⟩; change _ ≤ 31; omega
    · refine ⟨by decide, by decide, by omega, ?_⟩; change _ ≤ 31; omega
    · refine ⟨by decide, by decide, by omega, ?_⟩; change _ ≤ 30; omega
    · refine ⟨by decide, by decide, by omega, ?_⟩; change _ ≤ 31; omega
    · refine ⟨by decide, by decide, by omega, ?_⟩; change _ ≤ 30; omega
    · refine ⟨by decide, by decide, by omega, ?_⟩; change _ ≤ 31; omega
    · refine ⟨by decide, by decide, by omega, ?_⟩; change _ ≤ 31; omega
    · refine ⟨by decide, by decide, by omega, ?_⟩
      change doy - 337 + 1 ≤ if isGregorianLeapYear (yoe + era * 400 + 1) = true then 29 else 28
      by_cases h365 : doy = 365
      · have hly := hdoy_365 h365; rw [hly]; simp only [↓reduceIte]; omega
      · cases isGregorianLeapYear (yoe + era * 400 + 1) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  · unfold hinnantDaysFromCivil
    simp only [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 400),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 5),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 4),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 100)]
    have hmp_b : 0 ≤ mp ∧ mp ≤ 11 := by omega
    have hera_back : (yoe + era * 400) / 400 = era := by omega
    have hyoe_back : yoe + era * 400 - era * 400 = yoe := by omega
    by_cases hmp10 : mp < 10
    · simp only [hmp10, ↓reduceIte]
      have hgt2 : ¬(mp + 3 ≤ 2) ∧ mp + 3 > 2 := by omega
      simp only [hgt2.1, hgt2.2, ↓reduceIte]
      have hm_back : mp + 3 - 3 = mp := by omega
      rw [hm_back, hera_back, hyoe_back]
      omega
    · simp only [hmp10, ↓reduceIte]
      have hle2 : mp - 9 ≤ 2 ∧ ¬(mp - 9 > 2) := by omega
      simp only [hle2.1, hle2.2, ↓reduceIte]
      have hy_back : yoe + era * 400 + 1 - 1 = yoe + era * 400 := by omega
      have hm_back : mp - 9 + 9 = mp := by omega
      rw [hy_back, hm_back, hera_back, hyoe_back]
      omega

/-- Strict monotonicity of `hinnantDaysFromCivil` with respect to lexicographic date order. -/
private theorem hinnant_strict_mono {y1 m1 d1 y2 m2 d2 : Int}
    (hv1 : isValidGregorianDate y1 m1 d1) (hv2 : isValidGregorianDate y2 m2 d2)
    (hlt : dateLt (y1, m1, d1) (y2, m2, d2)) :
    hinnantDaysFromCivil y1 m1 d1 < hinnantDaysFromCivil y2 m2 d2 := by
  rcases hv1 with ⟨hm1a, hm1b, hd1a, hd1b⟩
  rcases hv2 with ⟨hm2a, hm2b, hd2a, hd2b⟩
  rw [← reingold_eq_hinnant y1 m1 d1 hm1a hm1b, ← reingold_eq_hinnant y2 m2 d2 hm2a hm2b]
  simp only [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 4),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 12),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 100),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 400)]
  have hleap1 := leap_year_div_diff y1
  have hdom1 : ∀ m, 1 ≤ m → m ≤ 12 →
      0 ≤ (367 * m - 362) / 12 + (if m ≤ 2 then 0 else if isGregorianLeapYear y1 then -1 else -2) ∧
      (367 * m - 362) / 12 + (if m ≤ 2 then 0 else if isGregorianLeapYear y1 then -1 else -2) + gregorianDaysInMonth y1 m ≤
        if isGregorianLeapYear y1 then 366 else 365 := by
    intro m ha hb
    unfold gregorianDaysInMonth
    have hc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
              m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (cases isGregorianLeapYear y1 <;> simp <;> omega)
  have hdom2 : ∀ m, 1 ≤ m → m ≤ 12 →
      0 ≤ (367 * m - 362) / 12 + (if m ≤ 2 then 0 else if isGregorianLeapYear y2 then -1 else -2) := by
    intro m ha hb
    have hc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
              m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (cases isGregorianLeapYear y2 <;> simp <;> omega)
  dsimp only [dateLt] at hlt
  rcases hlt with hy_lt | ⟨rfl, hm_lt⟩ | ⟨rfl, rfl, hd_lt⟩
  · have h1 := hdom1 m1 hm1a hm1b
    have h2 := hdom2 m2 hm2a hm2b
    have hnext : 365 * y1 + y1 / 4 - y1 / 100 + y1 / 400 ≤
                 365 * (y2 - 1) + (y2 - 1) / 4 - (y2 - 1) / 100 + (y2 - 1) / 400 := by
      have hsub : y1 ≤ y2 - 1 := by omega
      have h100_le : (y2 - 1) / 100 - y1 / 100 ≤ (y2 - 1 - y1) / 100 + 1 := by omega
      have h4_le : y1 / 4 ≤ (y2 - 1) / 4 := Int.ediv_le_ediv (by omega) hsub
      have h400_le : y1 / 400 ≤ (y2 - 1) / 400 := Int.ediv_le_ediv (by omega) hsub
      omega
    cases hly1 : isGregorianLeapYear y1 <;> simp [hly1] at h1 hleap1 ⊢ <;> omega
  · have hmonth_step : ∀ a b : Int, 1 ≤ a → a < b → b ≤ 12 →
        (367 * a - 362) / 12 + (if a ≤ 2 then 0 else if isGregorianLeapYear y1 then -1 else -2) + gregorianDaysInMonth y1 a ≤
        (367 * b - 362) / 12 + (if b ≤ 2 then 0 else if isGregorianLeapYear y1 then -1 else -2) := by
      intro a b ha hab hb
      unfold gregorianDaysInMonth
      have hca : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨
                 a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 := by omega
      have hcb : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨
                 b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 := by omega
      rcases hca with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hcb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | omega | (cases isGregorianLeapYear y1 <;> simp <;> omega)
    have hms := hmonth_step m1 m2 hm1a hm_lt hm2b
    omega
  · omega

private theorem hinnant_injective {y1 m1 d1 y2 m2 d2 : Int}
    (hv1 : isValidGregorianDate y1 m1 d1) (hv2 : isValidGregorianDate y2 m2 d2)
    (heq : hinnantDaysFromCivil y1 m1 d1 = hinnantDaysFromCivil y2 m2 d2) :
    y1 = y2 ∧ m1 = m2 ∧ d1 = d2 := by
  apply Classical.byContradiction
  intro hne
  have htri : dateLt (y1, m1, d1) (y2, m2, d2) ∨ dateLt (y2, m2, d2) (y1, m1, d1) := by
    dsimp only [dateLt]
    by_cases hy : y1 = y2
    · by_cases hm : m1 = m2
      · have hd : d1 ≠ d2 := fun hd => hne ⟨hy, hm, hd⟩
        omega
      · omega
    · omega
  rcases htri with hlt | hgt
  · have := hinnant_strict_mono hv1 hv2 hlt; omega
  · have := hinnant_strict_mono hv2 hv1 hgt; omega

/-- Pure mathematical left-inverse of Howard Hinnant's calendar bijection on ALL valid Gregorian dates. -/
private theorem hinnant_left_inv {y m d : Int} (hv : isValidGregorianDate y m d) :
    hinnantCivilFromDays (hinnantDaysFromCivil y m d) = (y, m, d) := by
  have hspec := hinnant_civil_from_days_spec (hinnantDaysFromCivil y m d)
  generalize hc : hinnantCivilFromDays (hinnantDaysFromCivil y m d) = res at hspec ⊢
  rcases res with ⟨y', m', d'⟩
  rcases hspec with ⟨hv', hdays'⟩
  have ⟨hy, hm, hd⟩ := hinnant_injective hv' hv hdays'
  simp [hy, hm, hd]

/-- Exact `Int64` value of `odinDatetimeUnsafeDateToOrdinal` on any valid date in `[MIN_DATE, MAX_DATE]`. -/
private theorem unsafe_date_to_ordinal_exact {y m d : Int}
    (hy_lo : -25252734927766552 ≤ y) (hy_hi : y ≤ 25252734927766552)
    (hv : isValidGregorianDate y m d) :
    odinDatetimeUnsafeDateToOrdinal
      { year := Int64.ofInt y, month := Int8.ofInt m, day := Int8.ofInt d } =
      Int64.ofInt (hinnantDaysFromCivil y m d + 719163) := by
  rcases hv with ⟨hm1, hm2, hd1, hd2⟩
  have hdim_le := (gregorianDaysInMonth_bounds y m hm1 hm2).2
  unfold odinDatetimeUnsafeDateToOrdinal
  dsimp only
  have hy_i : (Int64.ofInt y).toInt = y :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hym1_eq : Int64.ofInt y - (1 : I64) = Int64.ofInt (y - 1) := int64_sub_ofInt y 1
  have hym1_i : (Int64.ofInt y - (1 : I64)).toInt = y - 1 := by
    rw [hym1_eq]
    exact int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hm64 : i8ToI64 (Int8.ofInt m) = Int64.ofInt m := i8_to_i64_ofInt (by omega) (by omega)
  have hd64 : i8ToI64 (Int8.ofInt d) = Int64.ofInt d := i8_to_i64_ofInt (by omega) (by omega)
  have hm_expr : ((367 : I64) * Int64.ofInt m - (362 : I64)).toInt = 367 * m - 362 := by
    change (Int64.ofInt 367 * Int64.ofInt m - Int64.ofInt 362).toInt = 367 * m - 362
    rw [int64_mul_ofInt, int64_sub_ofInt]
    exact int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hm_le2 : (Int8.ofInt m ≤ (2 : I8)) ↔ m ≤ 2 := by
    rw [Int8.le_iff_toInt_le, int8_toInt_ofInt_bounds (by omega) (by omega)]
    rfl
  rw [hm64, hd64, hym1_i, hm_expr, hy_i, leap_year_eq]
  have h365 : (365 : I64) * (Int64.ofInt y - (1 : I64)) = Int64.ofInt (365 * (y - 1)) := by
    rw [hym1_eq]; exact int64_mul_ofInt 365 (y - 1)
  rw [h365]
  have hcorr : (if Int8.ofInt m ≤ (2 : I8) then (0 : I64)
      else if isGregorianLeapYear y then (-1 : I64) else (-2 : I64)) =
      Int64.ofInt (if m ≤ 2 then 0 else if isGregorianLeapYear y then -1 else -2) := by
    by_cases h : m ≤ 2
    · have h' : Int8.ofInt m ≤ (2 : I8) := hm_le2.mpr h
      simp [h, h']
    · have h' : ¬(Int8.ofInt m ≤ (2 : I8)) := fun hc => h (hm_le2.mp hc)
      cases hly : isGregorianLeapYear y <;> simp [h, h', hly] <;> decide
  rw [hcorr]
  rw [int64_add_ofInt, int64_sub_ofInt, int64_add_ofInt, int64_add_ofInt,
      int64_add_ofInt, int64_add_ofInt]
  congr 1
  have hre := reingold_eq_hinnant y m d hm1 hm2
  omega

/-- Exact ordinal bounds for `[MIN_DATE, MAX_DATE]`. -/
private theorem hinnant_ord_bounds {y m d : Int}
    (hy_lo : -25252734927766552 ≤ y) (hy_hi : y ≤ 25252734927766552)
    (hv : isValidGregorianDate y m d) :
    -9223372036854775234 ≤ hinnantDaysFromCivil y m d + 719163 ∧
    hinnantDaysFromCivil y m d + 719163 ≤ 9223372036854774869 := by
  have hmin : hinnantDaysFromCivil (-25252734927766552) 1 1 + 719163 = -9223372036854775234 := by
    unfold hinnantDaysFromCivil; decide
  have hmax : hinnantDaysFromCivil 25252734927766552 12 31 + 719163 = 9223372036854774869 := by
    unfold hinnantDaysFromCivil; decide
  have hv_min : isValidGregorianDate (-25252734927766552) 1 1 := by
    unfold isValidGregorianDate gregorianDaysInMonth; simp
  have hv_max : isValidGregorianDate 25252734927766552 12 31 := by
    unfold isValidGregorianDate gregorianDaysInMonth; simp
  rcases hv with ⟨hm1, hm2, hd1, hd2⟩
  have hdim_le := (gregorianDaysInMonth_bounds y m hm1 hm2).2
  constructor
  · by_cases heq : y = -25252734927766552 ∧ m = 1 ∧ d = 1
    · rcases heq with ⟨rfl, rfl, rfl⟩; omega
    · have hlt : dateLt (-25252734927766552, 1, 1) (y, m, d) := by
        dsimp only [dateLt]; omega
      have := hinnant_strict_mono hv_min ⟨hm1, hm2, hd1, hd2⟩ hlt; omega
  · by_cases heq : y = 25252734927766552 ∧ m = 12 ∧ d = 31
    · rcases heq with ⟨rfl, rfl, rfl⟩; omega
    · have hlt : dateLt (y, m, d) (25252734927766552, 12, 31) := by
        dsimp only [dateLt]; omega
      have := hinnant_strict_mono ⟨hm1, hm2, hd1, hd2⟩ hv_max hlt; omega

/-- Year bounds implied by `safeCivilDay z`. -/
private theorem hinnant_civil_year_bounds {z : Int} (hz : safeCivilDay z) :
    -25252734927766552 ≤ (hinnantCivilFromDays z).1 ∧
    (hinnantCivilFromDays z).1 ≤ 25252734927766552 := by
  rcases hz with ⟨hz_lo, hz_hi⟩
  have hspec := hinnant_civil_from_days_spec z
  generalize hc : hinnantCivilFromDays z = res at hspec ⊢
  rcases res with ⟨y, m, d⟩
  rcases hspec with ⟨hv, hdays⟩
  have hmin : hinnantDaysFromCivil (-25252734927766552) 1 1 = -9223372036855494397 := by
    unfold hinnantDaysFromCivil; decide
  have hmax : hinnantDaysFromCivil 25252734927766552 12 31 = 9223372036854055706 := by
    unfold hinnantDaysFromCivil; decide
  have hv_min : isValidGregorianDate (-25252734927766552) 1 1 := by
    unfold isValidGregorianDate gregorianDaysInMonth; simp
  have hv_max : isValidGregorianDate 25252734927766552 12 31 := by
    unfold isValidGregorianDate gregorianDaysInMonth; simp
  dsimp only
  constructor
  · apply Classical.byContradiction
    intro hlt
    have hdl : dateLt (y, m, d) (-25252734927766552, 1, 1) := by dsimp only [dateLt]; left; omega
    have := hinnant_strict_mono hv hv_min hdl
    unfold i64MinInt at hz_lo; omega
  · apply Classical.byContradiction
    intro hgt
    have hdl : dateLt (25252734927766552, 12, 31) (y, m, d) := by dsimp only [dateLt]; left; omega
    have := hinnant_strict_mono hv_max hv hdl; omega

/-- Standalone pure `Int` helper for Reingold-Dershowitz year recovery (fast kernel check). -/
private theorem reingold_year_rec (y doy0 : Int)
    (hdoy0 : 0 ≤ doy0 ∧ doy0 ≤ (if isGregorianLeapYear y then 365 else 364)) :
    let d0 := 365 * (y - 1) + (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400 + doy0
    let n400 := d0 / 146097
    let d1 := d0 % 146097
    let n100 := d1 / 36524
    let d2 := d1 % 36524
    let n4 := d2 / 1461
    let d3 := d2 % 1461
    let n1 := d3 / 365
    let yb := 400 * n400 + 100 * n100 + 4 * n4 + n1
    (if n100 = 4 ∨ n1 = 4 then yb else yb + 1) = y := by
  dsimp only
  let q400 := (y - 1) / 400
  let r400 := (y - 1) % 400
  let q100 := r400 / 100
  let r100 := r400 % 100
  let q4 := r100 / 4
  let q1 := r100 % 4
  have hdecomp : y - 1 = 400 * q400 + 100 * q100 + 4 * q4 + q1 := by omega
  have hbase : 365 * (y - 1) + (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400 =
      146097 * q400 + 36524 * q100 + 1461 * q4 + 365 * q1 := by omega
  have hq_b : 0 ≤ q100 ∧ q100 ≤ 3 ∧ 0 ≤ q4 ∧ q4 ≤ 24 ∧ 0 ≤ q1 ∧ q1 ≤ 3 := by omega
  rw [hbase]
  cases hly : isGregorianLeapYear y <;> simp [hly] at hdoy0
  · have hne_leap : q1 < 3 ∨ (q4 = 24 ∧ q100 < 3) := by
      unfold isGregorianLeapYear at hly
      by_cases h4 : y % 4 = 0 <;> by_cases h100 : y % 100 = 0 <;> by_cases h400 : y % 400 = 0 <;>
        simp_all <;> omega
    have hrem1 : 0 ≤ 36524 * q100 + 1461 * q4 + 365 * q1 + doy0 ∧
        36524 * q100 + 1461 * q4 + 365 * q1 + doy0 < 146097 := by omega
    have hrem2 : 0 ≤ 1461 * q4 + 365 * q1 + doy0 ∧ 1461 * q4 + 365 * q1 + doy0 < 36524 := by omega
    have hrem3 : 0 ≤ 365 * q1 + doy0 ∧ 365 * q1 + doy0 < 1461 := by omega
    have h1 : (146097 * q400 + 36524 * q100 + 1461 * q4 + 365 * q1 + doy0) / 146097 = q400 ∧
        (146097 * q400 + 36524 * q100 + 1461 * q4 + 365 * q1 + doy0) % 146097 =
          36524 * q100 + 1461 * q4 + 365 * q1 + doy0 := by omega
    rw [h1.1, h1.2]
    have h2 : (36524 * q100 + 1461 * q4 + 365 * q1 + doy0) / 36524 = q100 ∧
        (36524 * q100 + 1461 * q4 + 365 * q1 + doy0) % 36524 = 1461 * q4 + 365 * q1 + doy0 := by omega
    rw [h2.1, h2.2]
    have h3 : (1461 * q4 + 365 * q1 + doy0) / 1461 = q4 ∧
        (1461 * q4 + 365 * q1 + doy0) % 1461 = 365 * q1 + doy0 := by omega
    rw [h3.1, h3.2]
    have h4 : (365 * q1 + doy0) / 365 = q1 := by omega
    rw [h4]; simp only [show ¬(q100 = 4 ∨ q1 = 4) by omega, ↓reduceIte]; omega
  · have hleap_q : q1 = 3 ∧ (q4 < 24 ∨ q100 = 3) := by
      unfold isGregorianLeapYear at hly
      by_cases h4 : y % 4 = 0 <;> by_cases h100 : y % 100 = 0 <;> by_cases h400 : y % 400 = 0 <;>
        simp_all <;> omega
    have h1 : (146097 * q400 + 36524 * q100 + 1461 * q4 + 365 * q1 + doy0) / 146097 = q400 ∧
        (146097 * q400 + 36524 * q100 + 1461 * q4 + 365 * q1 + doy0) % 146097 =
          36524 * q100 + 1461 * q4 + 365 * q1 + doy0 := by omega
    rw [h1.1, h1.2]
    by_cases h365 : doy0 = 365
    · by_cases hboth : q4 = 24 ∧ q100 = 3
      · have hsum : 36524 * q100 + 1461 * q4 + 365 * q1 + doy0 = 146096 := by omega
        rw [hsum]
        have ha : (146096 : Int) / 36524 = 4 := by decide
        have hb : (146096 : Int) % 36524 = 0 := by decide
        rw [ha, hb]; simp; omega
      · have h2 : (36524 * q100 + 1461 * q4 + 365 * q1 + doy0) / 36524 = q100 ∧
            (36524 * q100 + 1461 * q4 + 365 * q1 + doy0) % 36524 = 1461 * q4 + 1460 := by omega
        rw [h2.1, h2.2]
        have h3 : (1461 * q4 + 1460) / 1461 = q4 ∧ (1461 * q4 + 1460) % 1461 = 1460 := by omega
        rw [h3.1, h3.2]
        have h4 : (1460 : Int) / 365 = 4 := by decide
        rw [h4]
        simp only [or_true, ↓reduceIte]
        have : 400 * q400 + 100 * q100 + 4 * q4 + 4 = y := by omega
        exact this
    · have h2 : (36524 * q100 + 1461 * q4 + 365 * q1 + doy0) / 36524 = q100 ∧
          (36524 * q100 + 1461 * q4 + 365 * q1 + doy0) % 36524 = 1461 * q4 + 365 * q1 + doy0 := by omega
      rw [h2.1, h2.2]
      have h3 : (1461 * q4 + 365 * q1 + doy0) / 1461 = q4 ∧
          (1461 * q4 + 365 * q1 + doy0) % 1461 = 365 * q1 + doy0 := by omega
      rw [h3.1, h3.2]
      have h4 : (365 * q1 + doy0) / 365 = q1 := by omega
      rw [h4]; simp only [show ¬(q100 = 4 ∨ q1 = 4) by omega, ↓reduceIte]; omega

/-- Standalone pure `Int` helper for Reingold-Dershowitz month & correction recovery. -/
private theorem reingold_month_rec (y m d : Int) (hv : isValidGregorianDate y m d) :
    let doy0 := (367 * m - 362) / 12 +
      (if m ≤ 2 then 0 else if isGregorianLeapYear y then -1 else -2) + d - 1
    let mar1Offset : Int := if isGregorianLeapYear y then 60 else 59
    let corr : Int := if m ≤ 2 then 0 else if isGregorianLeapYear y then 1 else 2
    0 ≤ doy0 ∧ doy0 ≤ (if isGregorianLeapYear y then 365 else 364) ∧
    (doy0 < mar1Offset ↔ m ≤ 2) ∧
    (12 * (doy0 + corr) + 373) / 367 = m := by
  rcases hv with ⟨hm1, hm2, hd1, hd2⟩
  dsimp only
  unfold gregorianDaysInMonth at hd2
  have hmc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
             m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (cases hly : isGregorianLeapYear y <;> simp [hly] at hd2 ⊢ <;> omega)

/-- Helper: the year calculation inside `odinDatetimeUnsafeOrdinalToDate` recovers `Int64.ofInt y`. -/
private theorem unsafe_ordinal_to_date_year (ord y doy0 : Int)
    (hord_lo : -9223372036854775234 ≤ ord) (hord_hi : ord ≤ 9223372036854774869)
    (hd0_eq : ord - 1 = 365 * (y - 1) + (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400 + doy0)
    (hdoy0 : 0 ≤ doy0 ∧ doy0 ≤ (if isGregorianLeapYear y then 365 else 364)) :
    let d0 : I64 := Int64.ofInt ord - (1 : I64)
    let n400 : I64 := Int64.ofInt (Int.fdiv d0.toInt 146097)
    let d1 : Int := Int.fmod d0.toInt 146097
    let n100 : I64 := Int64.ofInt (Int.fdiv d1 36524)
    let d2 : Int := Int.fmod d1 36524
    let n4 : I64 := Int64.ofInt (Int.fdiv d2 1461)
    let d3 : Int := Int.fmod d2 1461
    let n1 : I64 := Int64.ofInt (Int.fdiv d3 365)
    let yBase : I64 := (400 : I64) * n400 + (100 : I64) * n100 + (4 : I64) * n4 + n1
    (if n100 == (4 : I64) || n1 == (4 : I64) then yBase else yBase + (1 : I64)) = Int64.ofInt y := by
  dsimp only
  have hyear_rec := reingold_year_rec y doy0 hdoy0
  dsimp only at hyear_rec
  rw [← hd0_eq] at hyear_rec
  have hd0_toInt : (Int64.ofInt ord - (1 : I64)).toInt = ord - 1 := by
    change (Int64.ofInt ord - Int64.ofInt 1).toInt = ord - 1
    rw [int64_sub_ofInt]
    exact int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  simp only [hd0_toInt,
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 146097),
             fmod_pos_eq_emod _ _ (by omega : (0 : Int) ≤ 146097),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 36524),
             fmod_pos_eq_emod _ _ (by omega : (0 : Int) ≤ 36524),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 1461),
             fmod_pos_eq_emod _ _ (by omega : (0 : Int) ≤ 1461),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 365)]
  have h100_b : 0 ≤ (ord - 1) % 146097 / 36524 ∧ (ord - 1) % 146097 / 36524 ≤ 4 := by omega
  have h1_b : 0 ≤ (ord - 1) % 146097 % 36524 % 1461 / 365 ∧
      (ord - 1) % 146097 % 36524 % 1461 / 365 ≤ 4 := by omega
  generalize hn400_eq : (ord - 1) / 146097 = n400 at hyear_rec ⊢
  generalize hn100_eq : (ord - 1) % 146097 / 36524 = n100 at hyear_rec h100_b ⊢
  generalize hn4_eq : (ord - 1) % 146097 % 36524 / 1461 = n4 at hyear_rec ⊢
  generalize hn1_eq : (ord - 1) % 146097 % 36524 % 1461 / 365 = n1 at hyear_rec h1_b ⊢
  have h1 : (Int64.ofInt n100 == (4 : I64)) = decide (n100 = 4) := by
    have ht : (Int64.ofInt n100).toInt = n100 :=
      int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    cases hb : (Int64.ofInt n100 == (4 : I64))
    · simp only [beq_eq_false_iff_ne] at hb
      have hne : n100 ≠ 4 := fun h => hb (by rw [h]; rfl)
      simp [hne]
    · simp only [beq_iff_eq] at hb
      have heq : n100 = 4 := by rw [← ht, hb]; rfl
      simp [heq]
  have h2 : (Int64.ofInt n1 == (4 : I64)) = decide (n1 = 4) := by
    have ht : (Int64.ofInt n1).toInt = n1 :=
      int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    cases hb : (Int64.ofInt n1 == (4 : I64))
    · simp only [beq_eq_false_iff_ne] at hb
      have hne : n1 ≠ 4 := fun h => hb (by rw [h]; rfl)
      simp [hne]
    · simp only [beq_iff_eq] at hb
      have heq : n1 = 4 := by rw [← ht, hb]; rfl
      simp [heq]
  have hcond : ((Int64.ofInt n100 == (4 : I64)) || (Int64.ofInt n1 == (4 : I64))) =
      decide (n100 = 4 ∨ n1 = 4) := by
    rw [h1, h2]; by_cases h100_4 : n100 = 4 <;> simp [h100_4]
  have hbase : (400 : I64) * Int64.ofInt n400 + (100 : I64) * Int64.ofInt n100 +
      (4 : I64) * Int64.ofInt n4 + Int64.ofInt n1 =
      Int64.ofInt (400 * n400 + 100 * n100 + 4 * n4 + n1) := by
    change Int64.ofInt 400 * Int64.ofInt n400 + Int64.ofInt 100 * Int64.ofInt n100 +
        Int64.ofInt 4 * Int64.ofInt n4 + Int64.ofInt n1 = _
    rw [int64_mul_ofInt, int64_mul_ofInt, int64_mul_ofInt,
        int64_add_ofInt, int64_add_ofInt, int64_add_ofInt]
  rw [hcond, hbase]
  by_cases hc : n100 = 4 ∨ n1 = 4
  · rw [if_pos hc] at hyear_rec
    simp only [hc, decide_true, ↓reduceIte, hyear_rec]
  · rw [if_neg hc] at hyear_rec
    simp only [hc, decide_false, ↓reduceIte]
    change Int64.ofInt (400 * n400 + 100 * n100 + 4 * n4 + n1) + Int64.ofInt 1 = Int64.ofInt y
    rw [int64_add_ofInt, hyear_rec]

private theorem unsafe_ordinal_to_date_eq (ordinal year jan1 mar1 : I64) (month day : I8)
    (hyear :
      (let d0 : I64 := ordinal - (1 : I64)
       let n400 : I64 := Int64.ofInt (Int.fdiv d0.toInt 146097)
       let d1 : Int := Int.fmod d0.toInt 146097
       let n100 : I64 := Int64.ofInt (Int.fdiv d1 36524)
       let d2 : Int := Int.fmod d1 36524
       let n4 : I64 := Int64.ofInt (Int.fdiv d2 1461)
       let d3 : Int := Int.fmod d2 1461
       let n1 : I64 := Int64.ofInt (Int.fdiv d3 365)
       let yBase : I64 := (400 : I64) * n400 + (100 : I64) * n100 + (4 : I64) * n4 + n1
       if n100 == (4 : I64) || n1 == (4 : I64) then yBase else yBase + (1 : I64)) = year)
    (hjan1 : odinDatetimeUnsafeDateToOrdinal { year := year, month := (1 : I8), day := (1 : I8) } = jan1)
    (hmar1 : odinDatetimeUnsafeDateToOrdinal { year := year, month := (3 : I8), day := (1 : I8) } = mar1)
    (hmonth : i64ToI8 (Int64.ofInt (Int.fdiv (((12 : I64) * ((ordinal - jan1) +
        (if ordinal < mar1 then (0 : I64)
         else if odinDatetimeIsLeapYear year.toInt then (1 : I64) else (2 : I64))) + (373 : I64)).toInt) 367)) = month)
    (hday : i64ToI8 (ordinal - odinDatetimeUnsafeDateToOrdinal { year := year, month := month, day := (1 : I8) } + (1 : I64)) = day) :
    odinDatetimeUnsafeOrdinalToDate ordinal = { year := year, month := month, day := day } := by
  subst hyear; subst hjan1; subst hmar1; subst hmonth; subst hday; rfl

/-- Core lemma: Reingold-Dershowitz `unsafe_ordinal_to_date` inverts `hinnantDaysFromCivil + 719163`
for EVERY valid Gregorian date `(y, m, d)` in `[MIN_DATE, MAX_DATE]`. -/
private theorem unsafe_ordinal_to_date_inv {y m d : Int}
    (hy_lo : -25252734927766552 ≤ y) (hy_hi : y ≤ 25252734927766552)
    (hv : isValidGregorianDate y m d) :
    odinDatetimeUnsafeOrdinalToDate (Int64.ofInt (hinnantDaysFromCivil y m d + 719163)) =
      { year := Int64.ofInt y, month := Int8.ofInt m, day := Int8.ofInt d } := by
  have hmrec := reingold_month_rec y m d hv
  dsimp only at hmrec
  rcases hv with ⟨hm1, hm2, hd1, hd2⟩
  have hdim_bounds := gregorianDaysInMonth_bounds y m hm1 hm2
  have hord_b := hinnant_ord_bounds hy_lo hy_hi ⟨hm1, hm2, hd1, hd2⟩
  have hord_re : hinnantDaysFromCivil y m d + 719163 =
      365 * (y - 1) + (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400 +
      (367 * m - 362) / 12 +
      (if m ≤ 2 then 0 else if isGregorianLeapYear y then -1 else -2) + d := by
    have hre := reingold_eq_hinnant y m d hm1 hm2
    simp only [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 4),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 12),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 100),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 400)] at hre
    omega
  generalize hord_eq : hinnantDaysFromCivil y m d + 719163 = ord at hord_b hord_re ⊢
  let jan1Int : Int := 365 * (y - 1) + (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400 + 1
  let doy0 : Int := ord - jan1Int
  have hdoy0_eq : doy0 = (367 * m - 362) / 12 +
      (if m ≤ 2 then 0 else if isGregorianLeapYear y then -1 else -2) + d - 1 := by omega
  have hdoy0_bounds : 0 ≤ doy0 ∧ doy0 ≤ (if isGregorianLeapYear y then 365 else 364) := by
    rw [hdoy0_eq]; exact ⟨hmrec.1, hmrec.2.1⟩
  have hy_eval := unsafe_ordinal_to_date_year ord y doy0 hord_b.1 hord_b.2 (by omega) hdoy0_bounds
  have hv_jan1 : isValidGregorianDate y 1 1 := by unfold isValidGregorianDate gregorianDaysInMonth; simp
  have hv_mar1 : isValidGregorianDate y 3 1 := by unfold isValidGregorianDate gregorianDaysInMonth; simp
  have hi8_1 : (1 : I8) = Int8.ofInt 1 := rfl
  have hi8_3 : (3 : I8) = Int8.ofInt 3 := rfl
  have hjan1 : odinDatetimeUnsafeDateToOrdinal { year := Int64.ofInt y, month := (1 : I8), day := (1 : I8) } =
      Int64.ofInt jan1Int := by
    rw [hi8_1]
    have h := unsafe_date_to_ordinal_exact hy_lo hy_hi hv_jan1
    have hre := reingold_eq_hinnant y 1 1 (by omega) (by omega)
    simp only [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 4),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 12),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 100),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 400)] at hre
    have heq : hinnantDaysFromCivil y 1 1 + 719163 = jan1Int := by omega
    rw [heq] at h; exact h
  let mar1Int : Int := jan1Int + (if isGregorianLeapYear y then 60 else 59)
  have hmar1_eq_h : hinnantDaysFromCivil y 3 1 + 719163 = mar1Int := by
    have hre := reingold_eq_hinnant y 3 1 (by omega) (by omega)
    simp only [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 4),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 12),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 100),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 400)] at hre
    cases hly : isGregorianLeapYear y <;> simp [mar1Int, hly] at hre ⊢ <;> omega
  have hmar1 : odinDatetimeUnsafeDateToOrdinal { year := Int64.ofInt y, month := (3 : I8), day := (1 : I8) } =
      Int64.ofInt mar1Int := by
    rw [hi8_3, hi8_1]
    have h := unsafe_date_to_ordinal_exact hy_lo hy_hi hv_mar1
    rw [hmar1_eq_h] at h; exact h
  have hmar1_b := hinnant_ord_bounds hy_lo hy_hi hv_mar1
  have hord_lt_mar1 : (Int64.ofInt ord < Int64.ofInt mar1Int) ↔ m ≤ 2 := by
    rw [Int64.lt_iff_toInt_lt,
        int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega),
        int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
    have hlt_iff : ord < mar1Int ↔ doy0 < (if isGregorianLeapYear y then 60 else 59) := by
      dsimp only [mar1Int, doy0]; omega
    rw [hlt_iff, hdoy0_eq]; exact hmrec.2.2.1
  have hy_i : (Int64.ofInt y).toInt = y :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  let corrInt : Int := if m ≤ 2 then 0 else if isGregorianLeapYear y then 1 else 2
  have hcorr_i64 :
      (if Int64.ofInt ord < Int64.ofInt mar1Int then (0 : I64)
       else if odinDatetimeIsLeapYear (Int64.ofInt y).toInt then (1 : I64) else (2 : I64)) = Int64.ofInt corrInt := by
    rw [hy_i, leap_year_eq]
    by_cases h : m ≤ 2
    · have h' := hord_lt_mar1.mpr h; simp [corrInt, h, h']
    · have h' : ¬(Int64.ofInt ord < Int64.ofInt mar1Int) := fun hc => h (hord_lt_mar1.mp hc)
      cases hly : isGregorianLeapYear y <;> simp [corrInt, h, h', hly]
  have hmon_math : (12 * (doy0 + corrInt) + 373) / 367 = m := by
    rw [hdoy0_eq]; exact hmrec.2.2.2
  have hmon_i8 :
      i64ToI8 (Int64.ofInt (Int.fdiv (((12 : I64) * ((Int64.ofInt ord - Int64.ofInt jan1Int) +
        (if Int64.ofInt ord < Int64.ofInt mar1Int then (0 : I64)
         else if odinDatetimeIsLeapYear (Int64.ofInt y).toInt then (1 : I64) else (2 : I64))) + (373 : I64)).toInt) 367)) =
      Int8.ofInt m := by
    rw [hcorr_i64, int64_sub_ofInt]
    change i64ToI8 (Int64.ofInt (Int.fdiv ((Int64.ofInt 12 * (Int64.ofInt doy0 + Int64.ofInt corrInt) + Int64.ofInt 373).toInt) 367)) = _
    rw [int64_add_ofInt, int64_mul_ofInt, int64_add_ofInt]
    have hnum_toInt : (Int64.ofInt (12 * (doy0 + corrInt) + 373)).toInt = 12 * (doy0 + corrInt) + 373 := by
      have : 0 ≤ corrInt ∧ corrInt ≤ 2 := by
        by_cases h : m ≤ 2
        · simp [corrInt, h]
        · cases hly : isGregorianLeapYear y <;> simp [corrInt, h, hly] <;> omega
      have : doy0 ≤ 365 := by
        cases hly : isGregorianLeapYear y
        · rw [hly] at hdoy0_bounds; simp only [Bool.false_eq_true, ↓reduceIte] at hdoy0_bounds; omega
        · rw [hly] at hdoy0_bounds; simp only [↓reduceIte] at hdoy0_bounds; omega
      exact int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    rw [hnum_toInt, fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 367), hmon_math]
    exact i64_to_i8_ofInt (by omega) (by omega)
  have hv_m1 : isValidGregorianDate y m 1 := ⟨hm1, hm2, by omega, by omega⟩
  have hm1_ord : odinDatetimeUnsafeDateToOrdinal { year := Int64.ofInt y, month := Int8.ofInt m, day := (1 : I8) } =
      Int64.ofInt (hinnantDaysFromCivil y m 1 + 719163) := by
    rw [hi8_1]
    exact unsafe_date_to_ordinal_exact hy_lo hy_hi hv_m1
  have hday_math : ord - (hinnantDaysFromCivil y m 1 + 719163) + 1 = d := by
    have hre1 := reingold_eq_hinnant y m 1 hm1 hm2
    simp only [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 4),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 12),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 100),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 400)] at hre1
    omega
  have hday_i8 :
      i64ToI8 (Int64.ofInt ord - odinDatetimeUnsafeDateToOrdinal { year := Int64.ofInt y, month := Int8.ofInt m, day := (1 : I8) } + (1 : I64)) =
      Int8.ofInt d := by
    rw [hm1_ord]
    change i64ToI8 (Int64.ofInt ord - Int64.ofInt (hinnantDaysFromCivil y m 1 + 719163) + Int64.ofInt 1) = _
    rw [int64_sub_ofInt, int64_add_ofInt, hday_math]
    exact i64_to_i8_ofInt (by omega) (by omega)
  exact unsafe_ordinal_to_date_eq (Int64.ofInt ord) (Int64.ofInt y) (Int64.ofInt jan1Int)
    (Int64.ofInt mar1Int) (Int8.ofInt m) (Int8.ofInt d) hy_eval hjan1 hmar1 hmon_i8 hday_i8

/-- Theorem 1: `days_from_civil` agrees with Howard Hinnant's independent Gregorian algorithm
for ALL valid Gregorian dates in the safe `i64` year range. -/
theorem days_from_civil_eq_hinnant (y m d : Int)
    (hy : safeCivilYear y) (hv : isValidGregorianDate y m d) :
    days_from_civil (Int64.ofInt y) (Int64.ofInt m) (Int64.ofInt d) =
      .ok (Int64.ofInt (hinnantDaysFromCivil y m d)) := by
  rcases hy with ⟨hy_lo, hy_hi⟩
  rcases hv with ⟨hm1, hm2, hd1, hd2⟩
  have hdim_le := (gregorianDaysInMonth_bounds y m hm1 hm2).2
  unfold days_from_civil
  rw [i64_to_i8_ofInt (by omega) (by omega), i64_to_i8_ofInt (by omega) (by omega)]
  rw [unsafe_date_to_ordinal_exact (by omega) hy_hi ⟨hm1, hm2, hd1, hd2⟩]
  change Result.ok (Int64.ofInt (hinnantDaysFromCivil y m d + 719163) - Int64.ofInt 719163) = _
  rw [int64_sub_ofInt]
  congr 2; omega

/-- Theorem 2: `civil_from_days` agrees with Howard Hinnant's inverse Gregorian algorithm and always
produces a valid Gregorian date for ALL Unix days in `safeCivilDay`. -/
theorem civil_from_days_eq_hinnant (z : I64) (hz : safeCivilDay z.toInt) :
    civil_from_days z =
      .ok (Int64.ofInt (hinnantCivilFromDays z.toInt).1,
           Int64.ofInt (hinnantCivilFromDays z.toInt).2.1,
           Int64.ofInt (hinnantCivilFromDays z.toInt).2.2) ∧
    isValidGregorianDate (hinnantCivilFromDays z.toInt).1
      (hinnantCivilFromDays z.toInt).2.1 (hinnantCivilFromDays z.toInt).2.2 := by
  have hspec := hinnant_civil_from_days_spec z.toInt
  have hyb := hinnant_civil_year_bounds hz
  generalize hc : hinnantCivilFromDays z.toInt = res at hspec hyb ⊢
  rcases res with ⟨y, m, d⟩
  rcases hspec with ⟨hv, hdays⟩
  rcases hyb with ⟨hy_lo, hy_hi⟩
  rcases hv with ⟨hm1, hm2, hd1, hd2⟩
  have hdim_le := (gregorianDaysInMonth_bounds y m hm1 hm2).2
  refine ⟨?_, ⟨hm1, hm2, hd1, hd2⟩⟩
  unfold civil_from_days
  have hz_add : z + (719163 : I64) = Int64.ofInt (hinnantDaysFromCivil y m d + 719163) := by
    rw [hdays]
    calc z + (719163 : I64)
      _ = Int64.ofInt z.toInt + Int64.ofInt 719163 := by rw [int64_ofInt_toInt_eq z]; rfl
      _ = Int64.ofInt (z.toInt + 719163) := int64_add_ofInt z.toInt 719163
  rw [hz_add, unsafe_ordinal_to_date_inv hy_lo hy_hi ⟨hm1, hm2, hd1, hd2⟩]
  dsimp only
  rw [i8_to_i64_ofInt (by omega) (by omega), i8_to_i64_ofInt (by omega) (by omega)]
  rfl

/-- Theorem 3: Exact two-sided bijection between `days_from_civil` and `civil_from_days`
plus golden calendar anchors (epoch, leap years, century non-leap 1900, 0000-01-01, 9999-12-31). -/
theorem civil_days_bijection :
    (∀ y m d : Int, safeCivilYear y → isValidGregorianDate y m d →
      ∃ z : I64,
        days_from_civil (Int64.ofInt y) (Int64.ofInt m) (Int64.ofInt d) = .ok z ∧
        civil_from_days z = .ok (Int64.ofInt y, Int64.ofInt m, Int64.ofInt d)) ∧
    (∀ z : I64, safeCivilDay z.toInt →
      ∃ y m d : I64,
        civil_from_days z = .ok (y, m, d) ∧
        days_from_civil y m d = .ok z) ∧
    (days_from_civil (1970 : I64) (1 : I64) (1 : I64) = .ok (0 : I64) ∧
     civil_from_days (0 : I64) = .ok ((1970 : I64), (1 : I64), (1 : I64)) ∧
     days_from_civil (1969 : I64) (12 : I64) (31 : I64) = .ok (-1 : I64) ∧
     days_from_civil (2000 : I64) (2 : I64) (29 : I64) = .ok (11016 : I64) ∧
     days_from_civil (1900 : I64) (3 : I64) (1 : I64) = .ok (-25508 : I64) ∧
     days_from_civil (2024 : I64) (2 : I64) (29 : I64) = .ok (19782 : I64) ∧
     days_from_civil (0 : I64) (1 : I64) (1 : I64) = .ok (-719528 : I64) ∧
     days_from_civil (9999 : I64) (12 : I64) (31 : I64) = .ok (2932896 : I64)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y m d hy hv
    refine ⟨Int64.ofInt (hinnantDaysFromCivil y m d), days_from_civil_eq_hinnant y m d hy hv, ?_⟩
    have hmin_safe : hinnantDaysFromCivil (-25252734927764582) 1 1 = -9223372036854774869 := by
      unfold hinnantDaysFromCivil; decide
    have hv_safe_min : isValidGregorianDate (-25252734927764582) 1 1 := by
      unfold isValidGregorianDate gregorianDaysInMonth; simp
    have hord_b := hinnant_ord_bounds (by rcases hy with ⟨a, _⟩; omega) hy.2 hv
    have hz_lo : i64MinInt ≤ hinnantDaysFromCivil y m d := by
      unfold i64MinInt
      rcases hy with ⟨hy_lo, _⟩
      rcases hv with ⟨hm1, hm2, hd1, hd2⟩
      by_cases heq : y = -25252734927764582 ∧ m = 1 ∧ d = 1
      · rcases heq with ⟨rfl, rfl, rfl⟩; omega
      · have hlt : dateLt (-25252734927764582, 1, 1) (y, m, d) := by dsimp only [dateLt]; omega
        have := hinnant_strict_mono hv_safe_min ⟨hm1, hm2, hd1, hd2⟩ hlt; omega
    have hz_toInt : (Int64.ofInt (hinnantDaysFromCivil y m d)).toInt = hinnantDaysFromCivil y m d :=
      int64_toInt_ofInt_bounds hz_lo (by unfold i64MaxInt; omega)
    have hsafe_z : safeCivilDay (Int64.ofInt (hinnantDaysFromCivil y m d)).toInt := by
      rw [hz_toInt]; exact ⟨hz_lo, by omega⟩
    have hcfd := civil_from_days_eq_hinnant (Int64.ofInt (hinnantDaysFromCivil y m d)) hsafe_z
    rw [hz_toInt, hinnant_left_inv hv] at hcfd
    exact hcfd.1
  · intro z hz
    have hcfd := civil_from_days_eq_hinnant z hz
    have hyb := hinnant_civil_year_bounds hz
    have hspec := hinnant_civil_from_days_spec z.toInt
    generalize hc : hinnantCivilFromDays z.toInt = res at hcfd hyb hspec
    rcases res with ⟨y, m, d⟩
    dsimp only at hcfd
    rcases hcfd with ⟨hres, hv⟩
    rcases hyb with ⟨hy_lo, hy_hi⟩
    rcases hv with ⟨hm1, hm2, hd1, hd2⟩
    have hdim_le := (gregorianDaysInMonth_bounds y m hm1 hm2).2
    refine ⟨Int64.ofInt y, Int64.ofInt m, Int64.ofInt d, hres, ?_⟩
    unfold days_from_civil
    rw [i64_to_i8_ofInt (by omega) (by omega), i64_to_i8_ofInt (by omega) (by omega)]
    rw [unsafe_date_to_ordinal_exact hy_lo hy_hi ⟨hm1, hm2, hd1, hd2⟩]
    rw [hspec.2]
    change Result.ok (Int64.ofInt (z.toInt + 719163) - Int64.ofInt 719163) = _
    rw [int64_sub_ofInt]
    have hcancel : z.toInt + 719163 - 719163 = z.toInt := by omega
    rw [hcancel, int64_ofInt_toInt_eq]
  · decide

/-- Theorem 4 (Real Bug #1 in unmodified `timezones.odin`):
At Odin's own `datetime.MIN_DATE = (-25252734927766552, 1, 1)`, `days_from_civil` underflows signed `i64`
in `ord - UNIX_EPOCH_ORDINAL` and wraps POSITIVE to `+9223372036854057219`!
Similarly, `civil_from_days i64.max` overflows `z + 719163` and wraps into negative year `-25252734927764585`! -/
theorem days_from_civil_min_date_underflow_bug :
    days_from_civil (Int64.ofInt (-25252734927766552)) (1 : I64) (1 : I64) =
      .ok (Int64.ofInt 9223372036854057219) ∧
    civil_from_days (Int64.ofInt 9223372036854775807) =
      .ok (Int64.ofInt (-25252734927764585), (6 : I64), (6 : I64)) := by
  decide

/-! ## Section 2: `parse_uint_digits` Exact Spec + Negative-`lo` UB Bug -/

private theorem rangeLoopNat_parse_digits (s : OdinString) (hs : (s.size : Int) ≤ i64MaxInt) :
    ∀ (steps : Nat) (cur : Int) (acc : I64),
      0 ≤ cur →
      cur + steps ≤ s.size →
      0 ≤ acc.toInt →
      acc.toInt * (10 : Int) ^ steps + (10 : Int) ^ steps ≤ i64MaxInt →
      (allAsciiDigitsRange s cur.toNat (cur.toNat + steps) →
        rangeLoopNat cur steps acc
          (fun (i : I64) (__bst_14 : I64) => do
            let mut val : I64 := __bst_14
            let __init_15 : U8 := (← sliceGet (s) (i))
            let mut ch : U8 := __init_15
            if ((ch < (48 : U8)) || (ch > (57 : U8))) then do
              return LoopStep.ret (((0 : I64), false))
            let __asgn_16 : I64 := ((val * (10 : I64)) + (u8ToI64 ((ch - (48 : U8)))))
            val := __asgn_16
            return LoopStep.cont val) =
        Result.ok (LoopOut.done (Int64.ofInt (parseDecNatAux s cur.toNat acc.toInt.toNat steps : Nat)))) ∧
      (¬allAsciiDigitsRange s cur.toNat (cur.toNat + steps) →
        rangeLoopNat cur steps acc
          (fun (i : I64) (__bst_14 : I64) => do
            let mut val : I64 := __bst_14
            let __init_15 : U8 := (← sliceGet (s) (i))
            let mut ch : U8 := __init_15
            if ((ch < (48 : U8)) || (ch > (57 : U8))) then do
              return LoopStep.ret (((0 : I64), false))
            let __asgn_16 : I64 := ((val * (10 : I64)) + (u8ToI64 ((ch - (48 : U8)))))
            val := __asgn_16
            return LoopStep.cont val) =
        Result.ok (LoopOut.ret ((0 : I64), false))) := by
  intro steps
  induction steps with
  | zero =>
    intro cur acc hcur _ hacc _
    have hall : allAsciiDigitsRange s cur.toNat (cur.toNat + 0) := by
      intro i _ h1 h2; omega
    constructor
    · intro _
      unfold rangeLoopNat parseDecNatAux
      congr 2
      apply int64_eq_of_toInt_eq
      have hacc_hi : acc.toInt ≤ i64MaxInt := by
        unfold i64MaxInt; exact Int64.toInt_le acc
      rw [int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by omega)]
      omega
    · intro hnot; exact absurd hall hnot
  | succ k ih =>
    intro cur acc hcur hhi hacc hbound
    have hcur_toInt : (Int64.ofInt cur).toInt = cur :=
      int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by omega)
    have hcur_lt_s : cur.toNat < s.size := by omega
    have hget : sliceGet s (Int64.ofInt cur) = .ok (s[cur.toNat]'hcur_lt_s) := by
      unfold sliceGet
      rw [hcur_toInt]
      have hneg : ¬(cur < 0) := by omega
      simp [hneg, hcur_lt_s]
    let ch := s[cur.toNat]'hcur_lt_s
    have hstep_eq :
        rangeLoopNat cur (k + 1) acc
          (fun (i : I64) (__bst_14 : I64) => do
            let mut val : I64 := __bst_14
            let __init_15 : U8 := (← sliceGet (s) (i))
            let mut ch : U8 := __init_15
            if ((ch < (48 : U8)) || (ch > (57 : U8))) then do
              return LoopStep.ret (((0 : I64), false))
            let __asgn_16 : I64 := ((val * (10 : I64)) + (u8ToI64 ((ch - (48 : U8)))))
            val := __asgn_16
            return LoopStep.cont val) =
        if isAsciiDigit ch = true then
          rangeLoopNat (cur + 1) k (acc * (10 : I64) + u8ToI64 (ch - (48 : U8)))
            (fun (i : I64) (__bst_14 : I64) => do
              let mut val : I64 := __bst_14
              let __init_15 : U8 := (← sliceGet (s) (i))
              let mut ch : U8 := __init_15
              if ((ch < (48 : U8)) || (ch > (57 : U8))) then do
                return LoopStep.ret (((0 : I64), false))
              let __asgn_16 : I64 := ((val * (10 : I64)) + (u8ToI64 ((ch - (48 : U8)))))
              val := __asgn_16
              return LoopStep.cont val)
        else
          Result.ok (LoopOut.ret ((0 : I64), false)) := by
      have hunf : ∀ {σ ρ : Type} (c : Int) (n : Nat) (st : σ) (b : I64 → σ → Result (LoopStep σ ρ)),
          rangeLoopNat c (n + 1) st b =
          (b (Int64.ofInt c) st >>= fun step =>
            match step with
            | .cont s' => rangeLoopNat (c + 1) n s' b
            | .brk s' => .ok (.done s')
            | .ret r => .ok (.ret r)) := fun _ _ _ _ => rfl
      rw [hunf]
      dsimp only
      rw [hget, result_bind_ok]
      by_cases hdig : isAsciiDigit ch = true
      · have hch_range : (48 : U8) ≤ ch ∧ ch ≤ (57 : U8) := by
          unfold isAsciiDigit at hdig
          simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hdig
          exact hdig
        have hcond_f : ((ch < (48 : U8)) || (ch > (57 : U8))) = false := by
          have h1 : ¬(ch < (48 : U8)) := fun hc => Nat.not_lt.mpr (UInt8.le_iff_toNat_le.mp hch_range.1) (UInt8.lt_iff_toNat_lt.mp hc)
          have h2 : ¬(ch > (57 : U8)) := fun hc => Nat.not_lt.mpr (UInt8.le_iff_toNat_le.mp hch_range.2) (UInt8.lt_iff_toNat_lt.mp hc)
          simp only [h1, h2, decide_false, Bool.or_self]
        rw [if_pos hdig]
        change (if ((ch < (48 : U8)) || (ch > (57 : U8))) = true then pure (LoopStep.ret ((0 : I64), false))
                else pure (LoopStep.cont (acc * (10 : I64) + u8ToI64 (ch - (48 : U8))))) >>= _ = _
        rw [hcond_f]
        simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
      · have hcond_t : ((ch < (48 : U8)) || (ch > (57 : U8))) = true := by
          unfold isAsciiDigit at hdig
          by_cases h1 : ch < (48 : U8)
          · simp [h1]
          · by_cases h2 : ch > (57 : U8)
            · simp [h2]
            · exfalso; apply hdig
              have ha : (48 : U8) ≤ ch := UInt8.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun hc => h1 (UInt8.lt_iff_toNat_lt.mpr hc)))
              have hb : ch ≤ (57 : U8) := UInt8.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun hc => h2 (UInt8.lt_iff_toNat_lt.mpr hc)))
              simp [ha, hb]
        rw [if_neg hdig]
        change (if ((ch < (48 : U8)) || (ch > (57 : U8))) = true then pure (LoopStep.ret ((0 : I64), false))
                else pure (LoopStep.cont (acc * (10 : I64) + u8ToI64 (ch - (48 : U8))))) >>= _ = _
        rw [hcond_t]
        simp only [↓reduceIte, result_pure_eq, result_bind_ok]
    by_cases hdig : isAsciiDigit ch = true
    · have hch_u8 : (48 : U8) ≤ ch ∧ ch ≤ (57 : U8) := by
        unfold isAsciiDigit at hdig
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hdig
        exact hdig
      have hch_range : 48 ≤ ch.toNat ∧ ch.toNat ≤ 57 :=
        ⟨UInt8.le_iff_toNat_le.mp hch_u8.1, UInt8.le_iff_toNat_le.mp hch_u8.2⟩
      have hd_sub : (ch - (48 : U8)).toNat = ch.toNat - 48 :=
        UInt8.toNat_sub_of_le ch (48 : U8) hch_u8.1
      have hd_val : (u8ToI64 (ch - (48 : U8))).toInt = ((ch - (48 : U8)).toNat : Int) :=
        u8_to_i64_toInt (ch - (48 : U8))
      have hpow_pos : (1 : Int) ≤ (10 : Int) ^ k := by
        have : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
        exact_mod_cast this
      have hpow_succ : (10 : Int) ^ (k + 1) = (10 : Int) ^ k * 10 := Int.pow_succ 10 k
      have hd9 : ((ch - (48 : U8)).toNat : Int) ≤ 9 := by omega
      have hmul_le : ((ch - (48 : U8)).toNat : Int) * (10 : Int) ^ k ≤ 9 * (10 : Int) ^ k :=
        Int.mul_le_mul_of_nonneg_right hd9 (by omega)
      have hnext_bound : (acc.toInt * 10 + ((ch - (48 : U8)).toNat : Int)) * (10 : Int) ^ k + (10 : Int) ^ k ≤ i64MaxInt := by
        have h1 : (acc.toInt * 10 + ((ch - (48 : U8)).toNat : Int)) * (10 : Int) ^ k =
            acc.toInt * ((10 : Int) ^ k * 10) + ((ch - (48 : U8)).toNat : Int) * (10 : Int) ^ k := by
          rw [Int.add_mul, Int.mul_assoc, Int.mul_comm 10 ((10 : Int) ^ k)]
        rw [hpow_succ] at hbound
        omega
      let nextAcc : I64 := acc * (10 : I64) + u8ToI64 (ch - (48 : U8))
      have hnext_toInt : nextAcc.toInt = acc.toInt * 10 + ((ch - (48 : U8)).toNat : Int) := by
        have h1 : nextAcc = Int64.ofInt (acc.toInt * 10 + ((ch - (48 : U8)).toNat : Int)) := by
          calc nextAcc
            _ = Int64.ofInt acc.toInt * Int64.ofInt 10 + Int64.ofInt (u8ToI64 (ch - (48 : U8))).toInt := by
                change acc * (10 : I64) + u8ToI64 (ch - (48 : U8)) = _
                rw [int64_ofInt_toInt_eq acc, int64_ofInt_toInt_eq (u8ToI64 (ch - (48 : U8)))]; rfl
            _ = Int64.ofInt (acc.toInt * 10 + ((ch - (48 : U8)).toNat : Int)) := by
                rw [hd_val, int64_mul_ofInt, int64_add_ofInt]
        rw [h1]
        have hnn : 0 ≤ acc.toInt * 10 + ((ch - (48 : U8)).toNat : Int) := by omega
        have hmul1 : (acc.toInt * 10 + ((ch - (48 : U8)).toNat : Int)) * 1 ≤
            (acc.toInt * 10 + ((ch - (48 : U8)).toNat : Int)) * (10 : Int) ^ k :=
          Int.mul_le_mul_of_nonneg_left hpow_pos hnn
        exact int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by omega)
      have hrec := ih (cur + 1) nextAcc (by omega) (by omega) (by omega) (by rw [hnext_toInt]; exact hnext_bound)
      have hcur1 : (cur + 1).toNat = cur.toNat + 1 := by omega
      have hall_iff : allAsciiDigitsRange s (cur + 1).toNat ((cur + 1).toNat + k) ↔
          allAsciiDigitsRange s cur.toNat (cur.toNat + (k + 1)) := by
        constructor
        · intro h i hi_s hge hlt'
          by_cases heq : i = cur.toNat
          · subst heq; exact hdig
          · exact h i hi_s (by omega) (by omega)
        · intro h i hi_s hge hlt'
          exact h i hi_s (by omega) (by omega)
      have hnat_eq :
          parseDecNatAux s (cur + 1).toNat nextAcc.toInt.toNat k =
          parseDecNatAux s cur.toNat acc.toInt.toNat (k + 1) := by
        simp only [parseDecNatAux, hcur_lt_s, ↓reduceDIte]
        rw [hcur1]
        have harg : nextAcc.toInt.toNat = acc.toInt.toNat * 10 + (ch - (48 : U8)).toNat := by
          rw [hnext_toInt]; omega
        rw [harg]
      rw [hstep_eq, if_pos hdig]
      constructor
      · intro hall
        rw [hrec.1 (hall_iff.mpr hall), hnat_eq]
      · intro hnot
        exact hrec.2 (fun hc => hnot (hall_iff.mp hc))
    · rw [hstep_eq, if_neg hdig]
      have hnot_all : ¬allAsciiDigitsRange s cur.toNat (cur.toNat + (k + 1)) := by
        intro hall
        exact hdig (hall cur.toNat hcur_lt_s (by omega) (by omega))
      constructor
      · intro hall; exact absurd hall hnot_all
      · intro _; rfl

/-- Theorem 5: Exact specification of `parse_uint_digits` for any valid non-negative slice `[lo, hi)`
up to 18 digits (no `i64` overflow), plus rejection on `hi > len(s)` or `hi ≤ lo`. -/
theorem parse_uint_digits_spec (s : OdinString) (lo hi : I64)
    (hs : (s.size : Int) ≤ i64MaxInt) :
    (hi.toInt > s.size ∨ hi.toInt ≤ lo.toInt →
      parse_uint_digits s lo hi = .ok ((0 : I64), false)) ∧
    (0 ≤ lo.toInt → lo.toInt < hi.toInt → hi.toInt ≤ s.size → hi.toInt - lo.toInt ≤ 18 →
      (allAsciiDigitsRange s lo.toInt.toNat hi.toInt.toNat →
        parse_uint_digits s lo hi = .ok (Int64.ofInt (parseDecNat s lo.toInt.toNat hi.toInt.toNat : Nat), true)) ∧
      (¬allAsciiDigitsRange s lo.toInt.toNat hi.toInt.toNat →
        parse_uint_digits s lo hi = .ok ((0 : I64), false))) := by
  have hlen : sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
    unfold sliceLen
    have h : ¬((s.size : Int) > i64MaxInt) := by omega
    simp [h]
  have hlen_toInt : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) hs
  constructor
  · intro hbad
    unfold parse_uint_digits
    rw [hlen, result_bind_ok]
    have hcond : ((hi > Int64.ofInt (s.size : Int)) || (hi ≤ lo)) = true := by
      rcases hbad with h1 | h2
      · have hgt : hi > Int64.ofInt (s.size : Int) :=
          Int64.lt_iff_toInt_lt.mpr (by omega)
        simp [hgt]
      · have hle : hi ≤ lo := Int64.le_iff_toInt_le.mpr h2
        simp [hle]
    simp [hcond, result_pure_eq]
  · intro hlo hlt hhi hspan
    have hcond : ((hi > Int64.ofInt (s.size : Int)) || (hi ≤ lo)) = false := by
      have h1 : ¬(hi > Int64.ofInt (s.size : Int)) := by
        rw [gt_iff_lt, Int64.lt_iff_toInt_lt]; omega
      have h2 : ¬(hi ≤ lo) := by
        rw [Int64.le_iff_toInt_le]; omega
      simp [h1, h2]
    let steps := (hi.toInt - lo.toInt).toNat
    have hsteps_le : steps ≤ 18 := by omega
    have hpow_le : (10 : Int) ^ steps ≤ i64MaxInt := by
      have hnat : 10 ^ steps ≤ 10 ^ 18 := Nat.pow_le_pow_right (by omega) hsteps_le
      have h18 : (10 ^ 18 : Int) ≤ i64MaxInt := by unfold i64MaxInt; decide
      have : ((10 ^ steps : Nat) : Int) ≤ ((10 ^ 18 : Nat) : Int) := by exact_mod_cast hnat
      have hcast : ((10 ^ steps : Nat) : Int) = (10 : Int) ^ steps := by simp
      omega
    have hloop := rangeLoopNat_parse_digits s hs steps lo.toInt (0 : I64) hlo (by omega)
      (by decide) (by change (0 : Int) * (10 : Int) ^ steps + (10 : Int) ^ steps ≤ i64MaxInt; omega)
    have hhi_eq : lo.toInt.toNat + steps = hi.toInt.toNat := by omega
    have hsub_eq : hi.toInt.toNat - lo.toInt.toNat = steps := by omega
    constructor
    · intro hall
      unfold parse_uint_digits
      rw [hlen, result_bind_ok]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      unfold rangeLoop
      simp only [hlt, ↓reduceIte]
      rw [hloop.1 (by rw [hhi_eq]; exact hall)]
      unfold parseDecNat
      rw [hsub_eq]
      rfl
    · intro hnot
      unfold parse_uint_digits
      rw [hlen, result_bind_ok]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      unfold rangeLoop
      simp only [hlt, ↓reduceIte]
      rw [hloop.2 (by rw [hhi_eq]; exact hnot)]
      rfl

/-- Theorem 6 (Real Bug #2 in unmodified `timezones.odin`):
`parse_uint_digits` omits `lo < 0`, so passing negative `lo` with `lo < hi ≤ len(s)`
indexes `s[lo]` out-of-bounds and traps with `.ub "slice index negative"`. -/
theorem parse_uint_digits_negative_lo_ub_bug :
    parse_uint_digits (asciiStr "0") (-1 : I64) (1 : I64) =
      .ub "slice index negative" := by
  decide

private theorem result_bind_pure {α : Type} (x : Result α) : (x >>= pure) = x := by
  cases x <;> rfl

private theorem result_bind_assoc {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  cases x <;> rfl

private theorem floor_divmod_86400 (x : I64) :
    odinMathFloorDivmod x (86400 : I64) =
      .ok (Int64.ofInt (Int.fdiv x.toInt 86400), Int64.ofInt (Int.fmod x.toInt 86400)) := by
  unfold odinMathFloorDivmod
  have hne0 : ((86400 : I64) == (0 : I64)) = false := rfl
  have h86400 : (86400 : I64).toInt = 86400 := rfl
  have hnem1 : (x.toInt == i64MinInt && (86400 : Int) == -1) = false := by simp
  simp only [hne0, h86400, hnem1, Bool.false_eq_true, ↓reduceIte]
  rw [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 86400),
      fmod_pos_eq_emod _ _ (by omega : (0 : Int) ≤ 86400),
      Int.tdiv_eq_ediv, Int.tmod_eq_emod]
  by_cases hdvd : 0 ≤ x.toInt ∨ (86400 : Int) ∣ x.toInt
  · have hnat0 : ((0 : Nat) : Int) = 0 := rfl
    simp only [hdvd, ↓reduceIte, hnat0, Int.add_zero, Int.sub_zero]
    have hrem_nn : ¬(x.toInt % 86400 < 0) := by omega
    have h86400_nneg : ¬((86400 : Int) < 0) := by omega
    simp only [hrem_nn, h86400_nneg, decide_false, Bool.false_and, Bool.and_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [hdvd, ↓reduceIte]
    have hrem_pos : 0 < x.toInt % 86400 ∧ x.toInt % 86400 < 86400 := by
      have hne0' : x.toInt % 86400 ≠ 0 := fun h => hdvd (Or.inr (Int.dvd_of_emod_eq_zero h))
      omega
    have hsign : (86400 : Int).sign = 1 := rfl
    have hnat : ((86400 : Int).natAbs : Int) = 86400 := rfl
    rw [hsign, hnat]
    have hneg : x.toInt % 86400 - 86400 < 0 := by omega
    have hpos86 : (86400 : Int) > 0 := by omega
    simp only [hneg, hpos86, decide_true, Bool.and_true, Bool.or_true, ↓reduceIte]
    apply congrArg Result.ok
    exact Prod.ext (congrArg Int64.ofInt (by omega)) (congrArg Int64.ofInt (by omega))

private theorem floor_div_86400 (x : I64) :
    odinMathFloorDiv x (86400 : I64) = .ok (Int64.ofInt (Int.fdiv x.toInt 86400)) := by
  unfold odinMathFloorDiv
  simp only [floor_divmod_86400 x, result_bind_ok, result_pure_eq]

/-! ## Section 3: ISO-8601 Formatting, Fixed Offsets, Parsing, Round-Trip & Real Bugs -/

private theorem i64Div_nonneg (a b : Int) (ha0 : 0 ≤ a) (ha1 : a ≤ i64MaxInt) (hb0 : 0 < b) (hb1 : b ≤ i64MaxInt) :
    i64Div (Int64.ofInt a) (Int64.ofInt b) = .ok (Int64.ofInt (a / b)) := by
  unfold i64Div
  have ha_i : (Int64.ofInt a).toInt = a := int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) ha1
  have hb_i : (Int64.ofInt b).toInt = b := int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) hb1
  have hne0 : (Int64.ofInt b == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]; intro hc
    have := congrArg Int64.toInt hc; rw [hb_i] at this; change b = 0 at this; omega
  have hnem1 : (a == i64MinInt && b == -1) = false := by
    have : (b == -1) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [this]
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, ha_i, hb_i, hnem1]
  rw [Int.tdiv_eq_ediv]; simp [ha0]

private theorem i64Rem_nonneg (a b : Int) (ha0 : 0 ≤ a) (ha1 : a ≤ i64MaxInt) (hb0 : 0 < b) (hb1 : b ≤ i64MaxInt) :
    i64Rem (Int64.ofInt a) (Int64.ofInt b) = .ok (Int64.ofInt (a % b)) := by
  unfold i64Rem
  have ha_i : (Int64.ofInt a).toInt = a := int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) ha1
  have hb_i : (Int64.ofInt b).toInt = b := int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) hb1
  have hne0 : (Int64.ofInt b == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]; intro hc
    have := congrArg Int64.toInt hc; rw [hb_i] at this; change b = 0 at this; omega
  have hnem1 : (a == i64MinInt && b == -1) = false := by
    have : (b == -1) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [this]
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, ha_i, hb_i, hnem1]
  rw [Int.tmod_eq_emod]; simp [ha0]

private theorem dig_toNat (n : Nat) : (dig n).toNat = 48 + n % 10 := by
  unfold dig
  change (BitVec.ofNat 8 (48 + n % 10)).toNat = 48 + n % 10
  rw [BitVec.toNat_ofNat]
  omega

private theorem dig_props (n : Nat) :
    isAsciiDigit (dig n) = true ∧
    (dig n).toNat < 128 ∧
    odinIsAsciiSpace (dig n) = false ∧
    (dig n - (48 : U8)).toNat = n % 10 ∧
    odinDigitVal (dig n) = n % 10 ∧
    dig n ≠ (43 : U8) ∧ dig n ≠ (45 : U8) ∧ dig n ≠ (46 : U8) ∧ dig n ≠ (58 : U8) ∧ dig n ≠ (95 : U8) := by
  have ht := dig_toNat n
  have hge : (dig n) >= (48 : U8) := by
    rw [ge_iff_le, UInt8.le_iff_toNat_le, ht]; change 48 ≤ 48 + n % 10; omega
  have hle : (dig n) <= (57 : U8) := by
    rw [UInt8.le_iff_toNat_le, ht]; change 48 + n % 10 ≤ 57; omega
  have hsub : (dig n - (48 : U8)).toNat = n % 10 := by
    rw [UInt8.toNat_sub_of_le (a := dig n) (b := (48 : U8)) (by rw [UInt8.le_iff_toNat_le, ht]; change 48 ≤ 48 + n % 10; omega), ht]
    change 48 + n % 10 - 48 = n % 10; omega
  refine ⟨?_, by omega, ?_, hsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold isAsciiDigit; simp [hge, hle]
  · unfold odinIsAsciiSpace
    have hne : ∀ k : U8, k.toNat < 48 → (dig n == k) = false := fun k hk => by
      rw [beq_eq_false_iff_ne]; intro hc; have := congrArg UInt8.toNat hc; omega
    simp [hne 9 (by decide), hne 10 (by decide), hne 11 (by decide), hne 12 (by decide), hne 13 (by decide), hne 32 (by decide)]
  · unfold odinDigitVal; simp [hge, hle, hsub]
  · intro hc; have := congrArg UInt8.toNat hc; rw [ht] at this; change 48 + n % 10 = 43 at this; omega
  · intro hc; have := congrArg UInt8.toNat hc; rw [ht] at this; change 48 + n % 10 = 45 at this; omega
  · intro hc; have := congrArg UInt8.toNat hc; rw [ht] at this; change 48 + n % 10 = 46 at this; omega
  · intro hc; have := congrArg UInt8.toNat hc; rw [ht] at this; change 48 + n % 10 = 58 at this; omega
  · intro hc; have := congrArg UInt8.toNat hc; rw [ht] at this; change 48 + n % 10 = 95 at this; omega

private theorem odinFormatI64ZeroPad_2 (n : Nat) (hn : n < 100) :
    odinFormatI64ZeroPad 2 (Int64.ofInt (n : Int)) = (fmt2Nat n).toArray := by
  unfold odinFormatI64ZeroPad fmt2Nat
  have hti : (Int64.ofInt (n : Int)).toInt = (n : Int) :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  rw [hti]
  have hnneg : ¬((n : Int) < 0) := by omega
  have hna : (n : Int).natAbs = n := rfl
  simp only [hnneg, ↓reduceIte, hna]
  by_cases h10 : n < 10
  · have hq0 : (n / 10 == 0) = true := by simp [Nat.div_eq_of_lt h10]
    have hd0 : dig (n / 10) = (48 : U8) := by
      rw [Nat.div_eq_of_lt h10]; rfl
    unfold odinFormatNatDigits
    simp only [hq0, ↓reduceIte]
    rw [hd0]; rfl
  · have hqne : (n / 10 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hq10 : (n / 10 / 10 == 0) = true := by simp [show n / 10 / 10 = 0 by omega]
    unfold odinFormatNatDigits
    simp only [hqne, Bool.false_eq_true, ↓reduceIte]
    unfold odinFormatNatDigits
    simp only [hq10, ↓reduceIte]
    rfl

private theorem odinFormatNatDigits_stop (n : Nat) (acc : List U8) (k : Nat) (h : n / 10 = 0) :
    odinFormatNatDigits n acc (k + 1) = dig n :: acc := by
  unfold odinFormatNatDigits; simp [h, dig]

private theorem odinFormatNatDigits_step (n : Nat) (acc : List U8) (k : Nat) (h : n / 10 ≠ 0) :
    odinFormatNatDigits n acc (k + 1) = odinFormatNatDigits (n / 10) (dig n :: acc) k := by
  conv => lhs; unfold odinFormatNatDigits
  simp [h, dig]

private theorem odinFormatI64ZeroPad_4 (n : Nat) (hn : n < 10000) :
    odinFormatI64ZeroPad 4 (Int64.ofInt (n : Int)) = (fmt4Nat n).toArray := by
  unfold odinFormatI64ZeroPad fmt4Nat
  have hti : (Int64.ofInt (n : Int)).toInt = (n : Int) :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  rw [hti]
  have hnneg : ¬((n : Int) < 0) := by omega
  have hna : (n : Int).natAbs = n := rfl
  simp only [hnneg, ↓reduceIte, hna]
  have hd0 : dig 0 = (48 : U8) := rfl
  by_cases h10 : n < 10
  · rw [odinFormatNatDigits_stop n [] 19 (by omega)]
    have h1 : n / 10 = 0 := by omega
    have h2 : n / 100 = 0 := by omega
    have h3 : n / 1000 = 0 := by omega
    simp [h1, h2, h3, hd0]
  · by_cases h100 : n < 100
    · rw [odinFormatNatDigits_step n [] 19 (by omega),
          odinFormatNatDigits_stop (n / 10) [dig n] 18 (by omega)]
      have h2 : n / 100 = 0 := by omega
      have h3 : n / 1000 = 0 := by omega
      simp [h2, h3, hd0]
    · by_cases h1000 : n < 1000
      · rw [odinFormatNatDigits_step n [] 19 (by omega),
            odinFormatNatDigits_step (n / 10) [dig n] 18 (by omega),
            odinFormatNatDigits_stop (n / 10 / 10) [dig (n / 10), dig n] 17 (by omega)]
        have hdiv : n / 10 / 10 = n / 100 := by omega
        have h3 : n / 1000 = 0 := by omega
        simp [hdiv, h3, hd0]
      · rw [odinFormatNatDigits_step n [] 19 (by omega),
            odinFormatNatDigits_step (n / 10) [dig n] 18 (by omega),
            odinFormatNatDigits_step (n / 10 / 10) [dig (n / 10), dig n] 17 (by omega),
            odinFormatNatDigits_stop (n / 10 / 10 / 10) [dig (n / 10 / 10), dig (n / 10), dig n] 16 (by omega)]
        have hdiv2 : n / 10 / 10 = n / 100 := by omega
        have hdiv3 : n / 100 / 10 = n / 1000 := by omega
        simp [hdiv2, hdiv3]

private theorem odinFormatCharU8_ascii (b : U8) (hb : b.toNat < 128) :
    odinFormatCharU8 b = #[b] := by
  unfold odinFormatCharU8
  have hlt : b < (128 : U8) := by rw [UInt8.lt_iff_toNat_lt]; exact hb
  simp [hlt]

private theorem odinStringJoinLoop_step (a : Array OdinString) (i : Nat) (hi : i < a.size) (acc : OdinString) :
    odinStringJoinLoop a #[] i acc = odinStringJoinLoop a #[] (i + 1) (acc ++ a[i]) := by
  rw [odinStringJoinLoop]; simp only [hi, ↓reduceDIte, Array.append_empty]

private theorem odinStringJoinLoop_done (a : Array OdinString) (i : Nat) (h : ¬(i < a.size)) (acc : OdinString) :
    odinStringJoinLoop a #[] i acc = acc := by
  rw [odinStringJoinLoop]; simp only [h, ↓reduceDIte]

private theorem odinStringJoinLoop_toArray (ls : List (List U8)) :
    ∀ (rem : Nat) (i : Nat) (acc : List U8), ls.length - i = rem → i ≤ ls.length →
      odinStringJoinLoop (ls.map List.toArray).toArray #[] i acc.toArray =
      (acc ++ (ls.drop i).flatten).toArray
  | 0, i, acc, hrem, hi => by
    have hge : ¬(i < (ls.map List.toArray).toArray.size) := by
      simp only [List.size_toArray, List.length_map]; omega
    rw [odinStringJoinLoop_done _ _ hge]
    have hdrop : ls.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdrop]; simp
  | rem + 1, i, acc, hrem, hi => by
    have hlt_len : i < ls.length := by omega
    have hlt_sz : i < (ls.map List.toArray).toArray.size := by
      simp only [List.size_toArray, List.length_map]; exact hlt_len
    rw [odinStringJoinLoop_step _ i hlt_sz]
    have hget : (ls.map List.toArray).toArray[i]'hlt_sz = (ls[i]'hlt_len).toArray := by
      simp
    rw [hget]
    have happ : acc.toArray ++ (ls[i]'hlt_len).toArray = (acc ++ ls[i]'hlt_len).toArray := by
      apply Array.toList_inj.mp; simp
    rw [happ]
    have ih := odinStringJoinLoop_toArray ls rem (i + 1) (acc ++ ls[i]'hlt_len) (by omega) (by omega)
    rw [ih]
    have hdrop : ls.drop i = (ls[i]'hlt_len) :: ls.drop (i + 1) := List.drop_eq_getElem_cons hlt_len
    rw [hdrop, List.flatten_cons, List.append_assoc]

private theorem odinStringConcatenate_map_toArray (l0 : List U8) (rest : List (List U8))
    (hsz_arr : ((rest.length + 1 : Nat) : Int) ≤ i64MaxInt)
    (hsz : ((l0 ++ rest.flatten).length : Int) ≤ i64MaxInt) :
    odinStringConcatenate ((l0 :: rest).map List.toArray).toArray =
      .ok (l0 ++ rest.flatten).toArray := by
  let arr : OdinSlice OdinString := ((l0 :: rest).map List.toArray).toArray
  have ha_sz : arr.size = rest.length + 1 := by simp [arr]
  have hsz0 : (#[] : OdinString).size = 0 := rfl
  have hcond1 : (((arr.size : Int) > i64MaxInt) || (((#[] : OdinString).size : Int) > i64MaxInt)) = false := by
    rw [ha_sz, hsz0]; unfold i64MaxInt at hsz_arr ⊢
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hne0 : arr.size ≠ 0 := by rw [ha_sz]; omega
  have hloop : odinStringJoinLoop arr #[] 1 l0.toArray = (l0 ++ rest.flatten).toArray := by
    have h := odinStringJoinLoop_toArray (l0 :: rest) rest.length 1 l0 (by simp) (by simp)
    simpa [arr] using h
  unfold odinStringConcatenate odinStringJoin
  change (if (decide ((arr.size : Int) > i64MaxInt) || decide (((#[] : OdinString).size : Int) > i64MaxInt)) = true then _
          else if h : arr.size = 0 then _
          else let res := odinStringJoinLoop arr #[] 1 (arr[0]'(by omega));
               if (res.size : Int) > i64MaxInt then _ else Result.ok res) = _
  simp only [hcond1, Bool.false_eq_true, ↓reduceIte, hne0, ↓reduceDIte]
  have ha0 : arr[0]'(by omega) = l0.toArray := rfl
  rw [ha0, hloop]
  have hres_ok : ¬(((l0 ++ rest.flatten).toArray.size : Int) > i64MaxInt) := by
    simp only [List.size_toArray]; omega
  rw [if_neg hres_ok]

private theorem odinStringTrimSpace_of_ascii_nonspace (s : OdinString) (hpos : 0 < s.size)
    (h0_lt : (s[0]'hpos).toNat < 128) (h0_ns : odinIsAsciiSpace (s[0]'hpos) = false)
    (hlast_lt : (s[s.size - 1]'(by omega)).toNat < 128)
    (hlast_ns : odinIsAsciiSpace (s[s.size - 1]'(by omega)) = false) :
    odinStringTrimSpace s = s := by
  have hsp2_fst : ∀ b0 b1 : U8, b0.toNat < 128 → odinIsSpace2 b0 b1 = false := by
    intro b0 b1 hb0; unfold odinIsSpace2
    have hne : (b0 == (0xC2 : U8)) = false := beq_eq_false_iff_ne.mpr (fun hc => by
      have := congrArg UInt8.toNat hc; change b0.toNat = 194 at this; omega)
    simp [hne]
  have hsp2_snd : ∀ b0 b1 : U8, b1.toNat < 128 → odinIsSpace2 b0 b1 = false := by
    intro b0 b1 hb1; unfold odinIsSpace2
    have h1 : (b1 == (0x85 : U8)) = false := beq_eq_false_iff_ne.mpr (fun hc => by
      have := congrArg UInt8.toNat hc; change b1.toNat = 133 at this; omega)
    have h2 : (b1 == (0xA0 : U8)) = false := beq_eq_false_iff_ne.mpr (fun hc => by
      have := congrArg UInt8.toNat hc; change b1.toNat = 160 at this; omega)
    simp [h1, h2]
  have hsp3_fst : ∀ b0 b1 b2 : U8, b0.toNat < 128 → odinIsSpace3 b0 b1 b2 = false := by
    intro b0 b1 b2 hb0; unfold odinIsSpace3
    have h1 : (b0 == (0xE1 : U8)) = false := beq_eq_false_iff_ne.mpr (fun hc => by
      have := congrArg UInt8.toNat hc; change b0.toNat = 225 at this; omega)
    have h2 : (b0 == (0xE2 : U8)) = false := beq_eq_false_iff_ne.mpr (fun hc => by
      have := congrArg UInt8.toNat hc; change b0.toNat = 226 at this; omega)
    have h3 : (b0 == (0xE3 : U8)) = false := beq_eq_false_iff_ne.mpr (fun hc => by
      have := congrArg UInt8.toNat hc; change b0.toNat = 227 at this; omega)
    simp [h1, h2, h3]
  have hsp3_thd : ∀ b0 b1 b2 : U8, b2.toNat < 128 → odinIsSpace3 b0 b1 b2 = false := by
    intro b0 b1 b2 hb2; unfold odinIsSpace3
    have h1 : (b2 == (0x80 : U8)) = false := beq_eq_false_iff_ne.mpr (fun hc => by
      have := congrArg UInt8.toNat hc; change b2.toNat = 128 at this; omega)
    have h2 : ¬(b2 >= (0x80 : U8)) := by
      rw [ge_iff_le, UInt8.le_iff_toNat_le]; change ¬(128 ≤ b2.toNat); omega
    have h3 : (b2 == (0xA8 : U8)) = false := beq_eq_false_iff_ne.mpr (fun hc => by
      have := congrArg UInt8.toNat hc; change b2.toNat = 168 at this; omega)
    have h4 : (b2 == (0xA9 : U8)) = false := beq_eq_false_iff_ne.mpr (fun hc => by
      have := congrArg UInt8.toNat hc; change b2.toNat = 169 at this; omega)
    have h5 : (b2 == (0xAF : U8)) = false := beq_eq_false_iff_ne.mpr (fun hc => by
      have := congrArg UInt8.toNat hc; change b2.toNat = 175 at this; omega)
    have h6 : (b2 == (0x9F : U8)) = false := beq_eq_false_iff_ne.mpr (fun hc => by
      have := congrArg UInt8.toNat hc; change b2.toNat = 159 at this; omega)
    simp [h1, h2, h3, h4, h5, h6]
  have hlo : odinTrimLeftSpaceAux s 0 s.size = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, s.size = m + 1 := ⟨s.size - 1, by omega⟩
    rw [hm]; unfold odinTrimLeftSpaceAux
    have h0' : 0 < s.size := hpos
    simp only [h0', ↓reduceDIte, h0_ns, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : 1 < s.size
    · simp only [h1, ↓reduceDIte, hsp2_fst _ _ h0_lt, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : 2 < s.size
      · simp only [h2, ↓reduceDIte, hsp3_fst _ _ _ h0_lt, Bool.false_eq_true, ↓reduceIte]
      · simp [h2]
    · simp [h1]
  have hhi : odinTrimRightSpaceAux s 0 s.size s.size = s.size := by
    obtain ⟨m, hm⟩ : ∃ m, s.size = m + 1 := ⟨s.size - 1, by omega⟩
    conv => lhs; rw [hm]
    unfold odinTrimRightSpaceAux
    have hcond : 0 < m + 1 ∧ m + 1 ≤ s.size := by omega
    simp only [hcond, and_self, ↓reduceDIte]
    have heq_idx : s[m + 1 - 1]'(by omega) = s[s.size - 1]'(by omega) := by congr 1; omega
    rw [heq_idx]
    simp only [hlast_ns, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : 0 + 2 ≤ m + 1
    · simp only [h1, ↓reduceDIte, hsp2_snd _ _ hlast_lt, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : 0 + 3 ≤ m + 1
      · simp only [h2, ↓reduceDIte, hsp3_thd _ _ _ hlast_lt, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [h2, ↓reduceDIte]; omega
    · simp only [h1, ↓reduceDIte]; omega
  unfold odinStringTrimSpace
  dsimp only
  rw [hlo, Nat.sub_zero, hhi]
  exact Array.extract_eq_self_of_le (Nat.le_refl _)

private theorem parse_int_2digits (n : Nat) (hn : n < 100) :
    odinStrconvParseIntMaybePrefixed #[dig (n / 10), dig n] = .ok (Int64.ofInt (n : Int), true) := by
  unfold odinStrconvParseIntMaybePrefixed
  have h1 := dig_props (n / 10)
  have h2 := dig_props n
  have hne45 : (dig (n / 10) == (45 : U8)) = false := beq_eq_false_iff_ne.mpr h1.2.2.2.2.2.2.1
  have hne43 : (dig (n / 10) == (43 : U8)) = false := beq_eq_false_iff_ne.mpr h1.2.2.2.2.2.1
  have hne95_1 : (dig (n / 10) == (95 : U8)) = false := beq_eq_false_iff_ne.mpr h1.2.2.2.2.2.2.2.2.2
  have hne95_2 : (dig n == (95 : U8)) = false := beq_eq_false_iff_ne.mpr h2.2.2.2.2.2.2.2.2.2
  have hv1 : ((odinDigitVal (dig (n / 10)) : Int)) = ((n / 10 : Nat) : Int) := by
    rw [h1.2.2.2.2.1]; omega
  have hv2 : ((odinDigitVal (dig n) : Int)) = ((n % 10 : Nat) : Int) := by
    rw [h2.2.2.2.2.1]
  let arr : OdinString := #[dig (n / 10), dig n]
  have hsz2 : arr.size = 2 := by simp [arr]
  have h1_lt : 1 < arr.size := by omega
  have h0_lt : 0 < arr.size := by omega
  have ha0 : arr[0]'h0_lt = dig (n / 10) := rfl
  have ha1 : arr[1]'h1_lt = dig n := rfl
  have hsz_ne0 : (arr.size == 0) = false := by rw [hsz2]; decide
  have hnot2 : ¬(0 + 2 < arr.size) := by omega
  change odinStrconvParseIntMaybePrefixed arr = _
  unfold odinStrconvParseIntMaybePrefixed
  simp only [hsz_ne0, Bool.false_eq_true, ↓reduceIte, h1_lt, ↓reduceDIte, ha0, hne45, hne43, hnot2, Nat.sub_zero]
  rw [hsz2]
  unfold odinParseIntLoop
  simp only [h0_lt, ↓reduceDIte, ha0, hne95_1, Bool.false_eq_true, ↓reduceIte]
  have hlt1 : ¬(((odinDigitVal (dig (n / 10)) : Int)) ≥ 10) := by rw [hv1]; omega
  have hok1a : ¬((0 * 10 + ((odinDigitVal (dig (n / 10)) : Int))) < i64MinInt) := by
    rw [hv1]; unfold i64MinInt; omega
  have hok1b : ¬((0 * 10 + ((odinDigitVal (dig (n / 10)) : Int))) > i64MaxInt) := by
    rw [hv1]; unfold i64MaxInt; omega
  simp only [hlt1, hok1a, hok1b, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  unfold odinParseIntLoop
  simp only [h1_lt, ↓reduceDIte, ha1, hne95_2, Bool.false_eq_true, ↓reduceIte]
  have hlt2 : ¬(((odinDigitVal (dig n) : Int)) ≥ 10) := by rw [hv2]; omega
  have hval : (0 * 10 + ((odinDigitVal (dig (n / 10)) : Int))) * 10 + ((odinDigitVal (dig n) : Int)) = (n : Int) := by
    rw [hv1, hv2]; omega
  rw [hval]
  have hok2a : ¬((n : Int) < i64MinInt) := by unfold i64MinInt; omega
  have hok2b : ¬((n : Int) > i64MaxInt) := by unfold i64MaxInt; omega
  simp only [hlt2, hok2a, hok2b, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  unfold odinParseIntLoop
  simp [hsz2]

private theorem parse_fixed_offset_canonical (sign : U8) (oh om : Nat)
    (hsign : sign = (43 : U8) ∨ sign = (45 : U8))
    (hoh : oh ≤ 14) (hom : om ≤ 59) (h14 : oh = 14 → om = 0) :
    parse_fixed_offset #[sign, dig (oh / 10), dig oh, (58 : U8), dig (om / 10), dig om] =
      .ok (Int32.ofInt (if sign == (45 : U8) then -((oh * 3600 + om * 60 : Nat) : Int)
                        else ((oh * 3600 + om * 60 : Nat) : Int)), true) := by
  let raw : OdinString := #[sign, dig (oh / 10), dig oh, (58 : U8), dig (om / 10), dig om]
  have h_d0 := dig_props (oh / 10)
  have h_d1 := dig_props oh
  have h_d2 := dig_props (om / 10)
  have h_d3 := dig_props om
  have hsign_lt : sign.toNat < 128 := by rcases hsign with rfl | rfl <;> decide
  have hsign_ns : odinIsAsciiSpace sign = false := by rcases hsign with rfl | rfl <;> decide
  have htrim : odinStringTrimSpace raw = raw := by
    apply odinStringTrimSpace_of_ascii_nonspace raw (by simp [raw])
    · exact hsign_lt
    · exact hsign_ns
    · exact h_d3.2.1
    · exact h_d3.2.2.1
  have hraw_ascii : raw.any (fun b => b >= (128 : U8)) = false := by
    simp only [Array.any_eq_false]
    intro i hi
    have hi6 : i < 6 := hi
    have hlt_b : (raw[i]'hi).toNat < 128 := by
      match i, hi6 with
      | 0, _ => exact hsign_lt
      | 1, _ => exact h_d0.2.1
      | 2, _ => exact h_d1.2.1
      | 3, _ => change (58 : U8).toNat < 128; decide
      | 4, _ => exact h_d2.2.1
      | 5, _ => exact h_d3.2.1
    simp only [ge_iff_le, UInt8.le_iff_toNat_le]
    have h128 : (128 : U8).toNat = 128 := rfl
    rw [h128, decide_eq_false (Nat.not_le_of_lt hlt_b)]; decide
  have heqf_size : ∀ pat : OdinString, pat.size ≠ 6 → pat.any (fun b => b >= (128 : U8)) = false →
      odinStringEqualFold raw pat = .ok false := by
    intro pat hsz hpa
    unfold odinStringEqualFold
    simp only [hraw_ascii, hpa, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hne : (raw.size != pat.size) = true := by
      simp only [bne_iff_ne]; change (6 : Nat) ≠ pat.size; omega
    simp [hne]
  have hsub03 : sliceSub raw (0 : I64) (3 : I64) = .ok #[sign, dig (oh / 10), dig oh] := by
    unfold sliceSub; simp [raw]
  have hsub03_ascii : (#[sign, dig (oh / 10), dig oh] : OdinString).any (fun b => b >= (128 : U8)) = false := by
    simp only [Array.any_eq_false]
    intro i hi
    have hi3 : i < 3 := hi
    have hlt_b : (#[sign, dig (oh / 10), dig oh][i]'hi).toNat < 128 := by
      match i, hi3 with
      | 0, _ => exact hsign_lt
      | 1, _ => exact h_d0.2.1
      | 2, _ => exact h_d1.2.1
    simp only [ge_iff_le, UInt8.le_iff_toNat_le]
    have h128 : (128 : U8).toNat = 128 := rfl
    rw [h128, decide_eq_false (Nat.not_le_of_lt hlt_b)]; decide
  have hne_utc : odinStringEqualFold #[sign, dig (oh / 10), dig oh] #[(85 : U8), (84 : U8), (67 : U8)] = .ok false := by
    unfold odinStringEqualFold
    have hp : (#[(85 : U8), (84 : U8), (67 : U8)] : OdinString).any (fun b => b >= (128 : U8)) = false := by decide +kernel
    simp only [hsub03_ascii, hp, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    unfold odinAsciiEqualFoldAux
    have hne0 : (odinAsciiToLower sign == odinAsciiToLower (85 : U8)) = false := by
      rcases hsign with rfl | rfl <;> decide
    simp [hne0]
  have hne_gmt : odinStringEqualFold #[sign, dig (oh / 10), dig oh] #[(71 : U8), (77 : U8), (84 : U8)] = .ok false := by
    unfold odinStringEqualFold
    have hp : (#[(71 : U8), (77 : U8), (84 : U8)] : OdinString).any (fun b => b >= (128 : U8)) = false := by decide +kernel
    simp only [hsub03_ascii, hp, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    unfold odinAsciiEqualFoldAux
    have hne0 : (odinAsciiToLower sign == odinAsciiToLower (71 : U8)) = false := by
      rcases hsign with rfl | rfl <;> decide
    simp [hne0]
  let body : OdinString := #[dig (oh / 10), dig oh, (58 : U8), dig (om / 10), dig om]
  have hsub16 : sliceSub raw (1 : I64) (6 : I64) = .ok body := by
    unfold sliceSub; simp [raw, body]
  have hidx_colon : odinStringIndexByte body (58 : U8) = .ok (2 : I64) := by
    unfold odinStringIndexByte
    have hsz : ¬((body.size : Int) > i64MaxInt) := by unfold i64MaxInt; simp [body]
    simp only [hsz, ↓reduceIte]
    have hne0 : (dig (oh / 10) == (58 : U8)) = false := beq_eq_false_iff_ne.mpr h_d0.2.2.2.2.2.2.2.2.1
    have hne1 : (dig oh == (58 : U8)) = false := beq_eq_false_iff_ne.mpr h_d1.2.2.2.2.2.2.2.2.1
    rw [odinStringIndexByteAux]; simp only [show (0 : Nat) < body.size by simp [body], ↓reduceDIte]
    change Result.ok (if (dig (oh / 10) == (58 : U8)) = true then _ else odinStringIndexByteAux body (58 : U8) 1) = _
    rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [odinStringIndexByteAux]; simp only [show (1 : Nat) < body.size by simp [body], ↓reduceDIte]
    change Result.ok (if (dig oh == (58 : U8)) = true then _ else odinStringIndexByteAux body (58 : U8) 2) = _
    rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [odinStringIndexByteAux]; simp [body]
  have hsub_h : sliceSub body (0 : I64) (2 : I64) = .ok #[dig (oh / 10), dig oh] := by
    unfold sliceSub; simp [body]
  have hsub_m : sliceSub body (3 : I64) (5 : I64) = .ok #[dig (om / 10), dig om] := by
    unfold sliceSub; simp [body]
  have hph := parse_int_2digits oh (by omega)
  have hpm := parse_int_2digits om (by omega)
  have hlen_raw : sliceLen raw = .ok (6 : I64) := by unfold sliceLen; simp [raw, i64MaxInt]
  have hlen_body : sliceLen body = .ok (5 : I64) := by unfold sliceLen; simp [body, i64MaxInt]
  have hget0 : sliceGet raw (0 : I64) = .ok sign := by unfold sliceGet; simp [raw]
  unfold parse_fixed_offset
  rw [show odinStringTrimSpace #[sign, dig (oh / 10), dig oh, (58 : U8), dig (om / 10), dig om] = raw from htrim]
  simp only [hlen_raw, result_bind_ok, result_pure_eq,
    heqf_size #[(85 : U8), (84 : U8), (67 : U8)] (by decide) (by decide +kernel),
    heqf_size #[(71 : U8), (77 : U8), (84 : U8)] (by decide) (by decide +kernel),
    heqf_size #[(90 : U8)] (by decide) (by decide +kernel),
    heqf_size #[(69 : U8), (116 : U8), (99 : U8), (47 : U8), (85 : U8), (84 : U8), (67 : U8)] (by decide) (by decide +kernel),
    heqf_size #[(69 : U8), (116 : U8), (99 : U8), (47 : U8), (71 : U8), (77 : U8), (84 : U8)] (by decide) (by decide +kernel),
    hsub03, hne_utc, hne_gmt, hget0, hsub16, hidx_colon, hsub_h, hph, hlen_body, hsub_m, hpm]
  have hsign_ok : (if (sign != (43 : U8)) = true then Result.ok (sign != (45 : U8)) else Result.ok false) = Result.ok false := by
    rcases hsign with rfl | rfl <;> decide
  have hoh_i : (Int64.ofInt (oh : Int)).toInt = (oh : Int) :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hom_i : (Int64.ofInt (om : Int)).toInt = (om : Int) :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hrange_ok :
      (((((Int64.ofInt (oh : Int) < (0 : I64)) || (Int64.ofInt (oh : Int) > (14 : I64))) ||
         (Int64.ofInt (om : Int) < (0 : I64))) || (Int64.ofInt (om : Int) > (59 : I64))) ||
       ((Int64.ofInt (oh : Int) == (14 : I64)) && (Int64.ofInt (om : Int) > (0 : I64)))) = false := by
    have h1 : ¬(Int64.ofInt (oh : Int) < (0 : I64)) := by rw [Int64.lt_iff_toInt_lt, hoh_i]; change ¬((oh : Int) < 0); omega
    have h2 : ¬(Int64.ofInt (oh : Int) > (14 : I64)) := by rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hoh_i]; change ¬(14 < (oh : Int)); omega
    have h3 : ¬(Int64.ofInt (om : Int) < (0 : I64)) := by rw [Int64.lt_iff_toInt_lt, hom_i]; change ¬((om : Int) < 0); omega
    have h4 : ¬(Int64.ofInt (om : Int) > (59 : I64)) := by rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hom_i]; change ¬(59 < (om : Int)); omega
    have h5 : ((Int64.ofInt (oh : Int) == (14 : I64)) && decide (Int64.ofInt (om : Int) > (0 : I64))) = false := by
      by_cases h14' : oh = 14
      · have hm0 := h14 h14'
        have : ¬(Int64.ofInt (om : Int) > (0 : I64)) := by
          rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hom_i]; change ¬(0 < (om : Int)); omega
        simp [this]
      · have : (Int64.ofInt (oh : Int) == (14 : I64)) = false := beq_eq_false_iff_ne.mpr (fun hc => by
          have := congrArg Int64.toInt hc; rw [hoh_i] at this; change (oh : Int) = 14 at this; omega)
        simp [this]
    simp [h1, h2, h3, h4, h5]
  have h2_ge0 : ((2 : I64) >= (0 : I64)) = true := by decide
  have h5_sub : ((5 : I64) - (2 : I64) - (1 : I64) != (2 : I64)) = false := by decide
  have h6_gt3 : ((6 : I64) > (3 : I64)) = true := by decide
  have h6_lt2 : ((6 : I64) < (2 : I64)) = false := by decide
  have h6_ne0 : ((6 : I64) == (0 : I64)) = false := by decide
  have h2_ne0 : ((2 : I64) == (0 : I64)) = false := by decide
  have h2_add1 : (2 : I64) + (1 : I64) = (3 : I64) := rfl
  simp only [h6_ne0, h6_gt3, h6_lt2, h2_ge0, h2_ne0, h2_add1, h5_sub, hsign_ok, hsub_m, hpm, hrange_ok,
    Bool.false_eq_true, Bool.not_true, Bool.false_or, Bool.or_false, ↓reduceIte, result_pure_eq, result_bind_ok]
  apply congrArg Result.ok
  refine Prod.ext ?_ rfl
  have hval_i64 : Int64.ofInt (oh : Int) * (3600 : I64) + Int64.ofInt (om : Int) * (60 : I64) =
      Int64.ofInt ((oh * 3600 + om * 60 : Nat) : Int) := by
    change Int64.ofInt (oh : Int) * Int64.ofInt 3600 + Int64.ofInt (om : Int) * Int64.ofInt 60 = _
    rw [int64_mul_ofInt, int64_mul_ofInt, int64_add_ofInt]; congr 1
  rw [hval_i64]
  have hval_i32 : i64ToI32 (Int64.ofInt ((oh * 3600 + om * 60 : Nat) : Int)) =
      Int32.ofInt ((oh * 3600 + om * 60 : Nat) : Int) := by
    apply Int32.toInt_inj.mp
    unfold i64ToI32
    rw [Int64.toInt_toInt32,
        int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega),
        int32_toInt_ofInt_bounds (by omega) (by omega)]
    have h := int32_toInt_ofInt_bounds (x := ((oh * 3600 + om * 60 : Nat) : Int)) (by omega) (by omega)
    rw [Int32.toInt_ofInt] at h; exact h
  rw [hval_i32]
  rcases hsign with rfl | rfl
  · simp only [show ((43 : U8) == (45 : U8)) = false by decide, Bool.false_eq_true, ↓reduceIte]
    apply Int32.toInt_inj.mp
    change ((1 : I32) * Int32.ofInt _).toInt = _
    rw [Int32.toInt_mul, show (1 : I32).toInt = 1 by rfl,
        int32_toInt_ofInt_bounds (by omega) (by omega)]
    have h := int32_toInt_ofInt_bounds (x := 1 * ((oh * 3600 + om * 60 : Nat) : Int)) (by omega) (by omega)
    rw [Int32.toInt_ofInt] at h; rw [h]; omega
  · simp only [beq_self_eq_true, ↓reduceIte]
    apply Int32.toInt_inj.mp
    change ((-1 : I32) * Int32.ofInt _).toInt = _
    rw [Int32.toInt_mul, show (-1 : I32).toInt = -1 by rfl,
        int32_toInt_ofInt_bounds (by omega) (by omega),
        int32_toInt_ofInt_bounds (by omega) (by omega)]
    have h := int32_toInt_ofInt_bounds (x := -1 * ((oh * 3600 + om * 60 : Nat) : Int)) (by omega) (by omega)
    rw [Int32.toInt_ofInt] at h; rw [h]; omega

private theorem parse_fixed_offset_tail_bound (sign : I32) (hh mm : I64) (off : I32)
    (hsign : sign = (-1 : I32) ∨ sign = (1 : I32))
    (h : (if (((((hh < (0 : I64)) || (hh > (14 : I64))) || (mm < (0 : I64))) || (mm > (59 : I64))) ||
              (((hh == (14 : I64)) && (mm > (0 : I64))))) = true then
            (pure ((0 : I32), false) : Result (I32 × OdinBool))
          else pure ((sign * (i64ToI32 (((hh * (3600 : I64)) + (mm * (60 : I64)))))), true)) = .ok (off, true)) :
    -50400 ≤ off.toInt ∧ off.toInt ≤ 50400 := by
  by_cases hbad : (((((hh < (0 : I64)) || (hh > (14 : I64))) || (mm < (0 : I64))) || (mm > (59 : I64))) ||
                    (((hh == (14 : I64)) && (mm > (0 : I64))))) = true
  · simp [hbad, result_pure_eq] at h
  · simp only [hbad, ↓reduceIte, result_pure_eq] at h
    have hoff := (Prod.mk.inj (Result.ok.inj h)).1
    have hbf : (((((hh < (0 : I64)) || (hh > (14 : I64))) || (mm < (0 : I64))) || (mm > (59 : I64))) ||
                (((hh == (14 : I64)) && (mm > (0 : I64))))) = false := Bool.eq_false_iff.mpr hbad
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hbf
    rcases hbf with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    rw [Int64.lt_iff_toInt_lt] at h1 h3
    rw [gt_iff_lt, Int64.lt_iff_toInt_lt] at h2 h4
    have hhh : 0 ≤ hh.toInt ∧ hh.toInt ≤ 14 := ⟨by change ¬(hh.toInt < 0) at h1; omega, by change ¬(14 < hh.toInt) at h2; omega⟩
    have hmm : 0 ≤ mm.toInt ∧ mm.toInt ≤ 59 := ⟨by change ¬(mm.toInt < 0) at h3; omega, by change ¬(59 < mm.toInt) at h4; omega⟩
    have h14 : hh.toInt = 14 → mm.toInt = 0 := by
      intro heq
      rcases h5 with hne | hng
      · exfalso; apply hne; exact int64_eq_of_toInt_eq heq
      · rw [gt_iff_lt, Int64.lt_iff_toInt_lt] at hng; change ¬(0 < mm.toInt) at hng; omega
    have hsum_b : 0 ≤ hh.toInt * 3600 + mm.toInt * 60 ∧ hh.toInt * 3600 + mm.toInt * 60 ≤ 50400 := by
      by_cases h14' : hh.toInt = 14
      · have := h14 h14'; omega
      · omega
    have hval_eq : (hh * (3600 : I64) + mm * (60 : I64)).toInt = hh.toInt * 3600 + mm.toInt * 60 := by
      conv => lhs; rw [← int64_ofInt_toInt_eq hh, ← int64_ofInt_toInt_eq mm]
      change (Int64.ofInt hh.toInt * Int64.ofInt 3600 + Int64.ofInt mm.toInt * Int64.ofInt 60).toInt = _
      rw [int64_mul_ofInt, int64_mul_ofInt, int64_add_ofInt]
      exact int64_toInt_ofInt_bounds (x := hh.toInt * 3600 + mm.toInt * 60) (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    have hi32_eq : (i64ToI32 (hh * (3600 : I64) + mm * (60 : I64))).toInt = hh.toInt * 3600 + mm.toInt * 60 := by
      unfold i64ToI32
      rw [Int64.toInt_toInt32, hval_eq]
      have h := int32_toInt_ofInt_bounds (x := hh.toInt * 3600 + mm.toInt * 60) (by omega) (by omega)
      rw [Int32.toInt_ofInt] at h; exact h
    rw [← hoff, Int32.toInt_mul, hi32_eq]
    rcases hsign with rfl | rfl
    · have h := int32_toInt_ofInt_bounds (x := (-1 : I32).toInt * (hh.toInt * 3600 + mm.toInt * 60))
        (by change -2147483648 ≤ -1 * _; omega) (by change -1 * _ ≤ 2147483647; omega)
      rw [Int32.toInt_ofInt] at h; rw [h]; change -50400 ≤ -1 * _ ∧ -1 * _ ≤ 50400; omega
    · have h := int32_toInt_ofInt_bounds (x := (1 : I32).toInt * (hh.toInt * 3600 + mm.toInt * 60))
        (by change -2147483648 ≤ 1 * _; omega) (by change 1 * _ ≤ 2147483647; omega)
      rw [Int32.toInt_ofInt] at h; rw [h]; change -50400 ≤ 1 * _ ∧ 1 * _ ≤ 50400; omega

private theorem parse_fixed_offset_range_bound (raw : OdinString) (off : I32)
    (h : parse_fixed_offset raw = .ok (off, true)) :
    -50400 ≤ off.toInt ∧ off.toInt ≤ 50400 := by
  unfold parse_fixed_offset at h
  dsimp only at h
  generalize hs : odinStringTrimSpace raw = s at h
  cases hl0 : sliceLen s with
  | ub e => simp [hl0] at h
  | ok l0 =>
    simp only [hl0, result_bind_ok] at h
    by_cases h0 : (l0 == (0 : I64)) = true
    · simp [h0, result_pure_eq] at h
    · simp only [h0, ↓reduceIte] at h
      -- Pull out the UTC/GMT/Z/Etc/UTC/Etc/GMT check result
      cases hutc : (do
        let b1 ← (do
          let b2 ← (do
            let b3 ← (do
              let b4 ← odinStringEqualFold s #[(85 : U8), (84 : U8), (67 : U8)]
              if b4 = true then pure true else odinStringEqualFold s #[(71 : U8), (77 : U8), (84 : U8)])
            if b3 = true then pure true else odinStringEqualFold s #[(90 : U8)])
          if b2 = true then pure true else odinStringEqualFold s #[(69 : U8), (116 : U8), (99 : U8), (47 : U8), (85 : U8), (84 : U8), (67 : U8)])
        if b1 = true then pure true else odinStringEqualFold s #[(69 : U8), (116 : U8), (99 : U8), (47 : U8), (71 : U8), (77 : U8), (84 : U8)]) with
      | ub e =>
        simp only [← result_bind_assoc] at h
        rw [hutc] at h; simp at h
      | ok isUtc =>
        simp only [← result_bind_assoc] at h
        rw [hutc, result_bind_ok] at h
        cases isUtc
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          -- Optional UTC/GMT prefix strip produces some `s1`
          cases hpre : (if l0 > (3 : I64) then do
              let b1 ← (do let a ← sliceSub s (0 : I64) (3 : I64); odinStringEqualFold a #[(85 : U8), (84 : U8), (67 : U8)])
              if b1 = true then pure true
              else do
                let sub2 ← sliceSub s (0 : I64) (3 : I64)
                odinStringEqualFold sub2 #[(71 : U8), (77 : U8), (84 : U8)]
            else (pure false : Result Bool)) with
          | ub e => rw [hpre] at h; simp at h
          | ok hasPre =>
            rw [hpre, result_bind_ok] at h
            -- Uniformly handle `s1` (either stripped or original)
            have hfrom_s1 : ∀ s1 : OdinString,
                (do
                  if (← (if ((← sliceLen (s1)) < (2 : I64)) then pure true else (do pure (((← (if ((← sliceGet (s1) ((0 : I64))) != (43 : U8)) then (do pure (((← sliceGet (s1) ((0 : I64))) != (45 : U8)))) else pure false))))))) then do
                    return ((0 : I32), false)
                  let sign : I32 := (if ((← sliceGet (s1) ((0 : I64))) == (45 : U8)) then (-((1 : I32))) else (1 : I32))
                  let body : OdinString := (← sliceSub (s1) ((1 : I64)) ((← sliceLen (s1))))
                  let mut hh : I64 := (0 : I64)
                  let mut mm : I64 := (0 : I64)
                  let colon : I64 := (← odinStringIndexByte (body) ((58 : U8)))
                  if (colon >= (0 : I64)) then do
                    let t1 := (← odinStrconvParseIntMaybePrefixed ((← sliceSub (body) ((0 : I64)) (colon))))
                    let t2 := (← odinStrconvParseIntMaybePrefixed ((← sliceSub (body) ((colon + (1 : I64))) ((← sliceLen (body))))))
                    if (← (if (((!(t1.2)) || (!(t2.2))) || (colon == (0 : I64))) then pure true else (do pure (((((← sliceLen (body)) - colon) - (1 : I64)) != (2 : I64)))))) then do
                      return ((0 : I32), false)
                    hh := t1.1; mm := t2.1
                  else do
                    if ((← sliceLen (body)) == (4 : I64)) then do
                      let t1 := (← parse_uint_digits (body) ((0 : I64)) ((2 : I64)))
                      let t2 := (← parse_uint_digits (body) ((2 : I64)) ((4 : I64)))
                      if ((!(t1.2)) || (!(t2.2))) then do
                        return ((0 : I32), false)
                      hh := t1.1; mm := t2.1
                    else do
                      if (← (if ((← sliceLen (body)) == (1 : I64)) then pure true else (do pure (((← sliceLen (body)) == (2 : I64)))))) then do
                        let t1 := (← parse_uint_digits (body) ((0 : I64)) ((← sliceLen (body))))
                        if (!(t1.2)) then do
                          return ((0 : I32), false)
                        hh := t1.1
                      else do
                        return ((0 : I32), false)
                  if (((((hh < (0 : I64)) || (hh > (14 : I64))) || (mm < (0 : I64))) || (mm > (59 : I64))) || (((hh == (14 : I64)) && (mm > (0 : I64))))) then do
                    return ((0 : I32), false)
                  return ((sign * (i64ToI32 (((hh * (3600 : I64)) + (mm * (60 : I64)))))), true)) = .ok (off, true) →
                -50400 ≤ off.toInt ∧ off.toInt ≤ 50400 := by
              intro s1 hs1
              cases hc1 : (do
                let l ← sliceLen s1
                if l < (2 : I64) then pure true
                else do
                  let c0 ← sliceGet s1 (0 : I64)
                  if (c0 != (43 : U8)) = true then do
                    let c1 ← sliceGet s1 (0 : I64)
                    pure (c1 != (45 : U8))
                  else pure false) with
              | ub e => simp only [← result_bind_assoc] at hs1; rw [hc1] at hs1; simp at hs1
              | ok bad1 =>
                simp only [← result_bind_assoc] at hs1; rw [hc1, result_bind_ok] at hs1
                cases bad1
                · simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                  cases hsg : sliceGet s1 (0 : I64) with
                  | ub e => rw [hsg] at hs1; simp at hs1
                  | ok c0 =>
                    rw [hsg, result_bind_ok] at hs1
                    let sign : I32 := if (c0 == (45 : U8)) = true then -(1 : I32) else (1 : I32)
                    have hsign_ok : sign = (-1 : I32) ∨ sign = (1 : I32) := by
                      dsimp only [sign]; cases (c0 == (45 : U8)) <;> simp
                    cases hlb : (do let l ← sliceLen s1; sliceSub s1 (1 : I64) l) with
                    | ub e => rw [hlb] at hs1; simp at hs1
                    | ok body =>
                      rw [hlb, result_bind_ok] at hs1
                      cases hcol : odinStringIndexByte body (58 : U8) with
                      | ub e => rw [hcol] at hs1; simp at hs1
                      | ok colon =>
                        rw [hcol, result_bind_ok] at hs1
                        by_cases hcg : colon >= (0 : I64)
                        · simp only [hcg, ↓reduceIte] at hs1
                          cases ht1 : (do let sub ← sliceSub body (0 : I64) colon; odinStrconvParseIntMaybePrefixed sub) with
                          | ub e => rw [ht1] at hs1; simp at hs1
                          | ok t1 =>
                            rw [ht1, result_bind_ok] at hs1
                            cases ht2 : (sliceLen body >>= sliceSub body (colon + (1 : I64)) >>= odinStrconvParseIntMaybePrefixed) with
                            | ub e => rw [ht2] at hs1; simp at hs1
                            | ok t2 =>
                              rw [ht2, result_bind_ok] at hs1
                              cases hchk : (if ((!(t1.2) || !(t2.2)) || colon == (0 : I64)) = true then pure true
                                else (do let l ← sliceLen body; pure (((l - colon) - (1 : I64)) != (2 : I64)))) with
                              | ub e => rw [hchk] at hs1; simp at hs1
                              | ok badc =>
                                rw [hchk, result_bind_ok] at hs1
                                cases badc
                                · simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                                  exact parse_fixed_offset_tail_bound sign t1.1 t2.1 off hsign_ok hs1
                                · simp [result_pure_eq] at hs1
                        · simp only [hcg, ↓reduceIte] at hs1
                          cases hlb4 : sliceLen body with
                          | ub e => rw [hlb4] at hs1; simp at hs1
                          | ok lb =>
                            rw [hlb4, result_bind_ok] at hs1
                            by_cases h4 : (lb == (4 : I64)) = true
                            · simp only [h4, ↓reduceIte] at hs1
                              cases hp1 : parse_uint_digits body (0 : I64) (2 : I64) with
                              | ub e => rw [hp1] at hs1; simp at hs1
                              | ok t1 =>
                                rw [hp1, result_bind_ok] at hs1
                                cases hp2 : parse_uint_digits body (2 : I64) (4 : I64) with
                                | ub e => rw [hp2] at hs1; simp at hs1
                                | ok t2 =>
                                  rw [hp2, result_bind_ok] at hs1
                                  by_cases hnok : (!(t1.2) || !(t2.2)) = true
                                  · simp [hnok, result_pure_eq] at hs1
                                  · simp only [hnok, ↓reduceIte] at hs1
                                    exact parse_fixed_offset_tail_bound sign t1.1 t2.1 off hsign_ok hs1
                            · rw [if_neg h4] at hs1
                              simp only [result_bind_ok, result_pure_eq] at hs1
                              cases h12 : (if (lb == (1 : I64)) = true then Result.ok true else (Result.ok (lb == (2 : I64)) : Result Bool)) with
                              | ub e => rw [h12] at hs1; simp at hs1
                              | ok ok12 =>
                                rw [h12, result_bind_ok] at hs1
                                cases ok12
                                · simp [result_pure_eq] at hs1
                                · simp only [↓reduceIte] at hs1
                                  cases hp1 : parse_uint_digits body (0 : I64) lb with
                                  | ub e => rw [hp1] at hs1; simp at hs1
                                  | ok t1 =>
                                    rw [hp1, result_bind_ok] at hs1
                                    by_cases hnok : (!(t1.2)) = true
                                    · simp [hnok, result_pure_eq] at hs1
                                    · simp only [hnok, ↓reduceIte] at hs1
                                      exact parse_fixed_offset_tail_bound sign t1.1 (0 : I64) off hsign_ok hs1
                · simp [result_pure_eq] at hs1
            cases hasPre
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              exact hfrom_s1 s (by simp only [← result_bind_assoc, hl0, result_bind_ok]; exact h)
            · simp only [↓reduceIte] at h
              cases hst : sliceSub s (3 : I64) l0 with
              | ub e => rw [hst] at h; simp at h
              | ok s1 =>
                rw [hst, result_bind_ok] at h
                exact hfrom_s1 s1 (by simp only [← result_bind_assoc]; exact h)
        · simp only [↓reduceIte, result_pure_eq] at h
          have hoff := (Prod.mk.inj (Result.ok.inj h)).1
          rw [← hoff]; decide

/-- Theorem 7: `parse_fixed_offset` exact canonical `±HH:MM` evaluation, universal output
bounds (`[-50400, +50400]`, i.e., `[-14:00, +14:00]`) for ALL inputs, and golden vectors. -/
theorem parse_fixed_offset_spec :
    (∀ (sign : U8) (oh om : Nat),
      (sign = (43 : U8) ∨ sign = (45 : U8)) →
      oh ≤ 14 → om ≤ 59 → (oh = 14 → om = 0) →
      parse_fixed_offset #[sign, dig (oh / 10), dig oh, (58 : U8), dig (om / 10), dig om] =
        .ok (Int32.ofInt (if sign == (45 : U8) then -((oh * 3600 + om * 60 : Nat) : Int)
                          else ((oh * 3600 + om * 60 : Nat) : Int)), true)) ∧
    (∀ (raw : OdinString) (off : I32),
      parse_fixed_offset raw = .ok (off, true) →
      -50400 ≤ off.toInt ∧ off.toInt ≤ 50400) ∧
    (parse_fixed_offset (asciiStr "Z") = .ok ((0 : I32), true) ∧
     parse_fixed_offset (asciiStr "UTC") = .ok ((0 : I32), true) ∧
     parse_fixed_offset (asciiStr "GMT") = .ok ((0 : I32), true) ∧
     parse_fixed_offset (asciiStr "Etc/UTC") = .ok ((0 : I32), true) ∧
     parse_fixed_offset (asciiStr "Etc/GMT") = .ok ((0 : I32), true) ∧
     parse_fixed_offset (asciiStr "UTC+05:30") = .ok ((19800 : I32), true) ∧
     parse_fixed_offset (asciiStr "GMT-0400") = .ok ((-14400 : I32), true) ∧
     parse_fixed_offset (asciiStr "+14:00") = .ok ((50400 : I32), true) ∧
     parse_fixed_offset (asciiStr "-14:00") = .ok ((-50400 : I32), true) ∧
     parse_fixed_offset (asciiStr "+14:01") = .ok ((0 : I32), false) ∧
     parse_fixed_offset (asciiStr "+15:00") = .ok ((0 : I32), false) ∧
     parse_fixed_offset (asciiStr "-05") = .ok ((-18000 : I32), true) ∧
     parse_fixed_offset (asciiStr "+9") = .ok ((32400 : I32), true)) :=
  ⟨parse_fixed_offset_canonical, parse_fixed_offset_range_bound, by decide +kernel⟩

/-- Theorem 8 (Real Bugs #3 & #4 in unmodified `timezones.odin`):
- Bug #3: `parse_fixed_offset` calls 1-arg `strconv.parse_int` (default `base := 0`), accepting
  hex/binary prefixes, duplicate signs, and underscores in `±HH:MM` offsets (`+0x0e:00`,
  `+0b1010:00`, `++05:+5`, `+05:-0`, `+5:_5`) — which also bypass `iso_to_epoch`!
- Bug #4: `epoch_to_iso` emits `±HH:MM:SS` for sub-minute LMT offsets (e.g. `+3661s`),
  which `parse_fixed_offset` (`len(body) - colon - 1 != 2`) and `iso_to_epoch` reject,
  breaking `iso_to_epoch (epoch_to_iso t off)` for all non-whole-minute offsets. -/
theorem parse_fixed_offset_malformed_and_lmt_bugs :
    -- Bug #3: 1-arg strconv.parse_int injection
    (parse_fixed_offset (asciiStr "+0x0e:00") = .ok ((50400 : I32), true) ∧
     parse_fixed_offset (asciiStr "+0b1010:00") = .ok ((36000 : I32), true) ∧
     parse_fixed_offset (asciiStr "++05:+5") = .ok ((18300 : I32), true) ∧
     parse_fixed_offset (asciiStr "+05:-0") = .ok ((18000 : I32), true) ∧
     parse_fixed_offset (asciiStr "+5:_5") = .ok ((18300 : I32), true) ∧
     iso_to_epoch 10 (asciiStr "2024-01-01T00:00:00+0x0e:00") = .ok ((1704016800 : I64), true)) ∧
    -- Bug #4: sub-minute LMT format/parse round-trip mismatch
    (epoch_to_iso (0 : I64) (3661 : I32) = .ok (asciiStr "1970-01-01T01:01:01+01:01:01") ∧
     iso_to_epoch 10 (asciiStr "1970-01-01T01:01:01+01:01:01") = .ok ((0 : I64), false)) := by
  decide +kernel

private theorem hinnant_four_digit_year_bounds (days : Int)
    (hlo : -719528 ≤ days) (hhi : days ≤ 2932896) :
    0 ≤ (hinnantCivilFromDays days).1 ∧ (hinnantCivilFromDays days).1 ≤ 9999 := by
  have hspec := hinnant_civil_from_days_spec days
  generalize hc : hinnantCivilFromDays days = res at hspec ⊢
  rcases res with ⟨y, m, d⟩
  rcases hspec with ⟨hv, hdays⟩
  have hre := reingold_eq_hinnant y m d hv.1 hv.2.1
  have hdim := (gregorianDaysInMonth_bounds y m hv.1 hv.2.1).2
  have hd_le := hv.2.2.2
  have hd_b : 1 ≤ d ∧ d ≤ 31 := ⟨hv.2.2.1, by omega⟩
  have hm_b : 1 ≤ m ∧ m ≤ 12 := ⟨hv.1, hv.2.1⟩
  simp only [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 4),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 12),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 100),
             fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 400)] at hre
  have h0_1_1 : hinnantDaysFromCivil 0 1 1 = -719528 := by decide
  have h9999_12_31 : hinnantDaysFromCivil 9999 12 31 = 2932896 := by decide
  have hge0 : 0 ≤ y := by
    apply Classical.byContradiction; intro hlt
    have hyneg : y ≤ -1 := by omega
    have hlt_days : hinnantDaysFromCivil y m d < hinnantDaysFromCivil 0 1 1 :=
      hinnant_strict_mono hv (by unfold isValidGregorianDate gregorianDaysInMonth; simp) (Or.inl (by omega))
    omega
  have hle9999 : y ≤ 9999 := by
    apply Classical.byContradiction; intro hgt
    have hybig : 10000 ≤ y := by omega
    have hgt_days : hinnantDaysFromCivil 9999 12 31 < hinnantDaysFromCivil y m d :=
      hinnant_strict_mono (by unfold isValidGregorianDate gregorianDaysInMonth; simp) hv (Or.inl (by omega))
    omega
  exact ⟨hge0, hle9999⟩

/-- Theorem 9: Exact specification of `epoch_to_iso` across the full 4-digit civil year
range `0000-01-01T00:00:00 .. 9999-12-31T23:59:59` and all offsets `|offset_sec| < 360000`
(both 25-byte `±HH:MM` and 28-byte `±HH:MM:SS` LMT forms). -/
theorem epoch_to_iso_spec (epochSec : I64) (offsetSec : I32)
    (hlocal : isFourDigitLocalEpoch (epochSec.toInt + offsetSec.toInt))
    (hoff : offsetSec.toInt.natAbs < 360000) :
    epoch_to_iso epochSec offsetSec = .ok (epochToIsoSpec epochSec.toInt offsetSec.toInt) := by
  rcases hlocal with ⟨hloc_lo, hloc_hi⟩
  let localSec : Int := epochSec.toInt + offsetSec.toInt
  have hloc_i64 : epochSec + i32ToI64 offsetSec = Int64.ofInt localSec := by
    apply int64_eq_of_toInt_eq
    rw [← int64_ofInt_toInt_eq epochSec]
    have hi32 : i32ToI64 offsetSec = Int64.ofInt offsetSec.toInt := by
      apply int64_eq_of_toInt_eq
      unfold i32ToI64
      rw [Int32.toInt_toInt64, int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
    rw [hi32, int64_add_ofInt]
  have hloc_toInt : (Int64.ofInt localSec).toInt = localSec :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  let days : Int := Int.fdiv localSec 86400
  let rem : Int := Int.fmod localSec 86400
  have hdays_b : -719528 ≤ days ∧ days ≤ 2932896 := by
    dsimp only [days]; rw [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 86400)]; omega
  have hrem_b : 0 ≤ rem ∧ rem < 86400 := by
    dsimp only [rem]; rw [fmod_pos_eq_emod _ _ (by omega : (0 : Int) ≤ 86400)]; omega
  have hrem_nat : ((rem.toNat : Nat) : Int) = rem := Int.toNat_of_nonneg hrem_b.1
  let hhN : Nat := rem.toNat / 3600
  let mmN : Nat := (rem.toNat % 3600) / 60
  let ssN : Nat := rem.toNat % 60
  have hhh_eq : rem / 3600 = (hhN : Int) := by omega
  have hrm36_eq : rem % 3600 = ((rem.toNat % 3600 : Nat) : Int) := by omega
  have hmm_eq : (rem % 3600) / 60 = (mmN : Int) := by omega
  have hss_eq : rem % 60 = (ssN : Int) := by omega
  have hspec_d := hinnant_civil_from_days_spec days
  have hy4 := hinnant_four_digit_year_bounds days hdays_b.1 hdays_b.2
  generalize hc : hinnantCivilFromDays days = res at hspec_d hy4 ⊢
  rcases res with ⟨y, m, d⟩
  rcases hspec_d with ⟨hv, hdays_eq⟩
  have hdim_b := (gregorianDaysInMonth_bounds y m hv.1 hv.2.1).2
  have hm1 := hv.1
  have hm2 := hv.2.1
  have hd1 := hv.2.2.1
  have hd_le := hv.2.2.2
  have hy_nat : ((y.toNat : Nat) : Int) = y := Int.toNat_of_nonneg hy4.1
  have hm_nat : ((m.toNat : Nat) : Int) = m := Int.toNat_of_nonneg (by omega)
  have hd_nat : ((d.toNat : Nat) : Int) = d := Int.toNat_of_nonneg (by omega)
  have hdt_eq : odinDatetimeUnsafeOrdinalToDate (Int64.ofInt days + (719163 : I64)) =
      { year := Int64.ofInt y, month := Int8.ofInt m, day := Int8.ofInt d } := by
    change odinDatetimeUnsafeOrdinalToDate (Int64.ofInt days + Int64.ofInt 719163) = _
    rw [int64_add_ofInt, ← hdays_eq]
    exact unsafe_ordinal_to_date_inv (by omega) (by omega) hv
  have hsign_eq : (if (offsetSec < (0 : I32)) then (45 : U8) else (43 : U8)) =
      (if offsetSec.toInt < 0 then (45 : U8) else (43 : U8)) := by
    have hlt : (offsetSec < (0 : I32)) ↔ offsetSec.toInt < 0 := by
      rw [Int32.lt_iff_toInt_lt]; rfl
    by_cases h : offsetSec.toInt < 0
    · simp [h, hlt.mpr h]
    · simp [h, show ¬(offsetSec < (0 : I32)) from fun hc => h (hlt.mp hc)]
  let sign : U8 := if offsetSec.toInt < 0 then (45 : U8) else (43 : U8)
  have hsign_lt : sign.toNat < 128 := by dsimp only [sign]; split <;> decide
  let absOff : Nat := offsetSec.toInt.natAbs
  have habs_eq : odinAbsI64 (i32ToI64 offsetSec) = Int64.ofInt (absOff : Int) := by
    unfold odinAbsI64 i32ToI64
    have hto : offsetSec.toInt64.toInt = offsetSec.toInt := Int32.toInt_toInt64 offsetSec
    apply int64_eq_of_toInt_eq
    rw [int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
    by_cases hlt : offsetSec.toInt < 0
    · have hlt' : offsetSec.toInt64 < (0 : I64) := by rw [Int64.lt_iff_toInt_lt, hto]; exact hlt
      simp only [hlt', ↓reduceIte]
      rw [← int64_ofInt_toInt_eq offsetSec.toInt64, hto]
      have hneg : (-Int64.ofInt offsetSec.toInt) = Int64.ofInt (-offsetSec.toInt) := by
        apply Int64.toBitVec_inj.mp; simp [Int64.toBitVec_neg, Int64.toBitVec_ofInt]
      rw [hneg, int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
      omega
    · have hlt' : ¬(offsetSec.toInt64 < (0 : I64)) := by rw [Int64.lt_iff_toInt_lt, hto]; exact hlt
      simp only [hlt', ↓reduceIte, hto]; omega
  let ohN : Nat := absOff / 3600
  let omN : Nat := (absOff % 3600) / 60
  let osN : Nat := absOff % 60
  unfold epoch_to_iso epochToIsoSpec
  simp only [hc]
  rw [hloc_i64, floor_divmod_86400, hloc_toInt, result_bind_ok]
  have hdiv36 : i64Div (Int64.ofInt rem) (3600 : I64) = .ok (Int64.ofInt (hhN : Int)) := by
    change i64Div (Int64.ofInt rem) (Int64.ofInt 3600) = _
    rw [i64Div_nonneg rem 3600 hrem_b.1 (by unfold i64MaxInt; omega) (by omega) (by unfold i64MaxInt; omega), hhh_eq]
  have hrem36 : i64Rem (Int64.ofInt rem) (3600 : I64) = .ok (Int64.ofInt ((rem.toNat % 3600 : Nat) : Int)) := by
    change i64Rem (Int64.ofInt rem) (Int64.ofInt 3600) = _
    rw [i64Rem_nonneg rem 3600 hrem_b.1 (by unfold i64MaxInt; omega) (by omega) (by unfold i64MaxInt; omega), hrm36_eq]
  have hdiv60 : i64Div (Int64.ofInt ((rem.toNat % 3600 : Nat) : Int)) (60 : I64) = .ok (Int64.ofInt (mmN : Int)) := by
    change i64Div _ (Int64.ofInt 60) = _
    rw [i64Div_nonneg _ 60 (by omega) (by unfold i64MaxInt; omega) (by omega) (by unfold i64MaxInt; omega)]
    exact congrArg Result.ok (congrArg Int64.ofInt (by omega))
  have hrem60 : i64Rem (Int64.ofInt rem) (60 : I64) = .ok (Int64.ofInt (ssN : Int)) := by
    change i64Rem (Int64.ofInt rem) (Int64.ofInt 60) = _
    rw [i64Rem_nonneg rem 60 hrem_b.1 (by unfold i64MaxInt; omega) (by omega) (by unfold i64MaxInt; omega), hss_eq]
  have hdiv36_o : i64Div (Int64.ofInt (absOff : Int)) (3600 : I64) = .ok (Int64.ofInt (ohN : Int)) := by
    change i64Div _ (Int64.ofInt 3600) = _
    rw [i64Div_nonneg _ 3600 (by omega) (by unfold i64MaxInt; omega) (by omega) (by unfold i64MaxInt; omega)]
    exact congrArg Result.ok (congrArg Int64.ofInt (by omega))
  have hrem36_o : i64Rem (Int64.ofInt (absOff : Int)) (3600 : I64) = .ok (Int64.ofInt ((absOff % 3600 : Nat) : Int)) := by
    change i64Rem _ (Int64.ofInt 3600) = _
    rw [i64Rem_nonneg _ 3600 (by omega) (by unfold i64MaxInt; omega) (by omega) (by unfold i64MaxInt; omega)]
    exact congrArg Result.ok (congrArg Int64.ofInt (by omega))
  have hdiv60_o : i64Div (Int64.ofInt ((absOff % 3600 : Nat) : Int)) (60 : I64) = .ok (Int64.ofInt (omN : Int)) := by
    change i64Div _ (Int64.ofInt 60) = _
    rw [i64Div_nonneg _ 60 (by omega) (by unfold i64MaxInt; omega) (by omega) (by unfold i64MaxInt; omega)]
    exact congrArg Result.ok (congrArg Int64.ofInt (by omega))
  have hrem60_o : i64Rem (Int64.ofInt (absOff : Int)) (60 : I64) = .ok (Int64.ofInt (osN : Int)) := by
    change i64Rem _ (Int64.ofInt 60) = _
    rw [i64Rem_nonneg _ 60 (by omega) (by unfold i64MaxInt; omega) (by omega) (by unfold i64MaxInt; omega)]
    exact congrArg Result.ok (congrArg Int64.ofInt (by omega))
  rw [hdiv36, result_bind_ok, hrem36, result_bind_ok, hdiv60, result_bind_ok, hrem60, result_bind_ok,
      hdt_eq, hsign_eq, habs_eq, hdiv36_o, result_bind_ok, hrem36_o, result_bind_ok,
      hdiv60_o, result_bind_ok, hrem60_o, result_bind_ok]
  dsimp only
  have hm_i64 : i8ToI64 (Int8.ofInt m) = Int64.ofInt (m.toNat : Int) := by
    rw [hm_nat]; exact i8_to_i64_ofInt (by omega) (by omega)
  have hd_i64 : i8ToI64 (Int8.ofInt d) = Int64.ofInt (d.toNat : Int) := by
    rw [hd_nat]; exact i8_to_i64_ofInt (by omega) (by omega)
  have hy_eq_n : Int64.ofInt y = Int64.ofInt (y.toNat : Int) := by rw [hy_nat]
  rw [hy_eq_n, hm_i64, hd_i64,
      odinFormatI64ZeroPad_4 y.toNat (by omega),
      odinFormatI64ZeroPad_2 m.toNat (by omega),
      odinFormatI64ZeroPad_2 d.toNat (by omega),
      odinFormatI64ZeroPad_2 hhN (by omega),
      odinFormatI64ZeroPad_2 mmN (by omega),
      odinFormatI64ZeroPad_2 ssN (by omega),
      odinFormatCharU8_ascii sign hsign_lt,
      odinFormatI64ZeroPad_2 ohN (by omega),
      odinFormatI64ZeroPad_2 omN (by omega),
      odinFormatI64ZeroPad_2 osN (by omega)]
  have hos_iff : (Int64.ofInt (osN : Int) != (0 : I64)) = true ↔ osN ≠ 0 := by
    simp only [bne_iff_ne]
    constructor
    · intro hne h0; apply hne; rw [h0]; rfl
    · intro hne heq; apply hne
      have := congrArg Int64.toInt heq
      rw [int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)] at this
      change (osN : Int) = 0 at this; omega
  have hfd_eq : (epochSec.toInt + offsetSec.toInt).fdiv 86400 = days := rfl
  have hos_eq : offsetSec.toInt.natAbs % 60 = osN := rfl
  by_cases hos : osN ≠ 0
  · have hos' : (Int64.ofInt (osN : Int) != (0 : I64)) = true := hos_iff.mpr hos
    simp only [hos', ↓reduceIte, hfd_eq, hc, hos_eq]
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h hos))]
    have hcat := odinStringConcatenate_map_toArray (fmt4Nat y.toNat)
      [[(45 : U8)], fmt2Nat m.toNat, [(45 : U8)], fmt2Nat d.toNat, [(84 : U8)],
       fmt2Nat hhN, [(58 : U8)], fmt2Nat mmN, [(58 : U8)], fmt2Nat ssN,
       [sign], fmt2Nat ohN, [(58 : U8)], fmt2Nat omN, [(58 : U8)], fmt2Nat osN]
      (by unfold i64MaxInt; simp)
      (by unfold i64MaxInt fmt4Nat fmt2Nat; simp)
    simpa only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc] using hcat
  · have hos' : (Int64.ofInt (osN : Int) != (0 : I64)) = false := Bool.eq_false_iff.mpr (fun hc => hos (hos_iff.mp hc))
    simp only [hos', Bool.false_eq_true, ↓reduceIte, hfd_eq, hc, hos_eq]
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hos h))]
    have hcat := odinStringConcatenate_map_toArray (fmt4Nat y.toNat)
      [[(45 : U8)], fmt2Nat m.toNat, [(45 : U8)], fmt2Nat d.toNat, [(84 : U8)],
       fmt2Nat hhN, [(58 : U8)], fmt2Nat mmN, [(58 : U8)], fmt2Nat ssN,
       [sign], fmt2Nat ohN, [(58 : U8)], fmt2Nat omN]
      (by unfold i64MaxInt; simp)
      (by unfold i64MaxInt fmt4Nat fmt2Nat; simp)
    simpa only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc] using hcat

private theorem components_to_ordinal_spec (y m d : I64) :
    (-25252734927766552 ≤ y.toInt ∧ y.toInt ≤ 25252734927766552 ∧ isValidGregorianDate y.toInt m.toInt d.toInt →
      odinDatetimeComponentsToOrdinal y m d =
        .ok (Int64.ofInt (hinnantDaysFromCivil y.toInt m.toInt d.toInt + 719163), (0 : I64))) ∧
    (¬isValidGregorianDate y.toInt m.toInt d.toInt →
      ∃ err : I64, err ≠ (0 : I64) ∧ odinDatetimeComponentsToOrdinal y m d = .ok ((0 : I64), err)) := by
  constructor
  · intro ⟨hy1, hy2, hv⟩
    unfold odinDatetimeComponentsToOrdinal
    have hy_ok : ¬(y.toInt < -25252734927766552 ∨ y.toInt > 25252734927766552) := by omega
    have hm_ok : ¬(m.toInt < 1 ∨ m.toInt > 12) := by rcases hv with ⟨h1, h2, _⟩; omega
    simp only [hy_ok, hm_ok, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]
    have hdim_eq : (if (m.toInt == 2 && odinDatetimeIsLeapYear y.toInt) = true then (29 : Int) else odinDatetimeMonthDays m.toInt) =
        gregorianDaysInMonth y.toInt m.toInt :=
      month_days_eq y.toInt m.toInt hv.1 hv.2.1
    rw [hdim_eq]
    have hd_ok : ¬(d.toInt < 1 ∨ d.toInt > gregorianDaysInMonth y.toInt m.toInt) := by
      rcases hv with ⟨_, _, h3, h4⟩; omega
    simp only [hd_ok, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]
    rw [leap_year_eq]
    have hre := reingold_eq_hinnant y.toInt m.toInt d.toInt hv.1 hv.2.1
    apply congrArg Result.ok
    exact Prod.ext (congrArg Int64.ofInt (by omega)) rfl
  · intro hnv
    unfold odinDatetimeComponentsToOrdinal
    by_cases hy : y.toInt < -25252734927766552 ∨ y.toInt > 25252734927766552
    · refine ⟨(1 : I64), by decide, ?_⟩
      simp only [hy, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]
    · by_cases hm : m.toInt < 1 ∨ m.toInt > 12
      · refine ⟨(2 : I64), by decide, ?_⟩
        simp only [hy, hm, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]
      · refine ⟨(3 : I64), by decide, ?_⟩
        simp only [hy, hm, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]
        have hdim_eq : (if (m.toInt == 2 && odinDatetimeIsLeapYear y.toInt) = true then (29 : Int) else odinDatetimeMonthDays m.toInt) =
            gregorianDaysInMonth y.toInt m.toInt :=
          month_days_eq y.toInt m.toInt (by omega) (by omega)
        rw [hdim_eq]
        have hd_bad : d.toInt < 1 ∨ d.toInt > gregorianDaysInMonth y.toInt m.toInt := by
          apply Classical.byContradiction; intro hok
          exact hnv ⟨by omega, by omega, by omega, by omega⟩
        simp only [hd_bad, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]

private theorem parseDecNat_2 (s : OdinString) (i : Nat) (h1 : i + 1 < s.size) :
    parseDecNat s i (i + 2) =
      (s[i]'(by omega) - (48 : U8)).toNat * 10 + (s[i + 1]'h1 - (48 : U8)).toNat := by
  unfold parseDecNat; rw [show i + 2 - i = 2 by omega]
  unfold parseDecNatAux; simp only [show i < s.size by omega, ↓reduceDIte]
  unfold parseDecNatAux; simp only [h1, ↓reduceDIte]
  unfold parseDecNatAux; omega

private theorem parseDecNat_4 (s : OdinString) (i : Nat) (h3 : i + 3 < s.size) :
    parseDecNat s i (i + 4) =
      (s[i]'(by omega) - (48 : U8)).toNat * 1000 + (s[i + 1]'(by omega) - (48 : U8)).toNat * 100 +
      (s[i + 2]'(by omega) - (48 : U8)).toNat * 10 + (s[i + 3]'h3 - (48 : U8)).toNat := by
  unfold parseDecNat; rw [show i + 4 - i = 4 by omega]
  unfold parseDecNatAux; simp only [show i < s.size by omega, ↓reduceDIte]
  unfold parseDecNatAux; simp only [show i + 1 < s.size by omega, ↓reduceDIte]
  have heq2 : i + 1 + 1 = i + 2 := by omega
  have heq3 : i + 2 + 1 = i + 3 := by omega
  conv => lhs; rw [heq2]
  unfold parseDecNatAux; simp only [show i + 2 < s.size by omega, ↓reduceDIte]
  conv => lhs; rw [heq3]
  unfold parseDecNatAux; simp only [h3, ↓reduceDIte]
  unfold parseDecNatAux; omega

/-- Theorem 10: Universal ISO-8601 format/parse round-trip theorem:
for ALL epochs `t`, ALL whole-minute offsets `off ∈ [-14:00, +14:00]` (including UTC `off = 0`),
and ALL `fuel : Nat`, whenever local time lies in `0000-01-01T00:00:00 .. 9999-12-31T23:59:59`,
`epoch_to_iso t off` succeeds with `s` AND `iso_to_epoch fuel s = .ok (t, true)`. -/
theorem iso_to_epoch_roundtrip (t : I64) (off : I32) (fuel : Nat)
    (hoff : isValidWholeMinuteOffset off.toInt)
    (hlocal : isFourDigitLocalEpoch (t.toInt + off.toInt)) :
    ∃ s : OdinString, epoch_to_iso t off = .ok s ∧ iso_to_epoch fuel s = .ok (t, true) := by
  rcases hoff with ⟨hoff_lo, hoff_hi, hoff_60⟩
  have hoff_nat : off.toInt.natAbs < 360000 := by omega
  have hfmt := epoch_to_iso_spec t off hlocal hoff_nat
  refine ⟨epochToIsoSpec t.toInt off.toInt, hfmt, ?_⟩
  let localSec : Int := t.toInt + off.toInt
  let days : Int := Int.fdiv localSec 86400
  let rem : Nat := (Int.fmod localSec 86400).toNat
  have hdays_b : -719528 ≤ days ∧ days ≤ 2932896 := by
    dsimp only [days]; rw [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 86400)]; rcases hlocal with ⟨h1, h2⟩; omega
  have hrem_i : 0 ≤ Int.fmod localSec 86400 ∧ Int.fmod localSec 86400 < 86400 := by
    rw [fmod_pos_eq_emod _ _ (by omega : (0 : Int) ≤ 86400)]; omega
  have hrem_nat : (rem : Int) = Int.fmod localSec 86400 := Int.toNat_of_nonneg hrem_i.1
  have hrem_lt : rem < 86400 := by omega
  have hlocal_eq : days * 86400 + (rem : Int) = localSec := by
    rw [hrem_nat]; dsimp only [days]
    rw [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 86400),
        fmod_pos_eq_emod _ _ (by omega : (0 : Int) ≤ 86400)]
    omega
  have hspec_d := hinnant_civil_from_days_spec days
  have hy4 := hinnant_four_digit_year_bounds days hdays_b.1 hdays_b.2
  generalize hc : hinnantCivilFromDays days = res at hspec_d hy4 ⊢
  rcases res with ⟨y, m, d⟩
  rcases hspec_d with ⟨hv, hdays_eq⟩
  have hdim_b := (gregorianDaysInMonth_bounds y m hv.1 hv.2.1).2
  have hm1 := hv.1
  have hm2 := hv.2.1
  have hd1 := hv.2.2.1
  have hd_le := hv.2.2.2
  have hy_nat : ((y.toNat : Nat) : Int) = y := Int.toNat_of_nonneg hy4.1
  have hm_nat : ((m.toNat : Nat) : Int) = m := Int.toNat_of_nonneg (by omega)
  have hd_nat : ((d.toNat : Nat) : Int) = d := Int.toNat_of_nonneg (by omega)
  let hh := rem / 3600
  let mm := (rem % 3600) / 60
  let ss := rem % 60
  let sign : U8 := if off.toInt < 0 then (45 : U8) else (43 : U8)
  let absOff := off.toInt.natAbs
  let oh := absOff / 3600
  let om := (absOff % 3600) / 60
  have hos0 : off.toInt.natAbs % 60 = 0 := by omega
  have hoh_le : oh ≤ 14 := by omega
  have hom_le : om ≤ 59 := by omega
  have h14_0 : oh = 14 → om = 0 := by omega
  have hsign_or : sign = (43 : U8) ∨ sign = (45 : U8) := by dsimp only [sign]; split <;> simp
  let s : OdinString :=
    #[dig (y.toNat / 1000), dig (y.toNat / 100), dig (y.toNat / 10), dig y.toNat, (45 : U8),
      dig (m.toNat / 10), dig m.toNat, (45 : U8),
      dig (d.toNat / 10), dig d.toNat, (84 : U8),
      dig (hh / 10), dig hh, (58 : U8),
      dig (mm / 10), dig mm, (58 : U8),
      dig (ss / 10), dig ss,
      sign, dig (oh / 10), dig oh, (58 : U8), dig (om / 10), dig om]
  have hs_eq : epochToIsoSpec t.toInt off.toInt = s := by
    unfold epochToIsoSpec fmt4Nat fmt2Nat
    have hfd : (t.toInt + off.toInt).fdiv 86400 = days := rfl
    simp only [hfd, hc, hos0, ne_eq, not_true_eq_false, ↓reduceIte]
    rfl
  rw [hs_eq]
  have hs_sz : s.size = 25 := by simp [s]
  have hs_le : (s.size : Int) ≤ i64MaxInt := by unfold i64MaxInt; omega
  have htrim : odinStringTrimSpace s = s := by
    apply odinStringTrimSpace_of_ascii_nonspace s (by omega)
    · exact (dig_props (y.toNat / 1000)).2.1
    · exact (dig_props (y.toNat / 1000)).2.2.1
    · exact (dig_props om).2.1
    · exact (dig_props om).2.2.1
  have hlen25 : sliceLen s = .ok (25 : I64) := by unfold sliceLen; simp [s, i64MaxInt]
  have hp_y : parse_uint_digits s (0 : I64) (4 : I64) = .ok (Int64.ofInt y, true) := by
    have hp := ((parse_uint_digits_spec s (0 : I64) (4 : I64) hs_le).2
      (by decide) (by decide) (by rw [hs_sz]; decide) (by decide)).1
    have hall : allAsciiDigitsRange s 0 4 := by
      intro i hi_lt hlo hhi
      match i, hhi with
      | 0, _ => exact (dig_props _).1
      | 1, _ => exact (dig_props _).1
      | 2, _ => exact (dig_props _).1
      | 3, _ => exact (dig_props _).1
    rw [hp hall]
    apply congrArg Result.ok; refine Prod.ext ?_ rfl
    change Int64.ofInt (parseDecNat s 0 4 : Int) = Int64.ofInt y
    rw [parseDecNat_4 s 0 (by omega)]
    simp only [s, Nat.reduceAdd, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, (dig_props _).2.2.2.1]
    congr 1; omega
  have hp_m : parse_uint_digits s (5 : I64) (7 : I64) = .ok (Int64.ofInt m, true) := by
    have hp := ((parse_uint_digits_spec s (5 : I64) (7 : I64) hs_le).2
      (by decide) (by decide) (by rw [hs_sz]; decide) (by decide)).1
    have hall : allAsciiDigitsRange s 5 7 := by
      intro i hi_lt hlo hhi
      have hi : i = 5 ∨ i = 6 := by omega
      rcases hi with rfl | rfl
      · exact (dig_props _).1
      · exact (dig_props _).1
    rw [hp hall]
    apply congrArg Result.ok; refine Prod.ext ?_ rfl
    change Int64.ofInt (parseDecNat s 5 7 : Int) = Int64.ofInt m
    rw [parseDecNat_2 s 5 (by omega)]
    simp only [s, Nat.reduceAdd, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, (dig_props _).2.2.2.1]
    congr 1; omega
  have hp_d : parse_uint_digits s (8 : I64) (10 : I64) = .ok (Int64.ofInt d, true) := by
    have hp := ((parse_uint_digits_spec s (8 : I64) (10 : I64) hs_le).2
      (by decide) (by decide) (by rw [hs_sz]; decide) (by decide)).1
    have hall : allAsciiDigitsRange s 8 10 := by
      intro i hi_lt hlo hhi
      have hi : i = 8 ∨ i = 9 := by omega
      rcases hi with rfl | rfl
      · exact (dig_props _).1
      · exact (dig_props _).1
    rw [hp hall]
    apply congrArg Result.ok; refine Prod.ext ?_ rfl
    change Int64.ofInt (parseDecNat s 8 10 : Int) = Int64.ofInt d
    rw [parseDecNat_2 s 8 (by omega)]
    simp only [s, Nat.reduceAdd, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, (dig_props _).2.2.2.1]
    congr 1; omega
  have hp_hh : parse_uint_digits s (11 : I64) (13 : I64) = .ok (Int64.ofInt (hh : Int), true) := by
    have hp := ((parse_uint_digits_spec s (11 : I64) (13 : I64) hs_le).2
      (by decide) (by decide) (by rw [hs_sz]; decide) (by decide)).1
    have hall : allAsciiDigitsRange s 11 13 := by
      intro i hi_lt hlo hhi
      have hi : i = 11 ∨ i = 12 := by omega
      rcases hi with rfl | rfl
      · exact (dig_props _).1
      · exact (dig_props _).1
    rw [hp hall]
    apply congrArg Result.ok; refine Prod.ext ?_ rfl
    change Int64.ofInt (parseDecNat s 11 13 : Int) = Int64.ofInt (hh : Int)
    rw [parseDecNat_2 s 11 (by omega)]
    simp only [s, Nat.reduceAdd, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, (dig_props _).2.2.2.1]
    congr 1; omega
  have hp_mm : parse_uint_digits s (14 : I64) (16 : I64) = .ok (Int64.ofInt (mm : Int), true) := by
    have hp := ((parse_uint_digits_spec s (14 : I64) (16 : I64) hs_le).2
      (by decide) (by decide) (by rw [hs_sz]; decide) (by decide)).1
    have hall : allAsciiDigitsRange s 14 16 := by
      intro i hi_lt hlo hhi
      have hi : i = 14 ∨ i = 15 := by omega
      rcases hi with rfl | rfl
      · exact (dig_props _).1
      · exact (dig_props _).1
    rw [hp hall]
    apply congrArg Result.ok; refine Prod.ext ?_ rfl
    change Int64.ofInt (parseDecNat s 14 16 : Int) = Int64.ofInt (mm : Int)
    rw [parseDecNat_2 s 14 (by omega)]
    simp only [s, Nat.reduceAdd, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, (dig_props _).2.2.2.1]
    congr 1; omega
  have hp_ss : parse_uint_digits s (17 : I64) (19 : I64) = .ok (Int64.ofInt (ss : Int), true) := by
    have hp := ((parse_uint_digits_spec s (17 : I64) (19 : I64) hs_le).2
      (by decide) (by decide) (by rw [hs_sz]; decide) (by decide)).1
    have hall : allAsciiDigitsRange s 17 19 := by
      intro i hi_lt hlo hhi
      have hi : i = 17 ∨ i = 18 := by omega
      rcases hi with rfl | rfl
      · exact (dig_props _).1
      · exact (dig_props _).1
    rw [hp hall]
    apply congrArg Result.ok; refine Prod.ext ?_ rfl
    change Int64.ofInt (parseDecNat s 17 19 : Int) = Int64.ofInt (ss : Int)
    rw [parseDecNat_2 s 17 (by omega)]
    simp only [s, Nat.reduceAdd, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, (dig_props _).2.2.2.1]
    congr 1; omega
  have hord : odinDatetimeComponentsToOrdinal (Int64.ofInt y) (Int64.ofInt m) (Int64.ofInt d) =
      .ok (Int64.ofInt (days + 719163), (0 : I64)) := by
    have hyi : (Int64.ofInt y).toInt = y := int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    have hmi : (Int64.ofInt m).toInt = m := int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    have hdi : (Int64.ofInt d).toInt = d := int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    have hc0 := (components_to_ordinal_spec (Int64.ofInt y) (Int64.ofInt m) (Int64.ofInt d)).1
      ⟨by omega, by omega, by rw [hyi, hmi, hdi]; exact hv⟩
    rw [hyi, hmi, hdi, hdays_eq] at hc0
    exact hc0
  have hget4 : sliceGet s (4 : I64) = .ok (45 : U8) := by unfold sliceGet; simp [s]
  have hget7 : sliceGet s (7 : I64) = .ok (45 : U8) := by unfold sliceGet; simp [s]
  have hget10 : sliceGet s (10 : I64) = .ok (84 : U8) := by unfold sliceGet; simp [s]
  have hget13 : sliceGet s (13 : I64) = .ok (58 : U8) := by unfold sliceGet; simp [s]
  have hget16 : sliceGet s (16 : I64) = .ok (58 : U8) := by unfold sliceGet; simp [s]
  have hget19 : sliceGet s (19 : I64) = .ok sign := by unfold sliceGet; simp [s]
  have hsign_ne_dot : (sign == (46 : U8)) = false := by rcases hsign_or with h | h <;> simp [h]
  have hsub19 : sliceSub s (19 : I64) (25 : I64) = .ok #[sign, dig (oh / 10), dig oh, (58 : U8), dig (om / 10), dig om] := by
    unfold sliceSub; simp [s]
  have hp_off : parse_fixed_offset #[sign, dig (oh / 10), dig oh, (58 : U8), dig (om / 10), dig om] = .ok (off, true) := by
    rw [parse_fixed_offset_canonical sign oh om hsign_or hoh_le hom_le h14_0]
    apply congrArg Result.ok; refine Prod.ext ?_ rfl
    apply Int32.toInt_inj.mp
    by_cases hneg : off.toInt < 0
    · have hst : (sign == (45 : U8)) = true := by dsimp only [sign]; simp [hneg]
      simp only [hst, ↓reduceIte]
      rw [int32_toInt_ofInt_bounds (by omega) (by omega)]; omega
    · have hsf : (sign == (45 : U8)) = false := by dsimp only [sign]; simp [hneg]
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      rw [int32_toInt_ofInt_bounds (by omega) (by omega)]; omega
  have hhh_le : ¬(Int64.ofInt (hh : Int) > (23 : I64)) := by
    rw [gt_iff_lt, Int64.lt_iff_toInt_lt, int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
    change ¬(23 < (hh : Int)); omega
  have hmm_le : ¬(Int64.ofInt (mm : Int) > (59 : I64)) := by
    rw [gt_iff_lt, Int64.lt_iff_toInt_lt, int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
    change ¬(59 < (mm : Int)); omega
  have hss_le : ¬(Int64.ofInt (ss : Int) > (59 : I64)) := by
    rw [gt_iff_lt, Int64.lt_iff_toInt_lt, int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
    change ¬(59 < (ss : Int)); omega
  have hrem_ne_z : (#[sign, dig (oh / 10), dig oh, (58 : U8), dig (om / 10), dig om] == (#[(90 : U8)] : OdinString)) = false := by
    rw [beq_eq_false_iff_ne]; intro hc; have := congrArg Array.size hc; simp at this
  have hrem_ne_lz : (#[sign, dig (oh / 10), dig oh, (58 : U8), dig (om / 10), dig om] == (#[(122 : U8)] : OdinString)) = false := by
    rw [beq_eq_false_iff_ne]; intro hc; have := congrArg Array.size hc; simp at this
  have hparts : parse_iso_parts fuel s = .ok (Int64.ofInt localSec, true, off, true) := by
    have h10_lt25 : ((10 : I64) < (25 : I64)) = true := by decide
    have h25_lt10 : ((25 : I64) < (10 : I64)) = false := by decide
    have h11_add5 : (11 : I64) + (5 : I64) = (16 : I64) := rfl
    have h16_gt25 : ((16 : I64) > (25 : I64)) = false := by decide
    have h16_lt25 : ((16 : I64) < (25 : I64)) = true := by decide
    have h19_lt25 : ((19 : I64) < (25 : I64)) = true := by decide
    have h0_ne0 : ((0 : I64) != (0 : I64)) = false := by decide
    have h10_1 : (10 : I64) + (1 : I64) = (11 : I64) := rfl
    have h11_2 : (11 : I64) + (2 : I64) = (13 : I64) := rfl
    have h11_3 : (11 : I64) + (3 : I64) = (14 : I64) := rfl
    have h16_1 : (16 : I64) + (1 : I64) = (17 : I64) := rfl
    have h16_3 : (16 : I64) + (3 : I64) = (19 : I64) := rfl
    have h45_ne : ((45 : U8) != (45 : U8)) = false := by decide
    have h84_ne : ((84 : U8) != (84 : U8)) = false := by decide
    have h58_ne : ((58 : U8) != (58 : U8)) = false := by decide
    have h58_eq : ((58 : U8) == (58 : U8)) = true := by decide
    unfold parse_iso_parts
    rw [htrim]
    simp only [hlen25, hget4, hget7, hp_y, hp_m, hp_d, hord, hget10, hget13, hp_hh, hp_mm,
      hget16, hp_ss, hget19, hsign_ne_dot, hsub19, hrem_ne_z, hrem_ne_lz, hp_off,
      hhh_le, hmm_le, hss_le, h10_lt25, h25_lt10, h11_add5, h16_gt25, h16_lt25, h19_lt25, h0_ne0,
      h10_1, h11_2, h11_3, h16_1, h16_3, h45_ne, h84_ne, h58_ne, h58_eq,
      result_bind_ok, result_pure_eq,
      Bool.false_eq_true, Bool.not_true, Bool.false_or, Bool.or_false, ↓reduceIte, decide_false, decide_true]
    apply congrArg Result.ok
    refine Prod.ext ?_ rfl
    change (((Int64.ofInt (days + 719163) - Int64.ofInt 719163) * Int64.ofInt 86400 +
             Int64.ofInt (hh : Int) * Int64.ofInt 3600) +
            Int64.ofInt (mm : Int) * Int64.ofInt 60) + Int64.ofInt (ss : Int) = Int64.ofInt localSec
    rw [int64_sub_ofInt, int64_mul_ofInt, int64_mul_ofInt, int64_add_ofInt,
        int64_mul_ofInt, int64_add_ofInt, int64_add_ofInt]
    congr 1; omega
  unfold iso_to_epoch
  rw [hparts, result_bind_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_pure_eq]
  apply congrArg Result.ok
  refine Prod.ext ?_ rfl
  apply int64_eq_of_toInt_eq
  have hi32 : i32ToI64 off = Int64.ofInt off.toInt := by
    apply int64_eq_of_toInt_eq; unfold i32ToI64
    rw [Int32.toInt_toInt64, int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
  rw [hi32, int64_sub_ofInt]
  have hsub : localSec - off.toInt = t.toInt := by omega
  rw [hsub, int64_toInt_ofInt_bounds t.le_toInt t.toInt_le]

/-- Theorem 11: Universal invalid-Gregorian-calendar rejection by `parse_iso_parts` &
`iso_to_epoch`, concrete invalid calendar/time rejection vectors, plus:
- Real Bug #5: `parse_iso_parts` / `iso_to_epoch` accept fractional minutes without seconds
  (`"2024-01-01T12:34.5Z"` silently accepted as `12:34:00`, epoch `1704112440`).
- Real Bug #6: `epoch_to_iso` signed `i64` overflow on `epoch_sec + offset_sec`
  (`epoch_to_iso i64.max 1` wraps to year `-292277022657`, `"-292277022657-01-27T08:29:52+00:00:01"`). -/
theorem parse_iso_parts_calendar_and_bugs :
    -- Part A: Universal invalid-calendar rejection
    (∀ (fuel : Nat) (iso : OdinString),
      (iso.size : Int) ≤ i64MaxInt →
      let s := odinStringTrimSpace iso
      10 ≤ s.size →
      (h4_lt : 4 < s.size) →
      (h7_lt : 7 < s.size) →
      s[4]'h4_lt = (45 : U8) →
      s[7]'h7_lt = (45 : U8) →
      allAsciiDigitsRange s 0 4 →
      allAsciiDigitsRange s 5 7 →
      allAsciiDigitsRange s 8 10 →
      ¬isValidGregorianDate (parseDecNat s 0 4 : Int) (parseDecNat s 5 7 : Int) (parseDecNat s 8 10 : Int) →
      parse_iso_parts fuel iso = .ok ((0 : I64), false, (0 : I32), false) ∧
      iso_to_epoch fuel iso = .ok ((0 : I64), false)) ∧
    -- Part B: Concrete invalid calendar & time rejection vectors
    (iso_to_epoch 10 (asciiStr "2024-02-30") = .ok ((0 : I64), false) ∧
     iso_to_epoch 10 (asciiStr "1900-02-29") = .ok ((0 : I64), false) ∧
     iso_to_epoch 10 (asciiStr "2023-02-29") = .ok ((0 : I64), false) ∧
     iso_to_epoch 10 (asciiStr "2024-04-31") = .ok ((0 : I64), false) ∧
     iso_to_epoch 10 (asciiStr "2024-13-01") = .ok ((0 : I64), false) ∧
     iso_to_epoch 10 (asciiStr "2024-00-01") = .ok ((0 : I64), false) ∧
     iso_to_epoch 10 (asciiStr "2024-01-00") = .ok ((0 : I64), false) ∧
     iso_to_epoch 10 (asciiStr "2024-01-01T24:00:00") = .ok ((0 : I64), false) ∧
     iso_to_epoch 10 (asciiStr "2024-01-01T12:60:00") = .ok ((0 : I64), false) ∧
     iso_to_epoch 10 (asciiStr "2024-01-01T12:00:60") = .ok ((0 : I64), false)) ∧
    -- Part C (Real Bug #5): fractional minutes without seconds silently accepted
    (parse_iso_parts 10 (asciiStr "2024-01-01T12:34.5Z") = .ok ((1704112440 : I64), true, (0 : I32), true) ∧
     iso_to_epoch 10 (asciiStr "2024-01-01T12:34.5Z") = .ok ((1704112440 : I64), true)) ∧
    -- Part D (Real Bug #6): epoch_to_iso i64.max + 1 signed overflow wrap
    (epoch_to_iso (Int64.ofInt 9223372036854775807) (1 : I32) =
      .ok (asciiStr "-292277022657-01-27T08:29:52+00:00:01")) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro fuel iso hiso s h10 h4_lt h7_lt h4 h7 hd_y hd_m hd_d hnv
  have hs_le : (s.size : Int) ≤ i64MaxInt := by
    have : s.size ≤ iso.size := by
      dsimp only [s]; unfold odinStringTrimSpace
      rw [Array.size_extract]; omega
    omega
  have hlen : sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
    unfold sliceLen; simp [show ¬((s.size : Int) > i64MaxInt) by omega]
  have hlen_i : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) hs_le
  have hge10 : ¬(Int64.ofInt (s.size : Int) < (10 : I64)) := by
    rw [Int64.lt_iff_toInt_lt, hlen_i]; change ¬((s.size : Int) < 10); omega
  have hget4 : sliceGet s (4 : I64) = .ok (45 : U8) := by
    unfold sliceGet; rw [show (4 : I64).toInt = 4 by rfl]
    simp [show (4 : Nat) < s.size by omega, h4]
  have hget7 : sliceGet s (7 : I64) = .ok (45 : U8) := by
    unfold sliceGet; rw [show (7 : I64).toInt = 7 by rfl]
    simp [show (7 : Nat) < s.size by omega, h7]
  have hp_y := ((parse_uint_digits_spec s (0 : I64) (4 : I64) hs_le).2
    (by decide) (by decide) (by change (4 : Int) ≤ s.size; omega) (by decide)).1 hd_y
  have hp_m := ((parse_uint_digits_spec s (5 : I64) (7 : I64) hs_le).2
    (by decide) (by decide) (by change (7 : Int) ≤ s.size; omega) (by decide)).1 hd_m
  have hp_d := ((parse_uint_digits_spec s (8 : I64) (10 : I64) hs_le).2
    (by decide) (by decide) (by change (10 : Int) ≤ s.size; omega) (by decide)).1 hd_d
  have hdig_lt10 : ∀ i (hi : i < s.size), isAsciiDigit (s[i]'hi) = true → (s[i]'hi - (48 : U8)).toNat < 10 := by
    intro i hi hd
    unfold isAsciiDigit at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le] at hd
    rw [UInt8.toNat_sub_of_le (a := s[i]'hi) (b := (48 : U8)) (by rw [UInt8.le_iff_toNat_le]; exact hd.1)]
    have h48 : (48 : U8).toNat = 48 := rfl
    have h57 : (57 : U8).toNat = 57 := rfl
    omega
  have hpy_b : parseDecNat s 0 4 < 10000 := by
    rw [parseDecNat_4 s 0 (by omega)]
    simp only [Nat.reduceAdd]
    have d0 := hdig_lt10 0 (by omega) (hd_y 0 (by omega) (by omega) (by omega))
    have d1 := hdig_lt10 1 (by omega) (hd_y 1 (by omega) (by omega) (by omega))
    have d2 := hdig_lt10 2 (by omega) (hd_y 2 (by omega) (by omega) (by omega))
    have d3 := hdig_lt10 3 (by omega) (hd_y 3 (by omega) (by omega) (by omega))
    omega
  have hpm_b : parseDecNat s 5 7 < 100 := by
    rw [parseDecNat_2 s 5 (by omega)]
    simp only [Nat.reduceAdd]
    have d0 := hdig_lt10 5 (by omega) (hd_m 5 (by omega) (by omega) (by omega))
    have d1 := hdig_lt10 6 (by omega) (hd_m 6 (by omega) (by omega) (by omega))
    omega
  have hpd_b : parseDecNat s 8 10 < 100 := by
    rw [parseDecNat_2 s 8 (by omega)]
    simp only [Nat.reduceAdd]
    have d0 := hdig_lt10 8 (by omega) (hd_d 8 (by omega) (by omega) (by omega))
    have d1 := hdig_lt10 9 (by omega) (hd_d 9 (by omega) (by omega) (by omega))
    omega
  have hyi : (Int64.ofInt (parseDecNat s 0 4 : Int)).toInt = (parseDecNat s 0 4 : Int) :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hmi : (Int64.ofInt (parseDecNat s 5 7 : Int)).toInt = (parseDecNat s 5 7 : Int) :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hdi : (Int64.ofInt (parseDecNat s 8 10 : Int)).toInt = (parseDecNat s 8 10 : Int) :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  rcases (components_to_ordinal_spec (Int64.ofInt (parseDecNat s 0 4 : Int))
      (Int64.ofInt (parseDecNat s 5 7 : Int)) (Int64.ofInt (parseDecNat s 8 10 : Int))).2
      (by rw [hyi, hmi, hdi]; exact hnv) with ⟨err, herr_ne, hord⟩
  have hparts : parse_iso_parts fuel iso = .ok ((0 : I64), false, (0 : I32), false) := by
    have herr_t : (err != (0 : I64)) = true := bne_iff_ne.mpr herr_ne
    have h45_ne : ((45 : U8) != (45 : U8)) = false := by decide
    have hhdr :
        ((sliceLen s >>= fun l =>
            if l < (10 : I64) then pure true else sliceGet s (4 : I64) >>= fun c4 => pure (c4 != (45 : U8))) >>=
          fun b => if b = true then pure true else sliceGet s (7 : I64) >>= fun c7 => pure (c7 != (45 : U8))) =
        .ok false := by
      simp only [hlen, hge10, hget4, hget7, h45_ne, result_bind_ok, result_pure_eq,
        Bool.false_eq_true, ↓reduceIte]
    unfold parse_iso_parts
    rw [← result_bind_assoc, ← result_bind_assoc, hhdr, result_bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hp_y, result_bind_ok, hp_m, result_bind_ok, hp_d, result_bind_ok]
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [show (Int64.toInt (0 : I64)).toNat = 0 from rfl,
        show (Int64.toInt (4 : I64)).toNat = 4 from rfl,
        show (Int64.toInt (5 : I64)).toNat = 5 from rfl,
        show (Int64.toInt (7 : I64)).toNat = 7 from rfl,
        show (Int64.toInt (8 : I64)).toNat = 8 from rfl,
        show (Int64.toInt (10 : I64)).toNat = 10 from rfl,
        hord, result_bind_ok]
    simp only [herr_t, ↓reduceIte, result_pure_eq]
  refine ⟨hparts, ?_⟩
  unfold iso_to_epoch; rw [hparts, result_bind_ok]; rfl

/-! ## Section 4: `tz_validate_name` Complete Security Proof -/

private def loopOutBool : LoopOut Bool Bool → Bool
  | .ret b => b
  | .done ss => !ss

private def tzBodyValidFrom (name : OdinString) (i : Nat) (segStart : Bool) : Prop :=
  (∀ j (hj : j < name.size), i ≤ j → name[j]'hj = (47 : U8) ∨ isTzAllowedChar (name[j]'hj) = true) ∧
  (∀ j (hj : j < name.size) (hj1 : j + 1 < name.size), i ≤ j →
    ¬(name[j]'hj = (46 : U8) ∧ name[j + 1]'hj1 = (46 : U8))) ∧
  (∀ j (hj : j < name.size) (hj1 : j + 1 < name.size), i ≤ j →
    ¬(name[j]'hj = (47 : U8) ∧ name[j + 1]'hj1 = (47 : U8))) ∧
  (∀ j (hj : j < name.size) (hj1 : j + 1 < name.size), i ≤ j →
    ¬(name[j]'hj = (47 : U8) ∧ name[j + 1]'hj1 = (46 : U8))) ∧
  (segStart = true → ∀ hi : i < name.size, name[i]'hi ≠ (47 : U8) ∧ name[i]'hi ≠ (46 : U8)) ∧
  (i = name.size → segStart = false) ∧
  (i < name.size → ∀ hlast : name.size - 1 < name.size, name[name.size - 1]'hlast ≠ (47 : U8))

private theorem isTzAllowedChar_excl (ch : U8) (h : isTzAllowedChar ch = true) :
    ch ≠ (92 : U8) ∧ ch ≠ (0 : U8) ∧ ch ≠ (58 : U8) ∧ ch ≠ (47 : U8) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> revert h <;> decide

private def tzValBody (name : OdinString) (i : I64) (__bst_78 : OdinBool) : Result (LoopStep OdinBool OdinBool) := do
  let mut seg_start : OdinBool := __bst_78
  let __init_79 : U8 := (← sliceGet (name) (i))
  let mut ch : U8 := __init_79
  if (((ch == (92 : U8)) || (ch == (0 : U8))) || (ch == (58 : U8))) then do
    return LoopStep.ret (false)
  if (ch == (47 : U8)) then do
    if seg_start then do
      return LoopStep.ret (false)
    let __asgn_80 : OdinBool := true
    seg_start := __asgn_80
    return LoopStep.cont seg_start
  if (seg_start && (ch == (46 : U8))) then do
    return LoopStep.ret (false)
  if (← (if (← (if (ch == (46 : U8)) then (do pure (decide (((i + (1 : I64)) < (← sliceLen (name)))))) else pure false)) then (do pure (((← sliceGet (name) ((i + (1 : I64)))) == (46 : U8)))) else pure false)) then do
    return LoopStep.ret (false)
  let __init_81 : OdinBool := (((((((((ch >= (65 : U8)) && (ch <= (90 : U8)))) || (((ch >= (97 : U8)) && (ch <= (122 : U8))))) || (((ch >= (48 : U8)) && (ch <= (57 : U8))))) || (ch == (95 : U8))) || (ch == (45 : U8))) || (ch == (43 : U8))) || (ch == (46 : U8)))
  let mut valid_ch : OdinBool := __init_81
  if (!(valid_ch)) then do
    return LoopStep.ret (false)
  let __asgn_82 : OdinBool := false
  seg_start := __asgn_82
  return LoopStep.cont seg_start

private theorem tzValBody_eval (name : OdinString) (hsize : name.size ≤ 128)
    (cur : Nat) (hcur_lt : cur < name.size) (segStart : Bool) :
    let ch := name[cur]'hcur_lt
    let isDotDot : Bool :=
      if h1 : cur + 1 < name.size then
        (ch == (46 : U8)) && (name[cur + 1]'h1 == (46 : U8))
      else false
    tzValBody name (Int64.ofInt (cur : Int)) segStart =
      if (((ch == (92 : U8)) || (ch == (0 : U8))) || (ch == (58 : U8))) then
        .ok (LoopStep.ret false)
      else if ch == (47 : U8) then
        if segStart then .ok (LoopStep.ret false) else .ok (LoopStep.cont true)
      else if segStart && (ch == (46 : U8)) then
        .ok (LoopStep.ret false)
      else if isDotDot then
        .ok (LoopStep.ret false)
      else if !isTzAllowedChar ch then
        .ok (LoopStep.ret false)
      else
        .ok (LoopStep.cont false) := by
  have hlen : sliceLen name = .ok (Int64.ofInt (name.size : Int)) := by
    unfold sliceLen
    have h : ¬((name.size : Int) > i64MaxInt) := by unfold i64MaxInt; omega
    simp [h]
  have hlen_i : (Int64.ofInt (name.size : Int)).toInt = (name.size : Int) :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hcur_i : (Int64.ofInt (cur : Int)).toInt = (cur : Int) :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hget : sliceGet name (Int64.ofInt (cur : Int)) = .ok (name[cur]'hcur_lt) := by
    unfold sliceGet; rw [hcur_i]
    have hnn : ¬((cur : Int) < 0) := by omega
    simp only [hnn, ↓reduceIte, Int.toNat_natCast, hcur_lt, ↓reduceDIte]
  have hcur1_i : (Int64.ofInt (cur : Int) + (1 : I64)).toInt = ((cur + 1 : Nat) : Int) := by
    change (Int64.ofInt (cur : Int) + Int64.ofInt 1).toInt = _
    rw [int64_add_ofInt]
    exact int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  unfold tzValBody
  rw [hget, result_bind_ok]
  generalize hch : name[cur]'hcur_lt = ch
  let isDotDot : Bool :=
    if h1 : cur + 1 < name.size then
      (ch == (46 : U8)) && (name[cur + 1]'h1 == (46 : U8))
    else false
  change (if (((ch == (92 : U8)) || (ch == (0 : U8))) || (ch == (58 : U8))) = true then pure (LoopStep.ret false)
    else if (ch == (47 : U8)) = true then
      if segStart = true then pure (LoopStep.ret false) else pure (LoopStep.cont true)
    else if (segStart && (ch == (46 : U8))) = true then pure (LoopStep.ret false)
    else do
      let b1 ← (if (ch == (46 : U8)) = true then
        do pure (decide (Int64.ofInt (cur : Int) + (1 : I64) < (← sliceLen name)))
      else pure false)
      let b2 ← (if b1 = true then
        do pure ((← sliceGet name (Int64.ofInt (cur : Int) + (1 : I64))) == (46 : U8))
      else pure false)
      if b2 = true then pure (LoopStep.ret false)
      else if (!isTzAllowedChar ch) = true then pure (LoopStep.ret false)
      else pure (LoopStep.cont false)) =
    (if (((ch == (92 : U8)) || (ch == (0 : U8))) || (ch == (58 : U8))) = true then .ok (LoopStep.ret false)
    else if (ch == (47 : U8)) = true then
      if segStart = true then .ok (LoopStep.ret false) else .ok (LoopStep.cont true)
    else if (segStart && (ch == (46 : U8))) = true then .ok (LoopStep.ret false)
    else if isDotDot = true then .ok (LoopStep.ret false)
    else if (!isTzAllowedChar ch) = true then .ok (LoopStep.ret false)
    else .ok (LoopStep.cont false))
  cases hbad3 : (((ch == (92 : U8)) || (ch == (0 : U8))) || (ch == (58 : U8)))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hslash : (ch == (47 : U8))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hsd : (segStart && (ch == (46 : U8)))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hdd_step :
            ((if (ch == (46 : U8)) = true then
                do pure (decide (Int64.ofInt (cur : Int) + (1 : I64) < (← sliceLen name)))
              else pure false) >>= fun b1 =>
              if b1 = true then
                do pure ((← sliceGet name (Int64.ofInt (cur : Int) + (1 : I64))) == (46 : U8))
              else pure false) = .ok isDotDot := by
          cases hdot : (ch == (46 : U8))
          · simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok, isDotDot, hdot, Bool.false_and]
            by_cases h1 : cur + 1 < name.size <;> simp [h1]
          · simp only [↓reduceIte, hlen, result_bind_ok, result_pure_eq]
            have hlt_iff : ((Int64.ofInt (cur : Int) + (1 : I64)) < Int64.ofInt (name.size : Int)) ↔
                cur + 1 < name.size := by
              rw [Int64.lt_iff_toInt_lt, hcur1_i, hlen_i]; omega
            by_cases h1 : cur + 1 < name.size
            · have h1' : decide ((Int64.ofInt (cur : Int) + (1 : I64)) < Int64.ofInt (name.size : Int)) = true :=
                decide_eq_true (hlt_iff.mpr h1)
              have hget1 : sliceGet name (Int64.ofInt (cur : Int) + (1 : I64)) = .ok (name[cur + 1]'h1) := by
                unfold sliceGet; rw [hcur1_i]
                have hnn : ¬(((cur + 1 : Nat) : Int) < 0) := by omega
                simp only [hnn, ↓reduceIte, Int.toNat_natCast, h1, ↓reduceDIte]
              simp only [h1', ↓reduceIte, hget1, result_bind_ok, result_pure_eq, isDotDot, h1, ↓reduceDIte, hdot, Bool.true_and]
            · have h1' : decide ((Int64.ofInt (cur : Int) + (1 : I64)) < Int64.ofInt (name.size : Int)) = false :=
                decide_eq_false (fun hc => h1 (hlt_iff.mp hc))
              simp only [h1', Bool.false_eq_true, ↓reduceIte, result_pure_eq, isDotDot, h1, ↓reduceDIte]
        rw [← result_bind_assoc, hdd_step, result_bind_ok]
        cases hdd : isDotDot
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases isTzAllowedChar ch <;> rfl
        · simp only [↓reduceIte, result_pure_eq]
      · simp only [↓reduceIte, result_pure_eq]
    · cases segStart <;> simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq]
  · simp only [↓reduceIte, result_pure_eq]

private theorem rangeLoopNat_tz_validate (name : OdinString) (hsize : name.size ≤ 128) :
    ∀ (rem : Nat) (cur : Nat) (segStart : Bool),
      cur + rem = name.size →
      ∃ res : LoopOut Bool Bool,
        rangeLoopNat (cur : Int) rem segStart (tzValBody name) = .ok res ∧
        (loopOutBool res = true ↔ tzBodyValidFrom name cur segStart) := by
  intro rem
  induction rem with
  | zero =>
    intro cur segStart hsum
    refine ⟨LoopOut.done segStart, rfl, ?_⟩
    dsimp only [loopOutBool]
    constructor
    · intro hns
      have hsf : segStart = false := by cases segStart <;> simp_all
      refine ⟨fun j hj hge => by omega, fun j hj _ hge => by omega,
              fun j hj _ hge => by omega, fun j hj _ hge => by omega,
              (fun hs _ => by rw [hsf] at hs; cases hs),
              fun _ => hsf, fun hlt => by omega⟩
    · intro hv
      rcases hv with ⟨_, _, _, _, _, hdone, _⟩
      have hsf := hdone (by omega)
      simp [hsf]
  | succ k ih =>
    intro cur segStart hsum
    have hcur_lt : cur < name.size := by omega
    let ch := name[cur]'hcur_lt
    let isDotDot : Bool :=
      if h1 : cur + 1 < name.size then
        (ch == (46 : U8)) && (name[cur + 1]'h1 == (46 : U8))
      else false
    have hbody := tzValBody_eval name hsize cur hcur_lt segStart
    change tzValBody name (Int64.ofInt (cur : Int)) segStart =
      (if (((ch == (92 : U8)) || (ch == (0 : U8))) || (ch == (58 : U8))) then
        .ok (LoopStep.ret false)
      else if ch == (47 : U8) then
        if segStart then .ok (LoopStep.ret false) else .ok (LoopStep.cont true)
      else if segStart && (ch == (46 : U8)) then
        .ok (LoopStep.ret false)
      else if isDotDot then
        .ok (LoopStep.ret false)
      else if !isTzAllowedChar ch then
        .ok (LoopStep.ret false)
      else
        .ok (LoopStep.cont false)) at hbody
    have hstep : rangeLoopNat (cur : Int) (k + 1) segStart (tzValBody name) =
        (tzValBody name (Int64.ofInt (cur : Int)) segStart >>= fun step =>
          match step with
          | .cont s' => rangeLoopNat ((cur + 1 : Nat) : Int) k s' (tzValBody name)
          | .brk s' => .ok (.done s')
          | .ret r => .ok (.ret r)) := by
      have hcast : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
      conv => lhs; unfold rangeLoopNat
      rw [hcast]
      cases tzValBody name (Int64.ofInt (cur : Int)) segStart with
      | ub e => rfl
      | ok step => cases step <;> rfl
    rw [hstep, hbody]
    cases hbad3 : (((ch == (92 : U8)) || (ch == (0 : U8))) || (ch == (58 : U8)))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hslash : (ch == (47 : U8))
      · have hslash_ne : ch ≠ (47 : U8) := beq_eq_false_iff_ne.mp hslash
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hsd : (segStart && (ch == (46 : U8)))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hdd : isDotDot
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hallow : isTzAllowedChar ch
            · simp only [Bool.not_false, ↓reduceIte, result_bind_ok]
              refine ⟨LoopOut.ret false, rfl, ?_⟩
              constructor
              · intro h; cases h
              · intro hv
                rcases hv.1 cur hcur_lt (by omega) with h1 | h2
                · exact absurd h1 hslash_ne
                · rw [hallow] at h2; cases h2
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_bind_ok]
              rcases ih (cur + 1) false (by omega) with ⟨res, hres, hiff⟩
              refine ⟨res, hres, ?_⟩
              rw [hiff]
              constructor
              · intro hv'
                rcases hv' with ⟨h1, h2, h3, h4, _, _, h7⟩
                refine ⟨?_, ?_, ?_, ?_, ?_, fun h => by omega, ?_⟩
                · intro j hj hge
                  by_cases heq : j = cur
                  · subst heq; right; exact hallow
                  · exact h1 j hj (by omega)
                · intro j hj hj1 hge
                  by_cases heq : j = cur
                  · subst heq; intro ⟨ha, hb⟩
                    have : isDotDot = true := by
                      dsimp only [isDotDot]; simp only [hj1, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq]
                      exact ⟨ha, hb⟩
                    rw [hdd] at this; cases this
                  · exact h2 j hj hj1 (by omega)
                · intro j hj hj1 hge
                  by_cases heq : j = cur
                  · subst heq; intro ⟨ha, _⟩; exact hslash_ne ha
                  · exact h3 j hj hj1 (by omega)
                · intro j hj hj1 hge
                  by_cases heq : j = cur
                  · subst heq; intro ⟨ha, _⟩; exact hslash_ne ha
                  · exact h4 j hj hj1 (by omega)
                · intro hs _
                  refine ⟨hslash_ne, ?_⟩
                  intro hdot
                  have : (segStart && (ch == (46 : U8))) = true := by
                    change (segStart && (name[cur]'hcur_lt == (46 : U8))) = true
                    simp [hs, hdot]
                  rw [hsd] at this; cases this
                · intro _ hlast
                  by_cases heq : cur + 1 = name.size
                  · have : name.size - 1 = cur := by omega
                    simp only [this]; exact hslash_ne
                  · exact h7 (by omega) hlast
              · intro hv
                rcases hv with ⟨h1, h2, h3, h4, _, _, h7⟩
                refine ⟨fun j hj hge => h1 j hj (by omega),
                        fun j hj hj1 hge => h2 j hj hj1 (by omega),
                        fun j hj hj1 hge => h3 j hj hj1 (by omega),
                        fun j hj hj1 hge => h4 j hj hj1 (by omega),
                        (fun hs _ => by cases hs),
                        fun _ => rfl,
                        fun _ hlast => h7 hcur_lt hlast⟩
          · simp only [↓reduceIte, result_bind_ok]
            refine ⟨LoopOut.ret false, rfl, ?_⟩
            constructor
            · intro h; cases h
            · intro hv
              dsimp only [isDotDot] at hdd
              by_cases h1 : cur + 1 < name.size
              · simp only [h1, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hdd
                exact False.elim (hv.2.1 cur hcur_lt h1 (by omega) hdd)
              · simp only [h1, ↓reduceDIte] at hdd; cases hdd
        · simp only [↓reduceIte, result_bind_ok]
          refine ⟨LoopOut.ret false, rfl, ?_⟩
          constructor
          · intro h; cases h
          · intro hv
            simp only [Bool.and_eq_true, beq_iff_eq] at hsd
            exact absurd hsd.2 (hv.2.2.2.2.1 hsd.1 hcur_lt).2
      · have hslash_eq : ch = (47 : U8) := beq_iff_eq.mp hslash
        simp only [↓reduceIte]
        cases segStart
        · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
          rcases ih (cur + 1) true (by omega) with ⟨res, hres, hiff⟩
          refine ⟨res, hres, ?_⟩
          rw [hiff]
          constructor
          · intro hv'
            rcases hv' with ⟨h1, h2, h3, h4, h5, h6, h7⟩
            have hcur_not_last : cur + 1 < name.size := by
              by_cases hlast : cur + 1 = name.size
              · have hsf := h6 hlast; cases hsf
              · omega
            have hnext_ne := h5 rfl hcur_not_last
            refine ⟨?_, ?_, ?_, ?_, (fun h _ => by cases h), fun h => by omega, ?_⟩
            · intro j hj hge
              by_cases heq : j = cur
              · subst heq; left; exact hslash_eq
              · exact h1 j hj (by omega)
            · intro j hj hj1 hge
              by_cases heq : j = cur
              · subst heq; intro ⟨hc, _⟩; change ch = (46 : U8) at hc; rw [hslash_eq] at hc; cases hc
              · exact h2 j hj hj1 (by omega)
            · intro j hj hj1 hge
              by_cases heq : j = cur
              · subst heq; intro ⟨_, hb⟩; exact hnext_ne.1 hb
              · exact h3 j hj hj1 (by omega)
            · intro j hj hj1 hge
              by_cases heq : j = cur
              · subst heq; intro ⟨_, hb⟩; exact hnext_ne.2 hb
              · exact h4 j hj hj1 (by omega)
            · intro _ hlast; exact h7 hcur_not_last hlast
          · intro hv
            rcases hv with ⟨h1, h2, h3, h4, _, _, h7⟩
            have hcur_not_last : cur + 1 < name.size := by
              by_cases hlast : cur + 1 = name.size
              · have hne := h7 hcur_lt (by omega)
                have heq_idx : name.size - 1 = cur := by omega
                simp only [heq_idx] at hne
                exact absurd hslash_eq hne
              · omega
            refine ⟨fun j hj hge => h1 j hj (by omega),
                    fun j hj hj1 hge => h2 j hj hj1 (by omega),
                    fun j hj hj1 hge => h3 j hj hj1 (by omega),
                    fun j hj hj1 hge => h4 j hj hj1 (by omega),
                    fun _ hi => ⟨fun h => h3 cur hcur_lt hcur_not_last (by omega) ⟨hslash_eq, h⟩,
                                 fun h => h4 cur hcur_lt hcur_not_last (by omega) ⟨hslash_eq, h⟩⟩,
                    fun _ => by omega,
                    fun _ hlast => h7 hcur_lt hlast⟩
        · simp only [↓reduceIte, result_bind_ok]
          refine ⟨LoopOut.ret false, rfl, ?_⟩
          constructor
          · intro h; cases h
          · intro hv; exact absurd hslash_eq (hv.2.2.2.2.1 rfl hcur_lt).1
    · simp only [↓reduceIte, result_bind_ok]
      refine ⟨LoopOut.ret false, rfl, ?_⟩
      constructor
      · intro h; cases h
      · intro hv
        rcases hv.1 cur hcur_lt (by omega) with hslash | hallow
        · change ch = (47 : U8) at hslash; rw [hslash] at hbad3; cases hbad3
        · have ⟨h1, h2, h3, _⟩ := isTzAllowedChar_excl ch hallow
          simp only [Bool.or_eq_true, beq_iff_eq] at hbad3
          rcases hbad3 with (h | h) | h
          · exact absurd h h1
          · exact absurd h h2
          · exact absurd h h3

/-- Theorem 12: Exact declarative characterization of `tz_validate_name` (total, zero UB)
for ALL `name : OdinString` with `name.size ≤ i64MaxInt`. -/
theorem tz_validate_name_spec (name : OdinString) (hs : (name.size : Int) ≤ i64MaxInt) :
    ∃ b : OdinBool, tz_validate_name name = .ok b ∧ (b = true ↔ tzNameValidProp name) := by
  have hlen : sliceLen name = .ok (Int64.ofInt (name.size : Int)) := by
    unfold sliceLen
    have h : ¬((name.size : Int) > i64MaxInt) := by omega
    simp [h]
  have hlen_i : (Int64.ofInt (name.size : Int)).toInt = (name.size : Int) :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) hs
  by_cases hsz : name.size = 0 ∨ name.size > 128
  · unfold tz_validate_name
    refine ⟨false, ?_, ?_⟩
    · rcases hsz with h0 | hbig
      · have heq0 : (Int64.ofInt (name.size : Int) == (0 : I64)) = true := by
          rw [h0]; rfl
        simp only [hlen, result_bind_ok, heq0, ↓reduceIte, result_pure_eq]
      · have hne0 : (Int64.ofInt (name.size : Int) == (0 : I64)) = false := by
          rw [beq_eq_false_iff_ne]; intro hc
          have : (Int64.ofInt (name.size : Int)).toInt = (0 : I64).toInt := congrArg Int64.toInt hc
          rw [hlen_i] at this; change (name.size : Int) = 0 at this; omega
        have hgt : Int64.ofInt (name.size : Int) > (128 : I64) := by
          rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hlen_i]; change (128 : Int) < (name.size : Int); omega
        simp only [hlen, result_bind_ok, hne0, Bool.false_eq_true, ↓reduceIte, hgt, decide_true, result_pure_eq]
    · constructor
      · intro h; cases h
      · intro hv; rcases hv with ⟨h1, h2, _⟩; omega
  · have hbounds : 1 ≤ name.size ∧ name.size ≤ 128 := by omega
    have hne0 : (Int64.ofInt (name.size : Int) == (0 : I64)) = false := by
      rw [beq_eq_false_iff_ne]; intro hc
      have : (Int64.ofInt (name.size : Int)).toInt = (0 : I64).toInt := congrArg Int64.toInt hc
      rw [hlen_i] at this; change (name.size : Int) = 0 at this; omega
    have hng128 : ¬(Int64.ofInt (name.size : Int) > (128 : I64)) := by
      rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hlen_i]; change ¬((128 : Int) < (name.size : Int)); omega
    have h0_lt : 0 < name.size := by omega
    have hget0 : sliceGet name (0 : I64) = .ok (name[0]'h0_lt) := by
      unfold sliceGet; simp [h0_lt]
    have htz_step :
        tz_validate_name name =
          (if (name[0]'h0_lt == (47 : U8) || name[0]'h0_lt == (92 : U8) || name[0]'h0_lt == (46 : U8)) then
            .ok false
          else do
            match ← rangeLoop (0 : I64) (Int64.ofInt (name.size : Int)) true (tzValBody name) with
            | .ret b => pure b
            | .done ss => pure (!ss)) := by
      unfold tz_validate_name
      have h1_eval :
          (sliceLen name >>= fun l =>
            if l == (0 : I64) then pure true else sliceLen name >>= fun l2 => pure (decide (l2 > (128 : I64)))) =
          .ok false := by
        simp only [hlen, result_bind_ok, hne0, Bool.false_eq_true, ↓reduceIte, hng128, decide_false, result_pure_eq]
      rw [← result_bind_assoc, h1_eval, result_bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h2_eval :
          ((sliceGet name (0 : I64) >>= fun c1 =>
              if c1 == (47 : U8) then pure true else sliceGet name (0 : I64) >>= fun c2 => pure (c2 == (92 : U8))) >>=
            fun b => if b then pure true else sliceGet name (0 : I64) >>= fun c3 => pure (c3 == (46 : U8))) =
          .ok (name[0]'h0_lt == (47 : U8) || name[0]'h0_lt == (92 : U8) || name[0]'h0_lt == (46 : U8)) := by
        rw [hget0, result_bind_ok]
        cases h1 : (name[0]'h0_lt == (47 : U8)) <;> cases h2 : (name[0]'h0_lt == (92 : U8)) <;>
          simp [hget0, h1, h2, result_bind_ok, result_pure_eq]
      rw [← result_bind_assoc, ← result_bind_assoc, h2_eval, result_bind_ok]
      cases (name[0]'h0_lt == (47 : U8) || name[0]'h0_lt == (92 : U8) || name[0]'h0_lt == (46 : U8))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlen_top :
            ((sliceLen name >>= fun l => rangeLoop (0 : I64) l true (tzValBody name)) >>= fun r =>
              match r with | .ret b => pure b | .done ss => pure (!ss)) =
            (rangeLoop (0 : I64) (Int64.ofInt (name.size : Int)) true (tzValBody name) >>= fun r =>
              match r with | .ret b => pure b | .done ss => pure (!ss)) := by
          rw [hlen, result_bind_ok]
        rw [← result_bind_assoc]
        exact hlen_top
      · simp only [↓reduceIte, result_pure_eq]
    rw [htz_step]
    by_cases hlead : name[0]'h0_lt = (47 : U8) ∨ name[0]'h0_lt = (92 : U8) ∨ name[0]'h0_lt = (46 : U8)
    · have hlead_t : (name[0]'h0_lt == (47 : U8) || name[0]'h0_lt == (92 : U8) || name[0]'h0_lt == (46 : U8)) = true := by
        rcases hlead with h1 | h2 | h3
        · simp [h1]
        · simp [h2]
        · simp [h3]
      refine ⟨false, by rw [hlead_t]; rfl, ?_⟩
      constructor
      · intro h; cases h
      · intro hv
        unfold tzNameValidProp at hv
        rcases hv with ⟨_, _, hlead_v, _, hchar_v, _, _, _⟩
        rcases hlead with h1 | h2 | h3
        · exact False.elim ((hlead_v h0_lt).1 h1)
        · rcases hchar_v 0 h0_lt with hs0 | ha0
          · rw [h2] at hs0; cases hs0
          · exact False.elim ((isTzAllowedChar_excl (name[0]'h0_lt) ha0).1 h2)
        · exact False.elim ((hlead_v h0_lt).2 h3)
    · have hne_sl : (name[0]'h0_lt == (47 : U8)) = false := beq_eq_false_iff_ne.mpr (fun h => hlead (Or.inl h))
      have hne_bs : (name[0]'h0_lt == (92 : U8)) = false := beq_eq_false_iff_ne.mpr (fun h => hlead (Or.inr (Or.inl h)))
      have hne_dt : (name[0]'h0_lt == (46 : U8)) = false := beq_eq_false_iff_ne.mpr (fun h => hlead (Or.inr (Or.inr h)))
      have hlead_f : (name[0]'h0_lt == (47 : U8) || name[0]'h0_lt == (92 : U8) || name[0]'h0_lt == (46 : U8)) = false := by
        simp [hne_sl, hne_bs, hne_dt]
      simp only [hlead_f, Bool.false_eq_true, ↓reduceIte]
      rcases rangeLoopNat_tz_validate name hbounds.2 name.size 0 true (by omega) with ⟨res, hres, hiff⟩
      have hloop_eq :
          rangeLoop (0 : I64) (Int64.ofInt (name.size : Int)) true (tzValBody name) = .ok res := by
        unfold rangeLoop
        have hlt0 : ((0 : Nat) : Int) < (name.size : Int) := by omega
        have hsub0 : ((name.size : Int) - (0 : I64).toInt).toNat = name.size := by
          change ((name.size : Int) - 0).toNat = name.size; omega
        have hcur0 : (0 : I64).toInt = ((0 : Nat) : Int) := rfl
        rw [hlen_i, hsub0, hcur0]
        simp only [hlt0, ↓reduceIte]
        exact hres
      rw [hloop_eq, result_bind_ok]
      have hfin_eq :
          (match res with | LoopOut.ret b => (pure b : Result OdinBool) | LoopOut.done ss => pure (!ss)) =
          .ok (loopOutBool res) := by
        cases res <;> rfl
      refine ⟨loopOutBool res, hfin_eq, ?_⟩
      · rw [hiff]
        constructor
        · intro hv
          rcases hv with ⟨h1, h2, h3, h4, h5, _, h7⟩
          exact ⟨hbounds.1, hbounds.2, h5 rfl, h7 h0_lt,
                 fun i hi => h1 i hi (by omega),
                 fun i hi => h3 i (by omega) hi (by omega),
                 fun i hi => h4 i (by omega) hi (by omega),
                 fun i hi => h2 i (by omega) hi (by omega)⟩
        · intro hv
          rcases hv with ⟨_, _, hlead_v, hlast_v, hchar_v, hss_v, hsd_v, hdd_v⟩
          exact ⟨fun j hj _ => hchar_v j hj,
                 fun j hj hj1 _ => hdd_v j hj1,
                 fun j hj hj1 _ => hss_v j hj1,
                 fun j hj hj1 _ => hsd_v j hj1,
                 fun _ hi => hlead_v hi,
                 fun h => by omega,
                 fun _ hlast => hlast_v hlast⟩

/-- Theorem 13: Path-traversal & character-set security guarantees of `tz_validate_name`,
plus golden IANA valid names and adversarial path-traversal rejection vectors. -/
theorem tz_validate_name_security_and_vectors :
    (∀ name : OdinString, (name.size : Int) ≤ i64MaxInt →
      tz_validate_name name = .ok true →
      1 ≤ name.size ∧ name.size ≤ 128 ∧
      (∀ i (hi : i < name.size),
        name[i]'hi ≠ (0 : U8) ∧ name[i]'hi ≠ (92 : U8) ∧ name[i]'hi ≠ (58 : U8) ∧ (name[i]'hi).toNat < 128) ∧
      (∀ h0 : 0 < name.size, name[0]'h0 ≠ (47 : U8) ∧ name[0]'h0 ≠ (46 : U8)) ∧
      (∀ hlast : name.size - 1 < name.size, name[name.size - 1]'hlast ≠ (47 : U8)) ∧
      (∀ i (hi : i < name.size) (hi1 : i + 1 < name.size), ¬(name[i]'hi = (46 : U8) ∧ name[i + 1]'hi1 = (46 : U8))) ∧
      (∀ i (hi : i < name.size) (hi1 : i + 1 < name.size), ¬(name[i]'hi = (47 : U8) ∧ name[i + 1]'hi1 = (47 : U8))) ∧
      (∀ i (hi : i < name.size) (hi1 : i + 1 < name.size), ¬(name[i]'hi = (47 : U8) ∧ name[i + 1]'hi1 = (46 : U8)))) ∧
    (tz_validate_name (asciiStr "UTC") = .ok true ∧
     tz_validate_name (asciiStr "America/New_York") = .ok true ∧
     tz_validate_name (asciiStr "America/Argentina/Buenos_Aires") = .ok true ∧
     tz_validate_name (asciiStr "Etc/GMT+5") = .ok true ∧
     tz_validate_name (asciiStr "Etc/GMT-12") = .ok true ∧
     tz_validate_name (asciiStr "") = .ok false ∧
     tz_validate_name (asciiStr "/etc/passwd") = .ok false ∧
     tz_validate_name (asciiStr "../UTC") = .ok false ∧
     tz_validate_name (asciiStr "America/../UTC") = .ok false ∧
     tz_validate_name (asciiStr "America/./UTC") = .ok false ∧
     tz_validate_name (asciiStr "America//New_York") = .ok false ∧
     tz_validate_name (asciiStr "America/New_York/") = .ok false ∧
     tz_validate_name (asciiStr "America\\New_York") = .ok false ∧
     tz_validate_name (#[(85 : U8), (84 : U8), (67 : U8), (0 : U8)]) = .ok false ∧
     tz_validate_name (asciiStr "C:UTC") = .ok false) := by
  constructor
  · intro name hs hok
    rcases tz_validate_name_spec name hs with ⟨b, hb, hiff⟩
    rw [hb] at hok
    have hbt : b = true := Result.ok.inj hok
    rcases hiff.mp hbt with ⟨h1, h2, hlead, hlast, hchar, hss, hsd, hdd⟩
    refine ⟨h1, h2, ?_, hlead, hlast,
      fun i _ hi1 => hdd i hi1, fun i _ hi1 => hss i hi1, fun i _ hi1 => hsd i hi1⟩
    intro i hi
    rcases hchar i hi with hslash | hallow
    · rw [hslash]; decide
    · have ⟨he1, he2, he3, _⟩ := isTzAllowedChar_excl (name[i]'hi) hallow
      have hascii : (name[i]'hi).toNat < 128 := by
        unfold isTzAllowedChar at hallow
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le] at hallow
        rcases hallow with (((((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | h) | h) | h) | h
        · have := UInt8.le_iff_toNat_le.mp h; change (name[i]'hi).toNat ≤ 90 at this; omega
        · have := UInt8.le_iff_toNat_le.mp h; change (name[i]'hi).toNat ≤ 122 at this; omega
        · have := UInt8.le_iff_toNat_le.mp h; change (name[i]'hi).toNat ≤ 57 at this; omega
        · rw [h]; decide
        · rw [h]; decide
        · rw [h]; decide
        · rw [h]; decide
      exact ⟨he2, he1, he3, hascii⟩
  · decide

/-! ## Section 5: POSIX DST / RRule Engine (`rrule_transition_utc` & `tz_rrule_offset`) -/

private theorem u8_to_i8_of_lt128 (x : U8) (h : x.toNat < 128) :
    u8ToI8 x = Int8.ofInt (x.toNat : Int) := by
  apply Int8.toBitVec_inj.mp
  unfold u8ToI8
  apply BitVec.eq_of_toNat_eq
  change x.toNat = (BitVec.ofInt 8 (x.toNat : Int)).toNat
  rw [BitVec.toNat_ofInt]
  have hmod : (x.toNat : Int) % ((2 ^ 8 : Nat) : Int) = (x.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  omega

private theorem u16_to_i64_toInt (x : U16) : (u16ToI64 x).toInt = (x.toNat : Int) := by
  unfold u16ToI64
  have hlt : x.toNat < 65536 := x.toNat_lt
  change (Int64.ofInt (x.toNat : Int)).toInt = (x.toNat : Int)
  exact int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)

private theorem hinnant_month_day_shift (y m d : Int)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    hinnantDaysFromCivil y m d = hinnantDaysFromCivil y m 1 + (d - 1) := by
  rw [← reingold_eq_hinnant y m d hm1 hm2, ← reingold_eq_hinnant y m 1 hm1 hm2]
  omega

/-- Theorem 14: Exact closed-form specification of `rrule_transition_utc` for all 3 POSIX
`TZ_Date_Kind` variants (`.Month_Week_Day`, `.No_Leap`, `.Leap`), plus calendar validity and
exact target-weekday / last-occurrence guarantees for `.Month_Week_Day` (`Mm.w.d`). -/
theorem rrule_transition_utc_spec (y : Int) (td : OdinDatetimeTZTransitionDate) (activeOff : I64)
    (hy : safeRruleYear y) (htd : validTransitionDate td)
    (hoff : -604800 ≤ activeOff.toInt ∧ activeOff.toInt ≤ 604800) :
    rrule_transition_utc (Int64.ofInt y) td activeOff =
      .ok (Int64.ofInt (rruleTransitionUtcSpec y td activeOff.toInt)) ∧
    (td.type = .Month_Week_Day →
      let d := rruleMwdDay y td.month.toNat td.week.toNat td.day.toNat
      1 ≤ d ∧ d ≤ gregorianDaysInMonth y td.month.toNat ∧
      (hinnantDaysFromCivil y td.month.toNat d + 719163) % 7 = (td.day.toNat : Int) ∧
      (td.week.toNat = 5 → d + 7 > gregorianDaysInMonth y td.month.toNat)) := by
  rcases hy with ⟨hy_lo, hy_hi⟩
  rcases htd with ⟨ht_lo, ht_hi, htd_k⟩
  have hy_i : (Int64.ofInt y).toInt = y :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hhy_lo : -25252734927766552 ≤ y := by omega
  have hhy_hi : y ≤ 25252734927766552 := by omega
  have hord_small : ∀ m d : Int, isValidGregorianDate y m d →
      -40000000000000 ≤ hinnantDaysFromCivil y m d ∧ hinnantDaysFromCivil y m d ≤ 40000000000000 := by
    intro m d hv
    have hre := reingold_eq_hinnant y m d hv.1 hv.2.1
    have hdim := (gregorianDaysInMonth_bounds y m hv.1 hv.2.1).2
    simp only [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 4),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 12),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 100),
               fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 400)] at hre
    have hd_le := hv.2.2.2
    have hd_b : 1 ≤ d ∧ d ≤ 31 := ⟨hv.2.2.1, by omega⟩
    have hm_b : 1 ≤ m ∧ m ≤ 12 := ⟨hv.1, hv.2.1⟩
    have hmon_b : 0 ≤ (367 * m - 362) / 12 ∧ (367 * m - 362) / 12 ≤ 366 := by omega
    cases hly : isGregorianLeapYear y <;> simp [hly] at hre <;> omega
  have hfin : ∀ days : Int,
      ((Int64.ofInt (days + 719163) - (719163 : I64)) * (86400 : I64) + td.time - activeOff) =
      Int64.ofInt (days * 86400 + td.time.toInt - activeOff.toInt) := by
    intro days
    calc (Int64.ofInt (days + 719163) - (719163 : I64)) * (86400 : I64) + td.time - activeOff
      _ = (Int64.ofInt (days + 719163) - Int64.ofInt 719163) * Int64.ofInt 86400 +
          Int64.ofInt td.time.toInt - Int64.ofInt activeOff.toInt := by
            rw [int64_ofInt_toInt_eq td.time, int64_ofInt_toInt_eq activeOff]; rfl
      _ = Int64.ofInt (((days + 719163 - 719163) * 86400 + td.time.toInt) - activeOff.toInt) := by
            rw [int64_sub_ofInt, int64_mul_ofInt, int64_add_ofInt, int64_sub_ofInt]
      _ = Int64.ofInt (days * 86400 + td.time.toInt - activeOff.toInt) := by congr 1; omega
  cases htype : td.type
  · -- Case .No_Leap
    rw [htype] at htd_k
    rcases htd_k with ⟨hd1, hd365⟩
    refine ⟨?_, fun h => by cases h⟩
    unfold rrule_transition_utc rruleTransitionUtcSpec
    simp only [htype, beq_self_eq_true, reduceCtorEq, Bool.false_eq_true, ↓reduceIte]
    have hleap_eq : odinDatetimeIsLeapYearI64 (Int64.ofInt y) = isGregorianLeapYear y := by
      unfold odinDatetimeIsLeapYearI64; rw [hy_i, leap_year_eq]
    have hd_ge60 : decide (td.day >= (60 : U16)) = decide (td.day.toNat ≥ 60) := by
      simp [ge_iff_le, UInt16.le_iff_toNat_le]
    have hv11 : isValidGregorianDate y 1 1 := by unfold isValidGregorianDate gregorianDaysInMonth; simp
    have hi8_1 : (1 : I8) = Int8.ofInt 1 := rfl
    have hjan1 : odinDatetimeUnsafeDateToOrdinal { year := Int64.ofInt y, month := (1 : I8), day := (1 : I8) } =
        Int64.ofInt (hinnantDaysFromCivil y 1 1 + 719163) := by
      rw [hi8_1]; exact unsafe_date_to_ordinal_exact hhy_lo hhy_hi hv11
    have hu16 : u16ToI64 td.day = Int64.ofInt (td.day.toNat : Int) :=
      int64_eq_of_toInt_eq (by rw [u16_to_i64_toInt, int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)])
    rw [hleap_eq, hd_ge60, hjan1, hu16]
    have h1_i64 : (1 : I64) = Int64.ofInt 1 := rfl
    have hsub1 : Int64.ofInt (td.day.toNat : Int) - (1 : I64) = Int64.ofInt ((td.day.toNat : Int) - 1) := by
      rw [h1_i64]; exact int64_sub_ofInt _ 1
    cases hly : isGregorianLeapYear y <;> by_cases h60 : td.day.toNat ≥ 60
    · simp only [hly, h60, decide_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, result_pure_eq]
      rw [hsub1, int64_add_ofInt]
      have heq : Int64.ofInt (hinnantDaysFromCivil y 1 1 + 719163 + ((td.day.toNat : Int) - 1)) =
          Int64.ofInt ((hinnantDaysFromCivil y 1 1 + ((td.day.toNat : Int) - 1)) + 719163) := by congr 1; omega
      rw [heq]; exact congrArg Result.ok (hfin _)
    · simp only [hly, h60, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, result_pure_eq]
      rw [hsub1, int64_add_ofInt]
      have heq : Int64.ofInt (hinnantDaysFromCivil y 1 1 + 719163 + ((td.day.toNat : Int) - 1)) =
          Int64.ofInt ((hinnantDaysFromCivil y 1 1 + ((td.day.toNat : Int) - 1)) + 719163) := by congr 1; omega
      rw [heq]; exact congrArg Result.ok (hfin _)
    · simp only [hly, h60, decide_true, Bool.and_true, ↓reduceIte, result_pure_eq]
      have hadd1 : Int64.ofInt (td.day.toNat : Int) - (1 : I64) + (1 : I64) =
          Int64.ofInt ((td.day.toNat : Int) - 1 + 1) := by
        rw [hsub1, h1_i64]; exact int64_add_ofInt _ 1
      rw [hadd1, int64_add_ofInt]
      have heq : Int64.ofInt (hinnantDaysFromCivil y 1 1 + 719163 + ((td.day.toNat : Int) - 1 + 1)) =
          Int64.ofInt ((hinnantDaysFromCivil y 1 1 + ((td.day.toNat : Int) - 1 + 1)) + 719163) := by congr 1; omega
      rw [heq]; exact congrArg Result.ok (hfin _)
    · simp only [hly, h60, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, result_pure_eq]
      rw [hsub1, int64_add_ofInt]
      have heq : Int64.ofInt (hinnantDaysFromCivil y 1 1 + 719163 + ((td.day.toNat : Int) - 1)) =
          Int64.ofInt ((hinnantDaysFromCivil y 1 1 + ((td.day.toNat : Int) - 1)) + 719163) := by congr 1; omega
      rw [heq]; exact congrArg Result.ok (hfin _)
  · -- Case .Leap
    rw [htype] at htd_k
    refine ⟨?_, fun h => by cases h⟩
    unfold rrule_transition_utc rruleTransitionUtcSpec
    simp only [htype, beq_self_eq_true, reduceCtorEq, Bool.false_eq_true, ↓reduceIte]
    have hv11 : isValidGregorianDate y 1 1 := by unfold isValidGregorianDate gregorianDaysInMonth; simp
    have hi8_1 : (1 : I8) = Int8.ofInt 1 := rfl
    have hjan1 : odinDatetimeUnsafeDateToOrdinal { year := Int64.ofInt y, month := (1 : I8), day := (1 : I8) } =
        Int64.ofInt (hinnantDaysFromCivil y 1 1 + 719163) := by
      rw [hi8_1]; exact unsafe_date_to_ordinal_exact hhy_lo hhy_hi hv11
    have hu16 : u16ToI64 td.day = Int64.ofInt (td.day.toNat : Int) :=
      int64_eq_of_toInt_eq (by rw [u16_to_i64_toInt, int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)])
    rw [hjan1, hu16, int64_add_ofInt]
    have heq_ord :
        Int64.ofInt (hinnantDaysFromCivil y 1 1 + 719163 + (td.day.toNat : Int)) =
          Int64.ofInt ((hinnantDaysFromCivil y 1 1 + (td.day.toNat : Int)) + 719163) := by
      congr 1; omega
    rw [heq_ord]
    exact congrArg Result.ok (hfin (hinnantDaysFromCivil y 1 1 + (td.day.toNat : Int)))
  · -- Case .Month_Week_Day
    rw [htype] at htd_k
    rcases htd_k with ⟨hm1, hm12, hw1, hw5, hdow6⟩
    have hv_first : isValidGregorianDate y td.month.toNat 1 := by
      have hb := gregorianDaysInMonth_bounds y td.month.toNat (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hdim_b := gregorianDaysInMonth_bounds y td.month.toNat (by omega) (by omega)
    let firstOrd : Int := hinnantDaysFromCivil y td.month.toNat 1 + 719163
    let firstDow : Int := firstOrd % 7
    have hfdow_b : 0 ≤ firstDow ∧ firstDow ≤ 6 := by omega
    let deltaInt : Int := ((td.day.toNat : Int) - firstDow + 7) % 7
    have hdelta_b : 0 ≤ deltaInt ∧ deltaInt ≤ 6 := by omega
    let day0 : Int := 1 + deltaInt + ((td.week.toNat : Int) - 1) * 7
    let dimInt : Int := gregorianDaysInMonth y td.month.toNat
    let dayFinal : Int := if day0 > dimInt then day0 - 7 else day0
    have hmwd_eq : rruleMwdDay y td.month.toNat td.week.toNat td.day.toNat = dayFinal := by
      unfold rruleMwdDay
      dsimp only
      rw [fmod_pos_eq_emod _ _ (by omega : (0 : Int) ≤ 7)]
    have hday_props :
        1 ≤ dayFinal ∧ dayFinal ≤ dimInt ∧
        (hinnantDaysFromCivil y td.month.toNat dayFinal + 719163) % 7 = (td.day.toNat : Int) ∧
        (td.week.toNat = 5 → dayFinal + 7 > dimInt) := by
      have hshift := hinnant_month_day_shift y td.month.toNat dayFinal (by omega) (by omega)
      by_cases hgt : day0 > dimInt
      · simp only [dayFinal, hgt, ↓reduceIte] at hshift ⊢
        refine ⟨by omega, by omega, ?_, fun _ => by omega⟩
        rw [hshift]; omega
      · simp only [dayFinal, hgt, ↓reduceIte] at hshift ⊢
        refine ⟨by omega, by omega, ?_, fun hw => by omega⟩
        rw [hshift]; omega
    refine ⟨?_, fun _ => by rw [hmwd_eq]; exact hday_props⟩
    unfold rrule_transition_utc rruleTransitionUtcSpec
    simp only [htype, beq_self_eq_true, ↓reduceIte]
    have hm_i8 : u8ToI8 td.month = Int8.ofInt (td.month.toNat : Int) := u8_to_i8_of_lt128 td.month (by omega)
    have hi8_1 : (1 : I8) = Int8.ofInt 1 := rfl
    have hfirst_ord : odinDatetimeUnsafeDateToOrdinal
        { year := Int64.ofInt y, month := u8ToI8 td.month, day := (1 : I8) } = Int64.ofInt firstOrd := by
      rw [hm_i8, hi8_1]; exact unsafe_date_to_ordinal_exact hhy_lo hhy_hi hv_first
    have hfirst_b := hord_small td.month.toNat 1 hv_first
    have hfirst_toInt : (Int64.ofInt firstOrd).toInt = firstOrd :=
      int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    have hdow_eval : i8ToI64 (odinDatetimeDayOfWeek (Int64.ofInt firstOrd)) = Int64.ofInt firstDow := by
      unfold odinDatetimeDayOfWeek
      rw [hfirst_toInt, fmod_pos_eq_emod _ _ (by omega : (0 : Int) ≤ 7)]
      exact i8_to_i64_ofInt (by omega) (by omega)
    have hu16 : u16ToI64 td.day = Int64.ofInt (td.day.toNat : Int) :=
      int64_eq_of_toInt_eq (by rw [u16_to_i64_toInt, int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)])
    have hrem_eval :
        i64Rem (u16ToI64 td.day - i8ToI64 (odinDatetimeDayOfWeek (Int64.ofInt firstOrd)) + (7 : I64)) (7 : I64) =
        .ok (Int64.ofInt deltaInt) := by
      rw [hu16, hdow_eval]
      change i64Rem (Int64.ofInt (td.day.toNat : Int) - Int64.ofInt firstDow + Int64.ofInt 7) (7 : I64) = _
      rw [int64_sub_ofInt, int64_add_ofInt]
      unfold i64Rem
      have hnum_toInt : (Int64.ofInt ((td.day.toNat : Int) - firstDow + 7)).toInt = (td.day.toNat : Int) - firstDow + 7 :=
        int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
      have h7_ne0 : ((7 : I64) == (0 : I64)) = false := rfl
      have h7i : (7 : I64).toInt = 7 := rfl
      simp only [h7_ne0, Bool.false_eq_true, ↓reduceIte, hnum_toInt, h7i]
      have hnem1 : ((td.day.toNat : Int) - firstDow + 7 == i64MinInt && (7 : Int) == -1) = false := by
        simp
      simp only [hnem1, Bool.false_eq_true, ↓reduceIte]
      have htmod : Int.tmod ((td.day.toNat : Int) - firstDow + 7) 7 = deltaInt := by
        rw [Int.tmod_eq_emod]
        have hnn : 0 ≤ (td.day.toNat : Int) - firstDow + 7 := by omega
        simp [hnn, deltaInt]
      rw [htmod]
    have hldm : odinDatetimeLastDayOfMonth (Int64.ofInt y) (u8ToI8 td.month) =
        .ok (Int8.ofInt dimInt, (0 : I64)) := by
      rw [hm_i8]
      unfold odinDatetimeLastDayOfMonth
      rw [hy_i, int8_toInt_ofInt_bounds (by omega) (by omega)]
      have hy_ok : ¬(y < -25252734927766552 ∨ y > 25252734927766552) := by omega
      have hm_ok : ¬((td.month.toNat : Int) < 1 ∨ (td.month.toNat : Int) > 12) := by omega
      simp only [hy_ok, hm_ok, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]
      rw [month_days_eq y td.month.toNat (by omega) (by omega)]
    have hu8_wk : u8ToI64 td.week = Int64.ofInt (td.week.toNat : Int) :=
      int64_eq_of_toInt_eq (by rw [u8_to_i64_toInt, int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)])
    have hday0_eq : (1 : I64) + Int64.ofInt deltaInt + (u8ToI64 td.week - (1 : I64)) * (7 : I64) = Int64.ofInt day0 := by
      rw [hu8_wk]
      change Int64.ofInt 1 + Int64.ofInt deltaInt + (Int64.ofInt (td.week.toNat : Int) - Int64.ofInt 1) * Int64.ofInt 7 = _
      rw [int64_add_ofInt, int64_sub_ofInt, int64_mul_ofInt, int64_add_ofInt]
    have hdim_i64 : i8ToI64 (Int8.ofInt dimInt) = Int64.ofInt dimInt := i8_to_i64_ofInt (by omega) (by omega)
    have hgt_iff : (Int64.ofInt day0 > Int64.ofInt dimInt) ↔ day0 > dimInt := by
      rw [gt_iff_lt, Int64.lt_iff_toInt_lt,
          int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega),
          int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
    rw [hfirst_ord, hrem_eval, result_bind_ok, hldm, result_bind_ok, hday0_eq, hdim_i64]
    have hshift := hinnant_month_day_shift y td.month.toNat dayFinal (by omega) (by omega)
    rw [hmwd_eq]
    by_cases hgt : day0 > dimInt
    · have hgt' := hgt_iff.mpr hgt
      simp only [hgt', ↓reduceIte, result_pure_eq]
      change Result.ok (((Int64.ofInt firstOrd + (Int64.ofInt day0 - Int64.ofInt 7 - Int64.ofInt 1)) - (719163 : I64)) * (86400 : I64) + td.time - activeOff) = _
      rw [int64_sub_ofInt, int64_sub_ofInt, int64_add_ofInt]
      have hday_val : dayFinal = day0 - 7 := by simp [dayFinal, hgt]
      have heq_ord : Int64.ofInt (firstOrd + (day0 - 7 - 1)) = Int64.ofInt (hinnantDaysFromCivil y td.month.toNat dayFinal + 719163) := by
        congr 1; rw [hshift, hday_val]; dsimp only [firstOrd]; omega
      rw [heq_ord]; exact congrArg Result.ok (hfin (hinnantDaysFromCivil y td.month.toNat dayFinal))
    · have hgt' : ¬(Int64.ofInt day0 > Int64.ofInt dimInt) := fun hc => hgt (hgt_iff.mp hc)
      simp only [hgt', ↓reduceIte, result_pure_eq]
      change Result.ok (((Int64.ofInt firstOrd + (Int64.ofInt day0 - Int64.ofInt 1)) - (719163 : I64)) * (86400 : I64) + td.time - activeOff) = _
      rw [int64_sub_ofInt, int64_add_ofInt]
      have hday_val : dayFinal = day0 := by simp [dayFinal, hgt]
      have heq_ord : Int64.ofInt (firstOrd + (day0 - 1)) = Int64.ofInt (hinnantDaysFromCivil y td.month.toNat dayFinal + 719163) := by
        congr 1; rw [hshift, hday_val]; dsimp only [firstOrd]; omega
      rw [heq_ord]; exact congrArg Result.ok (hfin (hinnantDaysFromCivil y td.month.toNat dayFinal))

/-- Theorem 15: Exact specification of `tz_rrule_offset` for both non-DST and DST POSIX rules
(northern and southern hemisphere), plus concrete IANA DST transition proofs for
`America/New_York`, `Australia/Sydney`, and `Asia/Kolkata`. -/
theorem tz_rrule_offset_spec :
    (∀ rrule : OdinDatetimeTZRRule, ∀ epoch : I64,
      rrule.has_dst = false →
      tz_rrule_offset rrule epoch = .ok (i64ToI32 rrule.std_offset)) ∧
    (∀ rrule : OdinDatetimeTZRRule, ∀ epoch : I64,
      rrule.has_dst = true →
      validTransitionDate rrule.std_date →
      validTransitionDate rrule.dst_date →
      -50400 ≤ rrule.std_offset.toInt ∧ rrule.std_offset.toInt ≤ 50400 →
      -50400 ≤ rrule.dst_offset.toInt ∧ rrule.dst_offset.toInt ≤ 50400 →
      -3000000000000000000 ≤ epoch.toInt ∧ epoch.toInt ≤ 3000000000000000000 →
      tz_rrule_offset rrule epoch = .ok (Int32.ofInt (tzRruleOffsetSpec rrule epoch.toInt)) ∧
      (tzRruleOffsetSpec rrule epoch.toInt = rrule.std_offset.toInt ∨
       tzRruleOffsetSpec rrule epoch.toInt = rrule.dst_offset.toInt)) ∧
    -- Concrete real-world IANA DST boundary checks (2024):
    -- America/New_York: 2024-03-10T06:59:59Z (EST -18000) -> 07:00:00Z (EDT -14400)
    (tz_rrule_offset rruleAmericaNewYork (1710053999 : I64) = .ok (-18000 : I32) ∧
     tz_rrule_offset rruleAmericaNewYork (1710054000 : I64) = .ok (-14400 : I32) ∧
    -- America/New_York: 2024-11-03T05:59:59Z (EDT -14400) -> 06:00:00Z (EST -18000)
     tz_rrule_offset rruleAmericaNewYork (1730613599 : I64) = .ok (-14400 : I32) ∧
     tz_rrule_offset rruleAmericaNewYork (1730613600 : I64) = .ok (-18000 : I32) ∧
    -- Australia/Sydney (Southern Hemisphere): Jan 1 2024 = AEDT (+39600), Jul 1 2024 = AEST (+36000)
     tz_rrule_offset rruleAustraliaSydney (1704067200 : I64) = .ok (39600 : I32) ∧
     tz_rrule_offset rruleAustraliaSydney (1719792000 : I64) = .ok (36000 : I32) ∧
    -- Asia/Kolkata (non-DST +05:30 = +19800 year-round)
     tz_rrule_offset rruleAsiaKolkata (1704067200 : I64) = .ok (19800 : I32) ∧
     tz_rrule_offset rruleAsiaKolkata (1719792000 : I64) = .ok (19800 : I32)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro rrule epoch hnodst
    unfold tz_rrule_offset; simp [hnodst, result_pure_eq]
  · intro rrule epoch hdst hstd_td hdst_td hstd_off hdst_off hepoch
    unfold tz_rrule_offset tzRruleOffsetSpec
    simp only [hdst, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [floor_div_86400 epoch, result_bind_ok]
    let daysInt := Int.fdiv epoch.toInt 86400
    have hdays_b : -35000000000000 ≤ daysInt ∧ daysInt ≤ 35000000000000 := by
      dsimp only [daysInt]
      rw [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 86400)]
      omega
    have hdays_safe : safeCivilDay daysInt := ⟨by unfold i64MinInt; omega, by omega⟩
    have hdays_toInt : (Int64.ofInt daysInt).toInt = daysInt :=
      int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    have hcfd := civil_from_days_eq_hinnant (Int64.ofInt daysInt) (by rw [hdays_toInt]; exact hdays_safe)
    rw [hdays_toInt] at hcfd
    have hspec_d := hinnant_civil_from_days_spec daysInt
    have hyb_d := hinnant_civil_year_bounds hdays_safe
    generalize hc : hinnantCivilFromDays daysInt = res at hcfd hspec_d hyb_d ⊢
    rcases res with ⟨y, m, d⟩
    rcases hspec_d with ⟨hv, hdays_eq⟩
    have hy_rrule : safeRruleYear y := by
      have hre := reingold_eq_hinnant y m d hv.1 hv.2.1
      have hdim := (gregorianDaysInMonth_bounds y m hv.1 hv.2.1).2
      simp only [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 4),
                 fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 12),
                 fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 100),
                 fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 400)] at hre
      have hd_le := hv.2.2.2
      have hd_b : 1 ≤ d ∧ d ≤ 31 := ⟨hv.2.2.1, by omega⟩
      have hm_b : 1 ≤ m ∧ m ≤ 12 := ⟨hv.1, hv.2.1⟩
      have hy_b : -100000000000 ≤ y ∧ y ≤ 100000000000 := by
        cases hly : isGregorianLeapYear y <;> simp [hly] at hre <;> omega
      exact hy_b
    have hdt_eq : odinDatetimeUnsafeOrdinalToDate (Int64.ofInt daysInt + (719163 : I64)) =
        { year := Int64.ofInt y, month := Int8.ofInt m, day := Int8.ofInt d } := by
      change odinDatetimeUnsafeOrdinalToDate (Int64.ofInt daysInt + Int64.ofInt 719163) = _
      rw [int64_add_ofInt, ← hdays_eq]
      exact unsafe_ordinal_to_date_inv hyb_d.1 hyb_d.2 hv
    rw [hdt_eq]
    dsimp only
    have hstart := (rrule_transition_utc_spec y rrule.std_date rrule.std_offset hy_rrule hstd_td
      ⟨by omega, by omega⟩).1
    have hend := (rrule_transition_utc_spec y rrule.dst_date rrule.dst_offset hy_rrule hdst_td
      ⟨by omega, by omega⟩).1
    rw [hstart, result_bind_ok, hend, result_bind_ok]
    -- Show startUtc and endUtc fit in i64 so comparisons match exact Int comparisons
    have hspec_bounds : ∀ td : OdinDatetimeTZTransitionDate, ∀ off : Int,
        validTransitionDate td → -50400 ≤ off ∧ off ≤ 50400 →
        i64MinInt ≤ rruleTransitionUtcSpec y td off ∧ rruleTransitionUtcSpec y td off ≤ i64MaxInt := by
      intro td off htd hoff
      have hday_bound : ∀ y0 m0 d0 : Int, safeRruleYear y0 → isValidGregorianDate y0 m0 d0 →
          -40000000000000 ≤ hinnantDaysFromCivil y0 m0 d0 ∧ hinnantDaysFromCivil y0 m0 d0 ≤ 40000000000000 := by
        intro y0 m0 d0 hy0 hv0
        rcases hy0 with ⟨hy0_lo, hy0_hi⟩
        have hre := reingold_eq_hinnant y0 m0 d0 hv0.1 hv0.2.1
        have hdim := (gregorianDaysInMonth_bounds y0 m0 hv0.1 hv0.2.1).2
        simp only [fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 4),
                   fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 12),
                   fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 100),
                   fdiv_pos_eq_ediv _ _ (by omega : (0 : Int) ≤ 400)] at hre
        have hd_le := hv0.2.2.2
        have hd_b : 1 ≤ d0 ∧ d0 ≤ 31 := ⟨hv0.2.2.1, by omega⟩
        have hm_b : 1 ≤ m0 ∧ m0 ≤ 12 := ⟨hv0.1, hv0.2.1⟩
        have hmon_b : 0 ≤ (367 * m0 - 362) / 12 ∧ (367 * m0 - 362) / 12 ≤ 366 := by omega
        cases hly : isGregorianLeapYear y0 <;> simp [hly] at hre <;> omega
      rcases htd with ⟨ht1, ht2, hk⟩
      unfold rruleTransitionUtcSpec
      cases ht : td.type <;> rw [ht] at hk <;> dsimp only
      · have hb11 := hday_bound y 1 1 hy_rrule (by unfold isValidGregorianDate gregorianDaysInMonth; simp)
        unfold i64MinInt i64MaxInt
        cases isGregorianLeapYear y <;> by_cases h60 : td.day.toNat ≥ 60 <;> simp [h60] <;> omega
      · have hb11 := hday_bound y 1 1 hy_rrule (by unfold isValidGregorianDate gregorianDaysInMonth; simp)
        unfold i64MinInt i64MaxInt; omega
      · rcases hk with ⟨hm1, hm12, hw1, hw5, hdow6⟩
        have hdim_b := gregorianDaysInMonth_bounds y td.month.toNat (by omega) (by omega)
        have hmd := (rrule_transition_utc_spec y td (Int64.ofInt off) hy_rrule
          ⟨ht1, ht2, by rw [ht]; exact ⟨hm1, hm12, hw1, hw5, hdow6⟩⟩
          ⟨by rw [int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]; omega,
           by rw [int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]; omega⟩).2 ht
        dsimp only at hmd
        have hv_d : isValidGregorianDate y td.month.toNat (rruleMwdDay y td.month.toNat td.week.toNat td.day.toNat) :=
          ⟨by omega, by omega, hmd.1, hmd.2.1⟩
        have hb := hday_bound y td.month.toNat _ hy_rrule hv_d
        unfold i64MinInt i64MaxInt; omega
    have hs_b := hspec_bounds rrule.std_date rrule.std_offset.toInt hstd_td hstd_off
    have he_b := hspec_bounds rrule.dst_date rrule.dst_offset.toInt hdst_td hdst_off
    let sInt := rruleTransitionUtcSpec y rrule.std_date rrule.std_offset.toInt
    let eInt := rruleTransitionUtcSpec y rrule.dst_date rrule.dst_offset.toInt
    have hs_toInt : (Int64.ofInt sInt).toInt = sInt := int64_toInt_ofInt_bounds hs_b.1 hs_b.2
    have he_toInt : (Int64.ofInt eInt).toInt = eInt := int64_toInt_ofInt_bounds he_b.1 he_b.2
    have hle_iff : (Int64.ofInt sInt ≤ Int64.ofInt eInt) ↔ sInt ≤ eInt := by
      rw [Int64.le_iff_toInt_le, hs_toInt, he_toInt]
    have hge_s : (epoch ≥ Int64.ofInt sInt) ↔ epoch.toInt ≥ sInt := by
      rw [ge_iff_le, Int64.le_iff_toInt_le, hs_toInt]
    have hlt_e : (epoch < Int64.ofInt eInt) ↔ epoch.toInt < eInt := by
      rw [Int64.lt_iff_toInt_lt, he_toInt]
    have hi64_i32 : ∀ x : I64, -50400 ≤ x.toInt → x.toInt ≤ 50400 → i64ToI32 x = Int32.ofInt x.toInt := by
      intro x h1 h2
      apply Int32.toInt_inj.mp
      unfold i64ToI32
      rw [Int64.toInt_toInt32, int32_toInt_ofInt_bounds (by omega) (by omega)]
      have h := int32_toInt_ofInt_bounds (x := x.toInt) (by omega) (by omega)
      rw [Int32.toInt_ofInt] at h; exact h
    have hin_eq :
        (if Int64.ofInt sInt ≤ Int64.ofInt eInt then
          (decide (epoch ≥ Int64.ofInt sInt) && decide (epoch < Int64.ofInt eInt))
        else
          (decide (epoch ≥ Int64.ofInt sInt) || decide (epoch < Int64.ofInt eInt))) =
        (if sInt ≤ eInt then
          (decide (epoch.toInt ≥ sInt) && decide (epoch.toInt < eInt))
        else
          (decide (epoch.toInt ≥ sInt) || decide (epoch.toInt < eInt))) := by
      have hgs : decide (epoch ≥ Int64.ofInt sInt) = decide (epoch.toInt ≥ sInt) := by
        by_cases h : epoch.toInt ≥ sInt
        · rw [decide_eq_true h, decide_eq_true (hge_s.mpr h)]
        · rw [decide_eq_false h, decide_eq_false (fun hc => h (hge_s.mp hc))]
      have hle : decide (epoch < Int64.ofInt eInt) = decide (epoch.toInt < eInt) := by
        by_cases h : epoch.toInt < eInt
        · rw [decide_eq_true h, decide_eq_true (hlt_e.mpr h)]
        · rw [decide_eq_false h, decide_eq_false (fun hc => h (hlt_e.mp hc))]
      rw [hgs, hle]
      by_cases h : sInt ≤ eInt
      · rw [if_pos (hle_iff.mpr h), if_pos h]
      · rw [if_neg (fun hc => h (hle_iff.mp hc)), if_neg h]
    constructor
    · rw [hin_eq]
      cases (if sInt ≤ eInt then (decide (epoch.toInt ≥ sInt) && decide (epoch.toInt < eInt))
             else (decide (epoch.toInt ≥ sInt) || decide (epoch.toInt < eInt)))
      · simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq]
        exact congrArg Result.ok (hi64_i32 rrule.std_offset hstd_off.1 hstd_off.2)
      · simp only [↓reduceIte, result_pure_eq]
        exact congrArg Result.ok (hi64_i32 rrule.dst_offset hdst_off.1 hdst_off.2)
    · cases (if sInt ≤ eInt then (decide (epoch.toInt ≥ sInt) && decide (epoch.toInt < eInt))
             else (decide (epoch.toInt ≥ sInt) || decide (epoch.toInt < eInt))) <;> simp
  · decide

end TinyQueryVerified.Stage28TimezonesProof
