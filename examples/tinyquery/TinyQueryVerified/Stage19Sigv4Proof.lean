import TinyQueryVerified.Stage19Sigv4Captured
import TinyQueryVerified.Stage19Sigv4Spec
import LeadinTheory

namespace TinyQueryVerified.Stage19Sigv4Proof

open LeadinTrusted
open TinyQueryVerified.Stage19Sigv4Captured
open TinyQueryVerified.Stage19Sigv4Spec

/-! ## Small arithmetic and slice helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at h
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem int64_toInt_ofInt_bounds {x : Int} (hlo : i64MinInt ≤ x) (hhi : x ≤ i64MaxInt) :
    (Int64.ofInt x).toInt = x := by
  unfold i64MinInt at hlo
  unfold i64MaxInt at hhi
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem int64_sub_ofInt {a b : Int}
    (ha : i64MinInt ≤ a ∧ a ≤ i64MaxInt) (hb : i64MinInt ≤ b ∧ b ≤ i64MaxInt)
    (hres : i64MinInt ≤ a - b ∧ a - b ≤ i64MaxInt) :
    Int64.ofInt a - Int64.ofInt b = Int64.ofInt (a - b) := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_sub, int64_toInt_ofInt_bounds ha.1 ha.2, int64_toInt_ofInt_bounds hb.1 hb.2]
  have hr := int64_toInt_ofInt_bounds hres.1 hres.2
  rw [Int64.toInt_ofInt] at hr
  rw [hr, int64_toInt_ofInt_bounds hres.1 hres.2]

private theorem int64_add_ofInt {a b : Int}
    (ha : i64MinInt ≤ a ∧ a ≤ i64MaxInt) (hb : i64MinInt ≤ b ∧ b ≤ i64MaxInt)
    (hres : i64MinInt ≤ a + b ∧ a + b ≤ i64MaxInt) :
    Int64.ofInt a + Int64.ofInt b = Int64.ofInt (a + b) := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_add, int64_toInt_ofInt_bounds ha.1 ha.2, int64_toInt_ofInt_bounds hb.1 hb.2]
  have hr := int64_toInt_ofInt_bounds hres.1 hres.2
  rw [Int64.toInt_ofInt] at hr
  rw [hr, int64_toInt_ofInt_bounds hres.1 hres.2]

private theorem int64_mul_ofInt {a b : Int}
    (ha : i64MinInt ≤ a ∧ a ≤ i64MaxInt) (hb : i64MinInt ≤ b ∧ b ≤ i64MaxInt)
    (hres : i64MinInt ≤ a * b ∧ a * b ≤ i64MaxInt) :
    Int64.ofInt a * Int64.ofInt b = Int64.ofInt (a * b) := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_mul, int64_toInt_ofInt_bounds ha.1 ha.2, int64_toInt_ofInt_bounds hb.1 hb.2]
  have hr := int64_toInt_ofInt_bounds hres.1 hres.2
  rw [Int64.toInt_ofInt] at hr
  rw [hr, int64_toInt_ofInt_bounds hres.1 hres.2]

private theorem sliceLen_of_size_le {α : Type} {s : Array α}
    (h : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hnot : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]

private theorem sliceGet_of_lt {α : Type} {s : Array α} {i : I64} {idx : Nat}
    (hi : i.toInt = (idx : Int)) (hlt : idx < s.size) :
    sliceGet s i = .ok (s[idx]'hlt) := by
  unfold sliceGet
  have hnn : ¬(i.toInt < 0) := by omega
  have hnat : i.toInt.toNat = idx := by omega
  simp only [hnn, ↓reduceDIte, hnat, hlt]

private theorem sliceSub_of_le {α : Type} {s : Array α} {lo hi : I64}
    (hlo : 0 ≤ lo.toInt) (hle : lo.toInt ≤ hi.toInt)
    (hhi : hi.toInt.toNat ≤ s.size) :
    sliceSub s lo hi = .ok (s.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold sliceSub
  have h1 : ¬(lo.toInt < 0) := by omega
  have h2 : ¬(lo.toInt > hi.toInt) := by omega
  have h3 : ¬(hi.toInt.toNat > s.size) := by omega
  simp only [h1, h2, h3, ↓reduceIte]

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (Result.ok a >>= f) = f a := rfl

private theorem result_pure_eq {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem array_ext_get {α : Type} {a b : Array α}
    (hsz : a.size = b.size)
    (hget : ∀ i (ha : i < a.size) (hb : i < b.size), a[i]'ha = b[i]'hb) :
    a = b := by
  apply Array.ext
  · exact hsz
  · intro i ha hb
    exact hget i ha hb

private theorem extract_size_of_le {α : Type} (s : Array α) (lo hi : Nat) (hhi : hi ≤ s.size) :
    (s.extract lo hi).size = hi - lo := by
  simp [Array.size_extract]
  omega

private theorem extract_get_of_lt {α : Type} (s : Array α) (lo hi i : Nat)
    (h : i < (s.extract lo hi).size) :
    (s.extract lo hi)[i]'h = s[lo + i]'(by simp [Array.size_extract] at h; omega) := by
  exact Array.getElem_extract h

/-! ## 1. Calendar equivalence: `schema_days_from_civil` ↔ Howard Hinnant civil-days math -/

private theorem tmod_zero_iff_emod_zero (y : Int) (k : Int) (hk : 0 < k) :
    (y.tmod k == 0) = (y % k == 0) := by
  have h1 : y.tmod k = 0 ↔ y % k = 0 := by
    constructor
    · intro h
      have hdiv : k ∣ y := Int.dvd_of_tmod_eq_zero h
      exact Int.emod_eq_zero_of_dvd hdiv
    · intro h
      have hdiv : k ∣ y := Int.dvd_of_emod_eq_zero h
      exact Int.tmod_eq_zero_of_dvd hdiv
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
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem hinnant_era_identity (z : Int) :
    let era := z / 400
    let yoe := z - era * 400
    era * 146097 + yoe * 365 + yoe / 4 - yoe / 100 =
      365 * z + z / 4 - z / 100 + z / 400 := by
  dsimp only
  omega

private theorem leap_year_div_diff (y : Int) :
    (y / 4 - (y - 1) / 4) - (y / 100 - (y - 1) / 100) + (y / 400 - (y - 1) / 400) =
      if isGregorianLeapYear y then 1 else 0 := by
  unfold isGregorianLeapYear
  by_cases h4 : y % 4 = 0 <;> by_cases h100 : y % 100 = 0 <;> by_cases h400 : y % 400 = 0 <;>
    simp [h4, h100, h400] <;> omega

/-- Algebraic identity between Reingold-Dershowitz's year-1 ordinal formula (minus `719163`)
and Howard Hinnant's March-shifted 400-year-era formula for EVERY Gregorian date `(y, m, d)`! -/
private theorem reingold_eq_hinnant (y m d : Int) (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    (365 * (y - 1) + Int.fdiv (y - 1) 4 - Int.fdiv (y - 1) 100 + Int.fdiv (y - 1) 400 +
      Int.fdiv (367 * m - 362) 12 +
      (if m ≤ 2 then 0 else if isGregorianLeapYear y then -1 else -2) + d) - 719163 =
    hinnantDaysFromCivil y m d := by
  unfold hinnantDaysFromCivil
  have hfd_ediv : ∀ a b : Int, 0 ≤ b → Int.fdiv a b = a / b := fun a b hb => Int.fdiv_eq_ediv_of_nonneg a hb
  simp only [hfd_ediv _ _ (by omega : (0 : Int) ≤ 4),
             hfd_ediv _ _ (by omega : (0 : Int) ≤ 5),
             hfd_ediv _ _ (by omega : (0 : Int) ≤ 12),
             hfd_ediv _ _ (by omega : (0 : Int) ≤ 100),
             hfd_ediv _ _ (by omega : (0 : Int) ≤ 400)]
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

private theorem gregorianDaysInMonth_le_31 (y m : Int) :
    gregorianDaysInMonth y m ≤ 31 := by
  unfold gregorianDaysInMonth
  by_cases h2 : m == 2
  · simp only [h2, ↓reduceIte]; cases isGregorianLeapYear y <;> omega
  · simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h30 : (m == 4 || m == 6 || m == 9 || m == 11) = true
    · simp [h30]
    · simp only [h30]
      by_cases h31 : (m == 1 || m == 3 || m == 5 || m == 7 || m == 8 || m == 10 || m == 12) = true <;> simp [h31]

theorem schema_days_from_civil_checked_eq_hinnant (y m d : Int)
    (hy_lo : -25252734927764000 ≤ y) (hy_hi : y ≤ 25252734927766552)
    (hvalid : isValidGregorianDate y m d) :
    schema_days_from_civil_checked (Int64.ofInt y) (Int64.ofInt m) (Int64.ofInt d) =
      .ok (Int64.ofInt (hinnantDaysFromCivil y m d), true) := by
  rcases hvalid with ⟨hm1, hm2, hd1, hd2⟩
  have hdim_le : gregorianDaysInMonth y m ≤ 31 := gregorianDaysInMonth_le_31 y m
  have hy_i : (Int64.ofInt y).toInt = y := int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hm_i : (Int64.ofInt m).toInt = m := int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hd_i : (Int64.ofInt d).toInt = d := int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  unfold schema_days_from_civil_checked odinDatetimeComponentsToOrdinal
  rw [hy_i, hm_i, hd_i]
  have hy_ok : ¬(y < -25252734927766552 ∨ y > 25252734927766552) := by omega
  have hm_ok : ¬(m < 1 ∨ m > 12) := by omega
  simp only [hy_ok, hm_ok, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]
  rw [month_days_eq y m hm1 hm2]
  have hd_ok : ¬(d < 1 ∨ d > gregorianDaysInMonth y m) := by omega
  simp only [hd_ok, ↓reduceIte, result_bind_ok, result_pure_eq]
  rw [leap_year_eq]
  let ord : Int := 365 * (y - 1) + Int.fdiv (y - 1) 4 - Int.fdiv (y - 1) 100 + Int.fdiv (y - 1) 400 +
      Int.fdiv (367 * m - 362) 12 +
      (if m ≤ 2 then 0 else if isGregorianLeapYear y then -1 else -2) + d
  have hfd_ediv : ∀ a b : Int, 0 ≤ b → Int.fdiv a b = a / b := fun a b hb => Int.fdiv_eq_ediv_of_nonneg a hb
  have hord_bounds : i64MinInt ≤ ord ∧ ord ≤ i64MaxInt ∧
      i64MinInt ≤ ord - 719163 ∧ ord - 719163 ≤ i64MaxInt := by
    dsimp only [ord]
    rw [hfd_ediv _ _ (by omega : (0 : Int) ≤ 4),
        hfd_ediv _ _ (by omega : (0 : Int) ≤ 100),
        hfd_ediv _ _ (by omega : (0 : Int) ≤ 400),
        hfd_ediv _ _ (by omega : (0 : Int) ≤ 12)]
    unfold i64MinInt i64MaxInt
    by_cases hmle : m ≤ 2
    · simp only [hmle, ↓reduceIte]; omega
    · simp only [hmle, ↓reduceIte]
      cases isGregorianLeapYear y <;> simp <;> omega
  have hsub : Int64.ofInt ord - (719163 : I64) = Int64.ofInt (ord - 719163) :=
    int64_sub_ofInt ⟨hord_bounds.1, hord_bounds.2.1⟩
      ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
      ⟨hord_bounds.2.2.1, hord_bounds.2.2.2⟩
  have hne0 : ((0 : I64) != (0 : I64)) = false := by decide
  change (if ((0 : I64) != (0 : I64)) = true then Result.ok ((0 : I64), false)
          else Result.ok (Int64.ofInt ord - (719163 : I64), true)) = _
  rw [hne0]
  simp only [Bool.false_eq_true, ↓reduceIte, hsub]
  congr 2
  exact congrArg Int64.ofInt (reingold_eq_hinnant y m d hm1 hm2)

/-- Stage 19 BUG FIXED (`schema.odin:206`): `schema.days_from_civil_checked` checks the error
return of `datetime.components_to_ordinal` and rejects ANY invalid Gregorian calendar day with `(0, false)`! -/
theorem schema_days_from_civil_checked_rejects_invalid_date (y m d : Int)
    (hy_lo : -25252734927766552 ≤ y) (hy_hi : y ≤ 25252734927766552)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 12)
    (hd_bad : d < 1 ∨ gregorianDaysInMonth y m < d)
    (hd_i64 : i64MinInt ≤ d ∧ d ≤ i64MaxInt) :
    schema_days_from_civil_checked (Int64.ofInt y) (Int64.ofInt m) (Int64.ofInt d) =
      .ok ((0 : I64), false) := by
  have hy_i : (Int64.ofInt y).toInt = y := int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hm_i : (Int64.ofInt m).toInt = m := int64_toInt_ofInt_bounds (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hd_i : (Int64.ofInt d).toInt = d := int64_toInt_ofInt_bounds hd_i64.1 hd_i64.2
  unfold schema_days_from_civil_checked odinDatetimeComponentsToOrdinal
  rw [hy_i, hm_i, hd_i]
  have hy_ok : ¬(y < -25252734927766552 ∨ y > 25252734927766552) := by omega
  have hm_ok : ¬(m < 1 ∨ m > 12) := by omega
  simp only [hy_ok, hm_ok, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]
  rw [month_days_eq y m hm1 hm2]
  have hbad : d < 1 ∨ d > gregorianDaysInMonth y m := by omega
  simp only [hbad, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte, result_bind_ok, result_pure_eq]
  rfl

/-! ## 2. `parse_amz_unix` full characterization, zero-overflow, and real-bug theorems -/

private theorem odinDigitVal_of_digit (b : U8) (hd : isAmzDigit b = true) :
    odinDigitVal b = (b - (48 : U8)).toNat ∧ (b - (48 : U8)).toNat < 10 := by
  unfold isAmzDigit at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  unfold odinDigitVal
  simp only [hd.1, hd.2, decide_true, Bool.and_self, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  have h1 : (48 : U8) ≤ b := hd.1
  have h2 : b.toNat ≤ 57 := hd.2
  have hsub : (b - (48 : U8)).toNat = b.toNat - 48 := UInt8.toNat_sub_of_le b (48 : U8) h1
  have h48 : 48 ≤ b.toNat := hd.1
  omega

private theorem digit_ne_signs (b : U8) (hb : isAmzDigit b = true) :
    b ≠ (45 : U8) ∧ b ≠ (43 : U8) ∧ b ≠ (95 : U8) := by
  unfold isAmzDigit at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  refine ⟨?_, ?_, ?_⟩ <;> (intro heq; rw [heq] at hb; first | exact absurd hb.1 (by decide) | exact absurd hb.2 (by decide))

private theorem odinParseIntLoop_digit_step (s : OdinString) (i rem : Nat) (acc : Int) (digits : Nat)
    (hi : i < s.size) (hd : isAmzDigit (s[i]'hi) = true)
    (hbounds : i64MinInt ≤ acc * 10 + ((s[i]'hi - (48 : U8)).toNat : Int) ∧
               acc * 10 + ((s[i]'hi - (48 : U8)).toNat : Int) ≤ i64MaxInt) :
    odinParseIntLoop s 10 false i acc digits (rem + 1) =
      odinParseIntLoop s 10 false (i + 1) (acc * 10 + ((s[i]'hi - (48 : U8)).toNat : Int)) (digits + 1) rem := by
  obtain ⟨hv, hl⟩ := odinDigitVal_of_digit _ hd
  have ⟨_, _, hne95⟩ := digit_ne_signs _ hd
  conv => lhs; unfold odinParseIntLoop
  have hno_ovf : ¬(acc * 10 + ((s[i]'hi - (48 : U8)).toNat : Int) < i64MinInt ∨
      acc * 10 + ((s[i]'hi - (48 : U8)).toNat : Int) > i64MaxInt) := by omega
  simp only [hi, beq_eq_false_iff_ne.mpr hne95, hv, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
    show ¬(((s[i]'hi - (48 : U8)).toNat : Int) ≥ 10) by omega,
    Bool.or_eq_true, decide_eq_true_eq, hno_ovf]

private theorem parse_int_2digits (s : OdinString) (h2 : s.size = 2)
    (hd0 : isAmzDigit (s[0]'(by omega)) = true)
    (hd1 : isAmzDigit (s[1]'(by omega)) = true) :
    odinStrconvParseInt s (10 : I64) =
      .ok (Int64.ofInt (dec2 (s[0]'(by omega)) (s[1]'(by omega))), true) := by
  obtain ⟨_, hl0⟩ := odinDigitVal_of_digit _ hd0
  obtain ⟨_, hl1⟩ := odinDigitVal_of_digit _ hd1
  have ⟨hne45, hne43, _⟩ := digit_ne_signs _ hd0
  unfold odinStrconvParseInt
  have h10 : (10 : I64).toInt = 10 := rfl
  simp only [h10, h2, show (decide ((10 : Int) < 1) || decide ((10 : Int) > 16)) = false by decide,
    show ¬((2 : Nat) == 0) = true by decide, show 1 < 2 by omega,
    beq_eq_false_iff_ne.mpr hne45, beq_eq_false_iff_ne.mpr hne43,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  rw [odinParseIntLoop_digit_step s 0 1 0 0 (by omega) hd0 ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩]
  rw [odinParseIntLoop_digit_step s 1 0 _ 1 (by omega) hd1 ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩]
  unfold odinParseIntLoop dec2
  have hsz2 : (2 == s.size) = true := by rw [h2]; rfl
  simp only [hsz2, Bool.true_and, show decide (2 > 0) = true by decide]
  have hval : ((0 : Int) * 10 + ↑(s[0]'(by omega) - (48 : U8)).toNat) * 10 + ↑(s[1]'(by omega) - (48 : U8)).toNat =
      ↑((s[0]'(by omega) - (48 : U8)).toNat * 10 + (s[1]'(by omega) - (48 : U8)).toNat) := by
    simp only [Int.natCast_add, Int.natCast_mul]; omega
  rw [hval]

private theorem parse_int_4digits (s : OdinString) (h4 : s.size = 4)
    (hd0 : isAmzDigit (s[0]'(by omega)) = true)
    (hd1 : isAmzDigit (s[1]'(by omega)) = true)
    (hd2 : isAmzDigit (s[2]'(by omega)) = true)
    (hd3 : isAmzDigit (s[3]'(by omega)) = true) :
    odinStrconvParseInt s (10 : I64) =
      .ok (Int64.ofInt (dec4 (s[0]'(by omega)) (s[1]'(by omega)) (s[2]'(by omega)) (s[3]'(by omega))), true) := by
  obtain ⟨_, hl0⟩ := odinDigitVal_of_digit _ hd0
  obtain ⟨_, hl1⟩ := odinDigitVal_of_digit _ hd1
  obtain ⟨_, hl2⟩ := odinDigitVal_of_digit _ hd2
  obtain ⟨_, hl3⟩ := odinDigitVal_of_digit _ hd3
  have ⟨hne45, hne43, _⟩ := digit_ne_signs _ hd0
  unfold odinStrconvParseInt
  have h10 : (10 : I64).toInt = 10 := rfl
  simp only [h10, h4, show (decide ((10 : Int) < 1) || decide ((10 : Int) > 16)) = false by decide,
    show ¬((4 : Nat) == 0) = true by decide, show 1 < 4 by omega,
    beq_eq_false_iff_ne.mpr hne45, beq_eq_false_iff_ne.mpr hne43,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  rw [odinParseIntLoop_digit_step s 0 3 0 0 (by omega) hd0 ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩]
  rw [odinParseIntLoop_digit_step s 1 2 _ 1 (by omega) hd1 ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩]
  rw [odinParseIntLoop_digit_step s 2 1 _ 2 (by omega) hd2 ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩]
  rw [odinParseIntLoop_digit_step s 3 0 _ 3 (by omega) hd3 ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩]
  unfold odinParseIntLoop dec4
  have hsz4 : (4 == s.size) = true := by rw [h4]; rfl
  simp only [hsz4, Bool.true_and, show decide (4 > 0) = true by decide]
  have hval : ((((0 : Int) * 10 + ↑(s[0]'(by omega) - (48 : U8)).toNat) * 10 + ↑(s[1]'(by omega) - (48 : U8)).toNat) * 10 +
        ↑(s[2]'(by omega) - (48 : U8)).toNat) * 10 + ↑(s[3]'(by omega) - (48 : U8)).toNat =
      ↑((s[0]'(by omega) - (48 : U8)).toNat * 1000 + (s[1]'(by omega) - (48 : U8)).toNat * 100 +
        (s[2]'(by omega) - (48 : U8)).toNat * 10 + (s[3]'(by omega) - (48 : U8)).toNat) := by
    simp only [Int.natCast_add, Int.natCast_mul]; omega
  rw [hval]

private def amzDigitLoopBody (s : OdinString) :
    I64 → Unit → Result (LoopStep Unit (I64 × OdinBool)) :=
  fun (i : I64) (__bst_2 : Unit) => do
    if (← (if ((i != (8 : I64)) && (i != (15 : I64))) then (do pure (((← (if ((← sliceGet (s) (i)) < (48 : U8)) then pure true else (do pure (((← sliceGet (s) (i)) > (57 : U8))))))))) else pure false)) then do
      return LoopStep.ret (((0 : I64), false))
    return LoopStep.cont ()

open Classical in
private theorem rangeLoopNat_amz_digits (s : OdinString) (h16 : s.size = 16) (cur rem : Nat)
    (hsum : cur + rem = 16) :
    rangeLoopNat (cur : Int) rem () (amzDigitLoopBody s) =
      if ∀ j (hj : j < 16), cur ≤ j → j ≠ 8 → j ≠ 15 → isAmzDigit (s[j]'(by omega)) = true then
        Result.ok (LoopOut.done ())
      else
        Result.ok (LoopOut.ret ((0 : I64), false)) := by
  induction rem generalizing cur with
  | zero =>
    unfold rangeLoopNat
    have hall : ∀ j (hj : j < 16), cur ≤ j → j ≠ 8 → j ≠ 15 → isAmzDigit (s[j]'(by omega)) = true := by
      intro j hj hle; omega
    rw [if_pos hall]
  | succ k ih =>
    unfold rangeLoopNat
    have hcur_lt : cur < 16 := by omega
    have hcur_to : (Int64.ofInt (cur : Int)).toInt = (cur : Int) :=
      int64_toInt_ofInt_nat (by unfold i64MaxInt; omega)
    have hstep : amzDigitLoopBody s (Int64.ofInt (cur : Int)) () =
        if cur ≠ 8 ∧ cur ≠ 15 ∧ isAmzDigit (s[cur]'(by omega)) = false then
          .ok (.ret ((0 : I64), false))
        else .ok (.cont ()) := by
      unfold amzDigitLoopBody
      by_cases h8 : cur = 8
      · have hne8 : (Int64.ofInt (cur : Int) != (8 : I64)) = false := by rw [h8]; rfl
        simp [h8, hne8, result_pure_eq, result_bind_ok]
      · by_cases h15 : cur = 15
        · have hne15 : (Int64.ofInt (cur : Int) != (15 : I64)) = false := by rw [h15]; rfl
          simp [h15, hne15, result_pure_eq, result_bind_ok]
        · have hne8 : (Int64.ofInt (cur : Int) != (8 : I64)) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro heq
            have hto := congrArg Int64.toInt heq
            rw [hcur_to] at hto; have h8' : (8 : I64).toInt = 8 := rfl; omega
          have hne15 : (Int64.ofInt (cur : Int) != (15 : I64)) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro heq
            have hto := congrArg Int64.toInt heq
            rw [hcur_to] at hto; have h15' : (15 : I64).toInt = 15 := rfl; omega
          simp only [hne8, hne15, Bool.and_self, ↓reduceIte]
          have hget : sliceGet s (Int64.ofInt (cur : Int)) = .ok (s[cur]'(by omega)) :=
            sliceGet_of_lt hcur_to (by omega)
          rw [hget, result_bind_ok]
          unfold isAmzDigit
          by_cases hlo : s[cur]'(by omega) < (48 : U8)
          · have hnotge : ¬(s[cur]'(by omega) ≥ (48 : U8)) := by
              intro hg; exact absurd (Nat.lt_of_lt_of_le hlo hg) (Nat.lt_irrefl _)
            simp [hlo, hnotge, h8, h15, result_pure_eq, result_bind_ok]
          · have hge : s[cur]'(by omega) ≥ (48 : U8) := Nat.le_of_not_lt hlo
            simp only [hlo, ↓reduceIte, result_bind_ok, result_pure_eq]
            by_cases hhi : s[cur]'(by omega) > (57 : U8)
            · have hnotle : ¬(s[cur]'(by omega) ≤ (57 : U8)) := by
                intro hl; exact absurd (Nat.lt_of_le_of_lt hl hhi) (Nat.lt_irrefl _)
              simp [hhi, hnotle, hge, h8, h15, result_pure_eq]
            · have hle : s[cur]'(by omega) ≤ (57 : U8) := Nat.le_of_not_lt hhi
              simp [hhi, hle, hge, h8, h15, result_pure_eq]
    rw [hstep]
    by_cases hbad : cur ≠ 8 ∧ cur ≠ 15 ∧ isAmzDigit (s[cur]'(by omega)) = false
    · rw [if_pos hbad, result_bind_ok]
      have hnot : ¬(∀ j (hj : j < 16), cur ≤ j → j ≠ 8 → j ≠ 15 → isAmzDigit (s[j]'(by omega)) = true) := by
        intro hall
        have := hall cur hcur_lt (Nat.le_refl cur) hbad.1 hbad.2.1
        rw [hbad.2.2] at this; cases this
      rw [if_neg hnot]
    · rw [if_neg hbad, result_bind_ok]
      dsimp only
      have hcast : (cur : Int) + 1 = ((cur + 1 : Nat) : Int) := by omega
      rw [hcast, ih (cur + 1) (by omega)]
      by_cases hall1 : ∀ j (hj : j < 16), cur + 1 ≤ j → j ≠ 8 → j ≠ 15 → isAmzDigit (s[j]'(by omega)) = true
      · have hall0 : ∀ j (hj : j < 16), cur ≤ j → j ≠ 8 → j ≠ 15 → isAmzDigit (s[j]'(by omega)) = true := by
          intro j hj hle h8 h15
          by_cases heq : j = cur
          · subst heq
            cases hd : isAmzDigit (s[j]'(by omega))
            · exfalso; exact hbad ⟨h8, h15, hd⟩
            · rfl
          · exact hall1 j hj (by omega) h8 h15
        rw [if_pos hall1, if_pos hall0]
      · have hnot0 : ¬(∀ j (hj : j < 16), cur ≤ j → j ≠ 8 → j ≠ 15 → isAmzDigit (s[j]'(by omega)) = true) := by
          intro hall0
          exact hall1 (fun j hj hle h8 h15 => hall0 j hj (by omega) h8 h15)
        rw [if_neg hall1, if_neg hnot0]

/-- Shared evaluation of `parse_amz_unix` after checking `isAmzSyntacticRange`. -/
private theorem parse_amz_unix_after_format (s : OdinString) (h16 : s.size = 16)
    (hT : s[8]'(by omega) = (84 : U8)) (hZ : s[15]'(by omega) = (90 : U8))
    (hdigs : ∀ i (hi : i < 16), i ≠ 8 → i ≠ 15 → isAmzDigit (s[i]'(by omega)) = true) :
    let y := amzYear s h16
    let m := amzMonth s h16
    let d := amzDay s h16
    let hh := amzHour s h16
    let mm := amzMin s h16
    let ss := amzSec s h16
    parse_amz_unix s =
      if m < 1 ∨ m > 12 ∨ d < 1 ∨ d > 31 ∨ hh > 23 ∨ mm > 59 ∨ ss > 60 then
        .ok ((0 : I64), false)
      else do
        let __tup_12 ← schema_days_from_civil_checked (Int64.ofInt y) (Int64.ofInt m) (Int64.ofInt d)
        if (!__tup_12.2) then return ((0 : I64), false)
        return ((((__tup_12.1 * (86400 : I64)) + (Int64.ofInt hh * (3600 : I64))) + (Int64.ofInt mm * (60 : I64))) + Int64.ofInt ss, true) := by
  unfold parse_amz_unix
  have hmax : (s.size : Int) ≤ i64MaxInt := by unfold i64MaxInt; omega
  rw [sliceLen_of_size_le hmax, result_bind_ok]
  have hne16 : (Int64.ofInt (s.size : Int) != (16 : I64)) = false := by rw [h16]; rfl
  simp only [hne16, Bool.false_eq_true, ↓reduceIte]
  rw [sliceGet_of_lt (idx := 8) (by decide) (by omega), result_bind_ok, hT]
  have hneT : ((84 : U8) != (84 : U8)) = false := rfl
  simp only [hneT, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
  rw [sliceGet_of_lt (idx := 15) (by decide) (by omega), result_bind_ok, hZ]
  have hneZ : ((90 : U8) != (90 : U8)) = false := rfl
  simp only [hneZ, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
  have hloop : rangeLoop (0 : I64) (16 : I64) () (amzDigitLoopBody s) = .ok (.done ()) := by
    unfold rangeLoop
    have hlt : (0 : I64).toInt < (16 : I64).toInt := by decide
    rw [if_pos hlt]
    change rangeLoopNat (0 : Nat) 16 () (amzDigitLoopBody s) = .ok (.done ())
    rw [rangeLoopNat_amz_digits s h16 0 16 (by omega)]
    rw [if_pos (fun j hj _ h8 h15 => hdigs j hj h8 h15)]
  change (rangeLoop (0 : I64) (16 : I64) () (amzDigitLoopBody s) >>= _) = _
  rw [hloop, result_bind_ok]
  dsimp only
  -- Evaluate the 6 sliceSub + odinStrconvParseInt calls
  have hsubY : sliceSub s (0 : I64) (4 : I64) = .ok (s.extract 0 4) :=
    sliceSub_of_le (by decide) (by decide) (by change 4 ≤ s.size; omega)
  have hsubM : sliceSub s (4 : I64) (6 : I64) = .ok (s.extract 4 6) :=
    sliceSub_of_le (by decide) (by decide) (by change 6 ≤ s.size; omega)
  have hsubD : sliceSub s (6 : I64) (8 : I64) = .ok (s.extract 6 8) :=
    sliceSub_of_le (by decide) (by decide) (by change 8 ≤ s.size; omega)
  have hsubH : sliceSub s (9 : I64) (11 : I64) = .ok (s.extract 9 11) :=
    sliceSub_of_le (by decide) (by decide) (by change 11 ≤ s.size; omega)
  have hsubMin : sliceSub s (11 : I64) (13 : I64) = .ok (s.extract 11 13) :=
    sliceSub_of_le (by decide) (by decide) (by change 13 ≤ s.size; omega)
  have hsubS : sliceSub s (13 : I64) (15 : I64) = .ok (s.extract 13 15) :=
    sliceSub_of_le (by decide) (by decide) (by change 15 ≤ s.size; omega)
  have hpY : odinStrconvParseInt (s.extract 0 4) (10 : I64) = .ok (Int64.ofInt (amzYear s h16), true) := by
    have := parse_int_4digits (s.extract 0 4) (extract_size_of_le s 0 4 (by omega))
      (by simpa [extract_get_of_lt] using hdigs 0 (by omega) (by omega) (by omega))
      (by simpa [extract_get_of_lt] using hdigs 1 (by omega) (by omega) (by omega))
      (by simpa [extract_get_of_lt] using hdigs 2 (by omega) (by omega) (by omega))
      (by simpa [extract_get_of_lt] using hdigs 3 (by omega) (by omega) (by omega))
    simpa [extract_get_of_lt, amzYear] using this
  have hpM : odinStrconvParseInt (s.extract 4 6) (10 : I64) = .ok (Int64.ofInt (amzMonth s h16), true) := by
    have := parse_int_2digits (s.extract 4 6) (extract_size_of_le s 4 6 (by omega))
      (by simpa [extract_get_of_lt] using hdigs 4 (by omega) (by omega) (by omega))
      (by simpa [extract_get_of_lt] using hdigs 5 (by omega) (by omega) (by omega))
    simpa [extract_get_of_lt, amzMonth] using this
  have hpD : odinStrconvParseInt (s.extract 6 8) (10 : I64) = .ok (Int64.ofInt (amzDay s h16), true) := by
    have := parse_int_2digits (s.extract 6 8) (extract_size_of_le s 6 8 (by omega))
      (by simpa [extract_get_of_lt] using hdigs 6 (by omega) (by omega) (by omega))
      (by simpa [extract_get_of_lt] using hdigs 7 (by omega) (by omega) (by omega))
    simpa [extract_get_of_lt, amzDay] using this
  have hpH : odinStrconvParseInt (s.extract 9 11) (10 : I64) = .ok (Int64.ofInt (amzHour s h16), true) := by
    have := parse_int_2digits (s.extract 9 11) (extract_size_of_le s 9 11 (by omega))
      (by simpa [extract_get_of_lt] using hdigs 9 (by omega) (by omega) (by omega))
      (by simpa [extract_get_of_lt] using hdigs 10 (by omega) (by omega) (by omega))
    simpa [extract_get_of_lt, amzHour] using this
  have hpMin : odinStrconvParseInt (s.extract 11 13) (10 : I64) = .ok (Int64.ofInt (amzMin s h16), true) := by
    have := parse_int_2digits (s.extract 11 13) (extract_size_of_le s 11 13 (by omega))
      (by simpa [extract_get_of_lt] using hdigs 11 (by omega) (by omega) (by omega))
      (by simpa [extract_get_of_lt] using hdigs 12 (by omega) (by omega) (by omega))
    simpa [extract_get_of_lt, amzMin] using this
  have hpS : odinStrconvParseInt (s.extract 13 15) (10 : I64) = .ok (Int64.ofInt (amzSec s h16), true) := by
    have := parse_int_2digits (s.extract 13 15) (extract_size_of_le s 13 15 (by omega))
      (by simpa [extract_get_of_lt] using hdigs 13 (by omega) (by omega) (by omega))
      (by simpa [extract_get_of_lt] using hdigs 14 (by omega) (by omega) (by omega))
    simpa [extract_get_of_lt, amzSec] using this
  rw [hsubY, result_bind_ok, hpY, result_bind_ok,
      hsubM, result_bind_ok, hpM, result_bind_ok,
      hsubD, result_bind_ok, hpD, result_bind_ok,
      hsubH, result_bind_ok, hpH, result_bind_ok,
      hsubMin, result_bind_ok, hpMin, result_bind_ok,
      hsubS, result_bind_ok, hpS, result_bind_ok]
  -- Digit bounds on m, d, hh, mm, ss (all ∈ [0, 99])
  have dec2_bound : ∀ a b, isAmzDigit a = true → isAmzDigit b = true → 0 ≤ dec2 a b ∧ dec2 a b ≤ 99 := by
    intro a b ha hb
    have ⟨_, h1⟩ := odinDigitVal_of_digit a ha
    have ⟨_, h2⟩ := odinDigitVal_of_digit b hb
    unfold dec2; omega
  have hm_b := dec2_bound _ _ (hdigs 4 (by omega) (by omega) (by omega)) (hdigs 5 (by omega) (by omega) (by omega))
  have hd_b := dec2_bound _ _ (hdigs 6 (by omega) (by omega) (by omega)) (hdigs 7 (by omega) (by omega) (by omega))
  have hh_b := dec2_bound _ _ (hdigs 9 (by omega) (by omega) (by omega)) (hdigs 10 (by omega) (by omega) (by omega))
  have hmm_b := dec2_bound _ _ (hdigs 11 (by omega) (by omega) (by omega)) (hdigs 12 (by omega) (by omega) (by omega))
  have hss_b := dec2_bound _ _ (hdigs 13 (by omega) (by omega) (by omega)) (hdigs 14 (by omega) (by omega) (by omega))
  have htoM : (Int64.ofInt (amzMonth s h16)).toInt = amzMonth s h16 :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt amzMonth; omega) (by unfold i64MaxInt amzMonth; omega)
  have htoD : (Int64.ofInt (amzDay s h16)).toInt = amzDay s h16 :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt amzDay; omega) (by unfold i64MaxInt amzDay; omega)
  have htoH : (Int64.ofInt (amzHour s h16)).toInt = amzHour s h16 :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt amzHour; omega) (by unfold i64MaxInt amzHour; omega)
  have htoMin : (Int64.ofInt (amzMin s h16)).toInt = amzMin s h16 :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt amzMin; omega) (by unfold i64MaxInt amzMin; omega)
  have htoS : (Int64.ofInt (amzSec s h16)).toInt = amzSec s h16 :=
    int64_toInt_ofInt_bounds (by unfold i64MinInt amzSec; omega) (by unfold i64MaxInt amzSec; omega)
  have hcond_iff :
      (((Int64.ofInt (amzHour s h16) > (23 : I64)) || (Int64.ofInt (amzMin s h16) > (59 : I64))) ||
         (Int64.ofInt (amzSec s h16) > (60 : I64))) = true ↔
      (amzHour s h16 > 23 ∨ amzMin s h16 > 59 ∨ amzSec s h16 > 60) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, GT.gt, Int64.lt_iff_toInt_lt,
      htoH, htoMin, htoS]
    have c23 : (23 : I64).toInt = 23 := rfl
    have c59 : (59 : I64).toInt = 59 := rfl
    have c60 : (60 : I64).toInt = 60 := rfl
    rw [c23, c59, c60]
    omega
  by_cases htime : amzHour s h16 > 23 ∨ amzMin s h16 > 59 ∨ amzSec s h16 > 60
  · have hbad : amzMonth s h16 < 1 ∨ amzMonth s h16 > 12 ∨ amzDay s h16 < 1 ∨ amzDay s h16 > 31 ∨
        amzHour s h16 > 23 ∨ amzMin s h16 > 59 ∨ amzSec s h16 > 60 := Or.inr (Or.inr (Or.inr (Or.inr htime)))
    rw [if_pos (hcond_iff.mpr htime), if_pos hbad]
  · rw [if_neg (mt hcond_iff.mp htime)]
    by_cases hmd : amzMonth s h16 < 1 ∨ amzMonth s h16 > 12 ∨ amzDay s h16 < 1 ∨ amzDay s h16 > 31
    · have hbad : amzMonth s h16 < 1 ∨ amzMonth s h16 > 12 ∨ amzDay s h16 < 1 ∨ amzDay s h16 > 31 ∨
          amzHour s h16 > 23 ∨ amzMin s h16 > 59 ∨ amzSec s h16 > 60 := by omega
      rw [if_pos hbad]
      have hy_i : (Int64.ofInt (amzYear s h16)).toInt = amzYear s h16 := by
        have ⟨_, h0⟩ := odinDigitVal_of_digit _ (hdigs 0 (by omega) (by omega) (by omega))
        have ⟨_, h1⟩ := odinDigitVal_of_digit _ (hdigs 1 (by omega) (by omega) (by omega))
        have ⟨_, h2⟩ := odinDigitVal_of_digit _ (hdigs 2 (by omega) (by omega) (by omega))
        have ⟨_, h3⟩ := odinDigitVal_of_digit _ (hdigs 3 (by omega) (by omega) (by omega))
        exact int64_toInt_ofInt_bounds (by unfold i64MinInt amzYear dec4; omega) (by unfold i64MaxInt amzYear dec4; omega)
      have hy_ok : ¬(amzYear s h16 < -25252734927766552 ∨ amzYear s h16 > 25252734927766552) := by
        have ⟨_, h0⟩ := odinDigitVal_of_digit _ (hdigs 0 (by omega) (by omega) (by omega))
        have ⟨_, h1⟩ := odinDigitVal_of_digit _ (hdigs 1 (by omega) (by omega) (by omega))
        have ⟨_, h2⟩ := odinDigitVal_of_digit _ (hdigs 2 (by omega) (by omega) (by omega))
        have ⟨_, h3⟩ := odinDigitVal_of_digit _ (hdigs 3 (by omega) (by omega) (by omega))
        unfold amzYear dec4; omega
      unfold odinDatetimeComponentsToOrdinal
      rw [hy_i, htoM, htoD]
      simp only [hy_ok, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]
      by_cases hm_bad : amzMonth s h16 < 1 ∨ amzMonth s h16 > 12
      · simp only [hm_bad, ↓reduceIte, result_bind_ok, result_pure_eq]; rfl
      · simp only [hm_bad, ↓reduceIte]
        rw [month_days_eq (amzYear s h16) (amzMonth s h16) (by omega) (by omega)]
        have hdim_le := gregorianDaysInMonth_le_31 (amzYear s h16) (amzMonth s h16)
        have hd_bad : amzDay s h16 < 1 ∨ amzDay s h16 > gregorianDaysInMonth (amzYear s h16) (amzMonth s h16) := by omega
        simp only [hd_bad, ↓reduceIte, result_bind_ok, result_pure_eq]; rfl
    · have hnotbad : ¬(amzMonth s h16 < 1 ∨ amzMonth s h16 > 12 ∨ amzDay s h16 < 1 ∨ amzDay s h16 > 31 ∨
          amzHour s h16 > 23 ∨ amzMin s h16 > 59 ∨ amzSec s h16 > 60) := by omega
      rw [if_neg hnotbad]
      unfold schema_days_from_civil_checked
      cases hord : odinDatetimeComponentsToOrdinal (Int64.ofInt (amzYear s h16)) (Int64.ofInt (amzMonth s h16)) (Int64.ofInt (amzDay s h16)) with
      | ub msg => rfl
      | ok p =>
        rcases p with ⟨ord, err⟩
        simp only [result_bind_ok, result_pure_eq]
        by_cases herr : (err != (0 : I64)) = true
        · simp [herr]
        · simp [herr]

private theorem dec4_bounds (s : OdinString) (h16 : s.size = 16)
    (hdigs : ∀ i (hi : i < 16), i ≠ 8 → i ≠ 15 → isAmzDigit (s[i]'(by omega)) = true) :
    0 ≤ amzYear s h16 ∧ amzYear s h16 ≤ 9999 := by
  have ⟨_, h0⟩ := odinDigitVal_of_digit _ (hdigs 0 (by omega) (by omega) (by omega))
  have ⟨_, h1⟩ := odinDigitVal_of_digit _ (hdigs 1 (by omega) (by omega) (by omega))
  have ⟨_, h2⟩ := odinDigitVal_of_digit _ (hdigs 2 (by omega) (by omega) (by omega))
  have ⟨_, h3⟩ := odinDigitVal_of_digit _ (hdigs 3 (by omega) (by omega) (by omega))
  unfold amzYear dec4; omega

private theorem dec2_nonneg (a b : U8) : 0 ≤ dec2 a b := by
  unfold dec2; omega

theorem parse_amz_unix_rejects_malformed (s : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt) (hnot : ¬ isAmzSyntacticRange s) :
    parse_amz_unix s = .ok ((0 : I64), false) := by
  by_cases h16 : s.size = 16
  · by_cases hT : s[8]'(by omega) = (84 : U8)
    · by_cases hZ : s[15]'(by omega) = (90 : U8)
      · by_cases hdigs : ∀ i (hi : i < 16), i ≠ 8 → i ≠ 15 → isAmzDigit (s[i]'(by omega)) = true
        · rw [parse_amz_unix_after_format s h16 hT hZ hdigs]
          have hbad : amzMonth s h16 < 1 ∨ amzMonth s h16 > 12 ∨ amzDay s h16 < 1 ∨ amzDay s h16 > 31 ∨
              amzHour s h16 > 23 ∨ amzMin s h16 > 59 ∨ amzSec s h16 > 60 := by
            apply Classical.byContradiction
            intro hok
            exact hnot ⟨h16, hT, hZ, hdigs, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          rw [if_pos hbad]
        · unfold parse_amz_unix
          rw [sliceLen_of_size_le hmax, result_bind_ok]
          have hne16 : (Int64.ofInt (s.size : Int) != (16 : I64)) = false := by rw [h16]; rfl
          simp only [hne16, Bool.false_eq_true, ↓reduceIte]
          rw [sliceGet_of_lt (idx := 8) (by decide) (by omega), result_bind_ok, hT]
          have hneT : ((84 : U8) != (84 : U8)) = false := rfl
          simp only [hneT, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
          rw [sliceGet_of_lt (idx := 15) (by decide) (by omega), result_bind_ok, hZ]
          have hneZ : ((90 : U8) != (90 : U8)) = false := rfl
          simp only [hneZ, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
          have hloop : rangeLoop (0 : I64) (16 : I64) () (amzDigitLoopBody s) = .ok (.ret ((0 : I64), false)) := by
            unfold rangeLoop
            have hlt : (0 : I64).toInt < (16 : I64).toInt := by decide
            rw [if_pos hlt]
            change rangeLoopNat (0 : Nat) 16 () (amzDigitLoopBody s) = .ok (.ret ((0 : I64), false))
            rw [rangeLoopNat_amz_digits s h16 0 16 (by omega)]
            rw [if_neg (fun hall => hdigs (fun i hi h8 h15 => hall i hi (Nat.zero_le i) h8 h15))]
          change (rangeLoop (0 : I64) (16 : I64) () (amzDigitLoopBody s) >>= _) = _
          rw [hloop]; rfl
      · unfold parse_amz_unix
        rw [sliceLen_of_size_le hmax, result_bind_ok]
        have hne16 : (Int64.ofInt (s.size : Int) != (16 : I64)) = false := by rw [h16]; rfl
        simp only [hne16, Bool.false_eq_true, ↓reduceIte]
        rw [sliceGet_of_lt (idx := 8) (by decide) (by omega), result_bind_ok, hT]
        have hneT : ((84 : U8) != (84 : U8)) = false := rfl
        simp only [hneT, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
        rw [sliceGet_of_lt (idx := 15) (by decide) (by omega), result_bind_ok]
        have hneZ : (s[15]'(by omega) != (90 : U8)) = true := by simp [hZ]
        simp [hneZ, result_pure_eq, result_bind_ok]
    · unfold parse_amz_unix
      rw [sliceLen_of_size_le hmax, result_bind_ok]
      have hne16 : (Int64.ofInt (s.size : Int) != (16 : I64)) = false := by rw [h16]; rfl
      simp only [hne16, Bool.false_eq_true, ↓reduceIte]
      rw [sliceGet_of_lt (idx := 8) (by decide) (by omega), result_bind_ok]
      have hneT : (s[8]'(by omega) != (84 : U8)) = true := by simp [hT]
      simp [hneT, result_pure_eq, result_bind_ok]
  · unfold parse_amz_unix
    rw [sliceLen_of_size_le hmax, result_bind_ok]
    have hne16 : (Int64.ofInt (s.size : Int) != (16 : I64)) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro heq
      have hto := congrArg Int64.toInt heq
      rw [int64_toInt_ofInt_nat hmax] at hto
      have h16' : (16 : I64).toInt = 16 := rfl
      omega
    simp [hne16, result_pure_eq, result_bind_ok]

private theorem hinnant_4digit_bounds (y m d : Int)
    (hy0 : 0 ≤ y) (hy9 : y ≤ 9999) (hm1 : 1 ≤ m) (hm2 : m ≤ 12) (hd1 : 1 ≤ d) (hd2 : d ≤ 31) :
    -719528 ≤ hinnantDaysFromCivil y m d ∧ hinnantDaysFromCivil y m d ≤ 2932896 := by
  unfold hinnantDaysFromCivil
  have hfd_ediv : ∀ a b : Int, 0 ≤ b → Int.fdiv a b = a / b := fun a b hb => Int.fdiv_eq_ediv_of_nonneg a hb
  simp only [hfd_ediv _ _ (by omega : (0 : Int) ≤ 4),
             hfd_ediv _ _ (by omega : (0 : Int) ≤ 5),
             hfd_ediv _ _ (by omega : (0 : Int) ≤ 100),
             hfd_ediv _ _ (by omega : (0 : Int) ≤ 400)]
  by_cases hmle : m ≤ 2
  · simp only [hmle, show ¬(m > 2) by omega, ↓reduceIte]; omega
  · simp only [hmle, show (m > 2) by omega, ↓reduceIte]; omega

theorem parse_amz_unix_valid_calendar_exact (s : OdinString) (h16 : s.size = 16)
    (hT : ∀ h8 : 8 < s.size, s[8]'h8 = (84 : U8))
    (hZ : ∀ h15 : 15 < s.size, s[15]'h15 = (90 : U8))
    (hdigs : ∀ i (hi : i < s.size), i ≠ 8 → i ≠ 15 → isAmzDigit (s[i]'hi) = true)
    (hcal : isValidGregorianDate (amzYear s h16) (amzMonth s h16) (amzDay s h16))
    (hhh : amzHour s h16 ≤ 23) (hmm : amzMin s h16 ≤ 59) (hss : amzSec s h16 ≤ 60) :
    let ts : Int :=
      hinnantDaysFromCivil (amzYear s h16) (amzMonth s h16) (amzDay s h16) * 86400 +
      amzHour s h16 * 3600 + amzMin s h16 * 60 + amzSec s h16
    parse_amz_unix s = .ok (Int64.ofInt ts, true) ∧
    -62167219200 ≤ ts ∧ ts ≤ 253402300800 := by
  have hT' : s[8]'(by omega) = (84 : U8) := hT (by omega)
  have hZ' : s[15]'(by omega) = (90 : U8) := hZ (by omega)
  have hdigs' : ∀ i (hi : i < 16), i ≠ 8 → i ≠ 15 → isAmzDigit (s[i]'(by omega)) = true :=
    fun i hi h8 h15 => hdigs i (by omega) h8 h15
  rw [parse_amz_unix_after_format s h16 hT' hZ' hdigs']
  rcases hcal with ⟨hm1, hm2, hd1, hd2⟩
  have hdim_le : gregorianDaysInMonth (amzYear s h16) (amzMonth s h16) ≤ 31 :=
    gregorianDaysInMonth_le_31 (amzYear s h16) (amzMonth s h16)
  have hnotbad : ¬(amzMonth s h16 < 1 ∨ amzMonth s h16 > 12 ∨ amzDay s h16 < 1 ∨ amzDay s h16 > 31 ∨
      amzHour s h16 > 23 ∨ amzMin s h16 > 59 ∨ amzSec s h16 > 60) := by omega
  rw [if_neg hnotbad]
  have hyb := dec4_bounds s h16 hdigs'
  rw [schema_days_from_civil_checked_eq_hinnant _ _ _ (by omega) (by omega) ⟨hm1, hm2, hd1, hd2⟩,
      result_bind_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_pure_eq]
  let days := hinnantDaysFromCivil (amzYear s h16) (amzMonth s h16) (amzDay s h16)
  have hdb := hinnant_4digit_bounds _ _ _ hyb.1 hyb.2 hm1 hm2 hd1 (by omega)
  have hhh0 : 0 ≤ amzHour s h16 := dec2_nonneg _ _
  have hmm0 : 0 ≤ amzMin s h16 := dec2_nonneg _ _
  have hss0 : 0 ≤ amzSec s h16 := dec2_nonneg _ _
  have hm1' := int64_mul_ofInt (a := days) (b := 86400)
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
  have hm2' := int64_mul_ofInt (a := amzHour s h16) (b := 3600)
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
  have hm3' := int64_mul_ofInt (a := amzMin s h16) (b := 60)
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
  have ha1' := int64_add_ofInt (a := days * 86400) (b := amzHour s h16 * 3600)
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
  have ha2' := int64_add_ofInt (a := days * 86400 + amzHour s h16 * 3600) (b := amzMin s h16 * 60)
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
  have ha3' := int64_add_ofInt (a := days * 86400 + amzHour s h16 * 3600 + amzMin s h16 * 60) (b := amzSec s h16)
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
    ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩
  change Result.ok (((Int64.ofInt days * Int64.ofInt 86400 + Int64.ofInt (amzHour s h16) * Int64.ofInt 3600) +
      Int64.ofInt (amzMin s h16) * Int64.ofInt 60) + Int64.ofInt (amzSec s h16), true) = _ ∧ _
  rw [hm1', hm2', hm3', ha1', ha2', ha3']
  exact ⟨rfl, by omega, by omega⟩

/-- Stage 19 BUG FIXED (`sigv4.odin:206` + `schema.odin:206`): `sigv4.parse_amz_unix` now
rejects ANY invalid Gregorian calendar date with `1 <= m <= 12` and `gregorianDaysInMonth y m < d <= 31`
(such as `19000229T000000Z`, `20230229T000000Z`, `20240431T000000Z`) and cleanly returns `(0, false)`! -/
theorem parse_amz_unix_rejects_invalid_calendar (s : OdinString) (h16 : s.size = 16)
    (hT : ∀ h8 : 8 < s.size, s[8]'h8 = (84 : U8))
    (hZ : ∀ h15 : 15 < s.size, s[15]'h15 = (90 : U8))
    (hdigs : ∀ i (hi : i < s.size), i ≠ 8 → i ≠ 15 → isAmzDigit (s[i]'hi) = true)
    (hm1 : 1 ≤ amzMonth s h16) (hm2 : amzMonth s h16 ≤ 12)
    (hd_gt : gregorianDaysInMonth (amzYear s h16) (amzMonth s h16) < amzDay s h16)
    (hd31 : amzDay s h16 ≤ 31)
    (hhh : amzHour s h16 ≤ 23) (hmm : amzMin s h16 ≤ 59) (hss : amzSec s h16 ≤ 60) :
    parse_amz_unix s = .ok ((0 : I64), false) := by
  have hT' : s[8]'(by omega) = (84 : U8) := hT (by omega)
  have hZ' : s[15]'(by omega) = (90 : U8) := hZ (by omega)
  have hdigs' : ∀ i (hi : i < 16), i ≠ 8 → i ≠ 15 → isAmzDigit (s[i]'(by omega)) = true :=
    fun i hi h8 h15 => hdigs i (by omega) h8 h15
  rw [parse_amz_unix_after_format s h16 hT' hZ' hdigs']
  have hdim_pos : 28 ≤ gregorianDaysInMonth (amzYear s h16) (amzMonth s h16) := by
    have hcases : amzMonth s h16 = 1 ∨ amzMonth s h16 = 2 ∨ amzMonth s h16 = 3 ∨
                  amzMonth s h16 = 4 ∨ amzMonth s h16 = 5 ∨ amzMonth s h16 = 6 ∨
                  amzMonth s h16 = 7 ∨ amzMonth s h16 = 8 ∨ amzMonth s h16 = 9 ∨
                  amzMonth s h16 = 10 ∨ amzMonth s h16 = 11 ∨ amzMonth s h16 = 12 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h <;>
      (rw [h]; unfold gregorianDaysInMonth; simp; try (cases isGregorianLeapYear (amzYear s h16) <;> simp))
  have hnotbad : ¬(amzMonth s h16 < 1 ∨ amzMonth s h16 > 12 ∨ amzDay s h16 < 1 ∨ amzDay s h16 > 31 ∨
      amzHour s h16 > 23 ∨ amzMin s h16 > 59 ∨ amzSec s h16 > 60) := by omega
  rw [if_neg hnotbad]
  have hyb := dec4_bounds s h16 hdigs'
  rw [schema_days_from_civil_checked_rejects_invalid_date _ _ _ (by omega) (by omega) hm1 hm2 (Or.inr hd_gt)
        ⟨by unfold i64MinInt; omega, by unfold i64MaxInt; omega⟩,
      result_bind_ok]
  rfl

/-- Universal rejection theorem: `parse_amz_unix` rejects EVERY string that is not a valid
    Gregorian AWS SigV4 timestamp (`¬ isAmzValidCalendar s`) with `.ok (0, false)`. -/
theorem parse_amz_unix_rejects_non_calendar (s : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt) (hnot : ¬ isAmzValidCalendar s) :
    parse_amz_unix s = .ok ((0 : I64), false) := by
  by_cases hsyn : isAmzSyntacticRange s
  · rcases hsyn with ⟨h16, hT, hZ, hdigs, hm1, hm2, hd1, hd31, hhh, hmm, hss⟩
    have hd_gt : gregorianDaysInMonth (amzYear s h16) (amzMonth s h16) < amzDay s h16 := by
      apply Classical.byContradiction
      intro hle
      exact hnot ⟨h16, hT, hZ, hdigs, ⟨hm1, hm2, hd1, by omega⟩, hhh, hmm, hss⟩
    exact parse_amz_unix_rejects_invalid_calendar s h16 (fun _ => hT) (fun _ => hZ)
      (fun i hi h8 h15 => hdigs i (by omega) h8 h15) hm1 hm2 hd_gt hd31 hhh hmm hss
  · exact parse_amz_unix_rejects_malformed s hmax hsyn

theorem parse_amz_unix_no_ub (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    ∃ (v : I64) (ok : OdinBool), parse_amz_unix s = .ok (v, ok) := by
  by_cases hcal : isAmzValidCalendar s
  · rcases hcal with ⟨h16, hT, hZ, hdigs, hgreg, hhh, hmm, hss⟩
    have ⟨heq, _, _⟩ := parse_amz_unix_valid_calendar_exact s h16 (fun _ => hT) (fun _ => hZ)
      (fun i hi h8 h15 => hdigs i (by omega) h8 h15) hgreg hhh hmm hss
    exact ⟨_, true, heq⟩
  · exact ⟨(0 : I64), false, parse_amz_unix_rejects_non_calendar s hmax hcal⟩

/-- Concrete golden test vectors + machine-checked Stage 19 fix verifications (kernel-checked!). -/
theorem parse_amz_unix_vectors :
    parse_amz_unix vecEpoch = .ok ((0 : I64), true) ∧
    parse_amz_unix vec2000Leap = .ok ((951827696 : I64), true) ∧
    parse_amz_unix vec2024Leap = .ok ((1709164800 : I64), true) ∧
    parse_amz_unix vecYear0000 = .ok ((-62167219200 : I64), true) ∧
    parse_amz_unix vecYear9999 = .ok ((253402300799 : I64), true) ∧
    parse_amz_unix vecLeapSec = .ok ((86400 : I64), true) ∧
    parse_amz_unix vecDay2 = .ok ((86400 : I64), true) ∧
    parse_amz_unix vec1900Feb29 = .ok ((0 : I64), false) ∧
    parse_amz_unix vec2023Feb29 = .ok ((0 : I64), false) ∧
    parse_amz_unix vec2024Apr31 = .ok ((0 : I64), false) ∧
    parse_amz_unix vecBadHour = .ok ((0 : I64), false) ∧
    parse_amz_unix vecBadMonth = .ok ((0 : I64), false) ∧
    parse_amz_unix vecBadSep = .ok ((0 : I64), false) ∧
    parse_amz_unix vecShort = .ok ((0 : I64), false) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. `trim_header_val` exactness, length bound, normalization invariants, and idempotence -/

private def trimHdrLoopBody :
    I64 → (OdinString × OdinBool × OdinString) → Result (LoopStep (OdinString × OdinBool × OdinString) OdinString) :=
  fun (i : I64) (__bst_16 : (OdinString × OdinBool × OdinString)) => do
    let (__bst_16_b, __bst_16_sp, __bst_16_t) := __bst_16
    let mut b : OdinString := __bst_16_b
    let mut sp : OdinBool := __bst_16_sp
    let mut t : OdinString := __bst_16_t
    if (← (if ((← sliceGet (t) (i)) == (32 : U8)) then pure true else (do pure (((← sliceGet (t) (i)) == (9 : U8)))))) then do
      if (!(sp)) then do
        b := b.push ((32 : U8))
        let __asgn_17 : OdinBool := true
        sp := __asgn_17
    else do
      b := b.push ((← sliceGet (t) (i)))
      let __asgn_18 : OdinBool := false
      sp := __asgn_18
    return LoopStep.cont (b, sp, t)

private theorem rangeLoopNat_trim_hdr (t acc : OdinString) (sp : Bool) (cur rem : Nat)
    (hsum : cur + rem = t.size) (hmax : (t.size : Int) ≤ i64MaxInt) :
    ∃ sp', rangeLoopNat (cur : Int) rem (acc, sp, t) trimHdrLoopBody =
      .ok (.done (collapseSpacesAux t cur acc sp rem, sp', t)) := by
  induction rem generalizing cur acc sp with
  | zero => exact ⟨sp, rfl⟩
  | succ k ih =>
    unfold rangeLoopNat collapseSpacesAux
    have hcur_lt : cur < t.size := by omega
    have hcur_to : (Int64.ofInt (cur : Int)).toInt = (cur : Int) :=
      int64_toInt_ofInt_nat (by omega)
    have hget : sliceGet t (Int64.ofInt (cur : Int)) = .ok (t[cur]'hcur_lt) :=
      sliceGet_of_lt hcur_to hcur_lt
    have hstep : trimHdrLoopBody (Int64.ofInt (cur : Int)) (acc, sp, t) =
        .ok (.cont (
          if t[cur]'hcur_lt == (32 : U8) || t[cur]'hcur_lt == (9 : U8) then
            if !sp then (acc.push (32 : U8), true, t) else (acc, true, t)
          else (acc.push (t[cur]'hcur_lt), false, t))) := by
      unfold trimHdrLoopBody
      dsimp only
      rw [hget, result_bind_ok]
      cases h32 : (t[cur]'hcur_lt == (32 : U8))
      · simp only [Bool.false_eq_true, Bool.false_or, ↓reduceIte, result_bind_ok, result_pure_eq]
        cases h9 : (t[cur]'hcur_lt == (9 : U8))
        · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure_eq]
        · cases sp <;> rfl
      · simp only [Bool.true_or, ↓reduceIte, result_pure_eq, result_bind_ok]
        cases sp <;> rfl
    rw [hstep, result_bind_ok]
    simp only [hcur_lt, ↓reduceDIte]
    have hcast : (cur : Int) + 1 = ((cur + 1 : Nat) : Int) := by omega
    rw [hcast]
    cases (t[cur]'hcur_lt == (32 : U8) || t[cur]'hcur_lt == (9 : U8))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (acc.push (t[cur]'hcur_lt)) false (cur + 1) (by omega)
    · simp only [↓reduceIte]
      cases sp
      · simp only [Bool.not_false, ↓reduceIte]
        exact ih (acc.push (32 : U8)) true (cur + 1) (by omega)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih acc true (cur + 1) (by omega)

private theorem odinTrimLeftSpaceAux_bounds (s : OdinString) (i rem : Nat) (h : i ≤ s.size) :
    i ≤ odinTrimLeftSpaceAux s i rem ∧ odinTrimLeftSpaceAux s i rem ≤ s.size := by
  induction rem using Nat.strongRecOn generalizing i with
  | ind rem ih =>
    cases rem with
    | zero => simp [odinTrimLeftSpaceAux, h]
    | succ r =>
      unfold odinTrimLeftSpaceAux
      by_cases h0 : i < s.size
      · rw [dif_pos h0]; dsimp only
        by_cases ha : odinIsAsciiSpace (s[i]'h0) = true
        · rw [if_pos ha]; have ⟨h1, h2⟩ := ih r (by omega) (i + 1) (by omega); omega
        · rw [if_neg ha]
          by_cases h1 : i + 1 < s.size
          · rw [dif_pos h1]
            by_cases hb : odinIsSpace2 (s[i]'h0) (s[i + 1]'h1) = true
            · rw [if_pos hb]; have ⟨ha', hb'⟩ := ih (r - 1) (by omega) (i + 2) (by omega); omega
            · rw [if_neg hb]
              by_cases h2 : i + 2 < s.size
              · rw [dif_pos h2]
                by_cases hc : odinIsSpace3 (s[i]'h0) (s[i + 1]'h1) (s[i + 2]'h2) = true
                · rw [if_pos hc]; have ⟨ha', hb'⟩ := ih (r - 2) (by omega) (i + 3) (by omega); omega
                · rw [if_neg hc]; omega
              · rw [dif_neg h2]; omega
          · rw [dif_neg h1]; omega
      · rw [dif_neg h0]; omega

private theorem odinTrimRightSpaceAux_bounds (s : OdinString) (lo hi rem : Nat)
    (h1 : lo ≤ hi) (h2 : hi ≤ s.size) :
    lo ≤ odinTrimRightSpaceAux s lo hi rem ∧ odinTrimRightSpaceAux s lo hi rem ≤ hi := by
  induction rem using Nat.strongRecOn generalizing hi with
  | ind rem ih =>
    cases rem with
    | zero => simp [odinTrimRightSpaceAux, h1]
    | succ r =>
      unfold odinTrimRightSpaceAux
      by_cases h0 : lo < hi ∧ hi ≤ s.size
      · rw [dif_pos h0]; dsimp only
        by_cases ha : odinIsAsciiSpace (s[hi - 1]'(by omega)) = true
        · rw [if_pos ha]; have ⟨ha', hb'⟩ := ih r (by omega) (hi - 1) (by omega) (by omega); omega
        · rw [if_neg ha]
          by_cases hlo2 : lo + 2 ≤ hi
          · rw [dif_pos hlo2]
            by_cases hb : odinIsSpace2 (s[hi - 2]'(by omega)) (s[hi - 1]'(by omega)) = true
            · rw [if_pos hb]; have ⟨ha', hb'⟩ := ih (r - 1) (by omega) (hi - 2) (by omega) (by omega); omega
            · rw [if_neg hb]
              by_cases hlo3 : lo + 3 ≤ hi
              · rw [dif_pos hlo3]
                by_cases hc : odinIsSpace3 (s[hi - 3]'(by omega)) (s[hi - 2]'(by omega)) (s[hi - 1]'(by omega)) = true
                · rw [if_pos hc]; have ⟨ha', hb'⟩ := ih (r - 2) (by omega) (hi - 3) (by omega) (by omega); omega
                · rw [if_neg hc]; omega
              · rw [dif_neg hlo3]; omega
          · rw [dif_neg hlo2]; omega
      · rw [dif_neg h0]; omega

private theorem odinStringTrimSpace_size_le (v : OdinString) :
    (odinStringTrimSpace v).size ≤ v.size := by
  unfold odinStringTrimSpace
  simp [Array.size_extract]; omega

theorem trim_header_val_spec (v : OdinString) (hmax : (v.size : Int) ≤ i64MaxInt) :
    trim_header_val v = .ok (trimHeaderValSpec v) := by
  unfold trim_header_val trimHeaderValSpec collapseSpaces
  dsimp only
  let t := odinStringTrimSpace v
  have ht_max : (t.size : Int) ≤ i64MaxInt := by
    dsimp only [t]; have := odinStringTrimSpace_size_le v; omega
  change (do
      let __do_lift ← sliceLen t
      let __do_lift ← rangeLoop (0 : I64) __do_lift (#[], false, t) trimHdrLoopBody
      match __do_lift with
      | LoopOut.ret __lret_19 => pure __lret_19
      | LoopOut.done __ldone_20 => pure __ldone_20.1) = _
  rw [sliceLen_of_size_le ht_max, result_bind_ok]
  change (rangeLoop (0 : I64) (Int64.ofInt (t.size : Int)) (#[], false, t) trimHdrLoopBody >>= _) = _
  unfold rangeLoop
  have h0 : (0 : I64).toInt = 0 := rfl
  have hsz : (Int64.ofInt (t.size : Int)).toInt = (t.size : Int) := int64_toInt_ofInt_nat ht_max
  by_cases hpos : t.size = 0
  · have hlt : ¬((0 : I64).toInt < (Int64.ofInt (t.size : Int)).toInt) := by omega
    rw [if_neg hlt, hpos]
    rfl
  · have hlt : (0 : I64).toInt < (Int64.ofInt (t.size : Int)).toInt := by omega
    rw [if_pos hlt]
    have hrem : ((Int64.ofInt (t.size : Int)).toInt - (0 : I64).toInt).toNat = t.size := by omega
    rw [hrem, h0]
    obtain ⟨sp', hloop⟩ := rangeLoopNat_trim_hdr t #[] false 0 t.size (by omega) ht_max
    change (rangeLoopNat (0 : Nat) t.size (#[], false, t) trimHdrLoopBody >>= _) = _
    rw [hloop]
    rfl

private theorem collapseSpacesAux_size_le (t acc : OdinString) (sp : Bool) (i rem : Nat) :
    (collapseSpacesAux t i acc sp rem).size ≤ acc.size + rem := by
  induction rem generalizing acc sp i with
  | zero => simp [collapseSpacesAux]
  | succ k ih =>
    unfold collapseSpacesAux
    by_cases h : i < t.size
    · simp only [h, ↓reduceDIte]
      split
      · split
        · have := ih (acc.push (32 : U8)) true (i + 1); simp at this; omega
        · have := ih acc true (i + 1); omega
      · have := ih (acc.push (t[i]'h)) false (i + 1); simp at this; omega
    · simp [h]

theorem trim_header_val_size_bound (v out : OdinString)
    (hmax : (v.size : Int) ≤ i64MaxInt) (hout : trim_header_val v = .ok out) :
    out.size ≤ v.size := by
  rw [trim_header_val_spec v hmax] at hout
  have hEq := Result.ok.inj hout
  subst hEq
  unfold trimHeaderValSpec collapseSpaces
  have h1 := collapseSpacesAux_size_le (odinStringTrimSpace v) #[] false 0 (odinStringTrimSpace v).size
  have h2 := odinStringTrimSpace_size_le v
  simp at h1
  omega

/-- Structural invariants of `collapseSpacesAux`: no `'\t'` (9) and no two consecutive `' '` (32). -/
private theorem collapseSpacesAux_invariants (t acc : OdinString) (sp : Bool) (i rem : Nat)
    (hnoTab : ∀ k (hk : k < acc.size), acc[k]'hk ≠ (9 : U8))
    (hnoDbl : ∀ k (hk : k + 1 < acc.size), ¬(acc[k]'(by omega) = (32 : U8) ∧ acc[k + 1]'hk = (32 : U8)))
    (hsp : ∀ hpos : 0 < acc.size, acc[acc.size - 1]'(by omega) = (32 : U8) → sp = true) :
    let r := collapseSpacesAux t i acc sp rem
    (∀ k (hk : k < r.size), r[k]'hk ≠ (9 : U8)) ∧
    (∀ k (hk : k + 1 < r.size), ¬(r[k]'(by omega) = (32 : U8) ∧ r[k + 1]'hk = (32 : U8))) := by
  induction rem generalizing acc sp i with
  | zero => exact ⟨hnoTab, hnoDbl⟩
  | succ k ih =>
    dsimp only
    unfold collapseSpacesAux
    by_cases h : i < t.size
    · simp only [h, ↓reduceDIte]
      by_cases hw : (t[i]'h == (32 : U8) || t[i]'h == (9 : U8)) = true
      · simp only [hw, ↓reduceIte]
        cases sp
        · simp only [Bool.not_false, ↓reduceIte]
          apply ih (acc.push (32 : U8)) true (i + 1)
          · intro idx hidx
            by_cases hlt : idx < acc.size
            · rw [Array.getElem_push_lt hlt]; exact hnoTab idx hlt
            · have heq : idx = acc.size := by simp at hidx; omega
              subst heq; simp [Array.getElem_push]
          · intro idx hidx
            simp only [Array.size_push] at hidx
            by_cases hlt : idx + 1 < acc.size
            · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hlt]
              exact hnoDbl idx hlt
            · have heq : idx + 1 = acc.size := by omega
              rw [Array.getElem_push_lt (by omega)]
              rintro ⟨hprev, _⟩
              have hpos : 0 < acc.size := by omega
              have := hsp hpos (by simpa [show acc.size - 1 = idx by omega] using hprev)
              cases this
          · intro _ _; rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih acc true (i + 1) hnoTab hnoDbl (fun _ _ => rfl)
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        have hne32 : t[i]'h ≠ (32 : U8) := by
          intro heq; rw [heq] at hw; exact hw (by decide)
        have hne9 : t[i]'h ≠ (9 : U8) := by
          intro heq; rw [heq] at hw; exact hw (by decide)
        apply ih (acc.push (t[i]'h)) false (i + 1)
        · intro idx hidx
          by_cases hlt : idx < acc.size
          · rw [Array.getElem_push_lt hlt]; exact hnoTab idx hlt
          · have heq : idx = acc.size := by simp at hidx; omega
            subst heq; simp [Array.getElem_push, hne9]
        · intro idx hidx
          simp only [Array.size_push] at hidx
          by_cases hlt : idx + 1 < acc.size
          · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hlt]
            exact hnoDbl idx hlt
          · have heq : idx + 1 = acc.size := by omega
            rintro ⟨_, hlast⟩
            simp [heq, Array.getElem_push] at hlast
            exact hne32 hlast
        · intro _ hlast
          simp [Array.getElem_push] at hlast
          exact absurd hlast hne32
    · simp only [h, ↓reduceDIte]; exact ⟨hnoTab, hnoDbl⟩

theorem trim_header_val_no_tab_no_double_space (v out : OdinString)
    (hmax : (v.size : Int) ≤ i64MaxInt) (hout : trim_header_val v = .ok out) :
    (∀ k (hk : k < out.size), out[k]'hk ≠ (9 : U8)) ∧
    (∀ k (hk : k + 1 < out.size), ¬(out[k]'(Nat.lt_of_succ_lt hk) = (32 : U8) ∧ out[k + 1]'hk = (32 : U8))) := by
  rw [trim_header_val_spec v hmax] at hout
  have hEq := Result.ok.inj hout
  subst hEq
  unfold trimHeaderValSpec collapseSpaces
  exact collapseSpacesAux_invariants (odinStringTrimSpace v) #[] false 0 (odinStringTrimSpace v).size
    (fun _ hk => by simp at hk) (fun _ hk => by simp at hk) (fun hpos => by simp at hpos)

/-- If `s` has no `'\t'` and no two consecutive `' '`, then `collapseSpaces s = s`. -/
private theorem collapseSpacesAux_id_of_clean (s : OdinString)
    (hnoTab : ∀ k (hk : k < s.size), s[k]'hk ≠ (9 : U8))
    (hnoDbl : ∀ k (hk : k + 1 < s.size), ¬(s[k]'(by omega) = (32 : U8) ∧ s[k + 1]'hk = (32 : U8)))
    (i rem : Nat) (hsum : i + rem = s.size)
    (sp : Bool) (hsp : sp = true → ∃ hpos : 0 < i, s[i - 1]'(by omega) = (32 : U8)) :
    collapseSpacesAux s i (s.extract 0 i) sp rem = s := by
  induction rem generalizing i sp with
  | zero =>
    unfold collapseSpacesAux
    apply array_ext_get
    · rw [extract_size_of_le s 0 i (by omega)]; omega
    · intro k ha hb; simp [extract_get_of_lt s 0 i k ha]
  | succ k ih =>
    unfold collapseSpacesAux
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte]
    have hpush : (s.extract 0 i).push (s[i]'hi) = s.extract 0 (i + 1) := by
      apply array_ext_get
      · simp [extract_size_of_le s 0 (i + 1) (by omega)]
      · intro idx ha hb
        have hsz_i : (s.extract 0 i).size = i := extract_size_of_le s 0 i (by omega)
        rw [extract_get_of_lt]
        by_cases hlt : idx < i
        · rw [Array.getElem_push_lt (by omega), extract_get_of_lt]
        · have heq : idx = i := by simp at ha; omega
          subst heq; simp [Array.getElem_push, hsz_i]
    have hne9 : s[i]'hi ≠ (9 : U8) := hnoTab i hi
    by_cases h32 : s[i]'hi = (32 : U8)
    · have hw : (s[i]'hi == (32 : U8) || s[i]'hi == (9 : U8)) = true := by rw [h32]; rfl
      simp only [hw, ↓reduceIte]
      have hspF : sp = false := by
        cases hsp0 : sp
        · rfl
        · obtain ⟨hpos, hprev⟩ := hsp hsp0
          exfalso
          have := hnoDbl (i - 1) (by omega)
          have hidx : i - 1 + 1 = i := by omega
          exact this ⟨hprev, by simpa [hidx] using h32⟩
      simp only [hspF, Bool.not_false, ↓reduceIte]
      rw [← h32, hpush]
      exact ih (i + 1) (by omega) true (fun _ => ⟨by omega, by simpa using h32⟩)
    · have hw : (s[i]'hi == (32 : U8) || s[i]'hi == (9 : U8)) = false := by
        simp [beq_eq_false_iff_ne.mpr h32, beq_eq_false_iff_ne.mpr hne9]
      simp only [hw, Bool.false_eq_true, ↓reduceIte]
      rw [hpush]
      exact ih (i + 1) (by omega) false (fun h => by cases h)

/-- Helper: `odinTrimLeftSpaceAux` stops at a non-space prefix. -/
private theorem odinTrimLeftSpaceAux_stops (s : OdinString) (i rem : Nat) (h : i + rem = s.size) :
    let lo := odinTrimLeftSpaceAux s i rem
    (∀ h0 : lo < s.size, odinIsAsciiSpace (s[lo]'h0) = false) ∧
    (∀ h1 : lo + 1 < s.size, odinIsSpace2 (s[lo]'(by omega)) (s[lo + 1]'h1) = false) ∧
    (∀ h2 : lo + 2 < s.size, odinIsSpace3 (s[lo]'(by omega)) (s[lo + 1]'(by omega)) (s[lo + 2]'h2) = false) := by
  induction rem using Nat.strongRecOn generalizing i with
  | ind rem ih =>
    cases rem with
    | zero =>
      refine ⟨fun h0 => by simp [odinTrimLeftSpaceAux] at h0; omega,
              fun h1 => by simp [odinTrimLeftSpaceAux] at h1; omega,
              fun h2 => by simp [odinTrimLeftSpaceAux] at h2; omega⟩
    | succ r =>
      dsimp only
      unfold odinTrimLeftSpaceAux
      have h0 : i < s.size := by omega
      simp only [h0, ↓reduceDIte]
      by_cases ha : odinIsAsciiSpace (s[i]'h0) = true
      · simp only [ha, ↓reduceIte]; exact ih r (by omega) (i + 1) (by omega)
      · have haF : odinIsAsciiSpace (s[i]'h0) = false := Bool.eq_false_iff.mpr ha
        simp only [haF, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : i + 1 < s.size
        · simp only [h1, ↓reduceDIte]
          by_cases hb : odinIsSpace2 (s[i]'h0) (s[i + 1]'h1) = true
          · simp only [hb, ↓reduceIte]; exact ih (r - 1) (by omega) (i + 2) (by omega)
          · have hbF : odinIsSpace2 (s[i]'h0) (s[i + 1]'h1) = false := Bool.eq_false_iff.mpr hb
            simp only [hbF, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : i + 2 < s.size
            · simp only [h2, ↓reduceDIte]
              by_cases hc : odinIsSpace3 (s[i]'h0) (s[i + 1]'h1) (s[i + 2]'h2) = true
              · simp only [hc, ↓reduceIte]; exact ih (r - 2) (by omega) (i + 3) (by omega)
              · have hcF : odinIsSpace3 (s[i]'h0) (s[i + 1]'h1) (s[i + 2]'h2) = false := Bool.eq_false_iff.mpr hc
                simp only [hcF, Bool.false_eq_true, ↓reduceIte]
                exact ⟨fun _ => haF, fun _ => hbF, fun _ => trivial⟩
            · simp only [h2, ↓reduceDIte]
              exact ⟨fun _ => haF, fun _ => hbF, fun hx => False.elim hx⟩
        · simp only [h1, ↓reduceDIte]
          exact ⟨fun _ => haF, fun hx => False.elim hx, fun hx => absurd (by omega : i + 1 < s.size) h1⟩

/-- Helper: `odinTrimRightSpaceAux` stops at a non-space suffix. -/
private theorem odinTrimRightSpaceAux_stops (s : OdinString) (lo hi rem : Nat)
    (h1 : lo ≤ hi) (h2 : hi ≤ s.size) (h3 : rem = hi - lo) :
    let hi' := odinTrimRightSpaceAux s lo hi rem
    (∀ h0 : lo < hi', odinIsAsciiSpace (s[hi' - 1]'(by have := (odinTrimRightSpaceAux_bounds s lo hi rem h1 h2).2; omega)) = false) ∧
    (∀ h1' : lo + 2 ≤ hi', odinIsSpace2 (s[hi' - 2]'(by have := (odinTrimRightSpaceAux_bounds s lo hi rem h1 h2).2; omega))
      (s[hi' - 1]'(by have := (odinTrimRightSpaceAux_bounds s lo hi rem h1 h2).2; omega)) = false) ∧
    (∀ h2' : lo + 3 ≤ hi', odinIsSpace3 (s[hi' - 3]'(by have := (odinTrimRightSpaceAux_bounds s lo hi rem h1 h2).2; omega))
      (s[hi' - 2]'(by have := (odinTrimRightSpaceAux_bounds s lo hi rem h1 h2).2; omega))
      (s[hi' - 1]'(by have := (odinTrimRightSpaceAux_bounds s lo hi rem h1 h2).2; omega)) = false) := by
  induction rem using Nat.strongRecOn generalizing hi with
  | ind rem ih =>
    cases rem with
    | zero =>
      refine ⟨fun h0 => by simp [odinTrimRightSpaceAux] at h0; omega,
              fun h1' => by simp [odinTrimRightSpaceAux] at h1'; omega,
              fun h2' => by simp [odinTrimRightSpaceAux] at h2'; omega⟩
    | succ r =>
      dsimp only
      unfold odinTrimRightSpaceAux
      have h0 : lo < hi ∧ hi ≤ s.size := by omega
      simp only [h0.1, h0.2, and_self, ↓reduceDIte]
      by_cases ha : odinIsAsciiSpace (s[hi - 1]'(by omega)) = true
      · simp only [ha, ↓reduceIte]; exact ih r (by omega) (hi - 1) (by omega) (by omega) (by omega)
      · have haF : odinIsAsciiSpace (s[hi - 1]'(by omega)) = false := Bool.eq_false_iff.mpr ha
        simp only [haF, Bool.false_eq_true, ↓reduceIte]
        by_cases hlo2 : lo + 2 ≤ hi
        · simp only [hlo2, ↓reduceDIte]
          by_cases hb : odinIsSpace2 (s[hi - 2]'(by omega)) (s[hi - 1]'(by omega)) = true
          · simp only [hb, ↓reduceIte]; exact ih (r - 1) (by omega) (hi - 2) (by omega) (by omega) (by omega)
          · have hbF : odinIsSpace2 (s[hi - 2]'(by omega)) (s[hi - 1]'(by omega)) = false := Bool.eq_false_iff.mpr hb
            simp only [hbF, Bool.false_eq_true, ↓reduceIte]
            by_cases hlo3 : lo + 3 ≤ hi
            · simp only [hlo3, ↓reduceDIte]
              by_cases hc : odinIsSpace3 (s[hi - 3]'(by omega)) (s[hi - 2]'(by omega)) (s[hi - 1]'(by omega)) = true
              · simp only [hc, ↓reduceIte]; exact ih (r - 2) (by omega) (hi - 3) (by omega) (by omega) (by omega)
              · have hcF : odinIsSpace3 (s[hi - 3]'(by omega)) (s[hi - 2]'(by omega)) (s[hi - 1]'(by omega)) = false := Bool.eq_false_iff.mpr hc
                simp only [hcF, Bool.false_eq_true, ↓reduceIte]
                exact ⟨fun _ => haF, fun _ => hbF, fun _ => trivial⟩
            · simp only [hlo3, ↓reduceDIte]
              exact ⟨fun _ => haF, fun _ => hbF, fun hx => False.elim hx⟩
        · simp only [hlo2, ↓reduceDIte]
          exact ⟨fun _ => haF, fun hx => False.elim hx, fun hx => absurd (by omega : lo + 2 ≤ hi) hlo2⟩

/-- `collapseSpacesAux` preserves existing `acc` prefix and only appends new bytes. -/
private theorem collapseSpacesAux_prefix (t acc : OdinString) (sp : Bool) (i rem : Nat) :
    acc.size ≤ (collapseSpacesAux t i acc sp rem).size ∧
    ∀ k (hk : k < acc.size),
      (collapseSpacesAux t i acc sp rem)[k]'(by
        have : acc.size ≤ (collapseSpacesAux t i acc sp rem).size := by
          clear hk; induction rem generalizing acc sp i with
          | zero => simp [collapseSpacesAux]
          | succ m ihm =>
            unfold collapseSpacesAux
            by_cases h : i < t.size
            · simp only [h, ↓reduceDIte]
              split
              · split
                · have := ihm (acc.push (32 : U8)) true (i + 1); simp at this; omega
                · exact ihm acc true (i + 1)
              · have := ihm (acc.push (t[i]'h)) false (i + 1); simp at this; omega
            · simp [h]
        omega) = acc[k]'hk := by
  induction rem generalizing acc sp i with
  | zero => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | succ m ih =>
    unfold collapseSpacesAux
    by_cases h : i < t.size
    · simp only [h, ↓reduceDIte]
      split
      · split
        · have ⟨hsz, hpr⟩ := ih (acc.push (32 : U8)) true (i + 1)
          refine ⟨by simp at hsz; omega, fun k hk => ?_⟩
          have h1 := hpr k (by simp; omega)
          rw [Array.getElem_push_lt hk] at h1
          exact h1
        · exact ih acc true (i + 1)
      · have ⟨hsz, hpr⟩ := ih (acc.push (t[i]'h)) false (i + 1)
        refine ⟨by simp at hsz; omega, fun k hk => ?_⟩
        have h1 := hpr k (by simp; omega)
        rw [Array.getElem_push_lt hk] at h1
        exact h1
    · simp only [h, ↓reduceDIte]; exact ⟨Nat.le_refl _, fun _ _ => trivial⟩

/-- Last bytes of `collapseSpacesAux` when the last byte of `t` is non-`' '`/non-`'\t'`. -/
private theorem collapseSpacesAux_last1 (t : OdinString) (htpos : 0 < t.size)
    (hne32 : t[t.size - 1]'(by omega) ≠ (32 : U8)) (hne9 : t[t.size - 1]'(by omega) ≠ (9 : U8))
    (acc : OdinString) (sp : Bool) (i rem : Nat)
    (hsum : i + rem = t.size) (hpos : 0 < rem) :
    let r := collapseSpacesAux t i acc sp rem
    ∃ hposR : 0 < r.size, r[r.size - 1]'(by omega) = t[t.size - 1]'(by omega) := by
  induction rem generalizing acc sp i with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      dsimp only
      unfold collapseSpacesAux
      have hi : i < t.size := by omega
      have heq : i = t.size - 1 := by omega
      simp only [hi, ↓reduceDIte]
      have hw : (t[i]'hi == (32 : U8) || t[i]'hi == (9 : U8)) = false := by
        have h1 : (t[i]'hi == (32 : U8)) = false := beq_eq_false_iff_ne.mpr (by simpa [heq] using hne32)
        have h2 : (t[i]'hi == (9 : U8)) = false := beq_eq_false_iff_ne.mpr (by simpa [heq] using hne9)
        rw [h1, h2]; rfl
      simp only [hw, Bool.false_eq_true, ↓reduceIte]
      unfold collapseSpacesAux
      refine ⟨by simp, ?_⟩
      simp [Array.getElem_push, heq]
    | succ m' =>
      dsimp only
      unfold collapseSpacesAux
      have hi : i < t.size := by omega
      simp only [hi, ↓reduceDIte]
      split
      · split
        · exact ih (acc.push (32 : U8)) true (i + 1) (by omega) (by omega)
        · exact ih acc true (i + 1) (by omega) (by omega)
      · exact ih (acc.push (t[i]'hi)) false (i + 1) (by omega) (by omega)

/-- Step function for `collapseSpacesAux` returning both output array and `sp` flag. -/
private def collapseSpacesState (t acc : OdinString) (sp : Bool) (i : Nat) : Nat → OdinString × Bool
  | 0 => (acc, sp)
  | rem + 1 =>
    if h : i < t.size then
      let c := t[i]'h
      if c == (32 : U8) || c == (9 : U8) then
        if !sp then collapseSpacesState t (acc.push (32 : U8)) true (i + 1) rem
        else collapseSpacesState t acc true (i + 1) rem
      else
        collapseSpacesState t (acc.push c) false (i + 1) rem
    else (acc, sp)

private theorem collapseSpacesState_succ (t acc : OdinString) (sp : Bool) (i rem : Nat) :
    collapseSpacesState t acc sp i (rem + 1) =
      if h : i < t.size then
        let c := t[i]'h
        if c == (32 : U8) || c == (9 : U8) then
          if !sp then collapseSpacesState t (acc.push (32 : U8)) true (i + 1) rem
          else collapseSpacesState t acc true (i + 1) rem
        else
          collapseSpacesState t (acc.push c) false (i + 1) rem
      else (acc, sp) := rfl

private theorem collapseSpacesState_fst (t acc : OdinString) (sp : Bool) (i rem : Nat) :
    (collapseSpacesState t acc sp i rem).1 = collapseSpacesAux t i acc sp rem := by
  induction rem generalizing i acc sp with
  | zero => rfl
  | succ k ih =>
    unfold collapseSpacesState collapseSpacesAux
    by_cases h : i < t.size
    · simp only [h, ↓reduceDIte]
      split
      · split
        · exact ih (acc.push (32 : U8)) true (i + 1)
        · exact ih acc true (i + 1)
      · exact ih (acc.push (t[i]'h)) false (i + 1)
    · simp [h]

private theorem collapseSpacesState_add (t acc : OdinString) (sp : Bool) (i a b : Nat) :
    collapseSpacesState t acc sp i (a + b) =
      let st := collapseSpacesState t acc sp i a
      collapseSpacesState t st.1 st.2 (i + a) b := by
  induction a generalizing acc sp i with
  | zero => simp [collapseSpacesState]
  | succ k ih =>
    have hadd : (k + 1) + b = (k + b) + 1 := by omega
    rw [hadd, collapseSpacesState_succ]
    dsimp only
    rw [collapseSpacesState_succ t acc sp i k]
    by_cases h : i < t.size
    · simp only [h, ↓reduceDIte]
      split
      · split
        · have h' := ih (acc.push (32 : U8)) true (i + 1)
          rw [show i + 1 + k = i + (k + 1) by omega] at h'; exact h'
        · have h' := ih acc true (i + 1)
          rw [show i + 1 + k = i + (k + 1) by omega] at h'; exact h'
      · have h' := ih (acc.push (t[i]'h)) false (i + 1)
        rw [show i + 1 + k = i + (k + 1) by omega] at h'; exact h'
    · simp only [h, ↓reduceDIte]
      clear ih
      induction b generalizing i with
      | zero => rfl
      | succ m ihm =>
        rw [collapseSpacesState_succ]
        have h' : ¬(i + (k + 1) < t.size) := by omega
        simp [h']

private theorem collapseSpacesState_sp_last (t acc : OdinString) (sp : Bool) (i rem : Nat)
    (hsp : sp = true → ∃ hpos : 0 < acc.size, acc[acc.size - 1]'(by omega) = (32 : U8)) :
    let st := collapseSpacesState t acc sp i rem
    st.2 = true → ∃ hpos : 0 < st.1.size, st.1[st.1.size - 1]'(by omega) = (32 : U8) := by
  induction rem generalizing acc sp i with
  | zero => exact hsp
  | succ k ih =>
    dsimp only
    unfold collapseSpacesState
    by_cases h : i < t.size
    · simp only [h, ↓reduceDIte]
      split
      · cases sp
        · simp only [Bool.not_false, ↓reduceIte]
          apply ih (acc.push (32 : U8)) true (i + 1)
          intro _; exact ⟨by simp, by simp [Array.getElem_push]⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih acc true (i + 1) hsp
      · exact ih (acc.push (t[i]'h)) false (i + 1) (fun hf => by cases hf)
    · simp only [h, ↓reduceDIte]; exact hsp

/-- Key backward peel lemma: if `collapseSpacesState t #[] false 0 n` produces an array whose
last byte is NOT `' '` (32), then `t[n - 1]` equals that last byte AND the preceding `n - 1`
input bytes produced `r.pop`! -/
private theorem collapseSpaces_peel_last (t : OdinString) (n : Nat) (hn : n ≤ t.size)
    (r : OdinString) (sp : Bool) (hr : collapseSpacesState t #[] false 0 n = (r, sp))
    (hpos : 0 < r.size) (hne32 : r[r.size - 1]'(by omega) ≠ (32 : U8)) :
    ∃ (hn1 : 0 < n) (sp' : Bool),
      t[n - 1]'(by omega) = r[r.size - 1]'(by omega) ∧
      collapseSpacesState t #[] false 0 (n - 1) = (r.pop, sp') := by
  cases n with
  | zero => simp [collapseSpacesState] at hr; rw [hr.1] at hpos; simp at hpos
  | succ m =>
    have hsplit := collapseSpacesState_add t #[] false 0 m 1
    simp only [Nat.zero_add] at hsplit
    rw [hr] at hsplit
    cases hm : collapseSpacesState t #[] false 0 m with
    | mk acc' sp' =>
      rw [hm] at hsplit
      unfold collapseSpacesState at hsplit
      have hlt : m < t.size := by omega
      simp only [hlt, ↓reduceDIte] at hsplit
      by_cases hw : (t[m]'hlt == (32 : U8) || t[m]'hlt == (9 : U8)) = true
      · simp only [hw, ↓reduceIte] at hsplit
        cases sp'
        · simp only [Bool.not_false, ↓reduceIte] at hsplit
          have hr_eq : r = acc'.push (32 : U8) := (Prod.mk.inj hsplit).1
          exfalso; apply hne32
          simp [hr_eq, Array.getElem_push]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsplit
          have hr_eq : r = acc' := (Prod.mk.inj hsplit).1
          have hlast := collapseSpacesState_sp_last t #[] false 0 m (fun hf => by cases hf)
          simp only [hm] at hlast
          obtain ⟨hp', hl'⟩ := hlast trivial
          exfalso; apply hne32
          simpa [hr_eq] using hl'
      · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hsplit
        have hr_eq : r = acc'.push (t[m]'hlt) := (Prod.mk.inj hsplit).1
        refine ⟨by omega, sp', ?_, ?_⟩
        · simp [hr_eq, Array.getElem_push]
        · have hm1 : m + 1 - 1 = m := by omega
          rw [hm1, hm, hr_eq, Array.pop_push]

private theorem space2_bytes_ne32_ne9 (b0 b1 : U8) (h : odinIsSpace2 b0 b1 = true) :
    b0 ≠ (32 : U8) ∧ b0 ≠ (9 : U8) ∧ b1 ≠ (32 : U8) ∧ b1 ≠ (9 : U8) := by
  unfold odinIsSpace2 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl | rfl⟩ <;> decide

private theorem space3_bytes_ne32_ne9 (b0 b1 b2 : U8) (h : odinIsSpace3 b0 b1 b2 = true) :
    b0 ≠ (32 : U8) ∧ b0 ≠ (9 : U8) ∧ b1 ≠ (32 : U8) ∧ b1 ≠ (9 : U8) ∧ b2 ≠ (32 : U8) ∧ b2 ≠ (9 : U8) := by
  unfold odinIsSpace3 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, h2⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩)
  · decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
    · intro heq; rw [heq] at h2; rcases h2 with (((⟨h1, _⟩ | h1) | h1) | h1) <;> exact absurd h1 (by decide)
    · intro heq; rw [heq] at h2; rcases h2 with (((⟨h1, _⟩ | h1) | h1) | h1) <;> exact absurd h1 (by decide)
  · decide
  · decide

private theorem odinStringTrimSpace_id_of_clean (s : OdinString)
    (hl0 : ∀ h0 : 0 < s.size, odinIsAsciiSpace (s[0]'h0) = false)
    (hl1 : ∀ h1 : 1 < s.size, odinIsSpace2 (s[0]'(by omega)) (s[1]'h1) = false)
    (hl2 : ∀ h2 : 2 < s.size, odinIsSpace3 (s[0]'(by omega)) (s[1]'(by omega)) (s[2]'h2) = false)
    (hr0 : ∀ h0 : 0 < s.size, odinIsAsciiSpace (s[s.size - 1]'(by omega)) = false)
    (hr1 : ∀ h1 : 2 ≤ s.size, odinIsSpace2 (s[s.size - 2]'(by omega)) (s[s.size - 1]'(by omega)) = false)
    (hr2 : ∀ h2 : 3 ≤ s.size, odinIsSpace3 (s[s.size - 3]'(by omega)) (s[s.size - 2]'(by omega)) (s[s.size - 1]'(by omega)) = false) :
    odinStringTrimSpace s = s := by
  unfold odinStringTrimSpace
  have hlo : odinTrimLeftSpaceAux s 0 s.size = 0 := by
    cases hsz : s.size with
    | zero => unfold odinTrimLeftSpaceAux; rfl
    | succ k =>
      unfold odinTrimLeftSpaceAux
      have h0 : 0 < s.size := by omega
      rw [dif_pos h0]; dsimp only
      rw [hl0 h0, if_neg (by decide)]
      by_cases h1 : 1 < s.size
      · rw [dif_pos h1, hl1 h1, if_neg (by decide)]
        by_cases h2 : 2 < s.size
        · rw [dif_pos h2, hl2 h2, if_neg (by decide)]
        · rw [dif_neg h2]
      · rw [dif_neg h1]
  rw [hlo]; dsimp only
  rw [Nat.sub_zero]
  have hhi : odinTrimRightSpaceAux s 0 s.size s.size = s.size := by
    cases hsz : s.size with
    | zero => unfold odinTrimRightSpaceAux; rfl
    | succ k =>
      unfold odinTrimRightSpaceAux
      have h0 : 0 < k + 1 ∧ k + 1 ≤ s.size := by omega
      rw [dif_pos h0]; dsimp only
      have hsr0 : odinIsAsciiSpace (s[k + 1 - 1]'(by omega)) = false := by
        simpa [hsz] using hr0 (by omega)
      rw [hsr0, if_neg (by decide)]
      by_cases h1 : 0 + 2 ≤ k + 1
      · rw [dif_pos h1]
        have hsr1 : odinIsSpace2 (s[k + 1 - 2]'(by omega)) (s[k + 1 - 1]'(by omega)) = false := by
          simpa [hsz] using hr1 (by omega)
        rw [hsr1, if_neg (by decide)]
        by_cases h2 : 0 + 3 ≤ k + 1
        · rw [dif_pos h2]
          have hsr2 : odinIsSpace3 (s[k + 1 - 3]'(by omega)) (s[k + 1 - 2]'(by omega)) (s[k + 1 - 1]'(by omega)) = false := by
            simpa [hsz] using hr2 (by omega)
          rw [hsr2, if_neg (by decide)]
        · rw [dif_neg h2]
      · rw [dif_neg h1]
  rw [hhi]
  apply array_ext_get
  · rw [extract_size_of_le s 0 s.size (Nat.le_refl _)]; omega
  · intro i ha hb; simp [extract_get_of_lt s 0 s.size i ha]

private theorem trimSpace_boundaries (v : OdinString) :
    let t := odinStringTrimSpace v
    (∀ h0 : 0 < t.size, odinIsAsciiSpace (t[0]'h0) = false) ∧
    (∀ h1 : 1 < t.size, odinIsSpace2 (t[0]'(by omega)) (t[1]'h1) = false) ∧
    (∀ h2 : 2 < t.size, odinIsSpace3 (t[0]'(by omega)) (t[1]'(by omega)) (t[2]'h2) = false) ∧
    (∀ h0 : 0 < t.size, odinIsAsciiSpace (t[t.size - 1]'(by omega)) = false) ∧
    (∀ h1 : 2 ≤ t.size, odinIsSpace2 (t[t.size - 2]'(by omega)) (t[t.size - 1]'(by omega)) = false) ∧
    (∀ h2 : 3 ≤ t.size, odinIsSpace3 (t[t.size - 3]'(by omega)) (t[t.size - 2]'(by omega)) (t[t.size - 1]'(by omega)) = false) := by
  dsimp only
  unfold odinStringTrimSpace
  dsimp only
  let lo := odinTrimLeftSpaceAux v 0 v.size
  let hi := odinTrimRightSpaceAux v lo v.size (v.size - lo)
  have hlo_b := odinTrimLeftSpaceAux_bounds v 0 v.size (Nat.zero_le _)
  have hhi_b := odinTrimRightSpaceAux_bounds v lo v.size (v.size - lo) hlo_b.2 (Nat.le_refl _)
  have hlo_s := odinTrimLeftSpaceAux_stops v 0 v.size (by omega)
  have hhi_s := odinTrimRightSpaceAux_stops v lo v.size (v.size - lo) hlo_b.2 (Nat.le_refl _) rfl
  have hsz : (v.extract lo hi).size = hi - lo := extract_size_of_le v lo hi hhi_b.2
  change (∀ h0 : 0 < (v.extract lo hi).size, odinIsAsciiSpace ((v.extract lo hi)[0]'h0) = false) ∧
    (∀ h1 : 1 < (v.extract lo hi).size, odinIsSpace2 ((v.extract lo hi)[0]'(by omega)) ((v.extract lo hi)[1]'h1) = false) ∧
    (∀ h2 : 2 < (v.extract lo hi).size, odinIsSpace3 ((v.extract lo hi)[0]'(by omega)) ((v.extract lo hi)[1]'(by omega)) ((v.extract lo hi)[2]'h2) = false) ∧
    (∀ h0 : 0 < (v.extract lo hi).size, odinIsAsciiSpace ((v.extract lo hi)[(v.extract lo hi).size - 1]'(by omega)) = false) ∧
    (∀ h1 : 2 ≤ (v.extract lo hi).size, odinIsSpace2 ((v.extract lo hi)[(v.extract lo hi).size - 2]'(by omega)) ((v.extract lo hi)[(v.extract lo hi).size - 1]'(by omega)) = false) ∧
    (∀ h2 : 3 ≤ (v.extract lo hi).size, odinIsSpace3 ((v.extract lo hi)[(v.extract lo hi).size - 3]'(by omega)) ((v.extract lo hi)[(v.extract lo hi).size - 2]'(by omega)) ((v.extract lo hi)[(v.extract lo hi).size - 1]'(by omega)) = false)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [extract_get_of_lt]; simpa using hlo_s.1 (by omega)
  · intro h1; rw [extract_get_of_lt, extract_get_of_lt]; simpa using hlo_s.2.1 (by omega)
  · intro h2; rw [extract_get_of_lt, extract_get_of_lt, extract_get_of_lt]; simpa using hlo_s.2.2 (by omega)
  · intro h0
    rw [extract_get_of_lt]
    have hidx : lo + ((v.extract lo hi).size - 1) = hi - 1 := by omega
    have hres := hhi_s.1 (by omega)
    simp only [hidx]; exact hres
  · intro h1
    rw [extract_get_of_lt, extract_get_of_lt]
    have hidx1 : lo + ((v.extract lo hi).size - 2) = hi - 2 := by omega
    have hidx2 : lo + ((v.extract lo hi).size - 1) = hi - 1 := by omega
    have hres := hhi_s.2.1 (by omega)
    simp only [hidx1, hidx2]; exact hres
  · intro h2
    rw [extract_get_of_lt, extract_get_of_lt, extract_get_of_lt]
    have hidx1 : lo + ((v.extract lo hi).size - 3) = hi - 3 := by omega
    have hidx2 : lo + ((v.extract lo hi).size - 2) = hi - 2 := by omega
    have hidx3 : lo + ((v.extract lo hi).size - 1) = hi - 1 := by omega
    have hres := hhi_s.2.2 (by omega)
    simp only [hidx1, hidx2, hidx3]; exact hres

theorem trimHeaderValSpec_idempotent (v : OdinString) :
    trimHeaderValSpec (trimHeaderValSpec v) = trimHeaderValSpec v := by
  let t := odinStringTrimSpace v
  have htb := trimSpace_boundaries v
  have hclean_r := collapseSpacesAux_invariants t #[] false 0 t.size
    (fun _ hk => by simp at hk) (fun _ hk => by simp at hk) (fun hpos => by simp at hpos)
  let r := collapseSpaces t
  have htrim_r : odinStringTrimSpace r = r := by
    apply odinStringTrimSpace_id_of_clean r
    · -- hl0: r[0] is not ASCII space
      intro h0
      cases ht0 : t.size with
      | zero =>
        have : r = #[] := by simp [r, collapseSpaces, ht0, collapseSpacesAux]
        rw [this] at h0; simp at h0
      | succ k =>
        have hnt0 : odinIsAsciiSpace (t[0]'(by omega)) = false := htb.1 (by change 0 < t.size; omega)
        have hne32 : t[0]'(by omega) ≠ (32 : U8) := by
          intro heq; rw [heq] at hnt0; exact absurd hnt0 (by decide)
        have hne9 : t[0]'(by omega) ≠ (9 : U8) := by
          intro heq; rw [heq] at hnt0; exact absurd hnt0 (by decide)
        have hr_step : r = collapseSpacesAux t 1 (#[t[0]'(by omega)]) false k := by
          have h1 : r = collapseSpacesAux t 0 #[] false (k + 1) := by dsimp only [r, collapseSpaces]; rw [ht0]
          rw [h1]; conv => lhs; unfold collapseSpacesAux
          rw [dif_pos (by omega)]; dsimp only
          have hw : (t[0]'(by omega) == (32 : U8) || t[0]'(by omega) == (9 : U8)) = false := by
            simp [beq_eq_false_iff_ne.mpr hne32, beq_eq_false_iff_ne.mpr hne9]
          rw [hw, if_neg (by decide)]; rfl
        have hr0 : r[0]'h0 = t[0]'(by omega) := by
          have hp := (collapseSpacesAux_prefix t (#[t[0]'(by omega)]) false 1 k).2 0 (by simp)
          simpa [hr_step] using hp
        rw [hr0]; exact hnt0
    · -- hl1: (r[0], r[1]) is not 2-byte Unicode space
      intro h1
      rw [Bool.eq_false_iff]; intro hs2
      have hne := space2_bytes_ne32_ne9 _ _ hs2
      cases ht0 : t.size with
      | zero =>
        have : r = #[] := by simp [r, collapseSpaces, ht0, collapseSpacesAux]
        rw [this] at h1; simp at h1
      | succ k =>
        have hnt0 : odinIsAsciiSpace (t[0]'(by omega)) = false := htb.1 (by change 0 < t.size; omega)
        have hne32_0 : t[0]'(by omega) ≠ (32 : U8) := fun heq => absurd (heq ▸ hnt0) (by decide)
        have hne9_0 : t[0]'(by omega) ≠ (9 : U8) := fun heq => absurd (heq ▸ hnt0) (by decide)
        have hr_step1 : r = collapseSpacesAux t 1 (#[t[0]'(by omega)]) false k := by
          have h1' : r = collapseSpacesAux t 0 #[] false (k + 1) := by dsimp only [r, collapseSpaces]; rw [ht0]
          rw [h1']; conv => lhs; unfold collapseSpacesAux
          rw [dif_pos (by omega)]; dsimp only
          have hw : (t[0]'(by omega) == (32 : U8) || t[0]'(by omega) == (9 : U8)) = false := by
            simp [beq_eq_false_iff_ne.mpr hne32_0, beq_eq_false_iff_ne.mpr hne9_0]
          rw [hw, if_neg (by decide)]; rfl
        cases k with
        | zero =>
          simp [collapseSpacesAux] at hr_step1
          rw [hr_step1] at h1; simp at h1
        | succ k' =>
          have h1t : 1 < t.size := by omega
          by_cases hw1 : (t[1]'h1t == (32 : U8) || t[1]'h1t == (9 : U8)) = true
          · have hr_step2 : r = collapseSpacesAux t 2 (#[t[0]'(by omega), (32 : U8)]) true k' := by
              rw [hr_step1]; conv => lhs; unfold collapseSpacesAux
              rw [dif_pos h1t]; dsimp only; rw [hw1, if_pos rfl]; rfl
            have hr1 : r[1]'h1 = (32 : U8) := by
              have hp := (collapseSpacesAux_prefix t (#[t[0]'(by omega), (32 : U8)]) true 2 k').2 1 (by simp)
              simpa [hr_step2] using hp
            exact hne.2.2.1 hr1
          · have hr_step2 : r = collapseSpacesAux t 2 (#[t[0]'(by omega), t[1]'h1t]) false k' := by
              rw [hr_step1]; conv => lhs; unfold collapseSpacesAux
              rw [dif_pos h1t]; dsimp only; rw [if_neg hw1]; rfl
            have hr0 : r[0]'(by omega) = t[0]'(by omega) := by
              have hp := (collapseSpacesAux_prefix t (#[t[0]'(by omega), t[1]'h1t]) false 2 k').2 0 (by simp)
              simpa [hr_step2] using hp
            have hr1 : r[1]'h1 = t[1]'h1t := by
              have hp := (collapseSpacesAux_prefix t (#[t[0]'(by omega), t[1]'h1t]) false 2 k').2 1 (by simp)
              simpa [hr_step2] using hp
            rw [hr0, hr1] at hs2
            have := htb.2.1 (by change 1 < t.size; omega)
            rw [hs2] at this; cases this
    · -- hl2: (r[0], r[1], r[2]) is not 3-byte Unicode space
      intro h2
      rw [Bool.eq_false_iff]; intro hs3
      have hne := space3_bytes_ne32_ne9 _ _ _ hs3
      cases ht0 : t.size with
      | zero =>
        have : r = #[] := by simp [r, collapseSpaces, ht0, collapseSpacesAux]
        rw [this] at h2; simp at h2
      | succ k =>
        have hnt0 : odinIsAsciiSpace (t[0]'(by omega)) = false := htb.1 (by change 0 < t.size; omega)
        have hne32_0 : t[0]'(by omega) ≠ (32 : U8) := fun heq => absurd (heq ▸ hnt0) (by decide)
        have hne9_0 : t[0]'(by omega) ≠ (9 : U8) := fun heq => absurd (heq ▸ hnt0) (by decide)
        have hr_step1 : r = collapseSpacesAux t 1 (#[t[0]'(by omega)]) false k := by
          have h1' : r = collapseSpacesAux t 0 #[] false (k + 1) := by dsimp only [r, collapseSpaces]; rw [ht0]
          rw [h1']; conv => lhs; unfold collapseSpacesAux
          rw [dif_pos (by omega)]; dsimp only
          have hw : (t[0]'(by omega) == (32 : U8) || t[0]'(by omega) == (9 : U8)) = false := by
            simp [beq_eq_false_iff_ne.mpr hne32_0, beq_eq_false_iff_ne.mpr hne9_0]
          rw [hw, if_neg (by decide)]; rfl
        cases k with
        | zero =>
          simp [collapseSpacesAux] at hr_step1; rw [hr_step1] at h2; simp at h2
        | succ k' =>
          have h1t : 1 < t.size := by omega
          by_cases hw1 : (t[1]'h1t == (32 : U8) || t[1]'h1t == (9 : U8)) = true
          · have hr_step2 : r = collapseSpacesAux t 2 (#[t[0]'(by omega), (32 : U8)]) true k' := by
              rw [hr_step1]; conv => lhs; unfold collapseSpacesAux
              rw [dif_pos h1t]; dsimp only; rw [hw1, if_pos rfl]; rfl
            have hr1 : r[1]'(by omega) = (32 : U8) := by
              have hp := (collapseSpacesAux_prefix t (#[t[0]'(by omega), (32 : U8)]) true 2 k').2 1 (by simp)
              simpa [hr_step2] using hp
            exact hne.2.2.1 hr1
          · have hr_step2 : r = collapseSpacesAux t 2 (#[t[0]'(by omega), t[1]'h1t]) false k' := by
              rw [hr_step1]; conv => lhs; unfold collapseSpacesAux
              rw [dif_pos h1t]; dsimp only; rw [if_neg hw1]; rfl
            cases k' with
            | zero =>
              simp [collapseSpacesAux] at hr_step2; rw [hr_step2] at h2; simp at h2
            | succ k'' =>
              have h2t : 2 < t.size := by omega
              by_cases hw2 : (t[2]'h2t == (32 : U8) || t[2]'h2t == (9 : U8)) = true
              · have hr_step3 : r = collapseSpacesAux t 3 (#[t[0]'(by omega), t[1]'h1t, (32 : U8)]) true k'' := by
                  rw [hr_step2]; conv => lhs; unfold collapseSpacesAux
                  rw [dif_pos h2t]; dsimp only; rw [hw2, if_pos rfl]; rfl
                have hr2 : r[2]'h2 = (32 : U8) := by
                  have hp := (collapseSpacesAux_prefix t (#[t[0]'(by omega), t[1]'h1t, (32 : U8)]) true 3 k'').2 2 (by simp)
                  simpa [hr_step3] using hp
                exact hne.2.2.2.2.1 hr2
              · have hr_step3 : r = collapseSpacesAux t 3 (#[t[0]'(by omega), t[1]'h1t, t[2]'h2t]) false k'' := by
                  rw [hr_step2]; conv => lhs; unfold collapseSpacesAux
                  rw [dif_pos h2t]; dsimp only; rw [if_neg hw2]; rfl
                have hr0 : r[0]'(by omega) = t[0]'(by omega) := by
                  have hp := (collapseSpacesAux_prefix t (#[t[0]'(by omega), t[1]'h1t, t[2]'h2t]) false 3 k'').2 0 (by simp)
                  simpa [hr_step3] using hp
                have hr1 : r[1]'(by omega) = t[1]'h1t := by
                  have hp := (collapseSpacesAux_prefix t (#[t[0]'(by omega), t[1]'h1t, t[2]'h2t]) false 3 k'').2 1 (by simp)
                  simpa [hr_step3] using hp
                have hr2 : r[2]'h2 = t[2]'h2t := by
                  have hp := (collapseSpacesAux_prefix t (#[t[0]'(by omega), t[1]'h1t, t[2]'h2t]) false 3 k'').2 2 (by simp)
                  simpa [hr_step3] using hp
                rw [hr0, hr1, hr2] at hs3
                have := htb.2.2.1 (by change 2 < t.size; omega)
                rw [hs3] at this; cases this
    · -- hr0: r[r.size - 1] is not ASCII space
      intro h0
      have htpos : 0 < t.size := by
        apply Classical.byContradiction; intro hle
        have htz : t.size = 0 := by omega
        have : r = #[] := by simp [r, collapseSpaces, htz, collapseSpacesAux]
        rw [this] at h0; simp at h0
      have hnt : odinIsAsciiSpace (t[t.size - 1]'(by omega)) = false := htb.2.2.2.1 (by change 0 < t.size; omega)
      have hne32 : t[t.size - 1]'(by omega) ≠ (32 : U8) := fun heq => absurd (heq ▸ hnt) (by decide)
      have hne9 : t[t.size - 1]'(by omega) ≠ (9 : U8) := fun heq => absurd (heq ▸ hnt) (by decide)
      have ⟨_, hlast⟩ := collapseSpacesAux_last1 t htpos hne32 hne9 #[] false 0 t.size (by omega) htpos
      have hlast' : r[r.size - 1]'(by omega) = t[t.size - 1]'(by omega) := hlast
      rw [hlast']; exact hnt
    · -- hr1: (r[r.size - 2], r[r.size - 1]) is not 2-byte Unicode space
      intro h1
      rw [Bool.eq_false_iff]; intro hs2
      have hne := space2_bytes_ne32_ne9 _ _ hs2
      cases hst : collapseSpacesState t #[] false 0 t.size with
      | mk r' sp' =>
        have hr_eq : r' = r := by
          have := collapseSpacesState_fst t #[] false 0 t.size
          rw [hst] at this; exact this
        subst hr_eq
        obtain ⟨hn1, sp1, ht_last, hst1⟩ :=
          collapseSpaces_peel_last t t.size (Nat.le_refl _) r sp' hst (by omega) hne.2.2.1
        have hpop_last : r.pop[r.pop.size - 1]'(by simp; omega) = r[r.size - 2]'(by omega) := by
          simp [Array.getElem_pop, show r.size - 1 - 1 = r.size - 2 by omega]
        obtain ⟨hn2, _, ht_prev, _⟩ :=
          collapseSpaces_peel_last t (t.size - 1) (by omega) r.pop sp1 hst1 (by simp; omega)
            (by rw [hpop_last]; exact hne.1)
        rw [hpop_last] at ht_prev
        have h2t : 2 ≤ t.size := by omega
        have hbad := htb.2.2.2.2.1 (by change 2 ≤ t.size; omega)
        have hi2 : t.size - 1 - 1 = t.size - 2 := by omega
        rw [← ht_last, ← (by simpa [hi2] using ht_prev : t[t.size - 2]'(by omega) = r[r.size - 2]'(by omega))] at hs2
        rw [hs2] at hbad; cases hbad
    · -- hr2: (r[r.size - 3], r[r.size - 2], r[r.size - 1]) is not 3-byte Unicode space
      intro h2
      rw [Bool.eq_false_iff]; intro hs3
      have hne := space3_bytes_ne32_ne9 _ _ _ hs3
      cases hst : collapseSpacesState t #[] false 0 t.size with
      | mk r' sp' =>
        have hr_eq : r' = r := by
          have := collapseSpacesState_fst t #[] false 0 t.size
          rw [hst] at this; exact this
        subst hr_eq
        obtain ⟨hn1, sp1, ht_last, hst1⟩ :=
          collapseSpaces_peel_last t t.size (Nat.le_refl _) r sp' hst (by omega) hne.2.2.2.2.1
        have hpop1 : r.pop[r.pop.size - 1]'(by simp; omega) = r[r.size - 2]'(by omega) := by
          simp [Array.getElem_pop, show r.size - 1 - 1 = r.size - 2 by omega]
        obtain ⟨hn2, sp2, ht_prev, hst2⟩ :=
          collapseSpaces_peel_last t (t.size - 1) (by omega) r.pop sp1 hst1 (by simp; omega)
            (by rw [hpop1]; exact hne.2.2.1)
        rw [hpop1] at ht_prev
        have hpop2 : r.pop.pop[r.pop.pop.size - 1]'(by simp; omega) = r[r.size - 3]'(by omega) := by
          simp [Array.getElem_pop, show r.size - 1 - 1 - 1 = r.size - 3 by omega]
        obtain ⟨hn3, _, ht_prev2, _⟩ :=
          collapseSpaces_peel_last t (t.size - 1 - 1) (by omega) r.pop.pop sp2 hst2 (by simp; omega)
            (by rw [hpop2]; exact hne.1)
        rw [hpop2] at ht_prev2
        have h3t : 3 ≤ t.size := by omega
        have hbad := htb.2.2.2.2.2 (by change 3 ≤ t.size; omega)
        have hi2 : t.size - 1 - 1 = t.size - 2 := by omega
        have hi3 : t.size - 1 - 1 - 1 = t.size - 3 := by omega
        rw [← ht_last,
            ← (by simpa [hi2] using ht_prev : t[t.size - 2]'(by omega) = r[r.size - 2]'(by omega)),
            ← (by simpa [hi3] using ht_prev2 : t[t.size - 3]'(by omega) = r[r.size - 3]'(by omega))] at hs3
        rw [hs3] at hbad; cases hbad
  unfold trimHeaderValSpec
  change collapseSpaces (odinStringTrimSpace r) = r
  rw [htrim_r]
  unfold collapseSpaces
  have hid := collapseSpacesAux_id_of_clean r hclean_r.1 hclean_r.2 0 r.size (by omega) false (fun hf => by cases hf)
  have hempty : r.extract 0 0 = #[] := by apply array_ext_get <;> simp
  rw [hempty] at hid
  exact hid

theorem trim_header_val_idempotent (v out : OdinString)
    (hmax : (v.size : Int) ≤ i64MaxInt) (hout : trim_header_val v = .ok out) :
    trim_header_val out = .ok out := by
  have hle := trim_header_val_size_bound v out hmax hout
  rw [trim_header_val_spec v hmax] at hout
  have hEq := Result.ok.inj hout
  subst hEq
  rw [trim_header_val_spec (trimHeaderValSpec v) (by omega)]
  rw [trimHeaderValSpec_idempotent v]

private theorem trimLeft_ascii_step (s : OdinString) (i r : Nat)
    (h0 : i < s.size) (hs : odinIsAsciiSpace (s[i]'h0) = true) :
    odinTrimLeftSpaceAux s i (r + 1) = odinTrimLeftSpaceAux s (i + 1) r := by
  conv => lhs; unfold odinTrimLeftSpaceAux
  rw [dif_pos h0]; dsimp only; rw [hs, if_pos rfl]

private theorem trimLeft_ascii_stop (s : OdinString) (i r : Nat)
    (h0 : i < s.size) (hs : odinIsAsciiSpace (s[i]'h0) = false) (ha : s[i]'h0 < (128 : U8)) :
    odinTrimLeftSpaceAux s i (r + 1) = i := by
  conv => lhs; unfold odinTrimLeftSpaceAux
  rw [dif_pos h0]; dsimp only; rw [hs, if_neg (by decide)]
  by_cases h1 : i + 1 < s.size
  · rw [dif_pos h1]
    have h2f : odinIsSpace2 (s[i]'h0) (s[i + 1]'h1) = false := by
      rw [Bool.eq_false_iff]; intro hm
      unfold odinIsSpace2 at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rw [hm.1] at ha; exact absurd ha (by decide)
    rw [h2f, if_neg (by decide)]
    by_cases h2 : i + 2 < s.size
    · rw [dif_pos h2]
      have h3f : odinIsSpace3 (s[i]'h0) (s[i + 1]'h1) (s[i + 2]'h2) = false := by
        rw [Bool.eq_false_iff]; intro hm
        unfold odinIsSpace3 at hm; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with (((⟨⟨heq, _⟩, _⟩ | ⟨⟨heq, _⟩, _⟩) | ⟨⟨heq, _⟩, _⟩) | ⟨⟨heq, _⟩, _⟩) <;>
          (rw [heq] at ha; exact absurd ha (by decide))
      rw [h3f, if_neg (by decide)]
    · rw [dif_neg h2]
  · rw [dif_neg h1]

private theorem trimRight_ascii_step (s : OdinString) (lo hi r : Nat)
    (h0 : lo < hi ∧ hi ≤ s.size) (hs : odinIsAsciiSpace (s[hi - 1]'(by omega)) = true) :
    odinTrimRightSpaceAux s lo hi (r + 1) = odinTrimRightSpaceAux s lo (hi - 1) r := by
  conv => lhs; unfold odinTrimRightSpaceAux
  rw [dif_pos h0]; dsimp only; rw [hs, if_pos rfl]

private theorem trimRight_ascii_stop (s : OdinString) (lo hi r : Nat)
    (h0 : lo < hi ∧ hi ≤ s.size) (hs : odinIsAsciiSpace (s[hi - 1]'(by omega)) = false)
    (ha : s[hi - 1]'(by omega) < (128 : U8)) :
    odinTrimRightSpaceAux s lo hi (r + 1) = hi := by
  conv => lhs; unfold odinTrimRightSpaceAux
  rw [dif_pos h0]; dsimp only; rw [hs, if_neg (by decide)]
  by_cases h1 : lo + 2 ≤ hi
  · rw [dif_pos h1]
    have h2f : odinIsSpace2 (s[hi - 2]'(by omega)) (s[hi - 1]'(by omega)) = false := by
      rw [Bool.eq_false_iff]; intro hm
      unfold odinIsSpace2 at hm; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
      rcases hm.2 with heq | heq <;> (rw [heq] at ha; exact absurd ha (by decide))
    rw [h2f, if_neg (by decide)]
    by_cases h2 : lo + 3 ≤ hi
    · rw [dif_pos h2]
      have h3f : odinIsSpace3 (s[hi - 3]'(by omega)) (s[hi - 2]'(by omega)) (s[hi - 1]'(by omega)) = false := by
        rw [Bool.eq_false_iff]; intro hm
        unfold odinIsSpace3 at hm; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
        rcases hm with (((⟨_, heq⟩ | ⟨_, h2⟩) | ⟨_, heq⟩) | ⟨_, heq⟩)
        · rw [heq] at ha; exact absurd ha (by decide)
        · rcases h2 with (((⟨hlo, _⟩ | heq) | heq) | heq)
          · exact absurd (Nat.lt_of_lt_of_le ha hlo) (Nat.lt_irrefl _)
          · rw [heq] at ha; exact absurd ha (by decide)
          · rw [heq] at ha; exact absurd ha (by decide)
          · rw [heq] at ha; exact absurd ha (by decide)
        · rw [heq] at ha; exact absurd ha (by decide)
        · rw [heq] at ha; exact absurd ha (by decide)
      rw [h3f, if_neg (by decide)]
    · rw [dif_neg h2]
  · rw [dif_neg h1]

theorem trim_header_val_vectors :
    trim_header_val vecHdrValIn = .ok vecHdrValOut ∧
    trim_header_val vecHdrValOut = .ok vecHdrValOut ∧
    trim_header_val vecHdrSpaces = .ok (#[] : OdinString) := by
  have htIn : odinStringTrimSpace vecHdrValIn = vecHdrValIn.extract 2 18 := by
    unfold odinStringTrimSpace
    have hlo : odinTrimLeftSpaceAux vecHdrValIn 0 vecHdrValIn.size = 2 := by
      change odinTrimLeftSpaceAux vecHdrValIn 0 20 = 2
      rw [trimLeft_ascii_step _ 0 19 (by decide) (by decide),
          trimLeft_ascii_step _ 1 18 (by decide) (by decide),
          trimLeft_ascii_stop _ 2 17 (by decide) (by decide) (by decide)]
    rw [hlo]; dsimp only
    have hhi : odinTrimRightSpaceAux vecHdrValIn 2 vecHdrValIn.size (vecHdrValIn.size - 2) = 18 := by
      change odinTrimRightSpaceAux vecHdrValIn 2 20 18 = 18
      rw [trimRight_ascii_step _ 2 20 17 (by decide) (by decide),
          trimRight_ascii_step _ 2 19 16 (by decide) (by decide),
          trimRight_ascii_stop _ 2 18 15 (by decide) (by decide) (by decide)]
    rw [hhi]
  have htOut : odinStringTrimSpace vecHdrValOut = vecHdrValOut := by
    unfold odinStringTrimSpace
    have hlo : odinTrimLeftSpaceAux vecHdrValOut 0 vecHdrValOut.size = 0 := by
      change odinTrimLeftSpaceAux vecHdrValOut 0 11 = 0
      rw [trimLeft_ascii_stop _ 0 10 (by decide) (by decide) (by decide)]
    rw [hlo]; dsimp only
    have hhi : odinTrimRightSpaceAux vecHdrValOut 0 vecHdrValOut.size (vecHdrValOut.size - 0) = 11 := by
      change odinTrimRightSpaceAux vecHdrValOut 0 11 11 = 11
      rw [trimRight_ascii_stop _ 0 11 10 (by decide) (by decide) (by decide)]
    rw [hhi]; rfl
  have htSp : odinStringTrimSpace vecHdrSpaces = #[] := by
    unfold odinStringTrimSpace
    have hlo : odinTrimLeftSpaceAux vecHdrSpaces 0 vecHdrSpaces.size = 8 := by
      change odinTrimLeftSpaceAux vecHdrSpaces 0 8 = 8
      rw [trimLeft_ascii_step _ 0 7 (by decide) (by decide),
          trimLeft_ascii_step _ 1 6 (by decide) (by decide),
          trimLeft_ascii_step _ 2 5 (by decide) (by decide),
          trimLeft_ascii_step _ 3 4 (by decide) (by decide),
          trimLeft_ascii_step _ 4 3 (by decide) (by decide),
          trimLeft_ascii_step _ 5 2 (by decide) (by decide),
          trimLeft_ascii_step _ 6 1 (by decide) (by decide),
          trimLeft_ascii_step _ 7 0 (by decide) (by decide)]
      unfold odinTrimLeftSpaceAux; rfl
    rw [hlo]; dsimp only
    have hhi : odinTrimRightSpaceAux vecHdrSpaces 8 vecHdrSpaces.size (vecHdrSpaces.size - 8) = 8 := by
      change odinTrimRightSpaceAux vecHdrSpaces 8 8 0 = 8
      unfold odinTrimRightSpaceAux; rfl
    rw [hhi]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [trim_header_val_spec _ (by decide)]; unfold trimHeaderValSpec; rw [htIn]; rfl
  · rw [trim_header_val_spec _ (by decide)]; unfold trimHeaderValSpec; rw [htOut]; rfl
  · rw [trim_header_val_spec _ (by decide)]; unfold trimHeaderValSpec; rw [htSp]; rfl

/-! ## 4. `find_hdr` ASCII case-insensitive first-match lookup -/

private theorem trimSpace_preserves_ascii (s : OdinString) (hasc : isAsciiString s) :
    isAsciiString (odinStringTrimSpace s) := by
  unfold odinStringTrimSpace isAsciiString
  intro i hi
  rw [extract_get_of_lt]
  exact hasc _ _

private theorem any_ge128_false_of_ascii (s : OdinString) (hasc : isAsciiString s) :
    s.any (fun b => decide (b ≥ (128 : U8))) = false := by
  rw [Bool.eq_false_iff]
  intro ha
  obtain ⟨i, hi, hge⟩ := Array.any_iff_exists.mp ha
  have hlt := hasc i hi
  have hge' : s[i]'hi ≥ (128 : U8) := of_decide_eq_true hge.2.2
  exact absurd (Nat.lt_of_lt_of_le hlt hge') (Nat.lt_irrefl _)

private theorem odinStringEqualFold_ascii (u v : OdinString)
    (hu : isAsciiString u) (hv : isAsciiString v) :
    odinStringEqualFold u v = .ok (asciiCaseEq u v) := by
  unfold odinStringEqualFold asciiCaseEq
  rw [any_ge128_false_of_ascii u hu, any_ge128_false_of_ascii v hv]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases (u.size != v.size) <;> rfl

private def findHdrBody (want : OdinString) :
    Header → I64 → Unit → Result (LoopStep Unit (OdinString × OdinBool)) :=
  fun (h : Header) (__idx_22 : I64) (__bst_23 : Unit) => do
    if (← odinStringEqualFold ((odinStringTrimSpace ((h).name))) (want)) then do
      return LoopStep.ret (((h).value, true))
    return LoopStep.cont ()

private theorem sliceLoopAux_find_hdr (headers : OdinSlice Header) (want : OdinString)
    (hwant : isAsciiString want)
    (hhdrs : ∀ i (hi : i < headers.size), isAsciiString (headers[i]'hi).name)
    (idx rem : Nat) (hsum : idx + rem = headers.size) :
    sliceLoopAux headers idx () (findHdrBody want) =
      let res := findHdrAux headers want idx rem
      if res.2 then .ok (.ret res) else .ok (.done ()) := by
  induction rem generalizing idx with
  | zero =>
    unfold sliceLoopAux findHdrAux
    have hge : ¬(idx < headers.size) := by omega
    rw [dif_neg hge]
    rfl
  | succ k ih =>
    dsimp only
    unfold sliceLoopAux findHdrAux
    have hlt : idx < headers.size := by omega
    rw [dif_pos hlt, dif_pos hlt]; dsimp only
    have hstep : findHdrBody want (headers[idx]'hlt) (Int64.ofInt (idx : Int)) () =
        if asciiCaseEq (odinStringTrimSpace (headers[idx]'hlt).name) want then
          .ok (.ret ((headers[idx]'hlt).value, true))
        else .ok (.cont ()) := by
      unfold findHdrBody
      rw [odinStringEqualFold_ascii _ _ (trimSpace_preserves_ascii _ (hhdrs idx hlt)) hwant]
      by_cases hm : asciiCaseEq (odinStringTrimSpace (headers[idx]'hlt).name) want = true
      · rw [if_pos hm]; dsimp only [Bind.bind, Pure.pure]; rw [if_pos hm]
      · rw [if_neg hm]; dsimp only [Bind.bind, Pure.pure]; rw [if_neg hm]
    rw [hstep]
    by_cases hm : asciiCaseEq (odinStringTrimSpace (headers[idx]'hlt).name) want = true
    · rw [if_pos hm, if_pos hm]; rfl
    · rw [if_neg hm, if_neg hm]
      dsimp only [Bind.bind, Pure.pure]
      exact ih (idx + 1) (by omega)

theorem find_hdr_spec (headers : OdinSlice Header) (want : OdinString)
    (hmax : (headers.size : Int) ≤ i64MaxInt)
    (hwant : isAsciiString want)
    (hhdrs : ∀ i (hi : i < headers.size), isAsciiString (headers[i]'hi).name) :
    find_hdr headers want = .ok (findHdrSpec headers want) := by
  have hrew : find_hdr headers want = (do
      match ← sliceLoop headers () (findHdrBody want) with
      | .ret __lret_24 => return __lret_24
      | .done _ => pure ()
      return ((#[] : OdinString), false)) := by
    rfl
  rw [hrew]
  unfold sliceLoop findHdrSpec
  have hnot : ¬((headers.size : Int) > i64MaxInt) := by omega
  rw [if_neg hnot, sliceLoopAux_find_hdr headers want hwant hhdrs 0 headers.size (by omega)]
  dsimp only
  cases hres : findHdrAux headers want 0 headers.size with
  | mk v ok =>
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hfalse : ∀ idx rem, (findHdrAux headers want idx rem).2 = false → (findHdrAux headers want idx rem).1 = #[] := by
        intro idx rem; induction rem generalizing idx with
        | zero => intro _; rfl
        | succ k ihk =>
          unfold findHdrAux
          by_cases h : idx < headers.size
          · rw [dif_pos h]; dsimp only
            cases hm : asciiCaseEq (odinStringTrimSpace (headers[idx]'h).name) want
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihk (idx + 1)
            · simp only [↓reduceIte]; intro hf; cases hf
          · rw [dif_neg h]; intro _; rfl
      have hv := hfalse 0 headers.size (by rw [hres])
      rw [hres] at hv
      dsimp only at hv
      subst hv
      rfl
    · simp

theorem find_hdr_first_match (headers : OdinSlice Header) (want : OdinString)
    (hmax : (headers.size : Int) ≤ i64MaxInt)
    (hwant : isAsciiString want)
    (hhdrs : ∀ i (hi : i < headers.size), isAsciiString (headers[i]'hi).name)
    (val : OdinString) (found : OdinBool)
    (hout : find_hdr headers want = .ok (val, found)) :
    (found = true →
      ∃ i, ∃ hi : i < headers.size,
        asciiCaseEq (odinStringTrimSpace (headers[i]'hi).name) want = true ∧
        val = (headers[i]'hi).value ∧
        ∀ j (hj : j < i), asciiCaseEq (odinStringTrimSpace (headers[j]'(Nat.lt_trans hj hi)).name) want = false) ∧
    (found = false →
      val = (#[] : OdinString) ∧
      ∀ j (hj : j < headers.size), asciiCaseEq (odinStringTrimSpace (headers[j]'hj).name) want = false) := by
  rw [find_hdr_spec headers want hmax hwant hhdrs] at hout
  have hEq := Result.ok.inj hout
  unfold findHdrSpec at hEq
  have haux : ∀ idx rem (hsum : idx + rem = headers.size) (v : OdinString) (f : Bool),
      findHdrAux headers want idx rem = (v, f) →
      (f = true →
        ∃ i, ∃ hi : i < headers.size, idx ≤ i ∧
          asciiCaseEq (odinStringTrimSpace (headers[i]'hi).name) want = true ∧
          v = (headers[i]'hi).value ∧
          ∀ j (hj : j < i), idx ≤ j → asciiCaseEq (odinStringTrimSpace (headers[j]'(by omega)).name) want = false) ∧
      (f = false →
        v = (#[] : OdinString) ∧
        ∀ j (hj : j < headers.size), idx ≤ j → asciiCaseEq (odinStringTrimSpace (headers[j]'hj).name) want = false) := by
    intro idx rem
    induction rem generalizing idx with
    | zero =>
      intro hsum v f heq
      unfold findHdrAux at heq
      have ⟨hv, hf⟩ := Prod.mk.inj heq
      refine ⟨fun ht => (by rw [← hf] at ht; cases ht), fun _ => ⟨hv.symm, fun j hj hle => by omega⟩⟩
    | succ k ih =>
      intro hsum v f heq
      unfold findHdrAux at heq
      have hlt : idx < headers.size := by omega
      rw [dif_pos hlt] at heq; dsimp only at heq
      cases hm : asciiCaseEq (odinStringTrimSpace (headers[idx]'hlt).name) want
      · rw [hm, if_neg (by decide)] at heq
        have ⟨hT, hF⟩ := ih (idx + 1) (by omega) v f heq
        refine ⟨?_, ?_⟩
        · intro ht
          obtain ⟨i, hi, hle, hmi, hvi, hprev⟩ := hT ht
          refine ⟨i, hi, by omega, hmi, hvi, fun j hj hge => ?_⟩
          by_cases heqj : j = idx
          · subst heqj; exact hm
          · exact hprev j hj (by omega)
        · intro hf
          obtain ⟨hv, hall⟩ := hF hf
          refine ⟨hv, fun j hj hge => ?_⟩
          by_cases heqj : j = idx
          · subst heqj; exact hm
          · exact hall j hj (by omega)
      · rw [hm, if_pos rfl] at heq
        have ⟨hv, hf⟩ := Prod.mk.inj heq
        refine ⟨fun _ => ⟨idx, hlt, Nat.le_refl _, hm, hv.symm, fun j hj hge => by omega⟩,
                fun hff => by rw [← hf] at hff; cases hff⟩
  have ⟨hT, hF⟩ := haux 0 headers.size (by omega) val found hEq
  exact ⟨fun ht => let ⟨i, hi, _, hm, hv, hp⟩ := hT ht; ⟨i, hi, hm, hv, fun j hj => hp j hj (Nat.zero_le j)⟩,
         fun hf => let ⟨hv, ha⟩ := hF hf; ⟨hv, fun j hj => ha j hj (Nat.zero_le j)⟩⟩

private theorem isAsciiString_of_all (s : OdinString)
    (h : (List.range s.size).all (fun i => if hi : i < s.size then decide (s[i]'hi < (128 : U8)) else true) = true) :
    isAsciiString s := by
  intro j hj
  have hmem : j ∈ List.range s.size := List.mem_range.mpr hj
  have hall := List.all_eq_true.mp h j hmem
  rw [dif_pos hj] at hall
  exact of_decide_eq_true hall

theorem find_hdr_vectors :
    find_hdr vecHdrList vecWantHost = .ok (vecValHost, true) ∧
    find_hdr vecHdrList vecWantAmzDate = .ok (vec2024Leap, true) ∧
    find_hdr vecHdrList vecWantMissing = .ok ((#[] : OdinString), false) := by
  have hmax : (vecHdrList.size : Int) ≤ i64MaxInt := by decide
  have hhdr0 : isAsciiString (vecHdrList[0]'(by decide)).name := isAsciiString_of_all _ (by decide)
  have hhdr1 : isAsciiString (vecHdrList[1]'(by decide)).name := isAsciiString_of_all _ (by decide)
  have hhdrs : ∀ i (hi : i < vecHdrList.size), isAsciiString (vecHdrList[i]'hi).name := by
    intro i hi
    have : i = 0 ∨ i = 1 := by simp [vecHdrList] at hi; omega
    rcases this with rfl | rfl
    · exact hhdr0
    · exact hhdr1
  have ht0 : odinStringTrimSpace (vecHdrList[0]'(by decide)).name = #[72, 111, 115, 116] := by
    unfold odinStringTrimSpace
    have hlo : odinTrimLeftSpaceAux (vecHdrList[0]'(by decide)).name 0 (vecHdrList[0]'(by decide)).name.size = 1 := by
      change odinTrimLeftSpaceAux #[32, 72, 111, 115, 116, 32] 0 6 = 1
      rw [trimLeft_ascii_step _ 0 5 (by decide) (by decide),
          trimLeft_ascii_stop _ 1 4 (by decide) (by decide) (by decide)]
    rw [hlo]; dsimp only
    have hhi : odinTrimRightSpaceAux (vecHdrList[0]'(by decide)).name 1 (vecHdrList[0]'(by decide)).name.size
        ((vecHdrList[0]'(by decide)).name.size - 1) = 5 := by
      change odinTrimRightSpaceAux #[32, 72, 111, 115, 116, 32] 1 6 5 = 5
      rw [trimRight_ascii_step _ 1 6 4 (by decide) (by decide),
          trimRight_ascii_stop _ 1 5 3 (by decide) (by decide) (by decide)]
    rw [hhi]; rfl
  have ht1 : odinStringTrimSpace (vecHdrList[1]'(by decide)).name = #[88, 45, 65, 109, 122, 45, 68, 97, 116, 101] := by
    unfold odinStringTrimSpace
    have hlo : odinTrimLeftSpaceAux (vecHdrList[1]'(by decide)).name 0 (vecHdrList[1]'(by decide)).name.size = 0 := by
      change odinTrimLeftSpaceAux #[88, 45, 65, 109, 122, 45, 68, 97, 116, 101] 0 10 = 0
      rw [trimLeft_ascii_stop _ 0 9 (by decide) (by decide) (by decide)]
    rw [hlo]; dsimp only
    have hhi : odinTrimRightSpaceAux (vecHdrList[1]'(by decide)).name 0 (vecHdrList[1]'(by decide)).name.size
        ((vecHdrList[1]'(by decide)).name.size - 0) = 10 := by
      change odinTrimRightSpaceAux #[88, 45, 65, 109, 122, 45, 68, 97, 116, 101] 0 10 10 = 10
      rw [trimRight_ascii_stop _ 0 10 9 (by decide) (by decide) (by decide)]
    rw [hhi]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [find_hdr_spec vecHdrList vecWantHost hmax (isAsciiString_of_all _ (by decide)) hhdrs]
    change Result.ok (findHdrAux vecHdrList vecWantHost 0 2) = _
    unfold findHdrAux; rw [dif_pos (by decide)]; dsimp only; rw [ht0]; rfl
  · rw [find_hdr_spec vecHdrList vecWantAmzDate hmax (isAsciiString_of_all _ (by decide)) hhdrs]
    change Result.ok (findHdrAux vecHdrList vecWantAmzDate 0 2) = _
    unfold findHdrAux; rw [dif_pos (by decide)]; dsimp only; rw [ht0]
    rw [if_neg (by decide)]
    change Result.ok (findHdrAux vecHdrList vecWantAmzDate 1 1) = _
    unfold findHdrAux; rw [dif_pos (by decide)]; dsimp only; rw [ht1]; rfl
  · rw [find_hdr_spec vecHdrList vecWantMissing hmax (isAsciiString_of_all _ (by decide)) hhdrs]
    change Result.ok (findHdrAux vecHdrList vecWantMissing 0 2) = _
    unfold findHdrAux; rw [dif_pos (by decide)]; dsimp only; rw [ht0]
    rw [if_neg (by decide)]
    change Result.ok (findHdrAux vecHdrList vecWantMissing 1 1) = _
    unfold findHdrAux; rw [dif_pos (by decide)]; dsimp only; rw [ht1]
    rw [if_neg (by decide)]; rfl

end TinyQueryVerified.Stage19Sigv4Proof
