import LeadinTrusted.Semantics
import CryptoVerified.MLDSACaptured
import CryptoVerified.MLDSASpec

namespace CryptoVerified.MLDSAProof

open LeadinTrusted
open CryptoVerified.MLDSACaptured
open CryptoVerified.MLDSASpec

private theorem bmod32_eq_of_range {n : Int} (h1 : -(2 ^ 31) ≤ n)
    (h2 : n < 2 ^ 31) : n.bmod (2 ^ 32) = n :=
  Int.bmod_eq_of_le (by omega) (by omega)

private theorem bmod64_eq_of_range {n : Int} (h1 : -(2 ^ 63) ≤ n)
    (h2 : n < 2 ^ 63) : n.bmod (2 ^ 64) = n :=
  Int.bmod_eq_of_le (by omega) (by omega)

private theorem i32_shr23_toInt (x : I32) :
    (x >>> (23 : I32)).toInt = x.toInt >>> 23 := by
  have h1 : (((23 : I32).toBitVec.smod (32 : BitVec 32)).toNat) = 23 := by decide
  rw [← Int32.toInt_toBitVec, Int32.toBitVec_shiftRight, BitVec.toInt_sshiftRight',
    h1, Int32.toInt_toBitVec]

private theorem i32_shr31_toInt (x : I32) :
    (x >>> (31 : I32)).toInt = x.toInt >>> 31 := by
  have h1 : (((31 : I32).toBitVec.smod (32 : BitVec 32)).toNat) = 31 := by decide
  rw [← Int32.toInt_toBitVec, Int32.toBitVec_shiftRight, BitVec.toInt_sshiftRight',
    h1, Int32.toInt_toBitVec]

private theorem i64_shr32_toInt (x : I64) :
    (x >>> (32 : I64)).toInt = x.toInt >>> 32 := by
  have h1 : (((32 : I64).toBitVec.smod (64 : BitVec 64)).toNat) = 32 := by decide
  rw [← Int64.toInt_toBitVec, Int64.toBitVec_shiftRight, BitVec.toInt_sshiftRight',
    h1, Int64.toInt_toBitVec]

private theorem i32_shl_one22_toInt :
    (((1 : I32) <<< (22 : I32))).toInt = 4194304 := by decide

private theorem and_neg_one_q_toInt :
    (((-1 : I32) &&& (8380417 : I32))).toInt = 8380417 := by decide

private theorem qinv_i64_toInt : ((58728449 : I64)).toInt = 58728449 := by decide

private theorem q_i64_toInt : ((8380417 : I64)).toInt = 8380417 := by decide

private theorem q_i32_toInt : ((8380417 : I32)).toInt = 8380417 := by decide

private theorem shift32_i64_ofInt : Int64.ofInt (32 : I64).toInt = (32 : I64) := by decide

private theorem shift23_i32_ofInt : Int32.ofInt (23 : I32).toInt = (23 : I32) := by decide

private theorem shift31_i32_ofInt : Int32.ofInt (31 : I32).toInt = (31 : I32) := by decide

private theorem shift22_i32_ofInt : Int32.ofInt (22 : I32).toInt = (22 : I32) := by decide

theorem montgomery_reduce_no_ub (a : I64) :
    ∃ t, montgomery_reduce a = .ok t := by
  have hcond : ¬(((32 : I64).toInt < 0) || ((32 : I64).toInt ≥ 64)) := by decide
  unfold montgomery_reduce i64Shr
  simp only [hcond]
  exact ⟨_, rfl⟩

theorem reduce32_no_ub (a : I32) :
    ∃ t, reduce32 a = .ok t := by
  have hcond1 : ¬(((22 : I32).toInt < 0) || ((22 : I32).toInt ≥ 32)) := by decide
  have hcond2 : ¬(((23 : I32).toInt < 0) || ((23 : I32).toInt ≥ 32)) := by decide
  unfold reduce32 i32Shl i32Shr
  simp only [hcond1, hcond2]
  exact ⟨_, rfl⟩

theorem caddq_no_ub (a : I32) :
    ∃ r, caddq a = .ok r := by
  have hcond : ¬(((31 : I32).toInt < 0) || ((31 : I32).toInt ≥ 32)) := by decide
  unfold caddq i32Shr
  simp only [hcond]
  exact ⟨_, rfl⟩

private theorem montgomery_div_core {A a32 tlo : Int}
    (ha32_dvd : (4294967296 : Int) ∣ A - a32)
    (htlo_dvd : (4294967296 : Int) ∣ a32 * 58728449 - tlo) :
    (4294967296 : Int) ∣ A - tlo * 8380417 := by
  obtain ⟨k, hk⟩ := ha32_dvd
  obtain ⟨l, hl⟩ := htlo_dvd
  refine ⟨k - a32 * 114592 + l * 8380417, ?_⟩
  omega

private theorem montgomery_D_range_core {A tlo : Int}
    (hlo : -(2 ^ 31 * 8380417) ≤ A) (hhi : A < 2 ^ 31 * 8380417)
    (htlo1 : -(2 ^ 31) ≤ tlo) (htlo2 : tlo < 2 ^ 31) :
    -(2 ^ 63) ≤ A - tlo * 8380417 ∧ A - tlo * 8380417 < 2 ^ 63 := by
  refine ⟨by omega, by omega⟩

private theorem montgomery_final_core {A tlo ti : Int}
    (hlo : -(2 ^ 31 * 8380417) ≤ A) (hhi : A < 2 ^ 31 * 8380417)
    (htlo1 : -(2 ^ 31) ≤ tlo) (htlo2 : tlo < 2 ^ 31)
    (hdvd : (4294967296 : Int) ∣ A - tlo * 8380417)
    (hti : ti = ((A - tlo * 8380417) / 4294967296).bmod (2 ^ 32)) :
    (ti * 4294967296 - A) % 8380417 = 0 ∧ -8380417 < ti ∧ ti < 8380417 := by
  obtain ⟨q, hq⟩ := hdvd
  have hdivq : (A - tlo * 8380417) / 4294967296 = q :=
    Int.ediv_eq_of_eq_mul_right (by decide) hq
  have hE1 : -(4294967296 * 8380417) < A - tlo * 8380417 := by omega
  have hE2 : A - tlo * 8380417 < 4294967296 * 8380417 := by omega
  have hq1 : -8380417 < q := by omega
  have hq2 : q < 8380417 := by omega
  have htiq : ti = q := by
    rw [hti, hdivq]
    clear hti hdivq hlo hhi htlo1 htlo2 hE1 hE2 hq
    apply bmod32_eq_of_range <;> omega
  have hdvdQ : (8380417 : Int) ∣ ti * 4294967296 - A := by
    refine ⟨-tlo, ?_⟩
    clear hlo hhi htlo1 htlo2 hE1 hE2 hq1 hq2 hti hdivq
    omega
  refine ⟨Int.emod_eq_zero_of_dvd hdvdQ, ?_, ?_⟩ <;> omega

theorem montgomery_reduce_congruent_and_bounded (a : I64) (t : I32)
    (hlo : -(2 ^ 31 * MLDSA_Q) ≤ a.toInt) (hhi : a.toInt < 2 ^ 31 * MLDSA_Q)
    (h : montgomery_reduce a = .ok t) :
    modEqQ (t.toInt * MLDSA_R) a.toInt ∧ -MLDSA_Q < t.toInt ∧
      t.toInt < MLDSA_Q := by
  have hcond : ¬(((32 : I64).toInt < 0) || ((32 : I64).toInt ≥ 64)) := by decide
  unfold montgomery_reduce i64Shr at h
  simp only [hcond] at h
  injection h with ht_eq
  let a32 : I32 := i64ToI32 a
  let tlo : I32 := i64ToI32 ((i32ToI64 a32) * (58728449 : I64))
  let D : I64 := a - (i32ToI64 tlo) * (8380417 : I64)
  let A : Int := a.toInt
  have ha32 : a32 = i64ToI32 a := rfl
  have htlo : tlo = i64ToI32 ((i32ToI64 a32) * (58728449 : I64)) := rfl
  have hDdef : D = a - (i32ToI64 tlo) * (8380417 : I64) := rfl
  have hAdef : A = a.toInt := rfl
  rw [← ha32, ← htlo, ← hDdef] at ht_eq
  rw [← hAdef] at hlo hhi ⊢
  have ha32_int : a32.toInt = A.bmod (2 ^ 32) := by
    simp [ha32, i64ToI32, hAdef]
  have htlo_int : tlo.toInt = (a32.toInt * 58728449).bmod (2 ^ 32) := by
    have h1 : tlo.toInt =
        (((i32ToI64 a32) * (58728449 : I64)).toInt).bmod (2 ^ 32) := by
      simp only [htlo, i64ToI32, Int64.toInt_toInt32]
    have h2 : ((i32ToI64 a32) * (58728449 : I64)).toInt =
        (a32.toInt * 58728449).bmod (2 ^ 64) := by
      simp [i32ToI64, qinv_i64_toInt]
    rw [h1, h2, Int.bmod_bmod_of_dvd (show (2 ^ 32 : Nat) ∣ 2 ^ 64 by decide)]
  have htlo_bounds : -(2 ^ 31) ≤ tlo.toInt ∧ tlo.toInt < 2 ^ 31 :=
    ⟨tlo.le_toInt, tlo.toInt_lt⟩
  have hD_int_pre : D.toInt = (A - tlo.toInt * 8380417).bmod (2 ^ 64) := by
    simp [hDdef, i32ToI64, q_i64_toInt, hAdef]
  have hD_int : D.toInt = A - tlo.toInt * 8380417 := by
    rw [hD_int_pre]
    exact bmod64_eq_of_range
      (montgomery_D_range_core hlo hhi htlo_bounds.1 htlo_bounds.2).1
      (montgomery_D_range_core hlo hhi htlo_bounds.1 htlo_bounds.2).2
  have ha32_dvd : (4294967296 : Int) ∣ A - a32.toInt := by
    rw [ha32_int]
    exact Int.dvd_self_sub_bmod
  have htlo_dvd : (4294967296 : Int) ∣ a32.toInt * 58728449 - tlo.toInt := by
    rw [htlo_int]
    exact Int.dvd_self_sub_bmod
  have hdvdM : (4294967296 : Int) ∣ A - tlo.toInt * 8380417 :=
    montgomery_div_core ha32_dvd htlo_dvd
  have ht_int_pre : t.toInt = ((D.toInt >>> 32).bmod (2 ^ 32)) := by
    rw [← ht_eq]
    simp only [i64ToI32, Int64.toInt_toInt32, shift32_i64_ofInt, i64_shr32_toInt]
  have hshift_eq : (A - tlo.toInt * 8380417) >>> 32 =
      (A - tlo.toInt * 8380417) / 4294967296 := by
    rw [Int.shiftRight_eq_div_pow]
    rfl
  have hti_bmod : t.toInt =
      (((A - tlo.toInt * 8380417) / 4294967296).bmod (2 ^ 32)) := by
    rw [ht_int_pre, hD_int, hshift_eq]
  have hfinal := montgomery_final_core hlo hhi htlo_bounds.1 htlo_bounds.2
    hdvdM hti_bmod
  unfold MLDSA_Q MLDSA_R modEqQ
  exact hfinal

private theorem reduce32_core {A ti : Int}
    (hA1 : -(2 ^ 31) ≤ A) (hA2 : A ≤ (2 ^ 31 - 1) - 2 ^ 22)
    (hti : ti = ((A - ((A + 4194304) / 8388608) * 8380417).bmod (2 ^ 32))) :
    (ti - A) % 8380417 = 0 ∧ -6283009 ≤ ti ∧ ti ≤ 6283008 := by
  have hR1 : -6283009 ≤ A - ((A + 4194304) / 8388608) * 8380417 := by omega
  have hR2 : A - ((A + 4194304) / 8388608) * 8380417 ≤ 6283008 := by omega
  have hti_eq : ti = A - ((A + 4194304) / 8388608) * 8380417 := by
    rw [hti]
    clear hA1 hA2 hti
    apply bmod32_eq_of_range <;> omega
  have hcong : (ti - A) % 8380417 = 0 := by
    rw [hti_eq]
    apply Int.emod_eq_zero_of_dvd
    refine ⟨-((A + 4194304) / 8388608), ?_⟩
    clear hA1 hA2 hR1 hR2 hti hti_eq
    omega
  refine ⟨hcong, ?_, ?_⟩
  · rw [hti_eq]; exact hR1
  · rw [hti_eq]; exact hR2

private theorem reduce32_sum_core {A : Int}
    (hA1 : -(2 ^ 31) ≤ A) (hA2 : A ≤ (2 ^ 31 - 1) - 2 ^ 22) :
    -(2 ^ 31) ≤ A + 4194304 ∧ A + 4194304 < 2 ^ 31 := by
  refine ⟨by omega, by omega⟩

-- The bound 4194304 in the original statement is false at both endpoints
-- (e.g. A = 2143289343 gives 6283008); the sharp bound is proved instead.
theorem reduce32_congruent_and_bounded (a t : I32)
    (ha : a.toInt ≤ (2 ^ 31 - 1) - 2 ^ 22)
    (h : reduce32 a = .ok t) :
    modEqQ t.toInt a.toInt ∧ -6283009 ≤ t.toInt ∧ t.toInt ≤ 6283008 := by
  have hcond1 : ¬(((22 : I32).toInt < 0) || ((22 : I32).toInt ≥ 32)) := by decide
  have hcond2 : ¬(((23 : I32).toInt < 0) || ((23 : I32).toInt ≥ 32)) := by decide
  unfold reduce32 i32Shl i32Shr at h
  simp only [hcond1, hcond2] at h
  injection h with ht_eq
  rw [shift22_i32_ofInt, shift23_i32_ofInt] at ht_eq
  let s : I32 := a + ((1 : I32) <<< (22 : I32))
  let u : I32 := s >>> (23 : I32)
  let A : Int := a.toInt
  have hs : s = a + ((1 : I32) <<< (22 : I32)) := rfl
  have hu : u = s >>> (23 : I32) := rfl
  have hAdef : A = a.toInt := rfl
  rw [← hs, ← hu] at ht_eq
  rw [← hAdef] at ha ⊢
  have ha_lo : -(2 ^ 31) ≤ A := a.le_toInt
  have hs_int_pre : s.toInt = (A + 4194304).bmod (2 ^ 32) := by
    simp [hs, hAdef]
  have hs_int : s.toInt = A + 4194304 := by
    rw [hs_int_pre]
    exact bmod32_eq_of_range (reduce32_sum_core ha_lo ha).1
      (reduce32_sum_core ha_lo ha).2
  have hu_int : u.toInt = (A + 4194304) / 8388608 := by
    rw [hu, i32_shr23_toInt, hs_int, Int.shiftRight_eq_div_pow]
    rfl
  have ht_int_bmod : t.toInt =
      ((A - ((A + 4194304) / 8388608) * 8380417).bmod (2 ^ 32)) := by
    have h1 : t.toInt = (A - u.toInt * 8380417).bmod (2 ^ 32) := by
      rw [← ht_eq]
      simp only [Int32.toInt_sub, Int32.toInt_mul, q_i32_toInt, Int.sub_bmod_bmod,
        ← hAdef]
    rw [h1, hu_int]
  have hfinal := reduce32_core ha_lo ha ht_int_bmod
  unfold modEqQ
  exact hfinal

private theorem int_shr31_eq {A : Int}
    (h1 : -(2 ^ 31) ≤ A) (h2 : A < 2 ^ 31) :
    A >>> 31 = if A < 0 then -1 else 0 := by
  rw [Int.shiftRight_eq_div_pow]
  by_cases hneg : A < 0
  · rw [ite_eq_left hneg]; omega
  · rw [ite_eq_right hneg]; omega

private theorem caddq_core {A m ti : Int}
    (hA1 : -8380417 ≤ A) (hA2 : A < 8380417)
    (hm : m = if A < 0 then 8380417 else 0)
    (hti : ti = (A + m).bmod (2 ^ 32)) :
    (ti - A) % 8380417 = 0 ∧ 0 ≤ ti ∧ ti < 8380417 := by
  by_cases hneg : A < 0
  · have hm_eq : m = 8380417 := by rw [hm, ite_eq_left hneg]
    have hti_eq : ti = A + m := by
      rw [hti]
      apply bmod32_eq_of_range <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hti_eq]
      apply Int.emod_eq_zero_of_dvd
      refine ⟨1, ?_⟩
      omega
    · rw [hti_eq]; omega
    · rw [hti_eq]; omega
  · have hm_eq : m = 0 := by rw [hm, ite_eq_right hneg]
    have hti_eq : ti = A + m := by
      rw [hti]
      apply bmod32_eq_of_range <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hti_eq]
      apply Int.emod_eq_zero_of_dvd
      refine ⟨0, ?_⟩
      omega
    · rw [hti_eq]; omega
    · rw [hti_eq]; omega

theorem caddq_canonical (a r : I32)
    (hlo : -MLDSA_Q ≤ a.toInt) (hhi : a.toInt < MLDSA_Q)
    (h : caddq a = .ok r) :
    modEqQ r.toInt a.toInt ∧ 0 ≤ r.toInt ∧ r.toInt < MLDSA_Q := by
  have hcond : ¬(((31 : I32).toInt < 0) || ((31 : I32).toInt ≥ 32)) := by decide
  unfold caddq i32Shr at h
  simp only [hcond] at h
  injection h with hr_eq
  rw [shift31_i32_ofInt] at hr_eq
  let s : I32 := a >>> (31 : I32)
  let m : I32 := s &&& (8380417 : I32)
  let A : Int := a.toInt
  have hs : s = a >>> (31 : I32) := rfl
  have hmdef : m = s &&& (8380417 : I32) := rfl
  have hAdef : A = a.toInt := rfl
  rw [← hs, ← hmdef] at hr_eq
  rw [← hAdef] at hlo hhi ⊢
  have ha_lo : -(2 ^ 31) ≤ A := a.le_toInt
  have ha_hi : A < 2 ^ 31 := a.toInt_lt
  have hs_int : s.toInt = if A < 0 then -1 else 0 := by
    rw [hs, i32_shr31_toInt, ← hAdef]
    exact int_shr31_eq ha_lo ha_hi
  have hm_int : m.toInt = if A < 0 then 8380417 else 0 := by
    by_cases hneg : A < 0
    · have hs_eq : s = -1 := by
        apply Int32.toInt.inj
        rw [hs_int, ite_eq_left hneg]
        decide
      rw [ite_eq_left hneg, hmdef, hs_eq]
      exact and_neg_one_q_toInt
    · have hs_eq : s = 0 := by
        apply Int32.toInt.inj
        rw [hs_int, ite_eq_right hneg]
        decide
      rw [ite_eq_right hneg, hmdef, hs_eq]
      decide
  have hr_int : r.toInt = (A + m.toInt).bmod (2 ^ 32) := by
    rw [← hr_eq]
    simp only [Int32.toInt_add, ← hAdef]
  have hfinal := caddq_core hlo hhi hm_int hr_int
  unfold modEqQ MLDSA_Q
  exact hfinal

end CryptoVerified.MLDSAProof
