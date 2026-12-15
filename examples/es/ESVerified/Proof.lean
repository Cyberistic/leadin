import LeadinTrusted.Semantics
import LeadinTrusted.IEEE754
import ESVerified.Captured
import ESVerified.Spec

/-!
# ESVerified.Proof

Formal verification of `examples/es/es_core.odin` against the ECMA-262
specifications in `ESVerified.Spec` and `LeadinTrusted.IEEE754`.
-/

namespace ESVerified.Proof

open LeadinTrusted
open ESVerified.Captured
open ESVerified.Spec

/-! ## Core bit-level helper lemmas -/

private theorem res_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

private theorem u64Shr_of_lt (a b : U64) (h : b.toNat < 64) :
    u64Shr a b = .ok (a >>> b) := by
  unfold u64Shr
  have hge : ¬ (b.toNat ≥ 64) := Nat.not_le.mpr h
  simp [hge]

private theorem u64Shl_of_lt (a b : U64) (h : b.toNat < 64) :
    u64Shl a b = .ok (a <<< b) := by
  unfold u64Shl
  have hge : ¬ (b.toNat ≥ 64) := Nat.not_le.mpr h
  simp [hge]

private theorem u32Shl_of_lt (a b : U32) (h : b.toNat < 32) :
    u32Shl a b = .ok (a <<< b) := by
  unfold u32Shl
  have hge : ¬ (b.toNat ≥ 32) := Nat.not_le.mpr h
  simp [hge]

private theorem u32Shr_of_lt (a b : U32) (h : b.toNat < 32) :
    u32Shr a b = .ok (a >>> b) := by
  unfold u32Shr
  have hge : ¬ (b.toNat ≥ 32) := Nat.not_le.mpr h
  simp [hge]

private theorem u64Shr52 (bits : U64) :
    u64Shr bits (52 : U64) = .ok (bits >>> (52 : U64)) :=
  u64Shr_of_lt bits (52 : U64) (by decide)

private theorem u64Shr63 (bits : U64) :
    u64Shr bits (63 : U64) = .ok (bits >>> (63 : U64)) :=
  u64Shr_of_lt bits (63 : U64) (by decide)

private theorem f64_exp_lt (bits : U64) : (F64Bits.mk bits).exp < 2048 := by
  unfold F64Bits.exp
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight,
    show (2047 : U64).toNat = 2 ^ 11 - 1 by decide,
    show (52 : U64).toNat = 52 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem f64_frac_lt (bits : U64) : (F64Bits.mk bits).frac < 2 ^ 52 := by
  unfold F64Bits.frac
  simp only [UInt64.toNat_and,
    show (4503599627370495 : U64).toNat = 2 ^ 52 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem f64_exp_eq (bits : U64) :
    (F64Bits.mk bits).exp = (bits.toNat / 2 ^ 52) % 2 ^ 11 := by
  unfold F64Bits.exp
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight,
    show (2047 : U64).toNat = 2 ^ 11 - 1 by decide,
    show (52 : U64).toNat = 52 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

private theorem f64_frac_eq (bits : U64) :
    (F64Bits.mk bits).frac = bits.toNat % 2 ^ 52 := by
  unfold F64Bits.frac
  simp only [UInt64.toNat_and,
    show (4503599627370495 : U64).toNat = 2 ^ 52 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem f64_sign_eq (bits : U64) :
    (F64Bits.mk bits).sign = decide (bits.toNat ≥ 2 ^ 63) := by
  unfold F64Bits.sign
  have hlt : bits.toNat < 2 ^ 64 := bits.toNat_lt
  have hval : (((bits >>> (63 : U64)) &&& (1 : U64)).toNat) = bits.toNat / 2 ^ 63 := by
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight,
      show (63 : U64).toNat = 63 by decide,
      show (1 : U64).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    have hq : bits.toNat / 2 ^ 63 < 2 := by omega
    exact Nat.mod_eq_of_lt hq
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro hne
    have hneNat : (((bits >>> (63 : U64)) &&& (1 : U64)).toNat) ≠ 0 := by
      intro hz; apply hne; apply UInt64.toNat_inj.mp; exact hz
    rw [hval] at hneNat; omega
  · intro hge hz
    have hzNat := congrArg UInt64.toNat hz
    rw [hval, UInt64.toNat_zero] at hzNat; omega

private theorem f64_bits_decomp (bits : U64) :
    bits.toNat =
      (if (F64Bits.mk bits).sign then 2 ^ 63 else 0) +
      (F64Bits.mk bits).exp * 2 ^ 52 +
      (F64Bits.mk bits).frac := by
  rw [f64_sign_eq, f64_exp_eq, f64_frac_eq]
  have hlt : bits.toNat < 2 ^ 64 := bits.toNat_lt
  by_cases hs : bits.toNat ≥ 2 ^ 63 <;> simp [hs] <;> omega

private theorem mant_or_eq_add (frac : U64) (h : frac.toNat < 2 ^ 52) :
    ((4503599627370496 : U64) ||| frac).toNat = 2 ^ 52 + frac.toNat := by
  rw [UInt64.toNat_or, show (4503599627370496 : U64).toNat = 2 ^ 52 by decide]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases heq : i = 52
  · subst heq
    have hdiv : (2 ^ 52 + frac.toNat) / 2 ^ 52 = 1 := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
    simp
  · have hdec : decide (52 = i) = false := decide_eq_false (Ne.symm heq)
    rw [hdec, Bool.false_or]
    by_cases hi : i < 52
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have hpow : 2 ^ 52 = 2 ^ i * (2 * 2 ^ (51 - i)) := by
        have h1 : 52 = i + (1 + (51 - i)) := by omega
        conv => lhs; rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      rw [hpow, Nat.mul_add_div hpos]
      have hmod : (2 * 2 ^ (51 - i) + frac.toNat / 2 ^ i) % 2 = (frac.toNat / 2 ^ i) % 2 := by omega
      rw [hmod]
    · have hgt : 52 < i := by omega
      have hlt2 : 2 ^ 52 + frac.toNat < 2 ^ i := by
        have hp : 2 ^ 53 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hlt1 : frac.toNat < 2 ^ i := by omega
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private theorem u32_xor_mask32 (x : U32) :
    (x ^^^ (4294967295 : U32)).toNat = 2 ^ 32 - 1 - x.toNat := by
  have hlt : x.toNat < 2 ^ 32 := x.toNat_lt
  rw [UInt32.toNat_xor, show (4294967295 : U32).toNat = 2 ^ 32 - 1 by decide]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 32
  · simp only [hi, decide_true, Bool.xor_true]
    have hcomp : ∀ (k : Nat) (n : Nat), n < 2 ^ k → ∀ j, j < k →
        (2 ^ k - 1 - n).testBit j = !(n.testBit j) := by
      intro k
      induction k with
      | zero => intro n _ j hj; omega
      | succ k ih =>
        intro n hn j hj
        cases j with
        | zero =>
          simp only [Nat.testBit_zero]
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
          have hge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          have hmod : (2 ^ (k + 1) - 1 - n) % 2 = 1 - n % 2 := by omega
          rw [hmod]
          cases hnm : n % 2 with
          | zero => decide
          | succ m =>
            have hm0 : m = 0 := by omega
            subst hm0; decide
        | succ j =>
          simp only [Nat.testBit_succ]
          have hdiv : (2 ^ (k + 1) - 1 - n) / 2 = 2 ^ k - 1 - n / 2 := by
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
            have hge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            omega
          rw [hdiv]
          exact ih (n / 2) (by rw [Nat.pow_succ] at hn; omega) j (by omega)
    exact (hcomp 32 x.toNat hlt i hi).symm
  · simp only [hi, decide_false, Bool.xor_false]
    have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (by omega)
    have h2 : (2 ^ 32 - 1 - x.toNat).testBit i = false := Nat.testBit_lt_two_pow (by omega)
    rw [h1, h2]

private theorem i64ToI32_u32ToI64_toInt (u : U32) :
    (i64ToI32 (u32ToI64 u)).toInt =
      if u.toNat ≥ 2 ^ 31 then (u.toNat : Int) - 2 ^ 32 else (u.toNat : Int) := by
  unfold i64ToI32 u32ToI64
  have hu : u.toNat < 2 ^ 32 := u.toNat_lt
  have hsz64 : Int64.size = 2 ^ 64 := rfl
  have hi64 : (Int64.ofNat u.toNat).toInt = (u.toNat : Int) := by
    rw [Int64.toInt_ofNat', hsz64]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [Int64.toInt_toInt32, hi64]
  by_cases hge : u.toNat ≥ 2 ^ 31
  · simp only [hge, ↓reduceIte]
    have h1 : ((u.toNat : Int) - 2 ^ 32).bmod (2 ^ 32) = (u.toNat : Int) - 2 ^ 32 :=
      Int.bmod_eq_of_le (by omega) (by omega)
    have h2 : (u.toNat : Int) = ((u.toNat : Int) - 2 ^ 32) + ((2 ^ 32 : Nat) : Int) := by omega
    conv => lhs; rw [h2]
    rw [Int.add_bmod_right, h1]
  · simp only [hge, ↓reduceIte]
    exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem u8ToI8_toInt (u : U8) :
    (u8ToI8 u).toInt = (u.toNat : Int).bmod 256 := by
  unfold u8ToI8
  have h1 : u.toInt8.toInt = u.toInt8.toBitVec.toInt := rfl
  rw [h1, UInt8.toBitVec_toInt8, BitVec.toInt_eq_toNat_bmod]
  rfl

/-! ## §1. Classification, Number::equal, SameValue, and SameValueZero -/

private theorem isNaN_expr (bits : U64) :
    ((((bits >>> (52 : U64)) &&& (2047 : U64)) == (2047 : U64)) &&
      ((bits &&& (4503599627370495 : U64)) != (0 : U64)))
      = (F64Bits.mk bits).isNaN := by
  unfold F64Bits.isNaN F64Bits.exp F64Bits.frac
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using congrArg UInt64.toNat h1, ?_⟩
    intro hz; apply h2; apply UInt64.toNat_inj.mp; exact hz
  · rintro ⟨h1, h2⟩
    refine ⟨UInt64.toNat_inj.mp (by simpa using h1), ?_⟩
    intro hz; apply h2; simpa using congrArg UInt64.toNat hz

private theorem nat_mod63_iff (n : Nat) :
    n % 2 ^ 63 = 0 ↔ n % 2 ^ 52 = 0 ∧ (n >>> 52) % 2 ^ 11 = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem isZero_expr (bits : U64) :
    ((bits &&& (9223372036854775807 : U64)) == (0 : U64))
      = (F64Bits.mk bits).isZero := by
  unfold F64Bits.isZero F64Bits.exp F64Bits.frac
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, ← UInt64.toNat_inj,
    UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_zero,
    show (2047 : U64).toNat = 2 ^ 11 - 1 by decide,
    show (4503599627370495 : U64).toNat = 2 ^ 52 - 1 by decide,
    show (9223372036854775807 : U64).toNat = 2 ^ 63 - 1 by decide,
    show (52 : U64).toNat = 52 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  exact (nat_mod63_iff bits.toNat).trans and_comm

theorem es_is_nan_spec (bits : U64) :
    es_is_nan bits = .ok (F64Bits.mk bits).isNaN := by
  unfold es_is_nan
  rw [u64Shr52, res_bind_ok, isNaN_expr]
  rfl

theorem es_is_zero_spec (bits : U64) :
    es_is_zero bits = .ok (F64Bits.mk bits).isZero := by
  unfold es_is_zero
  rw [isZero_expr]
  rfl

theorem es_number_equal_spec (a b : U64) :
    es_number_equal a b = .ok (numberEqualSpec a b) := by
  unfold es_number_equal numberEqualSpec F64Bits.ieeeEq
  simp only [es_is_nan_spec, es_is_zero_spec, res_bind_ok]
  cases ha : (F64Bits.mk a).isNaN <;> cases hb : (F64Bits.mk b).isNaN <;>
    cases hza : (F64Bits.mk a).isZero <;> cases hzb : (F64Bits.mk b).isZero <;>
    simp [res_bind_ok] <;> rfl

theorem es_same_value_spec (a b : U64) :
    es_same_value a b = .ok (sameValueSpec a b) := by
  unfold es_same_value sameValueSpec
  simp only [es_is_nan_spec, res_bind_ok]
  cases ha : (F64Bits.mk a).isNaN <;> cases hb : (F64Bits.mk b).isNaN <;>
    simp <;> rfl

theorem es_same_value_zero_spec (a b : U64) :
    es_same_value_zero a b = .ok (sameValueZeroSpec a b) := by
  unfold es_same_value_zero sameValueZeroSpec
  simp only [es_is_nan_spec, es_is_zero_spec, res_bind_ok]
  cases ha : (F64Bits.mk a).isNaN <;> cases hb : (F64Bits.mk b).isNaN <;>
    cases hza : (F64Bits.mk a).isZero <;> cases hzb : (F64Bits.mk b).isZero <;>
    simp [res_bind_ok] <;> rfl

/-- ECMA-262 §7.2.10 `SameValue` is a total equivalence relation on all `2^64`
IEEE-754 binary64 bit patterns, equates arbitrary NaN payloads, and separates
`+0.0` from `-0.0`. -/
theorem es_same_value_equivalence :
    (∀ a, es_same_value a a = .ok true) ∧
    (∀ a b, es_same_value a b = es_same_value b a) ∧
    (∀ a b c, es_same_value a b = .ok true → es_same_value b c = .ok true →
      es_same_value a c = .ok true) ∧
    (∀ a b, (F64Bits.mk a).isNaN = true → (F64Bits.mk b).isNaN = true →
      es_same_value a b = .ok true) ∧
    es_same_value F64Bits.posZero.bits F64Bits.negZero.bits = .ok false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [es_same_value_spec]; unfold sameValueSpec
    cases (F64Bits.mk a).isNaN <;> simp
  · intro a b
    rw [es_same_value_spec, es_same_value_spec]; unfold sameValueSpec
    have hbeq : (a == b) = (b == a) := by
      apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, beq_iff_eq]; exact eq_comm
    cases ha : (F64Bits.mk a).isNaN <;> cases hb : (F64Bits.mk b).isNaN
    · simp only [ha, hb, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact congrArg Result.ok hbeq
    · simp only [ha, hb, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [ha, hb, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [ha, hb, Bool.true_and, ↓reduceIte]
  · intro a b c hab hbc
    rw [es_same_value_spec] at hab hbc ⊢
    have hab' := Result.ok.inj hab
    have hbc' := Result.ok.inj hbc
    apply congrArg Result.ok
    unfold sameValueSpec at hab' hbc' ⊢
    cases ha : (F64Bits.mk a).isNaN <;> cases hb : (F64Bits.mk b).isNaN <;>
      cases hc : (F64Bits.mk c).isNaN
    all_goals simp only [ha, hb, hc, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hab' hbc' ⊢
    all_goals try exact hab'.trans hbc'
    all_goals try exact Bool.noConfusion hab'
    all_goals try exact Bool.noConfusion hbc'
  · intro a b ha hb
    rw [es_same_value_spec]; simp [sameValueSpec, ha, hb]
  · rw [es_same_value_spec]; decide

/-- ECMA-262 §7.2.11 `SameValueZero` is a total equivalence relation on all `2^64`
bit patterns, equates `+0.0` and `-0.0`, is strictly coarser than `SameValue`,
and coincides with `Number::equal` on all non-NaNs. -/
theorem es_same_value_zero_equivalence_and_hierarchy :
    (∀ a, es_same_value_zero a a = .ok true) ∧
    (∀ a b, es_same_value_zero a b = es_same_value_zero b a) ∧
    (∀ a b c, es_same_value_zero a b = .ok true → es_same_value_zero b c = .ok true →
      es_same_value_zero a c = .ok true) ∧
    es_same_value_zero F64Bits.posZero.bits F64Bits.negZero.bits = .ok true ∧
    (∀ a b, es_same_value a b = .ok true → es_same_value_zero a b = .ok true) ∧
    (∀ a b, (F64Bits.mk a).isNaN = false → (F64Bits.mk b).isNaN = false →
      es_same_value_zero a b = es_number_equal a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [es_same_value_zero_spec]; unfold sameValueZeroSpec
    cases (F64Bits.mk a).isNaN <;> cases (F64Bits.mk a).isZero <;> simp
  · intro a b
    rw [es_same_value_zero_spec, es_same_value_zero_spec]; unfold sameValueZeroSpec
    have hbeq : (a == b) = (b == a) := by
      apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, beq_iff_eq]; exact eq_comm
    cases ha : (F64Bits.mk a).isNaN <;> cases hb : (F64Bits.mk b).isNaN <;>
      cases hza : (F64Bits.mk a).isZero <;> cases hzb : (F64Bits.mk b).isZero
    all_goals simp only [ha, hb, hza, hzb, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte]
    all_goals try rfl
    all_goals exact congrArg Result.ok hbeq
  · intro a b c hab hbc
    rw [es_same_value_zero_spec] at hab hbc ⊢
    have hab' := Result.ok.inj hab
    have hbc' := Result.ok.inj hbc
    apply congrArg Result.ok
    unfold sameValueZeroSpec at hab' hbc' ⊢
    cases ha : (F64Bits.mk a).isNaN <;> cases hb : (F64Bits.mk b).isNaN <;>
      cases hc : (F64Bits.mk c).isNaN <;>
      cases hza : (F64Bits.mk a).isZero <;> cases hzb : (F64Bits.mk b).isZero <;>
      cases hzc : (F64Bits.mk c).isZero
    all_goals simp only [ha, hb, hc, hza, hzb, hzc, Bool.true_and, Bool.false_and,
      Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hab' hbc' ⊢
    all_goals try exact Bool.noConfusion hab'
    all_goals try exact Bool.noConfusion hbc'
    all_goals try (subst hab'; simp_all)
    all_goals try (subst hbc'; simp_all)
  · rw [es_same_value_zero_spec]; decide
  · intro a b hab
    rw [es_same_value_spec] at hab
    rw [es_same_value_zero_spec]
    have hab' := Result.ok.inj hab
    apply congrArg Result.ok
    unfold sameValueSpec at hab'
    unfold sameValueZeroSpec
    cases ha : (F64Bits.mk a).isNaN <;> cases hb : (F64Bits.mk b).isNaN <;>
      cases hza : (F64Bits.mk a).isZero <;> cases hzb : (F64Bits.mk b).isZero <;>
      simp_all
  · intro a b ha hb
    rw [es_same_value_zero_spec, es_number_equal_spec]
    unfold sameValueZeroSpec numberEqualSpec F64Bits.ieeeEq
    simp [ha, hb]

/-! ## §2. ECMA-262 Numeric Conversions (ToUint32 / ToInt32 / ToUint16 / ToInt16 / ToUint8 / ToInt8) -/

private theorem emod_neg_nat (n : Nat) (m : Nat) (hm : 0 < m) :
    ((-(n : Int)) % (m : Int)).toNat = (m - n % m) % m := by
  have hlt : n % m < m := Nat.mod_lt n hm
  have h1 : (-(n : Int)) % (m : Int) = (-(n % m : Nat)) % (m : Int) := by
    have hdiv : m * (n / m) + n % m = n := Nat.div_add_mod n m
    have hcast : (n : Int) = (n / m : Nat) * (m : Int) + (n % m : Nat) := by
      have hmul : (m : Int) * (n / m : Nat) = (n / m : Nat) * (m : Int) := Int.mul_comm _ _
      have hdivI : (m : Int) * (n / m : Nat) + (n % m : Nat) = (n : Int) := by
        exact_mod_cast hdiv
      omega
    have hrew : -(n : Int) = (-(n % m : Nat)) + (-(n / m : Nat)) * (m : Int) := by
      have : -((n / m : Nat) * (m : Int)) = (-(n / m : Nat)) * (m : Int) := (Int.neg_mul _ _).symm
      omega
    rw [hrew, Int.add_mul_emod_self_right]
  rw [h1]
  by_cases hz : n % m = 0
  · simp [hz]
  · have hrew2 : -(n % m : Nat) = ((m - n % m : Nat) : Int) + (-1 : Int) * (m : Int) := by omega
    rw [hrew2, Int.add_mul_emod_self_right]
    have hlt2 : m - n % m < m := by omega
    have heq : ((m - n % m : Nat) : Int) % (m : Int) = ((m - n % m : Nat) : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [heq, Int.toNat_natCast, Nat.mod_eq_of_lt hlt2]

private theorem u32_zero_sub_toNat (x : U32) :
    ((0 : U32) - x).toNat = (2 ^ 32 - x.toNat) % 2 ^ 32 := by
  have hx : x.toNat < 2 ^ 32 := x.toNat_lt
  rw [UInt32.toNat_sub]
  have hz : (0 : U32).toNat = 0 := rfl
  rw [hz]
  omega

private theorem toUint32NatSpec_lt (bits : U64) : toUint32NatSpec bits < 2 ^ 32 := by
  unfold toUint32NatSpec
  have hge := Int.emod_nonneg (truncInt (F64Bits.mk bits)) (by decide : (2 ^ 32 : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos (truncInt (F64Bits.mk bits)) (by decide : (0 : Int) < 2 ^ 32)
  omega

theorem es_to_uint32_spec (bits : U64) :
    es_to_uint32 bits = .ok (UInt32.ofNat (toUint32NatSpec bits)) := by
  unfold es_to_uint32
  rw [u64Shr52, res_bind_ok]
  dsimp only
  let expU : U64 := (bits >>> (52 : U64)) &&& (2047 : U64)
  have hexp_toNat : expU.toNat = (F64Bits.mk bits).exp := rfl
  have hexp_lt : (F64Bits.mk bits).exp < 2048 := f64_exp_lt bits
  by_cases hout : (F64Bits.mk bits).exp < 1023 ∨ (F64Bits.mk bits).exp ≥ 1107
  · have hcond : (expU < (1023 : U64)) ∨ (expU ≥ (1107 : U64)) := by
      rcases hout with h | h
      · left; exact UInt64.lt_iff_toNat_lt.mpr (by simpa [hexp_toNat] using h)
      · right; exact UInt64.le_iff_toNat_le.mpr (by simpa [hexp_toNat] using h)
    have hif : (decide (expU < (1023 : U64)) || decide (expU ≥ (1107 : U64))) = true := by
      simp [hcond]
    rw [ite_eq_left hif]
    have hzero : toUint32NatSpec bits = 0 := by
      unfold toUint32NatSpec truncInt
      rcases hout with hlt | hge
      · simp [hlt]
      · by_cases h2047 : (F64Bits.mk bits).exp = 2047
        · simp [h2047]
        · have hnotlt : ¬ ((F64Bits.mk bits).exp < 1023) := by omega
          have hnotle : ¬ ((F64Bits.mk bits).exp ≤ 1075) := by omega
          have hbe : ((F64Bits.mk bits).exp == 2047) = false := beq_false_of_ne h2047
          have hdvd : (2 ^ 32 : Nat) ∣ 2 ^ ((F64Bits.mk bits).exp - 1075) :=
            Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨k, hk⟩ := hdvd
          have hmul : (2 ^ 52 + (F64Bits.mk bits).frac) * 2 ^ ((F64Bits.mk bits).exp - 1075) =
              ((2 ^ 52 + (F64Bits.mk bits).frac) * k) * 2 ^ 32 := by
            rw [hk, Nat.mul_comm (2 ^ 32) k, ← Nat.mul_assoc]
          simp only [hnotlt, decide_false, hbe, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
            hnotle, hmul]
          cases (F64Bits.mk bits).sign
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have : ((((2 ^ 52 + (F64Bits.mk bits).frac) * k * 2 ^ 32 : Nat) : Int)) % (2 ^ 32 : Int) = 0 := by
              rw [Int.natCast_mul]; exact Int.mul_emod_left _ _
            rw [this]; rfl
          · simp only [↓reduceIte]
            have : (-((((2 ^ 52 + (F64Bits.mk bits).frac) * k * 2 ^ 32 : Nat) : Int))) % (2 ^ 32 : Int) = 0 := by
              rw [Int.natCast_mul, ← Int.neg_mul]; exact Int.mul_emod_left _ _
            rw [this]; rfl
    rw [hzero]; rfl
  · have hlo : 1023 ≤ (F64Bits.mk bits).exp := by omega
    have hhi : (F64Bits.mk bits).exp < 1107 := by omega
    have hif : ¬ ((decide (expU < (1023 : U64)) || decide (expU ≥ (1107 : U64))) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, ge_iff_le,
        UInt64.le_iff_toNat_le, hexp_toNat]
      change ¬ ((F64Bits.mk bits).exp < 1023 ∨ 1107 ≤ (F64Bits.mk bits).exp)
      omega
    rw [ite_eq_right hif]
    let mantU : U64 := (4503599627370496 : U64) ||| (bits &&& (4503599627370495 : U64))
    have hmant_toNat : mantU.toNat = 2 ^ 52 + (F64Bits.mk bits).frac :=
      mant_or_eq_add (bits &&& (4503599627370495 : U64)) (f64_frac_lt bits)
    have hfin : ∀ mag : U32,
        mag.toNat =
          (if (F64Bits.mk bits).exp ≤ 1075 then
            (2 ^ 52 + (F64Bits.mk bits).frac) / 2 ^ (1075 - (F64Bits.mk bits).exp)
          else
            (2 ^ 52 + (F64Bits.mk bits).frac) * 2 ^ ((F64Bits.mk bits).exp - 1075)) % 2 ^ 32 →
        (do
          let __do_lift ← u64Shr bits (63 : U64)
          if (__do_lift &&& (1 : U64) != (0 : U64)) = true then pure ((0 : U32) - mag)
          else pure mag) = .ok (UInt32.ofNat (toUint32NatSpec bits)) := by
      intro mag hmag_val
      rw [u64Shr63, res_bind_ok]
      have hsign_expr : (((bits >>> (63 : U64)) &&& (1 : U64)) != (0 : U64)) = (F64Bits.mk bits).sign := rfl
      rw [hsign_expr]
      have hnotlt : ¬ ((F64Bits.mk bits).exp < 1023) := by omega
      have hnot2047 : (F64Bits.mk bits).exp ≠ 2047 := by omega
      have hbe2047 : ((F64Bits.mk bits).exp == 2047) = false := beq_false_of_ne hnot2047
      let magNat : Nat :=
        if (F64Bits.mk bits).exp ≤ 1075 then
          (2 ^ 52 + (F64Bits.mk bits).frac) / 2 ^ (1075 - (F64Bits.mk bits).exp)
        else
          (2 ^ 52 + (F64Bits.mk bits).frac) * 2 ^ ((F64Bits.mk bits).exp - 1075)
      cases hs : (F64Bits.mk bits).sign
      · simp only [Bool.false_eq_true, ↓reduceIte, pure, Result.ok.injEq]
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt bits)]
        unfold toUint32NatSpec truncInt
        simp only [hnotlt, decide_false, hbe2047, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hs]
        rw [hmag_val]
        have hmod : ((magNat : Int) % ((2 ^ 32 : Nat) : Int)).toNat = magNat % 2 ^ 32 := by
          rw [← Int.natCast_emod]; rfl
        exact hmod.symm
      · simp only [↓reduceIte, pure, Result.ok.injEq]
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt bits), u32_zero_sub_toNat]
        unfold toUint32NatSpec truncInt
        simp only [hnotlt, decide_false, hbe2047, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hs]
        rw [hmag_val]
        exact (emod_neg_nat magNat (2 ^ 32) (by decide)).symm
    by_cases hmid : (F64Bits.mk bits).exp ≤ 1075
    · have hle : expU ≤ (1075 : U64) :=
        UInt64.le_iff_toNat_le.mpr (by simpa [hexp_toNat] using hmid)
      have hshift_toNat : ((1075 : U64) - expU).toNat = 1075 - (F64Bits.mk bits).exp := by
        rw [UInt64.toNat_sub_of_le _ _ hle]; simp [hexp_toNat]
      have hshr := u64Shr_of_lt mantU ((1075 : U64) - expU) (by omega)
      rw [ite_eq_left hle, hshr, res_bind_ok]
      apply hfin
      unfold u64ToU32
      rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        hmant_toNat, hshift_toNat, Nat.mod_eq_of_lt (by omega : 1075 - (F64Bits.mk bits).exp < 64)]
      simp [hmid]
    · have hnotle : ¬ (expU ≤ (1075 : U64)) := by
        intro h; exact hmid (by simpa [hexp_toNat] using UInt64.le_iff_toNat_le.mp h)
      have hge1075 : (1075 : U64) ≤ expU :=
        UInt64.le_iff_toNat_le.mpr (by rw [hexp_toNat]; change 1075 ≤ _; omega)
      have hshift_toNat : (expU - (1075 : U64)).toNat = (F64Bits.mk bits).exp - 1075 := by
        rw [UInt64.toNat_sub_of_le _ _ hge1075]; simp [hexp_toNat]
      have hshift32_toNat : (u64ToU32 (expU - (1075 : U64))).toNat = (F64Bits.mk bits).exp - 1075 := by
        unfold u64ToU32; rw [UInt64.toNat_toUInt32, hshift_toNat]
        exact Nat.mod_eq_of_lt (by omega)
      have hshl := u32Shl_of_lt (u64ToU32 mantU) (u64ToU32 (expU - (1075 : U64))) (by omega)
      rw [ite_eq_right hnotle, hshl, res_bind_ok]
      apply hfin
      rw [UInt32.toNat_shiftLeft, hshift32_toNat]
      unfold u64ToU32
      rw [UInt64.toNat_toUInt32, hmant_toNat,
        Nat.mod_eq_of_lt (by omega : (F64Bits.mk bits).exp - 1075 < 32), Nat.shiftLeft_eq]
      simp only [hmid, ↓reduceIte]
      exact Nat.mod_mul_mod _ _ _

/-- ECMA-262 §7.1.7 special values (`NaN`, `±0`, `±∞`) map to `0`, and IEEE-754
negation negates `ToUint32` modulo `2^32`. -/
theorem es_to_uint32_special_and_neg :
    (∀ bits, (F64Bits.mk bits).isNaN = true → es_to_uint32 bits = .ok 0) ∧
    (∀ bits, (F64Bits.mk bits).isZero = true → es_to_uint32 bits = .ok 0) ∧
    (∀ bits, (F64Bits.mk bits).isInf = true → es_to_uint32 bits = .ok 0) ∧
    (∀ bits, es_to_uint32 (F64Bits.mk bits).neg.bits =
      .ok ((0 : U32) - UInt32.ofNat (toUint32NatSpec bits))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro bits hnan
    rw [es_to_uint32_spec]
    have hexp : (F64Bits.mk bits).exp = 2047 := by
      unfold F64Bits.isNaN at hnan; simp_all
    simp [toUint32NatSpec, truncInt, hexp]
  · intro bits hzero
    rw [es_to_uint32_spec]
    have hexp : (F64Bits.mk bits).exp = 0 := by
      unfold F64Bits.isZero at hzero; simp_all
    simp [toUint32NatSpec, truncInt, hexp]
  · intro bits hinf
    rw [es_to_uint32_spec]
    have hexp : (F64Bits.mk bits).exp = 2047 := by
      unfold F64Bits.isInf at hinf; simp_all
    simp [toUint32NatSpec, truncInt, hexp]
  · intro bits
    rw [es_to_uint32_spec]
    apply congrArg Result.ok
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt _),
      u32_zero_sub_toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt _)]
    have htrunc : truncInt (F64Bits.mk (F64Bits.mk bits).neg.bits) = -(truncInt (F64Bits.mk bits)) := by
      unfold truncInt
      have he : (F64Bits.mk (F64Bits.mk bits).neg.bits).exp = (F64Bits.mk bits).exp :=
        F64Bits.neg_exp (F64Bits.mk bits)
      have hf : (F64Bits.mk (F64Bits.mk bits).neg.bits).frac = (F64Bits.mk bits).frac :=
        F64Bits.neg_frac (F64Bits.mk bits)
      have hs : (F64Bits.mk (F64Bits.mk bits).neg.bits).sign = !((F64Bits.mk bits).sign) :=
        F64Bits.neg_sign (F64Bits.mk bits)
      rw [he, hf, hs]
      by_cases hc : (F64Bits.mk bits).exp < 1023 || (F64Bits.mk bits).exp == 2047
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        cases (F64Bits.mk bits).sign <;> simp
    unfold toUint32NatSpec
    rw [htrunc]
    let z := truncInt (F64Bits.mk bits)
    have h1 : (-z) % (2 ^ 32 : Int) = (-(z % (2 ^ 32 : Int))) % (2 ^ 32 : Int) := by
      have hz := Int.mul_ediv_add_emod z (2 ^ 32)
      have hmul : (2 ^ 32 : Int) * (z / (2 ^ 32)) = (z / (2 ^ 32)) * (2 ^ 32 : Int) := Int.mul_comm _ _
      have hrew : -z = -(z % (2 ^ 32)) + (-(z / (2 ^ 32))) * (2 ^ 32 : Int) := by omega
      rw [hrew, Int.add_mul_emod_self_right]
    change ((-z) % (2 ^ 32 : Int)).toNat = _
    rw [h1]
    have hnonneg : 0 ≤ z % (2 ^ 32 : Int) := Int.emod_nonneg z (by decide)
    have hcast : z % (2 ^ 32 : Int) = ((z % (2 ^ 32 : Int)).toNat : Int) :=
      (Int.toNat_of_nonneg hnonneg).symm
    have hlt32 : (z % (2 ^ 32 : Int)).toNat < 2 ^ 32 := by
      have := Int.emod_lt_of_pos z (show (0 : Int) < 2 ^ 32 by decide)
      omega
    conv => lhs; rw [hcast]
    have hpow32 : (2 ^ 32 : Int) = ((2 ^ 32 : Nat) : Int) := by decide
    rw [hpow32, emod_neg_nat _ (2 ^ 32) (by decide), ← hpow32, Nat.mod_eq_of_lt hlt32]

/-- ECMA-262 §7.1.6 `ToInt32`: exact signed integer value and sharp bounds
`[-2^31, 2^31 - 1]`. -/
theorem es_to_int32_spec (bits : U64) :
    ∃ r : I32, es_to_int32 bits = .ok r ∧
      r.toInt = toInt32IntSpec bits ∧ -(2 ^ 31) ≤ r.toInt ∧ r.toInt < 2 ^ 31 := by
  unfold es_to_int32
  rw [es_to_uint32_spec, res_bind_ok]
  refine ⟨i64ToI32 (u32ToI64 (UInt32.ofNat (toUint32NatSpec bits))), rfl, ?_, ?_, ?_⟩
  · rw [i64ToI32_u32ToI64_toInt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt bits)]
    rfl
  · rw [i64ToI32_u32ToI64_toInt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt bits)]
    have := toUint32NatSpec_lt bits
    split <;> omega
  · rw [i64ToI32_u32ToI64_toInt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt bits)]
    have := toUint32NatSpec_lt bits
    split <;> omega

private theorem emod_mod_dvd (z : Int) (a b : Nat) (ha : 0 < a) (hdvd : b ∣ a) :
    (z % (a : Int)).toNat % b = (z % (b : Int)).toNat := by
  obtain ⟨k, hk⟩ := hdvd
  have hz := Int.mul_ediv_add_emod z (a : Int)
  have hnonneg : 0 ≤ z % (a : Int) := Int.emod_nonneg z (by omega)
  have h1 : z % (b : Int) = (z % (a : Int)) % (b : Int) := by
    have hka : (a : Int) = (b : Int) * (k : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hk
      simpa [Int.natCast_mul] using this
    have hmul1 : (a : Int) * (z / (a : Int)) = ((z / (a : Int)) * (k : Int)) * (b : Int) := by
      let q := z / (a : Int)
      change (a : Int) * q = (q * (k : Int)) * (b : Int)
      rw [hka, Int.mul_comm (b : Int) (k : Int), Int.mul_assoc, Int.mul_comm (b : Int) q,
        ← Int.mul_assoc, Int.mul_comm (k : Int) q]
    have hrew : z = z % (a : Int) + ((z / (a : Int)) * (k : Int)) * (b : Int) := by omega
    conv => lhs; rw [hrew]
    exact Int.add_mul_emod_self_right _ _ _
  rw [h1]
  have hcast : z % (a : Int) = ((z % (a : Int)).toNat : Int) := (Int.toNat_of_nonneg hnonneg).symm
  conv => rhs; rw [hcast]
  rw [← Int.natCast_emod]
  rfl

/-- ECMA-262 §7.1.9 `ToUint16`: exact direct modulo `2^16` equivalence. -/
theorem es_to_uint16_spec (bits : U64) :
    es_to_uint16 bits = .ok (UInt16.ofNat (toUint16NatSpec bits)) := by
  unfold es_to_uint16
  rw [es_to_uint32_spec, res_bind_ok]
  apply congrArg Result.ok
  apply UInt16.toNat_inj.mp
  unfold u32ToU16
  rw [UInt32.toNat_toUInt16, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt bits),
    UInt16.toNat_ofNat']
  have hlt16 : toUint16NatSpec bits < 2 ^ 16 := by
    unfold toUint16NatSpec
    have h1 := Int.emod_nonneg (truncInt (F64Bits.mk bits)) (by decide : (2 ^ 16 : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos (truncInt (F64Bits.mk bits)) (by decide : (0 : Int) < 2 ^ 16)
    omega
  rw [Nat.mod_eq_of_lt hlt16]
  exact emod_mod_dvd (truncInt (F64Bits.mk bits)) (2 ^ 32) (2 ^ 16) (by decide) (by decide)

/-- ECMA-262 §7.1.8 `ToInt16`: exact signed value in `[-32768, 32767]`. -/
theorem es_to_int16_spec (bits : U64) :
    ∃ r : I32, es_to_int16 bits = .ok r ∧
      r.toInt = toInt16IntSpec bits ∧ -32768 ≤ r.toInt ∧ r.toInt ≤ 32767 := by
  unfold es_to_int16
  rw [es_to_uint16_spec, res_bind_ok]
  dsimp only
  have hlt16 : toUint16NatSpec bits < 65536 := by
    unfold toUint16NatSpec
    have h1 := Int.emod_nonneg (truncInt (F64Bits.mk bits)) (by decide : (2 ^ 16 : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos (truncInt (F64Bits.mk bits)) (by decide : (0 : Int) < 2 ^ 16)
    omega
  let v : I32 := i64ToI32 (u16ToI64 (UInt16.ofNat (toUint16NatSpec bits)))
  have hv_toInt : v.toInt = (toUint16NatSpec bits : Int) := by
    change (Int64.ofNat (UInt16.ofNat (toUint16NatSpec bits)).toNat).toInt32.toInt = _
    have hsz64 : Int64.size = 2 ^ 64 := rfl
    rw [Int64.toInt_toInt32, Int64.toInt_ofNat', hsz64, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hlt16]
    have hbm64 : (toUint16NatSpec bits : Int).bmod (2 ^ 64) = (toUint16NatSpec bits : Int) :=
      Int.bmod_eq_of_le (by omega) (by omega)
    rw [hbm64]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  by_cases hge : toUint16NatSpec bits ≥ 2 ^ 15
  · have hvge : v ≥ (32768 : I32) :=
      Int32.le_iff_toInt_le.mpr (by rw [hv_toInt, show (32768 : I32).toInt = 32768 by decide]; omega)
    refine ⟨v - (65536 : I32), ?_, ?_, ?_, ?_⟩
    · rw [ite_eq_left hvge]; rfl
    · rw [Int32.toInt_sub, hv_toInt, show (65536 : I32).toInt = 65536 by decide]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
      simp [toInt16IntSpec, hge]
    · rw [Int32.toInt_sub, hv_toInt, show (65536 : I32).toInt = 65536 by decide]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
    · rw [Int32.toInt_sub, hv_toInt, show (65536 : I32).toInt = 65536 by decide]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
  · have hvlt : ¬ (v ≥ (32768 : I32)) := by
      intro h; have := Int32.le_iff_toInt_le.mp h
      rw [hv_toInt, show (32768 : I32).toInt = 32768 by decide] at this; omega
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · rw [ite_eq_right hvlt]; rfl
    · rw [hv_toInt]; simp [toInt16IntSpec, hge]
    · rw [hv_toInt]; omega
    · rw [hv_toInt]; omega

/-- ECMA-262 §7.1.11 `ToUint8`: exact direct modulo `2^8` equivalence. -/
theorem es_to_uint8_spec (bits : U64) :
    es_to_uint8 bits = .ok (UInt8.ofNat (toUint8NatSpec bits)) := by
  unfold es_to_uint8
  rw [es_to_uint32_spec, res_bind_ok]
  apply congrArg Result.ok
  apply UInt8.toNat_inj.mp
  unfold u32ToU8
  rw [UInt32.toNat_toUInt8, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt bits),
    UInt8.toNat_ofNat']
  have hlt8 : toUint8NatSpec bits < 2 ^ 8 := by
    unfold toUint8NatSpec
    have h1 := Int.emod_nonneg (truncInt (F64Bits.mk bits)) (by decide : (2 ^ 8 : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos (truncInt (F64Bits.mk bits)) (by decide : (0 : Int) < 2 ^ 8)
    omega
  rw [Nat.mod_eq_of_lt hlt8]
  exact emod_mod_dvd (truncInt (F64Bits.mk bits)) (2 ^ 32) (2 ^ 8) (by decide) (by decide)

/-- ECMA-262 §7.1.10 `ToInt8`: exact signed value in `[-128, 127]`. -/
theorem es_to_int8_spec (bits : U64) :
    ∃ r : I8, es_to_int8 bits = .ok r ∧
      r.toInt = toInt8IntSpec bits ∧ -128 ≤ r.toInt ∧ r.toInt ≤ 127 := by
  unfold es_to_int8
  rw [es_to_uint8_spec, res_bind_ok]
  have hlt8 : toUint8NatSpec bits < 256 := by
    unfold toUint8NatSpec
    have h1 := Int.emod_nonneg (truncInt (F64Bits.mk bits)) (by decide : (2 ^ 8 : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos (truncInt (F64Bits.mk bits)) (by decide : (0 : Int) < 2 ^ 8)
    omega
  refine ⟨u8ToI8 (UInt8.ofNat (toUint8NatSpec bits)), rfl, ?_, ?_, ?_⟩
  · rw [u8ToI8_toInt, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt8]
    unfold toInt8IntSpec
    by_cases hge : toUint8NatSpec bits ≥ 2 ^ 7
    · simp only [hge, ↓reduceIte]
      have h1 : ((toUint8NatSpec bits : Int) - 256).bmod 256 = (toUint8NatSpec bits : Int) - 256 :=
        Int.bmod_eq_of_le (by omega) (by omega)
      have h2 : (toUint8NatSpec bits : Int) = ((toUint8NatSpec bits : Int) - 256) + ((256 : Nat) : Int) := by omega
      conv => lhs; rw [h2]
      rw [Int.add_bmod_right, h1]
      omega
    · simp only [hge, ↓reduceIte]
      exact Int.bmod_eq_of_le (by omega) (by omega)
  · rw [u8ToI8_toInt, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt8]
    have h1 := Int.le_bmod (x := (toUint8NatSpec bits : Int)) (by decide : 0 < 256)
    omega
  · rw [u8ToI8_toInt, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt8]
    have h2 := Int.bmod_lt (x := (toUint8NatSpec bits : Int)) (by decide : 0 < 256)
    omega

/-! ## §3. ECMA-262 §7.1.12 ToUint8Clamp (Round-Half-to-Even + Clamping) -/

/-- Exact ECMA-262 §7.1.12 `ToUint8Clamp` specification proof for ALL `2^64`
IEEE-754 binary64 bit patterns, proving that the bit-level thresholds and
halfway/sticky masks match exact rational round-to-nearest-ties-to-even. -/
theorem es_to_uint8_clamp_spec (bits : U64) :
    es_to_uint8_clamp bits = .ok (UInt8.ofNat (toUint8ClampSpec bits)) := by
  unfold es_to_uint8_clamp toUint8ClampSpec
  rw [u64Shr52, res_bind_ok]
  dsimp only
  let expU : U64 := (bits >>> (52 : U64)) &&& (2047 : U64)
  let fracU : U64 := bits &&& (4503599627370495 : U64)
  have hexp : expU.toNat = (F64Bits.mk bits).exp := rfl
  have hfrac : fracU.toNat = (F64Bits.mk bits).frac := rfl
  have hexp_lt : (F64Bits.mk bits).exp < 2048 := f64_exp_lt bits
  have hfrac_lt : (F64Bits.mk bits).frac < 2 ^ 52 := f64_frac_lt bits
  have hnan_iff : ((expU == (2047 : U64)) && (fracU != (0 : U64))) = (F64Bits.mk bits).isNaN :=
    isNaN_expr bits
  rw [hnan_iff]
  by_cases hnan : (F64Bits.mk bits).isNaN = true
  · simp [hnan]; rfl
  · have hnanF : (F64Bits.mk bits).isNaN = false := Bool.eq_false_iff.mpr hnan
    simp only [hnanF, Bool.false_eq_true, ↓reduceIte, Bool.false_or, u64Shr63, res_bind_ok]
    have hsign_expr : (((bits >>> (63 : U64)) &&& (1 : U64)) != (0 : U64)) = (F64Bits.mk bits).sign := rfl
    rw [hsign_expr]
    by_cases hsign : (F64Bits.mk bits).sign = true
    · simp [hsign]; rfl
    · have hsignF : (F64Bits.mk bits).sign = false := Bool.eq_false_iff.mpr hsign
      simp only [hsignF, Bool.false_eq_true, ↓reduceIte]
      have hdecomp : bits.toNat = (F64Bits.mk bits).exp * 2 ^ 52 + (F64Bits.mk bits).frac := by
        have := f64_bits_decomp bits
        simpa [hsignF] using this
      have h255_lit : (4643176031446892544 : U64).toNat = 1030 * 2 ^ 52 + 127 * 2 ^ 45 := by decide
      have hhalf_lit : (4602678819172646912 : U64).toNat = 1022 * 2 ^ 52 := by decide
      by_cases hge255 : bits ≥ (4643176031446892544 : U64)
      · rw [ite_eq_left hge255]
        have hbits_ge : bits.toNat ≥ 1030 * 2 ^ 52 + 127 * 2 ^ 45 := by
          have := UInt64.le_iff_toNat_le.mp hge255; omega
        by_cases he1031 : (F64Bits.mk bits).exp ≥ 1031
        · simp [he1031]; rfl
        · have he1030 : (F64Bits.mk bits).exp = 1030 := by omega
          have hfr : (F64Bits.mk bits).frac ≥ 127 * 2 ^ 45 := by omega
          have hnotlt : ¬ ((F64Bits.mk bits).exp < 1022) := by omega
          have hnum : 2 ^ 52 + (F64Bits.mk bits).frac ≥ 255 * 2 ^ (1075 - (F64Bits.mk bits).exp) := by
            rw [he1030]; omega
          simp [he1031, hnotlt, hnum]; rfl
      · rw [ite_eq_right hge255]
        have hbits_lt : bits.toNat < 1030 * 2 ^ 52 + 127 * 2 ^ 45 := by
          have h := mt UInt64.le_iff_toNat_le.mpr hge255; omega
        have he_le1030 : (F64Bits.mk bits).exp ≤ 1030 := by omega
        have hnot1031 : ¬ ((F64Bits.mk bits).exp ≥ 1031) := by omega
        simp only [hnot1031, ↓reduceIte]
        by_cases hleHalf : bits ≤ (4602678819172646912 : U64)
        · rw [ite_eq_left hleHalf]
          have hbits_le : bits.toNat ≤ 1022 * 2 ^ 52 := by
            have := UInt64.le_iff_toNat_le.mp hleHalf; omega
          by_cases hlt1022 : (F64Bits.mk bits).exp < 1022
          · simp [hlt1022]; rfl
          · have he1022 : (F64Bits.mk bits).exp = 1022 := by omega
            have hfr0 : (F64Bits.mk bits).frac = 0 := by omega
            simp [he1022, hfr0]; rfl
        · rw [ite_eq_right hleHalf]
          have hbits_gt : bits.toNat > 1022 * 2 ^ 52 := by
            have h := mt UInt64.le_iff_toNat_le.mpr hleHalf; omega
          have hnotlt1022 : ¬ ((F64Bits.mk bits).exp < 1022) := by omega
          simp only [hnotlt1022, ↓reduceIte]
          by_cases he1022 : (F64Bits.mk bits).exp = 1022
          · have hcmp1022 : (expU == (1022 : U64)) = true := by
              apply beq_iff_eq.mpr; apply UInt64.toNat_inj.mp; simpa [hexp] using he1022
            rw [ite_eq_left hcmp1022]
            have hfrpos : (F64Bits.mk bits).frac > 0 := by omega
            have hnum_lt : ¬ (2 ^ 52 + (F64Bits.mk bits).frac ≥ 255 * 2 ^ (1075 - 1022)) := by omega
            have hf0 : (2 ^ 52 + (F64Bits.mk bits).frac) / 2 ^ (1075 - 1022) = 0 := by omega
            have hr : (2 ^ 52 + (F64Bits.mk bits).frac) % 2 ^ (1075 - 1022) =
                2 ^ 52 + (F64Bits.mk bits).frac := by omega
            have h2r : 2 * (2 ^ 52 + (F64Bits.mk bits).frac) > 2 ^ (1075 - 1022) := by omega
            simp [he1022, hnum_lt, hf0, hr, h2r]; rfl
          · have hcmp1022 : ¬ ((expU == (1022 : U64)) = true) := by
              intro h; apply he1022
              have := congrArg UInt64.toNat (beq_iff_eq.mp h)
              simpa [hexp] using this
            rw [ite_eq_right hcmp1022]
            have he_lo : 1023 ≤ (F64Bits.mk bits).exp := by omega
            let shiftNat := 1075 - (F64Bits.mk bits).exp
            let halfNat := shiftNat - 1
            have hshift_bounds : 45 ≤ shiftNat ∧ shiftNat ≤ 52 := by omega
            have hshift_eq : shiftNat = halfNat + 1 := by omega
            have hden_lt : 255 * 2 ^ shiftNat > 2 ^ 52 + (F64Bits.mk bits).frac := by
              by_cases h1030 : (F64Bits.mk bits).exp = 1030
              · have hfr_lt : (F64Bits.mk bits).frac < 127 * 2 ^ 45 := by omega
                have hsn : shiftNat = 45 := by omega
                rw [hsn]; omega
              · have hge46 : 46 ≤ shiftNat := by omega
                have hp : 2 ^ 46 ≤ 2 ^ shiftNat := Nat.pow_le_pow_right (by decide) hge46
                omega
            have hnotge255 : ¬ (2 ^ 52 + (F64Bits.mk bits).frac ≥ 255 * 2 ^ shiftNat) := by omega
            rw [ite_eq_right hnotge255]
            let mantU : U64 := (4503599627370496 : U64) ||| fracU
            have hmant_toNat : mantU.toNat = 2 ^ 52 + (F64Bits.mk bits).frac :=
              mant_or_eq_add fracU hfrac_lt
            let shiftU : U64 := (1075 : U64) - expU
            have hshiftU_toNat : shiftU.toNat = shiftNat := by
              rw [UInt64.toNat_sub_of_le]
              · simp [hexp, shiftNat]
              · exact UInt64.le_iff_toNat_le.mpr (by rw [hexp]; change _ ≤ 1075; omega)
            let halfU : U64 := shiftU - (1 : U64)
            have hhalfU_toNat : halfU.toNat = halfNat := by
              rw [UInt64.toNat_sub_of_le]
              · simp [hshiftU_toNat, halfNat]
              · exact UInt64.le_iff_toNat_le.mpr (by rw [hshiftU_toNat]; change 1 ≤ _; omega)
            rw [u64Shr_of_lt mantU shiftU (by omega), res_bind_ok]
            rw [u64Shr_of_lt mantU halfU (by omega), res_bind_ok]
            let fU : U64 := mantU >>> shiftU
            have hfU_toNat : fU.toNat = (2 ^ 52 + (F64Bits.mk bits).frac) / 2 ^ shiftNat := by
              change (mantU >>> shiftU).toNat = _
              rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hmant_toNat, hshiftU_toNat,
                Nat.mod_eq_of_lt (by omega : shiftNat < 64)]
            have hf_lt255 : fU.toNat < 255 := by
              rw [hfU_toNat]
              exact Nat.div_lt_of_lt_mul (by omega)
            let hbU : U64 := (mantU >>> halfU) &&& (1 : U64)
            have hpow_half : 2 ^ shiftNat = 2 * 2 ^ halfNat := by
              rw [hshift_eq, Nat.pow_succ]; omega
            have hpow_pos : 0 < 2 ^ halfNat := Nat.pow_pos (by decide)
            let num := 2 ^ 52 + (F64Bits.mk bits).frac
            let r := num % 2 ^ shiftNat
            have hhb_toNat : hbU.toNat = r / 2 ^ halfNat := by
              change ((mantU >>> halfU) &&& (1 : U64)).toNat = _
              rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
                hmant_toNat, hhalfU_toNat, Nat.mod_eq_of_lt (by omega : halfNat < 64),
                show (1 : U64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
              have hdm : num / 2 ^ halfNat % 2 = (num % (2 * 2 ^ halfNat)) / 2 ^ halfNat := by
                have h1 : (2 * 2 ^ halfNat) * (num / (2 * 2 ^ halfNat)) + num % (2 * 2 ^ halfNat) = num :=
                  Nat.div_add_mod num (2 * 2 ^ halfNat)
                have h2 : num % (2 * 2 ^ halfNat) < 2 * 2 ^ halfNat :=
                  Nat.mod_lt num (show 0 < 2 * 2 ^ halfNat by omega)
                have hrew : num = 2 ^ halfNat * (2 * (num / (2 * 2 ^ halfNat))) + num % (2 * 2 ^ halfNat) := by
                  have hmul : (2 * 2 ^ halfNat) * (num / (2 * 2 ^ halfNat)) =
                      2 ^ halfNat * (2 * (num / (2 * 2 ^ halfNat))) := by
                    rw [Nat.mul_comm 2 (2 ^ halfNat), Nat.mul_assoc]
                  omega
                have hdiv2 : num / 2 ^ halfNat =
                    2 * (num / (2 * 2 ^ halfNat)) + (num % (2 * 2 ^ halfNat)) / 2 ^ halfNat := by
                  conv => lhs; rw [hrew]
                  exact Nat.mul_add_div hpow_pos _ _
                have hq2 : (num % (2 * 2 ^ halfNat)) / 2 ^ halfNat < 2 := by
                  exact Nat.div_lt_of_lt_mul (by omega)
                rw [hdiv2, Nat.mul_add_mod, Nat.mod_eq_of_lt hq2]
              rw [← hpow_half] at hdm
              exact hdm
            have hhb_lt2 : hbU.toNat < 2 := by
              rw [hhb_toNat]
              have hr_lt : r < 2 ^ shiftNat := Nat.mod_lt _ (by omega)
              exact Nat.div_lt_of_lt_mul (by omega : r < 2 ^ halfNat * 2)
            have hfnat_lt255 : num / 2 ^ shiftNat < 255 := by
              change (2 ^ 52 + (F64Bits.mk bits).frac) / 2 ^ shiftNat < 255
              rwa [hfU_toNat] at hf_lt255
            by_cases hhb0 : hbU.toNat = 0
            · have hhb_eq : (hbU == (0 : U64)) = true := by
                apply beq_iff_eq.mpr; apply UInt64.toNat_inj.mp; simpa using hhb0
              rw [ite_eq_left hhb_eq]
              have hr_lt : r < 2 ^ halfNat := by
                have hdiv := Nat.div_add_mod r (2 ^ halfNat)
                have hmod := Nat.mod_lt r hpow_pos
                rw [hhb_toNat] at hhb0
                rw [hhb0, Nat.mul_zero, Nat.zero_add] at hdiv
                omega
              have h2r_lt : 2 * r < 2 ^ shiftNat := by omega
              have hnotgt : ¬ (2 * r > 2 ^ shiftNat) := by omega
              rw [ite_eq_right hnotgt, ite_eq_left h2r_lt]
              apply congrArg Result.ok
              apply UInt8.toNat_inj.mp
              unfold u64ToU8
              rw [UInt64.toNat_toUInt8, UInt8.toNat_ofNat', hfU_toNat]
            · have hhb_ne : ¬ ((hbU == (0 : U64)) = true) := by
                intro h; apply hhb0
                simpa using congrArg UInt64.toNat (beq_iff_eq.mp h)
              have hhb1 : hbU.toNat = 1 := by omega
              rw [ite_eq_right hhb_ne, u64Shl_of_lt (1 : U64) halfU (by omega), res_bind_ok]
              let lowMaskU : U64 := ((1 : U64) <<< halfU) - (1 : U64)
              have hshl1_toNat : ((1 : U64) <<< halfU).toNat = 2 ^ halfNat := by
                rw [UInt64.toNat_shiftLeft, hhalfU_toNat]
                have hmod64 : halfNat % 64 = halfNat := Nat.mod_eq_of_lt (by omega)
                rw [hmod64, show (1 : U64).toNat = 1 by decide, Nat.shiftLeft_eq, Nat.one_mul]
                exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
              have hlowMask_toNat : lowMaskU.toNat = 2 ^ halfNat - 1 := by
                change (((1 : U64) <<< halfU) - (1 : U64)).toNat = _
                rw [UInt64.toNat_sub_of_le]
                · rw [hshl1_toNat]; rfl
                · exact UInt64.le_iff_toNat_le.mpr (by rw [hshl1_toNat]; change 1 ≤ _; omega)
              let lowU : U64 := mantU &&& lowMaskU
              have hlow_toNat : lowU.toNat = r % 2 ^ halfNat := by
                change (mantU &&& lowMaskU).toNat = _
                rw [UInt64.toNat_and, hmant_toNat, hlowMask_toNat, Nat.and_two_pow_sub_one_eq_mod]
                have hdm : r % 2 ^ halfNat = num % 2 ^ halfNat := by
                  have h1 : 2 ^ shiftNat * (num / 2 ^ shiftNat) + r = num :=
                    Nat.div_add_mod num (2 ^ shiftNat)
                  have hmul : 2 ^ shiftNat * (num / 2 ^ shiftNat) =
                      (num / 2 ^ shiftNat * 2) * 2 ^ halfNat := by
                    rw [hpow_half, Nat.mul_comm (2 * 2 ^ halfNat), ← Nat.mul_assoc]
                  have hrew : num = (num / 2 ^ shiftNat * 2) * 2 ^ halfNat + r := by omega
                  conv => rhs; rw [hrew]
                  rw [Nat.mul_add_mod_self_right]
                exact hdm.symm
              have hr_decomp : r = 2 ^ halfNat + lowU.toNat := by
                have hdiv := Nat.div_add_mod r (2 ^ halfNat)
                rw [hhb_toNat] at hhb1
                rw [hhb1, Nat.mul_one, ← hlow_toNat] at hdiv
                exact hdiv.symm
              have hf1_toNat : (fU &&& (1 : U64)).toNat = (num / 2 ^ shiftNat) % 2 := by
                rw [UInt64.toNat_and, hfU_toNat, show (1 : U64).toNat = 2 ^ 1 - 1 by decide,
                  Nat.and_two_pow_sub_one_eq_mod]
              by_cases hlow0 : lowU.toNat = 0
              · have h2r_eq : 2 * r = 2 ^ shiftNat := by omega
                have hnotgt : ¬ (2 * r > 2 ^ shiftNat) := by omega
                have hnotlt : ¬ (2 * r < 2 ^ shiftNat) := by omega
                have hlow_bne : (lowU != (0 : U64)) = false := by
                  apply Bool.eq_false_iff.mpr; simp [bne_iff_ne, ← UInt64.toNat_inj, hlow0]
                by_cases hodd : (num / 2 ^ shiftNat) % 2 = 1
                · have hf1_bne : ((fU &&& (1 : U64)) != (0 : U64)) = true := by
                    simp [bne_iff_ne, ← UInt64.toNat_inj, hf1_toNat, hodd]
                  have hcond_or : (lowU != (0 : U64) || (fU &&& (1 : U64)) != (0 : U64)) = true := by
                    simp [hlow_bne, hf1_bne]
                  have hodd_beq : ((num / 2 ^ shiftNat) % 2 == 1) = true := beq_iff_eq.mpr hodd
                  rw [ite_eq_left hcond_or, ite_eq_right hnotgt, ite_eq_right hnotlt, ite_eq_left hodd_beq]
                  apply congrArg Result.ok
                  apply UInt8.toNat_inj.mp
                  unfold u64ToU8
                  rw [UInt64.toNat_toUInt8, UInt64.toNat_add, hfU_toNat, UInt8.toNat_ofNat']
                  have h1 : (1 : U64).toNat = 1 := rfl
                  rw [h1, Nat.mod_eq_of_lt (by omega : num / 2 ^ shiftNat + 1 < 2 ^ 64)]
                · have hf1_bne : ((fU &&& (1 : U64)) != (0 : U64)) = false := by
                    apply Bool.eq_false_iff.mpr
                    simp [bne_iff_ne, ← UInt64.toNat_inj, hf1_toNat]; omega
                  have hcond_or : ¬ ((lowU != (0 : U64) || (fU &&& (1 : U64)) != (0 : U64)) = true) := by
                    simp [hlow_bne, hf1_bne]
                  have hodd_beq : ¬ (((num / 2 ^ shiftNat) % 2 == 1) = true) := by
                    rw [beq_iff_eq]; exact hodd
                  rw [ite_eq_right hcond_or, ite_eq_right hnotgt, ite_eq_right hnotlt, ite_eq_right hodd_beq]
                  apply congrArg Result.ok
                  apply UInt8.toNat_inj.mp
                  unfold u64ToU8
                  rw [UInt64.toNat_toUInt8, hfU_toNat, UInt8.toNat_ofNat']
              · have h2r_gt : 2 * r > 2 ^ shiftNat := by omega
                have hlow_bne : (lowU != (0 : U64)) = true := by
                  simp [bne_iff_ne, ← UInt64.toNat_inj, hlow0]
                have hcond_or : (lowU != (0 : U64) || (fU &&& (1 : U64)) != (0 : U64)) = true := by
                  simp [hlow_bne]
                rw [ite_eq_left hcond_or, ite_eq_left h2r_gt]
                apply congrArg Result.ok
                apply UInt8.toNat_inj.mp
                unfold u64ToU8
                rw [UInt64.toNat_toUInt8, UInt64.toNat_add, hfU_toNat, UInt8.toNat_ofNat']
                have h1 : (1 : U64).toNat = 1 := rfl
                rw [h1, Nat.mod_eq_of_lt (by omega : num / 2 ^ shiftNat + 1 < 2 ^ 64)]

/-- ECMA-262 §7.1.12 boundary & round-half-to-even laws for `es_to_uint8_clamp`:
`NaN -> 0`, all negative / `-0` -> `0`, `+∞ -> 255`, `-∞ -> 0`, and exact
ties-to-even at `0.5, 1.5, 2.5, 3.5, 254.5, 255.5`. -/
theorem es_to_uint8_clamp_laws :
    (∀ bits, (F64Bits.mk bits).isNaN = true → es_to_uint8_clamp bits = .ok 0) ∧
    (∀ bits, (F64Bits.mk bits).sign = true → es_to_uint8_clamp bits = .ok 0) ∧
    es_to_uint8_clamp F64Bits.posInf.bits = .ok 255 ∧
    es_to_uint8_clamp F64Bits.negInf.bits = .ok 0 ∧
    es_to_uint8_clamp 0x3FE0000000000000 = .ok 0 ∧
    es_to_uint8_clamp 0x3FF8000000000000 = .ok 2 ∧
    es_to_uint8_clamp 0x4004000000000000 = .ok 2 ∧
    es_to_uint8_clamp 0x400C000000000000 = .ok 4 ∧
    es_to_uint8_clamp 0x406FD00000000000 = .ok 254 ∧
    es_to_uint8_clamp 0x406FF00000000000 = .ok 255 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro bits hnan
    rw [es_to_uint8_clamp_spec]; simp [toUint8ClampSpec, hnan]
  · intro bits hsign
    rw [es_to_uint8_clamp_spec]; simp [toUint8ClampSpec, hsign]
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ## §4. ECMA-262 Shift and Bitwise Operators -/

private theorem u32_and31_toNat (b : U64) :
    (UInt32.ofNat (toUint32NatSpec b) &&& (31 : U32)).toNat = shiftCountSpec b := by
  unfold shiftCountSpec
  rw [UInt32.toNat_and, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt b),
    show (31 : U32).toNat = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem shiftCountSpec_lt32 (b : U64) : shiftCountSpec b < 32 :=
  Nat.mod_lt _ (by decide)

/-- ECMA-262 §6.1.6.1.17 `Number::leftShift`: total, UB-free, exact shift count
modulo `32`, and exact signed 32-bit output. -/
theorem es_left_shift_spec (a b : U64) :
    ∃ r : I32, es_left_shift a b = .ok r ∧ r.toInt = leftShiftSpec a b := by
  unfold es_left_shift
  rw [es_to_uint32_spec a, res_bind_ok, es_to_uint32_spec b, res_bind_ok]
  dsimp only
  have hsc : (UInt32.ofNat (toUint32NatSpec b) &&& (31 : U32)).toNat < 32 := by
    rw [u32_and31_toNat]; exact shiftCountSpec_lt32 b
  rw [u32Shl_of_lt _ _ hsc, res_bind_ok]
  refine ⟨i64ToI32 (u32ToI64 (UInt32.ofNat (toUint32NatSpec a) <<< (UInt32.ofNat (toUint32NatSpec b) &&& (31 : U32)))), rfl, ?_⟩
  rw [i64ToI32_u32ToI64_toInt, UInt32.toNat_shiftLeft,
    UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt a),
    u32_and31_toNat, Nat.mod_eq_of_lt (shiftCountSpec_lt32 b), Nat.shiftLeft_eq]
  rfl

/-- ECMA-262 §6.1.6.1.18 `Number::signedRightShift`: exact floor division
`⌊ToInt32(a) / 2^(ToUint32(b) mod 32)⌋` for all `2^64 × 2^64` inputs. -/
theorem es_signed_right_shift_spec (a b : U64) :
    ∃ r : I32, es_signed_right_shift a b = .ok r ∧ r.toInt = signedRightShiftSpec a b := by
  unfold es_signed_right_shift
  rw [es_to_uint32_spec a, res_bind_ok, es_to_uint32_spec b, res_bind_ok]
  dsimp only
  let lnum : U32 := UInt32.ofNat (toUint32NatSpec a)
  let sc : U32 := UInt32.ofNat (toUint32NatSpec b) &&& (31 : U32)
  have hlnum : lnum.toNat = toUint32NatSpec a := by
    change (UInt32.ofNat (toUint32NatSpec a)).toNat = _
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt a)]
  have hlnum_lt : lnum.toNat < 2 ^ 32 := lnum.toNat_lt
  have hsc_val : sc.toNat = shiftCountSpec b := u32_and31_toNat b
  have hsc_lt : sc.toNat < 32 := by rw [hsc_val]; exact shiftCountSpec_lt32 b
  have hmsb_iff : ((lnum &&& (2147483648 : U32)) != (0 : U32)) = decide (toUint32NatSpec a ≥ 2 ^ 31) := by
    have hbit : (lnum &&& (2147483648 : U32)).toNat = if lnum.toNat ≥ 2 ^ 31 then 2 ^ 31 else 0 := by
      rw [UInt32.toNat_and, show (2147483648 : U32).toNat = 2 ^ 31 by decide]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hi : i = 31
      · subst hi
        simp only [decide_true, Bool.and_true]
        by_cases hge : lnum.toNat ≥ 2 ^ 31
        · simp only [hge, ↓reduceIte, Nat.testBit_two_pow, decide_true]
          have hdiv : lnum.toNat / 2 ^ 31 = 1 := by omega
          rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
        · simp only [hge, ↓reduceIte, Nat.zero_testBit]
          have hdiv : lnum.toNat / 2 ^ 31 = 0 := by omega
          rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
      · have hne : decide (31 = i) = false := decide_eq_false (Ne.symm hi)
        simp only [hne, Bool.and_false]
        split
        · change false = (2 ^ 31).testBit i; rw [Nat.testBit_two_pow, hne]
        · simp
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne, decide_eq_true_eq]
    constructor
    · intro hne
      have hneNat : (lnum &&& (2147483648 : U32)).toNat ≠ 0 := by
        intro hz; apply hne; exact UInt32.toNat_inj.mp hz
      rw [hbit, hlnum] at hneNat
      by_cases h : toUint32NatSpec a ≥ 2 ^ 31
      · exact h
      · simp [h] at hneNat
    · intro hge hz
      have hzNat := congrArg UInt32.toNat hz
      rw [hbit, hlnum, ite_eq_left hge] at hzNat
      exact absurd hzNat (by decide)
  rw [hmsb_iff]
  by_cases hneg : toUint32NatSpec a ≥ 2 ^ 31
  · simp only [hneg, decide_true, ↓reduceIte]
    rw [u32Shr_of_lt _ _ hsc_lt, res_bind_ok]
    refine ⟨i64ToI32 (u32ToI64 (((lnum ^^^ (4294967295 : U32)) >>> sc) ^^^ (4294967295 : U32))), rfl, ?_⟩
    rw [i64ToI32_u32ToI64_toInt, u32_xor_mask32, UInt32.toNat_shiftRight,
      u32_xor_mask32, hlnum, hsc_val, Nat.mod_eq_of_lt (shiftCountSpec_lt32 b),
      Nat.shiftRight_eq_div_pow]
    have hq_lt : (2 ^ 32 - 1 - toUint32NatSpec a) / 2 ^ shiftCountSpec b < 2 ^ 31 := by
      have h1 : 2 ^ 32 - 1 - toUint32NatSpec a < 2 ^ 31 := by omega
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h1
    have hge_res : 2 ^ 32 - 1 - (2 ^ 32 - 1 - toUint32NatSpec a) / 2 ^ shiftCountSpec b ≥ 2 ^ 31 := by omega
    simp only [hge_res, ↓reduceIte]
    unfold signedRightShiftSpec toInt32IntSpec
    simp only [hneg, ↓reduceIte]
    have hnegSucc : (toUint32NatSpec a : Int) - 2 ^ 32 = Int.negSucc (2 ^ 32 - 1 - toUint32NatSpec a) := by
      rw [Int.negSucc_eq]; omega
    rw [hnegSucc]
    have hpow_pos : 0 < 2 ^ shiftCountSpec b := Nat.pow_pos (by decide)
    have hfdiv : Int.fdiv (Int.negSucc (2 ^ 32 - 1 - toUint32NatSpec a)) ((2 ^ shiftCountSpec b : Nat) : Int) =
        Int.negSucc ((2 ^ 32 - 1 - toUint32NatSpec a) / 2 ^ shiftCountSpec b) := by
      cases hpow : 2 ^ shiftCountSpec b with
      | zero => omega
      | succ d => rfl
    have hpow_cast : (2 : Int) ^ shiftCountSpec b = ((2 ^ shiftCountSpec b : Nat) : Int) := by simp
    rw [hpow_cast, hfdiv, Int.negSucc_eq]
    omega
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [u32Shr_of_lt _ _ hsc_lt, res_bind_ok]
    refine ⟨i64ToI32 (u32ToI64 (lnum >>> sc)), rfl, ?_⟩
    rw [i64ToI32_u32ToI64_toInt, UInt32.toNat_shiftRight, hlnum, hsc_val,
      Nat.mod_eq_of_lt (shiftCountSpec_lt32 b), Nat.shiftRight_eq_div_pow]
    have hlt31 : toUint32NatSpec a / 2 ^ shiftCountSpec b < 2 ^ 31 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hnotge : ¬ (toUint32NatSpec a / 2 ^ shiftCountSpec b ≥ 2 ^ 31) := by omega
    simp only [hnotge, ↓reduceIte]
    unfold signedRightShiftSpec toInt32IntSpec
    simp only [hneg, ↓reduceIte]
    have hpow_cast : (2 : Int) ^ shiftCountSpec b = ((2 ^ shiftCountSpec b : Nat) : Int) := by simp
    rw [hpow_cast]
    have hpow_pos : 0 < 2 ^ shiftCountSpec b := Nat.pow_pos (by decide)
    cases hpow : 2 ^ shiftCountSpec b with
    | zero => omega
    | succ d =>
      cases toUint32NatSpec a with
      | zero => simp [Int.fdiv]
      | succ k => rfl

/-- ECMA-262 §6.1.6.1.19 `Number::unsignedRightShift`: exact `⌊ToUint32(a) / 2^(ToUint32(b) mod 32)⌋`. -/
theorem es_unsigned_right_shift_spec (a b : U64) :
    es_unsigned_right_shift a b = .ok (UInt32.ofNat (unsignedRightShiftSpec a b)) := by
  unfold es_unsigned_right_shift unsignedRightShiftSpec
  rw [es_to_uint32_spec a, res_bind_ok, es_to_uint32_spec b, res_bind_ok]
  dsimp only
  have hsc : (UInt32.ofNat (toUint32NatSpec b) &&& (31 : U32)).toNat < 32 := by
    rw [u32_and31_toNat]; exact shiftCountSpec_lt32 b
  rw [u32Shr_of_lt _ _ hsc]
  apply congrArg Result.ok
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (toUint32NatSpec_lt a), u32_and31_toNat,
    Nat.mod_eq_of_lt (shiftCountSpec_lt32 b), Nat.shiftRight_eq_div_pow]
  have hlt : toUint32NatSpec a / 2 ^ shiftCountSpec b < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (toUint32NatSpec_lt a)
  exact (Nat.mod_eq_of_lt hlt).symm

/-- ECMA-262 §6.1.6.1.20–22 & §6.1.6.1.2 bitwise operators (`&`, `|`, `^`, `~`)
match their exact specs and obey standard 32-bit Boolean algebra identities
(commutativity, `x ^ x = 0`, `x << 0 = ToInt32(x)`, `x >>> 0 = ToUint32(x)`). -/
theorem es_bitwise_ops_spec :
    (∀ a b, ∃ r, es_bitwise_and a b = .ok r ∧ r.toInt = bitwiseAndSpec a b) ∧
    (∀ a b, ∃ r, es_bitwise_or a b = .ok r ∧ r.toInt = bitwiseOrSpec a b) ∧
    (∀ a b, ∃ r, es_bitwise_xor a b = .ok r ∧ r.toInt = bitwiseXorSpec a b) ∧
    (∀ a, ∃ r, es_bitwise_not a = .ok r ∧ r.toInt = bitwiseNotSpec a) ∧
    (∀ a b, es_bitwise_and a b = es_bitwise_and b a) ∧
    (∀ a b, es_bitwise_or a b = es_bitwise_or b a) ∧
    (∀ a b, es_bitwise_xor a b = es_bitwise_xor b a) ∧
    (∀ a, es_bitwise_xor a a = .ok 0) ∧
    (∀ a, es_left_shift a 0 = es_to_int32 a) ∧
    (∀ a, es_unsigned_right_shift a 0 = es_to_uint32 a) := by
  have hnat32_and : ∀ a b, toUint32NatSpec a &&& toUint32NatSpec b < 2 ^ 32 := fun a b =>
    Nat.and_lt_two_pow _ (toUint32NatSpec_lt b)
  have hnat32_or : ∀ a b, toUint32NatSpec a ||| toUint32NatSpec b < 2 ^ 32 := fun a b =>
    Nat.or_lt_two_pow (toUint32NatSpec_lt a) (toUint32NatSpec_lt b)
  have hnat32_xor : ∀ a b, toUint32NatSpec a ^^^ toUint32NatSpec b < 2 ^ 32 := fun a b =>
    Nat.xor_lt_two_pow (toUint32NatSpec_lt a) (toUint32NatSpec_lt b)
  have hnat32_not : ∀ a, toUint32NatSpec a ^^^ (2 ^ 32 - 1) < 2 ^ 32 := fun a =>
    Nat.xor_lt_two_pow (toUint32NatSpec_lt a) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    unfold es_bitwise_and
    rw [es_to_uint32_spec a, res_bind_ok, es_to_uint32_spec b, res_bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [i64ToI32_u32ToI64_toInt, UInt32.toNat_and,
      UInt32.toNat_ofNat', UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (toUint32NatSpec_lt a), Nat.mod_eq_of_lt (toUint32NatSpec_lt b)]
    unfold bitwiseAndSpec natToInt32Spec
    rw [Nat.mod_eq_of_lt (hnat32_and a b)]
  · intro a b
    unfold es_bitwise_or
    rw [es_to_uint32_spec a, res_bind_ok, es_to_uint32_spec b, res_bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [i64ToI32_u32ToI64_toInt, UInt32.toNat_or,
      UInt32.toNat_ofNat', UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (toUint32NatSpec_lt a), Nat.mod_eq_of_lt (toUint32NatSpec_lt b)]
    unfold bitwiseOrSpec natToInt32Spec
    rw [Nat.mod_eq_of_lt (hnat32_or a b)]
  · intro a b
    unfold es_bitwise_xor
    rw [es_to_uint32_spec a, res_bind_ok, es_to_uint32_spec b, res_bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [i64ToI32_u32ToI64_toInt, UInt32.toNat_xor,
      UInt32.toNat_ofNat', UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (toUint32NatSpec_lt a), Nat.mod_eq_of_lt (toUint32NatSpec_lt b)]
    unfold bitwiseXorSpec natToInt32Spec
    rw [Nat.mod_eq_of_lt (hnat32_xor a b)]
  · intro a
    unfold es_bitwise_not
    rw [es_to_uint32_spec a, res_bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [i64ToI32_u32ToI64_toInt, UInt32.toNat_xor,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt (toUint32NatSpec_lt a),
      show (4294967295 : U32).toNat = 2 ^ 32 - 1 by decide]
    unfold bitwiseNotSpec natToInt32Spec
    rw [Nat.mod_eq_of_lt (hnat32_not a)]
  · intro a b
    unfold es_bitwise_and
    rw [es_to_uint32_spec a, res_bind_ok, es_to_uint32_spec b, res_bind_ok]
    apply congrArg Result.ok; congr 2; apply UInt32.toNat_inj.mp
    simp [UInt32.toNat_and, Nat.and_comm]
  · intro a b
    unfold es_bitwise_or
    rw [es_to_uint32_spec a, res_bind_ok, es_to_uint32_spec b, res_bind_ok]
    apply congrArg Result.ok; congr 2; apply UInt32.toNat_inj.mp
    simp [UInt32.toNat_or, Nat.or_comm]
  · intro a b
    unfold es_bitwise_xor
    rw [es_to_uint32_spec a, res_bind_ok, es_to_uint32_spec b, res_bind_ok]
    apply congrArg Result.ok; congr 2; apply UInt32.toNat_inj.mp
    simp [UInt32.toNat_xor, Nat.xor_comm]
  · intro a
    unfold es_bitwise_xor
    rw [es_to_uint32_spec a, res_bind_ok, res_bind_ok]
    have hself : UInt32.ofNat (toUint32NatSpec a) ^^^ UInt32.ofNat (toUint32NatSpec a) = 0 := by
      apply UInt32.toNat_inj.mp; simp
    rw [hself]; decide
  · intro a
    unfold es_left_shift es_to_int32
    rw [es_to_uint32_spec a, res_bind_ok, es_to_uint32_spec 0, res_bind_ok]
    dsimp only
    have hz : toUint32NatSpec 0 = 0 := by decide
    have hsc0 : (UInt32.ofNat (toUint32NatSpec 0) &&& (31 : U32)) = 0 := by
      rw [hz]; decide
    rw [hsc0, u32Shl_of_lt _ _ (by decide), res_bind_ok]
    apply congrArg Result.ok; congr 2; apply UInt32.toNat_inj.mp
    simp
  · intro a
    rw [es_unsigned_right_shift_spec, es_to_uint32_spec]
    have hz : shiftCountSpec 0 = 0 := by decide
    simp [unsignedRightShiftSpec, hz]

/-! ## §5. ECMA-262 §11.1.4 UTF-16 Surrogate Pair Decoding & CodePointAt -/

theorem is_lead_surrogate_spec (cu : U16) :
    is_lead_surrogate cu = .ok (isLeadSurrogateSpec cu) := by
  unfold is_lead_surrogate isLeadSurrogateSpec
  apply congrArg Result.ok
  apply Bool.eq_iff_iff.mpr
  simp [UInt16.le_iff_toNat_le, ge_iff_le]

theorem is_trail_surrogate_spec (cu : U16) :
    is_trail_surrogate cu = .ok (isTrailSurrogateSpec cu) := by
  unfold is_trail_surrogate isTrailSurrogateSpec
  apply congrArg Result.ok
  apply Bool.eq_iff_iff.mpr
  simp [UInt16.le_iff_toNat_le, ge_iff_le]

/-- Lead and trail surrogate code-unit ranges are disjoint, and
`utf16_surrogate_to_code_point` matches ECMA-262 §11.1.4 and maps every valid
pair into the Unicode supplementary range `[0x10000, 0x10FFFF]`. -/
theorem utf16_surrogate_disjoint_and_decode_spec :
    (∀ cu, ¬ (isLeadSurrogateSpec cu = true ∧ isTrailSurrogateSpec cu = true)) ∧
    (∀ lead trail, isLeadSurrogateSpec lead = true → isTrailSurrogateSpec trail = true →
      utf16_surrogate_to_code_point lead trail = .ok (UInt32.ofNat (utf16DecodeSpec lead trail)) ∧
      0x10000 ≤ utf16DecodeSpec lead trail ∧ utf16DecodeSpec lead trail ≤ 0x10FFFF) := by
  refine ⟨?_, ?_⟩
  · intro cu ⟨hl, ht⟩
    have hl' : 0xD800 ≤ cu.toNat ∧ cu.toNat ≤ 0xDBFF := decide_eq_true_eq.mp hl
    have ht' : 0xDC00 ≤ cu.toNat ∧ cu.toNat ≤ 0xDFFF := decide_eq_true_eq.mp ht
    omega
  · intro lead trail hl ht
    have hl' : 0xD800 ≤ lead.toNat ∧ lead.toNat ≤ 0xDBFF := decide_eq_true_eq.mp hl
    have ht' : 0xDC00 ≤ trail.toNat ∧ trail.toNat ≤ 0xDFFF := decide_eq_true_eq.mp ht
    have hrange : 0x10000 ≤ utf16DecodeSpec lead trail ∧ utf16DecodeSpec lead trail ≤ 0x10FFFF := by
      unfold utf16DecodeSpec; omega
    refine ⟨?_, hrange.1, hrange.2⟩
    unfold utf16_surrogate_to_code_point
    rw [u32Shl_of_lt _ _ (by decide), res_bind_ok]
    apply congrArg Result.ok
    apply UInt32.toNat_inj.mp
    unfold u16ToU32 utf16DecodeSpec
    have hlead_sub : (lead.toUInt32 - (55296 : U32)).toNat = lead.toNat - 0xD800 := by
      rw [UInt32.toNat_sub_of_le]
      · simp
      · exact UInt32.le_iff_toNat_le.mpr (by simpa using hl'.1)
    have htrail_sub : (trail.toUInt32 - (56320 : U32)).toNat = trail.toNat - 0xDC00 := by
      rw [UInt32.toNat_sub_of_le]
      · simp
      · exact UInt32.le_iff_toNat_le.mpr (by simpa using ht'.1)
    rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_shiftLeft,
      hlead_sub, htrail_sub, UInt32.toNat_ofNat']
    have h10 : (10 : U32).toNat % 32 = 10 := by decide
    have hshl : (lead.toNat - 0xD800) <<< 10 = (lead.toNat - 0xD800) * 1024 := by
      rw [Nat.shiftLeft_eq]
    rw [h10, hshl]
    have h65536 : (65536 : U32).toNat = 0x10000 := rfl
    rw [h65536]
    rw [Nat.mod_eq_of_lt (by omega : (lead.toNat - 0xD800) * 1024 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (lead.toNat - 0xD800) * 1024 + (trail.toNat - 0xDC00) < 2 ^ 32)]

/-- `utf16_surrogate_to_code_point` is an exact bijection between
`[0xD800, 0xDBFF] × [0xDC00, 0xDFFF]` and `[0x10000, 0x10FFFF]`, with explicit
inverse `(utf16EncodeLead, utf16EncodeTrail)`. -/
theorem utf16_surrogate_bijection :
    (∀ cp, 0x10000 ≤ cp → cp ≤ 0x10FFFF →
      isLeadSurrogateSpec (utf16EncodeLead cp) = true ∧
      isTrailSurrogateSpec (utf16EncodeTrail cp) = true ∧
      utf16_surrogate_to_code_point (utf16EncodeLead cp) (utf16EncodeTrail cp) =
        .ok (UInt32.ofNat cp)) ∧
    (∀ lead trail, isLeadSurrogateSpec lead = true → isTrailSurrogateSpec trail = true →
      utf16EncodeLead (utf16DecodeSpec lead trail) = lead ∧
      utf16EncodeTrail (utf16DecodeSpec lead trail) = trail) := by
  refine ⟨?_, ?_⟩
  · intro cp hlo hhi
    have hlead_nat : (utf16EncodeLead cp).toNat = (cp - 0x10000) / 1024 + 0xD800 := by
      unfold utf16EncodeLead
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have htrail_nat : (utf16EncodeTrail cp).toNat = (cp - 0x10000) % 1024 + 0xDC00 := by
      unfold utf16EncodeTrail
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hl : isLeadSurrogateSpec (utf16EncodeLead cp) = true := by
      unfold isLeadSurrogateSpec; simp only [decide_eq_true_eq, hlead_nat]; omega
    have ht : isTrailSurrogateSpec (utf16EncodeTrail cp) = true := by
      unfold isTrailSurrogateSpec; simp only [decide_eq_true_eq, htrail_nat]; omega
    refine ⟨hl, ht, ?_⟩
    rw [(utf16_surrogate_disjoint_and_decode_spec.2 _ _ hl ht).1]
    apply congrArg Result.ok
    apply congrArg UInt32.ofNat
    unfold utf16DecodeSpec
    rw [hlead_nat, htrail_nat]
    omega
  · intro lead trail hl ht
    have hl' : 0xD800 ≤ lead.toNat ∧ lead.toNat ≤ 0xDBFF := decide_eq_true_eq.mp hl
    have ht' : 0xDC00 ≤ trail.toNat ∧ trail.toNat ≤ 0xDFFF := decide_eq_true_eq.mp ht
    constructor
    · apply UInt16.toNat_inj.mp
      unfold utf16EncodeLead utf16DecodeSpec
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    · apply UInt16.toNat_inj.mp
      unfold utf16EncodeTrail utf16DecodeSpec
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega

/-- ECMA-262 §11.1.4 `CodePointAt` / §22.1.3.3 `String.prototype.codePointAt`:
totally UB-free and bounds-safe for all slices `units.size ≤ i64MaxInt` and all
`pos : I64`, matching `utf16CodePointAtSpec`, with every valid code point in
`[0, 0x10FFFF]`. -/
theorem utf16_code_point_at_spec (units : OdinSlice U16) (pos : I64)
    (hlen : (units.size : Int) ≤ i64MaxInt) :
    utf16_code_point_at units pos = .ok (utf16CodePointAtSpec units pos) ∧
    ((utf16CodePointAtSpec units pos).2 = true →
      (utf16CodePointAtSpec units pos).1.toNat ≤ 0x10FFFF) := by
  have hmax : i64MaxInt = 2 ^ 63 - 1 := rfl
  have hsz64 : Int64.size = 2 ^ 64 := rfl
  have hsliceLen : sliceLen units = .ok (Int64.ofInt units.size) := by
    unfold sliceLen
    have hnot : ¬ ((units.size : Int) > i64MaxInt) := by omega
    simp [hnot]
  have hn_toInt : (Int64.ofInt units.size).toInt = (units.size : Int) := by
    rw [Int64.toInt_ofInt, hsz64]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hspec_bound : (utf16CodePointAtSpec units pos).2 = true →
      (utf16CodePointAtSpec units pos).1.toNat ≤ 0x10FFFF := by
    unfold utf16CodePointAtSpec
    by_cases h0 : pos.toInt < 0
    · simp only [h0, ↓reduceDIte]; intro h; exact Bool.noConfusion h
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : pos.toInt.toNat < units.size
      · simp only [h1, ↓reduceDIte]
        cases hl : isLeadSurrogateSpec units[pos.toInt.toNat]
        · intro _
          have hlt : units[pos.toInt.toNat].toNat < 2 ^ 16 := units[pos.toInt.toNat].toNat_lt
          simp only [Bool.false_eq_true, ↓reduceIte, UInt16.toNat_toUInt32]; omega
        · simp only [↓reduceIte]
          by_cases h2 : pos.toInt.toNat + 1 < units.size
          · simp only [h2, ↓reduceDIte]
            cases ht : isTrailSurrogateSpec units[pos.toInt.toNat + 1]
            · intro _
              have hlt : units[pos.toInt.toNat].toNat < 2 ^ 16 := units[pos.toInt.toNat].toNat_lt
              simp only [Bool.false_eq_true, ↓reduceIte, UInt16.toNat_toUInt32]; omega
            · intro _
              simp only [↓reduceIte]
              have hle := (utf16_surrogate_disjoint_and_decode_spec.2 _ _ hl ht).2.2
              rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              exact hle
          · intro _
            have hlt : units[pos.toInt.toNat].toNat < 2 ^ 16 := units[pos.toInt.toNat].toNat_lt
            simp only [h2, ↓reduceDIte, UInt16.toNat_toUInt32]; omega
      · simp only [h1, ↓reduceDIte]; intro h; exact Bool.noConfusion h
  refine ⟨?_, hspec_bound⟩
  unfold utf16_code_point_at utf16CodePointAtSpec
  rw [hsliceLen, res_bind_ok]
  dsimp only
  have hpos_neg : (pos < (0 : I64)) ↔ pos.toInt < 0 := Int64.lt_iff_toInt_lt
  have hpos_ge : (pos ≥ Int64.ofInt units.size) ↔ pos.toInt ≥ (units.size : Int) := by
    rw [ge_iff_le, Int64.le_iff_toInt_le, hn_toInt]
  by_cases h0 : pos.toInt < 0
  · have hcond : (decide (pos < (0 : I64)) || decide (pos ≥ Int64.ofInt units.size)) = true := by
      simp [hpos_neg, h0]
    simp only [h0, ↓reduceDIte, hcond, ↓reduceIte]; rfl
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : pos.toInt.toNat < units.size
    · have hcond : (decide (pos < (0 : I64)) || decide (pos ≥ Int64.ofInt units.size)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, hpos_neg, hpos_ge]
        exact ⟨h0, by omega⟩
      simp only [h1, ↓reduceDIte, hcond, Bool.false_eq_true, ↓reduceIte]
      have hget1 : sliceGet units pos = .ok units[pos.toInt.toNat] := by
        unfold sliceGet
        simp only [h0, ↓reduceDIte, h1]
      rw [hget1, res_bind_ok, is_lead_surrogate_spec, res_bind_ok]
      have hpos1_toInt : (pos + (1 : I64)).toInt = pos.toInt + 1 := by
        rw [Int64.toInt_add, show (1 : I64).toInt = 1 by decide]
        have hlo : -(2 ^ 63 : Int) ≤ pos.toInt := by omega
        exact Int.bmod_eq_of_le (by omega) (by omega)
      have hpos1_ge : ((pos + (1 : I64)) ≥ Int64.ofInt units.size) ↔
          pos.toInt.toNat + 1 ≥ units.size := by
        rw [ge_iff_le, Int64.le_iff_toInt_le, hpos1_toInt, hn_toInt]; omega
      cases hlead : isLeadSurrogateSpec units[pos.toInt.toNat]
      · simp [u16ToU32]; rfl
      · simp only [Bool.not_true, Bool.false_or, ↓reduceIte]
        by_cases h2 : pos.toInt.toNat + 1 < units.size
        · have hnotge2 : decide ((pos + (1 : I64)) ≥ Int64.ofInt units.size) = false := by
            simp only [decide_eq_false_iff_not, hpos1_ge]; omega
          simp only [h2, ↓reduceDIte, hnotge2, Bool.false_eq_true, ↓reduceIte]
          have hget2 : sliceGet units (pos + (1 : I64)) = .ok units[pos.toInt.toNat + 1] := by
            unfold sliceGet
            have hnn : ¬ ((pos + (1 : I64)).toInt < 0) := by omega
            have hidx : (pos + (1 : I64)).toInt.toNat = pos.toInt.toNat + 1 := by omega
            simp only [hnn, ↓reduceDIte, hidx, h2]
          rw [hget2, res_bind_ok, is_trail_surrogate_spec, res_bind_ok]
          cases htrail : isTrailSurrogateSpec units[pos.toInt.toNat + 1]
          · simp [u16ToU32]; rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [(utf16_surrogate_disjoint_and_decode_spec.2 _ _ hlead htrail).1, res_bind_ok]
            rfl
        · have hge2 : decide ((pos + (1 : I64)) ≥ Int64.ofInt units.size) = true := by
            simp only [decide_eq_true_eq, hpos1_ge]; omega
          simp only [h2, ↓reduceDIte, hge2, ↓reduceIte, u16ToU32]; rfl
    · have hcond : (decide (pos < (0 : I64)) || decide (pos ≥ Int64.ofInt units.size)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, hpos_neg, hpos_ge]
        right; omega
      simp only [h1, ↓reduceDIte, hcond, ↓reduceIte]; rfl

end ESVerified.Proof
