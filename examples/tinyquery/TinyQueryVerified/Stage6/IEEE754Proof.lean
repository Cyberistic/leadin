import LeadinTrusted.Semantics
import LeadinTrusted.IEEE754
import LeadinTrusted.OdinIR
import TinyQueryVerified.Stage6.IEEE754Captured
import TinyQueryVerified.Stage6.IEEE754Spec

namespace TinyQueryVerified.Stage6.IEEE754Proof

open LeadinTrusted
open TinyQueryVerified.Stage6.IEEE754Captured

private theorem u64Shr52 (bits : U64) :
    u64Shr bits (52 : U64) = .ok (bits >>> (52 : U64)) := by
  unfold u64Shr
  simp only [show ¬ ((52 : U64).toNat ≥ 64) by decide, ↓reduceIte]

private theorem isNaN_expr (bits : U64) :
    ((((bits >>> (52 : U64)) &&& (2047 : U64)) == (2047 : U64)) &&
      ((bits &&& (4503599627370495 : U64)) != (0 : U64)))
      = (F64Bits.mk bits).isNaN := by
  unfold F64Bits.isNaN F64Bits.exp F64Bits.frac
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simpa using congrArg UInt64.toNat h1
    · intro hz
      apply h2
      apply UInt64.toNat_inj.mp
      simpa using hz
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · apply UInt64.toNat_inj.mp
      simpa using h1
    · intro hz
      apply h2
      simp [hz]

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
    show ((52 : U64).toNat) = 52 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  exact (nat_mod63_iff bits.toNat).trans and_comm

theorem f64_is_nan_matches_ieee754 (bits : U64) :
    f64_is_nan bits = .ok (F64Bits.mk bits).isNaN := by
  simp [f64_is_nan, u64Shr52, isNaN_expr]

theorem f64_is_zero_matches_ieee754 (bits : U64) :
    f64_is_zero bits = .ok (F64Bits.mk bits).isZero := by
  simp [f64_is_zero, isZero_expr]

theorem f64_neg_matches_ieee754 (bits : U64) :
    f64_neg bits = .ok (F64Bits.mk bits).neg.bits := by
  rfl

theorem f64_ieee_eq_matches_ieee754 (a b : U64) :
    f64_ieee_eq a b = .ok ((F64Bits.mk a).ieeeEq (F64Bits.mk b)) := by
  unfold f64_ieee_eq F64Bits.ieeeEq
  simp only [result_bind_ok, u64Shr52, isNaN_expr, isZero_expr]
  cases ha : (F64Bits.mk a).isNaN <;> cases hb : (F64Bits.mk b).isNaN <;>
    cases hza : (F64Bits.mk a).isZero <;> cases hzb : (F64Bits.mk b).isZero <;>
    simp_all

theorem f64_ieee_eq_pos_neg_zero :
    f64_ieee_eq F64Bits.posZero.bits F64Bits.negZero.bits = .ok true := by
  rw [f64_ieee_eq_matches_ieee754]
  exact congrArg Result.ok F64Bits.ieeeEq_posZero_negZero

theorem f64_ieee_eq_qnan_false (b : U64) :
    f64_ieee_eq F64Bits.qNaN.bits b = .ok false := by
  rw [f64_ieee_eq_matches_ieee754]
  exact congrArg Result.ok
    (F64Bits.ieeeEq_nan_left _ _ F64Bits.qNaN_isNaN)

end TinyQueryVerified.Stage6.IEEE754Proof
