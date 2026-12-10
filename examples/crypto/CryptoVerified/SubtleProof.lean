import CryptoVerified.SubtleCaptured
import CryptoVerified.SubtleSpec

namespace CryptoVerified.SubtleProof

open LeadinTrusted
open CryptoVerified.SubtleCaptured

private theorem xor_cancel_right_u8 (a b : U8) : (a ^^^ b) ^^^ b = a := by
  rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

private theorem xor_cancel_right_u32 (a b : U32) : (a ^^^ b) ^^^ b = a := by
  rw [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero]

private theorem xor_cancel_right_u64 (a b : U64) : (a ^^^ b) ^^^ b = a := by
  rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

private theorem testBit31_true_of_ge {n : Nat} (h : 2 ^ 31 ≤ n)
    (hlt : n < 2 ^ 32) :
    n.testBit 31 = true := by
  unfold Nat.testBit
  simp [Nat.shiftRight_eq_div_pow]
  omega

private theorem two_pow31_le_of_testBit31 {n : Nat} (h : n.testBit 31 = true) :
    2 ^ 31 ≤ n := by
  unfold Nat.testBit at h
  simp [Nat.shiftRight_eq_div_pow] at h
  omega

private theorem testBit63_true_of_ge {n : Nat} (h : 2 ^ 63 ≤ n)
    (hlt : n < 2 ^ 64) :
    n.testBit 63 = true := by
  unfold Nat.testBit
  simp [Nat.shiftRight_eq_div_pow]
  omega

private theorem two_pow63_le_of_testBit63 {n : Nat} (h : n.testBit 63 = true) :
    2 ^ 63 ≤ n := by
  unfold Nat.testBit at h
  simp [Nat.shiftRight_eq_div_pow] at h
  omega

private theorem u32_neg_toNat (q : U32) :
    (-q).toNat = (2 ^ 32 - q.toNat) % 2 ^ 32 :=
  UInt32.toNat_neg q

private theorem u64_neg_toNat (q : U64) :
    (-q).toNat = (2 ^ 64 - q.toNat) % 2 ^ 64 :=
  UInt64.toNat_neg q

private theorem u32_topbit_or_neg (q : U32) (hq : q ≠ 0) :
    ((q ||| (-q)) >>> (31 : U32)) = 1 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight]
  have hqpos : 0 < q.toNat := by
    rcases Nat.eq_zero_or_pos q.toNat with hz | hpos
    · exfalso
      apply hq
      apply UInt32.toNat_inj.mp
      exact hz
    · exact hpos
  have htb : Nat.testBit (q ||| (-q)).toNat 31 = true := by
    rw [UInt32.toNat_or, Nat.testBit_or]
    by_cases hge : 2 ^ 31 ≤ q.toNat
    · have ht := testBit31_true_of_ge hge (UInt32.toNat_lt q)
      simp [ht]
    · have hneg_ge : 2 ^ 31 ≤ (-q).toNat := by
        rw [u32_neg_toNat]
        have hmod : (2 ^ 32 - q.toNat) % 2 ^ 32 = 2 ^ 32 - q.toNat :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        omega
      have ht := testBit31_true_of_ge hneg_ge (UInt32.toNat_lt _)
      simp only [ht, Bool.or_true]
  have hge2 : 2 ^ 31 ≤ (q ||| (-q)).toNat :=
    two_pow31_le_of_testBit31 htb
  have hlt2 : (q ||| (-q)).toNat < 2 ^ 32 := UInt32.toNat_lt _
  have e31 : ((31 : U32).toNat % 32) = 31 := rfl
  rw [e31, show ((1 : U32).toNat) = 1 from rfl, Nat.shiftRight_eq_div_pow]
  omega

private theorem u64_topbit_or_neg (q : U64) (hq : q ≠ 0) :
    ((q ||| (-q)) >>> (63 : U64)) = 1 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight]
  have hqpos : 0 < q.toNat := by
    rcases Nat.eq_zero_or_pos q.toNat with hz | hpos
    · exfalso
      apply hq
      apply UInt64.toNat_inj.mp
      exact hz
    · exact hpos
  have htb : Nat.testBit (q ||| (-q)).toNat 63 = true := by
    rw [UInt64.toNat_or, Nat.testBit_or]
    by_cases hge : 2 ^ 63 ≤ q.toNat
    · have ht := testBit63_true_of_ge hge (UInt64.toNat_lt q)
      simp [ht]
    · have hneg_ge : 2 ^ 63 ≤ (-q).toNat := by
        rw [u64_neg_toNat]
        have hmod : (2 ^ 64 - q.toNat) % 2 ^ 64 = 2 ^ 64 - q.toNat :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        omega
      have ht := testBit63_true_of_ge hneg_ge (UInt64.toNat_lt _)
      simp only [ht, Bool.or_true]
  have hge2 : 2 ^ 63 ≤ (q ||| (-q)).toNat :=
    two_pow63_le_of_testBit63 htb
  have hlt2 : (q ||| (-q)).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have e63 : ((63 : U64).toNat % 64) = 63 := rfl
  rw [e63, show ((1 : U64).toNat) = 1 from rfl, Nat.shiftRight_eq_div_pow]
  omega

theorem byte_eq_exact :
    ∀ a b : U8, byte_eq a b = .ok (if a == b then (1 : U8) else (0 : U8)) := by
  intro a b
  by_cases hab : a = b
  · subst hab
    rw [show (if a == a then (1 : U8) else (0 : U8)) = 1 by simp]
    unfold byte_eq u32Shr
    simp only [UInt8.xor_self]
    rfl
  · have hv0 : (a ^^^ b) ≠ 0 := by
      intro hv
      apply hab
      calc a = (a ^^^ b) ^^^ b := (xor_cancel_right_u8 a b).symm
        _ = b := by rw [hv]; exact UInt8.zero_xor
    have hvpos : 0 < (a ^^^ b).toNat := by
      rcases Nat.eq_zero_or_pos (a ^^^ b).toNat with hz | hpos
      · exfalso
        apply hv0
        apply UInt8.toNat_inj.mp
        exact hz
      · exact hpos
    have hvalt : (a ^^^ b).toNat < 256 := UInt8.toNat_lt _
    have hshr : ((u8ToU32 (a ^^^ b) - (1 : U32)) >>> (31 : U32)) = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_shiftRight]
      have hsub : (u8ToU32 (a ^^^ b) - (1 : U32)).toNat =
          (a ^^^ b).toNat - 1 := by
        have hle : (1 : U32) ≤ u8ToU32 (a ^^^ b) := by
          apply UInt32.le_iff_toNat_le.mpr
          rw [show ((1 : U32).toNat) = 1 from rfl,
            show (u8ToU32 (a ^^^ b)).toNat = (a ^^^ b).toNat from
              UInt8.toNat_toUInt32 _]
          omega
        rw [UInt32.toNat_sub_of_le _ _ hle,
          show ((1 : U32).toNat) = 1 from rfl,
          show (u8ToU32 (a ^^^ b)).toNat = (a ^^^ b).toNat from
            UInt8.toNat_toUInt32 _]
      rw [hsub]
      have e31 : ((31 : U32).toNat % 32) = 31 := rfl
      rw [e31, show ((0 : U32).toNat) = 0 from rfl,
        Nat.shiftRight_eq_div_pow]
      omega
    show Result.ok (u32ToU8 ((u8ToU32 (a ^^^ b) - (1 : U32)) >>> (31 : U32))) =
      .ok (if a == b then (1 : U8) else (0 : U8))
    rw [hshr]
    simp [hab]
    rfl

theorem u32_eq_exact :
    ∀ a b : U32, u32_eq a b = .ok (if a == b then (1 : U32) else (0 : U32)) := by
  intro a b
  by_cases hab : a = b
  · subst hab
    rw [show (if a == a then (1 : U32) else (0 : U32)) = 1 by simp]
    unfold u32_eq u32Shr
    simp only [UInt32.xor_self]
    rfl
  · have hv0 : (a ^^^ b) ≠ 0 := by
      intro hv
      apply hab
      calc a = (a ^^^ b) ^^^ b := (xor_cancel_right_u32 a b).symm
        _ = b := by rw [hv]; exact UInt32.zero_xor
    have htop := u32_topbit_or_neg (a ^^^ b) hv0
    show Result.ok ((((a ^^^ b) ||| (-(a ^^^ b))) >>> (31 : U32)) ^^^ (1 : U32)) =
      .ok (if a == b then (1 : U32) else (0 : U32))
    rw [htop, UInt32.xor_self]
    simp [hab]

theorem u64_eq_exact :
    ∀ a b : U64, u64_eq a b = .ok (if a == b then (1 : U64) else (0 : U64)) := by
  intro a b
  by_cases hab : a = b
  · subst hab
    rw [show (if a == a then (1 : U64) else (0 : U64)) = 1 by simp]
    unfold u64_eq u64Shr
    simp only [UInt64.xor_self]
    rfl
  · have hv0 : (a ^^^ b) ≠ 0 := by
      intro hv
      apply hab
      calc a = (a ^^^ b) ^^^ b := (xor_cancel_right_u64 a b).symm
        _ = b := by rw [hv]; exact UInt64.zero_xor
    have htop := u64_topbit_or_neg (a ^^^ b) hv0
    show Result.ok ((((a ^^^ b) ||| (-(a ^^^ b))) >>> (63 : U64)) ^^^ (1 : U64)) =
      .ok (if a == b then (1 : U64) else (0 : U64))
    rw [htop, UInt64.xor_self]
    simp [hab]

end CryptoVerified.SubtleProof
