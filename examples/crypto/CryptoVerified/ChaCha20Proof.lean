import CryptoVerified.ChaCha20Captured
import CryptoVerified.ChaCha20Spec

namespace CryptoVerified.ChaCha20Proof

open LeadinTrusted
open CryptoVerified.ChaCha20Captured
open CryptoVerified.ChaCha20Spec

private theorem thirtyTwo_sub_toNat (k : U32) (hk : k.toNat < 32) :
    ((32 : U32) - k).toNat = 32 - k.toNat := by
  have h32 : ((32 : U32).toNat) = 32 := rfl
  have hle : k ≤ (32 : U32) :=
    UInt32.le_iff_toNat_le.mpr (by rw [h32]; omega)
  rw [UInt32.toNat_sub_of_le _ _ hle, h32]

private theorem testBit_rotL (x k : U32) (hk : k.toNat < 32) (hk0 : 0 < k.toNat)
    (j : Nat) (hj : j < 32) :
    Nat.testBit ((x <<< k) ||| (x >>> ((32 : U32) - k))).toNat j =
      ((decide (j ≥ k.toNat) && Nat.testBit x.toNat (j - k.toNat)) ||
        Nat.testBit x.toNat (32 - k.toNat + j)) := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, thirtyTwo_sub_toNat k hk, Nat.mod_eq_of_lt hk]
  have hmod : (32 - k.toNat) % 32 = 32 - k.toNat :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  simp [hj]

private theorem testBit_rotR (x k : U32) (hk : k.toNat < 32) (hk0 : 0 < k.toNat)
    (j : Nat) (hj : j < 32) :
    Nat.testBit ((x >>> k) ||| (x <<< ((32 : U32) - k))).toNat j =
      (Nat.testBit x.toNat (k.toNat + j) ||
        (decide (j ≥ 32 - k.toNat) &&
          Nat.testBit x.toNat (j - (32 - k.toNat)))) := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, thirtyTwo_sub_toNat k hk, Nat.mod_eq_of_lt hk]
  have hmod : (32 - k.toNat) % 32 = 32 - k.toNat :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  simp [hj]

private theorem testBit_false_of_ge32 {n : Nat} (hn : n < 2 ^ 32) {j : Nat}
    (hj : 32 ≤ j) : n.testBit j = false :=
  Nat.testBit_lt_two_pow (by
    have hpow := Nat.pow_le_pow_right (show 0 < 2 by omega) hj
    omega)

private theorem rotR_rotL_expr (x k : U32) (hk : k.toNat < 32)
    (hk0 : 0 < k.toNat) :
    (((x <<< k) ||| (x >>> ((32 : U32) - k))) >>> k) |||
        (((x <<< k) ||| (x >>> ((32 : U32) - k))) <<< ((32 : U32) - k)) = x := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  have hx : x.toNat < 2 ^ 32 := UInt32.toNat_lt x
  have hy : ((x <<< k) ||| (x >>> ((32 : U32) - k))).toNat < 2 ^ 32 :=
    UInt32.toNat_lt _
  by_cases hj : j < 32
  · rw [testBit_rotR _ k hk hk0 j hj]
    by_cases hjd : j < 32 - k.toNat
    · have hidx1 : k.toNat + j < 32 := by omega
      have hy1 :
          Nat.testBit ((x <<< k) ||| (x >>> ((32 : U32) - k))).toNat
              (k.toNat + j) =
            Nat.testBit x.toNat j := by
        rw [testBit_rotL x k hk hk0 (k.toNat + j) hidx1]
        have e1 : k.toNat + j - k.toNat = j := by omega
        have e2 : 32 - k.toNat + (k.toNat + j) = 32 + j := by omega
        rw [e1, e2]
        have hfar : Nat.testBit x.toNat (32 + j) = false :=
          testBit_false_of_ge32 hx (by omega)
        simp [hfar]
      rw [hy1]
      simp [show ¬ (j ≥ 32 - k.toNat) by omega]
    · have hidx2 : j - (32 - k.toNat) < 32 := by omega
      have hy2 :
          Nat.testBit ((x <<< k) ||| (x >>> ((32 : U32) - k))).toNat
              (j - (32 - k.toNat)) =
            Nat.testBit x.toNat j := by
        rw [testBit_rotL x k hk hk0 (j - (32 - k.toNat)) hidx2]
        have e : 32 - k.toNat + (j - (32 - k.toNat)) = j := by omega
        rw [e]
        simp [show ¬ (j - (32 - k.toNat) ≥ k.toNat) by omega]
      have hy1 :
          Nat.testBit ((x <<< k) ||| (x >>> ((32 : U32) - k))).toNat
              (k.toNat + j) = false :=
        testBit_false_of_ge32 hy (by omega)
      rw [hy1, hy2]
      simp [show (j ≥ 32 - k.toNat) by omega]
  · have hj32 : 32 ≤ j := by omega
    have h1 :
        Nat.testBit
            ((((x <<< k) ||| (x >>> ((32 : U32) - k))) >>> k) |||
              (((x <<< k) ||| (x >>> ((32 : U32) - k))) <<<
                ((32 : U32) - k))).toNat j = false :=
      testBit_false_of_ge32 (UInt32.toNat_lt _) hj32
    have h2 : Nat.testBit x.toNat j = false :=
      testBit_false_of_ge32 hx hj32
    rw [h1, h2]

private theorem rotL_rotR_expr (x k : U32) (hk : k.toNat < 32)
    (hk0 : 0 < k.toNat) :
    (((x >>> k) ||| (x <<< ((32 : U32) - k))) <<< k) |||
        (((x >>> k) ||| (x <<< ((32 : U32) - k))) >>> ((32 : U32) - k)) = x := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  have hx : x.toNat < 2 ^ 32 := UInt32.toNat_lt x
  have hy : ((x >>> k) ||| (x <<< ((32 : U32) - k))).toNat < 2 ^ 32 :=
    UInt32.toNat_lt _
  by_cases hj : j < 32
  · rw [testBit_rotL _ k hk hk0 j hj]
    by_cases hjk : j < k.toNat
    · have hidx : 32 - k.toNat + j < 32 := by omega
      have hy2 :
          Nat.testBit ((x >>> k) ||| (x <<< ((32 : U32) - k))).toNat
              (32 - k.toNat + j) =
            Nat.testBit x.toNat j := by
        rw [testBit_rotR x k hk hk0 (32 - k.toNat + j) hidx]
        have e1 : k.toNat + (32 - k.toNat + j) = 32 + j := by omega
        have e2 : 32 - k.toNat + j - (32 - k.toNat) = j := by omega
        rw [e1, e2]
        have hfar : Nat.testBit x.toNat (32 + j) = false :=
          testBit_false_of_ge32 hx (by omega)
        simp [hfar, show (32 - k.toNat + j ≥ 32 - k.toNat) by omega]
      rw [hy2]
      simp [show ¬ (j ≥ k.toNat) by omega]
    · have hidx : j - k.toNat < 32 := by omega
      have hy1 :
          Nat.testBit ((x >>> k) ||| (x <<< ((32 : U32) - k))).toNat
              (j - k.toNat) =
            Nat.testBit x.toNat j := by
        rw [testBit_rotR x k hk hk0 (j - k.toNat) hidx]
        have e1 : k.toNat + (j - k.toNat) = j := by omega
        rw [e1]
        simp [show ¬ (j - k.toNat ≥ 32 - k.toNat) by omega]
      have hy2 :
          Nat.testBit ((x >>> k) ||| (x <<< ((32 : U32) - k))).toNat
              (32 - k.toNat + j) = false :=
        testBit_false_of_ge32 hy (by omega)
      rw [hy1, hy2]
      simp [show (j ≥ k.toNat) by omega]
  · have hj32 : 32 ≤ j := by omega
    have h1 :
        Nat.testBit
            ((((x >>> k) ||| (x <<< ((32 : U32) - k))) <<< k) |||
              (((x >>> k) ||| (x <<< ((32 : U32) - k))) >>>
                ((32 : U32) - k))).toNat j = false :=
      testBit_false_of_ge32 (UInt32.toNat_lt _) hj32
    have h2 : Nat.testBit x.toNat j = false :=
      testBit_false_of_ge32 hx hj32
    rw [h1, h2]

private theorem xor_cancel_right_u32 (a b : U32) : (a ^^^ b) ^^^ b = a := by
  rw [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero]

private theorem rotR7_rotL7 (x : U32) :
    u32RotR (u32RotateLeft x (7 : I64)) (7 : U32) = x :=
  rotR_rotL_expr x (7 : U32) (by decide) (by decide)

private theorem rotR8_rotL8 (x : U32) :
    u32RotR (u32RotateLeft x (8 : I64)) (8 : U32) = x :=
  rotR_rotL_expr x (8 : U32) (by decide) (by decide)

private theorem rotR12_rotL12 (x : U32) :
    u32RotR (u32RotateLeft x (12 : I64)) (12 : U32) = x :=
  rotR_rotL_expr x (12 : U32) (by decide) (by decide)

private theorem rotR16_rotL16 (x : U32) :
    u32RotR (u32RotateLeft x (16 : I64)) (16 : U32) = x :=
  rotR_rotL_expr x (16 : U32) (by decide) (by decide)

private theorem rotL7_rotR7 (x : U32) :
    u32RotateLeft (u32RotR x (7 : U32)) (7 : I64) = x :=
  rotL_rotR_expr x (7 : U32) (by decide) (by decide)

private theorem rotL8_rotR8 (x : U32) :
    u32RotateLeft (u32RotR x (8 : U32)) (8 : I64) = x :=
  rotL_rotR_expr x (8 : U32) (by decide) (by decide)

private theorem rotL12_rotR12 (x : U32) :
    u32RotateLeft (u32RotR x (12 : U32)) (12 : I64) = x :=
  rotL_rotR_expr x (12 : U32) (by decide) (by decide)

private theorem rotL16_rotR16 (x : U32) :
    u32RotateLeft (u32RotR x (16 : U32)) (16 : I64) = x :=
  rotL_rotR_expr x (16 : U32) (by decide) (by decide)

private theorem result_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    ((Result.ok x : Result α) >>= f) = f x :=
  rfl

private theorem result_pure {α : Type} (x : α) :
    (pure x : Result α) = .ok x :=
  rfl

theorem quarter_round_no_ub :
    ∀ a b c d : U32, ∃ r, quarter_round a b c d = .ok r := by
  intro a b c d
  unfold quarter_round
  simp only []
  exact ⟨_, rfl⟩

theorem quarter_round_left_inv :
    ∀ a b c d : U32,
      (do
        let p ← quarter_round a b c d
        pure (quarterRoundInv p.1 p.2.1 p.2.2.1 p.2.2.2)) =
        .ok (a, b, c, d) := by
  intro a b c d
  unfold quarter_round
  simp only []
  simp only [result_pure, result_bind_ok]
  unfold quarterRoundInv
  simp only []
  simp [xor_cancel_right_u32, UInt32.add_sub_cancel, rotR7_rotL7, rotR8_rotL8,
    rotR12_rotL12, rotR16_rotL16]

theorem quarter_round_right_inv :
    ∀ a b c d : U32,
      let p := quarterRoundInv a b c d
      quarter_round p.1 p.2.1 p.2.2.1 p.2.2.2 = .ok (a, b, c, d) := by
  intro a b c d
  simp only []
  unfold quarterRoundInv
  simp only []
  unfold quarter_round
  simp only []
  simp [result_pure, xor_cancel_right_u32, UInt32.sub_add_cancel,
    rotL7_rotR7, rotL8_rotR8, rotL12_rotR12, rotL16_rotR16]

theorem quarter_round_rfc8439_vector :
    quarter_round (0x11111111 : U32) (0x01020304 : U32) (0x9b8d6f43 : U32)
        (0x01234567 : U32) =
      .ok ((0xea2a92f4 : U32), (0xcb1cf8ce : U32), (0x4581472e : U32),
        (0x5881c4bb : U32)) :=
  rfl

end CryptoVerified.ChaCha20Proof
