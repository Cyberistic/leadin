import TinyQueryVerified.Stage1.TinyBoundMaskCaptured
import TinyQueryVerified.Stage1.TinyBoundMaskSpec
import LeadinTheory

namespace TinyQueryVerified.Stage1.TinyBoundMaskProof

open LeadinTrusted
open TinyQueryVerified.Stage1.TinyBoundMaskCaptured
open TinyQueryVerified.Stage1.TinyBoundMaskSpec

private theorem int64_toUInt64_toNat_of_nonneg (b : I64) (hlo : 0 ≤ b.toInt) :
    b.toUInt64.toNat = b.toInt.toNat := by
  have hbv : b.toUInt64.toBitVec = b.toBitVec := rfl
  have h1 : b.toUInt64.toNat = b.toBitVec.toNat := by
    rw [← UInt64.toNat_toBitVec, hbv]
  have h2 : b.toInt = b.toBitVec.toInt := rfl
  rw [h1, h2, BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * b.toBitVec.toNat < 2 ^ 64 := by
    by_cases h : 2 * b.toBitVec.toNat < 2 ^ 64
    · exact h
    · exfalso
      have hge : b.toBitVec.toInt < 0 := by
        rw [BitVec.toInt_eq_toNat_cond]
        simp only [h, ↓reduceIte]
        have := b.toBitVec.isLt
        omega
      rw [← h2] at hge
      omega
  simp [hlt]

private theorem mask_bounds_aux (b : I64) (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256) :
    b.toUInt64.toNat >>> 6 < 4 ∧ ¬(64 ≤ b.toUInt64.toNat &&& 63) := by
  have hb64 := int64_toUInt64_toNat_of_nonneg b hlo
  have hshr : b.toUInt64.toNat >>> 6 < 4 := by
    rw [hb64, Nat.shiftRight_eq_div_pow]
    omega
  have hand : ¬(64 ≤ b.toUInt64.toNat &&& 63) := by
    have : b.toUInt64.toNat &&& 63 ≤ 63 := Nat.and_le_right
    omega
  exact ⟨hshr, hand⟩

theorem shard_mask_empty_no_ub (m : Vector U64 4) :
    ∃ b : OdinBool, shard_mask_empty m = .ok b := by
  unfold shard_mask_empty fixedGetI64
  simp [Result.ok.injEq]

theorem shard_mask_empty_iff (m : Vector U64 4) :
    shard_mask_empty m = .ok (expectedMaskEmpty m) := by
  unfold shard_mask_empty fixedGetI64 expectedMaskEmpty
  rfl

theorem shard_mask_empty_zero :
    shard_mask_empty emptyMask = .ok true := by
  rw [shard_mask_empty_iff]
  rfl

theorem shard_mask_has_in_bounds (mask : Vector U64 4) (b : I64)
    (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256) :
    ∃ res : OdinBool, shard_mask_has mask b = .ok res := by
  obtain ⟨hshr_nat, hbit_ge⟩ := mask_bounds_aux b hlo hhi
  unfold shard_mask_has u64Shr u64Shl fixedGet i64ToU64
  simp [hshr_nat, hbit_ge]

theorem shard_mask_has_empty_false (b : I64)
    (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256) :
    shard_mask_has emptyMask b = .ok false := by
  obtain ⟨hshr_nat, hbit_ge⟩ := mask_bounds_aux b hlo hhi
  unfold shard_mask_has u64Shr u64Shl fixedGet i64ToU64 emptyMask
  simp [hshr_nat, hbit_ge]

end TinyQueryVerified.Stage1.TinyBoundMaskProof
