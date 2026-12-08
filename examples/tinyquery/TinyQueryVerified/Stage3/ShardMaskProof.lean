import TinyQueryVerified.Stage3.ShardMaskCaptured
import TinyQueryVerified.Stage3.ShardMaskSpec
import LeadinTheory

namespace TinyQueryVerified.Stage3.ShardMaskProof

open LeadinTrusted
open TinyQueryVerified.Stage3.ShardMaskCaptured
open TinyQueryVerified.Stage3.ShardMaskSpec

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

private theorem mask_word_bit_bounds (b : I64) (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256) :
    ((i64ToU64 b) >>> (6 : U64)).toNat < 4 ∧
    ((i64ToU64 b) &&& (63 : U64)).toNat < 64 ∧
    ((i64ToU64 b) >>> (6 : U64)).toNat = b.toInt.toNat / 64 ∧
    ((i64ToU64 b) &&& (63 : U64)).toNat = b.toInt.toNat % 64 := by
  have hb64 := int64_toUInt64_toNat_of_nonneg b hlo
  have h6 : (6 : U64).toNat = 6 := rfl
  have h63 : (63 : U64).toNat = 63 := rfl
  have hiu : i64ToU64 b = b.toUInt64 := rfl
  have hshr : ((i64ToU64 b) >>> (6 : U64)).toNat = b.toInt.toNat / 64 := by
    rw [hiu, UInt64.toNat_shiftRight, h6, hb64, Nat.mod_eq_of_lt (by omega : 6 < 64),
      Nat.shiftRight_eq_div_pow]
  have hand_lt : ((i64ToU64 b) &&& (63 : U64)).toNat < 64 := by
    rw [hiu, UInt64.toNat_and, h63]
    have : b.toUInt64.toNat &&& 63 ≤ 63 := Nat.and_le_right
    omega
  have hand_eq : ((i64ToU64 b) &&& (63 : U64)).toNat = b.toInt.toNat % 64 := by
    rw [hiu, UInt64.toNat_and, h63, hb64]
    have h64 : (64 : Nat) = 2 ^ 6 := rfl
    rw [show 63 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨by omega, hand_lt, hshr, hand_eq⟩

private theorem mask_bit_lt_64_any (b : I64) :
    ((i64ToU64 b) &&& (63 : U64)).toNat < 64 := by
  have h63 : (63 : U64).toNat = 63 := rfl
  rw [UInt64.toNat_and, h63]
  have : (i64ToU64 b).toNat &&& 63 ≤ 63 := Nat.and_le_right
  omega

private theorem testBit_one_shift (s : U64) (j : Nat) (hs : s.toNat < 64) :
    Nat.testBit (((1 : U64) <<< s).toNat) j = decide (j = s.toNat) := by
  have h1 : (1 : U64).toNat = 1 := rfl
  rw [UInt64.toNat_shiftLeft, h1, Nat.mod_eq_of_lt hs]
  have hmod : (1 <<< s.toNat) % 2 ^ 64 = 1 <<< s.toNat := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hs)
  rw [hmod, Nat.testBit_shiftLeft]
  by_cases hjk : s.toNat ≤ j
  · simp only [hjk, decide_true, Bool.true_and]
    rcases hm : j - s.toNat with _ | m'
    · have : j = s.toNat := by omega
      simp [this, Nat.testBit_zero]
    · have hne : j ≠ s.toNat := by omega
      have hdiv : (1 : Nat) / 2 ^ (m' + 1) = 0 := by
        apply Nat.div_eq_of_lt
        have : 1 < 2 ^ (m' + 1) := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ m' + 1)
          omega
        omega
      simp only [hne, decide_false, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rfl
  · have hne : j ≠ s.toNat := by omega
    simp [hjk, hne]

private theorem bit_or_and_self_ne_zero (x : U64) (s : U64) (hs : s.toNat < 64) :
    ((x ||| ((1 : U64) <<< s)) &&& ((1 : U64) <<< s) != (0 : U64)) = true := by
  have htb : Nat.testBit (((x ||| ((1 : U64) <<< s)) &&& ((1 : U64) <<< s)).toNat) s.toNat = true := by
    rw [UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and, Nat.testBit_or,
      testBit_one_shift s s.toNat hs]
    simp
  have hnz : ((x ||| ((1 : U64) <<< s)) &&& ((1 : U64) <<< s)).toNat ≠ 0 := by
    intro hz
    rw [hz] at htb
    simp at htb
  rw [bne_iff_ne]
  intro heq
  have h0 : ((0 : U64)).toNat = 0 := rfl
  exact hnz (by rw [heq, h0])

private theorem bit_or_and_other_eq (x : U64) (s1 s2 : U64) (hs1 : s1.toNat < 64) (hs2 : s2.toNat < 64)
    (hne : s1.toNat ≠ s2.toNat) :
    (x ||| ((1 : U64) <<< s1)) &&& ((1 : U64) <<< s2) = x &&& ((1 : U64) <<< s2) := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_or]
  by_cases hj : j = s2.toNat
  · subst hj
    rw [testBit_one_shift s1 s2.toNat hs1]
    simp [Ne.symm hne]
  · rw [testBit_one_shift s2 j hs2]
    simp [hj]

private theorem bit_or_ne_zero (x : U64) (s : U64) (hs : s.toNat < 64) :
    x ||| ((1 : U64) <<< s) ≠ 0 := by
  intro hz
  have htb : Nat.testBit ((x ||| ((1 : U64) <<< s)).toNat) s.toNat = true := by
    rw [UInt64.toNat_or, Nat.testBit_or, testBit_one_shift s s.toNat hs]
    simp
  have h0 : ((0 : U64)).toNat = 0 := rfl
  rw [hz, h0] at htb
  simp at htb

private theorem testBit_pow_sub_one_false (s : U64) (hs : s.toNat < 64) :
    Nat.testBit ((((1 : U64) <<< s) - (1 : U64)).toNat) s.toNat = false := by
  have h1 : (1 : U64).toNat = 1 := rfl
  have hshl_nat : ((1 : U64) <<< s).toNat = 2 ^ s.toNat := by
    rw [UInt64.toNat_shiftLeft, h1, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hs)]
  have hsub_nat : (((1 : U64) <<< s) - (1 : U64)).toNat = 2 ^ s.toNat - 1 := by
    have hpow_ge : 1 ≤ 2 ^ s.toNat := Nat.pow_pos (by omega)
    have hpow_lt : 2 ^ s.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hs
    rw [UInt64.toNat_sub, hshl_nat, h1]
    omega
  rw [hsub_nat]
  have hpow_le : 2 ^ s.toNat - 1 < 2 ^ s.toNat := Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)
  exact Nat.testBit_lt_two_pow hpow_le

theorem shard_mask_set_nil_ub (b : I64) :
    shard_mask_set none b = .ub "nil pointer dereference" := by
  have h63 : (63 : U64).toNat = 63 := rfl
  have hband : ((i64ToU64 b).toNat &&& 63) < 64 := by
    rw [← h63, ← UInt64.toNat_and]; exact mask_bit_lt_64_any b
  unfold shard_mask_set u64Shl derefMut
  simp [Nat.not_le.mpr hband]
  rfl

theorem shard_mask_set_no_ub (mask : Vector U64 4) (b : I64)
    (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256) :
    ∃ m' : Vector U64 4, shard_mask_set (some mask) b = .ok (some m') := by
  obtain ⟨hw, hbit, _, _⟩ := mask_word_bit_bounds b hlo hhi
  have h6lt : ¬(64 ≤ (6 : U64).toNat) := by decide
  unfold shard_mask_set u64Shl derefMut u64Shr fixedGet fixedSet
  simp only [Nat.not_le.mpr hbit, h6lt, hw, ↓reduceIte, ↓reduceDIte,
    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  exact ⟨_, rfl⟩

theorem shard_mask_set_then_has (mask m' : Vector U64 4) (b : I64)
    (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256)
    (hset : shard_mask_set (some mask) b = .ok (some m')) :
    shard_mask_has m' b = .ok true := by
  obtain ⟨hw, hbit, _, _⟩ := mask_word_bit_bounds b hlo hhi
  have h6lt : ¬(64 ≤ (6 : U64).toNat) := by decide
  unfold shard_mask_set u64Shl derefMut u64Shr fixedGet fixedSet at hset
  simp only [Nat.not_le.mpr hbit, h6lt, hw,
    ↓reduceIte, ↓reduceDIte, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
    LeadinTheory.result_ok_inj, Option.some.injEq] at hset
  subst m'
  unfold shard_mask_has u64Shr u64Shl fixedGet
  simp only [Nat.not_le.mpr hbit, h6lt, ↓reduceIte, hw, ↓reduceDIte, LeadinTheory.result_bind_ok,
    LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj, Vector.getElem_set_self]
  exact bit_or_and_self_ne_zero _ _ hbit

theorem shard_mask_set_preserves_other (mask m' : Vector U64 4) (b b2 : I64)
    (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256)
    (hlo2 : 0 ≤ b2.toInt) (hhi2 : b2.toInt < 256)
    (hne : b ≠ b2)
    (hset : shard_mask_set (some mask) b = .ok (some m')) :
    shard_mask_has m' b2 = shard_mask_has mask b2 := by
  obtain ⟨hw1, hbit1, hw1_eq, hbit1_eq⟩ := mask_word_bit_bounds b hlo hhi
  obtain ⟨hw2, hbit2, hw2_eq, hbit2_eq⟩ := mask_word_bit_bounds b2 hlo2 hhi2
  have h6lt : ¬(64 ≤ (6 : U64).toNat) := by decide
  unfold shard_mask_set u64Shl derefMut u64Shr fixedGet fixedSet at hset
  simp only [Nat.not_le.mpr hbit1, h6lt, ↓reduceIte, hw1, ↓reduceDIte, LeadinTheory.result_bind_ok,
    LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj, Option.some.injEq] at hset
  subst m'
  unfold shard_mask_has u64Shr u64Shl fixedGet
  simp only [Nat.not_le.mpr hbit2, h6lt, ↓reduceIte, hw2, ↓reduceDIte, LeadinTheory.result_bind_ok]
  by_cases hweq : (i64ToU64 b >>> (6 : U64)).toNat = (i64ToU64 b2 >>> (6 : U64)).toNat
  · have hbit_ne : (i64ToU64 b &&& (63 : U64)).toNat ≠ (i64ToU64 b2 &&& (63 : U64)).toNat := by
      intro hbeq
      have hdiv : b.toInt.toNat / 64 = b2.toInt.toNat / 64 := by rw [← hw1_eq, ← hw2_eq, hweq]
      have hmod : b.toInt.toNat % 64 = b2.toInt.toNat % 64 := by rw [← hbit1_eq, ← hbit2_eq, hbeq]
      have hnat_eq : b.toInt.toNat = b2.toInt.toNat := by omega
      exact hne (Int64.toInt_inj.mp (by omega))
    simp only [hweq, Vector.getElem_set_self]
    rw [bit_or_and_other_eq _ _ _ hbit1 hbit2 hbit_ne]
  · rw [Vector.getElem_set_ne hw1 hw2 hweq]

private theorem vec4_get_eq {m : Vector U64 4} {i j : Nat} (hi : i < 4) (hj : j < 4) (heq : i = j) :
    m[i]'hi = m[j]'hj := by
  subst heq
  rfl

private theorem u64_or_eq_zero {a b : U64} (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  have h0 : (0 : U64).toNat = 0 := rfl
  have htb : ∀ j, Nat.testBit a.toNat j = false ∧ Nat.testBit b.toNat j = false := by
    intro j
    have := congrArg (fun z : U64 => Nat.testBit z.toNat j) h
    rw [UInt64.toNat_or, Nat.testBit_or, h0, Nat.zero_testBit] at this
    cases ha : a.toNat.testBit j <;> cases hb : b.toNat.testBit j <;> simp_all
  constructor <;> apply UInt64.toNat_inj.mp <;> apply Nat.eq_of_testBit_eq <;> intro j
  · rw [h0, Nat.zero_testBit]; exact (htb j).1
  · rw [h0, Nat.zero_testBit]; exact (htb j).2

theorem shard_mask_set_not_empty (mask m' : Vector U64 4) (b : I64)
    (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256)
    (hset : shard_mask_set (some mask) b = .ok (some m')) :
    shard_mask_empty m' = .ok false := by
  obtain ⟨hw, hbit, _, _⟩ := mask_word_bit_bounds b hlo hhi
  have h6lt : ¬(64 ≤ (6 : U64).toNat) := by decide
  unfold shard_mask_set u64Shl derefMut u64Shr fixedGet fixedSet at hset
  simp only [Nat.not_le.mpr hbit, h6lt, ↓reduceIte, hw, ↓reduceDIte, LeadinTheory.result_bind_ok,
    LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj, Option.some.injEq] at hset
  subst m'
  unfold shard_mask_empty fixedGetI64
  simp only [show ¬((0 : I64).toInt < 0) by decide, show ((0 : I64).toInt.toNat < 4) by decide,
    show ¬((1 : I64).toInt < 0) by decide, show ((1 : I64).toInt.toNat < 4) by decide,
    show ¬((2 : I64).toInt < 0) by decide, show ((2 : I64).toInt.toNat < 4) by decide,
    show ¬((3 : I64).toInt < 0) by decide, show ((3 : I64).toInt.toNat < 4) by decide,
    ↓reduceIte, ↓reduceDIte, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
    LeadinTheory.result_ok_inj]
  have hne := bit_or_ne_zero mask[(i64ToU64 b >>> 6).toNat] (i64ToU64 b &&& 63) hbit
  let w := (i64ToU64 b >>> (6 : U64)).toNat
  let m' := mask.set w (mask[w] ||| ((1 : U64) <<< (i64ToU64 b &&& (63 : U64)))) hw
  change ((((m'[0] ||| m'[1]) ||| m'[2]) ||| m'[3]) == 0) = false
  cases h : (((m'[0] ||| m'[1]) ||| m'[2]) ||| m'[3]) == 0
  · rfl
  · exfalso
    have hz : ((m'[0] ||| m'[1]) ||| m'[2]) ||| m'[3] = 0 := beq_iff_eq.mp h
    obtain ⟨hz012, hz3⟩ := u64_or_eq_zero hz
    obtain ⟨hz01, hz2⟩ := u64_or_eq_zero hz012
    obtain ⟨hz0, hz1⟩ := u64_or_eq_zero hz01
    have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    have hmw : m'[w] = 0 := by
      rcases hcases with hwn | hwn | hwn | hwn
      · exact (vec4_get_eq hw (by decide) hwn).trans hz0
      · exact (vec4_get_eq hw (by decide) hwn).trans hz1
      · exact (vec4_get_eq hw (by decide) hwn).trans hz2
      · exact (vec4_get_eq hw (by decide) hwn).trans hz3
    have hself : m'[w] = mask[w] ||| ((1 : U64) <<< (i64ToU64 b &&& (63 : U64))) :=
      Vector.getElem_set_self (hi := hw)
    exact hne (hself.symm.trans hmw)

private theorem u64ToI64_countOnes_toInt (x : U64) :
    (u64ToI64 (u64CountOnes x)).toInt = (u64CountOnes x).toNat := by
  have hle := LeadinTheory.u64CountOnes_le_64 x
  have hbv : (u64ToI64 (u64CountOnes x)).toBitVec = (u64CountOnes x).toBitVec := rfl
  have hnat : (u64CountOnes x).toNat = (u64CountOnes x).toBitVec.toNat :=
    (UInt64.toNat_toBitVec (u64CountOnes x)).symm
  have hint : (u64ToI64 (u64CountOnes x)).toInt = (u64ToI64 (u64CountOnes x)).toBitVec.toInt := rfl
  rw [hint, hbv, BitVec.toInt_eq_toNat_cond, ← hnat]
  have hsmall : 2 * (u64CountOnes x).toNat < 2 ^ 64 := by omega
  simp [hsmall]

private theorem int64_add_small_toInt {a b : I64} (ha0 : 0 ≤ a.toInt) (ha1 : a.toInt ≤ 256)
    (hb0 : 0 ≤ b.toInt) (hb1 : b.toInt ≤ 256) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hadd : a + b = Int64.ofInt (a.toInt + b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_add]
    have h1 : (Int64.ofInt (a.toInt + b.toInt)).toInt = (a.toInt + b.toInt).bmod (2 ^ 64) :=
      Int64.toInt_ofInt
    have h2 : (Int64.ofInt (a.toInt + b.toInt)).toInt = a.toInt + b.toInt :=
      Int64.toInt_ofInt_of_le (by omega) (by omega)
    omega
  rw [hadd, Int64.toInt_ofInt_of_le (by omega) (by omega)]

private theorem add_countOnes_toInt (a : I64) (ha0 : 0 ≤ a.toInt) (ha1 : a.toInt ≤ 192) (x : U64) :
    (a + u64ToI64 (u64CountOnes x)).toInt = a.toInt + (u64CountOnes x).toNat := by
  have hx := u64ToI64_countOnes_toInt x
  have hle := LeadinTheory.u64CountOnes_le_64 x
  have hadd := int64_add_small_toInt (a := a) (b := u64ToI64 (u64CountOnes x))
    ha0 (by omega) (by omega) (by omega)
  omega

private theorem shard_mask_rank_eval (mask : Vector U64 4) (b : I64)
    (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256) :
    let w := (i64ToU64 b >>> (6 : U64)).toNat
    let bit := i64ToU64 b &&& (63 : U64)
    let tail := (u64CountOnes (mask[w]'(mask_word_bit_bounds b hlo hhi).1 &&&
      (((1 : U64) <<< bit) - (1 : U64)))).toNat
    ∃ r : I64, shard_mask_rank mask b = .ok r ∧
      (w = 0 → r.toInt = tail) ∧
      (w = 1 → r.toInt = (u64CountOnes mask[0]).toNat + tail) ∧
      (w = 2 → r.toInt = (u64CountOnes mask[0]).toNat + (u64CountOnes mask[1]).toNat + tail) ∧
      (w = 3 → r.toInt = (u64CountOnes mask[0]).toNat + (u64CountOnes mask[1]).toNat +
        (u64CountOnes mask[2]).toNat + tail) := by
  obtain ⟨hw, hbit, _, _⟩ := mask_word_bit_bounds b hlo hhi
  have h6lt : ¬(64 ≤ (6 : U64).toNat) := by decide
  unfold shard_mask_rank u64Shr rangeLoopU64
  simp only [h6lt, ↓reduceIte, LeadinTheory.result_bind_ok]
  have h0n : (0 : U64).toNat = 0 := rfl
  have hle_tail := LeadinTheory.u64CountOnes_le_64
    (mask[(i64ToU64 b >>> (6 : U64)).toNat]'hw &&& (((1 : U64) <<< (i64ToU64 b &&& (63 : U64))) - (1 : U64)))
  have hle0 := LeadinTheory.u64CountOnes_le_64 (mask[0]'(by decide))
  have hle1 := LeadinTheory.u64CountOnes_le_64 (mask[1]'(by decide))
  have hle2 := LeadinTheory.u64CountOnes_le_64 (mask[2]'(by decide))
  have hc_tail := u64ToI64_countOnes_toInt
    (mask[(i64ToU64 b >>> (6 : U64)).toNat]'hw &&& (((1 : U64) <<< (i64ToU64 b &&& (63 : U64))) - (1 : U64)))
  have hc0 := u64ToI64_countOnes_toInt (mask[0]'(by decide))
  have hc1 := u64ToI64_countOnes_toInt (mask[1]'(by decide))
  have hc2 := u64ToI64_countOnes_toInt (mask[2]'(by decide))
  have h0i : (0 : I64).toInt = 0 := rfl
  have hr1 : ((0 : I64) + u64ToI64 (u64CountOnes (mask[0]'(by decide)))).toInt =
      (u64CountOnes (mask[0]'(by decide))).toNat := by
    have := add_countOnes_toInt (0 : I64) (by decide) (by decide) (mask[0]'(by decide))
    omega
  have hr2 : (((0 : I64) + u64ToI64 (u64CountOnes (mask[0]'(by decide)))) +
      u64ToI64 (u64CountOnes (mask[1]'(by decide)))).toInt =
      (u64CountOnes (mask[0]'(by decide))).toNat + (u64CountOnes (mask[1]'(by decide))).toNat := by
    have := add_countOnes_toInt ((0 : I64) + u64ToI64 (u64CountOnes (mask[0]'(by decide))))
      (by omega) (by omega) (mask[1]'(by decide))
    omega
  have hr3 : ((((0 : I64) + u64ToI64 (u64CountOnes (mask[0]'(by decide)))) +
      u64ToI64 (u64CountOnes (mask[1]'(by decide)))) +
      u64ToI64 (u64CountOnes (mask[2]'(by decide)))).toInt =
      (u64CountOnes (mask[0]'(by decide))).toNat + (u64CountOnes (mask[1]'(by decide))).toNat +
      (u64CountOnes (mask[2]'(by decide))).toNat := by
    have := add_countOnes_toInt (((0 : I64) + u64ToI64 (u64CountOnes (mask[0]'(by decide)))) +
      u64ToI64 (u64CountOnes (mask[1]'(by decide)))) (by omega) (by omega) (mask[2]'(by decide))
    omega
  have htail_val := fun (acc : I64) (ha0 : 0 ≤ acc.toInt) (ha1 : acc.toInt ≤ 192) =>
    add_countOnes_toInt acc ha0 ha1
      (mask[(i64ToU64 b >>> (6 : U64)).toNat]'hw &&& (((1 : U64) <<< (i64ToU64 b &&& (63 : U64))) - (1 : U64)))
  have hcases : (i64ToU64 b >>> (6 : U64)).toNat = 0 ∨
      (i64ToU64 b >>> (6 : U64)).toNat = 1 ∨
      (i64ToU64 b >>> (6 : U64)).toNat = 2 ∨
      (i64ToU64 b >>> (6 : U64)).toNat = 3 := by omega
  rcases hcases with hwn | hwn | hwn | hwn
  · -- w = 0
    have hcond : ¬((0 : Nat) < (i64ToU64 b >>> (6 : U64)).toNat) := by omega
    simp only [h0n, hcond, ↓reduceIte, LeadinTheory.result_bind_ok,
      LeadinTheory.fixedGet_of_lt mask (i64ToU64 b >>> 6) hw,
      u64Shl, Nat.not_le.mpr hbit]
    refine ⟨_, rfl, ?_, fun h => by omega, fun h => by omega, fun h => by omega⟩
    intro _
    have ht := htail_val (0 : I64) (by decide) (by decide)
    omega
  · -- w = 1
    have hcond : (0 : Nat) < (i64ToU64 b >>> (6 : U64)).toNat := by omega
    have hdiff : (i64ToU64 b >>> (6 : U64)).toNat - 0 = 1 := by omega
    simp only [h0n, hcond, ↓reduceIte, hdiff,
      rangeLoopNatU64, show UInt64.ofNat 0 = (0 : U64) from rfl,
      LeadinTheory.fixedGet_of_lt mask 0 (by decide),
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
      LeadinTheory.fixedGet_of_lt mask (i64ToU64 b >>> 6) hw,
      Nat.not_le.mpr hbit, u64Shl]
    refine ⟨_, rfl, fun h => by omega, ?_, fun h => by omega, fun h => by omega⟩
    intro _
    have ht := htail_val ((0 : I64) + u64ToI64 (u64CountOnes (mask[0]'(by decide)))) (by omega) (by omega)
    omega
  · -- w = 2
    have h1n : (1 : U64).toNat = 1 := rfl
    have hcond : (0 : Nat) < (i64ToU64 b >>> (6 : U64)).toNat := by omega
    have hdiff : (i64ToU64 b >>> (6 : U64)).toNat - 0 = 2 := by omega
    simp only [h0n, h1n, hcond, ↓reduceIte, hdiff,
      rangeLoopNatU64, show UInt64.ofNat 0 = (0 : U64) from rfl, show UInt64.ofNat 1 = (1 : U64) from rfl,
      LeadinTheory.fixedGet_of_lt mask 0 (by decide),
      LeadinTheory.fixedGet_of_lt mask 1 (by decide),
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
      LeadinTheory.fixedGet_of_lt mask (i64ToU64 b >>> 6) hw,
      Nat.not_le.mpr hbit, u64Shl]
    refine ⟨_, rfl, fun h => by omega, fun h => by omega, ?_, fun h => by omega⟩
    intro _
    have ht := htail_val (((0 : I64) + u64ToI64 (u64CountOnes (mask[0]'(by decide)))) +
      u64ToI64 (u64CountOnes (mask[1]'(by decide)))) (by omega) (by omega)
    omega
  · -- w = 3
    have h1n : (1 : U64).toNat = 1 := rfl
    have h2n : (2 : U64).toNat = 2 := rfl
    have hcond : (0 : Nat) < (i64ToU64 b >>> (6 : U64)).toNat := by omega
    have hdiff : (i64ToU64 b >>> (6 : U64)).toNat - 0 = 3 := by omega
    simp only [h0n, h1n, h2n, hcond, ↓reduceIte, hdiff,
      rangeLoopNatU64, show UInt64.ofNat 0 = (0 : U64) from rfl, show UInt64.ofNat 1 = (1 : U64) from rfl,
      show UInt64.ofNat 2 = (2 : U64) from rfl,
      LeadinTheory.fixedGet_of_lt mask 0 (by decide),
      LeadinTheory.fixedGet_of_lt mask 1 (by decide),
      LeadinTheory.fixedGet_of_lt mask 2 (by decide),
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
      LeadinTheory.fixedGet_of_lt mask (i64ToU64 b >>> 6) hw,
      Nat.not_le.mpr hbit, u64Shl]
    refine ⟨_, rfl, fun h => by omega, fun h => by omega, fun h => by omega, ?_⟩
    intro _
    have ht := htail_val ((((0 : I64) + u64ToI64 (u64CountOnes (mask[0]'(by decide)))) +
      u64ToI64 (u64CountOnes (mask[1]'(by decide)))) +
      u64ToI64 (u64CountOnes (mask[2]'(by decide)))) (by omega) (by omega)
    omega

theorem shard_mask_rank_no_ub (mask : Vector U64 4) (b : I64)
    (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256) :
    ∃ r : I64, shard_mask_rank mask b = .ok r := by
  obtain ⟨r, hr, _⟩ := shard_mask_rank_eval mask b hlo hhi
  exact ⟨r, hr⟩

theorem shard_mask_rank_bounds (mask : Vector U64 4) (b r : I64)
    (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256)
    (hr : shard_mask_rank mask b = .ok r) :
    0 ≤ r.toInt ∧ r.toInt ≤ (shardMaskPopcount mask : Int) := by
  obtain ⟨hw, hbit, _, _⟩ := mask_word_bit_bounds b hlo hhi
  obtain ⟨r', hr', h0, h1, h2, h3⟩ := shard_mask_rank_eval mask b hlo hhi
  have heq : r = r' := by rw [hr] at hr'; cases hr'; rfl
  subst heq
  unfold shardMaskPopcount
  have htail_le : (u64CountOnes (mask[(i64ToU64 b >>> 6).toNat] &&&
      (((1 : U64) <<< (i64ToU64 b &&& 63)) - 1))).toNat ≤
      (u64CountOnes mask[(i64ToU64 b >>> 6).toNat]).toNat := by
    unfold u64CountOnes
    rw [LeadinTheory.u64CountOnesAux_toNat _ 64 (by omega),
      LeadinTheory.u64CountOnesAux_toNat _ 64 (by omega), UInt64.toNat_and]
    exact LeadinTheory.natPopAux_and_le _ _ 64
  have hcases : (i64ToU64 b >>> (6 : U64)).toNat = 0 ∨
      (i64ToU64 b >>> (6 : U64)).toNat = 1 ∨
      (i64ToU64 b >>> (6 : U64)).toNat = 2 ∨
      (i64ToU64 b >>> (6 : U64)).toNat = 3 := by omega
  rcases hcases with hwn | hwn | hwn | hwn
  · have := h0 hwn; have hm := vec4_get_eq (m := mask) hw (by decide) hwn
    have hcnt := congrArg (fun z => (u64CountOnes z).toNat) hm; omega
  · have := h1 hwn; have hm := vec4_get_eq (m := mask) hw (by decide) hwn
    have hcnt := congrArg (fun z => (u64CountOnes z).toNat) hm; omega
  · have := h2 hwn; have hm := vec4_get_eq (m := mask) hw (by decide) hwn
    have hcnt := congrArg (fun z => (u64CountOnes z).toNat) hm; omega
  · have := h3 hwn; have hm := vec4_get_eq (m := mask) hw (by decide) hwn
    have hcnt := congrArg (fun z => (u64CountOnes z).toNat) hm; omega

theorem shard_mask_rank_lt_popcount_of_has (mask : Vector U64 4) (b r : I64)
    (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256)
    (hhas : shard_mask_has mask b = .ok true)
    (hr : shard_mask_rank mask b = .ok r) :
    0 ≤ r.toInt ∧ r.toInt < (shardMaskPopcount mask : Int) := by
  obtain ⟨hw, hbit, _, _⟩ := mask_word_bit_bounds b hlo hhi
  have h6lt : ¬(64 ≤ (6 : U64).toNat) := by decide
  obtain ⟨r', hr', h0, h1, h2, h3⟩ := shard_mask_rank_eval mask b hlo hhi
  have heq : r = r' := by rw [hr] at hr'; cases hr'; rfl
  subst heq
  unfold shard_mask_has u64Shr u64Shl fixedGet at hhas
  simp only [Nat.not_le.mpr hbit, h6lt, ↓reduceIte, hw, ↓reduceDIte, LeadinTheory.result_bind_ok,
    LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj] at hhas
  let w := (i64ToU64 b >>> (6 : U64)).toNat
  let bit := i64ToU64 b &&& (63 : U64)
  have hbit_set : Nat.testBit mask[w].toNat bit.toNat = true := by
    have hnz : (mask[w] &&& ((1 : U64) <<< bit)) ≠ 0 := by
      intro hz
      have hhas' : ((mask[w] &&& ((1 : U64) <<< bit)) != 0) = true := hhas
      rw [hz] at hhas'
      cases hhas'
    by_cases htb : Nat.testBit mask[w].toNat bit.toNat = true
    · exact htb
    · exfalso
      have hbf : Nat.testBit mask[w].toNat bit.toNat = false := Bool.eq_false_iff.mpr htb
      have hz : (mask[w] &&& ((1 : U64) <<< bit)) = 0 := by
        apply UInt64.toNat_inj.mp
        apply Nat.eq_of_testBit_eq
        intro j
        have h0n : (0 : U64).toNat = 0 := rfl
        rw [h0n, Nat.zero_testBit, UInt64.toNat_and, Nat.testBit_and,
          testBit_one_shift bit j hbit]
        by_cases hj : j = bit.toNat
        · subst hj; simp [hbf]
        · simp [hj]
      exact hnz hz
  have hbit_clr : Nat.testBit (((1 : U64) <<< bit) - (1 : U64)).toNat bit.toNat = false :=
    testBit_pow_sub_one_false bit hbit
  have htail_lt : (u64CountOnes (mask[w] &&& (((1 : U64) <<< bit) - 1))).toNat <
      (u64CountOnes mask[w]).toNat :=
    LeadinTheory.u64CountOnes_and_lt hbit hbit_set hbit_clr
  dsimp only [w, bit] at htail_lt
  unfold shardMaskPopcount
  have hcases : (i64ToU64 b >>> (6 : U64)).toNat = 0 ∨
      (i64ToU64 b >>> (6 : U64)).toNat = 1 ∨
      (i64ToU64 b >>> (6 : U64)).toNat = 2 ∨
      (i64ToU64 b >>> (6 : U64)).toNat = 3 := by omega
  rcases hcases with hwn | hwn | hwn | hwn
  · have := h0 hwn; have hm := vec4_get_eq (m := mask) hw (by decide) hwn
    have hcnt := congrArg (fun z => (u64CountOnes z).toNat) hm; omega
  · have := h1 hwn; have hm := vec4_get_eq (m := mask) hw (by decide) hwn
    have hcnt := congrArg (fun z => (u64CountOnes z).toNat) hm; omega
  · have := h2 hwn; have hm := vec4_get_eq (m := mask) hw (by decide) hwn
    have hcnt := congrArg (fun z => (u64CountOnes z).toNat) hm; omega
  · have := h3 hwn; have hm := vec4_get_eq (m := mask) hw (by decide) hwn
    have hcnt := congrArg (fun z => (u64CountOnes z).toNat) hm; omega

end TinyQueryVerified.Stage3.ShardMaskProof