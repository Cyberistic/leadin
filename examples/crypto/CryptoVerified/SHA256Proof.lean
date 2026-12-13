import CryptoVerified.SHA256Captured
import CryptoVerified.SHA256Spec

namespace CryptoVerified.SHA256Proof

open LeadinTrusted
open CryptoVerified.SHA256Captured
open CryptoVerified.SHA256Spec

private theorem thirtyTwo_sub_toNat (n : U32) (hn : n.toNat < 32) :
    ((32 : U32) - n).toNat = 32 - n.toNat := by
  have h32 : ((32 : U32).toNat) = 32 := rfl
  have hle : n ≤ (32 : U32) := UInt32.le_iff_toNat_le.mpr (by rw [h32]; omega)
  rw [UInt32.toNat_sub_of_le _ _ hle, h32]

private theorem u32RotateLeft_eq_rotr32 (x : U32) (k : I64) (n : U32)
    (hk0 : 0 < k.toInt) (hk32 : k.toInt < 32)
    (hsum : k.toInt.toNat + n.toNat = 32) :
    u32RotateLeft x k = rotr32 x n := by
  have hkt : k.toInt.emod 32 = k.toInt := Int.emod_eq_of_lt (by omega) hk32
  have hs_nat : (UInt32.ofNat (Int.emod k.toInt 32).toNat).toNat = k.toInt.toNat := by
    change (UInt32.ofNat (k.toInt.emod 32).toNat).toNat = _
    rw [hkt, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hs_ne : UInt32.ofNat (Int.emod k.toInt 32).toNat ≠ (0 : U32) := by
    intro hzero
    have h0 := congrArg UInt32.toNat hzero
    rw [hs_nat] at h0
    have h0' : (0 : U32).toNat = 0 := rfl
    omega
  have hn_lt : n.toNat < 32 := by omega
  have hn_ne : n ≠ (0 : U32) := by
    intro hzero
    have h0 := congrArg UInt32.toNat hzero
    have h0' : (0 : U32).toNat = 0 := rfl
    omega
  unfold u32RotateLeft rotr32
  simp only [hs_ne, hn_ne, beq_iff_eq, ↓reduceIte]
  rw [show (32 : U32) - UInt32.ofNat (Int.emod k.toInt 32).toNat = n by
    apply UInt32.toNat_inj.mp
    rw [thirtyTwo_sub_toNat _ (by omega), hs_nat]
    omega]
  rw [show (32 : U32) - n = UInt32.ofNat (Int.emod k.toInt 32).toNat by
    apply UInt32.toNat_inj.mp
    rw [thirtyTwo_sub_toNat _ hn_lt, hs_nat]
    omega]
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [UInt32.toNat_or, UInt32.toNat_or, Nat.testBit_or, Nat.testBit_or]
  exact Bool.or_comm _ _

theorem sha256_ch_bit_spec (x y z : U32) (j : Nat) (hj : j < 32) :
    ∃ r : U32, SHA256_CH x y z = .ok r ∧ r = specCh x y z ∧
      Nat.testBit r.toNat j = (if Nat.testBit x.toNat j then Nat.testBit y.toNat j else Nat.testBit z.toNat j) := by
  refine ⟨specCh x y z, rfl, rfl, ?_⟩
  unfold specCh
  have hx : x.toNat < 2 ^ 32 := UInt32.toNat_lt x
  have hcomp : Nat.testBit (~~~x).toNat j = !(Nat.testBit x.toNat j) := by
    change Nat.testBit (~~~x.toBitVec).toNat j = _
    rw [BitVec.toNat_not]
    rw [show 2 ^ 32 - 1 - x.toBitVec.toNat = 2 ^ 32 - (x.toNat + 1) by
      change 2 ^ 32 - 1 - x.toNat = _; omega]
    rw [Nat.testBit_two_pow_sub_succ hx j]
    simp [hj]
  rw [UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_and,
    Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, hcomp]
  cases Nat.testBit x.toNat j <;> cases Nat.testBit y.toNat j <;> cases Nat.testBit z.toNat j <;> rfl

theorem sha256_maj_bit_spec (x y z : U32) (j : Nat) (hj : j < 32) :
    ∃ r : U32, SHA256_MAJ x y z = .ok r ∧ r = specMaj x y z ∧
      Nat.testBit r.toNat j =
        ((Nat.testBit x.toNat j && Nat.testBit y.toNat j) ||
         (Nat.testBit x.toNat j && Nat.testBit z.toNat j) ||
         (Nat.testBit y.toNat j && Nat.testBit z.toNat j)) := by
  refine ⟨specMaj x y z, rfl, rfl, ?_⟩
  unfold specMaj
  have _ := hj
  rw [UInt32.toNat_xor, UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_and,
    Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
  cases Nat.testBit x.toNat j <;> cases Nat.testBit y.toNat j <;> cases Nat.testBit z.toNat j <;> rfl

theorem sha256_f1_eq_fips_sigma0 (x : U32) :
    SHA256_F1 x = .ok (specSigma0 x) := by
  unfold SHA256_F1 specSigma0
  rw [u32RotateLeft_eq_rotr32 x 30 2 (by decide) (by decide) (by decide),
    u32RotateLeft_eq_rotr32 x 19 13 (by decide) (by decide) (by decide),
    u32RotateLeft_eq_rotr32 x 10 22 (by decide) (by decide) (by decide)]
  rfl

theorem sha256_f2_eq_fips_sigma1 (x : U32) :
    SHA256_F2 x = .ok (specSigma1 x) := by
  unfold SHA256_F2 specSigma1
  rw [u32RotateLeft_eq_rotr32 x 26 6 (by decide) (by decide) (by decide),
    u32RotateLeft_eq_rotr32 x 21 11 (by decide) (by decide) (by decide),
    u32RotateLeft_eq_rotr32 x 7 25 (by decide) (by decide) (by decide)]
  rfl

theorem sha256_f3_eq_fips_small_sigma0 (x : U32) :
    SHA256_F3 x = .ok (specSmallSigma0 x) := by
  unfold SHA256_F3 specSmallSigma0 u32Shr
  have hs : ¬ ((3 : U32).toNat ≥ 32) := by decide
  simp only [hs, ↓reduceIte, bind, pure]
  rw [u32RotateLeft_eq_rotr32 x 25 7 (by decide) (by decide) (by decide),
    u32RotateLeft_eq_rotr32 x 14 18 (by decide) (by decide) (by decide)]

theorem sha256_f4_eq_fips_small_sigma1 (x : U32) :
    SHA256_F4 x = .ok (specSmallSigma1 x) := by
  unfold SHA256_F4 specSmallSigma1 u32Shr
  have hs : ¬ ((10 : U32).toNat ≥ 32) := by decide
  simp only [hs, ↓reduceIte, bind, pure]
  rw [u32RotateLeft_eq_rotr32 x 15 17 (by decide) (by decide) (by decide),
    u32RotateLeft_eq_rotr32 x 13 19 (by decide) (by decide) (by decide)]

theorem sha256_transf_short_noop (fuel : Nat) (hfuel : 1 ≤ fuel)
    (ctx : Context_256) (hhw : ctx.is_hw_accelerated = false)
    (data : OdinSlice U8) (hlen : data.size < 64) :
    sha2_transf fuel (some ctx) data = .ok (some ctx) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  unfold sha2_transf derefMut
  simp only [hhw, Bool.false_eq_true, ↓reduceIte, bind, pure]
  unfold whileLoop sliceLen
  have hsmax : ¬ ((data.size : Int) > i64MaxInt) := by
    have : i64MaxInt = 2 ^ 63 - 1 := rfl
    omega
  have hlt : ¬ (Int64.ofInt (data.size : Int) ≥ (64 : I64)) := by
    intro hge
    have hle := Int64.le_iff_toInt_le.mp hge
    have h1 : Int64.toInt (Int64.ofInt (data.size : Int)) = (data.size : Int) := by
      rw [Int64.toInt_ofInt, show Int64.size = 2 ^ 64 from rfl]
      rw [Int.bmod_eq_of_le] <;> omega
    have h2 : Int64.toInt (64 : I64) = 64 := rfl
    omega
  simp only [hsmax, ↓reduceIte, hlt, ↓reduceIte, decide_false]
  rfl

set_option maxRecDepth 4096 in
theorem sha256_transf_fips_empty :
    ∃ ctx' : Context_256,
      sha2_transf 2 (some sha256InitCtx) fipsEmptyBlock = .ok (some ctx') ∧
      ctx'.h = fipsEmptyHash :=
  ⟨{ sha256InitCtx with h := fipsEmptyHash }, by decide, rfl⟩

set_option maxRecDepth 4096 in
theorem sha256_transf_fips_abc :
    ∃ ctx' : Context_256,
      sha2_transf 2 (some sha256InitCtx) fipsAbcBlock = .ok (some ctx') ∧
      ctx'.h = fipsAbcHash :=
  ⟨{ sha256InitCtx with h := fipsAbcHash }, by decide, rfl⟩

private def fipsTwoMidCtx : Context_256 := {
  sha256InitCtx with
  h := #v[2246464982, 1098520469, 862140266, 1649204828, 1994429833, 3401971729, 3427480257, 4061025082]
}

set_option maxRecDepth 4096 in
private theorem fips_two_block_step1 :
    sha2_transf 2 (some sha256InitCtx) fipsTwoBlock0 = .ok (some fipsTwoMidCtx) := by
  decide

set_option maxRecDepth 4096 in
private theorem fips_two_block_step2 :
    sha2_transf 2 (some fipsTwoMidCtx) fipsTwoBlock1 =
      .ok (some { sha256InitCtx with h := fipsTwoBlockHash }) := by
  decide

theorem sha256_transf_fips_two_block :
    ∃ ctx1 ctx2 : Context_256,
      sha2_transf 2 (some sha256InitCtx) fipsTwoBlock0 = .ok (some ctx1) ∧
      sha2_transf 2 (some ctx1) fipsTwoBlock1 = .ok (some ctx2) ∧
      ctx2.h = fipsTwoBlockHash :=
  ⟨fipsTwoMidCtx, { sha256InitCtx with h := fipsTwoBlockHash },
    fips_two_block_step1, fips_two_block_step2, rfl⟩

end CryptoVerified.SHA256Proof
