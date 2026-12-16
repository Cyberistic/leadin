import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21WcojOrderCaptured
import TinyQueryVerified.Stage21WcojOrderSpec
import LeadinTheory

open LeadinTrusted
open TinyQueryVerified.Stage21WcojOrderCaptured
open TinyQueryVerified.Stage21WcojOrderSpec

namespace TinyQueryVerified.Stage21WcojOrderProof

/-! ## Section 1: Elementary `I64`, `U64`, popcount, and CTZ lemmas -/

private theorem i64_toInt_bounds (x : I64) : i64MinInt ≤ x.toInt ∧ x.toInt ≤ i64MaxInt := by
  have hlo : -(2 ^ (64 - 1) : Int) ≤ x.toBitVec.toInt := BitVec.le_toInt x.toBitVec
  have hhi : x.toBitVec.toInt < (2 ^ (64 - 1) : Int) := @BitVec.toInt_lt 64 x.toBitVec
  change -(2 ^ (64 - 1) : Int) ≤ x.toInt at hlo
  change x.toInt < (2 ^ (64 - 1) : Int) at hhi
  simp only [i64MinInt, i64MaxInt]
  omega

private theorem i64_ofInt_toInt_eq {z : Int} (hlo : i64MinInt ≤ z) (hhi : z ≤ i64MaxInt) :
    (Int64.ofInt z).toInt = z := by
  simp only [i64MinInt, i64MaxInt] at hlo hhi
  change (BitVec.ofInt 64 z).toInt = z
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  have hmod : z % ((2 ^ 64 : Nat) : Int) = if 0 ≤ z then z else z + 2 ^ 64 := by
    have hpow : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := rfl
    rw [hpow]
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte]
      exact Int.emod_eq_of_lt hz (by omega)
    · simp only [hz, ↓reduceIte]
      have h1 : (z + 2 ^ 64) % (2 ^ 64 : Int) = z % (2 ^ 64 : Int) := Int.add_emod_right z (2 ^ 64)
      rw [← h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte]; split <;> omega
  · simp only [hz, ↓reduceIte]; split <;> omega

private theorem i64_eq_of_toInt_eq {a b : I64} (h : a.toInt = b.toInt) : a = b :=
  Int64.toInt_inj.mp h

private theorem i64_toU64_toNat_nonneg {x : I64} (hx : 0 ≤ x.toInt) :
    (i64ToU64 x).toNat = x.toInt.toNat := by
  have hbv : x.toUInt64.toBitVec = x.toBitVec := rfl
  have h1 : (i64ToU64 x).toNat = x.toBitVec.toNat := by
    change x.toUInt64.toNat = x.toBitVec.toNat
    rw [← UInt64.toNat_toBitVec, hbv]
  have h2 : x.toInt = x.toBitVec.toInt := rfl
  rw [h1, h2, BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * x.toBitVec.toNat < 2 ^ 64 := by
    by_cases h : 2 * x.toBitVec.toNat < 2 ^ 64
    · exact h
    · exfalso
      have hge : x.toBitVec.toInt < 0 := by
        rw [BitVec.toInt_eq_toNat_cond]
        simp only [h, ↓reduceIte]
        have := x.toBitVec.isLt
        omega
      rw [← h2] at hge
      omega
  simp [hlt]

private theorem u64ToI64_toInt_of_lt {x : U64} (hx : x.toNat < 2 ^ 63) :
    (u64ToI64 x).toInt = Int.ofNat x.toNat := by
  change x.toBitVec.toInt = Int.ofNat x.toBitVec.toNat
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * x.toBitVec.toNat < 2 ^ 64 := by
    have : x.toBitVec.toNat = x.toNat := rfl
    omega
  simp only [hlt, ↓reduceIte, Int.ofNat_eq_natCast]

private theorem i64_add_toInt_of_bounds {a b : I64}
    (hlo : i64MinInt ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt ≤ i64MaxInt) :
    (a + b).toInt = a.toInt + b.toInt := by
  have heq : a + b = Int64.ofInt (a.toInt + b.toInt) := by
    apply Int64.toBitVec_inj.mp
    change a.toBitVec + b.toBitVec = BitVec.ofInt 64 (a.toBitVec.toInt + b.toBitVec.toInt)
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  rw [heq]
  exact i64_ofInt_toInt_eq hlo hhi

private theorem nat_bit_div_two (x k : Nat) :
    (x / 2 / 2 ^ k) % 2 = (x / 2 ^ (k + 1)) % 2 := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]

private theorem bit_beq_eq_testBit (x k : Nat) :
    ((x / 2 ^ k) % 2 == 1) = Nat.testBit x k := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

/-- Count of set bits `< n` in a `Nat`, defined by ascending recursion. -/
private def natPopBefore (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natPopBefore x n + (if (x / 2 ^ n) % 2 == 1 then 1 else 0)

private theorem natPopBefore_shift (x : Nat) :
    ∀ n, natPopBefore (x / 2) n + (if x % 2 == 1 then 1 else 0) = natPopBefore x (n + 1) := by
  intro n
  induction n with
  | zero => simp [natPopBefore]
  | succ n ih =>
    have h1 : natPopBefore (x / 2) (n + 1) =
        natPopBefore (x / 2) n + (if ((x / 2) / 2 ^ n) % 2 == 1 then 1 else 0) := rfl
    have h2 : natPopBefore x (n + 2) =
        natPopBefore x (n + 1) + (if (x / 2 ^ (n + 1)) % 2 == 1 then 1 else 0) := rfl
    rw [h1, h2, nat_bit_div_two x n]
    omega

private theorem natPopAux_eq_natPopBefore :
    ∀ (n x : Nat), LeadinTheory.natPopAux x n = natPopBefore x n := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp only [LeadinTheory.natPopAux, ih (x / 2)]
    have hmod : x % 2 = if (x % 2 == 1) = true then 1 else 0 := by
      have hlt := Nat.mod_lt x (by omega : 0 < 2)
      by_cases h1 : x % 2 = 1
      · simp [h1]
      · have h0 : x % 2 = 0 := by omega
        simp [h0]
    rw [hmod]
    have hshift := natPopBefore_shift x n
    omega

private theorem u64CountOnes_toNat_eq (x : U64) :
    (u64CountOnes x).toNat = natPopBefore x.toNat 64 := by
  unfold u64CountOnes
  rw [LeadinTheory.u64CountOnesAux_toNat x 64 (by decide), natPopAux_eq_natPopBefore]

private theorem natPopBefore_le (x n : Nat) : natPopBefore x n ≤ n := by
  induction n with
  | zero => simp [natPopBefore]
  | succ n ih =>
    simp only [natPopBefore]
    split <;> omega

private theorem natPopBefore_and_mask (x : Nat) (k : Nat) :
    ∀ n, natPopBefore (x &&& (2 ^ k - 1)) n = natPopBefore x (min n k) := by
  intro n
  induction n with
  | zero => simp [natPopBefore]
  | succ n ih =>
    simp only [natPopBefore, ih, bit_beq_eq_testBit]
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hnk : n < k
    · have hm1 : min (n + 1) k = n + 1 := by omega
      have hm2 : min n k = n := by omega
      rw [hm1, hm2, natPopBefore, bit_beq_eq_testBit]
      simp [hnk]
    · have hm1 : min (n + 1) k = k := by omega
      have hm2 : min n k = k := by omega
      rw [hm1, hm2]
      simp [hnk]

private theorem u64CountOnes_below_bit (x bit : U64) (hbit : bit.toNat < 64) :
    (u64CountOnes (x &&& (((1 : U64) <<< bit) - (1 : U64)))).toNat =
      natPopBefore x.toNat bit.toNat := by
  rw [u64CountOnes_toNat_eq]
  have hshl : ((1 : U64) <<< bit).toNat = 2 ^ bit.toNat := by
    rw [UInt64.toNat_shiftLeft]
    have h1 : (1 : U64).toNat = 1 := rfl
    rw [h1, Nat.mod_eq_of_lt hbit, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hbit)
  have hsub : (((1 : U64) <<< bit) - (1 : U64)).toNat = 2 ^ bit.toNat - 1 := by
    have hpos : 1 ≤ 2 ^ bit.toNat := Nat.pow_pos (by omega)
    have hlt : 2 ^ bit.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hbit
    rw [UInt64.toNat_sub, hshl]
    have h1 : (1 : U64).toNat = 1 := rfl
    rw [h1]; omega
  rw [UInt64.toNat_and, hsub, natPopBefore_and_mask, show min 64 bit.toNat = bit.toNat by omega]

private theorem maskPopcountBefore_word_split (mask : Vector U64 4) :
    ∀ (w : Nat) (hw : w < 4) (j : Nat) (_hj : j ≤ 64),
      maskPopcountBefore mask (w * 64 + j) =
        maskPopcountBefore mask (w * 64) + natPopBefore (mask[w]'hw).toNat j := by
  intro w hw j hj
  induction j with
  | zero => simp [natPopBefore]
  | succ j ih =>
    have hj' : j ≤ 64 := by omega
    have hlt256 : w * 64 + j < 256 := by omega
    have hdiv : (w * 64 + j) / 64 = w := by omega
    have hmod : (w * 64 + j) % 64 = j := by omega
    have hstep : w * 64 + (j + 1) = (w * 64 + j) + 1 := by omega
    rw [hstep, maskPopcountBefore, ih hj', natPopBefore]
    unfold maskBit
    simp only [hlt256, ↓reduceDIte, hdiv, hmod]
    omega

private theorem maskPopcountBefore_mul64 (mask : Vector U64 4) :
    ∀ (w : Nat) (_hw : w ≤ 4),
      maskPopcountBefore mask (w * 64) =
        (if 0 < w then natPopBefore mask[0].toNat 64 else 0) +
        (if 1 < w then natPopBefore mask[1].toNat 64 else 0) +
        (if 2 < w then natPopBefore mask[2].toNat 64 else 0) +
        (if 3 < w then natPopBefore mask[3].toNat 64 else 0) := by
  intro w hw
  have h0 : maskPopcountBefore mask 0 = 0 := rfl
  have h1 : maskPopcountBefore mask 64 = natPopBefore mask[0].toNat 64 := by
    have := maskPopcountBefore_word_split mask 0 (by omega) 64 (Nat.le_refl 64)
    simpa [h0] using this
  have h2 : maskPopcountBefore mask 128 = natPopBefore mask[0].toNat 64 + natPopBefore mask[1].toNat 64 := by
    have := maskPopcountBefore_word_split mask 1 (by omega) 64 (Nat.le_refl 64)
    simpa [h1] using this
  have h3 : maskPopcountBefore mask 192 =
      natPopBefore mask[0].toNat 64 + natPopBefore mask[1].toNat 64 + natPopBefore mask[2].toNat 64 := by
    have := maskPopcountBefore_word_split mask 2 (by omega) 64 (Nat.le_refl 64)
    simpa [h2] using this
  have h4 : maskPopcountBefore mask 256 =
      natPopBefore mask[0].toNat 64 + natPopBefore mask[1].toNat 64 +
      natPopBefore mask[2].toNat 64 + natPopBefore mask[3].toNat 64 := by
    have := maskPopcountBefore_word_split mask 3 (by omega) 64 (Nat.le_refl 64)
    simpa [h3] using this
  rcases (show w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3, h4]

private theorem maskPopcountBefore_le_self (mask : Vector U64 4) (b : Nat) :
    maskPopcountBefore mask b ≤ b := by
  induction b with
  | zero => simp [maskPopcountBefore]
  | succ b ih =>
    simp only [maskPopcountBefore]
    split <;> omega

private theorem maskPopcountBefore_mono (mask : Vector U64 4) {a b : Nat} (h : a ≤ b) :
    maskPopcountBefore mask a ≤ maskPopcountBefore mask b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]; exact Nat.le_refl 0
  | succ b ih =>
    by_cases hab : a ≤ b
    · have := ih hab
      simp only [maskPopcountBefore]
      split <;> omega
    · have hab' : a = b + 1 := by omega
      rw [hab']; exact Nat.le_refl _

private theorem maskPopcountBefore_lt_total {mask : Vector U64 4} {b : Nat}
    (hb : b < 256) (hbit : maskBit mask b = true) :
    maskPopcountBefore mask b < maskTotalPopcount mask := by
  unfold maskTotalPopcount
  have hstep : maskPopcountBefore mask b + 1 = maskPopcountBefore mask (b + 1) := by
    simp [maskPopcountBefore, hbit]
  have hle := maskPopcountBefore_mono mask (a := b + 1) (b := 256) (by omega)
  omega

/-! ## Section 2: Audited `shard_mask_rank` and `shard_cell_at` theorems -/

/-- Exact popcount rank specification of `bounds.odin:shard_mask_rank` over all `b ∈ [0, 256)`. -/
theorem shard_mask_rank_exact (mask : Vector U64 4) (b : I64)
    (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256) :
    shard_mask_rank mask b = .ok (Int64.ofInt (maskPopcountBefore mask b.toInt.toNat)) := by
  have hb64 : (i64ToU64 b).toNat = b.toInt.toNat := i64_toU64_toNat_nonneg hlo
  have h6 : (6 : U64).toNat = 6 := rfl
  have h63 : (63 : U64).toNat = 63 := rfl
  have hw_eq : ((i64ToU64 b) >>> (6 : U64)).toNat = b.toInt.toNat / 64 := by
    rw [UInt64.toNat_shiftRight, h6, hb64, Nat.mod_eq_of_lt (by omega : 6 < 64),
      Nat.shiftRight_eq_div_pow]
  have hbit_eq : ((i64ToU64 b) &&& (63 : U64)).toNat = b.toInt.toNat % 64 := by
    rw [UInt64.toNat_and, h63, hb64, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hw_lt : ((i64ToU64 b) >>> (6 : U64)).toNat < 4 := by omega
  have hbit_lt : ((i64ToU64 b) &&& (63 : U64)).toNat < 64 := by omega
  have hshr : u64Shr (i64ToU64 b) (6 : U64) = .ok ((i64ToU64 b) >>> (6 : U64)) := by
    unfold u64Shr; simp [h6]
  have hshl : u64Shl (1 : U64) ((i64ToU64 b) &&& (63 : U64)) =
      .ok ((1 : U64) <<< ((i64ToU64 b) &&& (63 : U64))) := by
    unfold u64Shl
    have hnot : ¬(((i64ToU64 b) &&& (63 : U64)).toNat ≥ 64) := by omega
    simp only [hnot, ↓reduceIte]
  have hget_w : fixedGet mask ((i64ToU64 b) >>> (6 : U64)) = .ok (mask[((i64ToU64 b) >>> (6 : U64)).toNat]'hw_lt) :=
    LeadinTheory.fixedGet_of_lt mask _ hw_lt
  let w := (i64ToU64 b) >>> (6 : U64)
  let bit := (i64ToU64 b) &&& (63 : U64)
  have hw_le4 : w.toNat ≤ 4 := by have : w.toNat < 4 := hw_lt; omega
  have hloop_res :
      @rangeLoopU64 (U64 × I64 × U64) I64 (0 : U64) w (bit, (0 : I64), w)
        (fun (k : U64) (__bst_14 : U64 × I64 × U64) => do
          let (__bst_14_bit, __bst_14_r, __bst_14_w) := __bst_14
          let mut bit : U64 := __bst_14_bit
          let mut r : I64 := __bst_14_r
          let mut w : U64 := __bst_14_w
          let __asgn_15 : I64 := u64ToI64 (u64CountOnes (← fixedGet mask k))
          let __upd_16 : I64 := r + __asgn_15
          r := __upd_16
          return LoopStep.cont (bit, r, w)) =
      .ok (@LoopOut.done (U64 × I64 × U64) I64
        (bit, Int64.ofInt (maskPopcountBefore mask (w.toNat * 64)), w)) := by
    have hc0 : (u64CountOnes mask[0]).toNat = natPopBefore mask[0].toNat 64 := u64CountOnes_toNat_eq _
    have hc1 : (u64CountOnes mask[1]).toNat = natPopBefore mask[1].toNat 64 := u64CountOnes_toNat_eq _
    have hc2 : (u64CountOnes mask[2]).toNat = natPopBefore mask[2].toNat 64 := u64CountOnes_toNat_eq _
    have hle0 : natPopBefore mask[0].toNat 64 ≤ 64 := natPopBefore_le _ 64
    have hle1 : natPopBefore mask[1].toNat 64 ≤ 64 := natPopBefore_le _ 64
    have hle2 : natPopBefore mask[2].toNat 64 ≤ 64 := natPopBefore_le _ 64
    have hi0 : (u64ToI64 (u64CountOnes mask[0])).toInt = Int.ofNat (natPopBefore mask[0].toNat 64) := by
      rw [u64ToI64_toInt_of_lt (by omega), hc0]
    have hi1 : (u64ToI64 (u64CountOnes mask[1])).toInt = Int.ofNat (natPopBefore mask[1].toNat 64) := by
      rw [u64ToI64_toInt_of_lt (by omega), hc1]
    have hi2 : (u64ToI64 (u64CountOnes mask[2])).toInt = Int.ofNat (natPopBefore mask[2].toNat 64) := by
      rw [u64ToI64_toInt_of_lt (by omega), hc2]
    have hget0 : fixedGet mask (0 : U64) = .ok mask[0] := LeadinTheory.fixedGet_of_lt mask (0 : U64) (by decide)
    have hget1 : fixedGet mask (1 : U64) = .ok mask[1] := LeadinTheory.fixedGet_of_lt mask (1 : U64) (by decide)
    have hget2 : fixedGet mask (2 : U64) = .ok mask[2] := LeadinTheory.fixedGet_of_lt mask (2 : U64) (by decide)
    have h0i : (0 : I64).toInt = 0 := rfl
    have hwm := maskPopcountBefore_mul64 mask w.toNat hw_le4
    have hw_cases : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 ∨ w.toNat = 3 := by
      have : w.toNat < 4 := hw_lt; omega
    rcases hw_cases with hw0 | hw1 | hw2 | hw3
    · have hweq : w = (0 : U64) := UInt64.toNat_inj.mp hw0
      rw [hweq]
      unfold rangeLoopU64
      have hnot : ¬((0 : U64).toNat < (0 : U64).toNat) := Nat.lt_irrefl 0
      simp only [hnot, ↓reduceIte]
      rfl
    · have hweq : w = (1 : U64) := UInt64.toNat_inj.mp hw1
      rw [hweq]
      unfold rangeLoopU64
      have hlt : (0 : U64).toNat < (1 : U64).toNat := by decide
      have hcnt : (1 : U64).toNat - (0 : U64).toNat = 1 := rfl
      have h0n : (0 : U64).toNat = 0 := rfl
      rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), hcnt, h0n]
      rw [rangeLoopNatU64.eq_def]; dsimp only
      simp only [show UInt64.ofNat 0 = (0 : U64) from rfl, hget0, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      rw [rangeLoopNatU64.eq_def]; dsimp only
      apply congrArg Result.ok; apply congrArg LoopOut.done; apply Prod.ext; · rfl
      apply Prod.ext
      · apply i64_eq_of_toInt_eq
        rw [hw1] at hwm; simp only [show 0 < 1 by omega, show ¬(1 < 1) by omega,
          show ¬(2 < 1) by omega, show ¬(3 < 1) by omega, ↓reduceIte, Nat.add_zero] at hwm
        rw [show (1 : U64).toNat = 1 from rfl, hwm]
        rw [i64_add_toInt_of_bounds (by rw [h0i, hi0]; simp [i64MinInt])
          (by rw [h0i, hi0]; simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega)]
        rw [i64_ofInt_toInt_eq (by simp [i64MinInt]) (by simp [i64MaxInt]; omega)]
        rw [h0i, hi0]; simp only [Int.ofNat_eq_natCast]; omega
      · rfl
    · have hweq : w = (2 : U64) := UInt64.toNat_inj.mp hw2
      rw [hweq]
      unfold rangeLoopU64
      have hlt : (0 : U64).toNat < (2 : U64).toNat := by decide
      have hcnt : (2 : U64).toNat - (0 : U64).toNat = 2 := rfl
      have h0n : (0 : U64).toNat = 0 := rfl
      rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), hcnt, h0n]
      rw [rangeLoopNatU64.eq_def]; dsimp only
      simp only [show UInt64.ofNat 0 = (0 : U64) from rfl, hget0, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      rw [rangeLoopNatU64.eq_def]; dsimp only
      simp only [show UInt64.ofNat (0 + 1) = (1 : U64) from rfl, hget1, LeadinTheory.result_bind_ok]
      rw [rangeLoopNatU64.eq_def]; dsimp only
      apply congrArg Result.ok; apply congrArg LoopOut.done; apply Prod.ext; · rfl
      apply Prod.ext
      · apply i64_eq_of_toInt_eq
        rw [hw2] at hwm
        simp only [show 0 < 2 by omega, show 1 < 2 by omega, show ¬(2 < 2) by omega, show ¬(3 < 2) by omega,
          ↓reduceIte, Nat.add_zero] at hwm
        rw [show (2 : U64).toNat = 2 from rfl, hwm]
        have hs1 : ((0 : I64) + u64ToI64 (u64CountOnes mask[0])).toInt = Int.ofNat (natPopBefore mask[0].toNat 64) := by
          rw [i64_add_toInt_of_bounds (by rw [h0i, hi0]; simp [i64MinInt])
            (by rw [h0i, hi0]; simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega)]
          rw [h0i, hi0]; omega
        rw [i64_add_toInt_of_bounds (by rw [hs1, hi1]; simp only [Int.ofNat_eq_natCast, i64MinInt]; omega)
          (by rw [hs1, hi1]; simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega)]
        rw [i64_ofInt_toInt_eq (by simp only [i64MinInt]; omega) (by simp only [i64MaxInt]; omega)]
        rw [hs1, hi1]; simp only [Int.ofNat_eq_natCast]; omega
      · rfl
    · have hweq : w = (3 : U64) := UInt64.toNat_inj.mp hw3
      rw [hweq]
      unfold rangeLoopU64
      have hlt : (0 : U64).toNat < (3 : U64).toNat := by decide
      have hcnt : (3 : U64).toNat - (0 : U64).toNat = 3 := rfl
      have h0n : (0 : U64).toNat = 0 := rfl
      rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), hcnt, h0n]
      rw [rangeLoopNatU64.eq_def]; dsimp only
      simp only [show UInt64.ofNat 0 = (0 : U64) from rfl, hget0, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      rw [rangeLoopNatU64.eq_def]; dsimp only
      simp only [show UInt64.ofNat (0 + 1) = (1 : U64) from rfl, hget1, LeadinTheory.result_bind_ok]
      rw [rangeLoopNatU64.eq_def]; dsimp only
      simp only [show UInt64.ofNat (0 + 1 + 1) = (2 : U64) from rfl, hget2, LeadinTheory.result_bind_ok]
      rw [rangeLoopNatU64.eq_def]; dsimp only
      apply congrArg Result.ok; apply congrArg LoopOut.done; apply Prod.ext; · rfl
      apply Prod.ext
      · apply i64_eq_of_toInt_eq
        rw [hw3] at hwm
        simp only [show 0 < 3 by omega, show 1 < 3 by omega, show 2 < 3 by omega, show ¬(3 < 3) by omega,
          ↓reduceIte, Nat.add_zero] at hwm
        rw [show (3 : U64).toNat = 3 from rfl, hwm]
        have hs1 : ((0 : I64) + u64ToI64 (u64CountOnes mask[0])).toInt = Int.ofNat (natPopBefore mask[0].toNat 64) := by
          rw [i64_add_toInt_of_bounds (by rw [h0i, hi0]; simp [i64MinInt])
            (by rw [h0i, hi0]; simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega)]
          rw [h0i, hi0]; omega
        have hs2 : (((0 : I64) + u64ToI64 (u64CountOnes mask[0])) + u64ToI64 (u64CountOnes mask[1])).toInt =
            Int.ofNat (natPopBefore mask[0].toNat 64) + Int.ofNat (natPopBefore mask[1].toNat 64) := by
          rw [i64_add_toInt_of_bounds (by rw [hs1, hi1]; simp only [Int.ofNat_eq_natCast, i64MinInt]; omega)
            (by rw [hs1, hi1]; simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega)]
          rw [hs1, hi1]
        rw [i64_add_toInt_of_bounds (by rw [hs2, hi2]; simp only [Int.ofNat_eq_natCast, i64MinInt]; omega)
          (by rw [hs2, hi2]; simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega)]
        rw [i64_ofInt_toInt_eq (by simp only [i64MinInt]; omega) (by simp only [i64MaxInt]; omega)]
        rw [hs2, hi2]; simp only [Int.ofNat_eq_natCast]; omega
      · rfl
  unfold shard_mask_rank
  simp only [hshr, LeadinTheory.result_bind_ok]
  change (do
    let __do_lift ← @rangeLoopU64 (U64 × I64 × U64) I64 (0 : U64) w (bit, (0 : I64), w) _
    match __do_lift with
    | .ret v => pure v
    | .done st => do
      let __asgn_19 : I64 := u64ToI64 (u64CountOnes ((← fixedGet mask st.2.2) &&& ((← u64Shl (1 : U64) st.1) - (1 : U64))))
      pure (st.2.1 + __asgn_19)) = _
  rw [hloop_res]
  simp only [LeadinTheory.result_bind_ok]
  rw [hget_w, hshl]
  simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  apply congrArg Result.ok
  apply i64_eq_of_toInt_eq
  have hbit_lt' : bit.toNat < 64 := hbit_lt
  have hlow := u64CountOnes_below_bit (mask[w.toNat]'hw_lt) bit hbit_lt'
  have hlow_le : natPopBefore (mask[w.toNat]'hw_lt).toNat bit.toNat ≤ 64 := by
    have := natPopBefore_le (mask[w.toNat]'hw_lt).toNat bit.toNat; omega
  have hlow_i : (u64ToI64 (u64CountOnes ((mask[w.toNat]'hw_lt) &&& (((1 : U64) <<< bit) - (1 : U64))))).toInt =
      Int.ofNat (natPopBefore (mask[w.toNat]'hw_lt).toNat bit.toNat) := by
    rw [u64ToI64_toInt_of_lt (by omega), hlow]
  have hprev_le : maskPopcountBefore mask (w.toNat * 64) ≤ 256 := by
    have := maskPopcountBefore_le_self mask (w.toNat * 64)
    have : w.toNat < 4 := hw_lt; omega
  have hprev_i : (Int64.ofInt (maskPopcountBefore mask (w.toNat * 64))).toInt =
      Int.ofNat (maskPopcountBefore mask (w.toNat * 64)) :=
    i64_ofInt_toInt_eq (by simp only [i64MinInt]; omega) (by simp only [i64MaxInt]; omega)
  have htot_le : maskPopcountBefore mask b.toInt.toNat ≤ 256 := by
    have := maskPopcountBefore_le_self mask b.toInt.toNat; omega
  have htot_i : (Int64.ofInt (maskPopcountBefore mask b.toInt.toNat)).toInt =
      Int.ofNat (maskPopcountBefore mask b.toInt.toNat) :=
    i64_ofInt_toInt_eq (by simp only [i64MinInt]; omega) (by simp only [i64MaxInt]; omega)
  rw [i64_add_toInt_of_bounds (by rw [hprev_i, hlow_i]; simp only [Int.ofNat_eq_natCast, i64MinInt]; omega)
    (by rw [hprev_i, hlow_i]; simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega)]
  rw [hprev_i, hlow_i, htot_i]
  have hsplit := maskPopcountBefore_word_split mask w.toNat hw_lt bit.toNat (by omega)
  have hb_split : w.toNat * 64 + bit.toNat = b.toInt.toNat := by
    change ((i64ToU64 b) >>> (6 : U64)).toNat * 64 + ((i64ToU64 b) &&& (63 : U64)).toNat = b.toInt.toNat
    rw [hw_eq, hbit_eq]; omega
  rw [hb_split] at hsplit
  rw [hsplit]
  simp only [Int.ofNat_eq_natCast]; omega

/-- Exact cell lookup specification of `bounds.odin:shard_cell_at` on any `Shard_Profile`
    and in-bounds rank index `b ∈ [0, 256)`, leaving `sp` unmodified. -/
theorem shard_cell_at_exact (p : Shard_Profile) (b : I64)
    (hlo : 0 ≤ b.toInt) (hhi : b.toInt < 256)
    (hrk : maskPopcountBefore p.mask b.toInt.toNat < p.cells.size) :
    shard_cell_at (some p) b =
      .ok (p.cells[maskPopcountBefore p.mask b.toInt.toNat]'hrk, some p) := by
  unfold shard_cell_at derefMut
  have hrank := shard_mask_rank_exact p.mask b hlo hhi
  simp only [hrank, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  have hrk_le : maskPopcountBefore p.mask b.toInt.toNat ≤ 256 := by
    have := maskPopcountBefore_le_self p.mask b.toInt.toNat; omega
  have hrk_toInt : (Int64.ofInt (maskPopcountBefore p.mask b.toInt.toNat)).toInt =
      Int.ofNat (maskPopcountBefore p.mask b.toInt.toNat) :=
    i64_ofInt_toInt_eq (by simp [i64MinInt]) (by simp only [i64MaxInt]; omega)
  have hrk_toNat : (Int64.ofInt (maskPopcountBefore p.mask b.toInt.toNat)).toInt.toNat =
      maskPopcountBefore p.mask b.toInt.toNat := by rw [hrk_toInt]; rfl
  unfold sliceGet
  split
  · rename_i hneg; exfalso; rw [hrk_toInt] at hneg; simp only [Int.ofNat_eq_natCast] at hneg; omega
  · dsimp only; split
    · rename_i hlt_sz
      simp only [LeadinTheory.result_bind_ok]
      apply congrArg Result.ok
      apply Prod.ext
      · have hidx : ∀ (i j : Nat) (hi : i < p.cells.size) (hj : j < p.cells.size),
            i = j → p.cells[i]'hi = p.cells[j]'hj := by
          intro i j hi hj heq; subst heq; rfl
        exact hidx _ _ hlt_sz hrk hrk_toNat
      · rfl
    · rename_i hge; exfalso
      have : (Int64.ofInt (maskPopcountBefore p.mask b.toInt.toNat)).toInt.toNat < p.cells.size := by
        rw [hrk_toNat]; exact hrk
      exact hge this

/-! ## Section 3: CTZ and `m &= m - 1` bit-clearing lemmas -/

private theorem u64_shr_one_toNat (x : U64) : (x >>> (1 : U64)).toNat = x.toNat / 2 := by
  rw [UInt64.toNat_shiftRight]
  have h1 : (1 : U64).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by decide : 1 < 64), Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem u64_and_one_ne_zero_iff (x : U64) :
    ((x &&& (1 : U64)) != (0 : U64)) = true ↔ x.toNat % 2 = 1 := by
  have hand : (x &&& (1 : U64)).toNat = x.toNat % 2 := by
    rw [UInt64.toNat_and]
    have h1 : (1 : U64).toNat = 1 := rfl
    rw [h1, Nat.and_one_is_mod]
  constructor
  · intro h
    rw [bne_iff_ne] at h
    have hne : (x &&& (1 : U64)).toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp hz)
    have hlt := Nat.mod_lt x.toNat (by omega : 0 < 2)
    omega
  · intro h
    rw [bne_iff_ne]
    intro hz
    have : (x &&& (1 : U64)).toNat = 0 := by rw [hz]; rfl
    omega

private theorem u64CtzAux_spec :
    ∀ (n : Nat) (x : U64),
      n ≤ 64 →
      0 < x.toNat →
      x.toNat < 2 ^ n →
      (u64CountTrailingZerosAux x n).toNat < n ∧
      (x.toNat / 2 ^ (u64CountTrailingZerosAux x n).toNat) % 2 = 1 ∧
      ∀ j, j < (u64CountTrailingZerosAux x n).toNat → (x.toNat / 2 ^ j) % 2 = 0 := by
  intro n
  induction n with
  | zero =>
    intro x _ hpos hlt; simp at hlt; omega
  | succ n ih =>
    intro x hn hpos hlt
    unfold u64CountTrailingZerosAux
    by_cases hodd : ((x &&& (1 : U64)) != (0 : U64)) = true
    · have hmod1 := (u64_and_one_ne_zero_iff x).mp hodd
      simp only [hodd, ↓reduceIte]
      have h0 : (0 : U64).toNat = 0 := rfl
      refine ⟨by omega, by simp [h0, hmod1], fun j hj => by omega⟩
    · have hmod0 : x.toNat % 2 = 0 := by
        have hlt2 := Nat.mod_lt x.toNat (by omega : 0 < 2)
        have hne1 : x.toNat % 2 ≠ 1 := fun h1 => hodd ((u64_and_one_ne_zero_iff x).mpr h1)
        omega
      have hodd_f : ((x &&& (1 : U64)) != (0 : U64)) = false := by
        cases hc : (x &&& (1 : U64)) != (0 : U64)
        · rfl
        · exact absurd hc hodd
      simp only [hodd_f, Bool.false_eq_true, ↓reduceIte]
      have hshr_pos : 0 < (x >>> (1 : U64)).toNat := by
        rw [u64_shr_one_toNat]; omega
      have hshr_lt : (x >>> (1 : U64)).toNat < 2 ^ n := by
        rw [u64_shr_one_toNat]
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
        omega
      obtain ⟨hc_lt, hc_bit, hc_zero⟩ := ih (x >>> (1 : U64)) (by omega) hshr_pos hshr_lt
      have hadd_toNat : ((1 : U64) + u64CountTrailingZerosAux (x >>> (1 : U64)) n).toNat =
          1 + (u64CountTrailingZerosAux (x >>> (1 : U64)) n).toNat := by
        rw [UInt64.toNat_add]
        have h1 : (1 : U64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by rw [hadd_toNat]; omega, ?_, ?_⟩
      · rw [hadd_toNat]
        have hdiv : (x.toNat / 2 ^ (1 + (u64CountTrailingZerosAux (x >>> (1 : U64)) n).toNat)) % 2 =
            ((x >>> (1 : U64)).toNat / 2 ^ (u64CountTrailingZerosAux (x >>> (1 : U64)) n).toNat) % 2 := by
          rw [u64_shr_one_toNat, Nat.add_comm, nat_bit_div_two]
        rw [hdiv]; exact hc_bit
      · intro j hj
        rw [hadd_toNat] at hj
        cases j with
        | zero => simp [hmod0]
        | succ j' =>
          rw [← nat_bit_div_two, ← u64_shr_one_toNat]
          exact hc_zero j' (by omega)

private theorem u64Ctz_spec {x : U64} (hx : x ≠ 0) :
    (u64CountTrailingZeros x).toNat < 64 ∧
    (x.toNat / 2 ^ (u64CountTrailingZeros x).toNat) % 2 = 1 ∧
    ∀ j, j < (u64CountTrailingZeros x).toNat → (x.toNat / 2 ^ j) % 2 = 0 := by
  have hpos : 0 < x.toNat := by
    have hne : x.toNat ≠ 0 := fun hz => hx (UInt64.toNat_inj.mp hz)
    omega
  exact u64CtzAux_spec 64 x (Nat.le_refl 64) hpos x.toBitVec.isLt

private theorem nat_div_pow_zero_mod_pow {x c : Nat}
    (hzero : ∀ j, j < c → (x / 2 ^ j) % 2 = 0) :
    x % 2 ^ c = 0 := by
  induction c with
  | zero => exact Nat.mod_one x
  | succ c ih =>
    have hmod_c : x % 2 ^ c = 0 := ih (fun j hj => hzero j (by omega))
    have hbit_c : (x / 2 ^ c) % 2 = 0 := hzero c (by omega)
    have hpow : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ 2 c
    have hdiv_eq : x = 2 ^ c * (x / 2 ^ c) := by
      have := Nat.div_add_mod x (2 ^ c)
      omega
    have hq_eq : x / 2 ^ c = 2 * (x / 2 ^ c / 2) := by omega
    rw [hpow, hdiv_eq, hq_eq, ← Nat.mul_assoc]
    exact Nat.mul_mod_right _ _

private theorem clear_lowest_bit_testBit {m : U64} (hm : m ≠ 0) (j : Nat) :
    Nat.testBit (m &&& (m - (1 : U64))).toNat j =
      if j = (u64CountTrailingZeros m).toNat then false else Nat.testBit m.toNat j := by
  obtain ⟨hc_lt, hc_bit, hc_zero⟩ := u64Ctz_spec hm
  have hm_pos : 0 < m.toNat := by
    have hne : m.toNat ≠ 0 := fun hz => hm (UInt64.toNat_inj.mp hz)
    omega
  have hm_lt64 : m.toNat < 2 ^ 64 := m.toBitVec.isLt
  have hsub : (m - (1 : U64)).toNat = m.toNat - 1 := by
    rw [UInt64.toNat_sub]
    have h1 : (1 : U64).toNat = 1 := rfl
    rw [h1]
    have heq : (2 ^ 64 - 1 + m.toNat) = 2 ^ 64 + (m.toNat - 1) := by omega
    rw [heq, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_and, hsub, Nat.testBit_and]
  have hdiv_c : m.toNat % 2 ^ (u64CountTrailingZeros m).toNat = 0 := nat_div_pow_zero_mod_pow hc_zero
  have hm_decomp : m.toNat = 2 ^ (u64CountTrailingZeros m).toNat * (m.toNat / 2 ^ (u64CountTrailingZeros m).toNat) := by
    have := Nat.div_add_mod m.toNat (2 ^ (u64CountTrailingZeros m).toNat); omega
  have h2c_pos : 0 < 2 ^ (u64CountTrailingZeros m).toNat := Nat.pow_pos (by omega)
  have hm1_decomp : m.toNat - 1 =
      2 ^ (u64CountTrailingZeros m).toNat * (m.toNat / 2 ^ (u64CountTrailingZeros m).toNat - 1) +
      (2 ^ (u64CountTrailingZeros m).toNat - 1) := by
    have hq_pos : 1 ≤ m.toNat / 2 ^ (u64CountTrailingZeros m).toNat := by
      have hge0 : 0 ≤ m.toNat / 2 ^ (u64CountTrailingZeros m).toNat := Nat.zero_le _
      omega
    have hmul_sub : ∀ (p q : Nat), 1 ≤ p → 1 ≤ q → p * q - 1 = p * (q - 1) + (p - 1) := by
      intro p q hp hq
      have h1 : p * (q - 1) + p = p * q := by
        rw [Nat.mul_sub, Nat.mul_one]
        have : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
        omega
      omega
    have := hmul_sub (2 ^ (u64CountTrailingZeros m).toNat) (m.toNat / 2 ^ (u64CountTrailingZeros m).toNat) h2c_pos hq_pos
    omega
  by_cases hjc : j = (u64CountTrailingZeros m).toNat
  · rw [hjc]
    simp only [↓reduceIte]
    have htb_m1 : Nat.testBit (m.toNat - 1) (u64CountTrailingZeros m).toNat = false := by
      rw [← bit_beq_eq_testBit]
      have hdiv : (m.toNat - 1) / 2 ^ (u64CountTrailingZeros m).toNat =
          m.toNat / 2 ^ (u64CountTrailingZeros m).toNat - 1 := by
        rw [hm1_decomp, Nat.mul_add_div h2c_pos]
        have hlt : (2 ^ (u64CountTrailingZeros m).toNat - 1) / 2 ^ (u64CountTrailingZeros m).toNat = 0 :=
          Nat.div_eq_of_lt (by omega)
        omega
      rw [hdiv]
      have heven : (m.toNat / 2 ^ (u64CountTrailingZeros m).toNat - 1) % 2 = 0 := by omega
      simp [heven]
    rw [htb_m1, Bool.and_false]
  · simp only [hjc, ↓reduceIte]
    by_cases hlt : j < (u64CountTrailingZeros m).toNat
    · have htb_m : Nat.testBit m.toNat j = false := by
        rw [← bit_beq_eq_testBit]
        have h0 := hc_zero j hlt
        simp [h0]
      rw [htb_m, Bool.false_and]
    · have hgt : (u64CountTrailingZeros m).toNat < j := by omega
      have hpow_split : 2 ^ j = 2 ^ (u64CountTrailingZeros m).toNat * 2 ^ (j - (u64CountTrailingZeros m).toNat) := by
        rw [← Nat.pow_add, show (u64CountTrailingZeros m).toNat + (j - (u64CountTrailingZeros m).toNat) = j by omega]
      have hdiv_same : (m.toNat - 1) / 2 ^ j = m.toNat / 2 ^ j := by
        rw [hpow_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hd1 : (m.toNat - 1) / 2 ^ (u64CountTrailingZeros m).toNat =
            m.toNat / 2 ^ (u64CountTrailingZeros m).toNat - 1 := by
          rw [hm1_decomp, Nat.mul_add_div h2c_pos]
          have : (2 ^ (u64CountTrailingZeros m).toNat - 1) / 2 ^ (u64CountTrailingZeros m).toNat = 0 :=
            Nat.div_eq_of_lt (by omega)
          omega
        rw [hd1]
        have hpow_jc : 2 ^ (j - (u64CountTrailingZeros m).toNat) =
            2 * 2 ^ (j - (u64CountTrailingZeros m).toNat - 1) := by
          rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, show j - (u64CountTrailingZeros m).toNat - 1 + 1 =
            j - (u64CountTrailingZeros m).toNat by omega]
        rw [hpow_jc, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1
        have hge0 : 0 ≤ m.toNat / 2 ^ (u64CountTrailingZeros m).toNat := Nat.zero_le _
        omega
      have htb_same : Nat.testBit (m.toNat - 1) j = Nat.testBit m.toNat j := by
        rw [← bit_beq_eq_testBit, ← bit_beq_eq_testBit, hdiv_same]
      rw [htb_same, Bool.and_self]

private theorem clear_lowest_bit_bit {m : U64} (hm : m ≠ 0) (j : Nat) :
    (((m &&& (m - (1 : U64))).toNat / 2 ^ j) % 2 == 1) =
      if j = (u64CountTrailingZeros m).toNat then false else ((m.toNat / 2 ^ j) % 2 == 1) := by
  rw [bit_beq_eq_testBit, bit_beq_eq_testBit]
  exact clear_lowest_bit_testBit hm j

private theorem clear_lowest_bit_pop {m : U64} (hm : m ≠ 0) :
    natPopBefore (m &&& (m - (1 : U64))).toNat 64 + 1 = natPopBefore m.toNat 64 := by
  obtain ⟨hc_lt, hc_bit, _⟩ := u64Ctz_spec hm
  suffices h : ∀ n,
      natPopBefore (m &&& (m - (1 : U64))).toNat n +
        (if (u64CountTrailingZeros m).toNat < n then 1 else 0) =
      natPopBefore m.toNat n by
    have h64 := h 64
    simp only [hc_lt, ↓reduceIte] at h64
    exact h64
  intro n
  induction n with
  | zero => simp [natPopBefore]
  | succ n ih =>
    simp only [natPopBefore]
    rw [clear_lowest_bit_bit hm n]
    by_cases hnc : n = (u64CountTrailingZeros m).toNat
    · rw [hnc] at ih ⊢
      have hbit : ((m.toNat / 2 ^ (u64CountTrailingZeros m).toNat) % 2 == 1) = true := by
        simp [hc_bit]
      simp only [Nat.lt_irrefl, Nat.lt_succ_self, hbit, ↓reduceIte, Bool.false_eq_true] at ih ⊢
      omega
    · by_cases hlt : (u64CountTrailingZeros m).toNat < n
      · have hlt' : (u64CountTrailingZeros m).toNat < n + 1 := by omega
        simp only [hnc, hlt, hlt', ↓reduceIte] at ih ⊢
        omega
      · have hlt' : ¬((u64CountTrailingZeros m).toNat < n + 1) := by omega
        simp only [hnc, hlt, hlt', ↓reduceIte] at ih ⊢
        omega

/-! ## Section 4: Word-level masked L1 sum and `whileLoop` invariant -/

private def wordMaskedSum (p : Shard_Profile) (w : Nat) (m : U64) : Nat → Int
  | 0 => 0
  | k + 1 =>
    wordMaskedSum p w m k +
    (if (m.toNat / 2 ^ k) % 2 == 1 then shardCellL1 p (w * 64 + k) else 0)

private theorem wordMaskedSum_zero (p : Shard_Profile) (w : Nat) :
    ∀ k, wordMaskedSum p w (0 : U64) k = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [wordMaskedSum, ih]
    have h0 : (0 : U64).toNat = 0 := rfl
    simp [h0]

private theorem wordMaskedSum_nonneg (p : Shard_Profile) (hnn : NonNegL1 p) (w : Nat) (m : U64) :
    ∀ k, 0 ≤ wordMaskedSum p w m k := by
  intro k
  induction k with
  | zero => simp [wordMaskedSum]
  | succ k ih =>
    simp only [wordMaskedSum]
    split
    · unfold shardCellL1
      dsimp only
      split
      · have := hnn _ ‹_›; omega
      · omega
    · omega

private theorem wordMaskedSum_clear_lowest (p : Shard_Profile) (w : Nat) {m : U64} (hm : m ≠ 0) :
    wordMaskedSum p w m 64 =
      shardCellL1 p (w * 64 + (u64CountTrailingZeros m).toNat) +
      wordMaskedSum p w (m &&& (m - (1 : U64))) 64 := by
  obtain ⟨hc_lt, hc_bit, _⟩ := u64Ctz_spec hm
  suffices h : ∀ n,
      wordMaskedSum p w m n =
        (if (u64CountTrailingZeros m).toNat < n then shardCellL1 p (w * 64 + (u64CountTrailingZeros m).toNat) else 0) +
        wordMaskedSum p w (m &&& (m - (1 : U64))) n by
    have h64 := h 64
    simp only [hc_lt, ↓reduceIte] at h64
    exact h64
  intro n
  induction n with
  | zero => simp [wordMaskedSum]
  | succ n ih =>
    simp only [wordMaskedSum]
    rw [ih, clear_lowest_bit_bit hm n]
    by_cases hnc : n = (u64CountTrailingZeros m).toNat
    · rw [hnc]
      have hbit : ((m.toNat / 2 ^ (u64CountTrailingZeros m).toNat) % 2 == 1) = true := by
        simp [hc_bit]
      simp only [Nat.lt_irrefl, Nat.lt_succ_self, hbit, ↓reduceIte, Bool.false_eq_true]
      omega
    · by_cases hlt : (u64CountTrailingZeros m).toNat < n
      · have hlt' : (u64CountTrailingZeros m).toNat < n + 1 := by omega
        simp only [hnc, hlt, hlt', ↓reduceIte]; omega
      · have hlt' : ¬((u64CountTrailingZeros m).toNat < n + 1) := by omega
        simp only [hnc, hlt, hlt', ↓reduceIte]; omega

private theorem sat_add_nonneg_min {acc v : Int} (ha : 0 ≤ acc) (hv : 0 ≤ v) (hv_hi : v ≤ i64MaxInt) :
    uop_sat_add (Int64.ofInt (min acc i64MaxInt)) (Int64.ofInt v) =
      .ok (Int64.ofInt (min (acc + v) i64MaxInt)) := by
  unfold uop_sat_add i64SaturatingAdd
  have h1 : (Int64.ofInt (min acc i64MaxInt)).toInt = min acc i64MaxInt :=
    i64_ofInt_toInt_eq (by simp [i64MinInt, i64MaxInt]; omega) (by omega)
  have h2 : (Int64.ofInt v).toInt = v :=
    i64_ofInt_toInt_eq (by simp [i64MinInt]; omega) hv_hi
  simp only [h1, h2]
  have hnot_min : ¬(min acc i64MaxInt + v < i64MinInt) := by
    simp [i64MinInt, i64MaxInt]; omega
  by_cases hov : min acc i64MaxInt + v > i64MaxInt
  · have hmin : min (acc + v) i64MaxInt = i64MaxInt := by omega
    simp [hov, hmin]
  · have hmin : min (acc + v) i64MaxInt = min acc i64MaxInt + v := by omega
    simp [hov, hnot_min, hmin]

private theorem inner_while_spec (p : Shard_Profile) (live : Vector U64 4) (w : I64)
    (hvalid : ValidShardProfile p) (hnn : NonNegL1 p)
    (hw_lo : 0 ≤ w.toInt) (hw_hi : w.toInt < 4) :
    ∀ (pop fuel : Nat) (m : U64) (acc : Int),
      natPopBefore m.toNat 64 ≤ pop →
      pop + 1 ≤ fuel →
      0 ≤ acc →
      (∀ j, j < 64 → (m.toNat / 2 ^ j) % 2 = 1 → maskBit p.mask (w.toInt.toNat * 64 + j) = true) →
      @whileLoop ((Vector U64 4) × U64 × (Option Shard_Profile) × I64)
        (I64 × (Option Shard_Profile)) fuel
        (fun (__cst_6 : (Vector U64 4) × U64 × (Option Shard_Profile) × I64) => do
          let (__cst_6_live, __cst_6_m, __cst_6_sp, __cst_6_sum) := __cst_6
          let _live : Vector U64 4 := __cst_6_live
          let m : U64 := __cst_6_m
          let _sp : Option Shard_Profile := __cst_6_sp
          let _sum : I64 := __cst_6_sum
          pure (m != (0 : U64)))
        (fun (__bst_7 : (Vector U64 4) × U64 × (Option Shard_Profile) × I64) => do
          let (__bst_7_live, __bst_7_m, __bst_7_sp, __bst_7_sum) := __bst_7
          let mut live : Vector U64 4 := __bst_7_live
          let mut m : U64 := __bst_7_m
          let mut sp : Option Shard_Profile := __bst_7_sp
          let mut sum : I64 := __bst_7_sum
          let __init_8 : I64 := u64ToI64 (u64CountTrailingZeros m)
          let mut bit : I64 := __init_8
          let __init_9 : I64 := (w * (64 : I64)) + bit
          let mut b : I64 := __init_9
          let __marg_21 : I64 := sum
          let __mcall_22 := (← shard_cell_at sp b)
          sp := __mcall_22.2
          let __msel_23 : Shard_Cell := __mcall_22.1
          let __marg_24 : I64 := __msel_23.l1
          let __asgn_25 : I64 := (← uop_sat_add __marg_21 __marg_24)
          sum := __asgn_25
          let __asgn_26 : U64 := m - (1 : U64)
          let __upd_27 : U64 := m &&& __asgn_26
          m := __upd_27
          return LoopStep.cont (live, m, sp, sum))
        (live, m, some p, Int64.ofInt (min acc i64MaxInt)) =
      .ok (@LoopOut.done _ _ (live, (0 : U64), some p,
        Int64.ofInt (min (acc + wordMaskedSum p w.toInt.toNat m 64) i64MaxInt))) := by
  intro pop
  induction pop with
  | zero =>
    intro fuel m acc hpop hfuel hacc _
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hm0 : m = (0 : U64) := by
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro j
      have h0 : (0 : U64).toNat = 0 := rfl
      rw [h0, Nat.zero_testBit]
      by_cases hj : j < 64
      · have hpop0 : natPopBefore m.toNat 64 = 0 := by omega
        have hbit0 : ∀ n, natPopBefore m.toNat n = 0 → ∀ k, k < n → (m.toNat / 2 ^ k) % 2 = 0 := by
          intro n
          induction n with
          | zero => intro _ k hk; omega
          | succ n ihn =>
            intro hz k hk
            simp only [natPopBefore] at hz
            by_cases hkn : k < n
            · exact ihn (by split at hz <;> omega) k hkn
            · have : k = n := by omega
              subst this
              have hlt2 := Nat.mod_lt (m.toNat / 2 ^ k) (by omega : 0 < 2)
              split at hz
              · omega
              · rename_i hne
                have : (m.toNat / 2 ^ k) % 2 ≠ 1 := fun h1 => hne (by simp [h1])
                omega
        have hzj := hbit0 64 hpop0 j hj
        rw [← bit_beq_eq_testBit]; simp [hzj]
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m.toBitVec.isLt
          (Nat.pow_le_pow_right (by omega) (by omega)))
    subst hm0
    rw [wordMaskedSum_zero, Int.add_zero]
    unfold whileLoop
    simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
      bne_self_eq_false, Bool.not_false, ↓reduceIte]
  | succ pop ih =>
    intro fuel m acc hpop hfuel hacc hsub
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    by_cases hm0 : m = (0 : U64)
    · subst hm0
      rw [wordMaskedSum_zero, Int.add_zero]
      unfold whileLoop
      simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
        bne_self_eq_false, Bool.not_false, ↓reduceIte]
    · have hm_bne : (m != (0 : U64)) = true := bne_iff_ne.mpr hm0
      obtain ⟨hc_lt, hc_bit, _⟩ := u64Ctz_spec hm0
      have hbit_toInt : (u64ToI64 (u64CountTrailingZeros m)).toInt =
          Int.ofNat (u64CountTrailingZeros m).toNat :=
        u64ToI64_toInt_of_lt (by omega)
      have hw64_toInt : (w * (64 : I64)).toInt = w.toInt * 64 := by
        have heq : w * (64 : I64) = Int64.ofInt (w.toInt * 64) := by
          apply Int64.toBitVec_inj.mp
          change w.toBitVec * (64 : I64).toBitVec = BitVec.ofInt 64 (w.toBitVec.toInt * 64)
          rw [BitVec.ofInt_mul, BitVec.ofInt_toInt]; rfl
        rw [heq]
        exact i64_ofInt_toInt_eq (by simp [i64MinInt]; omega) (by simp [i64MaxInt]; omega)
      let b : I64 := (w * (64 : I64)) + u64ToI64 (u64CountTrailingZeros m)
      have hb_toInt : b.toInt = Int.ofNat (w.toInt.toNat * 64 + (u64CountTrailingZeros m).toNat) := by
        change ((w * (64 : I64)) + u64ToI64 (u64CountTrailingZeros m)).toInt = _
        rw [i64_add_toInt_of_bounds (by rw [hw64_toInt, hbit_toInt]; simp [i64MinInt]; omega)
          (by rw [hw64_toInt, hbit_toInt]; simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega)]
        rw [hw64_toInt, hbit_toInt]
        have hw_nat : Int.ofNat w.toInt.toNat = w.toInt := Int.toNat_of_nonneg hw_lo
        simp only [Int.ofNat_eq_natCast] at hw_nat ⊢
        omega
      have hb_toNat : b.toInt.toNat = w.toInt.toNat * 64 + (u64CountTrailingZeros m).toNat := by
        rw [hb_toInt]; rfl
      have hmask_b : maskBit p.mask b.toInt.toNat = true := by
        rw [hb_toNat]; exact hsub (u64CountTrailingZeros m).toNat hc_lt hc_bit
      have hrk_lt : maskPopcountBefore p.mask b.toInt.toNat < p.cells.size :=
        Nat.lt_of_lt_of_le (maskPopcountBefore_lt_total (by omega) hmask_b) hvalid.2
      have hcell : shard_cell_at (some p) ((w * (64 : I64)) + u64ToI64 (u64CountTrailingZeros m)) =
          .ok (p.cells[maskPopcountBefore p.mask b.toInt.toNat]'hrk_lt, some p) :=
        shard_cell_at_exact p b (by rw [hb_toInt]; exact Int.natCast_nonneg _)
          (by rw [hb_toInt]; simp only [Int.ofNat_eq_natCast]; omega) hrk_lt
      have hl1_eq : (p.cells[maskPopcountBefore p.mask b.toInt.toNat]'hrk_lt).l1.toInt =
          shardCellL1 p (w.toInt.toNat * 64 + (u64CountTrailingZeros m).toNat) := by
        unfold shardCellL1
        rw [← hb_toNat]
        dsimp only
        simp only [hrk_lt, ↓reduceDIte]
      have hl1_nn : 0 ≤ (p.cells[maskPopcountBefore p.mask b.toInt.toNat]'hrk_lt).l1.toInt := hnn _ hrk_lt
      have hl1_hi : (p.cells[maskPopcountBefore p.mask b.toInt.toNat]'hrk_lt).l1.toInt ≤ i64MaxInt :=
        (i64_toInt_bounds _).2
      have hcell_l1_eq : (p.cells[maskPopcountBefore p.mask b.toInt.toNat]'hrk_lt).l1 =
          Int64.ofInt (p.cells[maskPopcountBefore p.mask b.toInt.toNat]'hrk_lt).l1.toInt := by
        apply i64_eq_of_toInt_eq
        rw [i64_ofInt_toInt_eq (i64_toInt_bounds _).1 hl1_hi]
      have hsat : uop_sat_add (Int64.ofInt (min acc i64MaxInt))
            (p.cells[maskPopcountBefore p.mask b.toInt.toNat]'hrk_lt).l1 =
          .ok (Int64.ofInt (min (acc + (p.cells[maskPopcountBefore p.mask b.toInt.toNat]'hrk_lt).l1.toInt) i64MaxInt)) := by
        have h := sat_add_nonneg_min hacc hl1_nn hl1_hi
        rwa [← hcell_l1_eq] at h
      have hpop' : natPopBefore (m &&& (m - (1 : U64))).toNat 64 ≤ pop := by
        have := clear_lowest_bit_pop hm0; omega
      have hsub' : ∀ j, j < 64 →
          ((m &&& (m - (1 : U64))).toNat / 2 ^ j) % 2 = 1 →
          maskBit p.mask (w.toInt.toNat * 64 + j) = true := by
        intro j hj h1
        have hjb := clear_lowest_bit_bit hm0 j
        have htrue : (((m &&& (m - (1 : U64))).toNat / 2 ^ j) % 2 == 1) = true := by
          rw [h1]; rfl
        rw [htrue] at hjb
        by_cases hjc : j = (u64CountTrailingZeros m).toNat
        · simp [hjc] at hjb
        · simp only [hjc, ↓reduceIte] at hjb
          have hm1 : (m.toNat / 2 ^ j) % 2 = 1 := by
            have hlt2 := Nat.mod_lt (m.toNat / 2 ^ j) (by omega : 0 < 2)
            by_cases h0 : (m.toNat / 2 ^ j) % 2 = 0
            · simp [h0] at hjb
            · omega
          exact hsub j hj hm1
      have hrec := ih f (m &&& (m - (1 : U64)))
        (acc + (p.cells[maskPopcountBefore p.mask b.toInt.toNat]'hrk_lt).l1.toInt) hpop' (by omega)
        (by omega) hsub'
      unfold whileLoop
      dsimp only
      simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
        hm_bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hcell]
      simp only [LeadinTheory.result_bind_ok]
      rw [hsat]
      simp only [LeadinTheory.result_bind_ok]
      simp only [LeadinTheory.result_pure_eq] at hrec
      rw [hrec]
      congr 2; apply Prod.ext; · rfl
      apply Prod.ext; · rfl
      apply Prod.ext; · rfl
      apply congrArg Int64.ofInt
      apply congrArg (fun x => min x i64MaxInt)
      rw [wordMaskedSum_clear_lowest p w.toInt.toNat hm0, hl1_eq]
      omega

private theorem maskedL1Sum_word_split (p : Shard_Profile) (mask : Vector U64 4) :
    ∀ (w : Nat) (hw : w < 4) (j : Nat) (_hj : j ≤ 64),
      maskedL1SumAux p mask (w * 64 + j) =
        maskedL1SumAux p mask (w * 64) +
        wordMaskedSum p w ((p.mask[w]'hw) &&& (mask[w]'hw)) j := by
  intro w hw j hj
  induction j with
  | zero => simp [wordMaskedSum]
  | succ j ih =>
    have hj' : j ≤ 64 := by omega
    have hlt256 : w * 64 + j < 256 := by omega
    have hdiv : (w * 64 + j) / 64 = w := by omega
    have hmod : (w * 64 + j) % 64 = j := by omega
    have hstep : w * 64 + (j + 1) = (w * 64 + j) + 1 := by omega
    rw [hstep, maskedL1SumAux, ih hj', wordMaskedSum]
    have hbit_eq :
        (maskBit p.mask (w * 64 + j) && maskBit mask (w * 64 + j)) =
        (((p.mask[w]'hw &&& mask[w]'hw).toNat / 2 ^ j) % 2 == 1) := by
      unfold maskBit
      simp only [hlt256, ↓reduceDIte, hdiv, hmod, bit_beq_eq_testBit, UInt64.toNat_and, Nat.testBit_and]
    rw [hbit_eq]
    omega

private theorem expectedMaskedL1Sum_four_words (p : Shard_Profile) (mask : Vector U64 4) :
    expectedMaskedL1Sum p mask =
      wordMaskedSum p 0 (p.mask[0] &&& mask[0]) 64 +
      wordMaskedSum p 1 (p.mask[1] &&& mask[1]) 64 +
      wordMaskedSum p 2 (p.mask[2] &&& mask[2]) 64 +
      wordMaskedSum p 3 (p.mask[3] &&& mask[3]) 64 := by
  unfold expectedMaskedL1Sum
  have h0 : maskedL1SumAux p mask 0 = 0 := rfl
  have h1 := maskedL1Sum_word_split p mask 0 (by omega) 64 (Nat.le_refl 64)
  have h2 := maskedL1Sum_word_split p mask 1 (by omega) 64 (Nat.le_refl 64)
  have h3 := maskedL1Sum_word_split p mask 2 (by omega) 64 (Nat.le_refl 64)
  have h4 := maskedL1Sum_word_split p mask 3 (by omega) 64 (Nat.le_refl 64)
  have hz1 : 0 * 64 + 64 = 64 := rfl
  have hz2 : 1 * 64 + 64 = 128 := rfl
  have hz3 : 2 * 64 + 64 = 192 := rfl
  have hz4 : 3 * 64 + 64 = 256 := rfl
  rw [hz1, show 0 * 64 = 0 from rfl, h0] at h1
  rw [hz2, show 1 * 64 = 64 from rfl] at h2
  rw [hz3, show 2 * 64 = 128 from rfl] at h3
  rw [hz4, show 3 * 64 = 192 from rfl] at h4
  omega

private theorem live_bit_implies_profile_bit (p : Shard_Profile) (mask : Vector U64 4)
    (w : Nat) (hw : w < 4) (j : Nat) (hj : j < 64)
    (h1 : (((p.mask[w]'hw &&& mask[w]'hw).toNat / 2 ^ j) % 2) = 1) :
    maskBit p.mask (w * 64 + j) = true := by
  unfold maskBit
  have hlt256 : w * 64 + j < 256 := by omega
  have hdiv : (w * 64 + j) / 64 = w := by omega
  have hmod : (w * 64 + j) % 64 = j := by omega
  simp only [hlt256, ↓reduceDIte, hdiv, hmod, bit_beq_eq_testBit]
  have htb : Nat.testBit (p.mask[w]'hw &&& mask[w]'hw).toNat j = true := by
    have hb : (((p.mask[w]'hw &&& mask[w]'hw).toNat / 2 ^ j) % 2 == 1) = true := by
      rw [h1]; rfl
    rwa [bit_beq_eq_testBit] at hb
  rw [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true] at htb
  exact htb.1

private theorem odinMinI64_toInt (a b : I64) :
    (odinMinI64 a b).toInt = min a.toInt b.toInt := by
  unfold odinMinI64
  by_cases h : a ≤ b
  · have hle := Int64.le_iff_toInt_le.mp h
    simp only [h, ↓reduceIte]; omega
  · have hgt : ¬(a.toInt ≤ b.toInt) := fun hle => h (Int64.le_iff_toInt_le.mpr hle)
    simp only [h, ↓reduceIte]; omega

private theorem maskedL1SumAux_mono (p : Shard_Profile) (hnn : NonNegL1 p)
    (m1 m2 : Vector U64 4) (hsub : MaskSubset m1 m2) :
    ∀ k, k ≤ 256 → maskedL1SumAux p m1 k ≤ maskedL1SumAux p m2 k := by
  intro k hk
  induction k with
  | zero => simp [maskedL1SumAux]
  | succ k ih =>
    have ih' := ih (by omega)
    simp only [maskedL1SumAux]
    have hcell_nn : 0 ≤ shardCellL1 p k := by
      unfold shardCellL1
      dsimp only
      split
      · exact hnn _ ‹_›
      · omega
    by_cases h1 : (maskBit p.mask k && maskBit m1 k) = true
    · rw [Bool.and_eq_true] at h1
      have h2 := hsub k (by omega) h1.2
      simp only [h1.1, h1.2, h2, Bool.and_self, ↓reduceIte]
      omega
    · have h1f : (maskBit p.mask k && maskBit m1 k) = false := by
        cases hc : maskBit p.mask k && maskBit m1 k
        · rfl
        · exact absurd hc h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      split <;> omega

private theorem u64_and_zero (x : U64) : x &&& (0 : U64) = (0 : U64) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  have h0 : (0 : U64).toNat = 0 := rfl
  rw [h0, Nat.and_zero]

/-! ## Section 5: Audited `shard_masked_l1` theorems -/

/-- Nil `Shard_Profile` immediately returns `fallback` unchanged. -/
theorem shard_masked_l1_nil_fallback (fuel : Nat) (mask : Vector U64 4) (fallback : I64) :
    shard_masked_l1 fuel none mask fallback = .ok (fallback, none) := by
  unfold shard_masked_l1
  simp [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]

/-- Empty `cells` immediately returns `fallback` unchanged. -/
theorem shard_masked_l1_empty_cells_fallback (fuel : Nat) (p : Shard_Profile)
    (mask : Vector U64 4) (fallback : I64) (hempty : p.cells.size = 0) :
    shard_masked_l1 fuel (some p) mask fallback = .ok (fallback, some p) := by
  unfold shard_masked_l1 derefMut sliceLen
  have hle : ¬((p.cells.size : Int) > i64MaxInt) := by rw [hempty]; decide
  simp only [Option.isNone_some, hempty,
    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  rfl

/-- All-zero query mask returns `0` for any non-empty `Shard_Profile` (regardless of `fuel`). -/
theorem shard_masked_l1_zero_mask (fuel : Nat) (p : Shard_Profile) (fallback : I64)
    (hsz : (p.cells.size : Int) ≤ i64MaxInt) (hne : 0 < p.cells.size) :
    shard_masked_l1 fuel (some p) zeroMask fallback = .ok ((0 : I64), some p) := by
  unfold shard_masked_l1 derefMut sliceLen zeroMask
  have hle : ¬((p.cells.size : Int) > i64MaxInt) := by omega
  have hne0 : (Int64.ofInt (p.cells.size : Int) == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg Int64.toInt heq
    rw [i64_ofInt_toInt_eq (by simp [i64MinInt]) hsz] at ht
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  have h0 : fixedGetI64 p.mask (0 : I64) = .ok p.mask[0] :=
    LeadinTheory.fixedGetI64_of_lt p.mask (0 : I64) (by decide) (by decide)
  have h1 : fixedGetI64 p.mask (1 : I64) = .ok p.mask[1] :=
    LeadinTheory.fixedGetI64_of_lt p.mask (1 : I64) (by decide) (by decide)
  have h2 : fixedGetI64 p.mask (2 : I64) = .ok p.mask[2] :=
    LeadinTheory.fixedGetI64_of_lt p.mask (2 : I64) (by decide) (by decide)
  have h3 : fixedGetI64 p.mask (3 : I64) = .ok p.mask[3] :=
    LeadinTheory.fixedGetI64_of_lt p.mask (3 : I64) (by decide) (by decide)
  have hz0 : fixedGetI64 #v[(0 : U64), (0 : U64), (0 : U64), (0 : U64)] (0 : I64) = .ok (0 : U64) := by decide
  have hz1 : fixedGetI64 #v[(0 : U64), (0 : U64), (0 : U64), (0 : U64)] (1 : I64) = .ok (0 : U64) := by decide
  have hz2 : fixedGetI64 #v[(0 : U64), (0 : U64), (0 : U64), (0 : U64)] (2 : I64) = .ok (0 : U64) := by decide
  have hz3 : fixedGetI64 #v[(0 : U64), (0 : U64), (0 : U64), (0 : U64)] (3 : I64) = .ok (0 : U64) := by decide
  simp only [Option.isNone_some, hle, ↓reduceIte, hne0, Bool.false_eq_true,
    h0, h1, h2, h3, hz0, hz1, hz2, hz3, u64_and_zero,
    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  rfl

/-- Exact mathematical specification of `wcoj_order.odin:shard_masked_l1`:
    for any valid non-empty `Shard_Profile` with non-negative `l1` counts, non-negative `fallback`,
    and `fuel ≥ 65`, `shard_masked_l1` succeeds without UB, preserves `sp`, and computes the exact
    unbounded masked L1 sum capped at `fallback` (saturation never loses accuracy below `fallback`). -/
theorem shard_masked_l1_exact (fuel : Nat) (p : Shard_Profile)
    (mask : Vector U64 4) (fallback : I64)
    (hfuel : fuel ≥ 65) (hvalid : ValidShardProfile p) (hnn : NonNegL1 p)
    (hne : 0 < p.cells.size) (hfb : 0 ≤ fallback.toInt) :
    shard_masked_l1 fuel (some p) mask fallback =
      .ok (Int64.ofInt (min (expectedMaskedL1Sum p mask) fallback.toInt), some p) := by
  have hle : ¬((p.cells.size : Int) > i64MaxInt) := by have := hvalid.1; omega
  have hne0 : (Int64.ofInt (p.cells.size : Int) == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg Int64.toInt heq
    rw [i64_ofInt_toInt_eq (by simp [i64MinInt]) hvalid.1] at ht
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  have hp0 : fixedGetI64 p.mask (0 : I64) = .ok p.mask[0] :=
    LeadinTheory.fixedGetI64_of_lt p.mask (0 : I64) (by decide) (by decide)
  have hp1 : fixedGetI64 p.mask (1 : I64) = .ok p.mask[1] :=
    LeadinTheory.fixedGetI64_of_lt p.mask (1 : I64) (by decide) (by decide)
  have hp2 : fixedGetI64 p.mask (2 : I64) = .ok p.mask[2] :=
    LeadinTheory.fixedGetI64_of_lt p.mask (2 : I64) (by decide) (by decide)
  have hp3 : fixedGetI64 p.mask (3 : I64) = .ok p.mask[3] :=
    LeadinTheory.fixedGetI64_of_lt p.mask (3 : I64) (by decide) (by decide)
  have hm0 : fixedGetI64 mask (0 : I64) = .ok mask[0] :=
    LeadinTheory.fixedGetI64_of_lt mask (0 : I64) (by decide) (by decide)
  have hm1 : fixedGetI64 mask (1 : I64) = .ok mask[1] :=
    LeadinTheory.fixedGetI64_of_lt mask (1 : I64) (by decide) (by decide)
  have hm2 : fixedGetI64 mask (2 : I64) = .ok mask[2] :=
    LeadinTheory.fixedGetI64_of_lt mask (2 : I64) (by decide) (by decide)
  have hm3 : fixedGetI64 mask (3 : I64) = .ok mask[3] :=
    LeadinTheory.fixedGetI64_of_lt mask (3 : I64) (by decide) (by decide)
  let live : Vector U64 4 := #v[p.mask[0] &&& mask[0], p.mask[1] &&& mask[1],
    p.mask[2] &&& mask[2], p.mask[3] &&& mask[3]]
  have hl0 : fixedGetI64 live (0 : I64) = .ok (p.mask[0] &&& mask[0]) :=
    LeadinTheory.fixedGetI64_of_lt live (0 : I64) (by decide) (by decide)
  have hl1 : fixedGetI64 live (1 : I64) = .ok (p.mask[1] &&& mask[1]) :=
    LeadinTheory.fixedGetI64_of_lt live (1 : I64) (by decide) (by decide)
  have hl2 : fixedGetI64 live (2 : I64) = .ok (p.mask[2] &&& mask[2]) :=
    LeadinTheory.fixedGetI64_of_lt live (2 : I64) (by decide) (by decide)
  have hl3 : fixedGetI64 live (3 : I64) = .ok (p.mask[3] &&& mask[3]) :=
    LeadinTheory.fixedGetI64_of_lt live (3 : I64) (by decide) (by decide)
  unfold shard_masked_l1
  simp only [derefMut, sliceLen, Option.isNone_some, hle, ↓reduceIte, hne0, Bool.false_eq_true,
    hp0, hp1, hp2, hp3, hm0, hm1, hm2, hm3, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  change (do
    if (← (if (← (if (← (if ((← fixedGetI64 live (0 : I64)) == (0 : U64)) then (do pure ((← fixedGetI64 live (1 : I64)) == (0 : U64))) else pure false)) then (do pure ((← fixedGetI64 live (2 : I64)) == (0 : U64))) else pure false)) then (do pure ((← fixedGetI64 live (3 : I64)) == (0 : U64))) else pure false)) then
      Result.ok ((0 : I64), some p)
    else do
      match ← rangeLoop (0 : I64) (4 : I64) (live, some p, (0 : I64)) _ with
      | .ret v => pure v
      | .done st => pure (odinMinI64 st.2.2 fallback, st.2.1)) = _
  simp only [hl0, hl1, hl2, hl3, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  by_cases hall0 : p.mask[0] &&& mask[0] = (0 : U64) ∧ p.mask[1] &&& mask[1] = (0 : U64) ∧
      p.mask[2] &&& mask[2] = (0 : U64) ∧ p.mask[3] &&& mask[3] = (0 : U64)
  · rcases hall0 with ⟨e0, e1, e2, e3⟩
    simp only [e0, e1, e2, e3, beq_self_eq_true, ↓reduceIte, LeadinTheory.result_bind_ok]
    rw [expectedMaskedL1Sum_four_words, e0, e1, e2, e3,
        wordMaskedSum_zero, wordMaskedSum_zero, wordMaskedSum_zero, wordMaskedSum_zero]
    congr 1; apply Prod.ext
    · apply i64_eq_of_toInt_eq
      have h0i : (0 : I64).toInt = 0 := rfl
      rw [h0i, i64_ofInt_toInt_eq (by simp [i64MinInt]; omega) (by have := (i64_toInt_bounds fallback).2; omega)]
      omega
    · rfl
  · have hand4_false : ∀ {α : Type} (u0 u1 u2 u3 : U64)
        (_h : ¬(u0 = (0 : U64) ∧ u1 = (0 : U64) ∧ u2 = (0 : U64) ∧ u3 = (0 : U64)))
        (t e : Result α),
        ((if (u0 == (0 : U64)) = true then Result.ok (u1 == (0 : U64)) else Result.ok false) >>= fun __a =>
          (if __a = true then Result.ok (u2 == (0 : U64)) else Result.ok false) >>= fun __b =>
          (if __b = true then Result.ok (u3 == (0 : U64)) else Result.ok false) >>= fun __c =>
          if __c = true then t else e) = e := by
      intro α u0 u1 u2 u3 hne4 t e
      by_cases c0 : u0 = (0 : U64)
      · by_cases c1 : u1 = (0 : U64)
        · by_cases c2 : u2 = (0 : U64)
          · have c3 : u3 ≠ (0 : U64) := fun h3 => hne4 ⟨c0, c1, c2, h3⟩
            simp [c0, c1, c2, beq_eq_false_iff_ne.mpr c3, LeadinTheory.result_bind_ok]
          · simp [c0, c1, beq_eq_false_iff_ne.mpr c2, LeadinTheory.result_bind_ok]
        · simp [c0, beq_eq_false_iff_ne.mpr c1, LeadinTheory.result_bind_ok]
      · simp [beq_eq_false_iff_ne.mpr c0, LeadinTheory.result_bind_ok]
    rw [hand4_false (p.mask[0] &&& mask[0]) (p.mask[1] &&& mask[1])
          (p.mask[2] &&& mask[2]) (p.mask[3] &&& mask[3]) hall0]
    have h0_eq : (0 : I64) = Int64.ofInt (min (0 : Int) i64MaxInt) := by decide
    have hw0_nn : 0 ≤ wordMaskedSum p 0 (p.mask[0] &&& mask[0]) 64 := wordMaskedSum_nonneg p hnn 0 _ 64
    have hw1_nn : 0 ≤ wordMaskedSum p 1 (p.mask[1] &&& mask[1]) 64 := wordMaskedSum_nonneg p hnn 1 _ 64
    have hw2_nn : 0 ≤ wordMaskedSum p 2 (p.mask[2] &&& mask[2]) 64 := wordMaskedSum_nonneg p hnn 2 _ 64
    have hw3_nn : 0 ≤ wordMaskedSum p 3 (p.mask[3] &&& mask[3]) 64 := wordMaskedSum_nonneg p hnn 3 _ 64
    have hstep0 := inner_while_spec p live (0 : I64) hvalid hnn (by decide) (by decide) 64 fuel
      (p.mask[0] &&& mask[0]) 0 (natPopBefore_le _ 64) hfuel (by omega)
      (fun j hj h1 => live_bit_implies_profile_bit p mask 0 (by omega) j hj h1)
    have hstep1 := inner_while_spec p live (1 : I64) hvalid hnn (by decide) (by decide) 64 fuel
      (p.mask[1] &&& mask[1]) ((0 : Int) + wordMaskedSum p 0 (p.mask[0] &&& mask[0]) 64)
      (natPopBefore_le _ 64) hfuel (by omega)
      (fun j hj h1 => live_bit_implies_profile_bit p mask 1 (by omega) j hj h1)
    have hstep2 := inner_while_spec p live (2 : I64) hvalid hnn (by decide) (by decide) 64 fuel
      (p.mask[2] &&& mask[2])
      ((0 : Int) + wordMaskedSum p 0 (p.mask[0] &&& mask[0]) 64 + wordMaskedSum p 1 (p.mask[1] &&& mask[1]) 64)
      (natPopBefore_le _ 64) hfuel (by omega)
      (fun j hj h1 => live_bit_implies_profile_bit p mask 2 (by omega) j hj h1)
    have hstep3 := inner_while_spec p live (3 : I64) hvalid hnn (by decide) (by decide) 64 fuel
      (p.mask[3] &&& mask[3])
      ((0 : Int) + wordMaskedSum p 0 (p.mask[0] &&& mask[0]) 64 + wordMaskedSum p 1 (p.mask[1] &&& mask[1]) 64 +
        wordMaskedSum p 2 (p.mask[2] &&& mask[2]) 64)
      (natPopBefore_le _ 64) hfuel (by omega)
      (fun j hj h1 => live_bit_implies_profile_bit p mask 3 (by omega) j hj h1)
    have h0n : (0 : I64).toInt.toNat = 0 := rfl
    have h1n : (1 : I64).toInt.toNat = 1 := rfl
    have h2n : (2 : I64).toInt.toNat = 2 := rfl
    have h3n : (3 : I64).toInt.toNat = 3 := rfl
    rw [h0n] at hstep0; rw [h1n] at hstep1; rw [h2n] at hstep2; rw [h3n] at hstep3
    rw [← h0_eq] at hstep0
    simp only [LeadinTheory.result_pure_eq] at hstep0 hstep1 hstep2 hstep3
    unfold rangeLoop
    have hrcnt : ((4 : I64).toInt - (0 : I64).toInt).toNat = 4 := by decide
    have hrcond : (0 : I64).toInt < (4 : I64).toInt := by decide
    simp only [hrcond, ↓reduceIte, hrcnt]
    change (do
      let __do_lift ← rangeLoopNat 0 4 (live, some p, (0 : I64)) _
      match __do_lift with
      | .ret v => Result.ok v
      | .done st => Result.ok (odinMinI64 st.2.2 fallback, st.2.1)) = _
    rw [rangeLoopNat.eq_def]; dsimp only
    simp only [show Int64.ofInt 0 = (0 : I64) from rfl, hl0, LeadinTheory.result_bind_ok]
    rw [hstep0]; simp only [LeadinTheory.result_bind_ok]
    rw [rangeLoopNat.eq_def]; dsimp only
    simp only [show Int64.ofInt (0 + 1) = (1 : I64) from rfl, hl1, LeadinTheory.result_bind_ok]
    rw [hstep1]; simp only [LeadinTheory.result_bind_ok]
    rw [rangeLoopNat.eq_def]; dsimp only
    simp only [show Int64.ofInt (0 + 1 + 1) = (2 : I64) from rfl, hl2, LeadinTheory.result_bind_ok]
    rw [hstep2]; simp only [LeadinTheory.result_bind_ok]
    rw [rangeLoopNat.eq_def]; dsimp only
    simp only [show Int64.ofInt (0 + 1 + 1 + 1) = (3 : I64) from rfl, hl3, LeadinTheory.result_bind_ok]
    rw [hstep3]; simp only [LeadinTheory.result_bind_ok]
    rw [rangeLoopNat.eq_def]; dsimp only
    simp only [LeadinTheory.result_bind_ok]
    apply congrArg Result.ok; apply Prod.ext
    · apply i64_eq_of_toInt_eq
      rw [odinMinI64_toInt, expectedMaskedL1Sum_four_words]
      have hsum_toInt : (Int64.ofInt (min ((0 : Int) + wordMaskedSum p 0 (p.mask[0] &&& mask[0]) 64 +
          wordMaskedSum p 1 (p.mask[1] &&& mask[1]) 64 +
          wordMaskedSum p 2 (p.mask[2] &&& mask[2]) 64 +
          wordMaskedSum p 3 (p.mask[3] &&& mask[3]) 64) i64MaxInt)).toInt =
        min (wordMaskedSum p 0 (p.mask[0] &&& mask[0]) 64 +
          wordMaskedSum p 1 (p.mask[1] &&& mask[1]) 64 +
          wordMaskedSum p 2 (p.mask[2] &&& mask[2]) 64 +
          wordMaskedSum p 3 (p.mask[3] &&& mask[3]) 64) i64MaxInt := by
        rw [i64_ofInt_toInt_eq (by simp [i64MinInt, i64MaxInt]; omega) (by omega)]
        omega
      have hfb_bounds := i64_toInt_bounds fallback
      rw [hsum_toInt, i64_ofInt_toInt_eq (by simp [i64MinInt]; omega) (by omega)]
      omega
    · rfl

/-- Full-mask (`~u64(0)` in all 4 words) computes the total L1 sum over all live shards of `p`,
    capped at `fallback`. -/
theorem shard_masked_l1_full_mask (fuel : Nat) (p : Shard_Profile) (fallback : I64)
    (hfuel : fuel ≥ 65) (hvalid : ValidShardProfile p) (hnn : NonNegL1 p)
    (hne : 0 < p.cells.size) (hfb : 0 ≤ fallback.toInt) :
    shard_masked_l1 fuel (some p) fullMask fallback =
      .ok (Int64.ofInt (min (expectedMaskedL1Sum p fullMask) fallback.toInt), some p) :=
  shard_masked_l1_exact fuel p fullMask fallback hfuel hvalid hnn hne hfb

/-- Non-negativity and upper-bound guarantees of `shard_masked_l1`: `0 ≤ res ≤ fallback`. -/
theorem shard_masked_l1_bounds (fuel : Nat) (p : Shard_Profile)
    (mask : Vector U64 4) (fallback : I64)
    (hfuel : fuel ≥ 65) (hvalid : ValidShardProfile p) (hnn : NonNegL1 p)
    (hne : 0 < p.cells.size) (hfb : 0 ≤ fallback.toInt) :
    ∃ r, shard_masked_l1 fuel (some p) mask fallback = .ok (r, some p) ∧
      0 ≤ r.toInt ∧ r.toInt ≤ fallback.toInt := by
  refine ⟨Int64.ofInt (min (expectedMaskedL1Sum p mask) fallback.toInt),
    shard_masked_l1_exact fuel p mask fallback hfuel hvalid hnn hne hfb, ?_, ?_⟩
  · have hsum_nn : 0 ≤ expectedMaskedL1Sum p mask := by
      rw [expectedMaskedL1Sum_four_words]
      have h0 := wordMaskedSum_nonneg p hnn 0 (p.mask[0] &&& mask[0]) 64
      have h1 := wordMaskedSum_nonneg p hnn 1 (p.mask[1] &&& mask[1]) 64
      have h2 := wordMaskedSum_nonneg p hnn 2 (p.mask[2] &&& mask[2]) 64
      have h3 := wordMaskedSum_nonneg p hnn 3 (p.mask[3] &&& mask[3]) 64
      omega
    have hfb_hi := (i64_toInt_bounds fallback).2
    rw [i64_ofInt_toInt_eq (by simp [i64MinInt]; omega) (by omega)]
    omega
  · have hsum_nn : 0 ≤ expectedMaskedL1Sum p mask := by
      rw [expectedMaskedL1Sum_four_words]
      have h0 := wordMaskedSum_nonneg p hnn 0 (p.mask[0] &&& mask[0]) 64
      have h1 := wordMaskedSum_nonneg p hnn 1 (p.mask[1] &&& mask[1]) 64
      have h2 := wordMaskedSum_nonneg p hnn 2 (p.mask[2] &&& mask[2]) 64
      have h3 := wordMaskedSum_nonneg p hnn 3 (p.mask[3] &&& mask[3]) 64
      omega
    have hfb_hi := (i64_toInt_bounds fallback).2
    rw [i64_ofInt_toInt_eq (by simp [i64MinInt]; omega) (by omega)]
    omega

/-- Monotonicity in the 256-bit query mask: if `m1 ⊆ m2`, then
    `shard_masked_l1(p, m1, fallback) ≤ shard_masked_l1(p, m2, fallback)`. -/
theorem shard_masked_l1_monotone_mask (fuel : Nat) (p : Shard_Profile)
    (m1 m2 : Vector U64 4) (fallback : I64)
    (hfuel : fuel ≥ 65) (hvalid : ValidShardProfile p) (hnn : NonNegL1 p)
    (hne : 0 < p.cells.size) (hfb : 0 ≤ fallback.toInt) (hsub : MaskSubset m1 m2) :
    ∃ r1 r2,
      shard_masked_l1 fuel (some p) m1 fallback = .ok (r1, some p) ∧
      shard_masked_l1 fuel (some p) m2 fallback = .ok (r2, some p) ∧
      r1.toInt ≤ r2.toInt := by
  refine ⟨Int64.ofInt (min (expectedMaskedL1Sum p m1) fallback.toInt),
    Int64.ofInt (min (expectedMaskedL1Sum p m2) fallback.toInt),
    shard_masked_l1_exact fuel p m1 fallback hfuel hvalid hnn hne hfb,
    shard_masked_l1_exact fuel p m2 fallback hfuel hvalid hnn hne hfb, ?_⟩
  have hmono : expectedMaskedL1Sum p m1 ≤ expectedMaskedL1Sum p m2 :=
    maskedL1SumAux_mono p hnn m1 m2 hsub 256 (Nat.le_refl 256)
  have h1_nn : 0 ≤ expectedMaskedL1Sum p m1 := by
    rw [expectedMaskedL1Sum_four_words]
    have a := wordMaskedSum_nonneg p hnn 0 (p.mask[0] &&& m1[0]) 64
    have b := wordMaskedSum_nonneg p hnn 1 (p.mask[1] &&& m1[1]) 64
    have c := wordMaskedSum_nonneg p hnn 2 (p.mask[2] &&& m1[2]) 64
    have d := wordMaskedSum_nonneg p hnn 3 (p.mask[3] &&& m1[3]) 64
    omega
  have hfb_hi := (i64_toInt_bounds fallback).2
  rw [i64_ofInt_toInt_eq (by simp [i64MinInt]; omega) (by omega),
      i64_ofInt_toInt_eq (by simp [i64MinInt]; omega) (by omega)]
  omega

/-- Monotonicity in `fallback`: if `0 ≤ fb1 ≤ fb2`, then
    `shard_masked_l1(p, mask, fb1) ≤ shard_masked_l1(p, mask, fb2)`. -/
theorem shard_masked_l1_monotone_fallback (fuel : Nat) (p : Shard_Profile)
    (mask : Vector U64 4) (fb1 fb2 : I64)
    (hfuel : fuel ≥ 65) (hvalid : ValidShardProfile p) (hnn : NonNegL1 p)
    (hne : 0 < p.cells.size) (hfb1 : 0 ≤ fb1.toInt) (hle : fb1.toInt ≤ fb2.toInt) :
    ∃ r1 r2,
      shard_masked_l1 fuel (some p) mask fb1 = .ok (r1, some p) ∧
      shard_masked_l1 fuel (some p) mask fb2 = .ok (r2, some p) ∧
      r1.toInt ≤ r2.toInt := by
  refine ⟨Int64.ofInt (min (expectedMaskedL1Sum p mask) fb1.toInt),
    Int64.ofInt (min (expectedMaskedL1Sum p mask) fb2.toInt),
    shard_masked_l1_exact fuel p mask fb1 hfuel hvalid hnn hne hfb1,
    shard_masked_l1_exact fuel p mask fb2 hfuel hvalid hnn hne (by omega), ?_⟩
  have h1_nn : 0 ≤ expectedMaskedL1Sum p mask := by
    rw [expectedMaskedL1Sum_four_words]
    have a := wordMaskedSum_nonneg p hnn 0 (p.mask[0] &&& mask[0]) 64
    have b := wordMaskedSum_nonneg p hnn 1 (p.mask[1] &&& mask[1]) 64
    have c := wordMaskedSum_nonneg p hnn 2 (p.mask[2] &&& mask[2]) 64
    have d := wordMaskedSum_nonneg p hnn 3 (p.mask[3] &&& mask[3]) 64
    omega
  have hfb1_hi := (i64_toInt_bounds fb1).2
  have hfb2_hi := (i64_toInt_bounds fb2).2
  rw [i64_ofInt_toInt_eq (by simp [i64MinInt]; omega) (by omega),
      i64_ofInt_toInt_eq (by simp [i64MinInt]; omega) (by omega)]
  omega

/-- Signed `i64` sum overflow safety proof: on `hugeL1Profile` (two live cells each with
    `l1 = i64MaxInt = 2^63 - 1`, unbounded sum `2^64 - 2`), `uop.sat_add` saturates cleanly
    without wraparound and returns `fallback` for every non-negative `fallback`. -/
theorem shard_masked_l1_no_overflow_huge_l1 (fuel : Nat) (fallback : I64)
    (hfuel : fuel ≥ 65) (hfb : 0 ≤ fallback.toInt) :
    shard_masked_l1 fuel (some hugeL1Profile) fullMask fallback = .ok (fallback, some hugeL1Profile) := by
  have hsz_huge : hugeL1Profile.cells.size = 2 := rfl
  have hvalid : ValidShardProfile hugeL1Profile := by
    refine ⟨by rw [hsz_huge]; decide, ?_⟩
    unfold maskTotalPopcount
    rw [hsz_huge]
    have hmask : hugeL1Profile.mask = #v[(3 : U64), (0 : U64), (0 : U64), (0 : U64)] := rfl
    rw [hmask]
    have hm := maskPopcountBefore_mul64 #v[(3 : U64), (0 : U64), (0 : U64), (0 : U64)] 4 (Nat.le_refl 4)
    rw [show 4 * 64 = 256 from rfl] at hm
    rw [hm]
    decide
  have hnn : NonNegL1 hugeL1Profile := by
    intro i hi
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · change 0 ≤ (Int64.ofInt i64MaxInt).toInt; decide
    · change 0 ≤ (Int64.ofInt i64MaxInt).toInt; decide
  have hex := shard_masked_l1_exact fuel hugeL1Profile fullMask fallback hfuel hvalid hnn
    (by rw [hsz_huge]; omega) hfb
  rw [hex]
  congr 1; apply Prod.ext
  · apply i64_eq_of_toInt_eq
    have hsum : expectedMaskedL1Sum hugeL1Profile fullMask = i64MaxInt + i64MaxInt := by
      rw [expectedMaskedL1Sum_four_words]
      have ha0 : hugeL1Profile.mask[0] &&& fullMask[0] = (3 : U64) := by
        change (3 : U64) &&& (18446744073709551615 : U64) = (3 : U64); decide
      have ha1 : hugeL1Profile.mask[1] &&& fullMask[1] = (0 : U64) := by
        change (0 : U64) &&& (18446744073709551615 : U64) = (0 : U64); decide
      have ha2 : hugeL1Profile.mask[2] &&& fullMask[2] = (0 : U64) := by
        change (0 : U64) &&& (18446744073709551615 : U64) = (0 : U64); decide
      have ha3 : hugeL1Profile.mask[3] &&& fullMask[3] = (0 : U64) := by
        change (0 : U64) &&& (18446744073709551615 : U64) = (0 : U64); decide
      rw [ha0, ha1, ha2, ha3, wordMaskedSum_zero, wordMaskedSum_zero, wordMaskedSum_zero]
      have hw : wordMaskedSum hugeL1Profile 0 (3 : U64) 64 =
          shardCellL1 hugeL1Profile 0 + shardCellL1 hugeL1Profile 1 := by
        have hstep1 := wordMaskedSum_clear_lowest hugeL1Profile 0 (m := (3 : U64)) (by decide)
        have hctz1 : (u64CountTrailingZeros (3 : U64)).toNat = 0 := by decide
        have hrem1 : ((3 : U64) &&& ((3 : U64) - (1 : U64))) = (2 : U64) := by decide
        rw [hctz1, hrem1] at hstep1
        have hstep2 := wordMaskedSum_clear_lowest hugeL1Profile 0 (m := (2 : U64)) (by decide)
        have hctz2 : (u64CountTrailingZeros (2 : U64)).toNat = 1 := by decide
        have hrem2 : ((2 : U64) &&& ((2 : U64) - (1 : U64))) = (0 : U64) := by decide
        rw [hctz2, hrem2, wordMaskedSum_zero] at hstep2
        rw [hstep1, hstep2]
        have hz0 : 0 * 64 + 0 = 0 := rfl
        have hz1 : 0 * 64 + 1 = 1 := rfl
        rw [hz0, hz1]; omega
      rw [hw]
      have hc0 : shardCellL1 hugeL1Profile 0 = i64MaxInt := by
        unfold shardCellL1
        have hrk : maskPopcountBefore hugeL1Profile.mask 0 = 0 := rfl
        simp only [hrk, hsz_huge, show (0 : Nat) < 2 by omega, ↓reduceDIte]
        change (Int64.ofInt i64MaxInt).toInt = i64MaxInt
        decide
      have hc1 : shardCellL1 hugeL1Profile 1 = i64MaxInt := by
        unfold shardCellL1
        have hrk : maskPopcountBefore hugeL1Profile.mask 1 = 1 := by
          have hm : hugeL1Profile.mask = #v[(3 : U64), (0 : U64), (0 : U64), (0 : U64)] := rfl
          rw [hm]; decide
        simp only [hrk, hsz_huge, show (1 : Nat) < 2 by omega, ↓reduceDIte]
        change (Int64.ofInt i64MaxInt).toInt = i64MaxInt
        decide
      rw [hc0, hc1]; omega
    rw [hsum]
    have hfb_hi := (i64_toInt_bounds fallback).2
    have hmin_eq : min (i64MaxInt + i64MaxInt) fallback.toInt = fallback.toInt := by
      have hm_pos : 0 ≤ i64MaxInt := by decide
      omega
    rw [hmin_eq, i64_ofInt_toInt_eq (by simp [i64MinInt]; omega) hfb_hi]
  · rfl

/-- Negative-fallback edge case in unmodified `wcoj_order.odin:40`: when `fallback = -5 < 0`
    and `mask = zeroMask`, the early return `if live == 0 { return 0 }` returns `0 > fallback`,
    breaking `res ≤ fallback`. -/
theorem shard_masked_l1_neg_fallback_zero_mask_edge (fuel : Nat) :
    shard_masked_l1 fuel (some singleCellProfile) zeroMask (-5 : I64) =
      .ok ((0 : I64), some singleCellProfile) :=
  shard_masked_l1_zero_mask fuel singleCellProfile (-5 : I64)
    (by change ((1 : Nat) : Int) ≤ i64MaxInt; decide)
    (by change 0 < (1 : Nat); omega)

/-- Malformed sparse `Shard_Profile` OOB witness: `corruptSparseProfile` sets 2 bits in `mask`
    while providing only 1 cell in `cells`, triggering `.ub "slice index out of bounds"` on shard 1. -/
theorem shard_masked_l1_corrupt_profile_oob :
    shard_masked_l1 10 (some corruptSparseProfile) fullMask (100 : I64) =
      .ub "slice index out of bounds" := by
  have hmask : corruptSparseProfile.mask = #v[(3 : U64), (0 : U64), (0 : U64), (0 : U64)] := rfl
  have hsz : corruptSparseProfile.cells.size = 1 := rfl
  have hlen : sliceLen corruptSparseProfile.cells = .ok (1 : I64) := by
    unfold sliceLen; rw [hsz]; decide
  have hm0 : fixedGetI64 corruptSparseProfile.mask (0 : I64) = .ok (3 : U64) := by rw [hmask]; decide
  have hm1 : fixedGetI64 corruptSparseProfile.mask (1 : I64) = .ok (0 : U64) := by rw [hmask]; decide
  have hm2 : fixedGetI64 corruptSparseProfile.mask (2 : I64) = .ok (0 : U64) := by rw [hmask]; decide
  have hm3 : fixedGetI64 corruptSparseProfile.mask (3 : I64) = .ok (0 : U64) := by rw [hmask]; decide
  have hf0 : fixedGetI64 fullMask (0 : I64) = .ok (18446744073709551615 : U64) := by decide
  have hf1 : fixedGetI64 fullMask (1 : I64) = .ok (18446744073709551615 : U64) := by decide
  have hf2 : fixedGetI64 fullMask (2 : I64) = .ok (18446744073709551615 : U64) := by decide
  have hf3 : fixedGetI64 fullMask (3 : I64) = .ok (18446744073709551615 : U64) := by decide
  have hcell0 : shard_cell_at (some corruptSparseProfile) (0 : I64) =
      .ok (mkL1Cell (10 : I64), some corruptSparseProfile) := by
    have hrk : maskPopcountBefore corruptSparseProfile.mask (0 : I64).toInt.toNat < corruptSparseProfile.cells.size := by
      rw [hsz]; exact Nat.zero_lt_one
    have h := shard_cell_at_exact corruptSparseProfile (0 : I64) (by decide) (by decide) hrk
    exact h
  have hcell1 : shard_cell_at (some corruptSparseProfile) (1 : I64) =
      .ub "slice index out of bounds" := by
    unfold shard_cell_at derefMut
    have hrk := shard_mask_rank_exact corruptSparseProfile.mask (1 : I64) (by decide) (by decide)
    have hrk1 : maskPopcountBefore corruptSparseProfile.mask (1 : I64).toInt.toNat = 1 := by
      rw [hmask]; decide
    rw [hrk1] at hrk
    simp only [hrk, LeadinTheory.result_bind_ok]
    unfold sliceGet
    split
    · rename_i hneg; exfalso
      have : ¬((Int64.ofInt (1 : Nat)).toInt < 0) := by decide
      exact this hneg
    · dsimp only; split
      · rename_i hlt; exfalso
        have h1 : (Int64.ofInt (1 : Nat)).toInt.toNat = 1 := by decide
        omega
      · rfl
  unfold shard_masked_l1
  simp only [derefMut, hlen, hm0, hm1, hm2, hm3, hf0, hf1, hf2, hf3,
    Option.isNone_some, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  have ha3 : ((3 : U64) &&& (18446744073709551615 : U64)) = (3 : U64) := by decide
  have ha0 : ((0 : U64) &&& (18446744073709551615 : U64)) = (0 : U64) := by decide
  have hl0 : fixedGetI64 #v[(3 : U64), (0 : U64), (0 : U64), (0 : U64)] (0 : I64) = .ok (3 : U64) := by decide
  simp only [ha3, ha0, show ((1 : I64) == (0 : I64)) = false by decide,
    Bool.false_eq_true, ↓reduceIte, hl0, show ((3 : U64) == (0 : U64)) = false by decide,
    LeadinTheory.result_bind_ok]
  unfold rangeLoop
  simp only [show (0 : I64).toInt < (4 : I64).toInt by decide,
    show ((4 : I64).toInt - (0 : I64).toInt).toNat = 4 by decide, ↓reduceIte]
  rw [rangeLoopNat.eq_def]; dsimp only
  simp only [show Int64.ofInt (Int64.toInt (0 : I64)) = (0 : I64) from rfl]
  rw [hl0]; simp only [LeadinTheory.result_bind_ok]
  rw [whileLoop.eq_def]; dsimp only
  simp only [LeadinTheory.result_bind_ok,
    show ((3 : U64) != (0 : U64)) = true by decide,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show u64ToI64 (u64CountTrailingZeros (3 : U64)) = (0 : I64) by decide,
    show ((0 : I64) * (64 : I64) + (0 : I64)) = (0 : I64) by decide,
    hcell0,
    show uop_sat_add (0 : I64) (mkL1Cell (10 : I64)).l1 = .ok (10 : I64) by decide,
    show ((3 : U64) &&& ((3 : U64) - (1 : U64))) = (2 : U64) by decide]
  rw [whileLoop.eq_def]; dsimp only
  simp only [LeadinTheory.result_bind_ok,
    show ((2 : U64) != (0 : U64)) = true by decide,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show u64ToI64 (u64CountTrailingZeros (2 : U64)) = (1 : I64) by decide,
    show ((0 : I64) * (64 : I64) + (1 : I64)) = (1 : I64) by decide,
    hcell1]
  rfl

end TinyQueryVerified.Stage21WcojOrderProof
