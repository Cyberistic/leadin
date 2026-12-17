import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21WcojCaptured
import TinyQueryVerified.Stage21WcojSpec
import LeadinTheory

open LeadinTrusted
open TinyQueryVerified.Stage21WcojCaptured
open TinyQueryVerified.Stage21WcojSpec

namespace TinyQueryVerified.Stage21WcojProof

/-! ## Section 1: Elementary `U128`, `I64`, and `Nat.sqrt` lemmas -/

private theorem u128_eq_of_toNat_eq {a b : U128} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b
  congr
  exact BitVec.eq_of_toNat_eq h

private theorem u128_toNat_lt (x : U128) : x.toNat < 2 ^ 128 :=
  x.toBitVec.isLt

private theorem u128_ofNat_toNat (n : Nat) : (U128.ofNat n).toNat = n % 2 ^ 128 := by
  simp [U128.ofNat, U128.toNat]

private theorem u128_ofNat_toNat_of_lt {n : Nat} (h : n < 2 ^ 128) :
    (U128.ofNat n).toNat = n := by
  rw [u128_ofNat_toNat, Nat.mod_eq_of_lt h]

private theorem u128_add_toNat (a b : U128) :
    (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 128 := by
  change (a.toBitVec + b.toBitVec).toNat = (a.toBitVec.toNat + b.toBitVec.toNat) % 2 ^ 128
  exact BitVec.toNat_add a.toBitVec b.toBitVec

private theorem u128_mul_toNat (a b : U128) :
    (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 128 := by
  change (a.toBitVec * b.toBitVec).toNat = (a.toBitVec.toNat * b.toBitVec.toNat) % 2 ^ 128
  exact BitVec.toNat_mul a.toBitVec b.toBitVec

private theorem u128_lt_iff (a b : U128) : (a < b) ↔ a.toNat < b.toNat := by
  change a.toBitVec.ult b.toBitVec = true ↔ a.toBitVec.toNat < b.toBitVec.toNat
  simp [BitVec.ult]

private theorem u128_le_iff (a b : U128) : (a ≤ b) ↔ a.toNat ≤ b.toNat := by
  change a.toBitVec.ule b.toBitVec = true ↔ a.toBitVec.toNat ≤ b.toBitVec.toNat
  simp [BitVec.ule]

private theorem u128_shr_one (x : U128) :
    u128Shr x (1 : U128) = .ok (U128.ofNat (x.toNat / 2)) := by
  have h1 : (1 : U128).toNat = 1 := by decide
  simp only [u128Shr, h1, show ¬(1 ≥ 128) by omega, ↓reduceIte]
  congr 1
  apply u128_eq_of_toNat_eq
  rw [u128_ofNat_toNat_of_lt (by have := u128_toNat_lt x; omega)]
  change (x.toBitVec >>> 1).toNat = x.toBitVec.toNat / 2
  rw [BitVec.toNat_ushiftRight]
  simp [Nat.shiftRight_eq_div_pow]

private theorem u128_div_ok {a b : U128} (hb : b.toNat ≠ 0) :
    u128Div a b = .ok (U128.ofNat (a.toNat / b.toNat)) := by
  have hne : (b == (0 : U128)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    apply hb
    rw [heq]
    decide
  simp [u128Div, hne]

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
  · simp only [hz, ↓reduceIte]
    split <;> omega
  · simp only [hz, ↓reduceIte]
    split <;> omega

private theorem i64_eq_of_toInt_eq {a b : I64} (h : a.toInt = b.toInt) : a = b :=
  Int64.toInt_inj.mp h

private theorem i64_lt_iff (a b : I64) : (a < b) ↔ a.toInt < b.toInt :=
  Int64.lt_iff_toInt_lt

private theorem i64_le_iff (a b : I64) : (a ≤ b) ↔ a.toInt ≤ b.toInt :=
  Int64.le_iff_toInt_le

private theorem i64ToU128_toNat_nonneg {x : I64} (hx : 0 ≤ x.toInt) :
    (i64ToU128 x).toNat = x.toInt.toNat := by
  have hb := i64_toInt_bounds x
  simp only [i64MaxInt] at hb
  change (BitVec.ofInt 128 x.toInt).toNat = x.toInt.toNat
  rw [BitVec.toNat_ofInt]
  have hmod : x.toInt % (2 ^ 128 : Int) = x.toInt :=
    Int.emod_eq_of_lt hx (by omega)
  have hcast : ((2 ^ 128 : Nat) : Int) = (2 ^ 128 : Int) := rfl
  rw [hcast, hmod]

private theorem u128ToI64_toInt_of_le {x : U128} (hx : x.toNat ≤ 2 ^ 63 - 1) :
    (u128ToI64 x).toInt = Int.ofNat x.toNat := by
  unfold u128ToI64
  apply i64_ofInt_toInt_eq
  · simp [i64MinInt]
  · simp [i64MaxInt]; omega

private theorem nat_lt_succ_sqrt (n : Nat) : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
  simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n

private theorem nat_sqrt_le_self (n : Nat) : Nat.sqrt n ≤ n := by
  by_cases h : Nat.sqrt n = 0
  · omega
  · have h1 : Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_trans h1 (Nat.sqrt_le n)

private theorem nat_le_sqrt_of_mul_le {a n : Nat} (h : a * a ≤ n) : a ≤ Nat.sqrt n := by
  by_cases hle : a ≤ Nat.sqrt n
  · exact hle
  · exfalso
    have hgt : Nat.sqrt n + 1 ≤ a := by omega
    have hmul : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a := Nat.mul_le_mul hgt hgt
    have hlt := nat_lt_succ_sqrt n
    omega

private theorem nat_sqrt_lt_of_lt_mul {a n : Nat} (h : n < a * a) : Nat.sqrt n < a := by
  by_cases hlt : Nat.sqrt n < a
  · exact hlt
  · exfalso
    have hge : a ≤ Nat.sqrt n := by omega
    have hmul : a * a ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hge hge
    have hle := Nat.sqrt_le n
    omega

/-! ## Section 2: Newton's method arithmetic for `isqrt_u128` -/

private theorem am_gm_sqrt (n x : Nat) (hx : 0 < x) :
    Nat.sqrt n ≤ (x + n / x) / 2 := by
  have hrr : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  suffices h2 : 2 * Nat.sqrt n ≤ x + n / x by omega
  by_cases hxr : 2 * Nat.sqrt n ≤ x
  · have : 0 ≤ n / x := Nat.zero_le _
    omega
  · have hd : (2 * Nat.sqrt n - x) * x ≤ Nat.sqrt n * Nat.sqrt n := by
      generalize Nat.sqrt n = r at hxr ⊢
      by_cases hle : x ≤ r
      · have hsq : (r - x) * (r - x) + (2 * r - x) * x = r * r := by
          have hr_eq : r = x + (r - x) := by omega
          have h2r_eq : 2 * r - x = x + 2 * (r - x) := by omega
          generalize r - x = d at hr_eq h2r_eq ⊢
          rw [h2r_eq, hr_eq]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
          have hc : d * x = x * d := Nat.mul_comm d x
          omega
        omega
      · have hsq : (x - r) * (x - r) + (2 * r - x) * x = r * r := by
          have h1 : x = r + (x - r) := by omega
          have h2 : 2 * r - x = r - (x - r) := by omega
          have hdr : x - r ≤ r := by omega
          generalize x - r = d at h1 h2 hdr ⊢
          rw [h2, h1, Nat.mul_add, Nat.sub_mul, Nat.sub_mul]
          have ha : d * d ≤ r * d := Nat.mul_le_mul_right d hdr
          have hb : d * r = r * d := Nat.mul_comm d r
          have hc : r * d ≤ r * r := Nat.mul_le_mul_left r hdr
          omega
        omega
    have hdiv : 2 * Nat.sqrt n - x ≤ n / x :=
      (Nat.le_div_iff_mul_le hx).mpr (Nat.le_trans hd hrr)
    omega

private theorem newton_step_no_overflow (n x : Nat)
    (hn : n < 2 ^ 128) (hr : Nat.sqrt n ≤ x) (hx_pos : 0 < x) (hx_hi : x ≤ 2 ^ 127) :
    x + n / x < 2 ^ 128 := by
  by_cases hbig : 2 ^ 64 ≤ x
  · have hmul : n < x * 2 ^ 64 := by
      have : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
      have := Nat.mul_le_mul_right (2 ^ 64) hbig
      omega
    have hdiv : n / x < 2 ^ 64 := Nat.div_lt_of_lt_mul hmul
    omega
  · have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := nat_lt_succ_sqrt n
    have hle : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (x + 1) * (x + 1) :=
      Nat.mul_le_mul (Nat.add_le_add_right hr 1) (Nat.add_le_add_right hr 1)
    have hnx : n < x * (x + 3) := by
      have hexp1 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hexp2 : x * (x + 3) = x * x + 3 * x := by
        rw [Nat.mul_add, Nat.mul_comm x 3]
      omega
    have hdiv : n / x < x + 3 := Nat.div_lt_of_lt_mul hnx
    omega

private theorem newton_step_halves (n x : Nat) (hgt : Nat.sqrt n < x) :
    (x + n / x) / 2 - Nat.sqrt n ≤ (x - Nat.sqrt n) / 2 ∧ (x + n / x) / 2 < x := by
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := nat_lt_succ_sqrt n
  have hmul : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ x * (Nat.sqrt n + 1) :=
    Nat.mul_le_mul_right (Nat.sqrt n + 1) hgt
  have hdiv : n / x < Nat.sqrt n + 1 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hlt hmul)
  omega

private theorem isqrt_init_le_sqrt (n : Nat) (_hn : 3 ≤ n) :
    Nat.sqrt n ≤ n / 2 + 1 := by
  have hrr : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  by_cases hr1 : Nat.sqrt n ≤ 1
  · omega
  · have h2r : 2 * Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_right (Nat.sqrt n) (by omega)
    omega

private theorem isqrt_while_spec (n : U128) (hn3 : 3 ≤ n.toNat) :
    ∀ (k fuel : Nat) (x y : U128),
      Nat.sqrt n.toNat ≤ x.toNat →
      x.toNat ≤ 2 ^ 127 →
      x.toNat - Nat.sqrt n.toNat < 2 ^ k →
      y.toNat = (x.toNat + n.toNat / x.toNat) / 2 →
      k + 1 ≤ fuel →
      @whileLoop (U128 × U128) U128 fuel
        (fun (__cst_3 : U128 × U128) => do
          let (__cst_3_x, __cst_3_y) := __cst_3
          let x : U128 := __cst_3_x
          let y : U128 := __cst_3_y
          pure (y < x))
        (fun (__bst_4 : U128 × U128) => do
          let (__bst_4_x, __bst_4_y) := __bst_4
          let mut x : U128 := __bst_4_x
          let mut y : U128 := __bst_4_y
          let __asgn_5 : U128 := y
          x := __asgn_5
          let __asgn_6 : U128 := (← u128Shr (x + (← u128Div n x)) (1 : U128))
          y := __asgn_6
          return LoopStep.cont (x, y))
        (x, y) =
      .ok (@LoopOut.done (U128 × U128) U128 (U128.ofNat (Nat.sqrt n.toNat),
        U128.ofNat ((Nat.sqrt n.toNat + n.toNat / Nat.sqrt n.toNat) / 2))) := by
  have hr_pos : 1 ≤ Nat.sqrt n.toNat := nat_le_sqrt_of_mul_le (by omega)
  intro k
  induction k with
  | zero =>
    intro fuel x y hr_le _ hdiff hy hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hxr : x.toNat = Nat.sqrt n.toNat := by simp at hdiff; omega
    have hy_ge : x.toNat ≤ y.toNat := by
      rw [hy, hxr]
      exact am_gm_sqrt n.toNat (Nat.sqrt n.toNat) (by omega)
    have hcond : ¬(y < x) := fun h => by have := (u128_lt_iff y x).mp h; omega
    simp only [whileLoop, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
      hcond, decide_false, Bool.not_false, ↓reduceIte]
    congr 2
    apply Prod.ext
    · apply u128_eq_of_toNat_eq
      rw [u128_ofNat_toNat_of_lt (by have := u128_toNat_lt x; omega)]
      exact hxr
    · apply u128_eq_of_toNat_eq
      rw [hy, hxr, u128_ofNat_toNat_of_lt (by rw [← hxr, ← hy]; exact u128_toNat_lt y)]
  | succ k ih =>
    intro fuel x y hr_le hx_hi hdiff hy hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    by_cases hxr : x.toNat = Nat.sqrt n.toNat
    · have hy_ge : x.toNat ≤ y.toNat := by
        rw [hy, hxr]
        exact am_gm_sqrt n.toNat (Nat.sqrt n.toNat) (by omega)
      have hcond : ¬(y < x) := fun h => by have := (u128_lt_iff y x).mp h; omega
      simp only [whileLoop, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
        hcond, decide_false, Bool.not_false, ↓reduceIte]
      congr 2
      apply Prod.ext
      · apply u128_eq_of_toNat_eq
        rw [u128_ofNat_toNat_of_lt (by have := u128_toNat_lt x; omega)]
        exact hxr
      · apply u128_eq_of_toNat_eq
        rw [hy, hxr, u128_ofNat_toNat_of_lt (by rw [← hxr, ← hy]; exact u128_toNat_lt y)]
    · have hgt : Nat.sqrt n.toNat < x.toNat := by omega
      have hhalves := newton_step_halves n.toNat x.toNat hgt
      have hy_lt : y.toNat < x.toNat := by rw [hy]; exact hhalves.2
      have hcond : y < x := (u128_lt_iff y x).mpr hy_lt
      have hy_ge_r : Nat.sqrt n.toNat ≤ y.toNat := by
        rw [hy]; exact am_gm_sqrt n.toNat x.toNat (by omega)
      have hy_pos : y.toNat ≠ 0 := by omega
      have hy_hi : y.toNat ≤ 2 ^ 127 := by omega
      have hno_ovf : y.toNat + n.toNat / y.toNat < 2 ^ 128 :=
        newton_step_no_overflow n.toNat y.toNat (u128_toNat_lt n) hy_ge_r (by omega) hy_hi
      have hdiv_y : u128Div n y = .ok (U128.ofNat (n.toNat / y.toNat)) := u128_div_ok hy_pos
      have hsum_toNat : (y + U128.ofNat (n.toNat / y.toNat)).toNat = y.toNat + n.toNat / y.toNat := by
        rw [u128_add_toNat, u128_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hno_ovf]
      have hshr_y : u128Shr (y + U128.ofNat (n.toNat / y.toNat)) (1 : U128) =
          .ok (U128.ofNat ((y.toNat + n.toNat / y.toNat) / 2)) := by
        rw [u128_shr_one, hsum_toNat]
      simp only [whileLoop, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
        hcond, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdiv_y, hshr_y]
      apply ih f y (U128.ofNat ((y.toNat + n.toNat / y.toNat) / 2))
      · exact hy_ge_r
      · exact hy_hi
      · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      · rw [u128_ofNat_toNat_of_lt (by omega)]
      · omega

/-! ## Section 3: Audited `isqrt_u128` theorems -/

/-- Unconditional exact floor integer square root over ALL `u128` (`fuel ≥ 130`),
    fixing the Stage 21 `n = 2` bug (`wcoj.odin:41-42`). -/
theorem isqrt_u128_exact (fuel : Nat) (n : U128) (hfuel : fuel ≥ 130) :
    isqrt_u128 fuel n = .ok (U128.ofNat (Nat.sqrt n.toNat)) := by
  unfold isqrt_u128
  by_cases hlt2 : n < (2 : U128)
  · have hn2 : n.toNat < 2 := by
      have := (u128_lt_iff n (2 : U128)).mp hlt2
      have h2 : (2 : U128).toNat = 2 := by decide
      omega
    have hsqrt : Nat.sqrt n.toNat = n.toNat := by
      have hcases : n.toNat = 0 ∨ n.toNat = 1 := by omega
      rcases hcases with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
    simp only [hlt2, ↓reduceIte, LeadinTheory.result_pure_eq]
    congr 1
    exact u128_eq_of_toNat_eq (by rw [hsqrt, u128_ofNat_toNat_of_lt (u128_toNat_lt n)])
  · by_cases hlt4 : n < (4 : U128)
    · have hn23 : 2 ≤ n.toNat ∧ n.toNat < 4 := by
        have hge : ¬(n.toNat < (2 : U128).toNat) := fun h => hlt2 ((u128_lt_iff n (2 : U128)).mpr h)
        have hlt := (u128_lt_iff n (4 : U128)).mp hlt4
        have h2 : (2 : U128).toNat = 2 := by decide
        have h4 : (4 : U128).toNat = 4 := by decide
        omega
      have hsqrt : Nat.sqrt n.toNat = 1 := by
        have h1 : 1 ≤ Nat.sqrt n.toNat := nat_le_sqrt_of_mul_le (by omega)
        have h2 : Nat.sqrt n.toNat < 2 := nat_sqrt_lt_of_lt_mul (by omega)
        omega
      simp only [hlt2, hlt4, ↓reduceIte, LeadinTheory.result_pure_eq]
      rw [hsqrt]
      rfl
    · have hn4 : 4 ≤ n.toNat := by
        have hge : ¬(n.toNat < (4 : U128).toNat) := fun h => hlt4 ((u128_lt_iff n (4 : U128)).mpr h)
        have h4 : (4 : U128).toNat = 4 := by decide
        omega
      have hn3 : 3 ≤ n.toNat := by omega
      have hn_lt := u128_toNat_lt n
      have hshr0 : u128Shr n (1 : U128) = .ok (U128.ofNat (n.toNat / 2)) := u128_shr_one n
      let y0 : U128 := U128.ofNat (n.toNat / 2) + (1 : U128)
      have hy0_toNat : y0.toNat = n.toNat / 2 + 1 := by
        change (U128.ofNat (n.toNat / 2) + (1 : U128)).toNat = n.toNat / 2 + 1
        rw [u128_add_toNat, u128_ofNat_toNat_of_lt (by omega)]
        have h1 : (1 : U128).toNat = 1 := by decide
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hy0_lt_n : y0 < n := (u128_lt_iff y0 n).mpr (by omega)
      have hy0_pos : y0.toNat ≠ 0 := by omega
      have hy0_ge_r : Nat.sqrt n.toNat ≤ y0.toNat := by
        rw [hy0_toNat]; exact isqrt_init_le_sqrt n.toNat hn3
      have hy0_hi : y0.toNat ≤ 2 ^ 127 := by omega
      have hno_ovf : y0.toNat + n.toNat / y0.toNat < 2 ^ 128 :=
        newton_step_no_overflow n.toNat y0.toNat hn_lt hy0_ge_r (by omega) hy0_hi
      have hdiv0 : u128Div n y0 = .ok (U128.ofNat (n.toNat / y0.toNat)) := u128_div_ok hy0_pos
      have hsum0 : (y0 + U128.ofNat (n.toNat / y0.toNat)).toNat = y0.toNat + n.toNat / y0.toNat := by
        rw [u128_add_toNat, u128_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hno_ovf]
      have hshr1 : u128Shr (y0 + U128.ofNat (n.toNat / y0.toNat)) (1 : U128) =
          .ok (U128.ofNat ((y0.toNat + n.toNat / y0.toNat) / 2)) := by
        rw [u128_shr_one, hsum0]
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hstep1 :
          @whileLoop (U128 × U128) U128 (f + 1)
            (fun (__cst_3 : U128 × U128) => do
              let (__cst_3_x, __cst_3_y) := __cst_3
              let x : U128 := __cst_3_x
              let y : U128 := __cst_3_y
              pure (y < x))
            (fun (__bst_4 : U128 × U128) => do
              let (__bst_4_x, __bst_4_y) := __bst_4
              let mut x : U128 := __bst_4_x
              let mut y : U128 := __bst_4_y
              let __asgn_5 : U128 := y
              x := __asgn_5
              let __asgn_6 : U128 := (← u128Shr (x + (← u128Div n x)) (1 : U128))
              y := __asgn_6
              return LoopStep.cont (x, y))
            (n, y0) =
          .ok (@LoopOut.done (U128 × U128) U128 (U128.ofNat (Nat.sqrt n.toNat),
            U128.ofNat ((Nat.sqrt n.toNat + n.toNat / Nat.sqrt n.toNat) / 2))) := by
        simp only [whileLoop, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
          hy0_lt_n, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdiv0, hshr1]
        exact isqrt_while_spec n hn3 128 f y0 (U128.ofNat ((y0.toNat + n.toNat / y0.toNat) / 2))
          hy0_ge_r hy0_hi (by omega) (u128_ofNat_toNat_of_lt (by omega)) (by omega)
      simp only [hlt2, hlt4, ↓reduceIte, hshr0, LeadinTheory.result_bind_ok]
      change (do
        let __do_lift ← @whileLoop (U128 × U128) U128 (f + 1) _ _ (n, y0)
        match __do_lift with
        | .ret v => pure v
        | .done p => pure p.1) = _
      rw [hstep1]
      rfl

/-- Unconditional floor square-root defining inequalities `r^2 ≤ n < (r + 1)^2` for ALL `u128`. -/
theorem isqrt_u128_bounds (fuel : Nat) (n : U128) (hfuel : fuel ≥ 130) :
    ∃ r, isqrt_u128 fuel n = .ok r ∧
      r.toNat * r.toNat ≤ n.toNat ∧
      n.toNat < (r.toNat + 1) * (r.toNat + 1) := by
  refine ⟨U128.ofNat (Nat.sqrt n.toNat), isqrt_u128_exact fuel n hfuel, ?_, ?_⟩
  · have hlt : Nat.sqrt n.toNat < 2 ^ 128 := by
      have := nat_sqrt_le_self n.toNat; have := u128_toNat_lt n; omega
    rw [u128_ofNat_toNat_of_lt hlt]
    exact Nat.sqrt_le n.toNat
  · have hlt : Nat.sqrt n.toNat < 2 ^ 128 := by
      have := nat_sqrt_le_self n.toNat; have := u128_toNat_lt n; omega
    rw [u128_ofNat_toNat_of_lt hlt]
    exact nat_lt_succ_sqrt n.toNat

/-- Universal monotonicity of patched `isqrt_u128` across ALL `u128` (fixing the Stage 21
    `isqrt_u128(2) = 2 > 1 = isqrt_u128(3)` violation). -/
theorem isqrt_u128_monotone (fuel : Nat) (a b : U128) (hfuel : fuel ≥ 130) (hle : a ≤ b) :
    ∃ ra rb, isqrt_u128 fuel a = .ok ra ∧ isqrt_u128 fuel b = .ok rb ∧ ra ≤ rb := by
  refine ⟨U128.ofNat (Nat.sqrt a.toNat), U128.ofNat (Nat.sqrt b.toNat),
    isqrt_u128_exact fuel a hfuel, isqrt_u128_exact fuel b hfuel, ?_⟩
  rw [u128_le_iff]
  have ha_lt : Nat.sqrt a.toNat < 2 ^ 128 := by
    have := nat_sqrt_le_self a.toNat; have := u128_toNat_lt a; omega
  have hb_lt : Nat.sqrt b.toNat < 2 ^ 128 := by
    have := nat_sqrt_le_self b.toNat; have := u128_toNat_lt b; omega
  rw [u128_ofNat_toNat_of_lt ha_lt, u128_ofNat_toNat_of_lt hb_lt]
  have hab : a.toNat ≤ b.toNat := (u128_le_iff a b).mp hle
  exact nat_le_sqrt_of_mul_le (Nat.le_trans (Nat.sqrt_le a.toNat) hab)

/-- Exact boundary vectors for patched `isqrt_u128` at `0`, `1`, `2`, `3`, `4`, and `max(u128)`. -/
theorem isqrt_u128_boundary_vectors (fuel : Nat) (hfuel : fuel ≥ 130) :
    isqrt_u128 fuel (0 : U128) = .ok (0 : U128) ∧
    isqrt_u128 fuel (1 : U128) = .ok (1 : U128) ∧
    isqrt_u128 fuel (2 : U128) = .ok (1 : U128) ∧
    isqrt_u128 fuel (3 : U128) = .ok (1 : U128) ∧
    isqrt_u128 fuel (4 : U128) = .ok (2 : U128) ∧
    isqrt_u128 fuel (U128.ofNat u128MaxNat) = .ok (U128.ofNat (2 ^ 64 - 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := isqrt_u128_exact fuel (0 : U128) hfuel
    have hn : (0 : U128).toNat = 0 := by decide
    rw [hn, show Nat.sqrt 0 = 0 from rfl] at h; exact h
  · have h := isqrt_u128_exact fuel (1 : U128) hfuel
    have hn : (1 : U128).toNat = 1 := by decide
    rw [hn, show Nat.sqrt 1 = 1 from rfl] at h; exact h
  · have h := isqrt_u128_exact fuel (2 : U128) hfuel
    have hn : (2 : U128).toNat = 2 := by decide
    rw [hn] at h
    have hsq : Nat.sqrt 2 = 1 := by
      have h1 : 1 ≤ Nat.sqrt 2 := nat_le_sqrt_of_mul_le (by omega)
      have h2 : Nat.sqrt 2 < 2 := nat_sqrt_lt_of_lt_mul (by omega)
      omega
    rw [hsq] at h; exact h
  · have h := isqrt_u128_exact fuel (3 : U128) hfuel
    have hn : (3 : U128).toNat = 3 := by decide
    rw [hn] at h
    have hsq : Nat.sqrt 3 = 1 := by
      have h1 : 1 ≤ Nat.sqrt 3 := nat_le_sqrt_of_mul_le (by omega)
      have h2 : Nat.sqrt 3 < 2 := nat_sqrt_lt_of_lt_mul (by omega)
      omega
    rw [hsq] at h; exact h
  · have h := isqrt_u128_exact fuel (4 : U128) hfuel
    have hn : (4 : U128).toNat = 4 := by decide
    rw [hn] at h
    have hsq : Nat.sqrt 4 = 2 := by
      have h1 : 2 ≤ Nat.sqrt 4 := nat_le_sqrt_of_mul_le (by omega)
      have h2 : Nat.sqrt 4 < 3 := nat_sqrt_lt_of_lt_mul (by omega)
      omega
    rw [hsq] at h; exact h
  · have hmax : (U128.ofNat u128MaxNat).toNat = 2 ^ 128 - 1 := by
      rw [u128_ofNat_toNat_of_lt (by unfold u128MaxNat; omega)]; rfl
    have h := isqrt_u128_exact fuel (U128.ofNat u128MaxNat) hfuel
    rw [hmax] at h
    have hsq : Nat.sqrt (2 ^ 128 - 1) = 2 ^ 64 - 1 := by
      have h1 : 2 ^ 64 - 1 ≤ Nat.sqrt (2 ^ 128 - 1) := nat_le_sqrt_of_mul_le (by decide)
      have h2 : Nat.sqrt (2 ^ 128 - 1) < 2 ^ 64 := nat_sqrt_lt_of_lt_mul (by decide)
      omega
    rwa [hsq] at h

/-! ## Section 4: Audited `isqrt` (`i64`) theorems -/

/-- Unconditional exact floor integer square root over ALL non-negative `i64` (including `n = 2`). -/
theorem isqrt_exact_nonneg (fuel : Nat) (n : I64)
    (hfuel : fuel ≥ 130) (hnn : 0 ≤ n.toInt) :
    isqrt fuel n = .ok (Int64.ofInt (Int.ofNat (Nat.sqrt n.toInt.toNat))) := by
  unfold isqrt
  by_cases hle0 : n ≤ (0 : I64)
  · have hn0 : n.toInt = 0 := by
      have := (i64_le_iff n (0 : I64)).mp hle0
      have h0 : (0 : I64).toInt = 0 := by decide
      omega
    simp only [hle0, ↓reduceIte, LeadinTheory.result_pure_eq]
    congr 1
    apply i64_eq_of_toInt_eq
    rw [hn0]; rfl
  · have hu : (i64ToU128 n).toNat = n.toInt.toNat := i64ToU128_toNat_nonneg hnn
    have hsqrt := isqrt_u128_exact fuel (i64ToU128 n) hfuel
    rw [hu] at hsqrt
    simp only [hle0, ↓reduceIte, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, hsqrt]
    congr 1
    have hbn := i64_toInt_bounds n
    have hsr_le : Nat.sqrt n.toInt.toNat ≤ 2 ^ 63 - 1 := by
      have := nat_sqrt_le_self n.toInt.toNat
      simp only [i64MaxInt] at hbn
      omega
    apply i64_eq_of_toInt_eq
    rw [u128ToI64_toInt_of_le (by rw [u128_ofNat_toNat_of_lt (by omega)]; exact hsr_le)]
    rw [u128_ofNat_toNat_of_lt (by omega)]
    rw [i64_ofInt_toInt_eq (by simp [i64MinInt]) (by simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega)]

/-- Unconditional floor square-root bounds `0 ≤ r`, `r^2 ≤ n < (r + 1)^2` for ALL non-negative `i64`. -/
theorem isqrt_bounds_nonneg (fuel : Nat) (n : I64)
    (hfuel : fuel ≥ 130) (hnn : 0 ≤ n.toInt) :
    ∃ r, isqrt fuel n = .ok r ∧
      0 ≤ r.toInt ∧
      r.toInt * r.toInt ≤ n.toInt ∧
      n.toInt < (r.toInt + 1) * (r.toInt + 1) := by
  have hbn := i64_toInt_bounds n
  have hsr_le : Nat.sqrt n.toInt.toNat ≤ 2 ^ 63 - 1 := by
    have := nat_sqrt_le_self n.toInt.toNat
    simp only [i64MaxInt] at hbn; omega
  have hrt : (Int64.ofInt (Int.ofNat (Nat.sqrt n.toInt.toNat))).toInt =
      Int.ofNat (Nat.sqrt n.toInt.toNat) :=
    i64_ofInt_toInt_eq (by simp [i64MinInt]) (by simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega)
  refine ⟨Int64.ofInt (Int.ofNat (Nat.sqrt n.toInt.toNat)),
    isqrt_exact_nonneg fuel n hfuel hnn, ?_, ?_, ?_⟩
  · rw [hrt]; exact Int.natCast_nonneg _
  · rw [hrt]
    have h1 := Nat.sqrt_le n.toInt.toNat
    have h1i : Int.ofNat (Nat.sqrt n.toInt.toNat * Nat.sqrt n.toInt.toNat) ≤ Int.ofNat n.toInt.toNat :=
      Int.ofNat_le.mpr h1
    have hnn' : Int.ofNat n.toInt.toNat = n.toInt := Int.toNat_of_nonneg hnn
    rw [hnn'] at h1i
    exact h1i
  · rw [hrt]
    have h2 := nat_lt_succ_sqrt n.toInt.toNat
    have h2i : Int.ofNat n.toInt.toNat < Int.ofNat ((Nat.sqrt n.toInt.toNat + 1) * (Nat.sqrt n.toInt.toNat + 1)) :=
      Int.ofNat_lt.mpr h2
    have hnn' : Int.ofNat n.toInt.toNat = n.toInt := Int.toNat_of_nonneg hnn
    rw [hnn'] at h2i
    exact h2i

/-- Fixed Stage 21 `isqrt` negative-input clamping (`wcoj.odin:34`): all `n ≤ 0` clamp cleanly
    to `0` with zero fuel required. -/
theorem isqrt_nonpos_zero (fuel : Nat) (n : I64) (hnp : n.toInt ≤ 0) :
    isqrt fuel n = .ok (0 : I64) := by
  unfold isqrt
  have h0 : (0 : I64).toInt = 0 := by decide
  have hle : n ≤ (0 : I64) := (i64_le_iff n (0 : I64)).mpr (by omega)
  simp [hle, LeadinTheory.result_pure_eq]

/-- Universal non-negativity of patched `isqrt` across ALL `i64` (including `min(i64)`, `-9`, `2`). -/
theorem isqrt_nonneg (fuel : Nat) (n : I64) (hfuel : fuel ≥ 130) :
    ∃ r, isqrt fuel n = .ok r ∧ 0 ≤ r.toInt := by
  by_cases hnp : n.toInt ≤ 0
  · exact ⟨(0 : I64), isqrt_nonpos_zero fuel n hnp, by decide⟩
  · obtain ⟨r, hr, hnn, _, _⟩ := isqrt_bounds_nonneg fuel n hfuel (by omega)
    exact ⟨r, hr, hnn⟩

/-! ## Section 5: Audited `agm_bound_triangle` theorems -/

private theorem sat_mul_pos_ok {a b : I64} (ha : 0 < a.toInt) (hb : 0 < b.toInt) :
    sat_mul a b = .ok (Int64.ofInt (min (a.toInt * b.toInt) i64MaxInt)) := by
  unfold sat_mul i64OverflowMul
  simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  have hp_pos : 0 < a.toInt * b.toInt := Int.mul_pos ha hb
  have hmin : ¬(a.toInt * b.toInt < i64MinInt) := by simp [i64MinInt]; omega
  by_cases hov : a.toInt * b.toInt > i64MaxInt
  · have hmin_eq : min (a.toInt * b.toInt) i64MaxInt = i64MaxInt := by omega
    simp [hov, hmin_eq]
  · have hmin_eq : min (a.toInt * b.toInt) i64MaxInt = a.toInt * b.toInt := by omega
    simp [hov, hmin, hmin_eq]

private theorem odin_min_step (a m : I64) :
    (if a < m then a else m) = Int64.ofInt (min a.toInt m.toInt) := by
  apply i64_eq_of_toInt_eq
  have ha := i64_toInt_bounds a
  have hm := i64_toInt_bounds m
  by_cases h : a < m
  · have hlt := (i64_lt_iff a m).mp h
    simp only [h, ↓reduceIte]
    rw [i64_ofInt_toInt_eq (by omega) (by omega)]
    omega
  · have hge : ¬(a.toInt < m.toInt) := fun hlt => h ((i64_lt_iff a m).mpr hlt)
    simp only [h, ↓reduceIte]
    rw [i64_ofInt_toInt_eq (by omega) (by omega)]
    omega

private theorem fold_three_mins (m0 rs rt st : I64) :
    (if rs < m0 then
       if rt < rs then (if st < rt then Result.ok st else Result.ok rt)
       else (if st < rs then Result.ok st else Result.ok rs)
     else
       if rt < m0 then (if st < rt then Result.ok st else Result.ok rt)
       else (if st < m0 then Result.ok st else Result.ok m0)) =
    .ok (Int64.ofInt (min (min (min m0.toInt rs.toInt) rt.toInt) st.toInt)) := by
  have hm0 := i64_toInt_bounds m0
  have hrs := i64_toInt_bounds rs
  have hrt := i64_toInt_bounds rt
  have hst := i64_toInt_bounds st
  have hmin_eq : (Int64.ofInt (min (min (min m0.toInt rs.toInt) rt.toInt) st.toInt)).toInt =
      min (min (min m0.toInt rs.toInt) rt.toInt) st.toInt :=
    i64_ofInt_toInt_eq (by omega) (by omega)
  by_cases h1 : rs < m0
  · have h1' := (i64_lt_iff _ _).mp h1
    simp only [h1, ↓reduceIte]
    by_cases h2 : rt < rs
    · have h2' := (i64_lt_iff _ _).mp h2
      simp only [h2, ↓reduceIte]
      by_cases h3 : st < rt
      · have h3' := (i64_lt_iff _ _).mp h3
        simp only [h3, ↓reduceIte]; congr 1; apply i64_eq_of_toInt_eq; omega
      · have h3' : ¬(st.toInt < rt.toInt) := fun h => h3 ((i64_lt_iff _ _).mpr h)
        simp only [h3, ↓reduceIte]; congr 1; apply i64_eq_of_toInt_eq; omega
    · have h2' : ¬(rt.toInt < rs.toInt) := fun h => h2 ((i64_lt_iff _ _).mpr h)
      simp only [h2, ↓reduceIte]
      by_cases h3 : st < rs
      · have h3' := (i64_lt_iff _ _).mp h3
        simp only [h3, ↓reduceIte]; congr 1; apply i64_eq_of_toInt_eq; omega
      · have h3' : ¬(st.toInt < rs.toInt) := fun h => h3 ((i64_lt_iff _ _).mpr h)
        simp only [h3, ↓reduceIte]; congr 1; apply i64_eq_of_toInt_eq; omega
  · have h1' : ¬(rs.toInt < m0.toInt) := fun h => h1 ((i64_lt_iff _ _).mpr h)
    simp only [h1, ↓reduceIte]
    by_cases h2 : rt < m0
    · have h2' := (i64_lt_iff _ _).mp h2
      simp only [h2, ↓reduceIte]
      by_cases h3 : st < rt
      · have h3' := (i64_lt_iff _ _).mp h3
        simp only [h3, ↓reduceIte]; congr 1; apply i64_eq_of_toInt_eq; omega
      · have h3' : ¬(st.toInt < rt.toInt) := fun h => h3 ((i64_lt_iff _ _).mpr h)
        simp only [h3, ↓reduceIte]; congr 1; apply i64_eq_of_toInt_eq; omega
    · have h2' : ¬(rt.toInt < m0.toInt) := fun h => h2 ((i64_lt_iff _ _).mpr h)
      simp only [h2, ↓reduceIte]
      by_cases h3 : st < m0
      · have h3' := (i64_lt_iff _ _).mp h3
        simp only [h3, ↓reduceIte]; congr 1; apply i64_eq_of_toInt_eq; omega
      · have h3' : ¬(st.toInt < m0.toInt) := fun h => h3 ((i64_lt_iff _ _).mpr h)
        simp only [h3, ↓reduceIte]; congr 1; apply i64_eq_of_toInt_eq; omega

private theorem int_le_min {a b c : Int} (h1 : a ≤ b) (h2 : a ≤ c) : a ≤ min b c :=
  Int.le_min.mpr ⟨h1, h2⟩

private theorem min_pull_right (x y M : Int) :
    min (min x M) (min y M) = min (min x y) M :=
  Int.le_antisymm
    (int_le_min
      (int_le_min (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
                  (Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _)))
      (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _)))
    (int_le_min
      (int_le_min (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
                  (Int.min_le_right _ _))
      (int_le_min (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _))
                  (Int.min_le_right _ _)))

private theorem min4_cap (a b c d M : Int) :
    min (min (min (min a M) (min b M)) (min c M)) (min d M) =
      min (min (min (min a b) c) d) M := by
  rw [min_pull_right, min_pull_right, min_pull_right]

private theorem min4_cap_left (a b c d M : Int) (h : a ≤ M) :
    min (min (min a (min b M)) (min c M)) (min d M) =
      min (min (min (min a b) c) d) M := by
  rw [← min4_cap a b c d M, Int.min_eq_left h]

private theorem min4_cap_right (a b c d M : Int) (h : M ≤ a) :
    min (min (min M (min b M)) (min c M)) (min d M) =
      min (min (min (min a b) c) d) M := by
  rw [← min4_cap a b c d M, Int.min_eq_right h]

private theorem min_right_comm_int (a b c : Int) : min (min a b) c = min (min a c) b :=
  Int.le_antisymm
    (int_le_min
      (int_le_min (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
                  (Int.min_le_right _ _))
      (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _)))
    (int_le_min
      (int_le_min (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
                  (Int.min_le_right _ _))
      (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _)))

/-- Unconditional exactness of `agm_bound_triangle` across ALL `r, s, t : I64` (`fuel ≥ 130`):
    despite `isqrt_u128(2) = 2`, whenever `r*s*t = 2` one pairwise product is `1`, clamping
    the result back to `1 = ⌊√2⌋`, and both `u128` overflow (`r*s*t ≥ 2^128`) and `sat_mul`
    saturation are handled without wraparound. -/
theorem agm_bound_triangle_exact (fuel : Nat) (r s t : I64) (hfuel : fuel ≥ 130) :
    agm_bound_triangle fuel r s t = .ok (Int64.ofInt (expectedAgmTriangleInt r.toInt s.toInt t.toInt)) := by
  unfold agm_bound_triangle expectedAgmTriangleInt
  by_cases hnonpos : r.toInt ≤ 0 ∨ s.toInt ≤ 0 ∨ t.toInt ≤ 0
  · have hcond : (((r <= (0 : I64)) || (s <= (0 : I64))) || (t <= (0 : I64))) = true := by
      rcases hnonpos with hr | hs | ht
      · have : r ≤ (0 : I64) := (i64_le_iff r (0 : I64)).mpr hr; simp [this]
      · have : s ≤ (0 : I64) := (i64_le_iff s (0 : I64)).mpr hs; simp [this]
      · have : t ≤ (0 : I64) := (i64_le_iff t (0 : I64)).mpr ht; simp [this]
    simp only [hcond, hnonpos, ↓reduceIte, LeadinTheory.result_pure_eq]
    rfl
  · have hr_pos : 0 < r.toInt := by omega
    have hs_pos : 0 < s.toInt := by omega
    have ht_pos : 0 < t.toInt := by omega
    have h0 : (0 : I64).toInt = 0 := by decide
    have hcond : (((r <= (0 : I64)) || (s <= (0 : I64))) || (t <= (0 : I64))) = false := by
      have h1 : ¬(r ≤ (0 : I64)) := fun h => by have := (i64_le_iff r (0 : I64)).mp h; omega
      have h2 : ¬(s ≤ (0 : I64)) := fun h => by have := (i64_le_iff s (0 : I64)).mp h; omega
      have h3 : ¬(t ≤ (0 : I64)) := fun h => by have := (i64_le_iff t (0 : I64)).mp h; omega
      simp [h1, h2, h3]
    have hrs := sat_mul_pos_ok hr_pos hs_pos
    have hrt := sat_mul_pos_ok hr_pos ht_pos
    have hst := sat_mul_pos_ok hs_pos ht_pos
    have hbr := i64_toInt_bounds r
    have hbs := i64_toInt_bounds s
    have hbt := i64_toInt_bounds t
    let rn := r.toInt.toNat
    let sn := s.toInt.toNat
    let tn := t.toInt.toNat
    have hrn_eq : (rn : Int) = r.toInt := Int.toNat_of_nonneg (by omega)
    have hsn_eq : (sn : Int) = s.toInt := Int.toNat_of_nonneg (by omega)
    have htn_eq : (tn : Int) = t.toInt := Int.toNat_of_nonneg (by omega)
    have hrn_le : rn ≤ 2 ^ 63 - 1 := by simp [i64MaxInt] at hbr; omega
    have hsn_le : sn ≤ 2 ^ 63 - 1 := by simp [i64MaxInt] at hbs; omega
    have htn_le : tn ≤ 2 ^ 63 - 1 := by simp [i64MaxInt] at hbt; omega
    have hrn_pos : 0 < rn := by omega
    have hsn_pos : 0 < sn := by omega
    have htn_pos : 0 < tn := by omega
    have hur : (i64ToU128 r).toNat = rn := i64ToU128_toNat_nonneg (by omega)
    have hus : (i64ToU128 s).toNat = sn := i64ToU128_toNat_nonneg (by omega)
    have hut : (i64ToU128 t).toNat = tn := i64ToU128_toNat_nonneg (by omega)
    have hrs_lt : rn * sn < 2 ^ 128 := by
      have : rn * sn ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) := Nat.mul_le_mul hrn_le hsn_le
      have hbound : (2 ^ 63 - 1) * (2 ^ 63 - 1) < 2 ^ 128 := by decide
      omega
    have hrs128_toNat : (i64ToU128 r * i64ToU128 s).toNat = rn * sn := by
      rw [u128_mul_toNat, hur, hus, Nat.mod_eq_of_lt hrs_lt]
    have hdiv_t : u128Div (U128.ofNat u128MaxNat) (i64ToU128 t) =
        .ok (U128.ofNat (u128MaxNat / tn)) := by
      rw [u128_div_ok (by omega)]
      rw [u128_ofNat_toNat_of_lt (by unfold u128MaxNat; omega), hut]
    have hdiv_toNat : (U128.ofNat (u128MaxNat / tn)).toNat = u128MaxNat / tn :=
      u128_ofNat_toNat_of_lt (by unfold u128MaxNat; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
    simp only [hcond, hnonpos, Bool.false_eq_true, ↓reduceIte, hrs, hrt, hst, hdiv_t,
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    have h_rs_toInt : (Int64.ofInt (min (r.toInt * s.toInt) i64MaxInt)).toInt = min (r.toInt * s.toInt) i64MaxInt :=
      i64_ofInt_toInt_eq (by have := Int.mul_pos hr_pos hs_pos; simp [i64MinInt, i64MaxInt]; omega) (by simp [i64MaxInt]; omega)
    have h_rt_toInt : (Int64.ofInt (min (r.toInt * t.toInt) i64MaxInt)).toInt = min (r.toInt * t.toInt) i64MaxInt :=
      i64_ofInt_toInt_eq (by have := Int.mul_pos hr_pos ht_pos; simp [i64MinInt, i64MaxInt]; omega) (by simp [i64MaxInt]; omega)
    have h_st_toInt : (Int64.ofInt (min (s.toInt * t.toInt) i64MaxInt)).toInt = min (s.toInt * t.toInt) i64MaxInt :=
      i64_ofInt_toInt_eq (by have := Int.mul_pos hs_pos ht_pos; simp [i64MinInt, i64MaxInt]; omega) (by simp [i64MaxInt]; omega)
    by_cases hfit : (i64ToU128 r * i64ToU128 s) ≤ U128.ofNat (u128MaxNat / tn)
    · have hfit_nat : rn * sn * tn ≤ u128MaxNat := by
        have hle := (u128_le_iff _ _).mp hfit
        rw [hrs128_toNat, hdiv_toNat] at hle
        exact (Nat.le_div_iff_mul_le htn_pos).mp hle
      have hprod_lt : rn * sn * tn < 2 ^ 128 := by unfold u128MaxNat at hfit_nat; omega
      have hprod_toNat : (i64ToU128 r * i64ToU128 s * i64ToU128 t).toNat = rn * sn * tn := by
        rw [u128_mul_toNat, hrs128_toNat, hut, Nat.mod_eq_of_lt hprod_lt]
      simp only [hfit, ↓reduceIte]
      have hsq := isqrt_u128_exact fuel (i64ToU128 r * i64ToU128 s * i64ToU128 t) hfuel
      rw [hprod_toNat] at hsq
      simp only [hsq, LeadinTheory.result_bind_ok]
      have hroot_lt128 : Nat.sqrt (rn * sn * tn) < 2 ^ 128 := by
        have := nat_sqrt_le_self (rn * sn * tn); omega
      have hroot_toNat : (U128.ofNat (Nat.sqrt (rn * sn * tn))).toNat = Nat.sqrt (rn * sn * tn) :=
        u128_ofNat_toNat_of_lt hroot_lt128
      have hmax_toNat : (i64ToU128 (Int64.ofInt i64MaxInt)).toNat = 2 ^ 63 - 1 := by decide
      by_cases hrl : U128.ofNat (Nat.sqrt (rn * sn * tn)) < i64ToU128 (Int64.ofInt i64MaxInt)
      · have hlt := (u128_lt_iff _ _).mp hrl
        rw [hroot_toNat, hmax_toNat] at hlt
        simp only [hrl, ↓reduceIte]
        rw [fold_three_mins (u128ToI64 (U128.ofNat (Nat.sqrt (rn * sn * tn)))) _ _ _]
        congr 1; congr 1
        rw [u128ToI64_toInt_of_le (by rw [hroot_toNat]; omega), hroot_toNat,
            h_rs_toInt, h_rt_toInt, h_st_toInt]
        have hlt_int : Int.ofNat (Nat.sqrt (r.toInt.toNat * s.toInt.toNat * t.toInt.toNat)) ≤ i64MaxInt := by
          have hlt' : Nat.sqrt (r.toInt.toNat * s.toInt.toNat * t.toInt.toNat) < 2 ^ 63 - 1 := hlt
          simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega
        exact min4_cap_left _ _ _ _ _ hlt_int
      · have hge : ¬((U128.ofNat (Nat.sqrt (rn * sn * tn))).toNat < (i64ToU128 (Int64.ofInt i64MaxInt)).toNat) :=
          fun h => hrl ((u128_lt_iff _ _).mpr h)
        rw [hroot_toNat, hmax_toNat] at hge
        simp only [hrl, ↓reduceIte]
        rw [fold_three_mins (Int64.ofInt i64MaxInt) _ _ _]
        congr 1; congr 1
        rw [i64_ofInt_toInt_eq (by simp [i64MinInt, i64MaxInt]) (by omega),
            h_rs_toInt, h_rt_toInt, h_st_toInt]
        have hge_int : i64MaxInt ≤ Int.ofNat (Nat.sqrt (r.toInt.toNat * s.toInt.toNat * t.toInt.toNat)) := by
          have hge' : ¬(Nat.sqrt (r.toInt.toNat * s.toInt.toNat * t.toInt.toNat) < 2 ^ 63 - 1) := hge
          simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega
        exact min4_cap_right _ _ _ _ _ hge_int
    · have hbig_nat : 2 ^ 128 ≤ rn * sn * tn := by
        have hgt : ¬((i64ToU128 r * i64ToU128 s).toNat ≤ (U128.ofNat (u128MaxNat / tn)).toNat) :=
          fun h => hfit ((u128_le_iff _ _).mpr h)
        rw [hrs128_toNat, hdiv_toNat] at hgt
        have hnot : ¬(rn * sn * tn ≤ u128MaxNat) :=
          fun h => hgt ((Nat.le_div_iff_mul_le htn_pos).mpr h)
        unfold u128MaxNat at hnot; omega
      have hroot_big : 2 ^ 64 ≤ Nat.sqrt (r.toInt.toNat * s.toInt.toNat * t.toInt.toNat) := by
        apply nat_le_sqrt_of_mul_le
        have : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
        have hbig' : 2 ^ 128 ≤ r.toInt.toNat * s.toInt.toNat * t.toInt.toNat := hbig_nat
        omega
      simp only [hfit, ↓reduceIte]
      rw [fold_three_mins (Int64.ofInt i64MaxInt) _ _ _]
      congr 1; congr 1
      rw [i64_ofInt_toInt_eq (by simp [i64MinInt, i64MaxInt]) (by omega),
          h_rs_toInt, h_rt_toInt, h_st_toInt]
      have hge_int : i64MaxInt ≤ Int.ofNat (Nat.sqrt (r.toInt.toNat * s.toInt.toNat * t.toInt.toNat)) := by
        simp only [Int.ofNat_eq_natCast, i64MaxInt]; omega
      exact min4_cap_right _ _ _ _ _ hge_int

/-- Non-negativity and upper-bound guarantees of `agm_bound_triangle`:
    `0 ≤ m`, `m^2 ≤ r*s*t`, and `m ≤ min(r*s, r*t, s*t)` for all positive `r, s, t`. -/
theorem agm_bound_triangle_bounds (fuel : Nat) (r s t : I64) (hfuel : fuel ≥ 130) :
    ∃ m, agm_bound_triangle fuel r s t = .ok m ∧
      0 ≤ m.toInt ∧
      (0 < r.toInt → 0 < s.toInt → 0 < t.toInt →
        m.toInt * m.toInt ≤ r.toInt * s.toInt * t.toInt ∧
        m.toInt ≤ r.toInt * s.toInt ∧
        m.toInt ≤ r.toInt * t.toInt ∧
        m.toInt ≤ s.toInt * t.toInt) := by
  refine ⟨Int64.ofInt (expectedAgmTriangleInt r.toInt s.toInt t.toInt),
    agm_bound_triangle_exact fuel r s t hfuel, ?_, ?_⟩
  · unfold expectedAgmTriangleInt
    by_cases h : r.toInt ≤ 0 ∨ s.toInt ≤ 0 ∨ t.toInt ≤ 0
    · simp only [h, ↓reduceIte]; decide
    · have hr : 0 < r.toInt := by omega
      have hs : 0 < s.toInt := by omega
      have ht : 0 < t.toInt := by omega
      have h1 := Int.mul_pos hr hs
      have h2 := Int.mul_pos hr ht
      have h3 := Int.mul_pos hs ht
      simp only [h, ↓reduceIte]
      have h0_le : (0 : Int) ≤ min (min (min (min (Int.ofNat (Nat.sqrt (r.toInt.toNat * s.toInt.toNat * t.toInt.toNat)))
          (r.toInt * s.toInt)) (r.toInt * t.toInt)) (s.toInt * t.toInt)) i64MaxInt :=
        int_le_min (int_le_min (int_le_min (int_le_min (Int.natCast_nonneg _) (Int.le_of_lt h1))
          (Int.le_of_lt h2)) (Int.le_of_lt h3)) (by decide)
      rw [i64_ofInt_toInt_eq (Int.le_trans (by decide : i64MinInt ≤ 0) h0_le) (Int.min_le_right _ _)]
      exact h0_le
  · intro hr hs ht
    unfold expectedAgmTriangleInt
    have hnot : ¬(r.toInt ≤ 0 ∨ s.toInt ≤ 0 ∨ t.toInt ≤ 0) := by omega
    have h1 := Int.mul_pos hr hs
    have h2 := Int.mul_pos hr ht
    have h3 := Int.mul_pos hs ht
    simp only [hnot, ↓reduceIte]
    let rootNat := Nat.sqrt (r.toInt.toNat * s.toInt.toNat * t.toInt.toNat)
    let mInt := min (min (min (min (Int.ofNat rootNat) (r.toInt * s.toInt)) (r.toInt * t.toInt)) (s.toInt * t.toInt)) i64MaxInt
    have hm_nn : 0 ≤ mInt :=
      int_le_min (int_le_min (int_le_min (int_le_min (Int.natCast_nonneg _) (Int.le_of_lt h1))
        (Int.le_of_lt h2)) (Int.le_of_lt h3)) (by decide)
    rw [i64_ofInt_toInt_eq (Int.le_trans (by decide : i64MinInt ≤ 0) hm_nn) (Int.min_le_right _ _)]
    have hm_le_root : mInt ≤ Int.ofNat rootNat :=
      Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_left _ _)
        (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _)))
    have hm_le_rs : mInt ≤ r.toInt * s.toInt :=
      Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_left _ _)
        (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _)))
    have hm_le_rt : mInt ≤ r.toInt * t.toInt :=
      Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _))
    have hm_le_st : mInt ≤ s.toInt * t.toInt :=
      Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _)
    have hsq_nat : rootNat * rootNat ≤ r.toInt.toNat * s.toInt.toNat * t.toInt.toNat :=
      Nat.sqrt_le _
    have hm_sq : mInt * mInt ≤ Int.ofNat rootNat * Int.ofNat rootNat :=
      Int.mul_le_mul hm_le_root hm_le_root hm_nn (Int.natCast_nonneg _)
    have hprod_eq : Int.ofNat (r.toInt.toNat * s.toInt.toNat * t.toInt.toNat) =
        r.toInt * s.toInt * t.toInt := by
      have hr' : Int.ofNat r.toInt.toNat = r.toInt := Int.toNat_of_nonneg (by omega)
      have hs' : Int.ofNat s.toInt.toNat = s.toInt := Int.toNat_of_nonneg (by omega)
      have ht' : Int.ofNat t.toInt.toNat = t.toInt := Int.toNat_of_nonneg (by omega)
      rw [← hr', ← hs', ← ht']; rfl
    refine ⟨?_, hm_le_rs, hm_le_rt, hm_le_st⟩
    have hsq_int : Int.ofNat rootNat * Int.ofNat rootNat ≤ r.toInt * s.toInt * t.toInt := by
      rw [← hprod_eq]
      exact Int.ofNat_le.mpr hsq_nat
    exact Int.le_trans hm_sq hsq_int

/-- Non-positive inputs immediately return `0` with zero fuel required. -/
theorem agm_bound_triangle_nonpos_zero (fuel : Nat) (r s t : I64)
    (h : r.toInt ≤ 0 ∨ s.toInt ≤ 0 ∨ t.toInt ≤ 0) :
    agm_bound_triangle fuel r s t = .ok (0 : I64) := by
  unfold agm_bound_triangle
  have hcond : (((r <= (0 : I64)) || (s <= (0 : I64))) || (t <= (0 : I64))) = true := by
    rcases h with hr | hs | ht
    · have : r ≤ (0 : I64) := (i64_le_iff r (0 : I64)).mpr hr; simp [this]
    · have : s ≤ (0 : I64) := (i64_le_iff s (0 : I64)).mpr hs; simp [this]
    · have : t ≤ (0 : I64) := (i64_le_iff t (0 : I64)).mpr ht; simp [this]
  simp [hcond, LeadinTheory.result_pure_eq]

/-- Full permutation symmetry of `agm_bound_triangle` in `(r, s, t)`. -/
theorem agm_bound_triangle_symm (fuel : Nat) (r s t : I64) (hfuel : fuel ≥ 130) :
    agm_bound_triangle fuel r s t = agm_bound_triangle fuel s r t ∧
    agm_bound_triangle fuel r s t = agm_bound_triangle fuel r t s := by
  rw [agm_bound_triangle_exact fuel r s t hfuel,
      agm_bound_triangle_exact fuel s r t hfuel,
      agm_bound_triangle_exact fuel r t s hfuel]
  constructor
  · congr 2
    unfold expectedAgmTriangleInt
    by_cases h : r.toInt ≤ 0 ∨ s.toInt ≤ 0 ∨ t.toInt ≤ 0
    · have h' : s.toInt ≤ 0 ∨ r.toInt ≤ 0 ∨ t.toInt ≤ 0 := by omega
      simp [h, h']
    · have h' : ¬(s.toInt ≤ 0 ∨ r.toInt ≤ 0 ∨ t.toInt ≤ 0) := by omega
      simp only [h, h', ↓reduceIte]
      have hp : r.toInt.toNat * s.toInt.toNat * t.toInt.toNat =
          s.toInt.toNat * r.toInt.toNat * t.toInt.toNat := by rw [Nat.mul_comm r.toInt.toNat]
      have hm : r.toInt * s.toInt = s.toInt * r.toInt := Int.mul_comm _ _
      rw [hp, hm, min_right_comm_int (min (Int.ofNat _) _)]
  · congr 2
    unfold expectedAgmTriangleInt
    by_cases h : r.toInt ≤ 0 ∨ s.toInt ≤ 0 ∨ t.toInt ≤ 0
    · have h' : r.toInt ≤ 0 ∨ t.toInt ≤ 0 ∨ s.toInt ≤ 0 := by omega
      simp [h, h']
    · have h' : ¬(r.toInt ≤ 0 ∨ t.toInt ≤ 0 ∨ s.toInt ≤ 0) := by omega
      simp only [h, h', ↓reduceIte]
      have hp : r.toInt.toNat * s.toInt.toNat * t.toInt.toNat =
          r.toInt.toNat * t.toInt.toNat * s.toInt.toNat := by rw [Nat.mul_right_comm]
      have hm : s.toInt * t.toInt = t.toInt * s.toInt := Int.mul_comm _ _
      rw [hp, hm, min_right_comm_int (Int.ofNat _)]

/-- Golden vectors for `agm_bound_triangle`, including `(2, 1, 1) → 1` (masking `isqrt_u128(2) = 2`),
    `(100, 100, 100) → 1000`, `(1000, 1000, 1) → 1000`, and `(i64Max, i64Max, i64Max) → i64Max`. -/
theorem agm_bound_triangle_golden_vectors (fuel : Nat) (hfuel : fuel ≥ 130) :
    agm_bound_triangle fuel (2 : I64) (1 : I64) (1 : I64) = .ok (1 : I64) ∧
    agm_bound_triangle fuel (100 : I64) (100 : I64) (100 : I64) = .ok (1000 : I64) ∧
    agm_bound_triangle fuel (1000 : I64) (1000 : I64) (1 : I64) = .ok (1000 : I64) ∧
    agm_bound_triangle fuel (Int64.ofInt i64MaxInt) (Int64.ofInt i64MaxInt) (Int64.ofInt i64MaxInt) =
      .ok (Int64.ofInt i64MaxInt) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [agm_bound_triangle_exact fuel _ _ _ hfuel]
    congr 1; unfold expectedAgmTriangleInt
    have h2 : (2 : I64).toInt = 2 := by decide
    have h1 : (1 : I64).toInt = 1 := by decide
    rw [h2, h1]
    have hsq : Nat.sqrt (2 * 1 * 1) = 1 := by
      have a := nat_le_sqrt_of_mul_le (a := 1) (n := 2 * 1 * 1) (by omega)
      have b := nat_sqrt_lt_of_lt_mul (a := 2) (n := 2 * 1 * 1) (by omega)
      omega
    have hnot : ¬((2 : Int) ≤ 0 ∨ (1 : Int) ≤ 0 ∨ (1 : Int) ≤ 0) := by omega
    simp only [hnot, ↓reduceIte, show (2 : Int).toNat = 2 from rfl, show (1 : Int).toNat = 1 from rfl,
      hsq, i64MaxInt]
    rfl
  · rw [agm_bound_triangle_exact fuel _ _ _ hfuel]
    congr 1; unfold expectedAgmTriangleInt
    have h100 : (100 : I64).toInt = 100 := by decide
    rw [h100]
    have hsq : Nat.sqrt (100 * 100 * 100) = 1000 := by
      have a := nat_le_sqrt_of_mul_le (a := 1000) (n := 100 * 100 * 100) (by omega)
      have b := nat_sqrt_lt_of_lt_mul (a := 1001) (n := 100 * 100 * 100) (by omega)
      omega
    have hnot : ¬((100 : Int) ≤ 0 ∨ (100 : Int) ≤ 0 ∨ (100 : Int) ≤ 0) := by omega
    simp only [hnot, ↓reduceIte, show (100 : Int).toNat = 100 from rfl, hsq, i64MaxInt]
    rfl
  · rw [agm_bound_triangle_exact fuel _ _ _ hfuel]
    congr 1; unfold expectedAgmTriangleInt
    have h1000 : (1000 : I64).toInt = 1000 := by decide
    have h1 : (1 : I64).toInt = 1 := by decide
    rw [h1000, h1]
    have hsq : Nat.sqrt (1000 * 1000 * 1) = 1000 := by
      have a := nat_le_sqrt_of_mul_le (a := 1000) (n := 1000 * 1000 * 1) (by omega)
      have b := nat_sqrt_lt_of_lt_mul (a := 1001) (n := 1000 * 1000 * 1) (by omega)
      omega
    have hnot : ¬((1000 : Int) ≤ 0 ∨ (1000 : Int) ≤ 0 ∨ (1 : Int) ≤ 0) := by omega
    simp only [hnot, ↓reduceIte, show (1000 : Int).toNat = 1000 from rfl,
      show (1 : Int).toNat = 1 from rfl, hsq, i64MaxInt]
    rfl
  · rw [agm_bound_triangle_exact fuel _ _ _ hfuel]
    congr 1
    unfold expectedAgmTriangleInt
    have hmax : (Int64.ofInt i64MaxInt).toInt = 2 ^ 63 - 1 := by decide
    have hpos : ¬(2 ^ 63 - 1 ≤ (0 : Int) ∨ 2 ^ 63 - 1 ≤ (0 : Int) ∨ 2 ^ 63 - 1 ≤ (0 : Int)) := by omega
    rw [hmax]
    simp only [hpos, ↓reduceIte]
    have htoNat : ((2 ^ 63 - 1 : Int)).toNat = 2 ^ 63 - 1 := by decide
    rw [htoNat]
    have hsq : 2 ^ 63 - 1 ≤ Nat.sqrt ((2 ^ 63 - 1) * (2 ^ 63 - 1) * (2 ^ 63 - 1)) := by
      apply nat_le_sqrt_of_mul_le
      exact Nat.le_mul_of_pos_right _ (by decide)
    have hmul : (2 ^ 63 - 1 : Int) ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) := by decide
    congr 1
    simp only [Int.ofNat_eq_natCast, i64MaxInt]
    omega

/-! ## Section 6: Audited `uf_find_int` theorems -/

private theorem uf_reaches_det {parent : OdinSlice I64} :
    ∀ {d1 d2 x r1 r2 : Nat},
      UFReachesRoot parent x r1 d1 →
      UFReachesRoot parent x r2 d2 →
      r1 = r2 ∧ d1 = d2 := by
  intro d1
  induction d1 with
  | zero =>
    intro d2 x r1 r2 h1 h2
    rcases h1 with ⟨rfl, hr1, hfix1⟩
    cases d2 with
    | zero =>
      rcases h2 with ⟨rfl, _, _⟩
      exact ⟨rfl, rfl⟩
    | succ d2' =>
      rcases h2 with ⟨_, hne, _, _⟩
      exact absurd hfix1 hne
  | succ d1' ih =>
    intro d2 x r1 r2 h1 h2
    rcases h1 with ⟨hx1, hne1, _, hrec1⟩
    cases d2 with
    | zero =>
      rcases h2 with ⟨rfl, _, hfix2⟩
      exact absurd hfix2 hne1
    | succ d2' =>
      rcases h2 with ⟨_, _, _, hrec2⟩
      obtain ⟨hr, hd⟩ := ih hrec1 hrec2
      exact ⟨hr, congrArg Nat.succ hd⟩

private theorem sliceGet_ok_of_lt {α : Type} (arr : OdinSlice α) (idx : I64)
    (hlo : 0 ≤ idx.toInt) (hhi : idx.toInt < arr.size) :
    sliceGet arr idx = .ok (arr[idx.toInt.toNat]'(by omega)) := by
  unfold sliceGet
  split
  · omega
  · dsimp only; split
    · rfl
    · omega

private theorem sliceSet_ok_of_lt {α : Type} (arr : OdinSlice α) (idx : I64) (v : α)
    (hlo : 0 ≤ idx.toInt) (hhi : idx.toInt < arr.size) :
    sliceSet arr idx v = .ok (arr.set idx.toInt.toNat v (by omega)) := by
  unfold sliceSet
  split
  · omega
  · dsimp only; split
    · rfl
    · omega

private theorem path_halving_preserves (parent : OdinSlice I64) (x : Nat)
    (hin : UFInBounds parent) (hx : x < parent.size) :
    let hp1 := hin.2 x hx
    let p2 := parent[parent[x].toInt.toNat]'(by omega)
    let parent' := parent.set x p2 hx
    parent'.size = parent.size ∧
    UFInBounds parent' ∧
    (∀ v rv dv, UFReachesRoot parent v rv dv → ∃ dv', dv' ≤ dv ∧ UFReachesRoot parent' v rv dv') := by
  have hp1 := hin.2 x hx
  have hp1_lt : parent[x].toInt.toNat < parent.size := by omega
  have hp2 := hin.2 parent[x].toInt.toNat hp1_lt
  let p2 := parent[parent[x].toInt.toNat]'hp1_lt
  let parent' := parent.set x p2 hx
  have hsz : parent'.size = parent.size := Array.size_set hx
  have hin' : UFInBounds parent' := by
    refine ⟨by rw [hsz]; exact hin.1, ?_⟩
    intro i hi
    have hi' : i < parent.size := by rw [← hsz]; exact hi
    by_cases hix : i = x
    · subst hix
      change 0 ≤ (parent.set i p2 hx)[i].toInt ∧ (parent.set i p2 hx)[i].toInt < parent'.size
      rw [Array.getElem_set_self, hsz]
      exact hp2
    · have hxi : x ≠ i := fun h => hix h.symm
      change 0 ≤ (parent.set x p2 hx)[i].toInt ∧ (parent.set x p2 hx)[i].toInt < parent'.size
      rw [Array.getElem_set_ne (h := hxi), hsz]
      exact hin.2 i hi'
  refine ⟨hsz, hin', ?_⟩
  have hstrong : ∀ k v rv dv, dv ≤ k → UFReachesRoot parent v rv dv →
      ∃ dv', dv' ≤ dv ∧ UFReachesRoot parent' v rv dv' := by
    intro k
    induction k with
    | zero =>
      intro v rv dv hdk hreach
      have hdv0 : dv = 0 := by omega
      subst hdv0
      rcases hreach with ⟨rfl, hr, hfix⟩
      refine ⟨0, Nat.le_refl 0, rfl, by rw [hsz]; exact hr, ?_⟩
      by_cases hvx : v = x
      · subst hvx
        change (parent.set v p2 hx)[v].toInt = ↑v
        rw [Array.getElem_set_self]
        have hp1_eq : parent[v].toInt.toNat = v := by omega
        change (parent[parent[v].toInt.toNat]'hp1_lt).toInt = ↑v
        simp only [hp1_eq]
        exact hfix
      · have hxv : x ≠ v := fun h => hvx h.symm
        change (parent.set x p2 hx)[v].toInt = ↑v
        rw [Array.getElem_set_ne (h := hxv)]
        exact hfix
    | succ k ih =>
      intro v rv dv hdk hreach
      cases dv with
      | zero =>
        rcases hreach with ⟨rfl, hr, hfix⟩
        refine ⟨0, Nat.le_refl 0, rfl, by rw [hsz]; exact hr, ?_⟩
        by_cases hvx : v = x
        · subst hvx
          change (parent.set v p2 hx)[v].toInt = ↑v
          rw [Array.getElem_set_self]
          have hp1_eq : parent[v].toInt.toNat = v := by omega
          change (parent[parent[v].toInt.toNat]'hp1_lt).toInt = ↑v
          simp only [hp1_eq]
          exact hfix
        · have hxv : x ≠ v := fun h => hvx h.symm
          change (parent.set x p2 hx)[v].toInt = ↑v
          rw [Array.getElem_set_ne (h := hxv)]
          exact hfix
      | succ d =>
        rcases hreach with ⟨hv, hne, hnn, hnext⟩
        by_cases hvx : v = x
        · subst hvx
          cases d with
          | zero =>
            rcases hnext with ⟨hp1_rv, hrv_lt, hrv_fix⟩
            refine ⟨1, Nat.le_refl 1, by rw [hsz]; exact hx, ?_, ?_, ?_⟩
            · change (parent.set v p2 hx)[v].toInt ≠ ↑v
              rw [Array.getElem_set_self]
              change (parent[parent[v].toInt.toNat]'hp1_lt).toInt ≠ ↑v
              simp only [hp1_rv]
              rw [hrv_fix]
              omega
            · change 0 ≤ (parent.set v p2 hx)[v].toInt
              rw [Array.getElem_set_self]; exact hp2.1
            · change UFReachesRoot parent' (parent.set v p2 hx)[v].toInt.toNat rv 0
              rw [Array.getElem_set_self]
              have hp2_eq : p2.toInt.toNat = rv := by
                change (parent[parent[v].toInt.toNat]'hp1_lt).toInt.toNat = rv
                simp only [hp1_rv]; rw [hrv_fix]; omega
              rw [hp2_eq]
              refine ⟨rfl, by rw [hsz]; exact hrv_lt, ?_⟩
              have hvr : v ≠ rv := by omega
              change (parent.set v p2 hx)[rv].toInt = ↑rv
              rw [Array.getElem_set_ne (h := hvr)]
              exact hrv_fix
          | succ d' =>
            rcases hnext with ⟨hp1_lt', hp1_ne, hp2_nn, hnext2⟩
            obtain ⟨dv', hdv'_le, hreach2⟩ := ih p2.toInt.toNat rv d' (by omega) hnext2
            have hp2_ne_v : p2.toInt ≠ v := by
              intro heq
              have hv_eq : p2.toInt.toNat = v := by omega
              have hnext2' : UFReachesRoot parent v rv d' := by
                change UFReachesRoot parent p2.toInt.toNat rv d' at hnext2
                rwa [hv_eq] at hnext2
              have hfull : UFReachesRoot parent v rv (d' + 2) :=
                ⟨hv, hne, hnn, ⟨hp1_lt', hp1_ne, hp2_nn, hnext2⟩⟩
              have hdet := uf_reaches_det hfull hnext2'
              omega
            refine ⟨dv' + 1, by omega, by rw [hsz]; exact hx, ?_, ?_, ?_⟩
            · change (parent.set v p2 hx)[v].toInt ≠ ↑v
              rw [Array.getElem_set_self]; exact hp2_ne_v
            · change 0 ≤ (parent.set v p2 hx)[v].toInt
              rw [Array.getElem_set_self]; exact hp2.1
            · change UFReachesRoot parent' (parent.set v p2 hx)[v].toInt.toNat rv dv'
              rw [Array.getElem_set_self]; exact hreach2
        · obtain ⟨dv', hdv'_le, hreach'⟩ := ih parent[v].toInt.toNat rv d (by omega) hnext
          have hxv : x ≠ v := fun h => hvx h.symm
          refine ⟨dv' + 1, by omega, by rw [hsz]; exact hv, ?_, ?_, ?_⟩
          · change (parent.set x p2 hx)[v].toInt ≠ ↑v
            rw [Array.getElem_set_ne (h := hxv)]; exact hne
          · change 0 ≤ (parent.set x p2 hx)[v].toInt
            rw [Array.getElem_set_ne (h := hxv)]; exact hnn
          · change UFReachesRoot parent' (parent.set x p2 hx)[v].toInt.toNat rv dv'
            rw [Array.getElem_set_ne (h := hxv)]; exact hreach'
  intro v rv dv hreach
  exact hstrong dv v rv dv (Nat.le_refl dv) hreach

private theorem sliceLen_ok_wcoj {α : Type} (arr : OdinSlice α) (hmax : (arr.size : Int) ≤ i64MaxInt) :
    sliceLen arr = .ok (Int64.ofInt arr.size) := by
  unfold sliceLen
  have hnot : ¬((arr.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]

private theorem uf_oob_check_in_bounds (parent : OdinSlice I64) (v : I64)
    (hmax : (parent.size : Int) ≤ i64MaxInt)
    (hlo : 0 ≤ v.toInt) (hhi : v.toInt < parent.size) :
    (if v < (0 : I64) then pure true else (do pure (decide (v >= (← sliceLen parent)))) : Result Bool) =
      Result.ok false := by
  have h0 : (0 : I64).toInt = 0 := by decide
  have hnlt : ¬(v < (0 : I64)) := by
    intro h
    have := (i64_lt_iff v (0 : I64)).mp h
    omega
  have hnge : ¬(v ≥ Int64.ofInt parent.size) := by
    intro h
    have hle : Int64.ofInt parent.size ≤ v := h
    have hle' := (i64_le_iff _ _).mp hle
    have hmin : i64MinInt ≤ (parent.size : Int) := by simp [i64MinInt]
    rw [i64_ofInt_toInt_eq hmin hmax] at hle'
    omega
  simp only [hnlt, ↓reduceIte, sliceLen_ok_wcoj parent hmax, LeadinTheory.result_bind_ok,
    LeadinTheory.result_pure_eq, hnge, decide_false]

private theorem uf_oob_check_out_of_bounds (parent : OdinSlice I64) (v : I64)
    (hmax : (parent.size : Int) ≤ i64MaxInt)
    (hoob : v.toInt < 0 ∨ (parent.size : Int) ≤ v.toInt) :
    (if v < (0 : I64) then pure true else (do pure (decide (v >= (← sliceLen parent)))) : Result Bool) =
      Result.ok true := by
  have h0 : (0 : I64).toInt = 0 := by decide
  by_cases hneg : v.toInt < 0
  · have hlt : v < (0 : I64) := (i64_lt_iff v (0 : I64)).mpr (by omega)
    simp [hlt, LeadinTheory.result_pure_eq]
  · have hge_int : (parent.size : Int) ≤ v.toInt := by omega
    have hnlt : ¬(v < (0 : I64)) := by
      intro h
      have := (i64_lt_iff v (0 : I64)).mp h
      omega
    have hmin : i64MinInt ≤ (parent.size : Int) := by simp [i64MinInt]
    have hge : v ≥ Int64.ofInt parent.size := by
      change Int64.ofInt parent.size ≤ v
      rw [i64_le_iff, i64_ofInt_toInt_eq hmin hmax]
      exact hge_int
    simp only [hnlt, ↓reduceIte, sliceLen_ok_wcoj parent hmax, LeadinTheory.result_bind_ok,
      LeadinTheory.result_pure_eq, hge, decide_true]

private theorem uf_find_range_no_ub :
    ∀ (rem : Nat) (start : Int) (cur : I64) (parent : OdinSlice I64),
      (parent.size : Int) ≤ i64MaxInt →
      0 ≤ cur.toInt →
      cur.toInt < parent.size →
      ∃ res,
        @rangeLoopNat (I64 × OdinSlice I64) (I64 × OdinSlice I64) start rem (cur, parent)
          (fun (__idx_21 : I64) (__bst_22 : I64 × OdinSlice I64) => do
            let (__bst_22_cur, __bst_22_parent) := __bst_22
            let mut cur : I64 := __bst_22_cur
            let mut parent : OdinSlice I64 := __bst_22_parent
            let __init_23 : I64 := (← sliceGet parent cur)
            let mut p : I64 := __init_23
            if (p == cur) then do
              return LoopStep.ret (cur, parent)
            if (← (if (p < (0 : I64)) then pure true else (do pure (decide (p >= (← sliceLen parent)))))) then do
              return LoopStep.ret ((-((1 : I64))), parent)
            let __init_24 : I64 := (← sliceGet parent p)
            let mut gp : I64 := __init_24
            if (← (if (gp < (0 : I64)) then pure true else (do pure (decide (gp >= (← sliceLen parent)))))) then do
              return LoopStep.ret ((-((1 : I64))), parent)
            let __asgn_25 : I64 := gp
            let __idx_26 : I64 := cur
            let __set_27 : OdinSlice I64 := (← sliceSet parent __idx_26 __asgn_25)
            parent := __set_27
            let __asgn_28 : I64 := gp
            cur := __asgn_28
            return LoopStep.cont (cur, parent)) = .ok res ∧
        (match res with
         | .ret (r, p') => p'.size = parent.size ∧ (r = (-1 : I64) ∨ (0 ≤ r.toInt ∧ r.toInt < parent.size))
         | .done (_, p') => p'.size = parent.size) := by
  intro rem
  induction rem with
  | zero =>
    intro start cur parent _ _ _
    exact ⟨.done (cur, parent), rfl, rfl⟩
  | succ k ih =>
    intro start cur parent hmax hlo hhi
    unfold rangeLoopNat
    dsimp only
    let p := parent[cur.toInt.toNat]'(by omega)
    have hget1 : sliceGet parent cur = .ok p := sliceGet_ok_of_lt parent cur hlo hhi
    rw [hget1]
    simp only [LeadinTheory.result_bind_ok]
    by_cases hpeq : p == cur
    · simp only [hpeq, ↓reduceIte, LeadinTheory.result_pure_eq, LeadinTheory.result_bind_ok]
      exact ⟨.ret (cur, parent), rfl, rfl, Or.inr ⟨hlo, hhi⟩⟩
    · simp only [hpeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hp_in : 0 ≤ p.toInt ∧ p.toInt < parent.size
      · rw [uf_oob_check_in_bounds parent p hmax hp_in.1 hp_in.2]
        simp only [LeadinTheory.result_bind_ok, Bool.false_eq_true, ↓reduceIte]
        let gp := parent[p.toInt.toNat]'(by omega)
        have hget2 : sliceGet parent p = .ok gp := sliceGet_ok_of_lt parent p hp_in.1 hp_in.2
        rw [hget2]
        simp only [LeadinTheory.result_bind_ok]
        by_cases hgp_in : 0 ≤ gp.toInt ∧ gp.toInt < parent.size
        · rw [uf_oob_check_in_bounds parent gp hmax hgp_in.1 hgp_in.2]
          simp only [LeadinTheory.result_bind_ok, Bool.false_eq_true, ↓reduceIte]
          let parent1 := parent.set cur.toInt.toNat gp (by omega)
          have hset : sliceSet parent cur gp = .ok parent1 := sliceSet_ok_of_lt parent cur gp hlo hhi
          have hsz1 : parent1.size = parent.size := Array.size_set (by omega)
          rw [hset]
          simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
          obtain ⟨res, hrec, hpost⟩ := ih (start + 1) gp parent1 (by rw [hsz1]; exact hmax) hgp_in.1 (by rw [hsz1]; exact hgp_in.2)
          refine ⟨res, hrec, ?_⟩
          cases res with
          | ret pair =>
            rcases pair with ⟨r, p'⟩
            rw [hsz1] at hpost
            exact hpost
          | done pair =>
            rcases pair with ⟨_, p'⟩
            rw [hsz1] at hpost
            exact hpost
        · have hgp_oob : gp.toInt < 0 ∨ (parent.size : Int) ≤ gp.toInt := by omega
          rw [uf_oob_check_out_of_bounds parent gp hmax hgp_oob]
          simp only [LeadinTheory.result_bind_ok, ↓reduceIte, LeadinTheory.result_pure_eq]
          exact ⟨.ret ((-1 : I64), parent), rfl, rfl, Or.inl rfl⟩
      · have hp_oob : p.toInt < 0 ∨ (parent.size : Int) ≤ p.toInt := by omega
        rw [uf_oob_check_out_of_bounds parent p hmax hp_oob]
        simp only [LeadinTheory.result_bind_ok, ↓reduceIte, LeadinTheory.result_pure_eq]
        exact ⟨.ret ((-1 : I64), parent), rfl, rfl, Or.inl rfl⟩

/-- Universal UB-freedom and total termination (zero fuel!) of patched `uf_find_int` on ALL
    inputs `parent` and `x` — including negative `x`, `x ≥ len(parent)`, empty slices,
    corrupted OOB parent pointers, and cycles! -/
theorem uf_find_int_no_ub (parent : OdinSlice I64) (x : I64)
    (hmax : (parent.size : Int) ≤ i64MaxInt) :
    ∃ r parent',
      uf_find_int parent x = .ok (r, parent') ∧
      parent'.size = parent.size ∧
      (r = (-1 : I64) ∨ (0 ≤ r.toInt ∧ r.toInt < parent.size)) := by
  unfold uf_find_int
  dsimp only
  by_cases hx_in : 0 ≤ x.toInt ∧ x.toInt < parent.size
  · rw [uf_oob_check_in_bounds parent x hmax hx_in.1 hx_in.2]
    simp only [LeadinTheory.result_bind_ok, Bool.false_eq_true, ↓reduceIte,
      sliceLen_ok_wcoj parent hmax]
    unfold rangeLoop
    have h0ti : (0 : I64).toInt = 0 := by decide
    have hmin : i64MinInt ≤ (parent.size : Int) := by simp [i64MinInt]
    have hszti : (Int64.ofInt parent.size).toInt = (parent.size : Int) :=
      i64_ofInt_toInt_eq hmin hmax
    have hpos : (0 : Int) < (parent.size : Int) := by omega
    have htoNat : ((parent.size : Int) - 0).toNat = parent.size := by omega
    simp only [h0ti, hszti, hpos, ↓reduceIte, htoNat]
    obtain ⟨res, hloop, hpost⟩ := uf_find_range_no_ub parent.size 0 x parent hmax hx_in.1 hx_in.2
    cases res with
    | ret pair =>
      rcases pair with ⟨r, p'⟩
      refine ⟨r, p', ?_, hpost.1, hpost.2⟩
      change (do
        let __do_lift ← @rangeLoopNat (I64 × OdinSlice I64) (I64 × OdinSlice I64) 0 parent.size (x, parent) _
        match __do_lift with
        | .ret v => pure v
        | .done p => pure ((-((1 : I64))), p.2)) = .ok (r, p')
      rw [hloop]; rfl
    | done pair =>
      rcases pair with ⟨_, p'⟩
      refine ⟨(-1 : I64), p', ?_, hpost, Or.inl rfl⟩
      change (do
        let __do_lift ← @rangeLoopNat (I64 × OdinSlice I64) (I64 × OdinSlice I64) 0 parent.size (x, parent) _
        match __do_lift with
        | .ret v => pure v
        | .done p => pure ((-((1 : I64))), p.2)) = .ok ((-1 : I64), p')
      rw [hloop]; rfl
  · have hx_oob : x.toInt < 0 ∨ (parent.size : Int) ≤ x.toInt := by omega
    rw [uf_oob_check_out_of_bounds parent x hmax hx_oob]
    simp only [LeadinTheory.result_bind_ok, ↓reduceIte, LeadinTheory.result_pure_eq]
    exact ⟨(-1 : I64), parent, rfl, rfl, Or.inl rfl⟩

/-- Out-of-bounds `x` (`x < 0` or `x ≥ len(parent)`) immediately returns `(-1, parent)`
    without mutating `parent`. -/
theorem uf_find_int_oob_returns_neg1 (parent : OdinSlice I64) (x : I64)
    (hmax : (parent.size : Int) ≤ i64MaxInt)
    (hoob : x.toInt < 0 ∨ (parent.size : Int) ≤ x.toInt) :
    uf_find_int parent x = .ok ((-1 : I64), parent) := by
  unfold uf_find_int
  dsimp only
  rw [uf_oob_check_out_of_bounds parent x hmax hoob]
  simp [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]

private theorem uf_find_range_spec :
    ∀ (d rem : Nat) (start : Int) (parent : OdinSlice I64) (x : I64) (r : Nat),
      UFInBounds parent →
      0 ≤ x.toInt →
      (∃ d0, d0 ≤ d ∧ UFReachesRoot parent x.toInt.toNat r d0) →
      d + 1 ≤ rem →
      ∃ parent',
        @rangeLoopNat (I64 × OdinSlice I64) (I64 × OdinSlice I64) start rem (x, parent)
          (fun (__idx_21 : I64) (__bst_22 : I64 × OdinSlice I64) => do
            let (__bst_22_cur, __bst_22_parent) := __bst_22
            let mut cur : I64 := __bst_22_cur
            let mut parent : OdinSlice I64 := __bst_22_parent
            let __init_23 : I64 := (← sliceGet parent cur)
            let mut p : I64 := __init_23
            if (p == cur) then do
              return LoopStep.ret (cur, parent)
            if (← (if (p < (0 : I64)) then pure true else (do pure (decide (p >= (← sliceLen parent)))))) then do
              return LoopStep.ret ((-((1 : I64))), parent)
            let __init_24 : I64 := (← sliceGet parent p)
            let mut gp : I64 := __init_24
            if (← (if (gp < (0 : I64)) then pure true else (do pure (decide (gp >= (← sliceLen parent)))))) then do
              return LoopStep.ret ((-((1 : I64))), parent)
            let __asgn_25 : I64 := gp
            let __idx_26 : I64 := cur
            let __set_27 : OdinSlice I64 := (← sliceSet parent __idx_26 __asgn_25)
            parent := __set_27
            let __asgn_28 : I64 := gp
            cur := __asgn_28
            return LoopStep.cont (cur, parent)) =
          .ok (@LoopOut.ret (I64 × OdinSlice I64) (I64 × OdinSlice I64) (Int64.ofInt r, parent')) ∧
        parent'.size = parent.size ∧
        UFInBounds parent' ∧
        UFReachesRoot parent' r r 0 ∧
        (∀ v rv dv, UFReachesRoot parent v rv dv → ∃ dv', dv' ≤ dv ∧ UFReachesRoot parent' v rv dv') := by
  intro d
  induction d with
  | zero =>
    intro rem start parent x r hin hx_nn ⟨d0, hd0, hreach⟩ hrem
    obtain ⟨k, rfl⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
    have hd0_zero : d0 = 0 := by omega
    subst hd0_zero
    rcases hreach with ⟨hx_r, hr_lt, hfix⟩
    have hx_lt : x.toInt < parent.size := by omega
    have hget : sliceGet parent x = .ok (parent[x.toInt.toNat]'(by omega)) :=
      sliceGet_ok_of_lt parent x hx_nn hx_lt
    have hpeq : parent[x.toInt.toNat]'(by omega) = x :=
      i64_eq_of_toInt_eq (by simp only [hx_r]; rw [hfix]; omega)
    have hxr_i64 : x = Int64.ofInt r := by
      apply i64_eq_of_toInt_eq
      rw [i64_ofInt_toInt_eq (by simp [i64MinInt]) (by have := hin.1; omega)]
      omega
    refine ⟨parent, ?_, rfl, hin, ⟨rfl, hr_lt, hfix⟩, fun v rv dv h => ⟨dv, Nat.le_refl dv, h⟩⟩
    unfold rangeLoopNat
    dsimp only
    rw [hget]
    simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    rw [hpeq, beq_self_eq_true]
    simp only [↓reduceIte, hxr_i64]
    rfl
  | succ d ih =>
    intro rem start parent x r hin hx_nn ⟨d0, hd0, hreach⟩ hrem
    obtain ⟨k, rfl⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
    cases d0 with
    | zero =>
      rcases hreach with ⟨hx_r, hr_lt, hfix⟩
      have hx_lt : x.toInt < parent.size := by omega
      have hget : sliceGet parent x = .ok (parent[x.toInt.toNat]'(by omega)) :=
        sliceGet_ok_of_lt parent x hx_nn hx_lt
      have hpeq : parent[x.toInt.toNat]'(by omega) = x :=
        i64_eq_of_toInt_eq (by simp only [hx_r]; rw [hfix]; omega)
      have hxr_i64 : x = Int64.ofInt r := by
        apply i64_eq_of_toInt_eq
        rw [i64_ofInt_toInt_eq (by simp [i64MinInt]) (by have := hin.1; omega)]
        omega
      refine ⟨parent, ?_, rfl, hin, ⟨rfl, hr_lt, hfix⟩, fun v rv dv h => ⟨dv, Nat.le_refl dv, h⟩⟩
      unfold rangeLoopNat
      dsimp only
      rw [hget]
      simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      rw [hpeq, beq_self_eq_true]
      simp only [↓reduceIte, hxr_i64]
      rfl
    | succ d0' =>
      rcases hreach with ⟨hx_lt_nat, hne, hp1_nn, hreach1⟩
      have hx_lt : x.toInt < parent.size := by omega
      have hp1_bd := hin.2 x.toInt.toNat hx_lt_nat
      have hp1_lt_nat : parent[x.toInt.toNat].toInt.toNat < parent.size := by omega
      have hp2_bd := hin.2 parent[x.toInt.toNat].toInt.toNat hp1_lt_nat
      let p1 := parent[x.toInt.toNat]'hx_lt_nat
      let p2 := parent[parent[x.toInt.toNat].toInt.toNat]'hp1_lt_nat
      let parent1 := parent.set x.toInt.toNat p2 hx_lt_nat
      have hget1 : sliceGet parent x = .ok p1 :=
        sliceGet_ok_of_lt parent x hx_nn hx_lt
      have hpeq_false : (p1 == x) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        apply hne
        change p1.toInt = ↑x.toInt.toNat
        rw [heq]
        exact (Int.toNat_of_nonneg hx_nn).symm
      have hget2 : sliceGet parent p1 = .ok p2 :=
        sliceGet_ok_of_lt parent p1 hp1_bd.1 hp1_bd.2
      have hset : sliceSet parent x p2 = .ok parent1 :=
        sliceSet_ok_of_lt parent x p2 hx_nn hx_lt
      have hpres := path_halving_preserves parent x.toInt.toNat hin hx_lt_nat
      have hsz1 : parent1.size = parent.size := hpres.1
      have hin1 : UFInBounds parent1 := hpres.2.1
      have hmap1 := hpres.2.2
      have hreach_p2 : ∃ d2, d2 ≤ d ∧ UFReachesRoot parent1 p2.toInt.toNat r d2 := by
        cases d0' with
        | zero =>
          rcases hreach1 with ⟨hp1_r, hr_lt, hfix⟩
          have hp2_r : p2.toInt.toNat = r := by
            change (parent[parent[x.toInt.toNat].toInt.toNat]'hp1_lt_nat).toInt.toNat = r
            simp only [hp1_r]; rw [hfix]; omega
          rw [hp2_r]
          obtain ⟨dv', hdv'_le, hrr'⟩ := hmap1 r r 0 ⟨rfl, hr_lt, hfix⟩
          exact ⟨dv', by omega, hrr'⟩
        | succ d0'' =>
          rcases hreach1 with ⟨_, _, _, hreach2⟩
          obtain ⟨dv', hdv'_le, hrr'⟩ := hmap1 p2.toInt.toNat r d0'' hreach2
          exact ⟨dv', by omega, hrr'⟩
      obtain ⟨parent', hloop', hsz', hin', hroot', hmap2⟩ :=
        ih k (start + 1) parent1 p2 r hin1 hp2_bd.1 hreach_p2 (by omega)
      refine ⟨parent', ?_, by rw [hsz', hsz1], hin', hroot', ?_⟩
      · unfold rangeLoopNat
        dsimp only
        rw [hget1]
        simp only [LeadinTheory.result_bind_ok, hpeq_false, Bool.false_eq_true, ↓reduceIte]
        rw [uf_oob_check_in_bounds parent p1 hin.1 hp1_bd.1 hp1_bd.2]
        simp only [LeadinTheory.result_bind_ok, Bool.false_eq_true, ↓reduceIte, hget2]
        rw [uf_oob_check_in_bounds parent p2 hin.1 hp2_bd.1 hp2_bd.2]
        simp only [LeadinTheory.result_bind_ok, Bool.false_eq_true, ↓reduceIte, hset,
          LeadinTheory.result_pure_eq]
        exact hloop'
      · intro v rv dv hv
        obtain ⟨dv1, hle1, hv1⟩ := hmap1 v rv dv hv
        obtain ⟨dv2, hle2, hv2⟩ := hmap2 v rv dv1 hv1
        exact ⟨dv2, Nat.le_trans hle2 hle1, hv2⟩

/-- Full correctness and path-halving invariants of fuel-free `uf_find_int`: on any well-formed
    union-find forest where `x` reaches root `r` in `d < parent.size` steps,
    `uf_find_int` succeeds without OOB, returns the exact root `r`, preserves array length
    and forest well-formedness, and preserves every node's root (with non-increasing depth). -/
theorem uf_find_int_root_and_invariants (parent : OdinSlice I64)
    (x : I64) (r d : Nat)
    (hin : UFInBounds parent) (hx_nn : 0 ≤ x.toInt)
    (hreach : UFReachesRoot parent x.toInt.toNat r d) (hd : d < parent.size) :
    ∃ parent',
      uf_find_int parent x = .ok (Int64.ofInt r, parent') ∧
      parent'.size = parent.size ∧
      UFInBounds parent' ∧
      UFReachesRoot parent' r r 0 ∧
      (∀ v rv dv, UFReachesRoot parent v rv dv → ∃ dv', dv' ≤ dv ∧ UFReachesRoot parent' v rv dv') := by
  have hx_lt_nat : x.toInt.toNat < parent.size := by
    cases d with
    | zero => rcases hreach with ⟨heq, hr, _⟩; omega
    | succ _ => rcases hreach with ⟨hx, _⟩; exact hx
  have hx_lt : x.toInt < parent.size := by omega
  unfold uf_find_int
  dsimp only
  rw [uf_oob_check_in_bounds parent x hin.1 hx_nn hx_lt]
  simp only [LeadinTheory.result_bind_ok, Bool.false_eq_true, ↓reduceIte, sliceLen_ok_wcoj parent hin.1]
  unfold rangeLoop
  have h0ti : (0 : I64).toInt = 0 := by decide
  have hmin : i64MinInt ≤ (parent.size : Int) := by simp [i64MinInt]
  have hszti : (Int64.ofInt parent.size).toInt = (parent.size : Int) :=
    i64_ofInt_toInt_eq hmin hin.1
  have hpos : (0 : Int) < (parent.size : Int) := by omega
  have htoNat : ((parent.size : Int) - 0).toNat = parent.size := by omega
  simp only [h0ti, hszti, hpos, ↓reduceIte, htoNat]
  obtain ⟨parent', hloop, hsz, hin', hroot', hmap⟩ :=
    uf_find_range_spec d parent.size 0 parent x r hin hx_nn ⟨d, Nat.le_refl d, hreach⟩ (by omega)
  refine ⟨parent', ?_, hsz, hin', hroot', hmap⟩
  change (do
    let __do_lift ← @rangeLoopNat (I64 × OdinSlice I64) (I64 × OdinSlice I64) 0 parent.size (x, parent) _
    match __do_lift with
    | .ret v => pure v
    | .done p => pure ((-((1 : I64))), p.2)) = _
  rw [hloop]
  rfl

/-- At an existing root (`parent[x] = x`), fuel-free `uf_find_int` terminates in 1 step
    leaving `parent` unchanged. -/
theorem uf_find_int_root_fixed (parent : OdinSlice I64) (x : I64)
    (hmax : (parent.size : Int) ≤ i64MaxInt)
    (hlo : 0 ≤ x.toInt) (hx_lt : x.toInt.toNat < parent.size)
    (hfix : parent[x.toInt.toNat]'hx_lt = x) :
    uf_find_int parent x = .ok (x, parent) := by
  unfold uf_find_int
  dsimp only
  have hx_lt_int : x.toInt < parent.size := by omega
  rw [uf_oob_check_in_bounds parent x hmax hlo hx_lt_int]
  simp only [LeadinTheory.result_bind_ok, Bool.false_eq_true, ↓reduceIte, sliceLen_ok_wcoj parent hmax]
  unfold rangeLoop
  have h0ti : (0 : I64).toInt = 0 := by decide
  have hmin : i64MinInt ≤ (parent.size : Int) := by simp [i64MinInt]
  have hszti : (Int64.ofInt parent.size).toInt = (parent.size : Int) :=
    i64_ofInt_toInt_eq hmin hmax
  have hpos : (0 : Int) < (parent.size : Int) := by omega
  have htoNat : ((parent.size : Int) - 0).toNat = parent.size := by omega
  simp only [h0ti, hszti, hpos, ↓reduceIte, htoNat]
  obtain ⟨k, hk⟩ : ∃ k, parent.size = k + 1 := ⟨parent.size - 1, by omega⟩
  rw [hk]
  have hget : sliceGet parent x = .ok (parent[x.toInt.toNat]'hx_lt) :=
    sliceGet_ok_of_lt parent x hlo hx_lt_int
  unfold rangeLoopNat
  dsimp only
  rw [hget]
  simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, hfix, beq_self_eq_true, ↓reduceIte]

/-- Fixed Stage 21 `uf_find_int` OOB & corrupt-parent witnesses (`wcoj.odin:80-95`):
    negative `x = -1`, `x = len(parent)`, corrupt `parent[0] = 5`, and corrupt grandparent `[1, 99]`
    all return `.ok (-1, _)` cleanly instead of triggering `.ub` panics! -/
theorem uf_find_int_oob_and_corrupt_fixed :
    uf_find_int #[(0 : I64), (1 : I64)] (-1 : I64) = .ok ((-1 : I64), #[(0 : I64), (1 : I64)]) ∧
    uf_find_int #[(0 : I64), (1 : I64)] (2 : I64) = .ok ((-1 : I64), #[(0 : I64), (1 : I64)]) ∧
    uf_find_int #[(5 : I64), (1 : I64)] (0 : I64) = .ok ((-1 : I64), #[(5 : I64), (1 : I64)]) ∧
    uf_find_int #[(1 : I64), (99 : I64)] (0 : I64) = .ok ((-1 : I64), #[(1 : I64), (99 : I64)]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end TinyQueryVerified.Stage21WcojProof
