import LeadinTrusted.Semantics
import TinyQueryVerified.Stage19DpccpCaptured
import TinyQueryVerified.Stage19DpccpSpec

open LeadinTrusted
open TinyQueryVerified.Stage19DpccpCaptured
open TinyQueryVerified.Stage19DpccpSpec

namespace TinyQueryVerified.Stage19DpccpProof

-- ---- Bit-level helpers for UInt32 ----

private theorem u32_eq_of_toNat {a b : U32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem testBit_uint32_eq (a b : U32)
    (h : ∀ j < 32, a.toNat.testBit j = b.toNat.testBit j) : a = b := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h i hi

private theorem u32_or_assoc (a b c : U32) : (a ||| b) ||| c = a ||| (b ||| c) := by
  apply testBit_uint32_eq; intro j _
  simp [UInt32.toNat_or, Nat.testBit_or, Bool.or_assoc]

private theorem u32_or_comm (a b : U32) : a ||| b = b ||| a := by
  apply testBit_uint32_eq; intro j _
  simp [UInt32.toNat_or, Nat.testBit_or, Bool.or_comm]

private theorem u32_or_zero (a : U32) : a ||| 0 = a := by
  apply testBit_uint32_eq; intro j _; simp

private theorem u32_zero_or (a : U32) : 0 ||| a = a := by
  apply testBit_uint32_eq; intro j _; simp

private theorem u32_and_not_self (a : U32) : a &&& ~~~a = 0 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem u32_and_not_and_self (a b : U32) : (a &&& ~~~b) &&& b = 0 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem bit_shift_and_one (s : U32) (i : Nat) (hi : i < 32) :
    (((s >>> UInt32.ofNat i) &&& 1) != 0) = s.toNat.testBit i := by
  have hmod32 : (UInt32.ofNat i).toNat % 32 = i := by
    have : (UInt32.ofNat i).toNat = i % 2 ^ 32 := UInt32.toNat_ofNat
    omega
  have hsh : (s >>> UInt32.ofNat i).toNat = s.toNat >>> i := by
    rw [UInt32.toNat_shiftRight, hmod32]
  have hand : ((s >>> UInt32.ofNat i) &&& 1).toNat = (s.toNat >>> i) % 2 := by
    rw [UInt32.toNat_and, hsh]
    change (s.toNat >>> i) &&& 1 = (s.toNat >>> i) % 2
    rw [Nat.and_one_is_mod]
  have htb : s.toNat.testBit i = ((s.toNat >>> i) % 2 != 0) := by
    simp [Nat.testBit]
  rw [htb]
  cases hmod : (s.toNat >>> i) % 2 with
  | zero =>
    have hz : ((s >>> UInt32.ofNat i) &&& 1) = 0 := u32_eq_of_toNat (by rw [hand, hmod]; rfl)
    simp [hz]
  | succ k =>
    have hne : ((s >>> UInt32.ofNat i) &&& 1) ≠ 0 := by
      intro heq
      have := congrArg UInt32.toNat heq
      rw [hand, hmod] at this
      exact Nat.succ_ne_zero k this
    simp [hne]

private theorem u32_and_one_ne_zero (x : U32) :
    ((x &&& 1) != 0) = x.toNat.testBit 0 := by
  have h := bit_shift_and_one x 0 (by omega)
  have h0 : x >>> UInt32.ofNat 0 = x := u32_eq_of_toNat (by simp)
  rw [h0] at h
  exact h

private theorem u32_shiftRight_one_toNat (x : U32) :
    (x >>> (1 : U32)).toNat = x.toNat / 2 := by
  simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

-- ---- `u32CountTrailingZeros` specification ----

private theorem ctz_aux_spec (n : Nat) (hn : n ≤ 32) (x : U32)
    (hx : x.toNat < 2 ^ n) (hne : x ≠ 0) :
    (u32CountTrailingZerosAux x n).toNat < n ∧
    x.toNat.testBit (u32CountTrailingZerosAux x n).toNat = true ∧
    ∀ j < (u32CountTrailingZerosAux x n).toNat, x.toNat.testBit j = false := by
  induction n generalizing x with
  | zero =>
    exfalso
    apply hne
    exact u32_eq_of_toNat (by change x.toNat = 0; omega)
  | succ k ih =>
    unfold u32CountTrailingZerosAux
    rw [u32_and_one_ne_zero]
    by_cases h0 : x.toNat.testBit 0 = true
    · simp only [h0, ↓reduceIte]
      refine ⟨by simp, by simpa using h0, ?_⟩
      intro j hj
      simp at hj
    · have h0f : x.toNat.testBit 0 = false := by
        cases h : x.toNat.testBit 0 <;> simp_all
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : (x >>> 1).toNat < 2 ^ k := by
        rw [u32_shiftRight_one_toNat]
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      have hdiv_ne : (x >>> 1) ≠ 0 := by
        intro hz
        apply hne
        apply u32_eq_of_toNat
        have hz' : x.toNat / 2 = 0 := by
          have := congrArg UInt32.toNat hz
          rw [u32_shiftRight_one_toNat] at this
          simpa using this
        have hmod : x.toNat % 2 = 0 := by
          simp [Nat.testBit] at h0f
          exact h0f
        change x.toNat = 0
        omega
      obtain ⟨hlt, hbit, hlow⟩ := ih (by omega) (x >>> 1) hdiv_lt hdiv_ne
      have hadd : ((1 : U32) + u32CountTrailingZerosAux (x >>> 1) k).toNat =
          1 + (u32CountTrailingZerosAux (x >>> 1) k).toNat := by
        rw [UInt32.toNat_add]
        have h1 : (1 : U32).toNat = 1 := rfl
        rw [h1]
        have hlt32 : 1 + (u32CountTrailingZerosAux (x >>> 1) k).toNat < 2 ^ 32 := by omega
        exact Nat.mod_eq_of_lt hlt32
      rw [hadd]
      refine ⟨by omega, ?_, ?_⟩
      · have htb : x.toNat.testBit (1 + (u32CountTrailingZerosAux (x >>> 1) k).toNat) =
            (x.toNat / 2).testBit (u32CountTrailingZerosAux (x >>> 1) k).toNat := by
          rw [Nat.add_comm]
          exact Nat.testBit_succ x.toNat _
        rw [htb, ← u32_shiftRight_one_toNat]
        exact hbit
      · intro j hj
        cases j with
        | zero => exact h0f
        | succ j' =>
          rw [Nat.testBit_succ, ← u32_shiftRight_one_toNat]
          exact hlow j' (by omega)

private theorem ctz_aux_eq_of_lt (m n : Nat) (hmn : m ≤ n) (hn : n ≤ 32)
    (x : U32) (hx : x.toNat < 2 ^ m) (hne : x ≠ 0) :
    u32CountTrailingZerosAux x n = u32CountTrailingZerosAux x m := by
  induction m generalizing n x with
  | zero =>
    exfalso
    apply hne
    exact u32_eq_of_toNat (by change x.toNat = 0; omega)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n' =>
      unfold u32CountTrailingZerosAux
      rw [u32_and_one_ne_zero]
      by_cases h0 : x.toNat.testBit 0 = true
      · simp [h0]
      · have h0f : x.toNat.testBit 0 = false := by
          cases h : x.toNat.testBit 0 <;> simp_all
        simp only [h0f, Bool.false_eq_true, ↓reduceIte]
        have hdiv_lt : (x >>> 1).toNat < 2 ^ k := by
          rw [u32_shiftRight_one_toNat]
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
          omega
        have hdiv_ne : (x >>> 1) ≠ 0 := by
          intro hz
          apply hne
          apply u32_eq_of_toNat
          have hz' : x.toNat / 2 = 0 := by
            have := congrArg UInt32.toNat hz
            rw [u32_shiftRight_one_toNat] at this
            simpa using this
          have hmod : x.toNat % 2 = 0 := by
            simp [Nat.testBit] at h0f
            exact h0f
          change x.toNat = 0
          omega
        rw [ih n' (by omega) (by omega) (x >>> 1) hdiv_lt hdiv_ne]

private theorem ctz_spec_lt18 (x : U32) (hx : x.toNat < 2 ^ 18) (hne : x ≠ 0) :
    (u32CountTrailingZeros x).toNat < 18 ∧
    x.toNat.testBit (u32CountTrailingZeros x).toNat = true ∧
    ∀ j < (u32CountTrailingZeros x).toNat, x.toNat.testBit j = false := by
  unfold u32CountTrailingZeros
  rw [ctz_aux_eq_of_lt 18 32 (by omega) (by omega) x hx hne]
  exact ctz_aux_spec 18 (by omega) x hx hne

-- ---- Brian Kernighan `m &&& (m - 1)` clears lowest set bit ----

private theorem mod_pow_two_zero_of_low_bits (m k : Nat)
    (hlow : ∀ j < k, m.testBit j = false) :
    m % 2 ^ k = 0 := by
  induction k generalizing m with
  | zero => exact Nat.mod_one m
  | succ k' ih =>
    have h0 : m % 2 = 0 := by
      have := hlow 0 (by omega)
      simp [Nat.testBit] at this
      exact this
    have hdiv : (m / 2) % 2 ^ k' = 0 := by
      apply ih
      intro j hj
      have := hlow (j + 1) (by omega)
      rwa [Nat.testBit_succ] at this
    have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ]; omega
    rw [hpow]
    have hmul : m = 2 * (m / 2) := by omega
    have hdiv2 : m / 2 = (m / 2 / 2 ^ k') * 2 ^ k' := by
      have := Nat.div_add_mod (m / 2) (2 ^ k')
      rw [hdiv, Nat.add_zero, Nat.mul_comm] at this
      exact this.symm
    have hm2 : m = (m / 2 / 2 ^ k') * (2 * 2 ^ k') := by
      calc m = 2 * (m / 2) := hmul
        _ = 2 * ((m / 2 / 2 ^ k') * 2 ^ k') := congrArg (2 * ·) hdiv2
        _ = (m / 2 / 2 ^ k') * (2 * 2 ^ k') := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 (m / 2 / 2 ^ k'), Nat.mul_assoc]
    rw [hm2, Nat.mul_mod_left]

private theorem bk_sub_and_eq (m : U32) (k : Nat) (hk : k < 32)
    (hbit : m.toNat.testBit k = true)
    (hlow : ∀ j < k, m.toNat.testBit j = false) :
    ∀ j < 32, (m &&& (m - 1)).toNat.testBit j =
      (if j = k then false else m.toNat.testBit j) := by
  have hm_pos : 0 < m.toNat := Nat.pos_of_ne_zero fun hz => by
    rw [hz] at hbit
    simp at hbit
  have hsub : (m - 1).toNat = m.toNat - 1 := by
    have hle : (1 : U32) ≤ m := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ m.toNat; omega)
    exact UInt32.toNat_sub_of_le m 1 hle
  have hmod : m.toNat % 2 ^ k = 0 := mod_pow_two_zero_of_low_bits m.toNat k hlow
  have hq_odd : (m.toNat / 2 ^ k) % 2 = 1 := by
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow] at hbit
    omega
  have hm_decomp : m.toNat = (m.toNat / 2 ^ k) * 2 ^ k := by
    have := Nat.div_add_mod m.toNat (2 ^ k)
    rw [hmod, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  have hsub_decomp : (m.toNat - 1) = (m.toNat / 2 ^ k - 1) * 2 ^ k + (2 ^ k - 1) := by
    have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hq_pos : 1 ≤ m.toNat / 2 ^ k := by
      cases h : m.toNat / 2 ^ k with
      | zero => rw [h] at hq_odd; simp at hq_odd
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hsplit : (m.toNat / 2 ^ k) * 2 ^ k = (m.toNat / 2 ^ k - 1) * 2 ^ k + 2 ^ k := by
      cases hq : m.toNat / 2 ^ k with
      | zero => omega
      | succ q' => simp [Nat.succ_mul]
    have h1 : m.toNat = (m.toNat / 2 ^ k - 1) * 2 ^ k + 2 ^ k := hm_decomp.trans hsplit
    omega
  intro j hj
  rw [UInt32.toNat_and, Nat.testBit_and, hsub]
  by_cases hlt : j < k
  · have hjm : m.toNat.testBit j = false := hlow j hlt
    have hjne : j ≠ k := by omega
    simp [hjm, hjne]
  · by_cases heq : j = k
    · subst heq
      have hsub_bit : (m.toNat - 1).testBit j = false := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (m.toNat - 1) / 2 ^ j = m.toNat / 2 ^ j - 1 := by
          rw [hsub_decomp]
          have h2pos : 0 < 2 ^ j := Nat.two_pow_pos j
          have hlt2 : 2 ^ j - 1 < 2 ^ j := by omega
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2pos, Nat.div_eq_of_lt hlt2, Nat.zero_add]
        rw [hdiv]
        have : (m.toNat / 2 ^ j - 1) % 2 = 0 := by omega
        simp [this]
      simp [hsub_bit]
    · have hgt : k < j := by omega
      have hsub_div : (m.toNat - 1) / 2 ^ j = m.toNat / 2 ^ j := by
        have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have h1 : (m.toNat - 1) / 2 ^ k = m.toNat / 2 ^ k - 1 := by
          rw [hsub_decomp, Nat.add_comm, Nat.add_mul_div_right _ _ h2k_pos,
              Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k), Nat.zero_add]
        rw [h1]
        have heven : 2 ∣ 2 ^ (j - k) := by
          cases hd : j - k with
          | zero => omega
          | succ d' =>
            rw [Nat.pow_succ]
            exact ⟨2 ^ d', by omega⟩
        obtain ⟨c, hc⟩ := heven
        have hc_pos : 0 < 2 * c := by
          have : 0 < 2 ^ (j - k) := Nat.two_pow_pos (j - k)
          omega
        have hq_mod : (m.toNat / 2 ^ k) % (2 * c) ≥ 1 := by
          have := Nat.mod_mod_of_dvd (m.toNat / 2 ^ k) (⟨c, rfl⟩ : 2 ∣ 2 * c)
          omega
        rw [hc]
        let q := m.toNat / 2 ^ k
        have hqm : q = (q / (2 * c)) * (2 * c) + q % (2 * c) := by
          have := Nat.div_add_mod q (2 * c); rw [Nat.mul_comm] at this; exact this.symm
        have hrem_lt : q % (2 * c) < 2 * c := Nat.mod_lt q hc_pos
        have hqm1 : q - 1 = (q % (2 * c) - 1) + (q / (2 * c)) * (2 * c) := by
          have h1 : 1 ≤ q % (2 * c) := hq_mod
          calc q - 1 = ((q / (2 * c)) * (2 * c) + q % (2 * c)) - 1 := congrArg (· - 1) hqm
            _ = (q / (2 * c)) * (2 * c) + (q % (2 * c) - 1) := Nat.add_sub_assoc h1 _
            _ = (q % (2 * c) - 1) + (q / (2 * c)) * (2 * c) := Nat.add_comm _ _
        change (q - 1) / (2 * c) = q / (2 * c)
        rw [hqm1, Nat.add_mul_div_right _ _ hc_pos,
            Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrem_lt), Nat.zero_add]
      have hsub_bit : (m.toNat - 1).testBit j = m.toNat.testBit j := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hsub_div]
      simp [heq, hsub_bit]

private theorem bk_toNat_lt (m : U32) (hne : m ≠ 0) :
    (m &&& (m - 1)).toNat < m.toNat := by
  have hm_pos : 0 < m.toNat := Nat.pos_of_ne_zero fun hz =>
    hne (u32_eq_of_toNat (by change m.toNat = 0; exact hz))
  have hsub : (m - 1).toNat = m.toNat - 1 := by
    have hle : (1 : U32) ≤ m := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ m.toNat; omega)
    exact UInt32.toNat_sub_of_le m 1 hle
  rw [UInt32.toNat_and, hsub]
  have hle : m.toNat &&& (m.toNat - 1) ≤ m.toNat - 1 := Nat.and_le_right
  omega

-- ---- Popcount helpers ----

private theorem popcount32Aux_eq_count (x : U32) (n : Nat) (hn : n ≤ 32) :
    popcount32Aux x n =
      (List.range n).foldl (fun acc j => acc + if x.toNat.testBit j then 1 else 0) 0 := by
  suffices ∀ (k : Nat) (shift : Nat), k + shift ≤ 32 →
      popcount32Aux (x >>> UInt32.ofNat shift) k =
        (List.range k).foldl (fun acc j => acc + if x.toNat.testBit (shift + j) then 1 else 0) 0 by
    have h := this n 0 (by omega)
    have h0 : x >>> UInt32.ofNat 0 = x := u32_eq_of_toNat (by simp)
    rw [h0] at h
    simpa using h
  intro k
  induction k with
  | zero => intro shift _; simp [popcount32Aux]
  | succ k ih =>
    intro shift hle
    unfold popcount32Aux
    rw [bit_shift_and_one x shift (by omega)]
    cases k with
    | zero =>
      simp [popcount32Aux]
    | succ k' =>
      have hsh : (x >>> UInt32.ofNat shift) >>> (1 : U32) = x >>> UInt32.ofNat (shift + 1) := by
        apply u32_eq_of_toNat
        have hs1 : (UInt32.ofNat shift).toNat = shift := by
          simp [UInt32.ofNat, UInt32.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : shift < 2 ^ 32)]
        have hs2 : (UInt32.ofNat (shift + 1)).toNat = shift + 1 := by
          simp [UInt32.ofNat, UInt32.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : shift + 1 < 2 ^ 32)]
        rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, hs1, hs2]
        have hm1 : shift % 32 = shift := Nat.mod_eq_of_lt (by omega)
        have hm2 : (shift + 1) % 32 = shift + 1 := Nat.mod_eq_of_lt (by omega)
        have h1 : (1 : U32).toNat % 32 = 1 := rfl
        rw [hm1, hm2, h1, Nat.shiftRight_add]
      rw [hsh, ih (shift + 1) (by omega)]
      conv => rhs; rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      have hgen : ∀ (l : List Nat) (a b : Nat),
          l.foldl (fun acc j => acc + if x.toNat.testBit (shift + (j + 1)) then 1 else 0) (a + b) =
          a + l.foldl (fun acc j => acc + if x.toNat.testBit (shift + 1 + j) then 1 else 0) b := by
        intro l
        induction l with
        | nil => intro a b; rfl
        | cons hd tl iht =>
          intro a b
          simp only [List.foldl_cons]
          have hidx : shift + (hd + 1) = shift + 1 + hd := by omega
          rw [hidx, Nat.add_assoc]
          exact iht a (b + if x.toNat.testBit (shift + 1 + hd) then 1 else 0)
      have hstep := hgen (List.range (k' + 1)) (if x.toNat.testBit shift = true then 1 else 0) 0
      simpa [Nat.zero_add] using hstep.symm

private theorem foldl_count_bit_clear (m m' : U32) (k : Nat)
    (hbit : m.toNat.testBit k = true)
    (heq : ∀ j < 32, m'.toNat.testBit j = if j = k then false else m.toNat.testBit j) :
    ∀ n ≤ 32, k < n →
      (List.range n).foldl (fun acc j => acc + if m.toNat.testBit j then 1 else 0) 0 =
      (List.range n).foldl (fun acc j => acc + if m'.toNat.testBit j then 1 else 0) 0 + 1 := by
  intro n
  induction n with
  | zero => intro _ hkn; omega
  | succ n ih =>
    intro hle hkn
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hkeq : k = n
    · subst hkeq
      have hsame : (List.range k).foldl (fun acc j => acc + if m.toNat.testBit j then 1 else 0) 0 =
          (List.range k).foldl (fun acc j => acc + if m'.toNat.testBit j then 1 else 0) 0 := by
        have hgen : ∀ (l : List Nat) (a : Nat), (∀ j ∈ l, j < k) →
            l.foldl (fun acc j => acc + if m.toNat.testBit j then 1 else 0) a =
            l.foldl (fun acc j => acc + if m'.toNat.testBit j then 1 else 0) a := by
          intro l
          induction l with
          | nil => intro a _; rfl
          | cons hd tl iht =>
            intro a hall
            have hlt : hd < k := hall hd (by simp)
            have hne : hd ≠ k := by omega
            have hb : m'.toNat.testBit hd = m.toNat.testBit hd := by
              rw [heq hd (by omega)]; simp [hne]
            simp only [List.foldl_cons, hb]
            exact iht _ (fun j hj => hall j (by simp [hj]))
        exact hgen (List.range k) 0 (fun j hj => List.mem_range.mp hj)
      have hmk' : m'.toNat.testBit k = false := by
        rw [heq k (by omega)]; simp
      rw [hsame, hbit, hmk']
      simp
    · have hlt : k < n := by omega
      have hne : n ≠ k := by omega
      have hb : m'.toNat.testBit n = m.toNat.testBit n := by
        rw [heq n (by omega)]; simp [hne]
      rw [ih (by omega) hlt, hb]
      cases m.toNat.testBit n <;> simp <;> omega

private theorem popcount32_bk (m : U32) (hx : m.toNat < 2 ^ 18) (hne : m ≠ 0) :
    popcount32 m = popcount32 (m &&& (m - 1)) + 1 := by
  obtain ⟨hlt, hbit, hlow⟩ := ctz_spec_lt18 m hx hne
  have heq := bk_sub_and_eq m (u32CountTrailingZeros m).toNat (by omega) hbit hlow
  unfold popcount32
  rw [popcount32Aux_eq_count m 32 (by omega), popcount32Aux_eq_count (m &&& (m - 1)) 32 (by omega)]
  exact foldl_count_bit_clear m (m &&& (m - 1)) (u32CountTrailingZeros m).toNat hbit heq 32 (by omega) (by omega)

private theorem popcount32_le_18 (m : U32) (hx : m.toNat < 2 ^ 18) :
    popcount32 m ≤ 18 := by
  unfold popcount32
  rw [popcount32Aux_eq_count m 32 (by omega)]
  have hgen : ∀ n ≤ 32,
      (List.range n).foldl (fun acc j => acc + if m.toNat.testBit j then 1 else 0) 0 ≤ min n 18 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hle
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      by_cases hn18 : n < 18
      · split <;> omega
      · have hbit : m.toNat.testBit n = false := by
          have hpow : 2 ^ 18 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
          have hdiv : m.toNat / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        simp only [hbit, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
  have h32 := hgen 32 (by omega)
  omega

-- ---- Properties of `rawNeighbors` and `mnNeighbors` ----

private theorem rawNeighborsAux_zero (adj : Vector U32 18) (n : Nat) :
    rawNeighborsAux adj 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    unfold rawNeighborsAux
    rw [ih]
    split
    · simp
    · rfl

private theorem rawNeighbors_zero (adj : Vector U32 18) :
    rawNeighbors adj 0 = 0 :=
  rawNeighborsAux_zero adj 18

private theorem rawNeighborsAux_bit_clear (adj : Vector U32 18) (m m' : U32) (k : Nat)
    (hk : k < 18) (hbit : m.toNat.testBit k = true)
    (heq : ∀ j < 18, m'.toNat.testBit j = if j = k then false else m.toNat.testBit j) :
    ∀ n ≤ 18,
      rawNeighborsAux adj m n =
        if k < n then rawNeighborsAux adj m' n ||| adj[k] else rawNeighborsAux adj m' n := by
  intro n
  induction n with
  | zero => intro _; simp [rawNeighborsAux]
  | succ i ih =>
    intro hle
    have hi18 : i < 18 := by omega
    unfold rawNeighborsAux
    simp only [hi18, ↓reduceDIte]
    rw [bit_shift_and_one m i (by omega), bit_shift_and_one m' i (by omega)]
    rw [ih (by omega)]
    by_cases hki : k < i
    · have hne : i ≠ k := by omega
      have hb : m'.toNat.testBit i = m.toNat.testBit i := by
        rw [heq i hi18]; simp [hne]
      have hki' : k < i + 1 := by omega
      simp only [hki, hki', ↓reduceIte, hb]
      cases m.toNat.testBit i
      · simp
      · simp only [↓reduceIte]
        rw [u32_or_assoc, u32_or_comm adj[k], ← u32_or_assoc]
    · by_cases hkeq : k = i
      · subst hkeq
        have hmk' : m'.toNat.testBit k = false := by
          rw [heq k hi18]; simp
        have hlt' : k < k + 1 := by omega
        simp [hbit, hmk', hlt']
      · have hnot1 : ¬ k < i := hki
        have hnot2 : ¬ k < i + 1 := by omega
        have hne : i ≠ k := by omega
        have hb : m'.toNat.testBit i = m.toNat.testBit i := by
          rw [heq i hi18]; simp [hne]
        simp [hnot1, hnot2, hb]

private theorem rawNeighbors_bk (adj : Vector U32 18) (m : U32) (hx : m.toNat < 2 ^ 18) (hne : m ≠ 0) :
    rawNeighbors adj m =
      rawNeighbors adj (m &&& (m - 1)) ||| adj[(u32CountTrailingZeros m).toNat]'(ctz_spec_lt18 m hx hne).1 := by
  obtain ⟨hlt, hbit, hlow⟩ := ctz_spec_lt18 m hx hne
  have heq32 := bk_sub_and_eq m (u32CountTrailingZeros m).toNat (by omega) hbit hlow
  have h := rawNeighborsAux_bit_clear adj m (m &&& (m - 1)) (u32CountTrailingZeros m).toNat
    hlt hbit (fun j hj => heq32 j (by omega)) 18 (by omega)
  simpa [rawNeighbors, hlt] using h

private theorem rawNeighborsAux_or (adj : Vector U32 18) (s1 s2 : U32) (n : Nat) (hn : n ≤ 18) :
    rawNeighborsAux adj (s1 ||| s2) n = rawNeighborsAux adj s1 n ||| rawNeighborsAux adj s2 n := by
  induction n with
  | zero =>
    unfold rawNeighborsAux
    exact (u32_or_zero 0).symm
  | succ i ih =>
    have hi : i < 18 := by omega
    unfold rawNeighborsAux
    simp only [hi, ↓reduceDIte]
    rw [bit_shift_and_one (s1 ||| s2) i (by omega),
        bit_shift_and_one s1 i (by omega),
        bit_shift_and_one s2 i (by omega)]
    rw [UInt32.toNat_or, Nat.testBit_or, ih (by omega)]
    cases s1.toNat.testBit i <;> cases s2.toNat.testBit i <;>
      (apply testBit_uint32_eq; intro j _; simp [UInt32.toNat_or, Nat.testBit_or, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm])

private theorem rawNeighbors_or (adj : Vector U32 18) (s1 s2 : U32) :
    rawNeighbors adj (s1 ||| s2) = rawNeighbors adj s1 ||| rawNeighbors adj s2 :=
  rawNeighborsAux_or adj s1 s2 18 (by omega)

private theorem rawNeighborsAux_single (adj : Vector U32 18) (i : Nat) (hi : i < 18) :
    ∀ n ≤ 18, rawNeighborsAux adj ((1 : U32) <<< UInt32.ofNat i) n =
      if i < n then adj[i] else 0 := by
  have hbit : ∀ j < 18, (((1 : U32) <<< UInt32.ofNat i).toNat.testBit j) = decide (j = i) := by
    intro j hj
    have hsh : ((1 : U32) <<< UInt32.ofNat i).toNat = 2 ^ i := by
      have hm : (UInt32.ofNat i).toNat % 32 = i := by
        have : (UInt32.ofNat i).toNat = i % 2 ^ 32 := UInt32.toNat_ofNat; omega
      rw [UInt32.toNat_shiftLeft, hm]
      change (1 <<< i) % 2 ^ 32 = 2 ^ i
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    rw [hsh, Nat.testBit_two_pow]
    by_cases h : i = j
    · subst h; simp
    · have hne : j ≠ i := fun heq => h heq.symm
      simp [h, hne]
  intro n
  induction n with
  | zero => intro _; simp [rawNeighborsAux]
  | succ k ih =>
    intro hle
    have hk : k < 18 := by omega
    unfold rawNeighborsAux
    simp only [hk, ↓reduceDIte]
    rw [bit_shift_and_one _ k (by omega), hbit k hk, ih (by omega)]
    by_cases hlt : i < k
    · have hne : k ≠ i := by omega
      have hlt' : i < k + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : k = i
      · subst heq
        have hlt' : k < k + 1 := by omega
        simp [hlt, hlt']
      · have hnot : ¬ i < k + 1 := by omega
        simp [hlt, hnot, heq]

private theorem u32ToI64_toInt_of_lt18 (v : U32) (hv : v.toNat < 18) :
    (u32ToI64 v).toInt = (v.toNat : Int) := by
  unfold u32ToI64
  have hbv : (Int64.ofNat v.toNat).toBitVec = BitVec.ofNat 64 v.toNat := rfl
  rw [Int64.toInt, hbv, BitVec.toInt]
  have hnat : (BitVec.ofNat 64 v.toNat).toNat = v.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]
  rw [hnat]
  have hlt : 2 * v.toNat < 2 ^ 64 := by omega
  simp [hlt]

-- ---- Main whileLoop invariant for `dpccp_neighbors` ----

private abbrev DpccpState := Option (Vector U32 18) × U32 × U32
private abbrev DpccpRet := U32 × Option (Vector U32 18)

private theorem dpccp_while_exact (adj : Vector U32 18) :
    ∀ (fuel : Nat) (m out : U32),
      m.toNat < 2 ^ 18 →
      popcount32 m < fuel →
      whileLoop (ρ := DpccpRet) fuel
        (fun (__cst_3 : DpccpState) => do
          let (__cst_3_adj, __cst_3_m, __cst_3_out) := __cst_3
          let _adj := __cst_3_adj
          let m := __cst_3_m
          let _out := __cst_3_out
          pure ((m != (0 : U32))))
        (fun (__bst_4 : DpccpState) => do
          let (__bst_4_adj, __bst_4_m, __bst_4_out) := __bst_4
          let adj := __bst_4_adj
          let m := __bst_4_m
          let out := __bst_4_out
          let __asgn_5 : U32 := (← fixedGetI64 ((← derefMut (adj))) ((u32ToI64 ((u32CountTrailingZeros (m))))))
          let __upd_6 : U32 := (out ||| __asgn_5)
          let out := __upd_6
          let __asgn_7 : U32 := (m - (1 : U32))
          let __upd_8 : U32 := (m &&& __asgn_7)
          let m := __upd_8
          return LoopStep.cont (adj, m, out))
        (some adj, m, out)
      = .ok (.done (some adj, 0, out ||| rawNeighbors adj m)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m out _ hfuel
    omega
  | succ fuel' ih =>
    intro m out hm hfuel
    by_cases hmz : m = 0
    · subst hmz
      unfold whileLoop
      have h0 : out ||| rawNeighbors adj 0 = out := by rw [rawNeighbors_zero, u32_or_zero]
      rw [h0]
      rfl
    · have hbne : (m != (0 : U32)) = true := bne_iff_ne.mpr hmz
      obtain ⟨hlt, _hbit, _hlow⟩ := ctz_spec_lt18 m hm hmz
      have hi : (u32ToI64 (u32CountTrailingZeros m)).toInt = ((u32CountTrailingZeros m).toNat : Int) :=
        u32ToI64_toInt_of_lt18 _ hlt
      have hidx_nonneg : ¬ ((u32ToI64 (u32CountTrailingZeros m)).toInt < 0) := by omega
      have hidx_nat : (u32ToI64 (u32CountTrailingZeros m)).toInt.toNat =
          (u32CountTrailingZeros m).toNat := by omega
      have hget : fixedGetI64 adj (u32ToI64 (u32CountTrailingZeros m)) =
          .ok (adj[(u32CountTrailingZeros m).toNat]'hlt) := by
        unfold fixedGetI64
        simp only [hidx_nonneg, ↓reduceIte, hidx_nat, hlt, ↓reduceDIte]
      have hm' : (m &&& (m - 1)).toNat < 2 ^ 18 := by
        have := bk_toNat_lt m hmz; omega
      have hpc : popcount32 (m &&& (m - 1)) < fuel' := by
        have := popcount32_bk m hm hmz; omega
      have hstep :
          whileLoop (ρ := DpccpRet) (fuel' + 1)
            (fun (__cst_3 : DpccpState) => do
              let (__cst_3_adj, __cst_3_m, __cst_3_out) := __cst_3
              let _adj := __cst_3_adj
              let m := __cst_3_m
              let _out := __cst_3_out
              pure ((m != (0 : U32))))
            (fun (__bst_4 : DpccpState) => do
              let (__bst_4_adj, __bst_4_m, __bst_4_out) := __bst_4
              let adj := __bst_4_adj
              let m := __bst_4_m
              let out := __bst_4_out
              let __asgn_5 : U32 := (← fixedGetI64 ((← derefMut (adj))) ((u32ToI64 ((u32CountTrailingZeros (m))))))
              let __upd_6 : U32 := (out ||| __asgn_5)
              let out := __upd_6
              let __asgn_7 : U32 := (m - (1 : U32))
              let __upd_8 : U32 := (m &&& __asgn_7)
              let m := __upd_8
              return LoopStep.cont (adj, m, out))
            (some adj, m, out)
          = whileLoop (ρ := DpccpRet) fuel'
            (fun (__cst_3 : DpccpState) => do
              let (__cst_3_adj, __cst_3_m, __cst_3_out) := __cst_3
              let _adj := __cst_3_adj
              let m := __cst_3_m
              let _out := __cst_3_out
              pure ((m != (0 : U32))))
            (fun (__bst_4 : DpccpState) => do
              let (__bst_4_adj, __bst_4_m, __bst_4_out) := __bst_4
              let adj := __bst_4_adj
              let m := __bst_4_m
              let out := __bst_4_out
              let __asgn_5 : U32 := (← fixedGetI64 ((← derefMut (adj))) ((u32ToI64 ((u32CountTrailingZeros (m))))))
              let __upd_6 : U32 := (out ||| __asgn_5)
              let out := __upd_6
              let __asgn_7 : U32 := (m - (1 : U32))
              let __upd_8 : U32 := (m &&& __asgn_7)
              let m := __upd_8
              return LoopStep.cont (adj, m, out))
            (some adj, m &&& (m - 1), out ||| adj[(u32CountTrailingZeros m).toNat]'hlt) := by
        conv => lhs; unfold whileLoop
        simp only [hbne, derefMut, hget, Bind.bind, Pure.pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hstep, ih (m &&& (m - 1)) (out ||| adj[(u32CountTrailingZeros m).toNat]'hlt) hm' hpc]
      congr 1; congr 1; congr 1; congr 1
      rw [rawNeighbors_bk adj m hm hmz, u32_or_assoc, u32_or_comm (adj[_]'hlt), ← u32_or_assoc]

-- ---- Audited public theorems ----

/-- Exact Moerkotte-Neumann hypergraph neighborhood bitmask specification for `dpccp_neighbors`. -/
theorem dpccp_neighbors_exact (fuel : Nat) (adj : Vector U32 18) (s x : U32)
    (hs : s.toNat < 2 ^ 18) (hfuel : popcount32 s < fuel) :
    dpccp_neighbors fuel (some adj) s x = .ok (mnNeighbors adj s x, some adj) := by
  unfold dpccp_neighbors
  have hw := dpccp_while_exact adj fuel s 0 hs hfuel
  dsimp only
  rw [hw]
  simp only [Bind.bind, Pure.pure, u32_zero_or]
  rfl

/-- Constant-fuel UB-freedom: `fuel ≥ 19` suffices for every valid 18-relation bitmask `s < 2^18`. -/
theorem dpccp_neighbors_no_ub (fuel : Nat) (adj : Vector U32 18) (s x : U32)
    (hs : s.toNat < 2 ^ 18) (hfuel : 19 ≤ fuel) :
    dpccp_neighbors fuel (some adj) s x = .ok (mnNeighbors adj s x, some adj) := by
  have hpc := popcount32_le_18 s hs
  exact dpccp_neighbors_exact fuel adj s x hs (by omega)

/-- Output neighborhood is always disjoint from exclusion set `x`. -/
theorem dpccp_neighbors_disjoint_x (fuel : Nat) (adj : Vector U32 18) (s x : U32)
    (hs : s.toNat < 2 ^ 18) (hfuel : 19 ≤ fuel) :
    ∃ res, dpccp_neighbors fuel (some adj) s x = .ok (res, some adj) ∧ (res &&& x) = 0 := by
  refine ⟨mnNeighbors adj s x, dpccp_neighbors_no_ub fuel adj s x hs hfuel, ?_⟩
  exact u32_and_not_and_self (rawNeighbors adj s) x

/-- Under the Moerkotte-Neumann DPccp invariant `s ⊆ x`, the returned neighborhood is disjoint from `s | x`. -/
theorem dpccp_neighbors_disjoint_s_or_x (fuel : Nat) (adj : Vector U32 18) (s x : U32)
    (hs : s.toNat < 2 ^ 18) (hfuel : 19 ≤ fuel) (hsub : bitSubset s x) :
    ∃ res, dpccp_neighbors fuel (some adj) s x = .ok (res, some adj) ∧ (res &&& (s ||| x)) = 0 := by
  refine ⟨mnNeighbors adj s x, dpccp_neighbors_no_ub fuel adj s x hs hfuel, ?_⟩
  have hsub_bit : ∀ i < 32, s.toBitVec.getLsbD i = true → x.toBitVec.getLsbD i = true := by
    intro i hi hsi
    have h0 := congrArg (fun u : U32 => u.toBitVec.getLsbD i) hsub
    simp [hi, hsi] at h0
    exact h0
  unfold mnNeighbors
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases hxi : x.toBitVec.getLsbD i with
  | true => simp
  | false =>
    have hsi : s.toBitVec.getLsbD i = false := by
      cases hs' : s.toBitVec.getLsbD i with
      | false => rfl
      | true => exact absurd (hsub_bit i hi hs') (by rw [hxi]; decide)
    simp [hsi]

/-- Monotonicity in `s`: if `s1 ⊆ s2`, then `N(s1, x) ⊆ N(s2, x)`. -/
theorem dpccp_neighbors_mono_s (fuel : Nat) (adj : Vector U32 18) (s1 s2 x : U32)
    (hs1 : s1.toNat < 2 ^ 18) (hs2 : s2.toNat < 2 ^ 18) (hfuel : 19 ≤ fuel)
    (hsub : bitSubset s1 s2) :
    ∃ r1 r2,
      dpccp_neighbors fuel (some adj) s1 x = .ok (r1, some adj) ∧
      dpccp_neighbors fuel (some adj) s2 x = .ok (r2, some adj) ∧
      bitSubset r1 r2 := by
  refine ⟨mnNeighbors adj s1 x, mnNeighbors adj s2 x,
    dpccp_neighbors_no_ub fuel adj s1 x hs1 hfuel,
    dpccp_neighbors_no_ub fuel adj s2 x hs2 hfuel, ?_⟩
  have hs_or : s1 ||| s2 = s2 := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h0 := congrArg (fun u : U32 => u.toBitVec.getLsbD i) hsub
    simp [hi] at h0 ⊢
    cases hs2i : s2.toBitVec[i] with
    | true => simp
    | false =>
      have h1 : s1.toBitVec[i] = false := by
        cases hs1i : s1.toBitVec[i] with
        | false => rfl
        | true => exact absurd (h0 hs1i) (by rw [hs2i]; decide)
      simp [h1]
  have hr : rawNeighbors adj s2 = rawNeighbors adj s1 ||| rawNeighbors adj s2 := by
    rw [← rawNeighbors_or, hs_or]
  unfold bitSubset mnNeighbors
  rw [hr]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
    UInt32.toBitVec_ofNat, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hz : Nat.testBit 0 i = false := Nat.zero_testBit i
  rw [hz]
  cases (rawNeighbors adj s1).toBitVec.getLsbD i <;>
    cases (rawNeighbors adj s2).toBitVec.getLsbD i <;>
    cases x.toBitVec.getLsbD i <;> rfl

/-- Anti-monotonicity in `x`: if `x1 ⊆ x2`, then `N(s, x2) ⊆ N(s, x1)`. -/
theorem dpccp_neighbors_antimono_x (fuel : Nat) (adj : Vector U32 18) (s x1 x2 : U32)
    (hs : s.toNat < 2 ^ 18) (hfuel : 19 ≤ fuel) (hsub : bitSubset x1 x2) :
    ∃ r1 r2,
      dpccp_neighbors fuel (some adj) s x1 = .ok (r1, some adj) ∧
      dpccp_neighbors fuel (some adj) s x2 = .ok (r2, some adj) ∧
      bitSubset r2 r1 := by
  refine ⟨mnNeighbors adj s x1, mnNeighbors adj s x2,
    dpccp_neighbors_no_ub fuel adj s x1 hs hfuel,
    dpccp_neighbors_no_ub fuel adj s x2 hs hfuel, ?_⟩
  unfold bitSubset mnNeighbors
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h0 := congrArg (fun u : U32 => u.toBitVec.getLsbD i) hsub
  simp [hi] at h0 ⊢
  cases hx2 : x2.toBitVec[i] with
  | true => simp
  | false =>
    have h1 : x1.toBitVec[i] = false := by
      cases hx1 : x1.toBitVec[i] with
      | false => rfl
      | true => exact absurd (h0 hx1) (by rw [hx2]; decide)
    simp [h1]

/-- Union distributivity: `N(s1 | s2, x) = N(s1, x) | N(s2, x)`. -/
theorem dpccp_neighbors_union_s (fuel : Nat) (adj : Vector U32 18) (s1 s2 x : U32)
    (hs1 : s1.toNat < 2 ^ 18) (hs2 : s2.toNat < 2 ^ 18) (hfuel : 19 ≤ fuel) :
    ∃ r1 r2 ru,
      dpccp_neighbors fuel (some adj) s1 x = .ok (r1, some adj) ∧
      dpccp_neighbors fuel (some adj) s2 x = .ok (r2, some adj) ∧
      dpccp_neighbors fuel (some adj) (s1 ||| s2) x = .ok (ru, some adj) ∧
      ru = (r1 ||| r2) := by
  have hsu : (s1 ||| s2).toNat < 2 ^ 18 := by
    rw [UInt32.toNat_or]
    exact Nat.or_lt_two_pow hs1 hs2
  refine ⟨mnNeighbors adj s1 x, mnNeighbors adj s2 x, mnNeighbors adj (s1 ||| s2) x,
    dpccp_neighbors_no_ub fuel adj s1 x hs1 hfuel,
    dpccp_neighbors_no_ub fuel adj s2 x hs2 hfuel,
    dpccp_neighbors_no_ub fuel adj (s1 ||| s2) x hsu hfuel, ?_⟩
  unfold mnNeighbors
  rw [rawNeighbors_or]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases (rawNeighbors adj s1).toBitVec.getLsbD i <;>
    cases (rawNeighbors adj s2).toBitVec.getLsbD i <;>
    cases x.toBitVec.getLsbD i <;> rfl

/-- Empty-set identity: `dpccp_neighbors` on `s = 0` always returns `0` (even for `adj = none`). -/
theorem dpccp_neighbors_empty_s (fuel : Nat) (adj : Option (Vector U32 18)) (x : U32)
    (hfuel : 1 ≤ fuel) :
    dpccp_neighbors fuel adj 0 x = .ok (0, adj) := by
  cases fuel with
  | zero => omega
  | succ f' =>
    unfold dpccp_neighbors whileLoop
    simp only [bne_self_eq_false, pure, Bind.bind, Pure.pure, Bool.not_false, ↓reduceIte]
    have hz : ((0 : U32) &&& ~~~x) = 0 := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi; simp [hi]
    rw [hz]

/-- Single-node identity: `N({i}, x) = adj[i] & ~x` for any `i < 18`. -/
theorem dpccp_neighbors_single_node (fuel : Nat) (adj : Vector U32 18) (i : Nat) (hi : i < 18)
    (x : U32) (hfuel : 19 ≤ fuel) :
    dpccp_neighbors fuel (some adj) ((1 : U32) <<< UInt32.ofNat i) x =
      .ok (adj[i] &&& ~~~x, some adj) := by
  have hs : ((1 : U32) <<< UInt32.ofNat i).toNat < 2 ^ 18 := by
    have hm : (UInt32.ofNat i).toNat % 32 = i := by
      have : (UInt32.ofNat i).toNat = i % 2 ^ 32 := UInt32.toNat_ofNat; omega
    rw [UInt32.toNat_shiftLeft, hm]
    change (1 <<< i) % 2 ^ 32 < 2 ^ 18
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hlt18 : 2 ^ i < 2 ^ 18 := Nat.pow_lt_pow_right (by omega) hi
    have hlt32 : 2 ^ i < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [Nat.mod_eq_of_lt hlt32]
    exact hlt18
  rw [dpccp_neighbors_no_ub fuel adj _ x hs hfuel]
  unfold mnNeighbors rawNeighbors
  rw [rawNeighborsAux_single adj i hi 18 (by omega)]
  simp [hi]

/-- Full-exclusion identity: excluding all 32 bits (`x = ~~~0`) always yields `0`. -/
theorem dpccp_neighbors_full_x (fuel : Nat) (adj : Vector U32 18) (s : U32)
    (hs : s.toNat < 2 ^ 18) (hfuel : 19 ≤ fuel) :
    dpccp_neighbors fuel (some adj) s (~~~(0 : U32)) = .ok (0, some adj) := by
  rw [dpccp_neighbors_no_ub fuel adj s (~~~(0 : U32)) hs hfuel]
  unfold mnNeighbors
  have hz : rawNeighbors adj s &&& ~~~(~~~(0 : U32)) = 0 := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; simp [hi]
  rw [hz]

/-- Nil-pointer trap: `adj = none` with non-empty `s` cleanly traps to `.ub`. -/
theorem dpccp_neighbors_nil_traps (fuel : Nat) (s x : U32) (hs : s ≠ 0) (hfuel : 1 ≤ fuel) :
    dpccp_neighbors fuel none s x = .ub "nil pointer dereference" := by
  cases fuel with
  | zero => omega
  | succ f' =>
    unfold dpccp_neighbors whileLoop
    have hbne : (s != (0 : U32)) = true := bne_iff_ne.mpr hs
    simp [hbne, derefMut, Bind.bind, Pure.pure]

end TinyQueryVerified.Stage19DpccpProof
