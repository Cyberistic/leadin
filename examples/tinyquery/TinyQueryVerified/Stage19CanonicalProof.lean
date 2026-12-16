import LeadinTrusted.Semantics
import TinyQueryVerified.Stage19CanonicalCaptured
import TinyQueryVerified.Stage19CanonicalSpec

open LeadinTrusted
open TinyQueryVerified.Stage19CanonicalCaptured
open TinyQueryVerified.Stage19CanonicalSpec

namespace TinyQueryVerified.Stage19CanonicalProof

-- ---- I128 & Int64 helpers for `decimal_rescale` ----

private theorem i128_ofInt_toInt {x : Int}
    (hlo : -(2 ^ 127 : Int) ≤ x) (hhi : x < 2 ^ 127) :
    (I128.ofInt x).toInt = x := by
  unfold I128.ofInt I128.toInt
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i128_eq_of_toInt {a b : I128} (h : a.toInt = b.toInt) : a = b := by
  cases a with | mk av =>
  cases b with | mk bv =>
  congr 1
  exact BitVec.eq_of_toInt_eq h

private theorem i128_ofInt_mul (a b : Int) :
    I128.ofInt a * I128.ofInt b = I128.ofInt (a * b) := by
  change I128.mk (BitVec.ofInt 128 a * BitVec.ofInt 128 b) = I128.mk (BitVec.ofInt 128 (a * b))
  congr 1
  exact (BitVec.ofInt_mul (n := 128) (x := a) (y := b)).symm

private theorem i128_gt_iff (a b : I128) : (a > b) ↔ (b.toInt < a.toInt) := by
  change (b.toBitVec.slt a.toBitVec = true) ↔ b.toBitVec.toInt < a.toBitVec.toInt
  rw [BitVec.slt_eq_decide]
  exact decide_eq_true_iff

private theorem i128_lt_iff (a b : I128) : (a < b) ↔ (a.toInt < b.toInt) := by
  change (a.toBitVec.slt b.toBitVec = true) ↔ a.toBitVec.toInt < b.toBitVec.toInt
  rw [BitVec.slt_eq_decide]
  exact decide_eq_true_iff

private def decimalMaxPreInt : Int := 126765060022822940149670320537

private theorem i128_shl_1_100 :
    i128Shl (1 : I128) (100 : I128) = .ok (I128.ofInt decimalLimitInt) := by
  unfold i128Shl decimalLimitInt; decide

private theorem i128_div_lim_10 :
    i128Div (I128.ofInt decimalLimitInt) (10 : I128) = .ok (I128.ofInt decimalMaxPreInt) := by
  unfold i128Div decimalLimitInt decimalMaxPreInt; decide

private theorem i64_sub_toInt (a b : I64)
    (hlo : i64MinInt ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt ≤ i64MaxInt) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  unfold i64MinInt at hlo
  unfold i64MaxInt at hhi
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem u64_sub_i64_toNat (a b : I64) (hle : b.toInt ≤ a.toInt) :
    ((i64ToU64 a) - (i64ToU64 b)).toNat = (a.toInt - b.toInt).toNat := by
  have ha_lo : -(2 ^ 63 : Int) ≤ a.toInt := by
    have := a.toBitVec.le_toInt; simpa using this
  have ha_hi : a.toInt < 2 ^ 63 := by
    have := a.toBitVec.toInt_lt; simpa using this
  have hb_lo : -(2 ^ 63 : Int) ≤ b.toInt := by
    have := b.toBitVec.le_toInt; simpa using this
  have hb_hi : b.toInt < 2 ^ 63 := by
    have := b.toBitVec.toInt_lt; simpa using this
  have ha_mod : ((i64ToU64 a).toNat : Int) % (2 ^ 64 : Int) = a.toInt % (2 ^ 64 : Int) := by
    change (a.toBitVec.toNat : Int) % (2 ^ 64 : Int) = a.toBitVec.toInt % (2 ^ 64 : Int)
    rw [BitVec.toInt_eq_toNat_bmod]; exact Int.bmod_emod.symm
  have hb_mod : ((i64ToU64 b).toNat : Int) % (2 ^ 64 : Int) = b.toInt % (2 ^ 64 : Int) := by
    change (b.toBitVec.toNat : Int) % (2 ^ 64 : Int) = b.toBitVec.toInt % (2 ^ 64 : Int)
    rw [BitVec.toInt_eq_toNat_bmod]; exact Int.bmod_emod.symm
  have hsub_nat : (((i64ToU64 a) - (i64ToU64 b)).toNat : Int) =
      (((i64ToU64 a).toNat : Int) - ((i64ToU64 b).toNat : Int)) % (2 ^ 64 : Int) := by
    have hlt_a : (i64ToU64 a).toNat < 2 ^ 64 := (i64ToU64 a).toBitVec.isLt
    have hlt_b : (i64ToU64 b).toNat < 2 ^ 64 := (i64ToU64 b).toBitVec.isLt
    have hsub : ((i64ToU64 a) - (i64ToU64 b)).toNat = ((i64ToU64 a).toNat + (2 ^ 64 - (i64ToU64 b).toNat)) % 2 ^ 64 := by
      have := UInt64.toNat_sub (i64ToU64 a) (i64ToU64 b)
      omega
    rw [hsub]
    omega
  have hdiff_mod : (((i64ToU64 a).toNat : Int) - ((i64ToU64 b).toNat : Int)) % (2 ^ 64 : Int) =
      (a.toInt - b.toInt) % (2 ^ 64 : Int) := by
    rw [Int.sub_emod, ha_mod, hb_mod, ← Int.sub_emod]
  have hdiff_lt : a.toInt - b.toInt < 2 ^ 64 := by omega
  have hdiff_nonneg : 0 ≤ a.toInt - b.toInt := by omega
  have hmod_eq : (a.toInt - b.toInt) % (2 ^ 64 : Int) = a.toInt - b.toInt :=
    Int.emod_eq_of_lt hdiff_nonneg hdiff_lt
  omega

-- ---- Core `rangeLoopNat` invariant for signed `decimal_rescale` (all `u : I128`) ----

private theorem decimal_rescale_loop_exact (diff : U64) :
    ∀ (rem : Nat) (curIdx : Int) (u : I128),
      (rem = 0 → -decimalLimitInt ≤ u.toInt ∧ u.toInt ≤ decimalLimitInt) →
      rangeLoopNat (ρ := I128 × OdinBool) curIdx rem (diff, I128.ofInt decimalMaxPreInt, u)
        (fun (_ : I64) (__bst_5 : (U64 × I128 × I128)) => do
          let (__bst_5_diff, __bst_5_max_pre, __bst_5_out) := __bst_5
          let mut diff : U64 := __bst_5_diff
          let mut max_pre : I128 := __bst_5_max_pre
          let mut out : I128 := __bst_5_out
          if ((out > max_pre) || (out < (-(max_pre)))) then do
            return LoopStep.ret (((0 : I128), false))
          let __asgn_6 : I128 := (10 : I128)
          let __upd_7 : I128 := (out * __asgn_6)
          out := __upd_7
          return LoopStep.cont (diff, max_pre, out))
      = if -decimalLimitInt ≤ u.toInt * (10 : Int) ^ rem ∧ u.toInt * (10 : Int) ^ rem ≤ decimalLimitInt then
          .ok (.done (diff, I128.ofInt decimalMaxPreInt, I128.ofInt (u.toInt * (10 : Int) ^ rem)))
        else
          .ok (.ret ((0 : I128), false)) := by
  intro rem
  induction rem with
  | zero =>
    intro curIdx u h0
    obtain ⟨hlo, hhi⟩ := h0 rfl
    unfold rangeLoopNat
    have hu_eq : I128.ofInt u.toInt = u := by
      apply i128_eq_of_toInt
      exact i128_ofInt_toInt (by unfold decimalLimitInt at hlo; omega)
        (by unfold decimalLimitInt at hhi; omega)
    simp [hlo, hhi, hu_eq]
  | succ k ih =>
    intro curIdx u _
    have hmp_toInt : (I128.ofInt decimalMaxPreInt).toInt = decimalMaxPreInt := by
      apply i128_ofInt_toInt <;> (unfold decimalMaxPreInt; omega)
    have hneg_mp_eq : -(I128.ofInt decimalMaxPreInt) = I128.ofInt (-decimalMaxPreInt) := by
      unfold decimalMaxPreInt; decide
    have hneg_mp_toInt : (-(I128.ofInt decimalMaxPreInt)).toInt = -decimalMaxPreInt := by
      rw [hneg_mp_eq]; apply i128_ofInt_toInt <;> (unfold decimalMaxPreInt; omega)
    have hgt_iff : (u > I128.ofInt decimalMaxPreInt) ↔ (decimalMaxPreInt < u.toInt) := by
      rw [i128_gt_iff, hmp_toInt]
    have hlt_iff : (u < -(I128.ofInt decimalMaxPreInt)) ↔ (u.toInt < -decimalMaxPreInt) := by
      rw [i128_lt_iff, hneg_mp_toInt]
    have hpow_assoc : u.toInt * (10 : Int) ^ (k + 1) = (u.toInt * 10) * (10 : Int) ^ k := by
      rw [Int.pow_succ, Int.mul_comm ((10 : Int) ^ k) 10, Int.mul_assoc]
    have h10k_ge1 : (1 : Int) ≤ (10 : Int) ^ k := by
      have : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
      exact_mod_cast this
    by_cases hbad : decimalMaxPreInt < u.toInt ∨ u.toInt < -decimalMaxPreInt
    · have hcond : (decide (u > I128.ofInt decimalMaxPreInt) || decide (u < -(I128.ofInt decimalMaxPreInt))) = true := by
        rcases hbad with h1 | h2
        · have : decide (u > I128.ofInt decimalMaxPreInt) = true := decide_eq_true (hgt_iff.mpr h1)
          simp [this]
        · have : decide (u < -(I128.ofInt decimalMaxPreInt)) = true := decide_eq_true (hlt_iff.mpr h2)
          simp [this]
      have hout : ¬ (-decimalLimitInt ≤ u.toInt * (10 : Int) ^ (k + 1) ∧
                     u.toInt * (10 : Int) ^ (k + 1) ≤ decimalLimitInt) := by
        rw [hpow_assoc]
        rcases hbad with h1 | h2
        · have hu10 : decimalLimitInt < u.toInt * 10 := by
            unfold decimalLimitInt decimalMaxPreInt at *; omega
          have hmul_le : u.toInt * 10 ≤ (u.toInt * 10) * (10 : Int) ^ k := by
            have := Int.mul_le_mul_of_nonneg_left h10k_ge1 (by unfold decimalLimitInt at hu10; omega : 0 ≤ u.toInt * 10)
            simpa using this
          omega
        · have hu10 : u.toInt * 10 < -decimalLimitInt := by
            unfold decimalLimitInt decimalMaxPreInt at *; omega
          have hmul_le : (u.toInt * 10) * (10 : Int) ^ k ≤ u.toInt * 10 := by
            have hneg : 0 ≤ -(u.toInt * 10) := by unfold decimalLimitInt at hu10; omega
            have := Int.mul_le_mul_of_nonneg_left h10k_ge1 hneg
            simp only [Int.mul_one, Int.neg_mul] at this
            omega
          omega
      simp only [hout, ↓reduceIte]
      conv => lhs; unfold rangeLoopNat
      simp only [hcond, Bind.bind, Pure.pure, ↓reduceIte]
    · have hbounds : -decimalMaxPreInt ≤ u.toInt ∧ u.toInt ≤ decimalMaxPreInt := by omega
      have hcond_f : ((u > I128.ofInt decimalMaxPreInt) || (u < -(I128.ofInt decimalMaxPreInt))) = false := by
        have h1 : ¬ (u > I128.ofInt decimalMaxPreInt) := by rw [hgt_iff]; omega
        have h2 : ¬ (u < -(I128.ofInt decimalMaxPreInt)) := by rw [hlt_iff]; omega
        simp [h1, h2]
      have hu_eq : u = I128.ofInt u.toInt := by
        apply i128_eq_of_toInt
        exact (i128_ofInt_toInt (by unfold decimalMaxPreInt at hbounds; omega)
          (by unfold decimalMaxPreInt at hbounds; omega)).symm
      have hmul10 : u * (10 : I128) = I128.ofInt (u.toInt * 10) := by
        have h10 : (10 : I128) = I128.ofInt 10 := rfl
        conv => lhs; rw [hu_eq, h10]
        exact i128_ofInt_mul u.toInt 10
      have hu10_lim : -decimalLimitInt ≤ u.toInt * 10 ∧ u.toInt * 10 ≤ decimalLimitInt := by
        unfold decimalLimitInt decimalMaxPreInt at *; omega
      have hu10_toInt : (I128.ofInt (u.toInt * 10)).toInt = u.toInt * 10 :=
        i128_ofInt_toInt (by unfold decimalLimitInt at hu10_lim; omega)
          (by unfold decimalLimitInt at hu10_lim; omega)
      have hstep :
          rangeLoopNat (ρ := I128 × OdinBool) curIdx (k + 1) (diff, I128.ofInt decimalMaxPreInt, u)
            (fun (_ : I64) (__bst_5 : (U64 × I128 × I128)) => do
              let (__bst_5_diff, __bst_5_max_pre, __bst_5_out) := __bst_5
              let mut diff : U64 := __bst_5_diff
              let mut max_pre : I128 := __bst_5_max_pre
              let mut out : I128 := __bst_5_out
              if ((out > max_pre) || (out < (-(max_pre)))) then do
                return LoopStep.ret (((0 : I128), false))
              let __asgn_6 : I128 := (10 : I128)
              let __upd_7 : I128 := (out * __asgn_6)
              out := __upd_7
              return LoopStep.cont (diff, max_pre, out))
          = rangeLoopNat (ρ := I128 × OdinBool) (curIdx + 1) k (diff, I128.ofInt decimalMaxPreInt, I128.ofInt (u.toInt * 10))
            (fun (_ : I64) (__bst_5 : (U64 × I128 × I128)) => do
              let (__bst_5_diff, __bst_5_max_pre, __bst_5_out) := __bst_5
              let mut diff : U64 := __bst_5_diff
              let mut max_pre : I128 := __bst_5_max_pre
              let mut out : I128 := __bst_5_out
              if ((out > max_pre) || (out < (-(max_pre)))) then do
                return LoopStep.ret (((0 : I128), false))
              let __asgn_6 : I128 := (10 : I128)
              let __upd_7 : I128 := (out * __asgn_6)
              out := __upd_7
              return LoopStep.cont (diff, max_pre, out)) := by
        conv => lhs; unfold rangeLoopNat
        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hmul10, Bind.bind, Pure.pure]
      rw [hstep, ih (curIdx + 1) (I128.ofInt (u.toInt * 10)) (fun _ => by rw [hu10_toInt]; exact hu10_lim),
          hu10_toInt, hpow_assoc]

-- ---- `trim_decimal` helpers ----

private theorem findByteAux_eq_indexByte (s : Array U8) (c : U8)
    (_hs : (s.size : Int) ≤ i64MaxInt) :
    ∀ (k i : Nat), s.size - i = k →
      match findByteAux s c i k with
      | none => odinStringIndexByteAux s c i = (-1 : I64)
      | some pos => ∃ hlt : pos < s.size, s[pos]'hlt = c ∧
          odinStringIndexByteAux s c i = Int64.ofNat pos ∧
          ∀ j, i ≤ j → (hj : j < pos) → s[j]'(Nat.lt_trans hj hlt) ≠ c := by
  intro k
  induction k with
  | zero =>
    intro i hk
    have hnot : ¬ i < s.size := by omega
    unfold findByteAux odinStringIndexByteAux
    simp [hnot]
  | succ k' ih =>
    intro i hk
    have hlt : i < s.size := by omega
    unfold findByteAux odinStringIndexByteAux
    simp only [hlt, ↓reduceDIte]
    by_cases heq : (s[i] == c) = true
    · simp only [heq, ↓reduceIte]
      refine ⟨hlt, beq_iff_eq.mp heq, trivial, ?_⟩
      intro j hj1 hj2; omega
    · have hne : (s[i] == c) = false := by cases h : (s[i] == c) <;> simp_all
      have hneq : s[i] ≠ c := beq_eq_false_iff_ne.mp hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (i + 1) (by omega)
      cases hfb : findByteAux s c (i + 1) k' with
      | none =>
        rw [hfb] at hrec
        exact hrec
      | some pos =>
        rw [hfb] at hrec
        obtain ⟨hpos_lt, hpos_eq, hidx_eq, hall⟩ := hrec
        refine ⟨hpos_lt, hpos_eq, hidx_eq, ?_⟩
        intro j hj1 hj2
        by_cases hji : j = i
        · subst hji; exact hneq
        · exact hall j (by omega) hj2

private theorem i64_ofNat_toInt (n : Nat) (hn : (n : Int) ≤ i64MaxInt) :
    (Int64.ofNat n).toInt = (n : Int) := by
  have hbv : (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl
  rw [Int64.toInt, hbv, BitVec.toInt]
  unfold i64MaxInt at hn
  have hnat : (BitVec.ofNat 64 n).toNat = n := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  rw [hnat]
  have hlt : 2 * n < 2 ^ 64 := by omega
  simp [hlt]

private theorem stripZerosAux_bounds (s : Array U8) (dot : Nat) :
    ∀ e, dot + 1 ≤ e → e ≤ s.size →
      dot + 1 ≤ stripZerosAux s dot e ∧ stripZerosAux s dot e ≤ e := by
  intro e
  induction e with
  | zero => intro h _; omega
  | succ e' ih =>
    intro hlo hhi
    unfold stripZerosAux
    split
    · next hgt =>
      by_cases hz : (s[e'] == (48 : U8)) = true
      · simp only [hz, ↓reduceIte]
        have ⟨h1, h2⟩ := ih (by omega) (by omega)
        exact ⟨h1, by omega⟩
      · have hnz : (s[e'] == (48 : U8)) = false := by cases h : (s[e'] == (48 : U8)) <;> simp_all
        simp only [hnz, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hlo, Nat.le_refl _⟩
    · exact ⟨hlo, Nat.le_refl _⟩

private theorem stripZerosAux_fixed (s : Array U8) (dot : Nat) :
    ∀ e, dot + 1 ≤ e → e ≤ s.size →
      (stripZerosAux s dot e = dot + 1 ∨
        ∃ hlt : stripZerosAux s dot e - 1 < s.size, s[stripZerosAux s dot e - 1]'hlt ≠ 48) := by
  intro e
  induction e with
  | zero => intro h _; omega
  | succ e' ih =>
    intro hlo hhi
    by_cases hgt : dot + 1 < e' + 1 ∧ e' < s.size
    · by_cases hz : (s[e']'(by omega) == (48 : U8)) = true
      · have hstep : stripZerosAux s dot (e' + 1) = stripZerosAux s dot e' := by
          conv => lhs; unfold stripZerosAux
          split
          · rfl
          · next hnot => exact absurd hgt hnot
        rw [hstep]
        exact ih (by omega) (by omega)
      · have hne : (s[e']'(by omega) == (48 : U8)) = false := by
          cases h : (s[e']'(by omega) == (48 : U8)) <;> simp_all
        have hstep : stripZerosAux s dot (e' + 1) = e' + 1 := by
          conv => lhs; unfold stripZerosAux
          split
          · rfl
          · rfl
        rw [hstep]
        right
        exact ⟨by omega, beq_eq_false_iff_ne.mp hne⟩
    · have hstep : stripZerosAux s dot (e' + 1) = e' + 1 := by
        conv => lhs; unfold stripZerosAux
        split
        · next hyes => exact absurd hyes hgt
        · rfl
      rw [hstep]
      left; omega

private theorem trim_while_exact (s : OdinString) (dot : Nat)
    (hsize : (s.size : Int) ≤ i64MaxInt) (hdot : dot < s.size) :
    ∀ (fuel e : Nat),
      dot + 1 ≤ e →
      e ≤ s.size →
      e - (dot + 1) < fuel →
      whileLoop (ρ := OdinString) fuel
        (fun (__cst_10 : (I64 × I64)) => do
          let (__cst_10_dot, __cst_10_end_) := __cst_10
          let dot : I64 := __cst_10_dot
          let end_ : I64 := __cst_10_end_
          pure ((← (if (end_ > (dot + (1 : I64))) then (do pure (((← sliceGet (s) ((end_ - (1 : I64)))) == (48 : U8)))) else pure false))))
        (fun (__bst_11 : (I64 × I64)) => do
          let (__bst_11_dot, __bst_11_end_) := __bst_11
          let mut dot : I64 := __bst_11_dot
          let mut end_ : I64 := __bst_11_end_
          let __asgn_12 : I64 := (1 : I64)
          let __upd_13 : I64 := (end_ - __asgn_12)
          end_ := __upd_13
          return LoopStep.cont (dot, end_))
        (Int64.ofNat dot, Int64.ofNat e)
      = .ok (.done (Int64.ofNat dot, Int64.ofNat (stripZerosAux s dot e))) := by
  intro fuel
  induction fuel with
  | zero => intro e _ _ hfuel; omega
  | succ fuel' ih =>
    intro e hlo hhi hfuel
    have hdot_int : (Int64.ofNat dot).toInt = (dot : Int) := i64_ofNat_toInt dot (by omega)
    have he_int : (Int64.ofNat e).toInt = (e : Int) := i64_ofNat_toInt e (by omega)
    have hdot1 : Int64.ofNat dot + (1 : I64) = Int64.ofNat (dot + 1) := by
      apply Int64.toInt_inj.mp
      rw [Int64.toInt_add, hdot_int, i64_ofNat_toInt (dot + 1) (by omega)]
      have h1 : (1 : I64).toInt = 1 := rfl
      rw [h1]
      unfold i64MaxInt at hsize
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hdot1_int : (Int64.ofNat dot + (1 : I64)).toInt = (dot + 1 : Int) := by
      rw [hdot1]; exact i64_ofNat_toInt (dot + 1) (by omega)
    cases e with
    | zero => omega
    | succ e' =>
      have hgt_iff : (Int64.ofNat (e' + 1) > Int64.ofNat dot + (1 : I64)) ↔ (dot + 1 < e' + 1) := by
        change (Int64.ofNat dot + (1 : I64) < Int64.ofNat (e' + 1)) ↔ _
        rw [Int64.lt_iff_toInt_lt, hdot1_int, he_int]
        omega
      by_cases hgt : dot + 1 < e' + 1
      · have hgt_i64 : Int64.ofNat (e' + 1) > Int64.ofNat dot + (1 : I64) := hgt_iff.mpr hgt
        have h1_int : (1 : I64).toInt = 1 := rfl
        have hsub : Int64.ofNat (e' + 1) - (1 : I64) = Int64.ofNat e' := by
          apply Int64.toInt_inj.mp
          have hlo_sub : i64MinInt ≤ (Int64.ofNat (e' + 1)).toInt - (1 : I64).toInt := by
            rw [he_int, h1_int]; unfold i64MinInt; omega
          have hhi_sub : (Int64.ofNat (e' + 1)).toInt - (1 : I64).toInt ≤ i64MaxInt := by
            rw [he_int, h1_int]; unfold i64MaxInt at hsize ⊢; omega
          rw [i64_sub_toInt _ _ hlo_sub hhi_sub, he_int, h1_int, i64_ofNat_toInt e' (by omega)]
          omega
        have he'_int : (Int64.ofNat e').toInt = (e' : Int) := i64_ofNat_toInt e' (by omega)
        have hget : sliceGet s (Int64.ofNat e') = .ok (s[e']'(by omega)) := by
          unfold sliceGet
          have hneg : ¬ ((Int64.ofNat e').toInt < 0) := by omega
          have htoNat : (Int64.ofNat e').toInt.toNat = e' := by omega
          have hlt' : e' < s.size := by omega
          simp only [hneg, ↓reduceDIte, htoNat, hlt']
        have hcond : dot + 1 < e' + 1 ∧ e' < s.size := ⟨hgt, by omega⟩
        by_cases hz : (s[e']'(by omega) == (48 : U8)) = true
        · have hstep :
              whileLoop (ρ := OdinString) (fuel' + 1)
                (fun (__cst_10 : (I64 × I64)) => do
                  let (__cst_10_dot, __cst_10_end_) := __cst_10
                  let dot : I64 := __cst_10_dot
                  let end_ : I64 := __cst_10_end_
                  pure ((← (if (end_ > (dot + (1 : I64))) then (do pure (((← sliceGet (s) ((end_ - (1 : I64)))) == (48 : U8)))) else pure false))))
                (fun (__bst_11 : (I64 × I64)) => do
                  let (__bst_11_dot, __bst_11_end_) := __bst_11
                  let mut dot : I64 := __bst_11_dot
                  let mut end_ : I64 := __bst_11_end_
                  let __asgn_12 : I64 := (1 : I64)
                  let __upd_13 : I64 := (end_ - __asgn_12)
                  end_ := __upd_13
                  return LoopStep.cont (dot, end_))
                (Int64.ofNat dot, Int64.ofNat (e' + 1))
              = whileLoop (ρ := OdinString) fuel'
                (fun (__cst_10 : (I64 × I64)) => do
                  let (__cst_10_dot, __cst_10_end_) := __cst_10
                  let dot : I64 := __cst_10_dot
                  let end_ : I64 := __cst_10_end_
                  pure ((← (if (end_ > (dot + (1 : I64))) then (do pure (((← sliceGet (s) ((end_ - (1 : I64)))) == (48 : U8)))) else pure false))))
                (fun (__bst_11 : (I64 × I64)) => do
                  let (__bst_11_dot, __bst_11_end_) := __bst_11
                  let mut dot : I64 := __bst_11_dot
                  let mut end_ : I64 := __bst_11_end_
                  let __asgn_12 : I64 := (1 : I64)
                  let __upd_13 : I64 := (end_ - __asgn_12)
                  end_ := __upd_13
                  return LoopStep.cont (dot, end_))
                (Int64.ofNat dot, Int64.ofNat e') := by
            conv => lhs; unfold whileLoop
            simp only [hgt_i64, hsub, hget, hz, Bind.bind, Pure.pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hstep, ih e' (by omega) (by omega) (by omega)]
          have hsz_step : stripZerosAux s dot (e' + 1) = stripZerosAux s dot e' := by
            conv => lhs; unfold stripZerosAux
            split
            · rfl
            · next hnot => exact absurd hcond hnot
          rw [hsz_step]
        · have hnz : (s[e']'(by omega) == (48 : U8)) = false := by
            cases h : (s[e']'(by omega) == (48 : U8)) <;> simp_all
          conv => lhs; unfold whileLoop
          simp only [hgt_i64, hsub, hget, hnz, Bind.bind, Pure.pure, Bool.not_false, ↓reduceIte]
          have hsz_step : stripZerosAux s dot (e' + 1) = e' + 1 := by
            conv => lhs; unfold stripZerosAux
            split
            · rfl
            · rfl
          rw [hsz_step]
      · have hnot_gt : ¬ (Int64.ofNat (e' + 1) > Int64.ofNat dot + (1 : I64)) := by
          rw [hgt_iff]; exact hgt
        conv => lhs; unfold whileLoop
        simp only [hnot_gt, Bind.bind, Pure.pure, Bool.not_false, ↓reduceIte]
        have hcond : ¬ (dot + 1 < e' + 1 ∧ e' < s.size) := by omega
        have hsz_step : stripZerosAux s dot (e' + 1) = e' + 1 := by
          conv => lhs; unfold stripZerosAux
          split
          · next hyes => exact absurd hyes hcond
          · rfl
        rw [hsz_step]

private theorem findByteAux_extract_none (s : Array U8) (c : U8) (n : Nat) (hn : n ≤ s.size)
    (hnone : ∀ j, (hj : j < n) → s[j]'(Nat.lt_of_lt_of_le hj hn) ≠ c) :
    ∀ k i, (s.extract 0 n).size - i = k → findByteAux (s.extract 0 n) c i k = none := by
  intro k
  induction k with
  | zero =>
    intro i _
    rfl
  | succ k' ih =>
    intro i hk
    have hlt : i < (s.extract 0 n).size := by omega
    have hsz : (s.extract 0 n).size = n := by simp [Array.size_extract]; omega
    unfold findByteAux
    simp only [hlt, ↓reduceDIte]
    have hget : (s.extract 0 n)[i] = s[i]'(by omega) := by
      rw [Array.getElem_extract]; simp
    have hneq : ((s.extract 0 n)[i] == c) = false :=
      beq_false_of_ne (by rw [hget]; exact hnone i (by omega))
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    exact ih (i + 1) (by omega)

private theorem findByteAux_extract_some (s : Array U8) (c : U8) (dot n : Nat)
    (hdot : dot < n) (hn : n ≤ s.size)
    (hsdot : s[dot]'(Nat.lt_of_lt_of_le hdot hn) = c)
    (hpre : ∀ j, (hj : j < dot) → s[j]'(Nat.lt_trans hj (Nat.lt_of_lt_of_le hdot hn)) ≠ c) :
    ∀ k i, i ≤ dot → (s.extract 0 n).size - i = k → findByteAux (s.extract 0 n) c i k = some dot := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have hsz : (s.extract 0 n).size = n := by simp [Array.size_extract]; omega
    omega
  | succ k' ih =>
    intro i hi hk
    have hsz : (s.extract 0 n).size = n := by simp [Array.size_extract]; omega
    have hlt : i < (s.extract 0 n).size := by omega
    unfold findByteAux
    simp only [hlt, ↓reduceDIte]
    have hget : (s.extract 0 n)[i] = s[i]'(by omega) := by
      rw [Array.getElem_extract]; simp
    by_cases heq : i = dot
    · subst heq
      have hbeq : ((s.extract 0 n)[i] == c) = true := beq_iff_eq.mpr (by rw [hget]; exact hsdot)
      simp only [hbeq, ↓reduceIte]
    · have hneq : ((s.extract 0 n)[i] == c) = false :=
        beq_false_of_ne (by rw [hget]; exact hpre i (by omega))
      simp only [hneq, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega) (by omega)

-- ---- Audited public theorems ----

/-- `decimal_rescale` rejects downscaling (`from > to`) with `(0, false)`. -/
theorem decimal_rescale_from_gt_to (u : I128) (from_ to : I64)
    (hgt : from_.toInt > to.toInt) :
    decimal_rescale u from_ to = .ok ((0 : I128), false) := by
  unfold decimal_rescale
  have hc : from_ > to := Int64.lt_iff_toInt_lt.mpr hgt
  simp [hc, Pure.pure]

/-- `decimal_rescale` at identical scales (`from = to`) is the identity `(u, true)`. -/
theorem decimal_rescale_same_scale (u : I128) (s : I64) :
    decimal_rescale u s s = .ok (u, true) := by
  unfold decimal_rescale
  have hnot : ¬ (s > s) := by
    change ¬ (s < s); rw [Int64.lt_iff_toInt_lt]; omega
  simp [hnot, Pure.pure]

/-- Universal exactness of patched `decimal_rescale` over ALL `u : I128`, `from_ : I64`, `to : I64`
    (ZERO preconditions: exact signed scaling up to `±2^100`, zero `i128` overflow, zero `i64` scale-diff overflow). -/
theorem decimal_rescale_exact (u : I128) (from_ to : I64) :
    decimal_rescale u from_ to =
      .ok (expectedDecimalRescale u.toInt from_.toInt to.toInt) := by
  unfold decimal_rescale expectedDecimalRescale
  by_cases hgt : from_.toInt > to.toInt
  · have hc : from_ > to := Int64.lt_iff_toInt_lt.mpr hgt
    simp [hc, hgt, Pure.pure]
  · have hnotgt : ¬ (from_ > to) := by
      change ¬ (to < from_); rw [Int64.lt_iff_toInt_lt]; omega
    simp only [hnotgt, hgt, ↓reduceIte]
    by_cases heq : from_.toInt = to.toInt
    · have hfeq : (from_ == to) = true := beq_iff_eq.mpr (Int64.toInt_inj.mp heq)
      have hu_eq : I128.ofInt u.toInt = u := by
        apply i128_eq_of_toInt
        have hlo : -(2 ^ 127 : Int) ≤ u.toInt := by
          change -(2 ^ 127 : Int) ≤ u.toBitVec.toInt
          have := u.toBitVec.le_toInt; simpa using this
        have hhi : u.toInt < 2 ^ 127 := by
          change u.toBitVec.toInt < 2 ^ 127
          have := u.toBitVec.toInt_lt; simpa using this
        exact i128_ofInt_toInt hlo hhi
      simp [hfeq, heq, hu_eq, Pure.pure]
    · have hfne : (from_ == to) = false := beq_false_of_ne (fun h => heq (congrArg Int64.toInt h))
      have hfeq_int : (from_.toInt == to.toInt) = false := beq_false_of_ne heq
      simp only [hfne, hfeq_int, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hu0 : u = (0 : I128)
      · subst hu0
        have hz : (0 : I128).toInt = 0 := rfl
        have h0_eq : I128.ofInt 0 = (0 : I128) := rfl
        have hlim : -decimalLimitInt ≤ (0 : Int) ∧ (0 : Int) ≤ decimalLimitInt := by
          unfold decimalLimitInt; omega
        simp [hz, h0_eq, hlim, Pure.pure]
      · have hune : (u == (0 : I128)) = false := beq_false_of_ne hu0
        have hu_int_ne : u.toInt ≠ 0 := fun h => hu0 (i128_eq_of_toInt h)
        simp only [hune, Bool.false_eq_true, ↓reduceIte]
        have hdiff_nat : ((i64ToU64 to) - (i64ToU64 from_)).toNat = (to.toInt - from_.toInt).toNat :=
          u64_sub_i64_toNat to from_ (by omega)
        let diff : U64 := (i64ToU64 to) - (i64ToU64 from_)
        have hdiff_eq : diff = (i64ToU64 to) - (i64ToU64 from_) := rfl
        change (if diff > (30 : U64) then pure ((0 : I128), false)
          else do
            let __do_lift ← i128Shl (1 : I128) (100 : I128)
            let __do_lift ← i128Div __do_lift (10 : I128)
            let __do_lift ← rangeLoop (0 : I64) (u64ToI64 diff) (diff, __do_lift, u) _
            match __do_lift with
            | LoopOut.ret __lret_8 => pure __lret_8
            | LoopOut.done __ldone_9 => pure (__ldone_9.2.2, true)) = _
        by_cases h30 : (to.toInt - from_.toInt).toNat > 30
        · have hdiff_gt : diff > (30 : U64) := by
            change (30 : U64) < diff
            rw [UInt64.lt_iff_toNat_lt]
            change 30 < diff.toNat
            rw [hdiff_eq, hdiff_nat]; omega
          have hpow31 : (10 : Int) ^ 31 ≤ (10 : Int) ^ (to.toInt - from_.toInt).toNat := by
            have : 10 ^ 31 ≤ 10 ^ (to.toInt - from_.toInt).toNat :=
              Nat.pow_le_pow_right (by omega) (by omega)
            exact_mod_cast this
          have hout : ¬ (-decimalLimitInt ≤ u.toInt * (10 : Int) ^ (to.toInt - from_.toInt).toNat ∧
                         u.toInt * (10 : Int) ^ (to.toInt - from_.toInt).toNat ≤ decimalLimitInt) := by
            have h31_gt : decimalLimitInt < (10 : Int) ^ 31 := by unfold decimalLimitInt; decide
            by_cases hpos : 0 < u.toInt
            · have : (10 : Int) ^ 31 ≤ u.toInt * (10 : Int) ^ (to.toInt - from_.toInt).toNat := by
                have h1 := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ u.toInt)
                  (by omega : (0 : Int) ≤ (10 : Int) ^ (to.toInt - from_.toInt).toNat)
                simp only [Int.one_mul] at h1
                exact Int.le_trans hpow31 h1
              omega
            · have : u.toInt * (10 : Int) ^ (to.toInt - from_.toInt).toNat ≤ -((10 : Int) ^ 31) := by
                have := Int.mul_le_mul_of_nonneg_right (by omega : u.toInt ≤ (-1 : Int))
                  (by omega : (0 : Int) ≤ (10 : Int) ^ (to.toInt - from_.toInt).toNat)
                simp only [Int.neg_mul, Int.one_mul] at this
                omega
              omega
          simp only [hdiff_gt, hout, ↓reduceIte, Pure.pure]
        · have hdiff_le : ¬ (diff > (30 : U64)) := by
            change ¬ ((30 : U64) < diff)
            rw [UInt64.lt_iff_toNat_lt]
            change ¬ (30 < diff.toNat)
            rw [hdiff_eq, hdiff_nat]; omega
          simp only [hdiff_le, ↓reduceIte]
          have hdiff_toNat : diff.toNat = (to.toInt - from_.toInt).toNat := by
            rw [hdiff_eq]; exact hdiff_nat
          have hu64_toInt : (u64ToI64 diff).toInt = (diff.toNat : Int) := by
            have hbv : (u64ToI64 diff).toBitVec = diff.toBitVec := rfl
            rw [Int64.toInt, hbv, BitVec.toInt]
            have hlt : 2 * diff.toBitVec.toNat < 2 ^ 64 := by
              change 2 * diff.toNat < 2 ^ 64; omega
            rw [ite_eq_left hlt]; rfl
          have hpos_diff : (0 : I64).toInt < (u64ToI64 diff).toInt := by
            have h0 : (0 : I64).toInt = 0 := rfl
            rw [h0, hu64_toInt]; omega
          have hrem_eq : ((u64ToI64 diff).toInt - (0 : I64).toInt).toNat = (to.toInt - from_.toInt).toNat := by
            have h0 : (0 : I64).toInt = 0 := rfl
            rw [h0, hu64_toInt]; omega
          have hloop := decimal_rescale_loop_exact diff (to.toInt - from_.toInt).toNat (0 : I64).toInt u
            (fun h => absurd h (by omega))
          rw [i128_shl_1_100]
          simp only [Bind.bind]
          rw [i128_div_lim_10]
          simp only [rangeLoop, hpos_diff, ↓reduceIte, hrem_eq]
          rw [hloop]
          by_cases hlim : -decimalLimitInt ≤ u.toInt * (10 : Int) ^ (to.toInt - from_.toInt).toNat ∧
                          u.toInt * (10 : Int) ^ (to.toInt - from_.toInt).toNat ≤ decimalLimitInt
          · simp only [hlim.1, hlim.2, and_self, ↓reduceIte, Pure.pure]
          · simp only [hlim, ↓reduceIte, Pure.pure]

/-- Exact specification for `decimal_rescale` on all non-negative inputs `0 ≤ u ≤ 2^100`
    (now a direct corollary of the universal signed theorem `decimal_rescale_exact`, with NO scale-diff bound!). -/
theorem decimal_rescale_nonneg_exact (u : I128) (from_ to : I64)
    (hu0 : 0 ≤ u.toInt) (huLim : u.toInt ≤ decimalLimitInt)
    (hle : from_.toInt ≤ to.toInt) :
    decimal_rescale u from_ to =
      .ok (expectedDecimalRescaleNonneg u.toInt (to.toInt - from_.toInt).toNat) := by
  rw [decimal_rescale_exact]
  unfold expectedDecimalRescale expectedDecimalRescaleNonneg
  have hnotgt : ¬ (from_.toInt > to.toInt) := by omega
  simp only [hnotgt, ↓reduceIte]
  by_cases heq : from_.toInt = to.toInt
  · simp [heq, huLim]
  · have hne : (from_.toInt == to.toInt) = false := beq_false_of_ne heq
    have hpow_nonneg : 0 ≤ u.toInt * (10 : Int) ^ (to.toInt - from_.toInt).toNat :=
      Int.mul_nonneg hu0 (Int.pow_nonneg (by omega))
    have hlo : -decimalLimitInt ≤ u.toInt * (10 : Int) ^ (to.toInt - from_.toInt).toNat := by
      unfold decimalLimitInt; omega
    simp [hne, hlo]

/-- Stage 19 BUG #1 FIXED (`canonical.odin:51`): `decimal_rescale(-2^100, 0, 1)` now enforces
    the symmetric `±2^100` bound and cleanly returns `(0, false)` instead of `(-10 * 2^100, true)`. -/
theorem decimal_rescale_negative_bound_bypass_fixed :
    decimal_rescale rescaleNegBoundInput 0 1 = .ok ((0 : I128), false) := by
  unfold decimal_rescale rescaleNegBoundInput
  decide

/-- Stage 19 BUG #2 FIXED (`canonical.odin:51`): `decimal_rescale(-340282366920938463463374607431, 0, 9)`
    now checks `±(2^100 / 10)` BEFORE multiplying by 10, eliminating `i128` wraparound and cleanly
    returning `(0, false)` instead of `(+768211456, true)`. -/
theorem decimal_rescale_negative_signed_overflow_fixed :
    -decimalLimitInt < rescaleBugInput.toInt ∧
    rescaleBugInput.toInt < 0 ∧
    decimal_rescale rescaleBugInput 0 9 = .ok ((0 : I128), false) := by
  refine ⟨by unfold decimalLimitInt rescaleBugInput; decide,
          by unfold rescaleBugInput; decide,
          ?_⟩
  unfold decimal_rescale rescaleBugInput
  decide

/-- Stage 19 BUG #3 FIXED (`canonical.odin:49`): when `from = -2^62 < 0 < 2^62 = to`,
    unsigned `u64(to) - u64(from) = 2^63 > 30` eliminates signed `i64` wraparound, so ANY
    non-zero `u : I128` is now cleanly rejected with `(0, false)` (and `u = 0` returns `(0, true)`). -/
theorem decimal_rescale_scale_diff_overflow_fixed (u : I128) :
    decimal_rescale u (Int64.ofInt (-(2 ^ 62))) (Int64.ofInt (2 ^ 62)) =
      if u = (0 : I128) then .ok ((0 : I128), true) else .ok ((0 : I128), false) := by
  unfold decimal_rescale
  have hnotgt : ¬ (Int64.ofInt (-(2 ^ 62)) > Int64.ofInt (2 ^ 62)) := by decide
  have hfne : (Int64.ofInt (-(2 ^ 62)) == Int64.ofInt (2 ^ 62)) = false := by decide
  have hdiff30 : (i64ToU64 (Int64.ofInt (2 ^ 62)) - i64ToU64 (Int64.ofInt (-(2 ^ 62)))) > (30 : U64) := by decide
  by_cases hu0 : u = (0 : I128)
  · subst hu0; simp only [hnotgt, ↓reduceIte, beq_self_eq_true, Bool.true_or, Pure.pure]
  · have hune : (u == (0 : I128)) = false := beq_false_of_ne hu0
    simp only [hu0, hnotgt, hfne, hune, hdiff30, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Pure.pure]

/-- Exact specification for `canonical.odin:trim_decimal` (zero UB whenever `s.size < fuel` and `s.size ≤ i64MaxInt`). -/
theorem trim_decimal_exact (fuel : Nat) (s : OdinString)
    (hsize : (s.size : Int) ≤ i64MaxInt) (hfuel : s.size < fuel) :
    trim_decimal fuel s = .ok (expectedTrimDecimal s) := by
  unfold trim_decimal expectedTrimDecimal odinStringIndexByte sliceLen
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  have hfb := findByteAux_eq_indexByte s 46 hsize s.size 0 (Nat.sub_zero s.size)
  unfold findByte
  cases hfind : findByteAux s 46 0 s.size with
  | none =>
    rw [hfind] at hfb
    rw [hfb]
    have hlt0 : (-1 : I64) < (0 : I64) := by decide
    simp [hlt0, Bind.bind, Pure.pure]
  | some dot =>
    rw [hfind] at hfb
    obtain ⟨hdot_lt, _hdot_eq, hidx_eq, _hpre⟩ := hfb
    rw [hidx_eq]
    have hdot_int : (Int64.ofNat dot).toInt = (dot : Int) := i64_ofNat_toInt dot (by omega)
    have hnot_neg : ¬ (Int64.ofNat dot < (0 : I64)) := by
      rw [Int64.lt_iff_toInt_lt, hdot_int]; have : (0 : I64).toInt = 0 := rfl; omega
    have hlen_eq : Int64.ofInt (s.size : Int) = Int64.ofNat s.size := rfl
    have hw := trim_while_exact s dot hsize hdot_lt fuel s.size (by omega) (Nat.le_refl _) (by omega)
    dsimp only
    rw [hlen_eq]
    change (if Int64.ofNat dot < (0 : I64) then pure s else do
      let __do_lift ← whileLoop (ρ := OdinString) fuel _ _ (Int64.ofNat dot, Int64.ofNat s.size)
      match __do_lift with
      | LoopOut.ret __lret_14 => pure __lret_14
      | LoopOut.done __ldone_15 =>
        sliceSub s (0 : I64) (if (__ldone_15.snd == __ldone_15.fst + (1 : I64)) then __ldone_15.fst else __ldone_15.snd)) = _
    simp only [hnot_neg, ↓reduceIte]
    rw [hw]
    simp only [Bind.bind]
    have hdot1 : Int64.ofNat dot + (1 : I64) = Int64.ofNat (dot + 1) := by
      apply Int64.toInt_inj.mp
      rw [Int64.toInt_add, hdot_int, i64_ofNat_toInt (dot + 1) (by omega)]
      have h1 : (1 : I64).toInt = 1 := rfl
      rw [h1]
      unfold i64MaxInt at hsize
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hdot1]
    have ⟨he_lo, he_hi⟩ := stripZerosAux_bounds s dot s.size (by omega) (Nat.le_refl _)
    have he_int : (Int64.ofNat (stripZerosAux s dot s.size)).toInt = (stripZerosAux s dot s.size : Int) :=
      i64_ofNat_toInt _ (by omega)
    have hdot1_int : (Int64.ofNat (dot + 1)).toInt = (dot + 1 : Int) :=
      i64_ofNat_toInt (dot + 1) (by omega)
    have hbeq : (Int64.ofNat (stripZerosAux s dot s.size) == Int64.ofNat (dot + 1)) =
        (stripZerosAux s dot s.size == dot + 1) := by
      cases h : (stripZerosAux s dot s.size == dot + 1) with
      | true =>
        have heq := beq_iff_eq.mp h
        rw [heq]; simp
      | false =>
        have hne := beq_eq_false_iff_ne.mp h
        apply beq_false_of_ne
        intro heq
        have := congrArg Int64.toInt heq
        rw [he_int, hdot1_int] at this
        omega
    rw [hbeq]
    have h0 : (0 : I64).toInt = 0 := rfl
    split
    · unfold sliceSub
      simp only [h0, hdot_int]
      have c1 : ¬ ((0 : Int) < 0) := by omega
      have c2 : ¬ ((0 : Int) > (dot : Int)) := by omega
      simp [c1, c2]; omega
    · unfold sliceSub
      simp only [h0, he_int]
      have c1 : ¬ ((0 : Int) < 0) := by omega
      have c2 : ¬ ((0 : Int) > (stripZerosAux s dot s.size : Int)) := by omega
      simp [c1, c2]; exact he_hi

/-- Strings without `'.'` are preserved identically by `trim_decimal` (even at `fuel = 0`). -/
theorem trim_decimal_no_dot (fuel : Nat) (s : OdinString)
    (hsize : (s.size : Int) ≤ i64MaxInt) (hno : findByte s 46 = none) :
    trim_decimal fuel s = .ok s := by
  unfold trim_decimal odinStringIndexByte
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte, Bind.bind]
  have hfb := findByteAux_eq_indexByte s 46 hsize s.size 0 (Nat.sub_zero s.size)
  unfold findByte at hno
  rw [hno] at hfb
  rw [hfb]
  have hlt0 : (-1 : I64) < (0 : I64) := by decide
  simp [hlt0, Pure.pure]

/-- Idempotence of `trim_decimal`: trimming twice equals trimming once. -/
theorem trim_decimal_idempotent (fuel : Nat) (s : OdinString)
    (hsize : (s.size : Int) ≤ i64MaxInt) (hfuel : s.size < fuel) :
    (do let t ← trim_decimal fuel s; trim_decimal fuel t) = trim_decimal fuel s := by
  rw [trim_decimal_exact fuel s hsize hfuel]
  simp only [Bind.bind]
  have hsz_t : ((expectedTrimDecimal s).size : Int) ≤ (s.size : Int) := by
    unfold expectedTrimDecimal
    cases hfind : findByte s 46 with
    | none => exact Int.le_refl _
    | some dot =>
      simp only [Array.size_extract]
      omega
  have hfuel_t : (expectedTrimDecimal s).size < fuel := by omega
  rw [trim_decimal_exact fuel (expectedTrimDecimal s) (by omega) hfuel_t]
  congr 1
  have hfb := findByteAux_eq_indexByte s 46 hsize s.size 0 (Nat.sub_zero s.size)
  unfold expectedTrimDecimal findByte
  cases hfind : findByteAux s 46 0 s.size with
  | none =>
    simp [hfind]
  | some dot =>
    rw [hfind] at hfb
    obtain ⟨hdot_lt, hdot_eq, _hidx, hpre⟩ := hfb
    have ⟨he_lo, he_hi⟩ := stripZerosAux_bounds s dot s.size (by omega) (Nat.le_refl _)
    have hfix := stripZerosAux_fixed s dot s.size (by omega) (Nat.le_refl _)
    dsimp only
    by_cases heq : (stripZerosAux s dot s.size == dot + 1) = true
    · simp only [heq, ↓reduceIte]
      have hnone : findByteAux (s.extract 0 dot) 46 0 (s.extract 0 dot).size = none :=
        findByteAux_extract_none s 46 dot (by omega) (fun j hj => hpre j (Nat.zero_le _) hj)
          (s.extract 0 dot).size 0 (Nat.sub_zero _)
      rw [hnone]
    · have hne : stripZerosAux s dot s.size ≠ dot + 1 := by
        intro h; exact heq (beq_iff_eq.mpr h)
      have hfalse : (stripZerosAux s dot s.size == dot + 1) = false := beq_false_of_ne hne
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      let e := stripZerosAux s dot s.size
      have hdot_lt_e : dot < e := by omega
      have hsome : findByteAux (s.extract 0 e) 46 0 (s.extract 0 e).size = some dot :=
        findByteAux_extract_some s 46 dot e hdot_lt_e he_hi hdot_eq
          (fun j hj => hpre j (Nat.zero_le _) hj)
          (s.extract 0 e).size 0 (Nat.zero_le _) (Nat.sub_zero _)
      change (match findByteAux (s.extract 0 e) 46 0 (s.extract 0 e).size with
        | none => s.extract 0 e
        | some d =>
          let e2 := stripZerosAux (s.extract 0 e) d (s.extract 0 e).size
          (s.extract 0 e).extract 0 (if e2 == d + 1 then d else e2))
        = s.extract 0 e
      rw [hsome]
      dsimp only
      have hsz_e : (s.extract 0 e).size = e := by simp [Array.size_extract]; omega
      have hlast_ne : ∃ hlt : e - 1 < s.size, s[e - 1]'hlt ≠ 48 := by
        cases hfix with
        | inl heq' => exact absurd heq' hne
        | inr h => exact h
      obtain ⟨hlt_e, hne_e⟩ := hlast_ne
      have hstrip_e : stripZerosAux (s.extract 0 e) dot (s.extract 0 e).size = e := by
        rw [hsz_e]
        cases he_cases : e with
        | zero => omega
        | succ e' =>
          conv => lhs; unfold stripZerosAux
          split
          · next hcond =>
            have hget : (s.extract 0 (e' + 1))[e']'(by rw [Array.size_extract]; omega) =
                s[e']'(by omega) := by
              rw [Array.getElem_extract]; simp
            have hnz : ((s.extract 0 (e' + 1))[e']'(by rw [Array.size_extract]; omega) == (48 : U8)) = false := by
              rw [hget]
              have : e' = e - 1 := by omega
              exact beq_false_of_ne (by simpa [this] using hne_e)
            simp only [hnz, Bool.false_eq_true, ↓reduceIte]
          · rfl
      rw [hstrip_e]
      have hfalse_e : (e == dot + 1) = false := hfalse
      simp only [hfalse_e, Bool.false_eq_true, ↓reduceIte]
      exact Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, by rw [hsz_e]; exact Nat.le_refl _⟩)

/-- Concrete golden vectors for `trim_decimal`: `"0.070" → "0.07"`, `"42.000" → "42"`,
    `"100" → "100"`, `"-0.00" → "-0"`, `"3.14" → "3.14"`. -/
theorem trim_decimal_golden_vectors :
    trim_decimal 16 #[48, 46, 48, 55, 48] = .ok #[48, 46, 48, 55] ∧
    trim_decimal 16 #[52, 50, 46, 48, 48, 48] = .ok #[52, 50] ∧
    trim_decimal 16 #[49, 48, 48] = .ok #[49, 48, 48] ∧
    trim_decimal 16 #[45, 48, 46, 48, 48] = .ok #[45, 48] ∧
    trim_decimal 16 #[51, 46, 49, 52] = .ok #[51, 46, 49, 52] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [trim_decimal_exact 16 _ (by decide) (by decide)]; decide)

/-- Exact specification for `canonical.odin:less_side`: true iff `d` is `.LT` or `.LE`. -/
theorem less_side_exact (d : Expr_Kind) :
    less_side d = .ok (expectedLessSide d) := by
  cases d <;> rfl

end TinyQueryVerified.Stage19CanonicalProof
