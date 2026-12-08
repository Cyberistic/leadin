import LeadinTrusted.Semantics

/-!
# LeadinTheory.Simp

Untrusted proof helpers and simplification lemmas for `LeadinTrusted.Result` and
loop combinators. Bugs in this file cannot compromise soundness because
`LeadinTrusted.Audit` forbids theorem statements from mentioning symbols in
`LeadinTheory`.
-/

namespace LeadinTheory

open LeadinTrusted

@[simp]
theorem result_ok_inj {α : Type u} {a b : α} : (Result.ok a = Result.ok b) ↔ a = b :=
  ⟨fun h => Result.ok.inj h, congrArg Result.ok⟩

@[simp]
theorem result_bind_ok {α β : Type u} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

@[simp]
theorem result_pure_eq {α : Type u} (x : α) :
    (pure x : Result α) = Result.ok x := rfl

theorem sliceLoopAux_bind_no_ub {α σ ρ γ : Type} (s : Array α) (idx : Nat) (st : σ)
    (body : α → I64 → σ → Result (LoopStep σ ρ))
    (cont : LoopOut σ ρ → Result γ)
    (hstep : ∀ k (hk : k < s.size) cur, idx ≤ k →
      ∃ step, body s[k] (Int64.ofInt k) cur = .ok step)
    (hcont : ∀ out, ∃ res, cont out = .ok res) :
    ∃ res, (sliceLoopAux s idx st body >>= cont) = .ok res := by
  unfold sliceLoopAux
  split
  · rename_i hlt
    obtain ⟨step, hbody⟩ := hstep idx hlt st (Nat.le_refl idx)
    simp only [hbody, result_bind_ok]
    cases step with
    | cont st' =>
      apply sliceLoopAux_bind_no_ub s (idx + 1) st' body cont
      · intro k hk cur hle
        exact hstep k hk cur (Nat.le_of_succ_le hle)
      · exact hcont
    | brk st' => exact hcont (.done st')
    | ret r => exact hcont (.ret r)
  · exact hcont (.done st)
termination_by s.size - idx

theorem rangeLoopNat_bind_no_ub {σ ρ γ : Type}
    (cur : Int) (rem : Nat) (st : σ)
    (body : Int64 → σ → Result (LoopStep σ ρ))
    (cont : LoopOut σ ρ → Result γ)
    (hstep : ∀ k < rem, ∀ s, ∃ step, body (Int64.ofInt (cur + k)) s = .ok step)
    (hcont : ∀ out, ∃ res, cont out = .ok res) :
    ∃ res, (rangeLoopNat cur rem st body >>= cont) = .ok res := by
  induction rem generalizing cur st with
  | zero => exact hcont (.done st)
  | succ k ih =>
    unfold rangeLoopNat
    have h0 : cur + (0 : Nat) = cur := by omega
    obtain ⟨step, hbody⟩ := hstep 0 (Nat.zero_lt_succ k) st
    rw [h0] at hbody
    simp only [hbody, result_bind_ok]
    cases step with
    | cont st' =>
      apply ih (cur + 1) st'
      intro j hj s'
      have hidx : cur + 1 + ↑j = cur + ↑(j + 1) := by omega
      rw [hidx]
      exact hstep (j + 1) (Nat.succ_lt_succ hj) s'
    | brk st' => exact hcont (.done st')
    | ret r => exact hcont (.ret r)

theorem whileLoop_bind_no_ub {σ ρ γ : Type}
    (inv : σ → Nat → Prop)
    (fuel : Nat) (st : σ) (bound : Nat)
    (cond : σ → Result Bool)
    (body : σ → Result (LoopStep σ ρ))
    (cont : LoopOut σ ρ → Result γ)
    (hinv : inv st bound)
    (hfuel : bound + 1 ≤ fuel)
    (hcond : ∀ s n, inv s n → ∃ b, cond s = .ok b)
    (hstep : ∀ s n, inv s n → cond s = .ok true →
      ∃ step, body s = .ok step ∧ (∀ s', step = .cont s' → ∃ n', n' < n ∧ inv s' n'))
    (hcont : ∀ out, ∃ res, cont out = .ok res) :
    ∃ res, (whileLoop fuel cond body st >>= cont) = .ok res := by
  induction fuel generalizing st bound with
  | zero => omega
  | succ fuel' ih =>
    unfold whileLoop
    obtain ⟨b, hcb⟩ := hcond st bound hinv
    simp only [hcb, result_bind_ok]
    cases b with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, result_bind_ok]
      exact hcont (.done st)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨step, hb, hnext⟩ := hstep st bound hinv hcb
      simp only [hb, result_bind_ok]
      cases step with
      | cont s' =>
        obtain ⟨n', hlt, hinv'⟩ := hnext s' rfl
        exact ih s' n' hinv' (by omega)
      | brk s' => exact hcont (.done s')
      | ret r => exact hcont (.ret r)

theorem whileLoop_post {σ ρ : Type}
    (inv : σ → Nat → Prop)
    (fuel : Nat) (st : σ) (bound : Nat)
    (cond : σ → Result Bool)
    (body : σ → Result (LoopStep σ ρ))
    (hinv : inv st bound)
    (hfuel : bound + 1 ≤ fuel)
    (hcond : ∀ s n, inv s n → ∃ b, cond s = .ok b)
    (hstep : ∀ s n, inv s n → cond s = .ok true →
      ∃ step, body s = .ok step ∧
        (∀ s', step = .cont s' → ∃ n', n' < n ∧ inv s' n') ∧
        (∀ s', step ≠ .brk s')) :
    ∃ out, whileLoop fuel cond body st = .ok out ∧
      (∀ s', out = .done s' → ∃ n', inv s' n' ∧ cond s' = .ok false) := by
  induction fuel generalizing st bound with
  | zero => omega
  | succ fuel' ih =>
    unfold whileLoop
    obtain ⟨b, hcb⟩ := hcond st bound hinv
    simp only [hcb, result_bind_ok]
    cases b with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨.done st, rfl, fun s' hs => by cases hs; exact ⟨bound, hinv, hcb⟩⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨step, hb, hnext, hnobrk⟩ := hstep st bound hinv hcb
      simp only [hb, result_bind_ok]
      cases step with
      | cont s' =>
        obtain ⟨n', hlt, hinv'⟩ := hnext s' rfl
        exact ih s' n' hinv' (by omega)
      | brk s' => exact absurd rfl (hnobrk s')
      | ret r => exact ⟨.ret r, rfl, fun s' hs => by cases hs⟩

theorem whileLoop_bind_post {σ ρ γ : Type}
    (inv : σ → Nat → Prop)
    (fuel : Nat) (st : σ) (bound : Nat)
    (cond : σ → Result Bool)
    (body : σ → Result (LoopStep σ ρ))
    (cont : LoopOut σ ρ → Result γ)
    (hinv : inv st bound)
    (hfuel : bound + 1 ≤ fuel)
    (hcond : ∀ s n, inv s n → ∃ b, cond s = .ok b)
    (hstep : ∀ s n, inv s n → cond s = .ok true →
      ∃ step, body s = .ok step ∧
        (∀ s', step = .cont s' → ∃ n', n' < n ∧ inv s' n') ∧
        (∀ s', step ≠ .brk s'))
    (hcont_ret : ∀ r, ∃ res, cont (.ret r) = .ok res)
    (hcont_done : ∀ s' n', inv s' n' → cond s' = .ok false → ∃ res, cont (.done s') = .ok res) :
    ∃ res, (whileLoop fuel cond body st >>= cont) = .ok res := by
  obtain ⟨out, hout, hdone⟩ := whileLoop_post inv fuel st bound cond body hinv hfuel hcond hstep
  rw [hout, result_bind_ok]
  cases out with
  | ret r => exact hcont_ret r
  | done s' =>
    obtain ⟨n', hinv', hcf⟩ := hdone s' rfl
    exact hcont_done s' n' hinv' hcf

theorem rangeLoopNatU64_bind_no_ub {σ ρ γ : Type}
    (cur : Nat) (rem : Nat) (st : σ)
    (body : U64 → σ → Result (LoopStep σ ρ))
    (cont : LoopOut σ ρ → Result γ)
    (hstep : ∀ k < rem, ∀ s, ∃ step, body (UInt64.ofNat (cur + k)) s = .ok step)
    (hcont : ∀ out, ∃ res, cont out = .ok res) :
    ∃ res, (rangeLoopNatU64 cur rem st body >>= cont) = .ok res := by
  induction rem generalizing cur st with
  | zero => exact hcont (.done st)
  | succ k ih =>
    unfold rangeLoopNatU64
    obtain ⟨step, hbody⟩ := hstep 0 (Nat.zero_lt_succ k) st
    simp only [Nat.add_zero] at hbody
    simp only [hbody, result_bind_ok]
    cases step with
    | cont st' =>
      apply ih (cur + 1) st'
      intro j hj s'
      have hidx : cur + 1 + j = cur + (j + 1) := by omega
      rw [hidx]
      exact hstep (j + 1) (Nat.succ_lt_succ hj) s'
    | brk st' => exact hcont (.done st')
    | ret r => exact hcont (.ret r)

theorem fixedGet_of_lt {α : Type u} {n : Nat} (a : Vector α n) (i : U64) (hlt : i.toNat < n) :
    fixedGet a i = .ok a[i.toNat] := by
  unfold fixedGet
  simp [hlt]

theorem fixedGetI64_of_lt {α : Type u} {n : Nat} (a : Vector α n) (i : I64)
    (hnn : 0 ≤ i.toInt) (hlt : i.toInt.toNat < n) :
    fixedGetI64 a i = .ok a[i.toInt.toNat] := by
  unfold fixedGetI64
  have hnlt : ¬(i.toInt < 0) := Int.not_lt.mpr hnn
  simp only [hnlt, ↓reduceIte, hlt, ↓reduceDIte]

theorem fixedSet_of_lt {α : Type u} {n : Nat} (a : Vector α n) (i : U64) (v : α) (hlt : i.toNat < n) :
    fixedSet a i v = .ok (a.set i.toNat v hlt) := by
  unfold fixedSet
  simp [hlt]

theorem fixedSetI64_of_lt {α : Type u} {n : Nat} (a : Vector α n) (i : I64) (v : α)
    (hnn : 0 ≤ i.toInt) (hlt : i.toInt.toNat < n) :
    fixedSetI64 a i v = .ok (a.set i.toInt.toNat v hlt) := by
  unfold fixedSetI64
  have hnlt : ¬(i.toInt < 0) := Int.not_lt.mpr hnn
  simp only [hnlt, ↓reduceIte, hlt, ↓reduceDIte]

def natPopAux (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (x % 2) + natPopAux (x / 2) n

theorem natPopAux_le (x n : Nat) : natPopAux x n ≤ n := by
  induction n generalizing x with
  | zero => simp [natPopAux]
  | succ k ih =>
    simp only [natPopAux]
    have := ih (x / 2)
    have : x % 2 < 2 := Nat.mod_lt x (by omega)
    omega

private theorem div_two_eq_shr (z : Nat) : z / 2 = z >>> 1 := by
  simp [Nat.shiftRight_eq_div_pow]

private theorem div_two_and (x y : Nat) : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [div_two_eq_shr, Nat.testBit_shiftRight, Nat.testBit_and,
      Nat.testBit_and, div_two_eq_shr, Nat.testBit_shiftRight,
      div_two_eq_shr, Nat.testBit_shiftRight]

private theorem mod_two_and (x y : Nat) :
    (x &&& y) % 2 = if x % 2 = 1 ∧ y % 2 = 1 then 1 else 0 := by
  have htb := Nat.testBit_and x y 0
  simp only [Nat.testBit_zero] at htb
  have hxv : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hyv : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hxyv : (x &&& y) % 2 = 0 ∨ (x &&& y) % 2 = 1 := by omega
  rcases hxv with hx0 | hx1 <;> rcases hyv with hy0 | hy1 <;> rcases hxyv with hxy0 | hxy1 <;>
    simp_all

theorem natPopAux_and_le (x y n : Nat) :
    natPopAux (x &&& y) n ≤ natPopAux x n := by
  induction n generalizing x y with
  | zero => simp [natPopAux]
  | succ k ih =>
    simp only [natPopAux]
    have hshr := div_two_and x y
    have hmod := mod_two_and x y
    have hih := ih (x / 2) (y / 2)
    rw [hshr]
    split at hmod <;> omega

theorem natPopAux_and_lt_of_bit {x y n k : Nat} (hk : k < n)
    (hx : Nat.testBit x k = true) (hy : Nat.testBit y k = false) :
    natPopAux (x &&& y) n < natPopAux x n := by
  induction n generalizing x y k with
  | zero => omega
  | succ m ih =>
    simp only [natPopAux]
    have hshr := div_two_and x y
    have hdiv_x : ∀ j, Nat.testBit (x / 2) j = Nat.testBit x (j + 1) := by
      intro j; rw [div_two_eq_shr, Nat.testBit_shiftRight]; simp [Nat.add_comm]
    have hdiv_y : ∀ j, Nat.testBit (y / 2) j = Nat.testBit y (j + 1) := by
      intro j; rw [div_two_eq_shr, Nat.testBit_shiftRight]; simp [Nat.add_comm]
    have hmod := mod_two_and x y
    cases k with
    | zero =>
      have hx_tb := Nat.testBit_zero x
      rw [hx] at hx_tb
      have hy_tb := Nat.testBit_zero y
      rw [hy] at hy_tb
      have htail : natPopAux ((x &&& y) / 2) m ≤ natPopAux (x / 2) m := by
        rw [hshr]; exact natPopAux_and_le (x / 2) (y / 2) m
      simp_all
      omega
    | succ k' =>
      have hx' : Nat.testBit (x / 2) k' = true := by rw [hdiv_x]; exact hx
      have hy' : Nat.testBit (y / 2) k' = false := by rw [hdiv_y]; exact hy
      have hlt' : natPopAux ((x &&& y) / 2) m < natPopAux (x / 2) m := by
        rw [hshr]; exact ih (by omega) hx' hy'
      split at hmod <;> omega

theorem u64CountOnesAux_toNat (x : U64) (n : Nat) (hn : n < 2 ^ 64) :
    (u64CountOnesAux x n).toNat = natPopAux x.toNat n := by
  induction n generalizing x with
  | zero => simp [u64CountOnesAux, natPopAux]
  | succ k ih =>
    unfold u64CountOnesAux
    simp only [natPopAux]
    have hshr_nat : (x >>> 1).toNat = x.toNat / 2 := by
      have h1 : (1 : U64).toNat = 1 := rfl
      rw [UInt64.toNat_shiftRight, h1]
      simp [Nat.shiftRight_eq_div_pow]
    have ihk : (u64CountOnesAux (x >>> 1) k).toNat = natPopAux (x.toNat / 2) k := by
      rw [ih (x >>> 1) (by omega), hshr_nat]
    have hpop_le : natPopAux (x.toNat / 2) k ≤ k := natPopAux_le _ _
    have hle_k : (u64CountOnesAux (x >>> 1) k).toNat ≤ k := by rw [ihk]; exact hpop_le
    have h1t : (1 : U64).toNat = 1 := rfl
    have h0t : (0 : U64).toNat = 0 := rfl
    have hand_mod : (x &&& 1).toNat = x.toNat % 2 := by
      rw [UInt64.toNat_and, h1t, Nat.and_one_is_mod]
    by_cases hm : x.toNat % 2 = 1
    · have hx1 : x &&& 1 = 1 := UInt64.toNat_inj.mp (by rw [hand_mod, hm, h1t])
      have hbt : ((x &&& 1) != 0) = true := by rw [hx1]; decide
      simp only [hbt, ↓reduceIte]
      rw [UInt64.toNat_add, h1t, ihk, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hzero : x.toNat % 2 = 0 := by
        have := Nat.mod_lt x.toNat (by omega : 0 < 2)
        omega
      have hx0 : x &&& 1 = 0 := UInt64.toNat_inj.mp (by rw [hand_mod, hzero, h0t])
      have hbf : ((x &&& 1) != 0) = false := by rw [hx0]; decide
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.toNat_add, h0t, ihk, Nat.mod_eq_of_lt (by omega)]
      omega

theorem u64CountOnes_le_64 (x : U64) : (u64CountOnes x).toNat ≤ 64 := by
  unfold u64CountOnes
  rw [u64CountOnesAux_toNat x 64 (by omega)]
  exact natPopAux_le x.toNat 64

theorem u64CountOnes_and_lt {x y : U64} {k : Nat} (hk : k < 64)
    (hx : Nat.testBit x.toNat k = true) (hy : Nat.testBit y.toNat k = false) :
    (u64CountOnes (x &&& y)).toNat < (u64CountOnes x).toNat := by
  unfold u64CountOnes
  rw [u64CountOnesAux_toNat _ 64 (by omega), u64CountOnesAux_toNat _ 64 (by omega), UInt64.toNat_and]
  exact natPopAux_and_lt_of_bit hk hx hy

end LeadinTheory
