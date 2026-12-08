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
      simp only [Bool.not_false, ↓reduceIte, result_pure_eq]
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

end LeadinTheory
