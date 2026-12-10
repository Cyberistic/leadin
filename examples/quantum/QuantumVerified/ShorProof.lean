import QuantumVerified.ShorCaptured
import QuantumVerified.ShorSpec

namespace QuantumVerified.ShorProof

open LeadinTrusted
open QuantumVerified.ShorCaptured
open QuantumVerified.ShorSpec

private theorem result_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    ((Result.ok x : Result α) >>= f) = f x := rfl

private theorem result_pure_eq {α : Type} (x : α) :
    (pure x : Result α) = .ok x := rfl

private theorem result_bind_ub {α β : Type} (m : String) (f : α → Result β) :
    ((Result.ub m : Result α) >>= f) = .ub m := rfl

private theorem u64Rem_of_ne (a b : U64) (hb : b ≠ 0) : u64Rem a b = .ok (a % b) := by
  have hb0 : (b == 0) = false := by simp [hb]
  unfold u64Rem
  simp only [hb0, Bool.false_eq_true, ↓reduceIte]

private theorem u64Div_of_ne (a b : U64) (hb : b ≠ 0) : u64Div a b = .ok (a / b) := by
  have hb0 : (b == 0) = false := by simp [hb]
  unfold u64Div
  simp only [hb0, Bool.false_eq_true, ↓reduceIte]

private theorem u64Shr_one (e : U64) : u64Shr e (1 : U64) = .ok (e >>> (1 : U64)) := by
  have h1 : ¬ ((1 : U64).toNat ≥ 64) := by decide
  unfold u64Shr
  simp only [h1, ↓reduceIte]

/-- The GCD loop condition `(b != 0)`, abstracted from the captured definition. -/
private def gcdCond (s : U64 × U64) : Result Bool := do
  let (_a, b) := s
  pure (b != 0)

/-- One Euclidean step `(a, b) ↦ (b, a % b)`, abstracted from the captured body. -/
private def gcdBody (s : U64 × U64) : Result (LoopStep (U64 × U64) U64) := do
  let (a, b) := s
  let t ← u64Rem a b
  pure (.cont (b, t))

private theorem gcdBody_of_ne (a b : U64) (hb : b ≠ 0) :
    gcdBody (a, b) = .ok (.cont (b, a % b)) := by
  have hb0 : (b == 0) = false := by simp [hb]
  unfold gcdBody u64Rem
  simp only [hb0, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure_eq]

private theorem gcd_loop (fuel : Nat) (a b : U64) (out : LoopOut (U64 × U64) U64) :
    whileLoop fuel gcdCond gcdBody (a, b) = .ok out →
    ∃ g, out = .done (g, (0 : U64)) ∧ g.toNat = Nat.gcd a.toNat b.toNat := by
  induction fuel generalizing a b out with
  | zero =>
    intro h
    unfold whileLoop at h
    simp at h
  | succ fuel ih =>
    intro h
    unfold whileLoop at h
    have hcond : gcdCond (a, b) = .ok (b != 0) := rfl
    rw [hcond, result_bind_ok] at h
    by_cases hb : b = 0
    · subst hb
      simp at h
      refine ⟨a, h.symm, by simp⟩
    · have hne : (b != 0) = true := by simp [hb]
      simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rw [gcdBody_of_ne a b hb, result_bind_ok] at h
      obtain ⟨g, hout, hgcd⟩ := ih b (a % b) out h
      refine ⟨g, hout, ?_⟩
      rw [hgcd, UInt64.toNat_mod, Nat.gcd_comm b.toNat (a.toNat % b.toNat),
        ← Nat.gcd_rec b.toNat a.toNat, Nat.gcd_comm b.toNat a.toNat]

private theorem gcd_u64_spec (fuel : Nat) (a b g : U64) (h : gcd_u64 fuel a b = .ok g) :
    g.toNat = Nat.gcd a.toNat b.toNat := by
  have h' : (do match ← whileLoop fuel gcdCond gcdBody (a, b) with
      | .ret r => pure r | .done s => pure s.1) = .ok g := h
  cases hl : whileLoop fuel gcdCond gcdBody (a, b) with
  | ub msg =>
    rw [hl] at h'
    change (Result.ub msg : Result U64) = .ok g at h'
    cases h'
  | ok out =>
    obtain ⟨g', hout, hgcd⟩ := gcd_loop fuel a b out hl
    rw [hl, hout] at h'
    change (Result.ok g' : Result U64) = .ok g at h'
    injection h' with hgg
    rw [← hgg]
    exact hgcd

/-- One step of the 64-step square-and-multiply loop, abstracted from the
captured body (identical `do`-block structure). -/
private def modPowBody (m : U64) (s : U64 × U64 × U64) :
    Result (LoopStep (U64 × U64 × U64) U64) := do
  let (b, e, res) := s
  let mut b : U64 := b
  let mut e : U64 := e
  let mut res : U64 := res
  if ((e &&& (1 : U64)) == (1 : U64)) then do
    res := ← u64Rem (res * b) m
  b := ← u64Rem (b * b) m
  e := ← u64Shr e (1 : U64)
  return .cont (b, e, res)

private theorem modPowBody_step (m b e res : U64) (hm : m ≠ 0) :
    modPowBody m (b, e, res) =
      .ok (.cont ((b * b) % m, e >>> (1 : U64),
        if ((e &&& (1 : U64)) == (1 : U64)) = true then (res * b) % m else res)) := by
  unfold modPowBody
  simp only []
  rw [u64Rem_of_ne (b * b) m hm, u64Rem_of_ne (res * b) m hm, u64Shr_one e]
  by_cases hbit : ((e &&& (1 : U64)) == (1 : U64)) = true
  · simp only [hbit, ↓reduceIte, result_bind_ok, result_pure_eq]
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure_eq]

private theorem nat_mod_two_pow_succ (E k : Nat) :
    E % 2 ^ (k + 1) = E % 2 ^ k + 2 ^ k * ((E / 2 ^ k) % 2) := by
  have hX : (0 : Nat) < 2 ^ k := Nat.pow_pos (by decide)
  have hpow : (2 : Nat) ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have h1 : 2 ^ k * (E / 2 ^ k) + E % 2 ^ k = E := Nat.div_add_mod E (2 ^ k)
  have h2 : 2 * ((E / 2 ^ k) / 2) + (E / 2 ^ k) % 2 = E / 2 ^ k :=
    Nat.div_add_mod (E / 2 ^ k) 2
  have ha : E % 2 ^ k < 2 ^ k := Nat.mod_lt E hX
  have hlt : E % 2 ^ k + 2 ^ k * ((E / 2 ^ k) % 2) < 2 ^ (k + 1) := by
    rw [hpow]
    have hr : (E / 2 ^ k) % 2 = 0 ∨ (E / 2 ^ k) % 2 = 1 := by
      have := Nat.mod_lt (E / 2 ^ k) (show 0 < 2 by omega)
      omega
    rcases hr with hr0 | hr1
    · rw [hr0]
      simp only [Nat.mul_zero, Nat.add_zero]
      omega
    · rw [hr1]
      simp only [Nat.mul_one]
      omega
  have hE : E = 2 ^ (k + 1) * ((E / 2 ^ k) / 2) + (E % 2 ^ k + 2 ^ k * ((E / 2 ^ k) % 2)) := by
    calc E = 2 ^ k * (E / 2 ^ k) + E % 2 ^ k := h1.symm
      _ = 2 ^ k * (2 * ((E / 2 ^ k) / 2) + (E / 2 ^ k) % 2) + E % 2 ^ k := by rw [h2]
      _ = (2 ^ k * 2) * ((E / 2 ^ k) / 2) + (2 ^ k * ((E / 2 ^ k) % 2) + E % 2 ^ k) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
      _ = 2 ^ (k + 1) * ((E / 2 ^ k) / 2) + (E % 2 ^ k + 2 ^ k * ((E / 2 ^ k) % 2)) := by
            rw [hpow, Nat.add_comm (2 ^ k * ((E / 2 ^ k) % 2)) (E % 2 ^ k)]
  have hmod : (2 ^ (k + 1) * ((E / 2 ^ k) / 2) +
      (E % 2 ^ k + 2 ^ k * ((E / 2 ^ k) % 2))) % 2 ^ (k + 1) =
      E % 2 ^ k + 2 ^ k * ((E / 2 ^ k) % 2) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [← hE] at hmod
  exact hmod

private theorem modPow_loop (m base exp : U64) (hm1 : 1 < m.toNat)
    (hm32 : m.toNat < 2 ^ 32) (rem : Nat) (cur : Int) (b e res : U64) :
    0 ≤ cur →
    b.toNat = (base.toNat ^ (2 ^ cur.toNat)) % m.toNat →
    e.toNat = exp.toNat / 2 ^ cur.toNat →
    res.toNat = (base.toNat ^ (exp.toNat % 2 ^ cur.toNat)) % m.toNat →
    ∃ b' e' res',
      rangeLoopNat cur rem (b, e, res) (fun _ st => modPowBody m st) =
        .ok (.done (b', e', res')) ∧
      b'.toNat = (base.toNat ^ (2 ^ (cur.toNat + rem))) % m.toNat ∧
      e'.toNat = exp.toNat / 2 ^ (cur.toNat + rem) ∧
      res'.toNat = (base.toNat ^ (exp.toNat % 2 ^ (cur.toNat + rem))) % m.toNat := by
  induction rem generalizing cur b e res with
  | zero =>
    intro _ hb he hres
    refine ⟨b, e, res, rfl, ?_, ?_, ?_⟩
    · simp only [Nat.add_zero]; exact hb
    · simp only [Nat.add_zero]; exact he
    · simp only [Nat.add_zero]; exact hres
  | succ rem ih =>
    intro hcur hb he hres
    have hm0 : m ≠ 0 := by
      intro hmz
      rw [hmz] at hm1
      exact absurd hm1 (by decide)
    have hM : 0 < m.toNat := by omega
    have hbM : b.toNat < m.toNat := by rw [hb]; exact Nat.mod_lt _ hM
    have hresM : res.toNat < m.toNat := by rw [hres]; exact Nat.mod_lt _ hM
    have hb32 : b.toNat < 2 ^ 32 := by omega
    have hres32 : res.toNat < 2 ^ 32 := by omega
    have hprod : res.toNat * b.toNat < 2 ^ 64 := by
      have h : res.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 :=
        Nat.mul_lt_mul_of_lt_of_le hres32 (Nat.le_of_lt hb32) (by decide)
      have h2 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      omega
    have hprodb : b.toNat * b.toNat < 2 ^ 64 := by
      have h : b.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 :=
        Nat.mul_lt_mul_of_lt_of_le hb32 (Nat.le_of_lt hb32) (by decide)
      have h2 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      omega
    have hk1 : (cur + 1).toNat = cur.toNat + 1 := by omega
    have h1t : ((1 : U64).toNat) = 1 := rfl
    have hbit_iff : (((e &&& (1 : U64)) == (1 : U64)) = true) ↔
        (exp.toNat / 2 ^ cur.toNat) % 2 = 1 := by
      constructor
      · intro hbeq
        have heq : e &&& (1 : U64) = 1 := beq_iff_eq.mp hbeq
        have htn := congrArg UInt64.toNat heq
        rw [UInt64.toNat_and, h1t, Nat.and_one_is_mod, he] at htn
        exact htn
      · intro hmod
        have heq : e &&& (1 : U64) = 1 := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_and, h1t, Nat.and_one_is_mod, he]
          exact hmod
        exact beq_iff_eq.mpr heq
    have hb' : ((b * b) % m).toNat =
        (base.toNat ^ (2 ^ (cur + 1).toNat)) % m.toNat := by
      rw [hk1]
      have e1 : ((b * b) % m).toNat = (b.toNat * b.toNat) % m.toNat := by
        rw [UInt64.toNat_mod, UInt64.toNat_mul, Nat.mod_eq_of_lt hprodb]
      rw [e1, hb, ← Nat.mul_mod, ← Nat.pow_add,
        show 2 ^ cur.toNat + 2 ^ cur.toNat = 2 ^ (cur.toNat + 1) from by
          rw [Nat.pow_succ]; omega]
    have he' : (e >>> (1 : U64)).toNat =
        exp.toNat / 2 ^ (cur + 1).toNat := by
      rw [hk1, UInt64.toNat_shiftRight, h1t, show (1 : Nat) % 64 = 1 from rfl,
        Nat.shiftRight_eq_div_pow, he, show (2 : Nat) ^ 1 = 2 from rfl,
        Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have hmodexp := nat_mod_two_pow_succ exp.toNat cur.toNat
    have hres' : (if ((e &&& (1 : U64)) == (1 : U64)) = true then (res * b) % m
        else res).toNat =
        (base.toNat ^ (exp.toNat % 2 ^ (cur + 1).toNat)) % m.toNat := by
      rw [hk1, hmodexp]
      by_cases hbit : ((e &&& (1 : U64)) == (1 : U64)) = true
      · simp only [hbit, ↓reduceIte]
        have hr1 : (exp.toNat / 2 ^ cur.toNat) % 2 = 1 := hbit_iff.mp hbit
        rw [hr1, Nat.mul_one]
        have e1 : ((res * b) % m).toNat = (res.toNat * b.toNat) % m.toNat := by
          rw [UInt64.toNat_mod, UInt64.toNat_mul, Nat.mod_eq_of_lt hprod]
        rw [e1, hres, hb, ← Nat.mul_mod, ← Nat.pow_add]
      · simp only [hbit, ↓reduceIte]
        have hr0 : (exp.toNat / 2 ^ cur.toNat) % 2 = 0 := by
          have hnot1 : ¬ ((exp.toNat / 2 ^ cur.toNat) % 2 = 1) :=
            fun hh => hbit (hbit_iff.mpr hh)
          have hlt2 := Nat.mod_lt (exp.toNat / 2 ^ cur.toNat) (show 0 < 2 by omega)
          omega
        rw [hr0]
        simp only [Nat.mul_zero, Nat.add_zero]
        exact hres
    obtain ⟨b', e', res', hloop', hb'', he'', hres''⟩ :=
      ih (cur + 1) ((b * b) % m) (e >>> (1 : U64))
        (if ((e &&& (1 : U64)) == (1 : U64)) = true then (res * b) % m else res)
        (by omega) hb' he' hres'
    have hexp : (cur + 1).toNat + rem = cur.toNat + (rem + 1) := by omega
    rw [hexp] at hb'' he'' hres''
    refine ⟨b', e', res', ?_, hb'', he'', hres''⟩
    unfold rangeLoopNat
    rw [modPowBody_step m b e res hm0, result_bind_ok]
    exact hloop'

private theorem i64_add_toInt_of_safe {x y : I64}
    (hlo : i64MinInt ≤ x.toInt + y.toInt) (hhi : x.toInt + y.toInt ≤ i64MaxInt) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [Int64.toInt_add]
  have hmin : i64MinInt = -(2 ^ 63 : Int) := rfl
  have hmax : i64MaxInt = 2 ^ 63 - 1 := rfl
  rw [hmin] at hlo
  rw [hmax] at hhi
  apply Int.bmod_eq_of_le <;> omega

private theorem i64_sub_toInt_of_safe {x y : I64}
    (hlo : i64MinInt ≤ x.toInt - y.toInt) (hhi : x.toInt - y.toInt ≤ i64MaxInt) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [Int64.toInt_sub]
  have hmin : i64MinInt = -(2 ^ 63 : Int) := rfl
  have hmax : i64MaxInt = 2 ^ 63 - 1 := rfl
  rw [hmin] at hlo
  rw [hmax] at hhi
  apply Int.bmod_eq_of_le <;> omega

private theorem i64_neg_toInt_of_ne_min {x : I64} (h : x.toInt ≠ i64MinInt) :
    (-x).toInt = -x.toInt := by
  rw [Int64.toInt_neg]
  have hmin : i64MinInt = -(2 ^ 63 : Int) := rfl
  rw [hmin] at h
  have h1 := Int64.le_toInt x
  have h2 := Int64.toInt_lt x
  apply Int.bmod_eq_of_le <;> omega

/-- The continued-fraction loop condition `den != 0`. -/
private def cfCond (s : U64 × U64 × U64 × U64) : Result Bool := do
  let (den, _num, _q_cur, _q_prev) := s
  pure (den != 0)

/-- One continued-fraction step, abstracted from the captured body
(identical `do`-block structure). -/
private def cfBody (a n : U64) (s : U64 × U64 × U64 × U64) :
    Result (LoopStep (U64 × U64 × U64 × U64) (U64 × OdinBool)) := do
  let (den, num, q_cur, q_prev) := s
  let mut den : U64 := den
  let mut num : U64 := num
  let mut q_cur : U64 := q_cur
  let mut q_prev : U64 := q_prev
  let quot : U64 := ← u64Div num den
  let mut rem : U64 := ← u64Rem num den
  let mut q_next : U64 := quot * q_cur + q_prev
  if (q_next >= n) then do
    return .brk (den, num, q_cur, q_prev)
  if (← (if (q_next > (0 : U64)) then (do pure (((← mod_pow a q_next n) == (1 : U64)))) else pure false)) then do
    return .ret (q_next, true)
  q_prev := q_cur
  q_cur := q_next
  num := den
  den := rem
  return .cont (den, num, q_cur, q_prev)

private theorem cfBody_brk (a n den num q_cur q_prev : U64) (hden : den ≠ 0)
    (hge : (num / den) * q_cur + q_prev ≥ n) :
    cfBody a n (den, num, q_cur, q_prev) = .ok (.brk (den, num, q_cur, q_prev)) := by
  unfold cfBody
  simp only []
  rw [u64Div_of_ne num den hden, u64Rem_of_ne num den hden]
  simp only [result_bind_ok, result_pure_eq, hge, ↓reduceIte]

private theorem cfBody_cont_of_zero (a n den num q_cur q_prev : U64) (hden : den ≠ 0)
    (hge : ¬ ((num / den) * q_cur + q_prev ≥ n))
    (hq : ¬ ((num / den) * q_cur + q_prev > (0 : U64))) :
    cfBody a n (den, num, q_cur, q_prev) =
      .ok (.cont (num % den, den, (num / den) * q_cur + q_prev, q_cur)) := by
  unfold cfBody
  simp only []
  rw [u64Div_of_ne num den hden, u64Rem_of_ne num den hden]
  simp only [result_bind_ok, result_pure_eq, hge, hq, Bool.false_eq_true, ↓reduceIte]

private theorem cfBody_ret (a n den num q_cur q_prev : U64) (hden : den ≠ 0)
    (hge : ¬ ((num / den) * q_cur + q_prev ≥ n))
    (hq : (num / den) * q_cur + q_prev > (0 : U64))
    (hmp : mod_pow a ((num / den) * q_cur + q_prev) n = .ok (1 : U64)) :
    cfBody a n (den, num, q_cur, q_prev) =
      .ok (.ret ((num / den) * q_cur + q_prev, true)) := by
  have htf : (((1 : U64) == 1) = true) := rfl
  unfold cfBody
  simp only []
  rw [u64Div_of_ne num den hden, u64Rem_of_ne num den hden]
  simp only [result_bind_ok, result_pure_eq, hge, hq, ↓reduceIte, hmp, htf]

private theorem cfBody_cont_of_ne (a n den num q_cur q_prev t : U64) (hden : den ≠ 0)
    (hge : ¬ ((num / den) * q_cur + q_prev ≥ n))
    (hq : (num / den) * q_cur + q_prev > (0 : U64))
    (hmp : mod_pow a ((num / den) * q_cur + q_prev) n = .ok t) (ht : t ≠ 1) :
    cfBody a n (den, num, q_cur, q_prev) =
      .ok (.cont (num % den, den, (num / den) * q_cur + q_prev, q_cur)) := by
  have htf : (t == 1) = false := by simp [ht]
  unfold cfBody
  simp only []
  rw [u64Div_of_ne num den hden, u64Rem_of_ne num den hden]
  simp only [result_bind_ok, result_pure_eq, hge, hq, ↓reduceIte, hmp, htf,
    Bool.false_eq_true]

private theorem cfBody_ub (a n den num q_cur q_prev : U64) (hden : den ≠ 0) (msg : String)
    (hge : ¬ ((num / den) * q_cur + q_prev ≥ n))
    (hq : (num / den) * q_cur + q_prev > (0 : U64))
    (hmp : mod_pow a ((num / den) * q_cur + q_prev) n = .ub msg) :
    cfBody a n (den, num, q_cur, q_prev) = .ub msg := by
  unfold cfBody
  simp only []
  rw [u64Div_of_ne num den hden, u64Rem_of_ne num den hden]
  simp only [result_bind_ok, result_pure_eq, hge, hq, ↓reduceIte, hmp, result_bind_ub]

theorem gcd_u64_eq_nat_gcd :
    ∀ (fuel : Nat) (a b g : U64),
      gcd_u64 fuel a b = .ok g → g.toNat = Nat.gcd a.toNat b.toNat :=
  fun fuel a b g h => gcd_u64_spec fuel a b g h

theorem gcd_u64_divides_both :
    ∀ (fuel : Nat) (a b g : U64),
      gcd_u64 fuel a b = .ok g → g.toNat ∣ a.toNat ∧ g.toNat ∣ b.toNat := by
  intro fuel a b g h
  have hgcd := gcd_u64_spec fuel a b g h
  rw [hgcd]
  exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩

theorem mod_pow_exact :
    ∀ (base exp m : U64), 1 < m.toNat → m.toNat < 2 ^ 32 →
      mod_pow base exp m = .ok (UInt64.ofNat ((base.toNat ^ exp.toNat) % m.toNat)) := by
  intro base exp m hm1 hm32
  have hm0 : m ≠ 0 := by
    intro hmz
    rw [hmz] at hm1
    exact absurd hm1 (by decide)
  have hM : 0 < m.toNat := by omega
  have hnotle : ¬ (m ≤ (1 : U64)) := by
    rw [UInt64.le_iff_toNat_le]
    have h1t : ((1 : U64).toNat) = 1 := rfl
    rw [h1t]
    omega
  unfold mod_pow
  simp only [hnotle, ↓reduceIte, u64Rem_of_ne base m hm0, result_bind_ok]
  change (do match ← (rangeLoopNat (0 : Int) 64 (base % m, exp, (1 : U64))
      (fun _ st => modPowBody m st)) with
      | .ret r => pure r | .done st => pure st.2.2) =
    .ok (UInt64.ofNat ((base.toNat ^ exp.toNat) % m.toNat))
  have hb0 : (base % m).toNat =
      (base.toNat ^ (2 ^ (0 : Int).toNat)) % m.toNat := by
    rw [UInt64.toNat_mod]
    simp
  have he0 : exp.toNat = exp.toNat / 2 ^ (0 : Int).toNat := by simp
  have hres0 : (1 : U64).toNat =
      (base.toNat ^ (exp.toNat % 2 ^ (0 : Int).toNat)) % m.toNat := by
    have h1t : ((1 : U64).toNat) = 1 := rfl
    rw [h1t]
    simp only [show ((0 : Int).toNat) = 0 from rfl, show (2 : Nat) ^ 0 = 1 from rfl,
      Nat.mod_one, show base.toNat ^ 0 = 1 from rfl, Nat.mod_eq_of_lt hm1]
  obtain ⟨b', e', res', hloop', -, -, hres'⟩ :=
    modPow_loop m base exp hm1 hm32 64 0 (base % m) exp 1 (by omega) hb0 he0 hres0
  have hexp : (0 : Int).toNat + 64 = 64 := rfl
  rw [hexp, Nat.mod_eq_of_lt (UInt64.toNat_lt exp)] at hres'
  have hX : (base.toNat ^ exp.toNat) % m.toNat < 2 ^ 64 := by
    have h1 := Nat.mod_lt (base.toNat ^ exp.toNat) hM
    have h2d : (2 : Nat) ^ 32 ≤ 2 ^ 64 := by decide
    omega
  have hreseq : res' = UInt64.ofNat ((base.toNat ^ exp.toNat) % m.toNat) := by
    apply UInt64.toNat_inj.mp
    rw [hres']
    show ((base.toNat ^ exp.toNat) % m.toNat) =
      ((base.toNat ^ exp.toNat) % m.toNat) % 2 ^ 64
    rw [Nat.mod_eq_of_lt hX]
  rw [hloop']
  simp only [result_bind_ok, result_pure_eq]
  exact congrArg Result.ok hreseq

theorem shor_extract_factor_sound :
    ∀ (fuel : Nat) (a r n f : U64),
      shor_extract_factor fuel a r n = .ok (f, true) →
      1 < f.toNat ∧ f.toNat < n.toNat ∧ f.toNat ∣ n.toNat := by
  intro fuel a r n f h
  unfold shor_extract_factor at h
  by_cases hc1 : (((n ≤ (1 : U64)) || (r == (0 : U64))) ||
      ((r &&& (1 : U64)) == (1 : U64))) = true
  · simp only [hc1, ↓reduceIte, result_pure_eq] at h
    simp at h
  · simp only [hc1, ↓reduceIte] at h
    cases hshr : u64Shr r (1 : U64) with
    | ub msg =>
      simp only [hshr, result_bind_ub] at h
      cases h
    | ok r2 =>
      simp only [hshr, result_bind_ok] at h
      cases hmp : mod_pow a r2 n with
      | ub msg =>
        simp only [hmp, result_bind_ub] at h
        cases h
      | ok x =>
        simp only [hmp, result_bind_ok] at h
        by_cases hc2 : ((x == (1 : U64)) || (x == (n - (1 : U64)))) = true
        · simp only [hc2, ↓reduceIte, result_pure_eq] at h
          simp at h
        · simp only [hc2, ↓reduceIte] at h
          cases hg1 : gcd_u64 fuel (x - 1) n with
          | ub msg =>
            simp only [hg1, result_bind_ub] at h
            cases h
          | ok f1 =>
            simp only [hg1, result_bind_ok] at h
            by_cases hc3 : ((f1 > (1 : U64)) && (f1 < n)) = true
            · simp only [hc3, ↓reduceIte, result_pure_eq] at h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc3
              have hf : f1 = f := congrArg Prod.fst (Result.ok.inj h)
              subst hf
              obtain ⟨-, hd2⟩ := gcd_u64_divides_both fuel (x - 1) n f1 hg1
              exact ⟨UInt64.lt_iff_toNat_lt.mp hc3.1,
                UInt64.lt_iff_toNat_lt.mp hc3.2, hd2⟩
            · simp only [hc3, ↓reduceIte] at h
              cases hg2 : gcd_u64 fuel (x + 1) n with
              | ub msg =>
                simp only [hg2, result_bind_ub] at h
                cases h
              | ok f2 =>
                simp only [hg2, result_bind_ok] at h
                by_cases hc4 : ((f2 > (1 : U64)) && (f2 < n)) = true
                · simp only [hc4, ↓reduceIte, result_pure_eq] at h
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc4
                  have hf : f2 = f := congrArg Prod.fst (Result.ok.inj h)
                  subst hf
                  obtain ⟨-, hd2⟩ := gcd_u64_divides_both fuel (x + 1) n f2 hg2
                  exact ⟨UInt64.lt_iff_toNat_lt.mp hc4.1,
                    UInt64.lt_iff_toNat_lt.mp hc4.2, hd2⟩
                · simp only [hc4, ↓reduceIte, result_pure_eq] at h
                  simp at h

private theorem cf_loop (a n : U64) (hn1 : 1 < n.toNat) (hn32 : n.toNat < 2 ^ 32) :
    ∀ (fuel : Nat) (den num q_cur q_prev r : U64),
      whileLoop fuel cfCond (cfBody a n) (den, num, q_cur, q_prev) =
        .ok (.ret (r, true)) →
      0 < r.toNat ∧ r.toNat < n.toNat ∧ (a.toNat ^ r.toNat) % n.toNat = 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro den num q_cur q_prev r h
    unfold whileLoop at h
    simp at h
  | succ fuel ih =>
    intro den num q_cur q_prev r h
    unfold whileLoop at h
    have hcond : cfCond (den, num, q_cur, q_prev) = .ok (den != 0) := rfl
    rw [hcond, result_bind_ok] at h
    by_cases hden : den = 0
    · subst hden
      simp at h
    · have hnet : (den != 0) = true := by simp [hden]
      simp only [hnet, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hge : (num / den) * q_cur + q_prev ≥ n
      · have hbody := cfBody_brk a n den num q_cur q_prev hden hge
        rw [hbody, result_bind_ok] at h
        change (Result.ok (LoopOut.done (den, num, q_cur, q_prev)) :
          Result (LoopOut (U64 × U64 × U64 × U64) (U64 × OdinBool))) =
          .ok (.ret (r, true)) at h
        cases h
      · by_cases hq : (num / den) * q_cur + q_prev > (0 : U64)
        · cases hmp : mod_pow a ((num / den) * q_cur + q_prev) n with
          | ub msg =>
            have hbody := cfBody_ub a n den num q_cur q_prev hden msg hge hq hmp
            rw [hbody] at h
            simp only [result_bind_ub] at h
            cases h
          | ok t =>
            by_cases ht : t = 1
            · subst ht
              have hbody := cfBody_ret a n den num q_cur q_prev hden hge hq hmp
              rw [hbody, result_bind_ok] at h
              change (Result.ok (LoopOut.ret ((num / den) * q_cur + q_prev, true)) :
                Result (LoopOut (U64 × U64 × U64 × U64) (U64 × OdinBool))) =
                .ok (.ret (r, true)) at h
              injection h with hh
              injection hh with hh2
              have hr : r = (num / den) * q_cur + q_prev :=
                (congrArg Prod.fst hh2).symm
              subst hr
              refine ⟨UInt64.lt_iff_toNat_lt.mp hq, ?_, ?_⟩
              · have hnotle : ¬ n.toNat ≤ ((num / den) * q_cur + q_prev).toNat := by
                  intro hc
                  exact hge (UInt64.le_iff_toNat_le.mpr hc)
                omega
              · have hex := mod_pow_exact a ((num / den) * q_cur + q_prev) n hn1 hn32
                rw [hmp] at hex
                have h1 := congrArg UInt64.toNat (Result.ok.inj hex)
                have hX : (a.toNat ^ ((num / den) * q_cur + q_prev).toNat) % n.toNat <
                    2 ^ 64 := by
                  have h1 := Nat.mod_lt (a.toNat ^ ((num / den) * q_cur + q_prev).toNat)
                    (show 0 < n.toNat by omega)
                  have h2d : (2 : Nat) ^ 32 ≤ 2 ^ 64 := by decide
                  omega
                have h1' : (1 : Nat) =
                    ((a.toNat ^ ((num / den) * q_cur + q_prev).toNat) % n.toNat) % 2 ^ 64 :=
                  h1
                rw [Nat.mod_eq_of_lt hX] at h1'
                exact h1'.symm
            · have hbody := cfBody_cont_of_ne a n den num q_cur q_prev t hden hge hq hmp ht
              rw [hbody, result_bind_ok] at h
              exact ih (num % den) den ((num / den) * q_cur + q_prev) q_cur r h
        · have hbody := cfBody_cont_of_zero a n den num q_cur q_prev hden hge hq
          rw [hbody, result_bind_ok] at h
          exact ih (num % den) den ((num / den) * q_cur + q_prev) q_cur r h

theorem cf_find_period_sound :
    ∀ (fuel : Nat) (y q_pow a n r : U64), n.toNat < 2 ^ 32 →
      cf_find_period fuel y q_pow a n = .ok (r, true) →
      0 < r.toNat ∧ r.toNat < n.toNat ∧ (a.toNat ^ r.toNat) % n.toNat = 1 := by
  intro fuel y q_pow a n r hn32 h
  unfold cf_find_period at h
  by_cases hc1 : (((n ≤ (1 : U64)) || (q_pow == (0 : U64))) ||
      (y == (0 : U64))) = true
  · simp only [hc1, ↓reduceIte, result_pure_eq] at h
    simp at h
  · simp only [hc1, ↓reduceIte] at h
    have hn1 : 1 < n.toNat := by
      by_cases h2 : 2 ≤ n.toNat
      · exact h2
      · exfalso
        have hle : n ≤ (1 : U64) := by
          rw [UInt64.le_iff_toNat_le]
          have h1t : ((1 : U64).toNat) = 1 := rfl
          rw [h1t]
          omega
        exact hc1 (by simp [hle])
    have h' : (do match ← whileLoop fuel cfCond (cfBody a n) (q_pow, y, 0, 1) with
        | .ret v => pure v | .done _ => pure ((0 : U64), false)) = .ok (r, true) := h
    cases hl : whileLoop fuel cfCond (cfBody a n) (q_pow, y, 0, 1) with
    | ub msg =>
      rw [hl] at h'
      change (Result.ub msg : Result (U64 × OdinBool)) = .ok (r, true) at h'
      cases h'
    | ok out =>
      rw [hl] at h'
      cases out with
      | ret v =>
        obtain ⟨r', b'⟩ := v
        change (Result.ok (r', b') : Result (U64 × OdinBool)) = .ok (r, true) at h'
        have hrr : r' = r := congrArg Prod.fst (Result.ok.inj h')
        have hbb : b' = true := congrArg Prod.snd (Result.ok.inj h')
        subst hrr
        subst hbb
        exact cf_loop a n hn1 hn32 fuel q_pow y 0 1 r' hl
      | done s =>
        change (Result.ok ((0 : U64), false) : Result (U64 × OdinBool)) =
          .ok (r, true) at h'
        simp at h'

theorem hadamard_unitary :
    ∀ (p p' : QubitPair), pairSafe p → hadamard_pair p = .ok p' →
      pairNormSq p' = 2 * pairNormSq p ∧
      (pairSafe p' → ∃ p'', hadamard_pair p' = .ok p'' ∧
        p''.a.re.toInt = 2 * p.a.re.toInt ∧ p''.a.im.toInt = 2 * p.a.im.toInt ∧
        p''.b.re.toInt = 2 * p.b.re.toInt ∧ p''.b.im.toInt = 2 * p.b.im.toInt) := by
  intro p p' hsafe hh
  have hp' : p' = ({ a := { re := p.a.re + p.b.re, im := p.a.im + p.b.im }, b := { re := p.a.re - p.b.re, im := p.a.im - p.b.im } } : QubitPair) := by
    unfold hadamard_pair at hh
    simp only [result_pure_eq] at hh
    exact (Result.ok.inj hh).symm
  subst hp'
  unfold pairSafe at hsafe
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hsafe
  have e1 : (p.a.re + p.b.re).toInt = p.a.re.toInt + p.b.re.toInt :=
    i64_add_toInt_of_safe h1 h2
  have e2 : (p.a.im + p.b.im).toInt = p.a.im.toInt + p.b.im.toInt :=
    i64_add_toInt_of_safe h3 h4
  have e3 : (p.a.re - p.b.re).toInt = p.a.re.toInt - p.b.re.toInt :=
    i64_sub_toInt_of_safe h5 h6
  have e4 : (p.a.im - p.b.im).toInt = p.a.im.toInt - p.b.im.toInt :=
    i64_sub_toInt_of_safe h7 h8
  constructor
  · unfold pairNormSq zNormSq
    simp only []
    rw [e1, e2, e3, e4]
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.mul_comm p.b.re.toInt p.a.re.toInt, Int.mul_comm p.b.im.toInt p.a.im.toInt]
    omega
  · intro hsafe'
    unfold pairSafe at hsafe'
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hsafe'
    have g1' : i64MinInt ≤ (p.a.re + p.b.re).toInt + (p.a.re - p.b.re).toInt := g1
    have g2' : (p.a.re + p.b.re).toInt + (p.a.re - p.b.re).toInt ≤ i64MaxInt := g2
    have g3' : i64MinInt ≤ (p.a.im + p.b.im).toInt + (p.a.im - p.b.im).toInt := g3
    have g4' : (p.a.im + p.b.im).toInt + (p.a.im - p.b.im).toInt ≤ i64MaxInt := g4
    have g5' : i64MinInt ≤ (p.a.re + p.b.re).toInt - (p.a.re - p.b.re).toInt := g5
    have g6' : (p.a.re + p.b.re).toInt - (p.a.re - p.b.re).toInt ≤ i64MaxInt := g6
    have g7' : i64MinInt ≤ (p.a.im + p.b.im).toInt - (p.a.im - p.b.im).toInt := g7
    have g8' : (p.a.im + p.b.im).toInt - (p.a.im - p.b.im).toInt ≤ i64MaxInt := g8
    refine ⟨{ a := { re := (p.a.re + p.b.re) + (p.a.re - p.b.re), im := (p.a.im + p.b.im) + (p.a.im - p.b.im) }, b := { re := (p.a.re + p.b.re) - (p.a.re - p.b.re), im := (p.a.im + p.b.im) - (p.a.im - p.b.im) } }, rfl, ?_, ?_, ?_, ?_⟩
    · rw [i64_add_toInt_of_safe g1' g2', e1, e3]; omega
    · rw [i64_add_toInt_of_safe g3' g4', e2, e4]; omega
    · rw [i64_sub_toInt_of_safe g5' g6', e1, e3]; omega
    · rw [i64_sub_toInt_of_safe g7' g8', e2, e4]; omega

theorem phase_s_unitary_and_order4 :
    ∀ (p p1 p2 p3 p4 : QubitPair), zNegSafe p.b →
      phase_s_gate p = .ok p1 → phase_s_gate p1 = .ok p2 →
      phase_s_gate p2 = .ok p3 → phase_s_gate p3 = .ok p4 →
      pairNormSq p1 = pairNormSq p ∧ pauli_z_gate p = .ok p2 ∧ p4 = p := by
  intro p p1 p2 p3 p4 hneg h1 h2 h3 h4
  obtain ⟨hre, him⟩ := hneg
  have hp1 : p1 = ({ a := p.a, b := { re := -p.b.im, im := p.b.re } } : QubitPair) := by
    unfold phase_s_gate at h1
    simp only [result_pure_eq] at h1
    exact (Result.ok.inj h1).symm
  subst hp1
  have hp2 : p2 = ({ a := p.a, b := { re := -p.b.re, im := -p.b.im } } : QubitPair) := by
    unfold phase_s_gate at h2
    simp only [result_pure_eq] at h2
    exact (Result.ok.inj h2).symm
  subst hp2
  have hp3 : p3 = ({ a := p.a, b := { re := -(-p.b.im), im := -p.b.re } } : QubitPair) := by
    unfold phase_s_gate at h3
    simp only [result_pure_eq] at h3
    exact (Result.ok.inj h3).symm
  subst hp3
  have hp4 : p4 = ({ a := p.a, b := { re := -(-p.b.re), im := -(-p.b.im) } } :
      QubitPair) := by
    unfold phase_s_gate at h4
    simp only [result_pure_eq] at h4
    exact (Result.ok.inj h4).symm
  subst hp4
  refine ⟨?_, rfl, by simp⟩
  unfold pairNormSq zNormSq
  simp only []
  rw [i64_neg_toInt_of_ne_min him, Int.neg_mul_neg]
  omega

theorem cnot_unitary_and_involution :
    ∀ (q q1 : QubitQuad), cnot_quad q = .ok q1 →
      quadNormSq q1 = quadNormSq q ∧ cnot_quad q1 = .ok q := by
  intro q q1 h
  have hq1 : q1 = ({ c00 := q.c00, c01 := q.c01, c10 := q.c11, c11 := q.c10 } :
      QubitQuad) := by
    unfold cnot_quad at h
    simp only [result_pure_eq] at h
    exact (Result.ok.inj h).symm
  subst hq1
  constructor
  · unfold quadNormSq
    simp only []
    omega
  · rfl

theorem shor_oracle_reversible_involution :
    ∀ (x y a n : U64),
      (do let p ← shor_oracle_basis x y a n; shor_oracle_basis p.1 p.2 a n) =
        (do let _ ← mod_pow a x n; pure (x, y)) ∧
      (1 < n.toNat → n.toNat < 2 ^ 32 →
        (do let p ← shor_oracle_basis x y a n; shor_oracle_basis p.1 p.2 a n) =
          .ok (x, y)) := by
  intro x y a n
  have horacle : ∀ (x y : U64), shor_oracle_basis x y a n =
      (do let t ← mod_pow a x n; pure (x, y ^^^ t)) := fun _ _ => rfl
  have hmain : (do let p ← shor_oracle_basis x y a n; shor_oracle_basis p.1 p.2 a n) =
      (do let _ ← mod_pow a x n; pure (x, y)) := by
    cases hmp : mod_pow a x n with
    | ub msg =>
      have e1 : shor_oracle_basis x y a n = .ub msg := by
        rw [horacle, hmp, result_bind_ub]
      simp only [e1, result_bind_ub]
    | ok t =>
      have e1 : shor_oracle_basis x y a n = .ok (x, y ^^^ t) := by
        rw [horacle, hmp, result_bind_ok, result_pure_eq]
      simp only [e1, hmp, result_bind_ok, result_pure_eq, horacle]
      rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
  refine ⟨hmain, fun h1 h32 => ?_⟩
  have hmp := mod_pow_exact a x n h1 h32
  rw [hmp] at hmain
  simp only [result_bind_ok, result_pure_eq] at hmain
  exact hmain

private theorem powI_zero (k : Nat) (hk : k % 4 = 0) : powI k = (1, 0) := by
  simp [powI, hk]

private theorem powI_one (k : Nat) (hk : k % 4 = 1) : powI k = (0, 1) := by
  simp [powI, hk]

private theorem powI_two (k : Nat) (hk : k % 4 = 2) : powI k = (-1, 0) := by
  simp [powI, hk]

private theorem powI_three (k : Nat) (hk : k % 4 = 3) : powI k = (0, -1) := by
  simp [powI, hk]

theorem qft_period4_interference :
    ∀ y : Nat, (y % 4 = 0 → normSqP (qftPeriod4Amp y) = 16) ∧
      (y % 4 ≠ 0 → normSqP (qftPeriod4Amp y) = 0) := by
  intro y
  have hcases : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by
    have hlt := Nat.mod_lt y (show 0 < 4 by omega)
    omega
  rcases hcases with h | h | h | h
  · have m2 : (2 * y) % 4 = 0 := by omega
    have m3 : (3 * y) % 4 = 0 := by omega
    constructor
    · intro _
      unfold qftPeriod4Amp normSqP addP
      rw [powI_zero 0 (by omega), powI_zero y h, powI_zero (2 * y) m2,
        powI_zero (3 * y) m3]
      decide
    · intro hne; exact absurd h hne
  · have m2 : (2 * y) % 4 = 2 := by omega
    have m3 : (3 * y) % 4 = 3 := by omega
    constructor
    · intro h0; exact absurd h0 (by omega)
    · intro _
      unfold qftPeriod4Amp normSqP addP
      rw [powI_zero 0 (by omega), powI_one y h, powI_two (2 * y) m2,
        powI_three (3 * y) m3]
      decide
  · have m2 : (2 * y) % 4 = 0 := by omega
    have m3 : (3 * y) % 4 = 2 := by omega
    constructor
    · intro h0; exact absurd h0 (by omega)
    · intro _
      unfold qftPeriod4Amp normSqP addP
      rw [powI_zero 0 (by omega), powI_two y h, powI_zero (2 * y) m2,
        powI_two (3 * y) m3]
      decide
  · have m2 : (2 * y) % 4 = 2 := by omega
    have m3 : (3 * y) % 4 = 1 := by omega
    constructor
    · intro h0; exact absurd h0 (by omega)
    · intro _
      unfold qftPeriod4Amp normSqP addP
      rw [powI_zero 0 (by omega), powI_three y h, powI_two (2 * y) m2,
        powI_one (3 * y) m3]
      decide

theorem shor_end_to_end_15_and_21 :
    (∃ r f, cf_find_period 16 (4 : U64) (16 : U64) (7 : U64) (15 : U64) =
        .ok (r, true) ∧
      shor_extract_factor 16 (7 : U64) r (15 : U64) = .ok (f, true) ∧
      1 < f.toNat ∧ f.toNat < 15 ∧ f.toNat ∣ 15) ∧
    (∃ r f, cf_find_period 16 (11 : U64) (64 : U64) (2 : U64) (21 : U64) =
        .ok (r, true) ∧
      shor_extract_factor 16 (2 : U64) r (21 : U64) = .ok (f, true) ∧
      1 < f.toNat ∧ f.toNat < 21 ∧ f.toNat ∣ 21) := by
  constructor
  · exact ⟨4, 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨6, 7, by decide, by decide, by decide, by decide, by decide⟩

end QuantumVerified.ShorProof
