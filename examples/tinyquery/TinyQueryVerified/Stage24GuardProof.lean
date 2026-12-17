import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24GuardCaptured
import TinyQueryVerified.Stage24GuardSpec

open LeadinTrusted
open TinyQueryVerified.Stage24GuardCaptured
open TinyQueryVerified.Stage24GuardSpec

namespace TinyQueryVerified.Stage24GuardProof

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) :=
  Int64.toBitVec_inj.mp (by simp [Int64.toBitVec_ofInt, BitVec.ofInt_natCast])

private theorem int64_toInt_ofNat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofNat n).toInt = (n : Int) := by
  rw [int64_ofNat_eq_ofInt]
  exact int64_toInt_ofInt_nat hmax

private theorem odinStringMatchAt_eq_true_iff (s sub : OdinString) (pos : Nat) :
    ∀ n (hn : n ≤ sub.size) (hle : pos + n ≤ s.size),
      odinStringMatchAt s sub pos n = true ↔
        ∀ k (hk : k < n), s[pos + k]'(by omega) = sub[k]'(by omega) := by
  intro n
  induction n with
  | zero =>
    intro hn hle
    simp only [odinStringMatchAt, true_iff]
    intro k hk; omega
  | succ n ih =>
    intro hn hle
    unfold odinStringMatchAt
    have h1 : pos + n < s.size := by omega
    have h2 : n < sub.size := by omega
    simp only [h1, h2, ↓reduceDIte]
    constructor
    · intro h
      split at h
      · rename_i heq
        have hall := (ih (by omega) (by omega)).mp h
        intro k hk
        by_cases hkn : k < n
        · exact hall k hkn
        · have hkeq : k = n := by omega
          subst hkeq
          exact eq_of_beq heq
      · simp at h
    · intro hall
      have heq : (s[pos + n]'h1 == sub[n]'h2) = true := by
        have h' := hall n (Nat.lt_succ_self n)
        simp [h']
      simp only [heq, ↓reduceIte]
      exact (ih (by omega) (by omega)).mpr (fun k hk => hall k (by omega))

private theorem matchAtBoolAux_eq_true_iff (s sub : OdinString) (i : Nat) :
    ∀ rem k, k + rem = sub.size → ∀ (hle : i + sub.size ≤ s.size),
      matchAtBoolAux s sub i k rem = true ↔
        ∀ j, k ≤ j → ∀ (hj2 : j < sub.size), s[i + j]'(by omega) = sub[j]'hj2 := by
  intro rem
  induction rem with
  | zero =>
    intro k _ hle
    simp only [matchAtBoolAux, true_iff]
    intro j _ hj2; omega
  | succ rem ih =>
    intro k hk hle
    unfold matchAtBoolAux
    have h1 : i + k < s.size := by omega
    have h2 : k < sub.size := by omega
    simp only [h1, h2, ↓reduceDIte]
    constructor
    · intro h
      split at h
      · rename_i heq
        have htail := (ih (k + 1) (by omega) hle).mp h
        intro j hj hj2
        by_cases hjk : j = k
        · subst hjk; exact eq_of_beq heq
        · exact htail j (by omega) hj2
      · simp at h
    · intro hall
      have heq : (s[i + k]'h1 == sub[k]'h2) = true := by
        have h' := hall k (Nat.le_refl k) h2
        simp [h']
      simp only [heq, ↓reduceIte]
      exact (ih (k + 1) (by omega) hle).mpr (fun j hj hj2 => hall j (by omega) hj2)

private theorem matchAtBool_eq_odinStringMatchAt (s sub : OdinString) (i : Nat)
    (hle : i + sub.size ≤ s.size) :
    matchAtBool s sub i = odinStringMatchAt s sub i sub.size := by
  unfold matchAtBool
  simp only [hle, ↓reduceIte]
  cases hm : odinStringMatchAt s sub i sub.size
  · cases hb : matchAtBoolAux s sub i 0 sub.size
    · rfl
    · have hall := (matchAtBoolAux_eq_true_iff s sub i sub.size 0 (by omega) hle).mp hb
      have htrue := (odinStringMatchAt_eq_true_iff s sub i sub.size (Nat.le_refl _) hle).mpr
        (fun k hk => hall k (Nat.zero_le k) hk)
      rw [hm] at htrue; cases htrue
  · have hall := (odinStringMatchAt_eq_true_iff s sub i sub.size (Nat.le_refl _) hle).mp hm
    exact (matchAtBoolAux_eq_true_iff s sub i sub.size 0 (by omega) hle).mpr
      (fun j _ hj2 => hall j hj2)

private theorem matchAtBool_eq_true_iff (s sub : OdinString) (i : Nat) :
    matchAtBool s sub i = true ↔ matchAtProp s sub i := by
  unfold matchAtBool matchAtProp
  constructor
  · intro h
    split at h
    · rename_i hle
      have hall := (matchAtBoolAux_eq_true_iff s sub i sub.size 0 (by omega) hle).mp h
      exact ⟨hle, fun k hk => hall k (Nat.zero_le k) hk⟩
    · simp at h
  · intro ⟨hle, hall⟩
    simp only [hle, ↓reduceIte]
    exact (matchAtBoolAux_eq_true_iff s sub i sub.size 0 (by omega) hle).mpr
      (fun j _ hj2 => hall j hj2)

private theorem odinStringIndexAux_ge_zero_eq_contains (s sub : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) :
    ∀ rem i, i + rem + sub.size ≤ s.size + 1 →
      decide (odinStringIndexAux s sub i rem ≥ (0 : I64)) = containsSubstrBoolAux s sub i rem := by
  intro rem
  induction rem with
  | zero =>
    intro i _
    unfold odinStringIndexAux containsSubstrBoolAux
    decide
  | succ rem ih =>
    intro i hrem
    unfold odinStringIndexAux containsSubstrBoolAux
    have hle : i + sub.size ≤ s.size := by omega
    simp only [hle, ↓reduceIte]
    rw [← matchAtBool_eq_odinStringMatchAt s sub i hle]
    cases hmb : matchAtBool s sub i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)
    · simp only [↓reduceIte]
      have hi_le : (i : Int) ≤ i64MaxInt := by omega
      have hge : (Int64.ofNat i ≥ (0 : I64)) := by
        show (0 : Int64) ≤ Int64.ofNat i
        rw [Int64.le_iff_toInt_le, int64_toInt_ofNat hi_le]
        have h0 : (0 : Int64).toInt = 0 := rfl
        omega
      exact decide_eq_true hge

private theorem odinStringIndex_ge_zero_eq (s sub : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) (hsub : 0 < sub.size) :
    ∃ idx : I64,
      odinStringIndex s sub = .ok idx ∧
      decide (idx ≥ (0 : I64)) = containsSubstrBool s sub := by
  unfold odinStringIndex containsSubstrBool
  have hnotgt : ¬((s.size : Int) > i64MaxInt) := by omega
  have hsub0 : (sub.size == 0) = false := beq_false_of_ne (by omega)
  simp only [hnotgt, hsub0, ↓reduceIte, Bool.false_eq_true]
  by_cases hlt : sub.size > s.size
  · simp only [hlt, ↓reduceIte]
    exact ⟨-1, rfl, by decide⟩
  · simp only [hlt, ↓reduceIte]
    refine ⟨odinStringIndexAux s sub 0 (s.size - sub.size + 1), rfl, ?_⟩
    exact odinStringIndexAux_ge_zero_eq_contains s sub hs (s.size - sub.size + 1) 0 (by omega)

private theorem containsSubstrBoolAux_eq_true_iff (s sub : OdinString) :
    ∀ rem i,
      containsSubstrBoolAux s sub i rem = true ↔
        ∃ j, i ≤ j ∧ j < i + rem ∧ matchAtProp s sub j := by
  intro rem
  induction rem with
  | zero =>
    intro i
    simp only [containsSubstrBoolAux, Bool.false_eq_true, false_iff, not_exists]
    intro j ⟨h1, h2, _⟩; omega
  | succ rem ih =>
    intro i
    unfold containsSubstrBoolAux
    cases hm : matchAtBool s sub i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1)]
      constructor
      · intro ⟨j, h1, h2, hmp⟩; exact ⟨j, by omega, by omega, hmp⟩
      · intro ⟨j, h1, h2, hmp⟩
        by_cases hji : j = i
        · subst hji
          have htrue := (matchAtBool_eq_true_iff s sub j).mpr hmp
          rw [hm] at htrue; cases htrue
        · exact ⟨j, by omega, by omega, hmp⟩
    · simp only [↓reduceIte, true_iff]
      exact ⟨i, Nat.le_refl i, by omega, (matchAtBool_eq_true_iff s sub i).mp hm⟩

private theorem containsSubstrBool_eq_true_iff (s sub : OdinString) (hsub : 0 < sub.size) :
    containsSubstrBool s sub = true ↔ containsSubstrProp s sub := by
  unfold containsSubstrBool containsSubstrProp
  have hsub0 : (sub.size == 0) = false := beq_false_of_ne (by omega)
  simp only [hsub0, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : sub.size > s.size
  · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
    intro i ⟨hle, _⟩; omega
  · simp only [hlt, ↓reduceIte]
    rw [containsSubstrBoolAux_eq_true_iff]
    constructor
    · intro ⟨j, _, _, hmp⟩; exact ⟨j, hmp⟩
    · intro ⟨j, hmp⟩; exact ⟨j, Nat.zero_le j, by have := hmp.1; omega, hmp⟩

/-- Exact specification of `guard.odin:default_guard_policy`. -/
theorem default_guard_policy_exact :
    default_guard_policy = .ok defaultGuardPolicySpec ∧
    defaultGuardPolicySpec.enabled = true ∧
    defaultGuardPolicySpec.topk = (3 : I64) ∧
    defaultGuardPolicySpec.drift_limit = (3 : I64) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Universal exactness and UB-freedom of `guard.odin:normalize_guard_policy`. -/
theorem normalize_guard_policy_exact (p : Guard_Policy) :
    normalize_guard_policy p = .ok (normalizeGuardPolicySpec p) := by
  unfold normalize_guard_policy normalizeGuardPolicySpec
  dsimp only
  generalize (!decide (p.margin > (0.0 : OdinFloat64))) = bm
  generalize (!(decide (p.min_seconds ≥ (0.0 : OdinFloat64)) && decide (p.min_seconds ≤ (1e18 : OdinFloat64)))) = bms
  generalize (!(decide (p.budget_mult > (0.0 : OdinFloat64)) && decide (p.budget_mult ≤ (1e18 : OdinFloat64)))) = bbm
  generalize (!(decide (p.drift_mult > (1.0 : OdinFloat64)) && decide (p.drift_mult ≤ (1e18 : OdinFloat64)))) = bdm
  by_cases h1 : p.topk ≤ (0 : I64) <;> simp only [h1, ↓reduceIte]
  all_goals cases bm <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals cases (!decide (_ < (1.0 : OdinFloat64))) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals cases bms <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals cases bbm <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals cases bdm <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals by_cases h7 : p.drift_limit ≤ (0 : I64) <;> simp only [h7, ↓reduceIte] <;> rfl

/-- Unconditional integer bounds, clamping semantics, preservation of `enabled`,
    and positive-domain identity of `normalize_guard_policy`. -/
theorem normalize_guard_policy_int_invariants (p : Guard_Policy) :
    (normalizeGuardPolicySpec p).enabled = p.enabled ∧
    (normalizeGuardPolicySpec p).topk > (0 : I64) ∧
    (normalizeGuardPolicySpec p).drift_limit > (0 : I64) ∧
    (p.topk ≤ (0 : I64) → (normalizeGuardPolicySpec p).topk = (3 : I64)) ∧
    (p.topk > (0 : I64) → (normalizeGuardPolicySpec p).topk = p.topk) ∧
    (p.drift_limit ≤ (0 : I64) → (normalizeGuardPolicySpec p).drift_limit = (3 : I64)) ∧
    (p.drift_limit > (0 : I64) → (normalizeGuardPolicySpec p).drift_limit = p.drift_limit) := by
  unfold normalizeGuardPolicySpec
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : p.topk ≤ (0 : I64)
    · simp only [h, ↓reduceIte]; decide
    · simp only [h, ↓reduceIte]
      show (0 : Int64) < p.topk
      rw [Int64.lt_iff_toInt_lt]
      have hnot : ¬(p.topk.toInt ≤ (0 : Int64).toInt) := fun hle => h (Int64.le_iff_toInt_le.mpr hle)
      omega
  · by_cases h : p.drift_limit ≤ (0 : I64)
    · simp only [h, ↓reduceIte]; decide
    · simp only [h, ↓reduceIte]
      show (0 : Int64) < p.drift_limit
      rw [Int64.lt_iff_toInt_lt]
      have hnot : ¬(p.drift_limit.toInt ≤ (0 : Int64).toInt) := fun hle => h (Int64.le_iff_toInt_le.mpr hle)
      omega
  · intro h; simp [h]
  · intro h
    have hnot : ¬(p.topk ≤ (0 : I64)) := by
      intro hle
      have h1 := Int64.lt_iff_toInt_lt.mp h
      have h2 := Int64.le_iff_toInt_le.mp hle
      omega
    simp [hnot]
  · intro h; simp [h]
  · intro h
    have hnot : ¬(p.drift_limit ≤ (0 : I64)) := by
      intro hle
      have h1 := Int64.lt_iff_toInt_lt.mp h
      have h2 := Int64.le_iff_toInt_le.mp hle
      omega
    simp [hnot]

private theorem ite_elim {α : Type} {c : Prop} [Decidable c] {a b : α} (P : α → Prop)
    (ht : c → P a) (hf : ¬c → P b) : P (if c then a else b) := by
  by_cases h : c
  · simpa [h] using ht h
  · simpa [h] using hf h

/-- Under standard IEEE-754 constant ordering (`StandardGuardFloatOrder`),
    `normalize_guard_policy` is idempotent, leaves `default_guard_policy` fixed,
    and guarantees strictly valid finite ranges on all fields (excluding NaN and ±Inf). -/
theorem normalize_guard_policy_idempotent_and_default_fixed
    (hord : StandardGuardFloatOrder) :
    (∀ p : Guard_Policy,
      normalize_guard_policy (normalizeGuardPolicySpec p) = .ok (normalizeGuardPolicySpec p)) ∧
    normalize_guard_policy defaultGuardPolicySpec = .ok defaultGuardPolicySpec ∧
    (∀ p : Guard_Policy,
      let q := normalizeGuardPolicySpec p
      q.topk > (0 : I64) ∧
      q.drift_limit > (0 : I64) ∧
      (q.margin > (0.0 : OdinFloat64)) ∧
      (q.margin < (1.0 : OdinFloat64)) ∧
      (q.min_seconds ≥ (0.0 : OdinFloat64) ∧ q.min_seconds ≤ (1e18 : OdinFloat64)) ∧
      (q.budget_mult > (0.0 : OdinFloat64) ∧ q.budget_mult ≤ (1e18 : OdinFloat64)) ∧
      (q.drift_mult > (1.0 : OdinFloat64) ∧ q.drift_mult ≤ (1e18 : OdinFloat64))) := by
  obtain ⟨h15_0, h15_1, h95_0, h95_1, h0_0, h0_hi, h20_0, h20_hi, h2_0, h2_hi, h15_1b, h15_hi⟩ := hord
  have hbounds : ∀ p : Guard_Policy,
      let q := normalizeGuardPolicySpec p
      q.topk > (0 : I64) ∧
      q.drift_limit > (0 : I64) ∧
      (q.margin > (0.0 : OdinFloat64)) ∧
      (q.margin < (1.0 : OdinFloat64)) ∧
      (q.min_seconds ≥ (0.0 : OdinFloat64) ∧ q.min_seconds ≤ (1e18 : OdinFloat64)) ∧
      (q.budget_mult > (0.0 : OdinFloat64) ∧ q.budget_mult ≤ (1e18 : OdinFloat64)) ∧
      (q.drift_mult > (1.0 : OdinFloat64) ∧ q.drift_mult ≤ (1e18 : OdinFloat64)) := by
    intro p
    have hint := normalize_guard_policy_int_invariants p
    refine ⟨hint.2.1, hint.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · unfold normalizeGuardPolicySpec; dsimp only
      exact ite_elim (fun x => x > (0.0 : OdinFloat64))
        (fun _ => h95_0)
        (fun _ => ite_elim (fun x => x > (0.0 : OdinFloat64)) (fun _ => h15_0) (fun h => by
          by_cases hgt : p.margin > (0.0 : OdinFloat64)
          · exact hgt
          · exfalso; apply h; simp [hgt]))
    · unfold normalizeGuardPolicySpec; dsimp only
      exact ite_elim (fun x => x < (1.0 : OdinFloat64))
        (fun _ => h95_1)
        (fun h => by
          by_cases hlt : (if (!decide (p.margin > (0.0 : OdinFloat64))) = true then (0.15 : OdinFloat64) else p.margin) < (1.0 : OdinFloat64)
          · exact hlt
          · exfalso; exact h (by simp only [hlt, decide_false, Bool.not_false]))
    · unfold normalizeGuardPolicySpec; dsimp only
      exact ite_elim (fun x => x ≥ (0.0 : OdinFloat64) ∧ x ≤ (1e18 : OdinFloat64))
        (fun _ => ⟨h0_0, h0_hi⟩)
        (fun h => by
          have hb : (decide (p.min_seconds ≥ (0.0 : OdinFloat64)) && decide (p.min_seconds ≤ (1e18 : OdinFloat64))) = true := by
            cases hc : (decide (p.min_seconds ≥ (0.0 : OdinFloat64)) && decide (p.min_seconds ≤ (1e18 : OdinFloat64)))
            · exfalso; apply h; simp [hc]
            · rfl
          have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
          exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
    · unfold normalizeGuardPolicySpec; dsimp only
      exact ite_elim (fun x => x > (0.0 : OdinFloat64) ∧ x ≤ (1e18 : OdinFloat64))
        (fun _ => ⟨h2_0, h2_hi⟩)
        (fun h => by
          have hb : (decide (p.budget_mult > (0.0 : OdinFloat64)) && decide (p.budget_mult ≤ (1e18 : OdinFloat64))) = true := by
            cases hc : (decide (p.budget_mult > (0.0 : OdinFloat64)) && decide (p.budget_mult ≤ (1e18 : OdinFloat64)))
            · exfalso; apply h; simp [hc]
            · rfl
          have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
          exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
    · unfold normalizeGuardPolicySpec; dsimp only
      exact ite_elim (fun x => x > (1.0 : OdinFloat64) ∧ x ≤ (1e18 : OdinFloat64))
        (fun _ => ⟨h15_1b, h15_hi⟩)
        (fun h => by
          have hb : (decide (p.drift_mult > (1.0 : OdinFloat64)) && decide (p.drift_mult ≤ (1e18 : OdinFloat64))) = true := by
            cases hc : (decide (p.drift_mult > (1.0 : OdinFloat64)) && decide (p.drift_mult ≤ (1e18 : OdinFloat64)))
            · exfalso; apply h; simp [hc]
            · rfl
          have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
          exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
  refine ⟨?_, ?_, hbounds⟩
  · intro p
    rw [normalize_guard_policy_exact]
    congr 1
    have hb := hbounds p
    obtain ⟨htk, hdl, hm0, hm1, ⟨hms0, hmsh⟩, ⟨hbm0, hbmh⟩, ⟨hdm0, hdmh⟩⟩ := hb
    have htk' : ¬((normalizeGuardPolicySpec p).topk ≤ (0 : I64)) := by
      intro hle
      have h1 := Int64.lt_iff_toInt_lt.mp htk
      have h2 := Int64.le_iff_toInt_le.mp hle
      omega
    have hdl' : ¬((normalizeGuardPolicySpec p).drift_limit ≤ (0 : I64)) := by
      intro hle
      have h1 := Int64.lt_iff_toInt_lt.mp hdl
      have h2 := Int64.le_iff_toInt_le.mp hle
      omega
    generalize hq : normalizeGuardPolicySpec p = q at htk' hdl' hm0 hm1 hms0 hmsh hbm0 hbmh hdm0 hdmh ⊢
    unfold normalizeGuardPolicySpec
    simp only [htk', hdl', hm0, hm1, hms0, hmsh, hbm0, hbmh, hdm0, hdmh,
      decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · rw [normalize_guard_policy_exact]
    apply congrArg Result.ok
    unfold normalizeGuardPolicySpec defaultGuardPolicySpec
    have h3 : ¬((3 : I64) ≤ (0 : I64)) := by decide
    simp only [h3, h15_0, h15_1, h20_0, h20_hi, h2_0, h2_hi, h15_1b, h15_hi,
      decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem sliceLoop_three {α β γ : Type} (a b c : α) (st : β)
    (body : α → I64 → β → Result (LoopStep β γ)) :
    sliceLoop #[a, b, c] st body =
      (match body a (Int64.ofInt 0) st with
      | .ub m => .ub m
      | .ok (.brk st1) => .ok (.done st1)
      | .ok (.ret r) => .ok (.ret r)
      | .ok (.cont st1) =>
        match body b (Int64.ofInt 1) st1 with
        | .ub m => .ub m
        | .ok (.brk st2) => .ok (.done st2)
        | .ok (.ret r) => .ok (.ret r)
        | .ok (.cont st2) =>
          match body c (Int64.ofInt 2) st2 with
          | .ub m => .ub m
          | .ok (.brk st3) => .ok (.done st3)
          | .ok (.ret r) => .ok (.ret r)
          | .ok (.cont st3) => .ok (.done st3)) := by
  unfold sliceLoop
  have hsz : #[a, b, c].size = 3 := rfl
  have hnot : ¬((#[a, b, c].size : Int) > i64MaxInt) := by
    rw [hsz]; unfold i64MaxInt; omega
  simp only [hnot, ↓reduceIte]
  unfold sliceLoopAux
  have h0 : (0 : Nat) < #[a, b, c].size := by rw [hsz]; omega
  simp only [h0, ↓reduceDIte]
  have ha : #[a, b, c][0]'h0 = a := rfl
  rw [ha]
  dsimp only [Bind.bind]
  have h0i : (Int64.ofInt (0 : Nat)) = Int64.ofInt 0 := rfl
  rw [h0i]
  cases hba : body a (Int64.ofInt 0) st with
  | ub m => rfl
  | ok step1 =>
    cases step1 with
    | brk st1 => rfl
    | ret r => rfl
    | cont st1 =>
      unfold sliceLoopAux
      have h1 : (0 + 1 : Nat) < #[a, b, c].size := by rw [hsz]; omega
      simp only [h1, ↓reduceDIte]
      have hb : #[a, b, c][0 + 1]'h1 = b := rfl
      rw [hb]
      dsimp only [Bind.bind]
      have h1i : (Int64.ofInt ((0 + 1 : Nat) : Int)) = Int64.ofInt 1 := rfl
      rw [h1i]
      cases hbb : body b (Int64.ofInt 1) st1 with
      | ub m => rfl
      | ok step2 =>
        cases step2 with
        | brk st2 => rfl
        | ret r => rfl
        | cont st2 =>
          unfold sliceLoopAux
          have h2 : (0 + 1 + 1 : Nat) < #[a, b, c].size := by rw [hsz]; omega
          simp only [h2, ↓reduceDIte]
          have hc : #[a, b, c][0 + 1 + 1]'h2 = c := rfl
          rw [hc]
          dsimp only [Bind.bind]
          have h2i : (Int64.ofInt ((0 + 1 + 1 : Nat) : Int)) = Int64.ofInt 2 := rfl
          rw [h2i]
          cases hbc : body c (Int64.ofInt 2) st2 with
          | ub m => rfl
          | ok step3 =>
            cases step3 with
            | brk st3 => rfl
            | ret r => rfl
            | cont st3 =>
              unfold sliceLoopAux
              have h3 : ¬((0 + 1 + 1 + 1 : Nat) < #[a, b, c].size) := by rw [hsz]; omega
              simp only [h3, ↓reduceDIte]

private theorem array_map_eq_toList_map {α β : Type} (f : α → β) (s : Array α) :
    s.map f = (s.toList.map f).toArray := by
  apply Array.toList_inj.mp
  simp [Array.toList_map]

private theorem odinStringToLower_ascii {s : OdinString} (hs : isAsciiStr s) :
    odinStringToLower s = .ok (asciiToLowerStr s) := by
  unfold odinStringToLower asciiToLowerStr
  have hno : s.any (fun b => b >= (128 : U8)) = false := by
    cases h : s.any (fun b => b >= (128 : U8))
    · rfl
    · exfalso
      have ⟨i, hi, hge⟩ := Array.any_iff_exists.mp h
      obtain ⟨_, _, hge'⟩ := hge
      have hlt := hs i hi
      have h1 : (s[i]'hi).toNat < 128 := hlt
      have h2 : 128 ≤ (s[i]'hi).toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hge')
      omega
  simp only [hno, Bool.false_eq_true, ↓reduceIte]
  exact congrArg Result.ok (array_map_eq_toList_map odinAsciiToLower s)

private theorem isAscii_asciiToLower (s : OdinString) (hs : isAsciiStr s) :
    isAsciiStr (asciiToLowerStr s) := by
  intro i hi
  simp only [asciiToLowerStr, List.size_toArray, List.length_map, Array.length_toList] at hi
  simp only [asciiToLowerStr, List.getElem_toArray, List.getElem_map, Array.getElem_toList]
  have hlt := hs i hi
  unfold odinAsciiToLower
  split
  · rename_i h
    have h1 : (s[i]'hi).toNat < 128 := hlt
    have h2 : 65 ≤ (s[i]'hi).toNat := (Bool.and_eq_true_iff.mp h).1 |> of_decide_eq_true
    have h3 : (s[i]'hi).toNat ≤ 90 := (Bool.and_eq_true_iff.mp h).2 |> of_decide_eq_true
    show ((s[i]'hi) + (32 : U8)).toNat < 128
    have : ((s[i]'hi) + (32 : U8)).toNat = ((s[i]'hi).toNat + 32) % 256 := rfl
    omega
  · exact hlt

private theorem odinAsciiToLower_idem (b : U8) :
    odinAsciiToLower (odinAsciiToLower b) = odinAsciiToLower b := by
  unfold odinAsciiToLower
  by_cases h : (decide (b ≥ (65 : U8)) && decide (b ≤ (90 : U8))) = true
  · simp only [h, ↓reduceIte]
    have h1 : 65 ≤ b.toNat := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have h2 : b.toNat ≤ 90 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    have hadd : (b + (32 : U8)).toNat = (b.toNat + 32) % 256 := rfl
    have hnot : (decide (b + (32 : U8) ≥ (65 : U8)) && decide (b + (32 : U8) ≤ (90 : U8))) = false := by
      have hgt : ¬ ((b + (32 : U8)) ≤ (90 : U8)) := by
        intro hle
        have hle' : (b + (32 : U8)).toNat ≤ 90 := hle
        omega
      simp [hgt]
    simp [hnot]
  · simp [h]

private theorem asciiToLowerStr_idem (s : OdinString) :
    asciiToLowerStr (asciiToLowerStr s) = asciiToLowerStr s := by
  unfold asciiToLowerStr
  apply Array.toList_inj.mp
  simp [List.map_map, Function.comp_def, odinAsciiToLower_idem]

private theorem isAscii_append {a b : OdinString} (ha : isAsciiStr a) (hb : isAsciiStr b) :
    isAsciiStr (a ++ b) := by
  intro i hi
  by_cases hlt : i < a.size
  · rw [Array.getElem_append_left hlt]; exact ha i hlt
  · rw [Array.getElem_append_right (by omega)]; exact hb (i - a.size) (by simp [Array.size_append] at hi; omega)

private theorem asciiToLowerStr_append (a b : OdinString) :
    asciiToLowerStr (a ++ b) = asciiToLowerStr a ++ asciiToLowerStr b := by
  unfold asciiToLowerStr
  apply Array.toList_inj.mp
  simp [Array.toList_append, List.map_append]

private def isAsciiBoolAux (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h < (128 : U8) then isAsciiBoolAux s (i + 1) rem else false
    else true

private theorem isAsciiBoolAux_sound (s : OdinString) :
    ∀ rem i, isAsciiBoolAux s i rem = true →
      ∀ j (hj : j < s.size), i ≤ j → j < i + rem → s[j]'hj < (128 : U8) := by
  intro rem
  induction rem with
  | zero => intro i _ j _ h1 h2; omega
  | succ rem ih =>
    intro i h j hj h1 h2
    unfold isAsciiBoolAux at h
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte] at h
    split at h
    · rename_i hlt
      by_cases hji : j = i
      · subst hji; exact hlt
      · exact ih (i + 1) h j hj (by omega) (by omega)
    · cases h

private theorem isAscii_of_bool (s : OdinString) (h : isAsciiBoolAux s 0 s.size = true) :
    isAsciiStr s :=
  fun j hj => isAsciiBoolAux_sound s s.size 0 h j hj (Nat.zero_le j) (by omega)

/-- Universal exact specification of `guard.odin:is_timeout_error` on all ASCII strings. -/
theorem is_timeout_error_exact (err : OdinString)
    (hascii : isAsciiStr err) (herr : (err.size : Int) ≤ i64MaxInt) :
    is_timeout_error err = .ok (isTimeoutErrorSpec err) := by
  unfold is_timeout_error isTimeoutErrorSpec
  rw [odinStringToLower_ascii hascii]
  dsimp only [Bind.bind]
  have hlow_sz : ((asciiToLowerStr err).size : Int) ≤ i64MaxInt := by
    simpa [asciiToLowerStr] using herr
  have ⟨i1, hi1, hb1⟩ := odinStringIndex_ge_zero_eq (asciiToLowerStr err) sMarkerStmtTimeout hlow_sz (by decide)
  have ⟨i2, hi2, hb2⟩ := odinStringIndex_ge_zero_eq (asciiToLowerStr err) sMarkerMaxExec hlow_sz (by decide)
  have ⟨i3, hi3, hb3⟩ := odinStringIndex_ge_zero_eq (asciiToLowerStr err) sMarkerExecExceeded hlow_sz (by decide)
  have h1s : (#[(115 : U8), (116 : U8), (97 : U8), (116 : U8), (101 : U8), (109 : U8), (101 : U8), (110 : U8), (116 : U8), (32 : U8), (116 : U8), (105 : U8), (109 : U8), (101 : U8), (111 : U8), (117 : U8), (116 : U8)] : OdinString) = sMarkerStmtTimeout := rfl
  have h2s : (#[(109 : U8), (97 : U8), (120 : U8), (105 : U8), (109 : U8), (117 : U8), (109 : U8), (32 : U8), (115 : U8), (116 : U8), (97 : U8), (116 : U8), (101 : U8), (109 : U8), (101 : U8), (110 : U8), (116 : U8), (32 : U8), (101 : U8), (120 : U8), (101 : U8), (99 : U8), (117 : U8), (116 : U8), (105 : U8), (111 : U8), (110 : U8)] : OdinString) = sMarkerMaxExec := rfl
  have h3s : (#[(101 : U8), (120 : U8), (101 : U8), (99 : U8), (117 : U8), (116 : U8), (105 : U8), (111 : U8), (110 : U8), (32 : U8), (116 : U8), (105 : U8), (109 : U8), (101 : U8), (32 : U8), (101 : U8), (120 : U8), (99 : U8), (101 : U8), (101 : U8), (100 : U8), (101 : U8), (100 : U8)] : OdinString) = sMarkerExecExceeded := rfl
  rw [h1s, h2s, h3s]
  rw [sliceLoop_three]
  dsimp only [Bind.bind, pure]
  rw [hi1]
  cases hc1 : containsSubstrBool (asciiToLowerStr err) sMarkerStmtTimeout
  · rw [hc1] at hb1
    have hng1 : ¬(i1 ≥ (0 : I64)) := of_decide_eq_false hb1
    simp only [hng1, ↓reduceIte, Bool.false_or]
    rw [hi2]
    cases hc2 : containsSubstrBool (asciiToLowerStr err) sMarkerMaxExec
    · rw [hc2] at hb2
      have hng2 : ¬(i2 ≥ (0 : I64)) := of_decide_eq_false hb2
      simp only [hng2, ↓reduceIte, Bool.false_or]
      rw [hi3]
      cases hc3 : containsSubstrBool (asciiToLowerStr err) sMarkerExecExceeded
      · rw [hc3] at hb3
        have hng3 : ¬(i3 ≥ (0 : I64)) := of_decide_eq_false hb3
        simp only [hng3, ↓reduceIte]
      · rw [hc3] at hb3
        have hg3 : i3 ≥ (0 : I64) := of_decide_eq_true hb3
        simp only [hg3, ↓reduceIte]
    · rw [hc2] at hb2
      have hg2 : i2 ≥ (0 : I64) := of_decide_eq_true hb2
      simp only [hg2, ↓reduceIte, Bool.true_or]
  · rw [hc1] at hb1
    have hg1 : i1 ≥ (0 : I64) := of_decide_eq_true hb1
    simp only [hg1, ↓reduceIte, Bool.true_or]

private theorem matchAtProp_append (pre err suf sub : OdinString) (i : Nat)
    (h : matchAtProp err sub i) :
    matchAtProp (pre ++ err ++ suf) sub (pre.size + i) := by
  obtain ⟨hle, hall⟩ := h
  refine ⟨by simp only [Array.size_append]; omega, fun k hk => ?_⟩
  have h1 : pre.size + i + k < (pre ++ err).size := by
    simp only [Array.size_append]; omega
  rw [Array.getElem_append_left h1]
  rw [Array.getElem_append_right (by omega)]
  have hidx : pre.size + i + k - pre.size = i + k := by omega
  simp only [hidx]
  exact hall k hk

private theorem containsSubstrProp_append (pre err suf sub : OdinString)
    (h : containsSubstrProp err sub) :
    containsSubstrProp (pre ++ err ++ suf) sub := by
  obtain ⟨i, hi⟩ := h
  exact ⟨pre.size + i, matchAtProp_append pre err suf sub i hi⟩

/-- Exact iff characterization, empty-string rejection, case-invariance, and prefix/suffix
    monotonicity of `guard.odin:is_timeout_error`. -/
theorem is_timeout_error_iff_and_monotone :
    (∀ err : OdinString, isAsciiStr err → (err.size : Int) ≤ i64MaxInt →
      (is_timeout_error err = .ok true ↔ isTimeoutErrorProp err)) ∧
    is_timeout_error (#[] : OdinString) = .ok false ∧
    (∀ err : OdinString, isAsciiStr err → (err.size : Int) ≤ i64MaxInt →
      is_timeout_error (asciiToLowerStr err) = is_timeout_error err) ∧
    (∀ pre err suf : OdinString,
      isAsciiStr pre → isAsciiStr err → isAsciiStr suf →
      ((pre ++ err ++ suf).size : Int) ≤ i64MaxInt →
      is_timeout_error err = .ok true →
      is_timeout_error (pre ++ err ++ suf) = .ok true) := by
  have hiff : ∀ err : OdinString, isAsciiStr err → (err.size : Int) ≤ i64MaxInt →
      (is_timeout_error err = .ok true ↔ isTimeoutErrorProp err) := by
    intro err hascii herr
    rw [is_timeout_error_exact err hascii herr]
    unfold isTimeoutErrorSpec isTimeoutErrorProp
    simp only [Result.ok.injEq, Bool.or_eq_true]
    rw [containsSubstrBool_eq_true_iff (asciiToLowerStr err) sMarkerStmtTimeout (by decide),
        containsSubstrBool_eq_true_iff (asciiToLowerStr err) sMarkerMaxExec (by decide),
        containsSubstrBool_eq_true_iff (asciiToLowerStr err) sMarkerExecExceeded (by decide)]
    exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
           fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
  refine ⟨hiff, ?_, ?_, ?_⟩
  · rw [is_timeout_error_exact #[] (isAscii_of_bool #[] rfl) (by decide)]
    unfold isTimeoutErrorSpec containsSubstrBool
    decide
  · intro err hascii herr
    rw [is_timeout_error_exact err hascii herr,
        is_timeout_error_exact (asciiToLowerStr err) (isAscii_asciiToLower err hascii) (by simpa [asciiToLowerStr] using herr)]
    unfold isTimeoutErrorSpec
    rw [asciiToLowerStr_idem]
  · intro pre err suf hpre herr_a hsuf hbig htrue
    have herr : (err.size : Int) ≤ i64MaxInt := by
      simp only [Array.size_append] at hbig; omega
    have hbig_a : isAsciiStr (pre ++ err ++ suf) := isAscii_append (isAscii_append hpre herr_a) hsuf
    have hp := (hiff err herr_a herr).mp htrue
    apply (hiff (pre ++ err ++ suf) hbig_a hbig).mpr
    unfold isTimeoutErrorProp at hp ⊢
    rw [asciiToLowerStr_append, asciiToLowerStr_append]
    rcases hp with h | h | h
    · exact Or.inl (containsSubstrProp_append (asciiToLowerStr pre) (asciiToLowerStr err) (asciiToLowerStr suf) _ h)
    · exact Or.inr (Or.inl (containsSubstrProp_append (asciiToLowerStr pre) (asciiToLowerStr err) (asciiToLowerStr suf) _ h))
    · exact Or.inr (Or.inr (containsSubstrProp_append (asciiToLowerStr pre) (asciiToLowerStr err) (asciiToLowerStr suf) _ h))

private theorem containsSubstrBool_false_of_lt (s sub : OdinString)
    (hsub : 0 < sub.size) (hlt : s.size < sub.size) :
    containsSubstrBool s sub = false := by
  cases h : containsSubstrBool s sub
  · rfl
  · exfalso
    have ⟨i, hle, _⟩ := (containsSubstrBool_eq_true_iff s sub hsub).mp h
    omega

private def firstByteAbsentAux (s : OdinString) (c : U8) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h == c then false
      else firstByteAbsentAux s c (i + 1) rem
    else true

private theorem firstByteAbsentAux_sound (s : OdinString) (c : U8) :
    ∀ rem i, firstByteAbsentAux s c i rem = true →
      ∀ j (hj : j < s.size), i ≤ j → j < i + rem → s[j]'hj ≠ c := by
  intro rem
  induction rem with
  | zero =>
    intro i _ j _ h1 h2; omega
  | succ rem ih =>
    intro i h j hj h1 h2
    unfold firstByteAbsentAux at h
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte] at h
    split at h
    · cases h
    · rename_i hne
      by_cases hji : j = i
      · subst hji
        intro heq; apply hne; simp [heq]
      · exact ih (i + 1) h j hj (by omega) (by omega)

private theorem containsSubstrBool_false_of_first_byte_absent (s sub : OdinString)
    (hsub : 0 < sub.size)
    (habs : firstByteAbsentAux s (sub[0]'hsub) 0 (s.size - sub.size + 1) = true) :
    containsSubstrBool s sub = false := by
  cases h : containsSubstrBool s sub
  · rfl
  · exfalso
    have ⟨i, hle, hall⟩ := (containsSubstrBool_eq_true_iff s sub hsub).mp h
    have h0 := hall 0 hsub
    simp only [Nat.add_zero] at h0
    exact firstByteAbsentAux_sound s (sub[0]'hsub) (s.size - sub.size + 1) 0 habs i (by omega) (Nat.zero_le i) (by omega) h0

/-- Canonical PostgreSQL / MySQL timeout classification witnesses and non-timeout rejection. -/
theorem is_timeout_error_canonical_witnesses :
    is_timeout_error wPgTimeout = .ok true ∧
    is_timeout_error wMysqlMaxExec = .ok true ∧
    is_timeout_error wMysqlExecExceeded = .ok true ∧
    is_timeout_error wSyntaxErr = .ok false ∧
    is_timeout_error wConnRefused = .ok false := by
  have hiff := is_timeout_error_iff_and_monotone.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hiff wPgTimeout (isAscii_of_bool _ (by decide)) (by decide)).mpr (Or.inl ⟨34, (matchAtBool_eq_true_iff (asciiToLowerStr wPgTimeout) sMarkerStmtTimeout 34).mp (by decide)⟩)
  · exact (hiff wMysqlMaxExec (isAscii_of_bool _ (by decide)) (by decide)).mpr (Or.inr (Or.inl ⟨33, (matchAtBool_eq_true_iff (asciiToLowerStr wMysqlMaxExec) sMarkerMaxExec 33).mp (by decide)⟩))
  · exact (hiff wMysqlExecExceeded (isAscii_of_bool _ (by decide)) (by decide)).mpr (Or.inr (Or.inr ⟨12, (matchAtBool_eq_true_iff (asciiToLowerStr wMysqlExecExceeded) sMarkerExecExceeded 12).mp (by decide)⟩))
  · rw [is_timeout_error_exact wSyntaxErr (isAscii_of_bool _ (by decide)) (by decide)]
    have h1 := containsSubstrBool_false_of_lt (asciiToLowerStr wSyntaxErr) sMarkerStmtTimeout (by decide) (by decide)
    have h2 := containsSubstrBool_false_of_lt (asciiToLowerStr wSyntaxErr) sMarkerMaxExec (by decide) (by decide)
    have h3 := containsSubstrBool_false_of_lt (asciiToLowerStr wSyntaxErr) sMarkerExecExceeded (by decide) (by decide)
    simp [isTimeoutErrorSpec, h1, h2, h3]
  · rw [is_timeout_error_exact wConnRefused (isAscii_of_bool _ (by decide)) (by decide)]
    have h1 := containsSubstrBool_false_of_first_byte_absent (asciiToLowerStr wConnRefused) sMarkerStmtTimeout (by decide) (by decide)
    have h2 := containsSubstrBool_false_of_lt (asciiToLowerStr wConnRefused) sMarkerMaxExec (by decide) (by decide)
    have h3 := containsSubstrBool_false_of_lt (asciiToLowerStr wConnRefused) sMarkerExecExceeded (by decide) (by decide)
    simp [isTimeoutErrorSpec, h1, h2, h3]

/-- Machine-checked Stage 25 fix-correctness theorems for patched `engine/guard.odin`:
    1. `normalize_guard_policy` sanitizes any IEEE-754 `NaN` on ALL 4 float fields
       (`margin := 0.15`, `min_seconds := 0.0`, `budget_mult := 2.0`, `drift_mult := 1.5`).
    2. `normalize_guard_policy` clamps `+Inf` on ALL 4 float fields
       (`margin := 0.95`, `min_seconds := 0.0`, `budget_mult := 2.0`, `drift_mult := 1.5`).
    3. `is_timeout_error` now detects uppercase and title-case timeout errors
       (`"STATEMENT TIMEOUT"`, `"Statement Timeout"`, `"Maximum Statement Execution"`,
       `"Execution Time Exceeded"`), returning `.ok true` for all four. -/
theorem guard_bugfixes
    (h15_lt_1 : (0.15 : OdinFloat64) < (1.0 : OdinFloat64)) :
    (∀ (nan : OdinFloat64), isNanLike nan →
      ∀ (en : OdinBool) (tk dl : I64),
        let p : Guard_Policy :=
          { enabled := en, topk := tk, margin := nan, min_seconds := nan,
            budget_mult := nan, drift_mult := nan, drift_limit := dl }
        ∃ q : Guard_Policy,
          normalize_guard_policy p = .ok q ∧
          q.margin = (0.15 : OdinFloat64) ∧ q.min_seconds = (0.0 : OdinFloat64) ∧
          q.budget_mult = (2.0 : OdinFloat64) ∧ q.drift_mult = (1.5 : OdinFloat64)) ∧
    (∀ (inf : OdinFloat64), isPosInfLike inf →
      ∀ (en : OdinBool) (tk dl : I64),
        let p : Guard_Policy :=
          { enabled := en, topk := tk, margin := inf, min_seconds := inf,
            budget_mult := inf, drift_mult := inf, drift_limit := dl }
        ∃ q : Guard_Policy,
          normalize_guard_policy p = .ok q ∧
          q.margin = (0.95 : OdinFloat64) ∧ q.min_seconds = (0.0 : OdinFloat64) ∧
          q.budget_mult = (2.0 : OdinFloat64) ∧ q.drift_mult = (1.5 : OdinFloat64)) ∧
    is_timeout_error wUpperStmtTimeout = .ok true ∧
    is_timeout_error wTitleStmtTimeout = .ok true ∧
    is_timeout_error wTitleMaxExec = .ok true ∧
    is_timeout_error wTitleExecExceeded = .ok true := by
  have hiff := is_timeout_error_iff_and_monotone.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nan ⟨h0, _, hge0, hgt1, hle18⟩ en tk dl
    refine ⟨normalizeGuardPolicySpec _, normalize_guard_policy_exact _, ?_, ?_, ?_, ?_⟩ <;>
      simp [normalizeGuardPolicySpec, h0, hge0, hgt1, hle18, h15_lt_1]
  · intro inf ⟨h0, h1, hge0, hgt1, hle18⟩ en tk dl
    refine ⟨normalizeGuardPolicySpec _, normalize_guard_policy_exact _, ?_, ?_, ?_, ?_⟩ <;>
      simp [normalizeGuardPolicySpec, h0, h1, hge0, hgt1, hle18]
  · exact (hiff wUpperStmtTimeout (isAscii_of_bool _ (by decide)) (by decide)).mpr
      (Or.inl ⟨0, (matchAtBool_eq_true_iff (asciiToLowerStr wUpperStmtTimeout) sMarkerStmtTimeout 0).mp (by decide)⟩)
  · exact (hiff wTitleStmtTimeout (isAscii_of_bool _ (by decide)) (by decide)).mpr
      (Or.inl ⟨0, (matchAtBool_eq_true_iff (asciiToLowerStr wTitleStmtTimeout) sMarkerStmtTimeout 0).mp (by decide)⟩)
  · exact (hiff wTitleMaxExec (isAscii_of_bool _ (by decide)) (by decide)).mpr
      (Or.inr (Or.inl ⟨0, (matchAtBool_eq_true_iff (asciiToLowerStr wTitleMaxExec) sMarkerMaxExec 0).mp (by decide)⟩))
  · exact (hiff wTitleExecExceeded (isAscii_of_bool _ (by decide)) (by decide)).mpr
      (Or.inr (Or.inr ⟨0, (matchAtBool_eq_true_iff (asciiToLowerStr wTitleExecExceeded) sMarkerExecExceeded 0).mp (by decide)⟩))

end TinyQueryVerified.Stage24GuardProof
