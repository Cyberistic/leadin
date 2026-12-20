import LeadinTrusted.Semantics
import LeadinTrusted.IEEE754
import TinyQueryVerified.Stage30BatchCaptured
import TinyQueryVerified.Stage30BatchSpec

open LeadinTrusted
open TinyQueryVerified.Stage30BatchCaptured
open TinyQueryVerified.Stage30BatchSpec

namespace TinyQueryVerified.Stage30BatchProof

-- ---- Small shared helpers for sliceLoop / Int64 / Array ---------------------

private theorem int64_toInt_ofInt_nat (n : Nat) (hn : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 2 ^ 64 := by decide
  rw [Int.bmod_eq_of_le] <;> (unfold i64MaxInt at hn; omega)

private theorem sliceLen_ok {α : Type} (s : Array α) (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt s.size) := by
  unfold sliceLen
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp [hnot]

private theorem sliceSub_full_ok {α : Type} (s : Array α) (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceSub s (0 : I64) (Int64.ofInt s.size) = .ok s := by
  unfold sliceSub
  have h0 : (0 : I64).toInt = 0 := by decide
  rw [h0, int64_toInt_ofInt_nat s.size hs]
  have h1 : ¬ ((0 : Int) < 0) := by omega
  have h2 : ¬ ((s.size : Int) < 0) := by omega
  simp [h1, h2]

private theorem sliceLoopAux_anyFrom {α : Type} (s : Array α) (p : α → Bool) :
    ∀ k idx, idx + k = s.size →
      sliceLoopAux s idx () (fun x _ _ =>
        if p x = true then Result.ok (LoopStep.ret true)
        else Result.ok (LoopStep.cont ())) =
      .ok (if arrayAnyFrom s p idx then LoopOut.ret true else LoopOut.done ()) := by
  intro k
  induction k with
  | zero =>
    intro idx hsum
    rw [sliceLoopAux, arrayAnyFrom]
    have hge : ¬ (idx < s.size) := by omega
    simp [hge]
  | succ m ih =>
    intro idx hsum
    have hlt : idx < s.size := by omega
    rw [sliceLoopAux, arrayAnyFrom]
    simp only [hlt, ↓reduceDIte]
    cases hp : p (s[idx]'hlt)
    · simp only [Bool.false_eq_true, ↓reduceIte, bind]
      exact ih (idx + 1) (by omega)
    · simp [bind]

private theorem sliceLoop_anyFrom {α : Type} (s : Array α) (p : α → Bool)
    (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceLoop s () (fun x _ _ =>
      if p x = true then Result.ok (LoopStep.ret true)
      else Result.ok (LoopStep.cont ())) =
    .ok (if arrayAnyFrom s p 0 then LoopOut.ret true else LoopOut.done ()) := by
  unfold sliceLoop
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  exact sliceLoopAux_anyFrom s p s.size 0 (by omega)

private theorem arrayAnyFrom_iff_exists {α : Type} (s : Array α) (p : α → Bool) :
    ∀ k idx, idx + k = s.size →
      (arrayAnyFrom s p idx = true ↔ ∃ j, ∃ hj : j < s.size, idx ≤ j ∧ p (s[j]'hj) = true) := by
  intro k
  induction k with
  | zero =>
    intro idx hsum
    rw [arrayAnyFrom]
    have hge : ¬ (idx < s.size) := by omega
    simp only [hge, ↓reduceDIte, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj, hle, _⟩
    omega
  | succ m ih =>
    intro idx hsum
    have hlt : idx < s.size := by omega
    rw [arrayAnyFrom]
    simp only [hlt, ↓reduceDIte]
    cases hp : p (s[idx]'hlt)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (idx + 1) (by omega)]
      constructor
      · rintro ⟨j, hj, hle, hpj⟩; exact ⟨j, hj, by omega, hpj⟩
      · rintro ⟨j, hj, hle, hpj⟩
        by_cases heq : j = idx
        · subst heq; rw [hp] at hpj; cases hpj
        · exact ⟨j, hj, by omega, hpj⟩
    · simp only [↓reduceIte, true_iff]
      exact ⟨idx, hlt, Nat.le_refl _, hp⟩

private theorem arrayAnyFrom_zero_iff_mem {α : Type} (s : Array α) (p : α → Bool) :
    arrayAnyFrom s p 0 = true ↔ ∃ x ∈ s.toList, p x = true := by
  rw [arrayAnyFrom_iff_exists s p s.size 0 (by omega)]
  constructor
  · rintro ⟨j, hj, _, hpj⟩
    exact ⟨s[j]'hj, Array.getElem_mem_toList hj, hpj⟩
  · rintro ⟨x, hx, hpx⟩
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    have hj' : j < s.size := by simpa using hj
    exact ⟨j, hj', Nat.zero_le _, by simpa using hpx⟩

private theorem array_contains_iff_mem {α : Type} [BEq α] [LawfulBEq α] (s : Array α) (x : α) :
    s.contains x = true ↔ x ∈ s.toList := by
  simp

-- ---- 1. touches_locked ------------------------------------------------------

/-- Exactness, set-intersection characterization, empty safety, symmetry, and
fail-closed monotonicity of `uop/batch.odin:touches_locked`. -/
theorem touches_locked_exact_symmetric_monotonic
    (tables locked : OdinSlice OdinString) (extra : OdinString)
    (ht : (tables.size : Int) ≤ i64MaxInt) :
    (touches_locked tables locked = .ok (touchesLockedSpec tables locked)) ∧
    (touchesLockedSpec tables locked = true ↔ ∃ t ∈ tables.toList, t ∈ locked.toList) ∧
    (touches_locked #[] locked = .ok false) ∧
    (touches_locked tables #[] = .ok false) ∧
    ((locked.size : Int) ≤ i64MaxInt →
      touches_locked tables locked = touches_locked locked tables) ∧
    (touchesLockedSpec tables locked = true →
      touchesLockedSpec tables (locked.push extra) = true ∧
      touchesLockedSpec (tables.push extra) locked = true) := by
  have hexact : ∀ a b : OdinSlice OdinString, (a.size : Int) ≤ i64MaxInt →
      touches_locked a b = .ok (touchesLockedSpec a b) := by
    intro a b ha
    unfold touches_locked touchesLockedSpec
    have hbody :
        (fun (t : OdinString) (__idx_2 : I64) (__bst_3 : Unit) => do
          if (b.contains t) then do
            return LoopStep.ret (true)
          return LoopStep.cont ()) =
        (fun (t : OdinString) (_ : I64) (_ : Unit) =>
          if b.contains t = true then Result.ok (LoopStep.ret true)
          else Result.ok (LoopStep.cont ())) := by
      funext t i st
      cases b.contains t <;> rfl
    rw [hbody, sliceLoop_anyFrom a (fun t => b.contains t) ha]
    cases arrayAnyFrom a (fun t => b.contains t) 0 <;> rfl
  have hmem : ∀ a b : OdinSlice OdinString,
      touchesLockedSpec a b = true ↔ ∃ t ∈ a.toList, t ∈ b.toList := by
    intro a b
    unfold touchesLockedSpec
    rw [arrayAnyFrom_zero_iff_mem]
    constructor
    · rintro ⟨t, hta, htb⟩
      exact ⟨t, hta, (array_contains_iff_mem b t).mp htb⟩
    · rintro ⟨t, hta, htb⟩
      exact ⟨t, hta, (array_contains_iff_mem b t).mpr htb⟩
  refine ⟨hexact tables locked ht, hmem tables locked, ?_, ?_, ?_, ?_⟩
  · have h0 : ((#[] : OdinSlice OdinString).size : Int) ≤ i64MaxInt := by unfold i64MaxInt; decide
    rw [hexact #[] locked h0]
    unfold touchesLockedSpec arrayAnyFrom
    simp
  · rw [hexact tables #[] ht]
    congr 1
    cases h : touchesLockedSpec tables #[]
    · rfl
    · exfalso
      rcases (hmem tables #[]).mp h with ⟨t, _, ht0⟩
      simp at ht0
  · intro hl
    rw [hexact tables locked ht, hexact locked tables hl]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [hmem tables locked, hmem locked tables]
    exact ⟨fun ⟨t, h1, h2⟩ => ⟨t, h2, h1⟩, fun ⟨t, h1, h2⟩ => ⟨t, h2, h1⟩⟩
  · intro htrue
    rcases (hmem tables locked).mp htrue with ⟨t, ht1, ht2⟩
    constructor
    · exact (hmem tables (locked.push extra)).mpr ⟨t, ht1, by simp [ht2]⟩
    · exact (hmem (tables.push extra) locked).mpr ⟨t, by simp [ht1], ht2⟩

-- ---- 2. atoms_connected + Bug B6 (nil deref) --------------------------------

private def nestedEqBody {α : Type} [BEq α] (b : Array α) (x : α) (_ : I64) (_ : Unit) :
    Result (LoopStep Unit Bool) := do
  match ← sliceLoop b () (fun y _ _ =>
    if (x == y) = true then Result.ok (LoopStep.ret true)
    else Result.ok (LoopStep.cont ())) with
  | .ret r => return LoopStep.ret r
  | .done _ => return LoopStep.cont ()

private theorem nested_eq_loop {α : Type} [BEq α] (a b : Array α)
    (ha : (a.size : Int) ≤ i64MaxInt) (hb : (b.size : Int) ≤ i64MaxInt) :
    sliceLoop a () (nestedEqBody b) =
    .ok (if arrayAnyFrom a (fun x => arrayAnyFrom b (fun y => x == y) 0) 0
         then LoopOut.ret true else LoopOut.done ()) := by
  have houter :
      nestedEqBody b =
      (fun x (_ : I64) (_ : Unit) =>
        if arrayAnyFrom b (fun y => x == y) 0 = true then Result.ok (LoopStep.ret true)
        else Result.ok (LoopStep.cont ())) := by
    funext x i st
    unfold nestedEqBody
    rw [sliceLoop_anyFrom b (fun y => x == y) hb]
    cases arrayAnyFrom b (fun y => x == y) 0 <;> rfl
  rw [houter]
  exact sliceLoop_anyFrom a (fun x => arrayAnyFrom b (fun y => x == y) 0) ha

/-- Exactness, shared-table/param characterization, undirected graph symmetry,
and non-empty reflexivity of `uop/batch.odin:atoms_connected`. -/
theorem atoms_connected_exact_and_symmetric (a b : Atom_Info)
    (hat : (a.tables.size : Int) ≤ i64MaxInt) (hbt : (b.tables.size : Int) ≤ i64MaxInt)
    (hap : (a.param_slots.size : Int) ≤ i64MaxInt) (hbp : (b.param_slots.size : Int) ≤ i64MaxInt) :
    (atoms_connected (some a) (some b) = .ok (atomsConnectedSpec a b)) ∧
    (atomsConnectedSpec a b = true ↔
      (∃ t ∈ a.tables.toList, t ∈ b.tables.toList) ∨
      (∃ p ∈ a.param_slots.toList, p ∈ b.param_slots.toList)) ∧
    (atoms_connected (some a) (some b) = atoms_connected (some b) (some a)) ∧
    ((a.tables.size > 0 ∨ a.param_slots.size > 0) →
      atoms_connected (some a) (some a) = .ok true) := by
  have hex : ∀ x y : Atom_Info,
      (x.tables.size : Int) ≤ i64MaxInt → (y.tables.size : Int) ≤ i64MaxInt →
      (x.param_slots.size : Int) ≤ i64MaxInt → (y.param_slots.size : Int) ≤ i64MaxInt →
      atoms_connected (some x) (some y) = .ok (atomsConnectedSpec x y) := by
    intro x y hxt hyt hxp hyp
    unfold atoms_connected atomsConnectedSpec
    simp only [derefMut, bind, pure]
    have hcongr1 : ∀ f : OdinString → I64 → Unit → Result (LoopStep Unit Bool),
        (∀ a i u, f a i u = nestedEqBody y.tables a i u) →
        sliceLoop x.tables () f =
        .ok (if arrayAnyFrom x.tables (fun ta => arrayAnyFrom y.tables (fun tb => ta == tb) 0) 0
             then LoopOut.ret true else LoopOut.done ()) := by
      intro f hf
      have hfeq : f = nestedEqBody y.tables := funext fun a => funext fun i => funext fun u => hf a i u
      rw [hfeq]
      exact nested_eq_loop x.tables y.tables hxt hyt
    have hcongr2 : ∀ f : I64 → I64 → Unit → Result (LoopStep Unit Bool),
        (∀ a i u, f a i u = nestedEqBody y.param_slots a i u) →
        sliceLoop x.param_slots () f =
        .ok (if arrayAnyFrom x.param_slots (fun pa => arrayAnyFrom y.param_slots (fun pb => pa == pb) 0) 0
             then LoopOut.ret true else LoopOut.done ()) := by
      intro f hf
      have hfeq : f = nestedEqBody y.param_slots := funext fun a => funext fun i => funext fun u => hf a i u
      rw [hfeq]
      exact nested_eq_loop x.param_slots y.param_slots hxp hyp
    rw [hcongr1 _ (fun a _ _ => by unfold nestedEqBody; simp only [bind, pure]; cases sliceLoop y.tables () _ with | ok r => cases r <;> rfl | ub _ => rfl)]
    cases arrayAnyFrom x.tables (fun ta => arrayAnyFrom y.tables (fun tb => ta == tb) 0) 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      rw [hcongr2 _ (fun a _ _ => by unfold nestedEqBody; simp only [bind, pure]; cases sliceLoop y.param_slots () _ with | ok r => cases r <;> rfl | ub _ => rfl)]
      cases arrayAnyFrom x.param_slots (fun pa => arrayAnyFrom y.param_slots (fun pb => pa == pb) 0) 0 <;> rfl
    · simp
  have hmem : ∀ x y : Atom_Info,
      atomsConnectedSpec x y = true ↔
        (∃ t ∈ x.tables.toList, t ∈ y.tables.toList) ∨
        (∃ p ∈ x.param_slots.toList, p ∈ y.param_slots.toList) := by
    intro x y
    unfold atomsConnectedSpec
    simp only [Bool.or_eq_true, arrayAnyFrom_zero_iff_mem, beq_iff_eq]
    constructor
    · rintro (⟨t, ht, ⟨t', ht', heq⟩⟩ | ⟨p, hp, ⟨p', hp', heq⟩⟩)
      · exact Or.inl ⟨t, ht, heq ▸ ht'⟩
      · exact Or.inr ⟨p, hp, heq ▸ hp'⟩
    · rintro (⟨t, ht1, ht2⟩ | ⟨p, hp1, hp2⟩)
      · exact Or.inl ⟨t, ht1, ⟨t, ht2, rfl⟩⟩
      · exact Or.inr ⟨p, hp1, ⟨p, hp2, rfl⟩⟩
  refine ⟨hex a b hat hbt hap hbp, hmem a b, ?_, ?_⟩
  · rw [hex a b hat hbt hap hbp, hex b a hbt hat hbp hap]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [hmem a b, hmem b a]
    exact ⟨fun h => h.elim (fun ⟨t, h1, h2⟩ => Or.inl ⟨t, h2, h1⟩) (fun ⟨p, h1, h2⟩ => Or.inr ⟨p, h2, h1⟩),
           fun h => h.elim (fun ⟨t, h1, h2⟩ => Or.inl ⟨t, h2, h1⟩) (fun ⟨p, h1, h2⟩ => Or.inr ⟨p, h2, h1⟩)⟩
  · intro hne
    rw [hex a a hat hat hap hap]
    congr 1
    apply (hmem a a).mpr
    rcases hne with ht | hp
    · have h0 : 0 < a.tables.size := ht
      exact Or.inl ⟨a.tables[0]'h0, Array.getElem_mem_toList h0, Array.getElem_mem_toList h0⟩
    · have h0 : 0 < a.param_slots.size := hp
      exact Or.inr ⟨a.param_slots[0]'h0, Array.getElem_mem_toList h0, Array.getElem_mem_toList h0⟩

/-- **Machine-proven TinyQuery Bug B6 (`uop/batch.odin:327-340`)**:
`atoms_connected(a, b)` dereferences `a` and `b` without nil checks — crashing
unconditionally when `a == nil`, crashing when `b == nil` and `a.tables` is non-empty,
yet silently returning `.ok false` when `b == nil` and `a` has empty tables & param_slots. -/
theorem bug_b6_atoms_connected_nil_deref (a : Atom_Info) (b : Option Atom_Info)
    (hat : (a.tables.size : Int) ≤ i64MaxInt) :
    (atoms_connected none b = .ub "nil pointer dereference") ∧
    (a.tables.size > 0 → atoms_connected (some a) none = .ub "nil pointer dereference") ∧
    (a.tables = #[] → a.param_slots = #[] → atoms_connected (some a) none = .ok false) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold atoms_connected derefMut
    rfl
  · intro hpos
    unfold atoms_connected derefMut sliceLoop
    have hnot : ¬ ((a.tables.size : Int) > i64MaxInt) := by omega
    simp only [hnot, ↓reduceIte, bind, pure]
    rw [sliceLoopAux]
    simp only [hpos, ↓reduceDIte]
    rfl
  · intro ht hp
    unfold atoms_connected derefMut sliceLoop
    have h0 : ¬ (((#[] : OdinSlice OdinString).size : Int) > i64MaxInt) := by unfold i64MaxInt; decide
    have h0p : ¬ (((#[] : OdinSlice I64).size : Int) > i64MaxInt) := by unfold i64MaxInt; decide
    simp only [ht, hp, h0, h0p, ↓reduceIte, bind, pure]
    rw [sliceLoopAux]
    simp only [Array.size_empty, Nat.not_lt_zero, ↓reduceDIte]
    rw [sliceLoopAux]
    simp

-- ---- 3. append_unique (T = i64) ---------------------------------------------

/-- Exactness, set-union membership, idempotence, duplicate-freedom preservation,
and nil-pointer UB for `uop/batch.odin:append_unique` (monomorphized at `T = i64`). -/
theorem append_unique_exact_idempotent_and_nodup (dst : OdinSlice I64) (val : I64)
    (hs : (dst.size : Int) ≤ i64MaxInt) :
    (append_unique (some dst) val = .ok (some (appendUniqueSpec dst val))) ∧
    (∀ x : I64, x ∈ (appendUniqueSpec dst val).toList ↔ x ∈ dst.toList ∨ x = val) ∧
    (((dst.size + 1 : Nat) : Int) ≤ i64MaxInt →
      append_unique (some (appendUniqueSpec dst val)) val = .ok (some (appendUniqueSpec dst val))) ∧
    (dst.toList.Nodup → (appendUniqueSpec dst val).toList.Nodup) ∧
    (append_unique none val = .ub "nil pointer dereference") := by
  have hex : ∀ s : OdinSlice I64, (s.size : Int) ≤ i64MaxInt →
      append_unique (some s) val = .ok (some (appendUniqueSpec s val)) := by
    intro s hss
    unfold append_unique appendUniqueSpec
    simp only [derefMut, bind, pure]
    rw [sliceLen_ok s hss]
    dsimp only
    rw [sliceSub_full_ok s hss]
    dsimp only
    cases s.contains val <;> rfl
  refine ⟨hex dst hs, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold appendUniqueSpec
    cases hc : dst.contains val
    · simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append,
        List.mem_singleton]
    · simp only [↓reduceIte]
      have hmem : val ∈ dst.toList := (array_contains_iff_mem dst val).mp hc
      exact ⟨fun h => Or.inl h, fun h => h.elim id (fun heq => heq ▸ hmem)⟩
  · intro hs1
    have hsz2 : ((appendUniqueSpec dst val).size : Int) ≤ i64MaxInt := by
      unfold appendUniqueSpec
      cases dst.contains val <;> simp <;> omega
    rw [hex (appendUniqueSpec dst val) hsz2]
    congr 2
    have hhas : (appendUniqueSpec dst val).contains val = true := by
      rw [array_contains_iff_mem]
      unfold appendUniqueSpec
      cases hc : dst.contains val
      · simp
      · exact (array_contains_iff_mem dst val).mp hc
    show (if (appendUniqueSpec dst val).contains val then appendUniqueSpec dst val else (appendUniqueSpec dst val).push val) =
        appendUniqueSpec dst val
    simp only [hhas, ↓reduceIte]
  · intro hnd
    unfold appendUniqueSpec
    cases hc : dst.contains val
    · simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push]
      have hnot : val ∉ dst.toList := fun h => by
        have := (array_contains_iff_mem dst val).mpr h
        rw [hc] at this
        exact Bool.false_ne_true this
      rw [List.nodup_append]
      refine ⟨hnd, by simp [List.Nodup], ?_⟩
      intro a ha b hb heq
      rw [List.mem_singleton] at hb
      subst hb; subst heq
      exact hnot ha
    · exact hnd
  · unfold append_unique derefMut
    rfl

-- ---- 4. Dar '96 Interval Primitives & Core Q ∧ ¬V Soundness/Completeness ----

/-- Unconditional total UB-freedom & exact specification for `interval_is_empty`
and `interval_contains_value`, plus emptiness soundness over non-NaN floats (`Ord`). -/
theorem interval_is_empty_and_contains_exact (r : Semantic_Interval) (v : OdinFloat64) :
    (interval_is_empty r = .ok (intervalEmptySpec r)) ∧
    (interval_contains_value r v = .ok (intervalContainsSpec r v)) ∧
    (∀ {Ord : OdinFloat64 → Prop}, FloatOrdered Ord →
      IntervalOrdered Ord r → Ord v →
      interval_is_empty r = .ok true → interval_contains_value r v = .ok false) := by
  have he : interval_is_empty r = .ok (intervalEmptySpec r) := by
    unfold interval_is_empty intervalEmptySpec
    cases h1 : r.has_lo <;> cases h2 : r.has_hi
    · rfl
    · rfl
    · rfl
    · simp only [Bool.true_and, ↓reduceIte]
      by_cases hgt : r.lo > r.hi
      · simp [hgt, pure]
      · simp only [hgt, ↓reduceIte, decide_false, Bool.false_or]
        cases (r.lo == r.hi) <;> cases r.lo_inc <;> cases r.hi_inc <;> simp [pure]
  have hc : interval_contains_value r v = .ok (intervalContainsSpec r v) := by
    unfold interval_contains_value intervalContainsSpec
    cases r.has_lo <;> cases r.has_hi <;>
    by_cases hlt : v < r.lo <;> by_cases hgt : v > r.hi <;>
    cases (v == r.lo) <;> cases (v == r.hi) <;>
    cases r.lo_inc <;> cases r.hi_inc <;> simp [hlt, hgt, pure]
  refine ⟨he, hc, ?_⟩
  intro Ord hOrd hr hv hempty
  rw [he] at hempty
  have hemptyB : intervalEmptySpec r = true := Result.ok.inj hempty
  rw [hc]
  congr 1
  unfold intervalEmptySpec at hemptyB
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hemptyB
  rcases hemptyB with ⟨⟨hlo, hhi⟩, hcmp⟩
  have hordLo : Ord r.lo := hr.1 hlo
  have hordHi : Ord r.hi := hr.2 hhi
  unfold intervalContainsSpec
  simp only [hlo, hhi, Bool.not_true, Bool.false_or, Bool.and_eq_false_iff, Bool.not_eq_false',
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
  rcases hcmp with hgt | ⟨heq, hinc⟩
  · have hlt_hl : r.hi < r.lo := (hOrd.gt_iff_lt r.lo r.hi).mp hgt
    rcases hOrd.trichotomy v r.lo hv hordLo with hvl | hveq | hlv
    · exact Or.inl (Or.inl hvl)
    · have hhv : r.hi < v := hOrd.lt_of_eq_r r.hi r.lo v hordHi hordLo hv hlt_hl (hOrd.eq_symm v r.lo hv hordLo hveq)
      exact Or.inr (Or.inl ((hOrd.gt_iff_lt v r.hi).mpr hhv))
    · have hhv : r.hi < v := hOrd.lt_trans r.hi r.lo v hordHi hordLo hv hlt_hl hlv
      exact Or.inr (Or.inl ((hOrd.gt_iff_lt v r.hi).mpr hhv))
  · rcases hOrd.trichotomy v r.lo hv hordLo with hvl | hveq | hlv
    · exact Or.inl (Or.inl hvl)
    · have hvhi : (v == r.hi) = true := hOrd.eq_trans v r.lo r.hi hv hordLo hordHi hveq heq
      cases hli : r.lo_inc <;> cases hhi' : r.hi_inc
      · exact Or.inl (Or.inr ⟨hveq, rfl⟩)
      · exact Or.inl (Or.inr ⟨hveq, rfl⟩)
      · exact Or.inr (Or.inr ⟨hvhi, rfl⟩)
      · rw [hli, hhi'] at hinc; cases hinc
    · have hhv : r.hi < v := hOrd.lt_of_eq_l r.hi r.lo v hordHi hordLo hv (hOrd.eq_symm r.lo r.hi hordLo hordHi heq) hlv
      exact Or.inr (Or.inl ((hOrd.gt_iff_lt v r.hi).mpr hhv))

/-- Exactness, prefix preservation, `≤ 2` cardinality bound, non-empty-flagging,
endpoint-order preservation, and nil-pointer UB for `subtract_one_interval`. -/
theorem subtract_one_interval_exact (q v : Semantic_Interval) (arr : OdinSlice Semantic_Interval) :
    (subtract_one_interval q v (some arr) = .ok (some (arr ++ subtractOneSpec q v))) ∧
    ((subtractOneSpec q v).size ≤ 2) ∧
    (∀ i (hi : i < (subtractOneSpec q v).size),
      intervalEmptySpec ((subtractOneSpec q v)[i]'hi) = false) ∧
    (∀ {Ord : OdinFloat64 → Prop}, IntervalOrdered Ord q → IntervalOrdered Ord v →
      ∀ i (hi : i < (subtractOneSpec q v).size),
        IntervalOrdered Ord ((subtractOneSpec q v)[i]'hi)) ∧
    (intervalEmptySpec q = false → intervalEmptySpec v = true →
      subtract_one_interval q v none = .ub "nil pointer dereference") := by
  let leftI : Semantic_Interval :=
    { has_lo := q.has_lo, lo := q.lo, lo_inc := q.lo_inc, has_hi := true, hi := v.lo, hi_inc := !v.lo_inc }
  let rightI : Semantic_Interval :=
    { has_lo := true, lo := v.hi, lo_inc := !v.hi_inc, has_hi := q.has_hi, hi := q.hi, hi_inc := q.hi_inc }
  have hex : subtract_one_interval q v (some arr) = .ok (some (arr ++ subtractOneSpec q v)) := by
    unfold subtract_one_interval subtractOneSpec
    rw [(interval_is_empty_and_contains_exact q (0.0 : OdinFloat64)).1,
        (interval_is_empty_and_contains_exact v (0.0 : OdinFloat64)).1]
    simp only [bind, pure, derefMut]
    cases hq : intervalEmptySpec q
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hv : intervalEmptySpec v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hd1 : (v.has_hi && q.has_lo && (decide (v.hi < q.lo) || (v.hi == q.lo && !(v.hi_inc && q.lo_inc))))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hd2 : (q.has_hi && v.has_lo && (decide (q.hi < v.lo) || (q.hi == v.lo && !(q.hi_inc && v.lo_inc))))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hvlo : v.has_lo <;> cases hvhi : v.has_hi <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · simp
            · rw [(interval_is_empty_and_contains_exact rightI (0.0 : OdinFloat64)).1]
              cases intervalEmptySpec rightI <;> simp
            · rw [(interval_is_empty_and_contains_exact leftI (0.0 : OdinFloat64)).1]
              cases intervalEmptySpec leftI <;> simp
            · rw [(interval_is_empty_and_contains_exact leftI (0.0 : OdinFloat64)).1,
                  (interval_is_empty_and_contains_exact rightI (0.0 : OdinFloat64)).1]
              cases intervalEmptySpec leftI <;> cases intervalEmptySpec rightI <;> simp
              exact Array.toList_inj.mp (by simp)
          · simp
        · simp
      · simp
    · simp
  have hsz : (subtractOneSpec q v).size ≤ 2 := by
    unfold subtractOneSpec
    cases intervalEmptySpec q
    · cases intervalEmptySpec v
      · cases (v.has_hi && q.has_lo && (decide (v.hi < q.lo) || (v.hi == q.lo && !(v.hi_inc && q.lo_inc))))
        · cases (q.has_hi && v.has_lo && (decide (q.hi < v.lo) || (q.hi == v.lo && !(q.hi_inc && v.lo_inc))))
          · cases v.has_lo <;> cases v.has_hi <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · simp
            · split <;> simp
            · split <;> simp
            · split <;> split <;> simp
          · simp
        · simp
      · simp
    · simp
  have hne : ∀ i (hi : i < (subtractOneSpec q v).size),
      intervalEmptySpec ((subtractOneSpec q v)[i]'hi) = false := by
    have aux : ∀ (a : Array Semantic_Interval),
        (∀ x ∈ a.toList, intervalEmptySpec x = false) →
        ∀ i (hi : i < a.size), intervalEmptySpec (a[i]'hi) = false := fun a h i hi =>
      h (a[i]'hi) (Array.getElem_mem_toList hi)
    apply aux
    unfold subtractOneSpec
    cases hq : intervalEmptySpec q
    · cases hv : intervalEmptySpec v
      · cases (v.has_hi && q.has_lo && (decide (v.hi < q.lo) || (v.hi == q.lo && !(v.hi_inc && q.lo_inc))))
        · cases (q.has_hi && v.has_lo && (decide (q.hi < v.lo) || (q.hi == v.lo && !(q.hi_inc && v.lo_inc))))
          · cases hvlo : v.has_lo <;> cases hvhi : v.has_hi <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · simp
            · cases hr : intervalEmptySpec rightI <;> simp [rightI, hr]
            · cases hl : intervalEmptySpec leftI <;> simp [leftI, hl]
            · cases hl : intervalEmptySpec leftI <;> cases hr : intervalEmptySpec rightI <;>
                simp [leftI, rightI, hl, hr]
          · simp [hq]
        · simp [hq]
      · simp [hq]
    · simp
  have hordPres : ∀ {Ord : OdinFloat64 → Prop}, IntervalOrdered Ord q → IntervalOrdered Ord v →
      ∀ i (hi : i < (subtractOneSpec q v).size),
        IntervalOrdered Ord ((subtractOneSpec q v)[i]'hi) := by
    intro Ord hq hv
    have aux : ∀ (a : Array Semantic_Interval),
        (∀ x ∈ a.toList, IntervalOrdered Ord x) →
        ∀ i (hi : i < a.size), IntervalOrdered Ord (a[i]'hi) := fun a h i hi =>
      h (a[i]'hi) (Array.getElem_mem_toList hi)
    apply aux
    unfold subtractOneSpec
    cases intervalEmptySpec q
    · cases intervalEmptySpec v
      · cases (v.has_hi && q.has_lo && (decide (v.hi < q.lo) || (v.hi == q.lo && !(v.hi_inc && q.lo_inc))))
        · cases (q.has_hi && v.has_lo && (decide (q.hi < v.lo) || (q.hi == v.lo && !(q.hi_inc && v.lo_inc))))
          · cases hvlo : v.has_lo <;> cases hvhi : v.has_hi <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · simp
            · cases hr : intervalEmptySpec rightI
              · simp; exact ⟨fun _ => hv.2 hvhi, hq.2⟩
              · simp
            · cases hl : intervalEmptySpec leftI
              · simp; exact ⟨hq.1, fun _ => hv.1 hvlo⟩
              · simp
            · cases hl : intervalEmptySpec leftI <;> cases hr : intervalEmptySpec rightI
              · simp only [Bool.not_false, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]
                rintro x (rfl | rfl)
                · exact ⟨hq.1, fun _ => hv.1 hvlo⟩
                · exact ⟨fun _ => hv.2 hvhi, hq.2⟩
              · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
                rintro x rfl
                exact ⟨hq.1, fun _ => hv.1 hvlo⟩
              · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.nil_append, List.mem_singleton]
                rintro x rfl
                exact ⟨fun _ => hv.2 hvhi, hq.2⟩
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.toList_empty, List.not_mem_nil, false_implies, implies_true]
          · simp [hq]
        · simp [hq]
      · simp [hq]
    · simp
  refine ⟨hex, hsz, hne, hordPres, ?_⟩
  intro hqf hvt
  unfold subtract_one_interval
  rw [(interval_is_empty_and_contains_exact q (0.0 : OdinFloat64)).1,
      (interval_is_empty_and_contains_exact v (0.0 : OdinFloat64)).1, hqf, hvt]
  rfl

-- Helper: non-empty-flagged check soundness on `intervalContainsSpec`
private theorem emptySpec_implies_not_contains {Ord : OdinFloat64 → Prop} (hOrd : FloatOrdered Ord)
    (r : Semantic_Interval) (x : OdinFloat64)
    (hr : IntervalOrdered Ord r) (hx : Ord x) (he : intervalEmptySpec r = true) :
    intervalContainsSpec r x = false := by
  have h := (interval_is_empty_and_contains_exact r x).2.2 hOrd hr hx
  rw [(interval_is_empty_and_contains_exact r x).1, (interval_is_empty_and_contains_exact r x).2.1] at h
  exact Result.ok.inj (h (congrArg Result.ok he))

private theorem not_contains_of_disjoint_hi_lo {Ord : OdinFloat64 → Prop} (hOrd : FloatOrdered Ord)
    (a b : Semantic_Interval) (x : OdinFloat64)
    (ha : IntervalOrdered Ord a) (hb : IntervalOrdered Ord b) (hx : Ord x)
    (hahi : a.has_hi = true) (hblo : b.has_lo = true)
    (hdisj : (decide (a.hi < b.lo) || (a.hi == b.lo && !(a.hi_inc && b.lo_inc))) = true)
    (hxa : intervalContainsSpec a x = true) :
    intervalContainsSpec b x = false := by
  have hordA := ha.2 hahi
  have hordB := hb.1 hblo
  unfold intervalContainsSpec at hxa ⊢
  simp only [hahi, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff, Bool.not_eq_false'] at hxa
  have hno_gt : ¬(x > a.hi) := hxa.2.1
  have hno_eq : (x == a.hi) = false ∨ a.hi_inc = true := hxa.2.2
  have hxb_lt_or_eq : x < b.lo ∨ ((x == b.lo) = true ∧ b.lo_inc = false) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at hdisj
    rcases hdisj with hlt | ⟨heq, hinc⟩
    · rcases hOrd.trichotomy x a.hi hx hordA with hxlt | hxeq | hxgt
      · exact Or.inl (hOrd.lt_trans x a.hi b.lo hx hordA hordB hxlt hlt)
      · exact Or.inl (hOrd.lt_of_eq_l x a.hi b.lo hx hordA hordB hxeq hlt)
      · exact absurd ((hOrd.gt_iff_lt x a.hi).mpr hxgt) hno_gt
    · rcases hOrd.trichotomy x a.hi hx hordA with hxlt | hxeq | hxgt
      · exact Or.inl (hOrd.lt_of_eq_r x a.hi b.lo hx hordA hordB hxlt heq)
      · have hxblo : (x == b.lo) = true := hOrd.eq_trans x a.hi b.lo hx hordA hordB hxeq heq
        rcases hno_eq with hneq | hainc
        · rw [hxeq] at hneq; cases hneq
        · rw [hainc, Bool.true_and] at hinc
          exact Or.inr ⟨hxblo, hinc⟩
      · exact absurd ((hOrd.gt_iff_lt x a.hi).mpr hxgt) hno_gt
  simp only [hblo, Bool.not_true, Bool.false_or, Bool.and_eq_false_iff, Bool.not_eq_false',
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
  exact Or.inl hxb_lt_or_eq

/-- **Core Dar '96 Predicate-Level Remainder Soundness, Completeness & Disjointness (`Q ∧ ¬V`)**:
For all non-NaN ordered intervals `q, v` under `FloatOrdered Ord`:
1. `x ∈ subtract_one_interval(q, v) ↔ x ∈ q ∧ x ∉ v` for every non-NaN `x`.
2. The emitted remainder segments (at most 2) are pairwise disjoint. -/
theorem subtract_one_interval_dar96_sound_complete_disjoint
    {Ord : OdinFloat64 → Prop} (hOrd : FloatOrdered Ord)
    (q v : Semantic_Interval) (hq : IntervalOrdered Ord q) (hv : IntervalOrdered Ord v) :
    (∀ x, Ord x →
      (memIntervals (subtractOneSpec q v) x ↔
        intervalContainsSpec q x = true ∧ intervalContainsSpec v x = false)) ∧
    PairwiseDisjoint Ord (subtractOneSpec q v) := by
  have hmem_empty : ∀ x, ¬memIntervals (#[] : Array Semantic_Interval) x := by
    intro x ⟨i, hi, _⟩; simp at hi
  have hmem_single : ∀ s x, memIntervals #[s] x ↔ intervalContainsSpec s x = true := by
    intro s x
    constructor
    · rintro ⟨i, hi, hc⟩
      have : i = 0 := by simp at hi; omega
      subst this; exact hc
    · intro hc; exact ⟨0, by simp, hc⟩
  have hmem_pair : ∀ s1 s2 x, memIntervals #[s1, s2] x ↔
      intervalContainsSpec s1 x = true ∨ intervalContainsSpec s2 x = true := by
    intro s1 s2 x
    constructor
    · rintro ⟨i, hi, hc⟩
      have : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases this with rfl | rfl
      · exact Or.inl hc
      · exact Or.inr hc
    · rintro (h1 | h2)
      · exact ⟨0, by simp, h1⟩
      · exact ⟨1, by simp, h2⟩
  have hdisj_empty : PairwiseDisjoint Ord #[] := by
    intro i _ hi; simp at hi
  have hdisj_single : ∀ s, PairwiseDisjoint Ord #[s] := by
    intro s i j hi hj hne
    have : i = 0 := by simp at hi; omega
    have : j = 0 := by simp at hj; omega
    omega
  unfold subtractOneSpec
  cases hqe : intervalEmptySpec q
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hve : intervalEmptySpec v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hd1 : (v.has_hi && q.has_lo && (decide (v.hi < q.lo) || (v.hi == q.lo && !(v.hi_inc && q.lo_inc))))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hd2 : (q.has_hi && v.has_lo && (decide (q.hi < v.lo) || (q.hi == v.lo && !(q.hi_inc && v.lo_inc))))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          let mkLeft : Semantic_Interval :=
            { has_lo := q.has_lo, lo := q.lo, lo_inc := q.lo_inc,
              has_hi := true, hi := v.lo, hi_inc := !v.lo_inc }
          let mkRight : Semantic_Interval :=
            { has_lo := true, lo := v.hi, lo_inc := !v.hi_inc,
              has_hi := q.has_hi, hi := q.hi, hi_inc := q.hi_inc }
          have hleft_iff : v.has_lo = true → ∀ x, Ord x →
              (intervalContainsSpec mkLeft x = true ↔
                intervalContainsSpec q x = true ∧
                (x < v.lo ∨ ((x == v.lo) = true ∧ v.lo_inc = false))) := by
            intro hvlo x hx
            have hvlo_ord := hv.1 hvlo
            unfold intervalContainsSpec mkLeft
            simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
              Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
              Bool.not_not]
            constructor
            · rintro ⟨hloOk, hnoGt, hnoEq⟩
              have hlt_or_eq : x < v.lo ∨ ((x == v.lo) = true ∧ v.lo_inc = false) := by
                rcases hOrd.trichotomy x v.lo hx hvlo_ord with hlt | heq | hgt
                · exact Or.inl hlt
                · rcases hnoEq with hneq | hli
                  · rw [heq] at hneq; cases hneq
                  · exact Or.inr ⟨heq, hli⟩
                · exact absurd ((hOrd.gt_iff_lt x v.lo).mpr hgt) hnoGt
              refine ⟨⟨hloOk, ?_⟩, hlt_or_eq⟩
              cases hqhi : q.has_hi
              · simp
              · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true',
                  Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
                  Bool.not_eq_false']
                have hqhi_ord := hq.2 hqhi
                have hnot_d2 : ¬(q.hi < v.lo ∨ ((q.hi == v.lo) = true ∧ !(q.hi_inc && v.lo_inc) = true)) := by
                  intro hc
                  have hd2t : (q.has_hi && v.has_lo &&
                      (decide (q.hi < v.lo) || (q.hi == v.lo && !(q.hi_inc && v.lo_inc)))) = true := by
                    simp only [hqhi, hvlo, Bool.and_true, Bool.true_and, Bool.or_eq_true,
                      decide_eq_true_eq, Bool.and_eq_true]
                    exact hc
                  rw [hd2] at hd2t; cases hd2t
                have hvle : v.lo < q.hi ∨ ((v.lo == q.hi) = true ∧ q.hi_inc = true ∧ v.lo_inc = true) := by
                  rcases hOrd.trichotomy q.hi v.lo hqhi_ord hvlo_ord with h1 | h2 | h3
                  · exact absurd (Or.inl h1) hnot_d2
                  · have hinc : (q.hi_inc && v.lo_inc) = true := by
                      cases hi1 : (q.hi_inc && v.lo_inc)
                      · exact absurd (Or.inr ⟨h2, by simp [hi1]⟩) hnot_d2
                      · rfl
                    simp only [Bool.and_eq_true] at hinc
                    exact Or.inr ⟨hOrd.eq_symm q.hi v.lo hqhi_ord hvlo_ord h2, hinc.1, hinc.2⟩
                  · exact Or.inl h3
                rcases hlt_or_eq with hxlt | ⟨hxeq, hvli⟩
                · rcases hvle with hvlt | ⟨hveq, _, _⟩
                  · have hxqhi := hOrd.lt_trans x v.lo q.hi hx hvlo_ord hqhi_ord hxlt hvlt
                    have hng : ¬(x > q.hi) := fun hg => hOrd.lt_asym x q.hi hx hqhi_ord hxqhi ((hOrd.gt_iff_lt x q.hi).mp hg)
                    exact ⟨hng, Or.inl (hOrd.lt_not_eq x q.hi hx hqhi_ord hxqhi)⟩
                  · have hxqhi := hOrd.lt_of_eq_r x v.lo q.hi hx hvlo_ord hqhi_ord hxlt hveq
                    have hng : ¬(x > q.hi) := fun hg => hOrd.lt_asym x q.hi hx hqhi_ord hxqhi ((hOrd.gt_iff_lt x q.hi).mp hg)
                    exact ⟨hng, Or.inl (hOrd.lt_not_eq x q.hi hx hqhi_ord hxqhi)⟩
                · rcases hvle with hvlt | ⟨_, _, hvlit⟩
                  · have hxqhi := hOrd.lt_of_eq_l x v.lo q.hi hx hvlo_ord hqhi_ord hxeq hvlt
                    have hng : ¬(x > q.hi) := fun hg => hOrd.lt_asym x q.hi hx hqhi_ord hxqhi ((hOrd.gt_iff_lt x q.hi).mp hg)
                    exact ⟨hng, Or.inl (hOrd.lt_not_eq x q.hi hx hqhi_ord hxqhi)⟩
                  · rw [hvli] at hvlit; cases hvlit
            · rintro ⟨⟨hloOk, _⟩, hxlt | ⟨hxeq, hvli⟩⟩
              · refine ⟨hloOk, ?_, Or.inl (hOrd.lt_not_eq x v.lo hx hvlo_ord hxlt)⟩
                intro hg
                exact hOrd.lt_asym x v.lo hx hvlo_ord hxlt ((hOrd.gt_iff_lt x v.lo).mp hg)
              · refine ⟨hloOk, ?_, Or.inr hvli⟩
                intro hg
                have hgt := (hOrd.gt_iff_lt x v.lo).mp hg
                have hne := hOrd.lt_not_eq v.lo x hvlo_ord hx hgt
                have hsym := hOrd.eq_symm x v.lo hx hvlo_ord hxeq
                rw [hne] at hsym; cases hsym
          have hright_iff : v.has_hi = true → ∀ x, Ord x →
              (intervalContainsSpec mkRight x = true ↔
                intervalContainsSpec q x = true ∧
                (v.hi < x ∨ ((x == v.hi) = true ∧ v.hi_inc = false))) := by
            intro hvhi x hx
            have hvhi_ord := hv.2 hvhi
            unfold intervalContainsSpec mkRight
            simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
              Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
              Bool.not_not]
            constructor
            · rintro ⟨⟨hnoLt, hnoEq⟩, hhiOk⟩
              have hgt_or_eq : v.hi < x ∨ ((x == v.hi) = true ∧ v.hi_inc = false) := by
                rcases hOrd.trichotomy x v.hi hx hvhi_ord with hlt | heq | hgt
                · exact absurd hlt hnoLt
                · rcases hnoEq with hneq | hhi'
                  · rw [heq] at hneq; cases hneq
                  · exact Or.inr ⟨heq, hhi'⟩
                · exact Or.inl hgt
              refine ⟨⟨?_, hhiOk⟩, hgt_or_eq⟩
              cases hqlo : q.has_lo
              · simp
              · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true',
                  Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
                  Bool.not_eq_false']
                have hqlo_ord := hq.1 hqlo
                have hnot_d1 : ¬(v.hi < q.lo ∨ ((v.hi == q.lo) = true ∧ !(v.hi_inc && q.lo_inc) = true)) := by
                  intro hc
                  have hd1t : (v.has_hi && q.has_lo &&
                      (decide (v.hi < q.lo) || (v.hi == q.lo && !(v.hi_inc && q.lo_inc)))) = true := by
                    simp only [hvhi, hqlo, Bool.and_true, Bool.true_and, Bool.or_eq_true,
                      decide_eq_true_eq, Bool.and_eq_true]
                    exact hc
                  rw [hd1] at hd1t; cases hd1t
                have hqle : q.lo < v.hi ∨ ((q.lo == v.hi) = true ∧ v.hi_inc = true ∧ q.lo_inc = true) := by
                  rcases hOrd.trichotomy v.hi q.lo hvhi_ord hqlo_ord with h1 | h2 | h3
                  · exact absurd (Or.inl h1) hnot_d1
                  · have hinc : (v.hi_inc && q.lo_inc) = true := by
                      cases hi1 : (v.hi_inc && q.lo_inc)
                      · exact absurd (Or.inr ⟨h2, by simp [hi1]⟩) hnot_d1
                      · rfl
                    simp only [Bool.and_eq_true] at hinc
                    exact Or.inr ⟨hOrd.eq_symm v.hi q.lo hvhi_ord hqlo_ord h2, hinc.1, hinc.2⟩
                  · exact Or.inl h3
                have hne_of_lt : ∀ a b, Ord a → Ord b → a < b → (b == a) = false := by
                  intro a b ha hb hab
                  cases he : (b == a)
                  · rfl
                  · exfalso; have hs := hOrd.eq_symm b a hb ha he
                    rw [hOrd.lt_not_eq a b ha hb hab] at hs; cases hs
                rcases hgt_or_eq with hvlt | ⟨hxeq, hvhi'⟩
                · rcases hqle with hqlt | ⟨hqeq, _, _⟩
                  · have hqlox := hOrd.lt_trans q.lo v.hi x hqlo_ord hvhi_ord hx hqlt hvlt
                    exact ⟨hOrd.lt_asym q.lo x hqlo_ord hx hqlox, Or.inl (hne_of_lt q.lo x hqlo_ord hx hqlox)⟩
                  · have hqlox := hOrd.lt_of_eq_l q.lo v.hi x hqlo_ord hvhi_ord hx hqeq hvlt
                    exact ⟨hOrd.lt_asym q.lo x hqlo_ord hx hqlox, Or.inl (hne_of_lt q.lo x hqlo_ord hx hqlox)⟩
                · rcases hqle with hqlt | ⟨_, hvhit, _⟩
                  · have hqlox := hOrd.lt_of_eq_r q.lo v.hi x hqlo_ord hvhi_ord hx hqlt (hOrd.eq_symm x v.hi hx hvhi_ord hxeq)
                    exact ⟨hOrd.lt_asym q.lo x hqlo_ord hx hqlox, Or.inl (hne_of_lt q.lo x hqlo_ord hx hqlox)⟩
                  · rw [hvhi'] at hvhit; cases hvhit
            · rintro ⟨⟨_, hhiOk⟩, hvlt | ⟨hxeq, hvhi'⟩⟩
              · refine ⟨⟨hOrd.lt_asym v.hi x hvhi_ord hx hvlt, ?_⟩, hhiOk⟩
                left
                cases he : (x == v.hi)
                · rfl
                · exfalso; have hsym := hOrd.eq_symm x v.hi hx hvhi_ord he
                  rw [hOrd.lt_not_eq v.hi x hvhi_ord hx hvlt] at hsym; cases hsym
              · refine ⟨⟨?_, Or.inr hvhi'⟩, hhiOk⟩
                intro hlt
                have hne := hOrd.lt_not_eq x v.hi hx hvhi_ord hlt
                rw [hne] at hxeq; cases hxeq
          have hlr_disj : v.has_lo = true → v.has_hi = true →
              ∀ x, Ord x → ¬(intervalContainsSpec mkLeft x = true ∧ intervalContainsSpec mkRight x = true) := by
            intro hvlo hvhi x hx ⟨hl, hr⟩
            have hlo_ord := hv.1 hvlo
            have hhi_ord := hv.2 hvhi
            have hl' := ((hleft_iff hvlo x hx).mp hl).2
            have hr' := ((hright_iff hvhi x hx).mp hr).2
            have hvle : v.lo < v.hi ∨ ((v.lo == v.hi) = true ∧ v.lo_inc = true ∧ v.hi_inc = true) := by
              unfold intervalEmptySpec at hve
              simp only [hvlo, hvhi, Bool.true_and, Bool.or_eq_false_iff,
                decide_eq_false_iff_not, Bool.and_eq_false_iff, Bool.not_eq_false'] at hve
              rcases hOrd.trichotomy v.lo v.hi hlo_ord hhi_ord with h1 | h2 | h3
              · exact Or.inl h1
              · rcases hve.2 with hneq | hinc
                · rw [h2] at hneq; cases hneq
                · simp only [Bool.and_eq_true] at hinc
                  exact Or.inr ⟨h2, hinc.1, hinc.2⟩
              · exact absurd ((hOrd.gt_iff_lt v.lo v.hi).mpr h3) hve.1
            rcases hl' with hxl | ⟨hxel, hli⟩
            · rcases hr' with hxr | ⟨hxer, _⟩
              · rcases hvle with hvlh | ⟨hveh, _, _⟩
                · exact hOrd.lt_irrefl x hx (hOrd.lt_trans x v.lo x hx hlo_ord hx hxl (hOrd.lt_trans v.lo v.hi x hlo_ord hhi_ord hx hvlh hxr))
                · exact hOrd.lt_irrefl x hx (hOrd.lt_trans x v.lo x hx hlo_ord hx hxl (hOrd.lt_of_eq_l v.lo v.hi x hlo_ord hhi_ord hx hveh hxr))
              · rcases hvle with hvlh | ⟨hveh, _, _⟩
                · exact hOrd.lt_asym v.lo v.hi hlo_ord hhi_ord hvlh (hOrd.lt_of_eq_l v.hi x v.lo hhi_ord hx hlo_ord (hOrd.eq_symm x v.hi hx hhi_ord hxer) hxl)
                · have hne := hOrd.lt_not_eq x v.lo hx hlo_ord hxl
                  have heq := hOrd.eq_trans x v.hi v.lo hx hhi_ord hlo_ord hxer (hOrd.eq_symm v.lo v.hi hlo_ord hhi_ord hveh)
                  rw [hne] at heq; cases heq
            · rcases hr' with hxr | ⟨hxer, _⟩
              · rcases hvle with hvlh | ⟨hveh, _, _⟩
                · exact hOrd.lt_asym v.lo v.hi hlo_ord hhi_ord hvlh (hOrd.lt_of_eq_r v.hi x v.lo hhi_ord hx hlo_ord hxr hxel)
                · have hne := hOrd.lt_not_eq v.hi x hhi_ord hx hxr
                  have heq := hOrd.eq_trans v.hi v.lo x hhi_ord hlo_ord hx (hOrd.eq_symm v.lo v.hi hlo_ord hhi_ord hveh) (hOrd.eq_symm x v.lo hx hlo_ord hxel)
                  rw [hne] at heq; cases heq
              · rcases hvle with hvlh | ⟨_, hlit, _⟩
                · have heq := hOrd.eq_trans v.lo x v.hi hlo_ord hx hhi_ord (hOrd.eq_symm x v.lo hx hlo_ord hxel) hxer
                  rw [hOrd.lt_not_eq v.lo v.hi hlo_ord hhi_ord hvlh] at heq; cases heq
                · rw [hli] at hlit; cases hlit
          have hv_not_iff : ∀ x, Ord x →
              (intervalContainsSpec v x = false ↔
                (v.has_lo = true ∧ (x < v.lo ∨ ((x == v.lo) = true ∧ v.lo_inc = false))) ∨
                (v.has_hi = true ∧ (v.hi < x ∨ ((x == v.hi) = true ∧ v.hi_inc = false)))) := by
            intro x _
            unfold intervalContainsSpec
            simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
              Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
              hOrd.gt_iff_lt]
          cases hvlo : v.has_lo <;> cases hvhi : v.has_hi <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · refine ⟨?_, hdisj_empty⟩
            intro x hx
            rw [hv_not_iff x hx, hvlo, hvhi]
            constructor
            · intro hm; exact absurd hm (hmem_empty x)
            · rintro ⟨_, h1 | h2⟩
              · exact absurd h1.1 Bool.false_ne_true
              · exact absurd h2.1 Bool.false_ne_true
          · have hro : IntervalOrdered Ord mkRight := ⟨fun _ => hv.2 hvhi, hq.2⟩
            cases hre : intervalEmptySpec mkRight
            · simp only [Bool.not_false, ↓reduceIte]
              refine ⟨?_, hdisj_single mkRight⟩
              intro x hx
              rw [show ((#[] : Array Semantic_Interval).push mkRight) = #[mkRight] from rfl,
                  hmem_single, hright_iff hvhi x hx, hv_not_iff x hx, hvlo, hvhi]
              simp
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, hdisj_empty⟩
              intro x hx
              rw [hv_not_iff x hx, hvlo, hvhi]
              constructor
              · intro hm; exact absurd hm (hmem_empty x)
              · rintro ⟨hxq, (⟨h1, _⟩ | ⟨_, hr⟩)⟩
                · cases h1
                · have hmr := (hright_iff hvhi x hx).mpr ⟨hxq, hr⟩
                  rw [emptySpec_implies_not_contains hOrd mkRight x hro hx hre] at hmr
                  cases hmr
          · have hlo : IntervalOrdered Ord mkLeft := ⟨hq.1, fun _ => hv.1 hvlo⟩
            cases hle : intervalEmptySpec mkLeft
            · simp only [Bool.not_false, ↓reduceIte]
              refine ⟨?_, hdisj_single mkLeft⟩
              intro x hx
              rw [hmem_single, hleft_iff hvlo x hx, hv_not_iff x hx, hvlo, hvhi]
              simp
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, hdisj_empty⟩
              intro x hx
              rw [hv_not_iff x hx, hvlo, hvhi]
              constructor
              · intro hm; exact absurd hm (hmem_empty x)
              · rintro ⟨hxq, (⟨_, hl⟩ | ⟨h2, _⟩)⟩
                · have hml := (hleft_iff hvlo x hx).mpr ⟨hxq, hl⟩
                  rw [emptySpec_implies_not_contains hOrd mkLeft x hlo hx hle] at hml
                  cases hml
                · cases h2
          · have hlo : IntervalOrdered Ord mkLeft := ⟨hq.1, fun _ => hv.1 hvlo⟩
            have hro : IntervalOrdered Ord mkRight := ⟨fun _ => hv.2 hvhi, hq.2⟩
            cases hle : intervalEmptySpec mkLeft <;> cases hre : intervalEmptySpec mkRight <;>
              simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            · refine ⟨?_, ?_⟩
              · intro x hx
                rw [show (#[mkLeft].push mkRight) = #[mkLeft, mkRight] from rfl,
                    hmem_pair, hleft_iff hvlo x hx, hright_iff hvhi x hx,
                    hv_not_iff x hx, hvlo, hvhi]
                simp only [true_and]
                exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨a, Or.inl b⟩) (fun ⟨a, b⟩ => ⟨a, Or.inr b⟩),
                       fun ⟨a, b⟩ => b.elim (fun b1 => Or.inl ⟨a, b1⟩) (fun b2 => Or.inr ⟨a, b2⟩)⟩
              · rw [show (#[mkLeft].push mkRight) = #[mkLeft, mkRight] from rfl]
                intro i j hi hj hne x hx ⟨h1, h2⟩
                have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
                have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
                rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
                · exact hne rfl
                · exact hlr_disj hvlo hvhi x hx ⟨h1, h2⟩
                · exact hlr_disj hvlo hvhi x hx ⟨h2, h1⟩
                · exact hne rfl
            · refine ⟨?_, hdisj_single mkLeft⟩
              intro x hx
              rw [hmem_single, hleft_iff hvlo x hx, hv_not_iff x hx, hvlo, hvhi]
              simp only [true_and]
              constructor
              · rintro ⟨hxq, hl⟩; exact ⟨hxq, Or.inl hl⟩
              · rintro ⟨hxq, hl | hr⟩
                · exact ⟨hxq, hl⟩
                · have hmr := (hright_iff hvhi x hx).mpr ⟨hxq, hr⟩
                  rw [emptySpec_implies_not_contains hOrd mkRight x hro hx hre] at hmr
                  cases hmr
            · refine ⟨?_, hdisj_single mkRight⟩
              intro x hx
              rw [show ((#[] : Array Semantic_Interval).push mkRight) = #[mkRight] from rfl,
                  hmem_single, hright_iff hvhi x hx, hv_not_iff x hx, hvlo, hvhi]
              simp only [true_and]
              constructor
              · rintro ⟨hxq, hr⟩; exact ⟨hxq, Or.inr hr⟩
              · rintro ⟨hxq, hl | hr⟩
                · have hml := (hleft_iff hvlo x hx).mpr ⟨hxq, hl⟩
                  rw [emptySpec_implies_not_contains hOrd mkLeft x hlo hx hle] at hml
                  cases hml
                · exact ⟨hxq, hr⟩
            · refine ⟨?_, hdisj_empty⟩
              intro x hx
              rw [hv_not_iff x hx, hvlo, hvhi]
              simp only [true_and]
              constructor
              · intro hm; exact absurd hm (hmem_empty x)
              · rintro ⟨hxq, hl | hr⟩
                · have hml := (hleft_iff hvlo x hx).mpr ⟨hxq, hl⟩
                  rw [emptySpec_implies_not_contains hOrd mkLeft x hlo hx hle] at hml
                  cases hml
                · have hmr := (hright_iff hvhi x hx).mpr ⟨hxq, hr⟩
                  rw [emptySpec_implies_not_contains hOrd mkRight x hro hx hre] at hmr
                  cases hmr
        · simp only [↓reduceIte]
          refine ⟨?_, hdisj_single q⟩
          intro x hx
          rw [hmem_single]
          simp only [Bool.and_eq_true] at hd2
          rcases hd2 with ⟨⟨hqhi, hvlo⟩, hcmp⟩
          exact ⟨fun hxq => ⟨hxq, not_contains_of_disjoint_hi_lo hOrd q v x hq hv hx hqhi hvlo hcmp hxq⟩, And.left⟩
      · simp only [↓reduceIte]
        refine ⟨?_, hdisj_single q⟩
        intro x hx
        rw [hmem_single]
        simp only [Bool.and_eq_true] at hd1
        rcases hd1 with ⟨⟨hvhi, hqlo⟩, hcmp⟩
        constructor
        · intro hxq
          refine ⟨hxq, ?_⟩
          cases hxv : intervalContainsSpec v x
          · rfl
          · exfalso
            have hnq := not_contains_of_disjoint_hi_lo hOrd v q x hv hq hx hvhi hqlo hcmp hxv
            rw [hnq] at hxq; cases hxq
        · exact And.left
    · simp only [↓reduceIte]
      refine ⟨?_, hdisj_single q⟩
      intro x hx
      rw [hmem_single]
      have hxv := emptySpec_implies_not_contains hOrd v x hv hx hve
      simp [hxv]
  · simp only [↓reduceIte]
    refine ⟨?_, hdisj_empty⟩
    intro x hx
    constructor
    · intro hm; exact absurd hm (hmem_empty x)
    · rintro ⟨hxq, _⟩
      rw [emptySpec_implies_not_contains hOrd q x hq hx hqe] at hxq
      cases hxq

-- ---- 5. subtract_semantic_intervals (Full Multi-Interval Dar '96 Engine) ----

private abbrev SubState := OdinSlice Semantic_Interval × OdinSlice Semantic_Interval

private def innerSubBody (v : Semantic_Interval) (seg : Semantic_Interval) (_ : I64)
    (bst : SubState) : Result (LoopStep SubState (OdinSlice Semantic_Interval)) := do
  let (b_cur, b_next) := bst
  let mut cur := b_cur
  let mut next := b_next
  let mupd ← subtract_one_interval seg v (some next)
  next ← derefMut mupd
  return LoopStep.cont (cur, next)

private def innerCopyBody (seg : Semantic_Interval) (_ : I64)
    (bst : SubState) : Result (LoopStep SubState (OdinSlice Semantic_Interval)) := do
  let (b_cur, b_next) := bst
  let mut cur := b_cur
  let mut next := b_next
  cur := cur.push seg
  return LoopStep.cont (cur, next)

private def outerSubBody (v : Semantic_Interval) (_ : I64)
    (st : SubState) : Result (LoopStep SubState (OdinSlice Semantic_Interval)) := do
  let (st_cur, st_next) := st
  let mut cur := st_cur
  let mut next := st_next
  next := (#[] : OdinSlice Semantic_Interval)
  match ← sliceLoop cur (cur, next) (innerSubBody v) with
  | .ret r => return LoopStep.ret r
  | .done d => do
    let (d_cur, d_next) := d
    cur := d_cur
    next := d_next
  cur := (#[] : OdinSlice Semantic_Interval)
  match ← sliceLoop next (cur, next) innerCopyBody with
  | .ret r => return LoopStep.ret r
  | .done d => do
    let (d_cur, d_next) := d
    cur := d_cur
    next := d_next
  if (← sliceLen cur) == (0 : I64) then do
    return LoopStep.brk (cur, next)
  return LoopStep.cont (cur, next)

private theorem subtractStep_loop (cur : Array Semantic_Interval) (v : Semantic_Interval) :
    ∀ k idx acc, idx + k = cur.size →
      sliceLoopAux cur idx (cur, acc) (innerSubBody v) =
      .ok (.done (cur, subtractStepAux cur v acc idx)) := by
  intro k
  induction k with
  | zero =>
    intro idx acc hsum
    rw [sliceLoopAux, subtractStepAux]
    have hge : ¬ (idx < cur.size) := by omega
    simp [hge]
  | succ m ih =>
    intro idx acc hsum
    have hlt : idx < cur.size := by omega
    rw [sliceLoopAux, subtractStepAux]
    simp only [hlt, ↓reduceDIte, innerSubBody, bind, pure]
    rw [(subtract_one_interval_exact (cur[idx]'hlt) v acc).1]
    simp only [derefMut]
    exact ih (idx + 1) (acc ++ subtractOneSpec (cur[idx]'hlt) v) (by omega)

private theorem copy_push_loop (src : Array Semantic_Interval) :
    ∀ k idx dst, idx + k = src.size →
      sliceLoopAux src idx (dst, src) innerCopyBody =
      .ok (.done (dst ++ src.extract idx src.size, src)) := by
  intro k
  induction k with
  | zero =>
    intro idx dst hsum
    rw [sliceLoopAux]
    have hge : ¬ (idx < src.size) := by omega
    simp only [hge, ↓reduceDIte]
    have hext : src.extract idx src.size = #[] := by
      apply Array.eq_empty_of_size_eq_zero
      simp [Array.size_extract]; omega
    simp [hext]
  | succ m ih =>
    intro idx dst hsum
    have hlt : idx < src.size := by omega
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte, innerCopyBody, bind, pure]
    rw [ih (idx + 1) (dst.push (src[idx]'hlt)) (by omega)]
    congr 1; congr 1; congr 1
    apply Array.ext
    · simp [Array.size_extract]; omega
    · intro j hj1 hj2
      by_cases hjd : j < dst.size
      · rw [Array.getElem_append_left (by simp; omega),
            Array.getElem_push_lt hjd,
            Array.getElem_append_left hjd]
      · by_cases hjeq : j = dst.size
        · subst hjeq
          rw [Array.getElem_append_left (by simp),
              Array.getElem_push_eq,
              Array.getElem_append_right (by omega),
              Array.getElem_extract]
          congr 1; omega
        · rw [Array.getElem_append_right (by simp; omega),
              Array.getElem_extract,
              Array.getElem_append_right (by omega),
              Array.getElem_extract]
          simp only [Array.size_push]
          congr 1; omega

private theorem subtractStepAux_size_le (cur : Array Semantic_Interval) (v : Semantic_Interval) :
    ∀ k idx acc, idx + k = cur.size →
      (subtractStepAux cur v acc idx).size ≤ acc.size + 2 * k := by
  intro k
  induction k with
  | zero =>
    intro idx acc hsum
    rw [subtractStepAux]
    have hge : ¬ (idx < cur.size) := by omega
    simp [hge]
  | succ m ih =>
    intro idx acc hsum
    have hlt : idx < cur.size := by omega
    rw [subtractStepAux]
    simp only [hlt, ↓reduceDIte]
    have h1 := ih (idx + 1) (acc ++ subtractOneSpec (cur[idx]'hlt) v) (by omega)
    have h2 := (subtract_one_interval_exact (cur[idx]'hlt) v #[]).2.1
    simp only [Array.size_append] at h1
    omega

private theorem subtractStep_size_le (cur : Array Semantic_Interval) (v : Semantic_Interval) :
    (subtractStepSpec cur v).size ≤ 2 * cur.size := by
  unfold subtractStepSpec
  have h := subtractStepAux_size_le cur v cur.size 0 #[] (by omega)
  simpa using h

private theorem subtractManyAux_size_le (cached : Array Semantic_Interval) :
    ∀ rem idx cur, idx + rem = cached.size →
      (subtractManyAux cur cached idx).size ≤ cur.size * 2 ^ rem := by
  intro rem
  induction rem with
  | zero =>
    intro idx cur hsum
    unfold subtractManyAux
    have hge : ¬ (idx < cached.size) := by omega
    simp [hge]
  | succ m ih =>
    intro idx cur hsum
    have hlt : idx < cached.size := by omega
    unfold subtractManyAux
    simp only [hlt, ↓reduceDIte]
    split
    · rename_i hz
      have h0 : (subtractStepSpec cur (cached[idx]'hlt)).size = 0 := by simpa using hz
      omega
    · have h1 := ih (idx + 1) (subtractStepSpec cur (cached[idx]'hlt)) (by omega)
      have h2 := subtractStep_size_le cur (cached[idx]'hlt)
      have hmul : (subtractStepSpec cur (cached[idx]'hlt)).size * 2 ^ m ≤ (2 * cur.size) * 2 ^ m :=
        Nat.mul_le_mul_right (2 ^ m) h2
      have hpow : (2 * cur.size) * 2 ^ m = cur.size * 2 ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm 2 cur.size, Nat.mul_assoc, Nat.mul_comm (2 ^ m) 2]
      omega

private theorem subtract_outer_loop (cached : Array Semantic_Interval) :
    ∀ rem idx (cur next : Array Semantic_Interval),
      idx + rem = cached.size →
      ((cur.size * 2 ^ rem : Nat) : Int) ≤ i64MaxInt →
      ∃ nFinal,
        sliceLoopAux cached idx (cur, next) outerSubBody =
        .ok (.done (subtractManyAux cur cached idx, nFinal)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx cur next hsum _
    refine ⟨next, ?_⟩
    rw [sliceLoopAux]
    have hge : ¬ (idx < cached.size) := by omega
    simp only [hge, ↓reduceDIte]
    unfold subtractManyAux
    simp [hge]
  | succ m ih =>
    intro idx cur next hsum hcap
    have hlt : idx < cached.size := by omega
    have hpow_pos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hcur_le : (cur.size : Int) ≤ i64MaxInt := by
      have : cur.size ≤ cur.size * 2 ^ (m + 1) := Nat.le_mul_of_pos_right cur.size (by omega)
      omega
    let stepNext := subtractStepSpec cur (cached[idx]'hlt)
    have hstep_le_2 : stepNext.size ≤ 2 * cur.size := subtractStep_size_le cur (cached[idx]'hlt)
    have hstep_cap : ((stepNext.size * 2 ^ m : Nat) : Int) ≤ i64MaxInt := by
      have hmul : stepNext.size * 2 ^ m ≤ (2 * cur.size) * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hstep_le_2
      have hpow : (2 * cur.size) * 2 ^ m = cur.size * 2 ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm 2 cur.size, Nat.mul_assoc, Nat.mul_comm (2 ^ m) 2]
      omega
    have hstep_i64 : (stepNext.size : Int) ≤ i64MaxInt := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have : stepNext.size ≤ stepNext.size * 2 ^ m := Nat.le_mul_of_pos_right stepNext.size (by omega)
      omega
    have hcur_not : ¬ ((cur.size : Int) > i64MaxInt) := by omega
    have hstep_not : ¬ ((stepNext.size : Int) > i64MaxInt) := by omega
    have hloop1 : sliceLoop cur (cur, #[]) (innerSubBody (cached[idx]'hlt)) = .ok (.done (cur, stepNext)) := by
      unfold sliceLoop
      simp only [hcur_not, ↓reduceIte]
      exact subtractStep_loop cur (cached[idx]'hlt) cur.size 0 #[] (by omega)
    have hloop2 : sliceLoop stepNext (#[], stepNext) innerCopyBody = .ok (.done (stepNext, stepNext)) := by
      unfold sliceLoop
      simp only [hstep_not, ↓reduceIte]
      have hcp := copy_push_loop stepNext stepNext.size 0 #[] (by omega)
      have hext : #[] ++ stepNext.extract 0 stepNext.size = stepNext := by simp
      rw [hext] at hcp
      exact hcp
    have heq0 : (Int64.ofInt (stepNext.size : Int) == (0 : I64)) = (stepNext.size == 0) := by
      cases hs : stepNext.size with
      | zero => decide
      | succ k =>
        have hne : Int64.ofInt ((k + 1 : Nat) : Int) ≠ (0 : I64) := by
          intro h
          have := congrArg Int64.toInt h
          rw [int64_toInt_ofInt_nat (k + 1) (by omega)] at this
          have hz : (0 : I64).toInt = 0 := by decide
          omega
        rw [beq_false_of_ne hne]; rfl
    cases hz : (stepNext.size == 0)
    · rcases ih (idx + 1) stepNext stepNext (by omega) hstep_cap with ⟨nF, hrec⟩
      refine ⟨nF, ?_⟩
      rw [sliceLoopAux]
      simp only [hlt, ↓reduceDIte, outerSubBody, bind, pure, hloop1, hloop2,
        sliceLen_ok stepNext hstep_i64, heq0, hz, Bool.false_eq_true, ↓reduceIte]
      unfold subtractManyAux
      simp only [hlt, ↓reduceDIte]
      have hzf : ((subtractStepSpec cur (cached[idx]'hlt)).size == 0) = false := hz
      simp only [hzf, Bool.false_eq_true, ↓reduceIte]
      exact hrec
    · refine ⟨stepNext, ?_⟩
      rw [sliceLoopAux]
      simp only [hlt, ↓reduceDIte, outerSubBody, bind, pure, hloop1, hloop2,
        sliceLen_ok stepNext hstep_i64, heq0, hz, ↓reduceIte]
      unfold subtractManyAux
      simp only [hlt, ↓reduceDIte, stepNext, hz, ↓reduceIte]

-- Dar '96 semantics for `subtractStepAux` and `subtractManyAux`
private theorem subtractStepAux_dar96 {Ord : OdinFloat64 → Prop} (hOrd : FloatOrdered Ord)
    (cur : Array Semantic_Interval) (v : Semantic_Interval)
    (hcurOrd : ∀ i (hi : i < cur.size), IntervalOrdered Ord (cur[i]'hi))
    (hcurDisj : PairwiseDisjoint Ord cur)
    (hvOrd : IntervalOrdered Ord v) :
    ∀ k idx acc, idx + k = cur.size →
      (∀ i (hi : i < acc.size), IntervalOrdered Ord (acc[i]'hi)) →
      PairwiseDisjoint Ord acc →
      (∀ i (hi : i < acc.size) j (hj : j < cur.size), idx ≤ j →
        ∀ x, Ord x → ¬(intervalContainsSpec (acc[i]'hi) x = true ∧ intervalContainsSpec (cur[j]'hj) x = true)) →
      let res := subtractStepAux cur v acc idx
      (∀ i (hi : i < res.size), IntervalOrdered Ord (res[i]'hi)) ∧
      PairwiseDisjoint Ord res ∧
      (∀ x, Ord x →
        (memIntervals res x ↔
          memIntervals acc x ∨
          ((∃ j, ∃ hj : j < cur.size, idx ≤ j ∧ intervalContainsSpec (cur[j]'hj) x = true) ∧
            intervalContainsSpec v x = false))) := by
  intro k
  induction k with
  | zero =>
    intro idx acc hsum haccOrd haccDisj _
    have hge : ¬ (idx < cur.size) := by omega
    dsimp only
    rw [subtractStepAux]
    simp only [hge, ↓reduceDIte]
    refine ⟨haccOrd, haccDisj, ?_⟩
    intro x _
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨⟨j, hj, hle, _⟩, _⟩)
      · exact h
      · omega
  | succ m ih =>
    intro idx acc hsum haccOrd haccDisj hsep
    have hlt : idx < cur.size := by omega
    let seg := cur[idx]'hlt
    let rem := subtractOneSpec seg v
    have hsegOrd : IntervalOrdered Ord seg := hcurOrd idx hlt
    have hremDar := subtract_one_interval_dar96_sound_complete_disjoint hOrd seg v hsegOrd hvOrd
    have hremOrd : ∀ i (hi : i < rem.size), IntervalOrdered Ord (rem[i]'hi) :=
      (subtract_one_interval_exact seg v #[]).2.2.2.1 hsegOrd hvOrd
    let acc' := acc ++ rem
    have hacc'Ord : ∀ i (hi : i < acc'.size), IntervalOrdered Ord (acc'[i]'hi) := by
      intro i hi
      by_cases hia : i < acc.size
      · rw [Array.getElem_append_left hia]; exact haccOrd i hia
      · rw [Array.getElem_append_right (by omega)]
        exact hremOrd (i - acc.size) (by simp only [acc', Array.size_append] at hi; omega)
    have hacc'Disj : PairwiseDisjoint Ord acc' := by
      intro i j hi hj hne x hx ⟨h1, h2⟩
      by_cases hia : i < acc.size <;> by_cases hja : j < acc.size
      · rw [Array.getElem_append_left hia] at h1
        rw [Array.getElem_append_left hja] at h2
        exact haccDisj i j hia hja hne x hx ⟨h1, h2⟩
      · rw [Array.getElem_append_left hia] at h1
        rw [Array.getElem_append_right (by omega)] at h2
        have hm : memIntervals rem x := ⟨j - acc.size, by simp only [acc', Array.size_append] at hj; omega, h2⟩
        have hsegc := ((hremDar.1 x hx).mp hm).1
        exact hsep i hia idx hlt (by omega) x hx ⟨h1, hsegc⟩
      · rw [Array.getElem_append_right (by omega)] at h1
        rw [Array.getElem_append_left hja] at h2
        have hm : memIntervals rem x := ⟨i - acc.size, by simp only [acc', Array.size_append] at hi; omega, h1⟩
        have hsegc := ((hremDar.1 x hx).mp hm).1
        exact hsep j hja idx hlt (by omega) x hx ⟨h2, hsegc⟩
      · rw [Array.getElem_append_right (by omega)] at h1
        rw [Array.getElem_append_right (by omega)] at h2
        have hi' : i - acc.size < rem.size := by simp only [acc', Array.size_append] at hi; omega
        have hj' : j - acc.size < rem.size := by simp only [acc', Array.size_append] at hj; omega
        exact hremDar.2 (i - acc.size) (j - acc.size) hi' hj' (by omega) x hx ⟨h1, h2⟩
    have hsep' : ∀ i (hi : i < acc'.size) j (hj : j < cur.size), idx + 1 ≤ j →
        ∀ x, Ord x → ¬(intervalContainsSpec (acc'[i]'hi) x = true ∧ intervalContainsSpec (cur[j]'hj) x = true) := by
      intro i hi j hj hle x hx ⟨h1, h2⟩
      by_cases hia : i < acc.size
      · rw [Array.getElem_append_left hia] at h1
        exact hsep i hia j hj (by omega) x hx ⟨h1, h2⟩
      · rw [Array.getElem_append_right (by omega)] at h1
        have hm : memIntervals rem x := ⟨i - acc.size, by simp only [acc', Array.size_append] at hi; omega, h1⟩
        have hsegc := ((hremDar.1 x hx).mp hm).1
        exact hcurDisj idx j hlt hj (by omega) x hx ⟨hsegc, h2⟩
    dsimp only
    rw [subtractStepAux]
    simp only [hlt, ↓reduceDIte]
    have hrec := ih (idx + 1) acc' (by omega) hacc'Ord hacc'Disj hsep'
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    intro x hx
    rw [hrec.2.2 x hx]
    have hmem_acc' : memIntervals acc' x ↔ memIntervals acc x ∨ memIntervals rem x := by
      constructor
      · rintro ⟨i, hi, hc⟩
        by_cases hia : i < acc.size
        · rw [Array.getElem_append_left hia] at hc; exact Or.inl ⟨i, hia, hc⟩
        · rw [Array.getElem_append_right (by omega)] at hc
          exact Or.inr ⟨i - acc.size, by simp only [acc', Array.size_append] at hi; omega, hc⟩
      · rintro (⟨i, hi, hc⟩ | ⟨i, hi, hc⟩)
        · exact ⟨i, by simp only [acc', Array.size_append]; omega, by rw [Array.getElem_append_left hi]; exact hc⟩
        · exact ⟨acc.size + i, by simp only [acc', Array.size_append]; omega, by
            rw [Array.getElem_append_right (by omega)]
            simpa [Nat.add_sub_cancel_left] using hc⟩
    rw [hmem_acc', hremDar.1 x hx]
    constructor
    · rintro ((ha | ⟨hs, hnv⟩) | ⟨⟨j, hj, hle, hcj⟩, hnv⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨⟨idx, hlt, Nat.le_refl _, hs⟩, hnv⟩
      · exact Or.inr ⟨⟨j, hj, by omega, hcj⟩, hnv⟩
    · rintro (ha | ⟨⟨j, hj, hle, hcj⟩, hnv⟩)
      · exact Or.inl (Or.inl ha)
      · by_cases hjeq : j = idx
        · subst hjeq; exact Or.inl (Or.inr ⟨hcj, hnv⟩)
        · exact Or.inr ⟨⟨j, hj, by omega, hcj⟩, hnv⟩

private theorem subtractStep_dar96 {Ord : OdinFloat64 → Prop} (hOrd : FloatOrdered Ord)
    (cur : Array Semantic_Interval) (v : Semantic_Interval)
    (hcurOrd : ∀ i (hi : i < cur.size), IntervalOrdered Ord (cur[i]'hi))
    (hcurDisj : PairwiseDisjoint Ord cur)
    (hvOrd : IntervalOrdered Ord v) :
    (∀ i (hi : i < (subtractStepSpec cur v).size), IntervalOrdered Ord ((subtractStepSpec cur v)[i]'hi)) ∧
    PairwiseDisjoint Ord (subtractStepSpec cur v) ∧
    (∀ x, Ord x →
      (memIntervals (subtractStepSpec cur v) x ↔
        memIntervals cur x ∧ intervalContainsSpec v x = false)) := by
  have h := subtractStepAux_dar96 hOrd cur v hcurOrd hcurDisj hvOrd cur.size 0 #[] (by omega)
    (fun _ hi => by simp at hi)
    (fun _ _ hi => by simp at hi)
    (fun _ hi => by simp at hi)
  refine ⟨h.1, h.2.1, ?_⟩
  intro x hx
  have hiff := h.2.2 x hx
  unfold subtractStepSpec
  rw [hiff]
  constructor
  · rintro (⟨i, hi, _⟩ | ⟨⟨j, hj, _, hcj⟩, hnv⟩)
    · simp at hi
    · exact ⟨⟨j, hj, hcj⟩, hnv⟩
  · rintro ⟨⟨j, hj, hcj⟩, hnv⟩
    exact Or.inr ⟨⟨j, hj, Nat.zero_le _, hcj⟩, hnv⟩

private theorem subtractManyAux_dar96 {Ord : OdinFloat64 → Prop} (hOrd : FloatOrdered Ord)
    (cached : Array Semantic_Interval)
    (hcOrd : ∀ i (hi : i < cached.size), IntervalOrdered Ord (cached[i]'hi)) :
    ∀ rem idx cur, idx + rem = cached.size →
      (∀ i (hi : i < cur.size), IntervalOrdered Ord (cur[i]'hi)) →
      PairwiseDisjoint Ord cur →
      let res := subtractManyAux cur cached idx
      (∀ i (hi : i < res.size), IntervalOrdered Ord (res[i]'hi)) ∧
      PairwiseDisjoint Ord res ∧
      (∀ x, Ord x →
        (memIntervals res x ↔
          memIntervals cur x ∧
          ∀ j (hj : j < cached.size), idx ≤ j → intervalContainsSpec (cached[j]'hj) x = false)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx cur hsum hcurOrd hcurDisj
    have hge : ¬ (idx < cached.size) := by omega
    dsimp only
    unfold subtractManyAux
    simp only [hge, ↓reduceDIte]
    refine ⟨hcurOrd, hcurDisj, ?_⟩
    intro x _
    exact ⟨fun h => ⟨h, fun j hj hle => by omega⟩, And.left⟩
  | succ m ih =>
    intro idx cur hsum hcurOrd hcurDisj
    have hlt : idx < cached.size := by omega
    let step := subtractStepSpec cur (cached[idx]'hlt)
    have hstep := subtractStep_dar96 hOrd cur (cached[idx]'hlt) hcurOrd hcurDisj (hcOrd idx hlt)
    dsimp only
    unfold subtractManyAux
    simp only [hlt, ↓reduceDIte]
    by_cases hz : ((subtractStepSpec cur (cached[idx]'hlt)).size == 0) = true
    · simp only [hz, ↓reduceIte]
      have hsz0 : (subtractStepSpec cur (cached[idx]'hlt)).size = 0 := by simpa using hz
      refine ⟨hstep.1, hstep.2.1, ?_⟩
      intro x hx
      constructor
      · intro ⟨i, hi, _⟩; omega
      · rintro ⟨hm, hall⟩
        have hmemStep : memIntervals (subtractStepSpec cur (cached[idx]'hlt)) x :=
          (hstep.2.2 x hx).mpr ⟨hm, hall idx hlt (Nat.le_refl _)⟩
        rcases hmemStep with ⟨i, hi, _⟩
        omega
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (idx + 1) (subtractStepSpec cur (cached[idx]'hlt)) (by omega) hstep.1 hstep.2.1
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      intro x hx
      rw [hrec.2.2 x hx, hstep.2.2 x hx]
      constructor
      · rintro ⟨⟨hm, hni⟩, hall⟩
        refine ⟨hm, fun j hj hle => ?_⟩
        by_cases hjeq : j = idx
        · subst hjeq; exact hni
        · exact hall j hj (by omega)
      · rintro ⟨hm, hall⟩
        exact ⟨⟨hm, hall idx hlt (Nat.le_refl _)⟩, fun j hj hle => hall j hj (by omega)⟩

/-- **Full Multi-Interval Dar '96 Semantic Remainder Theorem (`uop/batch.odin:subtract_semantic_intervals`)**:
For any query interval `q` and cached intervals `cached` with `(cached.size : Int) ≤ i64MaxInt`
and `(2 ^ cached.size : Int) ≤ i64MaxInt`:
1. **Total UB-freedom & exactness**: `subtract_semantic_intervals q cached = .ok (subtractManySpec q cached)`
   and `(subtractManySpec q cached).size ≤ 2 ^ cached.size`.
2. **Exact Dar '96 set difference (`Q \ ⋃_{v ∈ cached} v`)**: under `FloatOrdered Ord`,
   for every non-NaN `x`, `x ∈ R(Q, cached) ↔ x ∈ Q ∧ ∀ v ∈ cached, x ∉ v`.
3. **Pairwise disjointness**: all emitted remainder intervals are pairwise disjoint.
4. **100% cache-hit certificate**: empty output `R(Q, cached) = #[]` implies every non-NaN
   `x ∈ Q` is covered by some cached interval `v ∈ cached`. -/
theorem subtract_semantic_intervals_exact_and_dar96_complete
    (q : Semantic_Interval) (cached : OdinSlice Semantic_Interval)
    (hcSz : (cached.size : Int) ≤ i64MaxInt)
    (hpow : ((2 ^ cached.size : Nat) : Int) ≤ i64MaxInt) :
    (subtract_semantic_intervals q cached = .ok (subtractManySpec q cached)) ∧
    ((subtractManySpec q cached).size ≤ 2 ^ cached.size) ∧
    (∀ {Ord : OdinFloat64 → Prop}, FloatOrdered Ord →
      IntervalOrdered Ord q →
      (∀ i (hi : i < cached.size), IntervalOrdered Ord (cached[i]'hi)) →
      (∀ x, Ord x →
        (memIntervals (subtractManySpec q cached) x ↔
          intervalContainsSpec q x = true ∧
          ∀ i (hi : i < cached.size), intervalContainsSpec (cached[i]'hi) x = false)) ∧
      PairwiseDisjoint Ord (subtractManySpec q cached) ∧
      (subtractManySpec q cached = #[] →
        ∀ x, Ord x → intervalContainsSpec q x = true →
          ∃ i, ∃ hi : i < cached.size, intervalContainsSpec (cached[i]'hi) x = true)) := by
  have hex : subtract_semantic_intervals q cached = .ok (subtractManySpec q cached) := by
    unfold subtract_semantic_intervals subtractManySpec
    have hmk : odinMakeDynSlice (0 : I64) (4 : I64) ({} : Semantic_Interval) = .ok #[] := by
      unfold odinMakeDynSlice
      have h1 : ((0 : I64) < (0 : I64)) = false := by decide
      have h2 : ((4 : I64) < (0 : I64)) = false := by decide
      simp [h1, h2]
    rw [hmk, (interval_is_empty_and_contains_exact q (0.0 : OdinFloat64)).1]
    simp only [bind, pure]
    cases hqe : intervalEmptySpec q
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold sliceLoop
      have hnot : ¬ ((cached.size : Int) > i64MaxInt) := by omega
      simp only [hnot, ↓reduceIte]
      have hcap : (((#[q] : Array Semantic_Interval).size * 2 ^ cached.size : Nat) : Int) ≤ i64MaxInt := by
        simpa using hpow
      rcases subtract_outer_loop cached cached.size 0 #[q] #[] (by omega) hcap with ⟨nF, hloop⟩
      have hcongr : ∀ f : Semantic_Interval → I64 → SubState → Result (LoopStep SubState (OdinSlice Semantic_Interval)),
          (∀ v i st, f v i st = outerSubBody v i st) →
          sliceLoopAux cached 0 ((#[] : Array Semantic_Interval).push q, #[]) f =
          .ok (.done (subtractManyAux #[q] cached 0, nF)) := by
        intro f hf
        have hfeq : f = outerSubBody := funext fun v => funext fun i => funext fun st => hf v i st
        rw [hfeq]
        exact hloop
      rw [hcongr _ (fun v i st => by
        rcases st with ⟨c, n⟩
        unfold outerSubBody sliceLoop
        simp only [bind, pure]
        by_cases hc : ((c.size : Int) > i64MaxInt)
        · simp [hc]
        · simp only [hc, ↓reduceIte]
          have hci1 : ∀ g : Semantic_Interval → I64 → SubState → Result (LoopStep SubState (OdinSlice Semantic_Interval)),
              (∀ seg i bst, g seg i bst = innerSubBody v seg i bst) →
              sliceLoopAux c 0 (c, #[]) g = sliceLoopAux c 0 (c, #[]) (innerSubBody v) := by
            intro g hg; congr 1; funext seg i bst; exact hg seg i bst
          rw [hci1 _ (fun seg _ bst => by
            unfold innerSubBody; simp only [bind, pure])]
          cases sliceLoopAux c 0 (c, #[]) (innerSubBody v) with
          | ub _ => rfl
          | ok o1 =>
            cases o1 with
            | ret _ => rfl
            | done d1 =>
              by_cases hd : ((d1.2.size : Int) > i64MaxInt)
              · simp [hd]
              · simp only [hd, ↓reduceIte]
                have hci2 :
                    sliceLoopAux d1.2 0 (#[], d1.2)
                      (fun seg (_ : I64) (bst : SubState) => Result.ok (LoopStep.cont (bst.1.push seg, bst.2))) =
                    sliceLoopAux d1.2 0 (#[], d1.2) innerCopyBody := rfl
                rw [hci2]
                cases sliceLoopAux d1.2 0 (#[], d1.2) innerCopyBody with
                | ub _ => rfl
                | ok o2 =>
                  cases o2 with
                  | ret _ => rfl
                  | done d2 =>
                    cases sliceLen d2.1 with
                    | ub _ => rfl
                    | ok _ => rfl)]
    · simp
  have hsz : (subtractManySpec q cached).size ≤ 2 ^ cached.size := by
    unfold subtractManySpec
    cases intervalEmptySpec q
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := subtractManyAux_size_le cached cached.size 0 #[q] (by omega)
      simpa using h
    · simp
  refine ⟨hex, hsz, ?_⟩
  intro Ord hOrd hqOrd hcOrd
  unfold subtractManySpec
  cases hqe : intervalEmptySpec q
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1Ord : ∀ i (hi : i < (#[q] : Array Semantic_Interval).size), IntervalOrdered Ord ((#[q] : Array Semantic_Interval)[i]'hi) := by
      intro i hi
      have h0 : i = 0 := by simp at hi; exact hi
      subst h0; exact hqOrd
    have h1Disj : PairwiseDisjoint Ord #[q] := by
      intro i j hi hj hne; simp at hi hj; omega
    have hd := subtractManyAux_dar96 hOrd cached hcOrd cached.size 0 #[q] (by omega) h1Ord h1Disj
    have hiff : ∀ x, Ord x →
        (memIntervals (subtractManyAux #[q] cached 0) x ↔
          intervalContainsSpec q x = true ∧
          ∀ i (hi : i < cached.size), intervalContainsSpec (cached[i]'hi) x = false) := by
      intro x hx
      rw [hd.2.2 x hx]
      have hq1 : memIntervals #[q] x ↔ intervalContainsSpec q x = true := by
        constructor
        · rintro ⟨i, hi, hc⟩
          have h0 : i = 0 := by simp at hi; exact hi
          subst h0; exact hc
        · intro hc; exact ⟨0, by simp, hc⟩
      rw [hq1]
      exact ⟨fun ⟨a, b⟩ => ⟨a, fun i hi => b i hi (Nat.zero_le _)⟩,
             fun ⟨a, b⟩ => ⟨a, fun i hi _ => b i hi⟩⟩
    refine ⟨hiff, hd.2.1, ?_⟩
    intro hemp x hx hxq
    by_cases hexist : ∃ i, ∃ hi : i < cached.size, intervalContainsSpec (cached[i]'hi) x = true
    · exact hexist
    · exfalso
      have hall : ∀ i (hi : i < cached.size), intervalContainsSpec (cached[i]'hi) x = false := by
        intro i hi
        cases h : intervalContainsSpec (cached[i]'hi) x
        · rfl
        · exact absurd ⟨i, hi, h⟩ hexist
      have hmem := (hiff x hx).mpr ⟨hxq, hall⟩
      rw [hemp] at hmem
      rcases hmem with ⟨i, hi, _⟩
      simp at hi
  · simp only [↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      constructor
      · rintro ⟨i, hi, _⟩; simp at hi
      · rintro ⟨hxq, _⟩
        rw [emptySpec_implies_not_contains hOrd q x hqOrd hx hqe] at hxq
        cases hxq
    · intro i _ hi; simp at hi
    · intro _ x hx hxq
      rw [emptySpec_implies_not_contains hOrd q x hqOrd hx hqe] at hxq
      cases hxq

-- ---- 6. Machine-Proven TinyQuery Bugs B1 & B2 + Bit-Exact IEEE-754 Witness --

/-- **Machine-proven TinyQuery Bug B1 (`uop/batch.odin:400-455`) — Dar '96 NaN Poisoning**:
1. `interval_contains_value r nan = .ok true` for EVERY interval `r`, including
   empty intervals (where `interval_is_empty r = .ok true`)!
2. `vNan := { has_lo := true, lo := nan, lo_inc := false, has_hi := true, hi := nan, hi_inc := false }`
   has `interval_is_empty vNan = .ok false` AND `interval_contains_value vNan x = .ok true`
   for EVERY `x : OdinFloat64`.
3. For any non-empty-flagged `q`, `subtract_one_interval q vNan (some #[])` emits TWO
   remainders `#[left, right]` that STILL contain every `x ∈ q` — even though `vNan`
   contains every `x` (`interval_contains_value vNan x = .ok true`), directly violating
   Dar '96 remainder soundness (`x ∈ R → x ∉ V`)! -/
theorem bug_b1_dar96_nan_poisoning (nan : OdinFloat64) (hnan : FloatIsNaN nan)
    (r q : Semantic_Interval) (x : OdinFloat64) :
    let vNan : Semantic_Interval :=
      { has_lo := true, lo := nan, lo_inc := false, has_hi := true, hi := nan, hi_inc := false }
    let leftNan : Semantic_Interval :=
      { has_lo := q.has_lo, lo := q.lo, lo_inc := q.lo_inc, has_hi := true, hi := nan, hi_inc := true }
    let rightNan : Semantic_Interval :=
      { has_lo := true, lo := nan, lo_inc := true, has_hi := q.has_hi, hi := q.hi, hi_inc := q.hi_inc }
    (interval_contains_value r nan = .ok true) ∧
    (interval_is_empty vNan = .ok false) ∧
    (interval_contains_value vNan x = .ok true) ∧
    (intervalEmptySpec q = false →
      subtract_one_interval q vNan (some #[]) = .ok (some #[leftNan, rightNan]) ∧
      (interval_contains_value q x = .ok true →
        interval_contains_value leftNan x = .ok true ∧
        interval_contains_value rightNan x = .ok true ∧
        interval_contains_value vNan x = .ok true)) := by
  have hnan_lo := hnan r.lo
  have hnan_hi := hnan r.hi
  have hnan_self := hnan nan
  have hnan_x := hnan x
  have hnan_qlo := hnan q.lo
  have hnan_qhi := hnan q.hi
  have hc_r_nan : interval_contains_value r nan = .ok true := by
    rw [(interval_is_empty_and_contains_exact r nan).2.1]
    unfold intervalContainsSpec
    simp [hnan_lo.1, hnan_lo.2.2.2.2.1, hnan_hi.2.2.1, hnan_hi.2.2.2.2.1]
  have he_vNan : intervalEmptySpec
      { has_lo := true, lo := nan, lo_inc := false, has_hi := true, hi := nan, hi_inc := false } = false := by
    unfold intervalEmptySpec
    simp [hnan_self.2.2.1, hnan_self.2.2.2.2.1]
  have hc_vNan : interval_contains_value
      { has_lo := true, lo := nan, lo_inc := false, has_hi := true, hi := nan, hi_inc := false } x = .ok true := by
    rw [(interval_is_empty_and_contains_exact _ x).2.1]
    unfold intervalContainsSpec
    simp [hnan_x.2.1, hnan_x.2.2.2.1, hnan_x.2.2.2.2.2]
  refine ⟨hc_r_nan, ?_, hc_vNan, ?_⟩
  · rw [(interval_is_empty_and_contains_exact _ (0.0 : OdinFloat64)).1, he_vNan]
  · intro hqf
    have hsub : subtract_one_interval q
        { has_lo := true, lo := nan, lo_inc := false, has_hi := true, hi := nan, hi_inc := false }
        (some #[]) =
        .ok (some #[
          { has_lo := q.has_lo, lo := q.lo, lo_inc := q.lo_inc, has_hi := true, hi := nan, hi_inc := true },
          { has_lo := true, lo := nan, lo_inc := true, has_hi := q.has_hi, hi := q.hi, hi_inc := q.hi_inc }]) := by
      rw [(subtract_one_interval_exact q _ #[]).1]
      congr 2
      unfold subtractOneSpec
      have hel : intervalEmptySpec
          { has_lo := q.has_lo, lo := q.lo, lo_inc := q.lo_inc, has_hi := true, hi := nan, hi_inc := true } = false := by
        unfold intervalEmptySpec
        cases q.has_lo <;> simp [hnan_qlo.2.2.2.1, hnan_qlo.2.2.2.2.2]
      have her : intervalEmptySpec
          { has_lo := true, lo := nan, lo_inc := true, has_hi := q.has_hi, hi := q.hi, hi_inc := q.hi_inc } = false := by
        unfold intervalEmptySpec
        cases q.has_hi <;> simp [hnan_qhi.2.2.1, hnan_qhi.2.2.2.2.1]
      simp [hqf, he_vNan, hnan_qlo.1, hnan_qlo.2.2.2.2.1, hnan_qhi.2.1, hnan_qhi.2.2.2.2.2, hel, her]
    refine ⟨hsub, ?_⟩
    intro hxq
    rw [(interval_is_empty_and_contains_exact q x).2.1] at hxq
    have hxqB : intervalContainsSpec q x = true := Result.ok.inj hxq
    unfold intervalContainsSpec at hxqB
    simp only [Bool.and_eq_true] at hxqB
    refine ⟨?_, ?_, hc_vNan⟩
    · rw [(interval_is_empty_and_contains_exact _ x).2.1]
      congr 1
      unfold intervalContainsSpec
      simp only [hxqB.1, Bool.true_and, Bool.not_true, Bool.false_or, hnan_x.2.2.2.1,
        hnan_x.2.2.2.2.2, decide_false, Bool.false_and, Bool.or_false, Bool.not_false]
    · rw [(interval_is_empty_and_contains_exact _ x).2.1]
      congr 1
      unfold intervalContainsSpec
      simp only [hxqB.2, Bool.and_true, Bool.not_true, Bool.false_or, hnan_x.2.1,
        hnan_x.2.2.2.2.2, decide_false, Bool.false_and, Bool.or_false, Bool.not_false]

/-- **Machine-proven TinyQuery Bug B2 (`uop/batch.odin:400-480`) — IEEE-754 `±Inf` Spurious Remainders**:
1. `(-∞, -Inf)` (`has_lo := false, has_hi := true, hi := negInf, hi_inc := false`) and
   `(+Inf, +∞)` (`has_lo := true, lo := posInf, lo_inc := false, has_hi := false`) both
   return `interval_is_empty = .ok false`, even though NO non-NaN `f64` satisfies
   `interval_contains_value`!
2. Consequently, `subtract_semantic_intervals (-∞, +∞) #[[-Inf, +Inf]]` returns TWO
   spurious non-empty-flagged remainders `#[(-∞, -Inf), (+Inf, +∞)]` (length 2 ≠ 0)
   instead of `#[]`, violating the "empty result = 100% cache hit (0 SQL)" contract even
   though `[-Inf, +Inf]` contains every non-NaN `f64`! -/
theorem bug_b2_dar96_inf_spurious_remainders
    {Ord : OdinFloat64 → Prop} (hOrd : FloatOrdered Ord)
    (negInf posInf : OdinFloat64)
    (hni : Ord negInf) (hpi : Ord posInf)
    (hlt_np : negInf < posInf)
    (hmin : ∀ x, Ord x → negInf < x ∨ (x == negInf) = true)
    (hmax : ∀ x, Ord x → x < posInf ∨ (x == posInf) = true) :
    let qAll : Semantic_Interval := { has_lo := false, has_hi := false }
    let vAll : Semantic_Interval :=
      { has_lo := true, lo := negInf, lo_inc := true, has_hi := true, hi := posInf, hi_inc := true }
    let rNeg : Semantic_Interval := { has_lo := false, has_hi := true, hi := negInf, hi_inc := false }
    let rPos : Semantic_Interval := { has_lo := true, lo := posInf, lo_inc := false, has_hi := false }
    (interval_is_empty rNeg = .ok false) ∧
    (interval_is_empty rPos = .ok false) ∧
    (∀ x, Ord x → interval_contains_value rNeg x = .ok false ∧ interval_contains_value rPos x = .ok false) ∧
    (∀ x, Ord x → interval_contains_value vAll x = .ok true) ∧
    (subtract_semantic_intervals qAll #[vAll] = .ok #[rNeg, rPos]) := by
  have heNeg : interval_is_empty { has_lo := false, has_hi := true, hi := negInf, hi_inc := false } = .ok false := by
    rw [(interval_is_empty_and_contains_exact _ (0.0 : OdinFloat64)).1]; rfl
  have hePos : interval_is_empty { has_lo := true, lo := posInf, lo_inc := false, has_hi := false } = .ok false := by
    rw [(interval_is_empty_and_contains_exact _ (0.0 : OdinFloat64)).1]; rfl
  refine ⟨heNeg, hePos, ?_, ?_, ?_⟩
  · intro x hx
    constructor
    · rw [(interval_is_empty_and_contains_exact _ x).2.1]
      congr 1
      unfold intervalContainsSpec
      simp only [Bool.not_false, Bool.true_or, Bool.true_and, Bool.not_true, Bool.false_or,
        Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq, Bool.and_true]
      rcases hmin x hx with hlt | heq
      · exact Or.inl ((hOrd.gt_iff_lt x negInf).mpr hlt)
      · exact Or.inr heq
    · rw [(interval_is_empty_and_contains_exact _ x).2.1]
      congr 1
      unfold intervalContainsSpec
      simp only [Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq, Bool.and_true]
      rcases hmax x hx with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq
  · intro x hx
    rw [(interval_is_empty_and_contains_exact _ x).2.1]
    congr 1
    unfold intervalContainsSpec
    simp only [Bool.not_true, Bool.false_or, Bool.and_false, Bool.or_false, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro hlt
      rcases hmin x hx with hgt | heq
      · exact hOrd.lt_asym negInf x hni hx hgt hlt
      · have hne := hOrd.lt_not_eq x negInf hx hni hlt
        rw [hne] at heq; cases heq
    · intro hgt
      have hlt := (hOrd.gt_iff_lt x posInf).mp hgt
      rcases hmax x hx with hlt2 | heq
      · exact hOrd.lt_asym x posInf hx hpi hlt2 hlt
      · have hne := hOrd.lt_not_eq posInf x hpi hx hlt
        have hsym := hOrd.eq_symm x posInf hx hpi heq
        rw [hne] at hsym; cases hsym
  · have hsz1 : ((#[{ has_lo := true, lo := negInf, lo_inc := true, has_hi := true, hi := posInf, hi_inc := true }] : OdinSlice Semantic_Interval).size : Int) ≤ i64MaxInt := by
      simp [i64MaxInt]
    have hpow1 : ((2 ^ (#[{ has_lo := true, lo := negInf, lo_inc := true, has_hi := true, hi := posInf, hi_inc := true }] : OdinSlice Semantic_Interval).size : Nat) : Int) ≤ i64MaxInt := by
      simp [i64MaxInt]
    rw [(subtract_semantic_intervals_exact_and_dar96_complete _ _ hsz1 hpow1).1]
    congr 1
    have hng : ¬(negInf > posInf) := fun hg => hOrd.lt_asym negInf posInf hni hpi hlt_np ((hOrd.gt_iff_lt negInf posInf).mp hg)
    unfold subtractManySpec subtractManyAux subtractStepSpec subtractStepAux subtractOneSpec
    simp only [intervalEmptySpec, hng, Bool.false_and, Bool.and_false, Bool.and_true,
      Bool.not_true, Bool.not_false, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton,
      Array.empty_append]
    unfold subtractStepAux
    simp only [Array.size_singleton, Nat.lt_irrefl, ↓reduceDIte]
    unfold subtractManyAux
    simp

/-- Bit-exact IEEE-754 non-vacuity witness via `LeadinTrusted.F64Bits`:
proves that `F64Bits.qNaN` satisfies every NaN law and that `F64Bits.negInf < F64Bits.posInf`
satisfy exact extremality over ALL non-NaN IEEE-754 binary64 bit patterns. -/
theorem ieee754_batch_bits_nonvacuity :
    (∀ y : F64Bits,
      F64Bits.qNaN.ieeeLt y = false ∧ y.ieeeLt F64Bits.qNaN = false ∧
      F64Bits.qNaN.ieeeEq y = false ∧ y.ieeeEq F64Bits.qNaN = false) ∧
    (F64Bits.negInf.ieeeLt F64Bits.posInf = true) ∧
    (∀ x : F64Bits, x.isNaN = false →
      (F64Bits.negInf.ieeeLt x = true ∨ x.ieeeEq F64Bits.negInf = true) ∧
      (x.ieeeLt F64Bits.posInf = true ∨ x.ieeeEq F64Bits.posInf = true)) := by
  refine ⟨?_, by decide, ?_⟩
  · intro y
    have hq : F64Bits.qNaN.isNaN = true := by decide
    simp [F64Bits.ieeeLt, F64Bits.ieeeEq, hq]
  · intro x hx
    have hni_nan : F64Bits.negInf.isNaN = false := by decide
    have hpi_nan : F64Bits.posInf.isNaN = false := by decide
    have hni_zero : F64Bits.negInf.isZero = false := by decide
    have hpi_zero : F64Bits.posInf.isZero = false := by decide
    have hni_sign : F64Bits.negInf.sign = true := by decide
    have hpi_sign : F64Bits.posInf.sign = false := by decide
    have hni_mag : F64Bits.negInf.mag = 0x7FF0000000000000 := by decide
    have hpi_mag : F64Bits.posInf.mag = 0x7FF0000000000000 := by decide
    have hmag_le : x.mag ≤ 0x7FF0000000000000 := by
      unfold F64Bits.isNaN F64Bits.exp F64Bits.frac at hx
      unfold F64Bits.mag
      have hm1 : (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 63 - 1 := by decide
      have hm2 : (0x7FF : UInt64).toNat = 2 ^ 11 - 1 := by decide
      have hm3 : (0x000FFFFFFFFFFFFF : UInt64).toNat = 2 ^ 52 - 1 := by decide
      have h52 : (52 : UInt64).toNat % 64 = 52 := by decide
      have hx_b : x.bits.toNat < 2 ^ 64 := x.bits.toBitVec.isLt
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
        UInt64.toNat_and, UInt64.toNat_shiftRight, hm1, hm2, hm3, h52] at hx ⊢
      have hand63 : x.bits.toNat &&& (2 ^ 63 - 1) = x.bits.toNat % 2 ^ 63 := Nat.and_two_pow_sub_one_eq_mod _ 63
      have hand52 : x.bits.toNat &&& (2 ^ 52 - 1) = x.bits.toNat % 2 ^ 52 := Nat.and_two_pow_sub_one_eq_mod _ 52
      have hand11 : (x.bits.toNat >>> 52) &&& (2 ^ 11 - 1) = (x.bits.toNat / 2 ^ 52) % 2 ^ 11 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
      rw [hand63]
      rw [hand52, hand11] at hx
      rcases hx with hne2047 | hfrac0 <;> omega
    have hsign_bits : ∀ s : Bool, x.sign = s → x.mag = 0x7FF0000000000000 →
        x.bits = (if s then (0xFFF0000000000000 : UInt64) else (0x7FF0000000000000 : UInt64)) := by
      intro s hxs hxm
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change x.bits.toNat = (if s then (0xFFF0000000000000 : UInt64) else (0x7FF0000000000000 : UInt64)).toNat
      unfold F64Bits.sign at hxs
      unfold F64Bits.mag at hxm
      have hm1 : (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 63 - 1 := by decide
      have hx_b : x.bits.toNat < 2 ^ 64 := x.bits.toBitVec.isLt
      simp only [UInt64.toNat_and, hm1] at hxm
      have hand63 : x.bits.toNat &&& (2 ^ 63 - 1) = x.bits.toNat % 2 ^ 63 := Nat.and_two_pow_sub_one_eq_mod _ 63
      rw [hand63] at hxm
      have hbit63 : (((x.bits >>> (63 : UInt64)) &&& (1 : UInt64)).toNat) = x.bits.toNat / 2 ^ 63 := by
        simp only [UInt64.toNat_and, UInt64.toNat_shiftRight]
        show (x.bits.toNat >>> 63) &&& 1 = x.bits.toNat / 2 ^ 63
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        omega
      cases s
      · have h0 : ((x.bits >>> (63 : UInt64)) &&& (1 : UInt64)) = (0 : UInt64) := by
          simpa [bne] using hxs
        have h0n : x.bits.toNat / 2 ^ 63 = 0 := by rw [← hbit63, h0]; rfl
        have hlit : (0x7FF0000000000000 : UInt64).toNat = 0x7FF0000000000000 := by decide
        simp [hlit]; omega
      · have hne0 : ((x.bits >>> (63 : UInt64)) &&& (1 : UInt64)) ≠ (0 : UInt64) := by
          simpa [bne] using hxs
        have h1n : x.bits.toNat / 2 ^ 63 = 1 := by
          have : x.bits.toNat / 2 ^ 63 ≠ 0 := fun hz => hne0 (by
            apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change ((x.bits >>> (63 : UInt64)) &&& (1 : UInt64)).toNat = 0
            rw [hbit63, hz])
          omega
        have hlit : (0xFFF0000000000000 : UInt64).toNat = 2 ^ 63 + 0x7FF0000000000000 := by decide
        simp [hlit]; omega
    constructor
    · cases hxs : x.sign
      · left; simp [F64Bits.ieeeLt, hni_nan, hx, hni_zero, hni_sign, hxs]
      · by_cases hlt : x.mag < 0x7FF0000000000000
        · left; simp [F64Bits.ieeeLt, hni_nan, hx, hni_zero, hni_sign, hxs, hni_mag, hlt]
        · right
          have hmeq : x.mag = 0x7FF0000000000000 := by omega
          have hxb := hsign_bits true hxs hmeq
          have hxeq : x = F64Bits.negInf := by
            cases x; simp only [F64Bits.negInf]; simpa using hxb
          rw [hxeq]; decide
    · cases hxs : x.sign
      · by_cases hlt : x.mag < 0x7FF0000000000000
        · left; simp [F64Bits.ieeeLt, hpi_nan, hx, hpi_zero, hpi_sign, hxs, hpi_mag, hlt]
        · right
          have hmeq : x.mag = 0x7FF0000000000000 := by omega
          have hxb := hsign_bits false hxs hmeq
          have hxeq : x = F64Bits.posInf := by
            cases x; simp only [F64Bits.posInf]; simpa using hxb
          rw [hxeq]; decide
      · left; simp [F64Bits.ieeeLt, hpi_nan, hx, hpi_zero, hpi_sign, hxs]

end TinyQueryVerified.Stage30BatchProof
