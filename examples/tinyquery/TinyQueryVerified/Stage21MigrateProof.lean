import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21MigrateCaptured
import TinyQueryVerified.Stage21MigrateSpec

open LeadinTrusted
open TinyQueryVerified.Stage21MigrateCaptured
open TinyQueryVerified.Stage21MigrateSpec

namespace TinyQueryVerified.Stage21MigrateProof

/-! ## Shared Helpers -/

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem int64_toInt_ofInt_nat {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at h
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem sliceLen_of_size_le {α : Type} {s : Array α}
    (h : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hnot : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]

private theorem sliceGet_of_nat {α : Type} {s : Array α} {idx : Nat}
    (hlt : idx < s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt (idx : Int)) = Result.ok (s[idx]'hlt) := by
  unfold sliceGet
  have hti : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
  have hnn : ¬((Int64.ofInt (idx : Int)).toInt < 0) := by omega
  have hnat : (Int64.ofInt (idx : Int)).toInt.toNat = idx := by omega
  simp only [hnn, ↓reduceDIte, hnat, hlt]

private theorem odinStringEqualFold_ascii {u v : OdinString}
    (hu : isAsciiStr u) (hv : isAsciiStr v) :
    odinStringEqualFold u v = Result.ok (asciiEqualFold u v) := by
  unfold odinStringEqualFold asciiEqualFold
  have hau : u.any (fun b => b >= (128 : U8)) = false := by
    cases h : u.any (fun b => b >= (128 : U8))
    · rfl
    · rw [Array.any_iff_exists] at h
      obtain ⟨j, hj, _, _, hge⟩ := h
      have hlt : (u[j]'hj).toNat < 128 := UInt8.lt_iff_toNat_lt.mp (hu j hj)
      have hge' : 128 ≤ (u[j]'hj).toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hge)
      omega
  have hav : v.any (fun b => b >= (128 : U8)) = false := by
    cases h : v.any (fun b => b >= (128 : U8))
    · rfl
    · rw [Array.any_iff_exists] at h
      obtain ⟨j, hj, _, _, hge⟩ := h
      have hlt : (v[j]'hj).toNat < 128 := UInt8.lt_iff_toNat_lt.mp (hv j hj)
      have hge' : 128 ≤ (v[j]'hj).toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hge)
      omega
  simp only [hau, hav, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hsz : u.size = v.size
  · have h1 : (u.size != v.size) = false := by simp [bne, hsz]
    have h2 : (u.size == v.size) = true := beq_iff_eq.mpr hsz
    simp [h1, h2]
  · have h1 : (u.size != v.size) = true := by simp [bne, beq_false_of_ne hsz]
    have h2 : (u.size == v.size) = false := beq_false_of_ne hsz
    simp [h1, h2]

private theorem asciiEqualFoldAux_refl (u : Array U8) (i rem : Nat) (h : i + rem ≤ u.size) :
    odinAsciiEqualFoldAux u u i rem = true := by
  induction rem generalizing i with
  | zero => rfl
  | succ k ih =>
    unfold odinAsciiEqualFoldAux
    have hi : i < u.size ∧ i < u.size := ⟨by omega, by omega⟩
    simp only [hi, beq_self_eq_true, ↓reduceIte]
    exact ih (i + 1) (by omega)

private theorem asciiEqualFold_refl (u : OdinString) : asciiEqualFold u u = true := by
  unfold asciiEqualFold
  simp only [beq_self_eq_true, Bool.true_and]
  exact asciiEqualFoldAux_refl u 0 u.size (by omega)

private theorem asciiEqualFoldAux_symm (u v : Array U8) (i rem : Nat) :
    odinAsciiEqualFoldAux u v i rem = odinAsciiEqualFoldAux v u i rem := by
  induction rem generalizing i with
  | zero => rfl
  | succ k ih =>
    unfold odinAsciiEqualFoldAux
    by_cases h : i < u.size ∧ i < v.size
    · have h' : i < v.size ∧ i < u.size := ⟨h.2, h.1⟩
      simp only [h]
      by_cases he : odinAsciiToLower (u[i]'h.1) = odinAsciiToLower (v[i]'h.2)
      · have h1 : (odinAsciiToLower (u[i]'h.1) == odinAsciiToLower (v[i]'h.2)) = true := beq_iff_eq.mpr he
        have h2 : (odinAsciiToLower (v[i]'h.2) == odinAsciiToLower (u[i]'h.1)) = true := beq_iff_eq.mpr he.symm
        simp only [h1, h2, ↓reduceIte]
        exact ih (i + 1)
      · have h1 : (odinAsciiToLower (u[i]'h.1) == odinAsciiToLower (v[i]'h.2)) = false := beq_false_of_ne he
        have h2 : (odinAsciiToLower (v[i]'h.2) == odinAsciiToLower (u[i]'h.1)) = false := beq_false_of_ne (Ne.symm he)
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    · have h' : ¬(i < v.size ∧ i < u.size) := fun ⟨hv, hu⟩ => h ⟨hu, hv⟩
      simp only [h, h', ↓reduceDIte]

private theorem asciiEqualFold_symm (u v : OdinString) :
    asciiEqualFold u v = asciiEqualFold v u := by
  unfold asciiEqualFold
  by_cases hsz : u.size = v.size
  · rw [hsz]
    simp only [beq_self_eq_true, Bool.true_and]
    exact asciiEqualFoldAux_symm u v 0 v.size
  · have h1 : (u.size == v.size) = false := beq_false_of_ne hsz
    have h2 : (v.size == u.size) = false := beq_false_of_ne (Ne.symm hsz)
    simp [h1, h2]

/-- Generic first-match `sliceLoopAux` equivalence for `find_col`, `find_key`, and `find_index`. -/
private theorem sliceLoopAux_firstMatch {α : Type} (xs : Array α)
    (f : α → Result Bool) (p : α → Bool)
    (hfp : ∀ j (hj : j < xs.size), f (xs[j]'hj) = Result.ok (p (xs[j]'hj)))
    (idx : Nat) :
    (do
      match ← sliceLoopAux xs idx ()
        (fun (x : α) (i : I64) (_ : Unit) => do
          if (← f x) then do
            return (LoopStep.ret i : LoopStep Unit I64)
          return (LoopStep.cont () : LoopStep Unit I64)) with
      | .ret r => return r
      | .done _ => pure ()
      return (-((1 : I64)))) = Result.ok (firstMatchIdxAux p xs idx) := by
  unfold sliceLoopAux firstMatchIdxAux
  by_cases hlt : idx < xs.size
  · simp only [hlt, ↓reduceDIte, hfp idx hlt, result_bind_ok]
    cases hp : p (xs[idx]'hlt)
    · simp only [Bool.false_eq_true, ↓reduceIte, result_pure]
      exact sliceLoopAux_firstMatch xs f p hfp (idx + 1)
    · simp only [↓reduceIte, result_pure, result_bind_ok]
  · simp only [hlt, ↓reduceDIte, result_bind_ok, result_pure]
termination_by xs.size - idx

private theorem firstMatchIdxAux_range {α : Type} (p : α → Bool) (xs : Array α) (idx : Nat) :
    firstMatchIdxAux p xs idx = (-1 : I64) ∨
    ∃ m, ∃ _hm : m < xs.size, idx ≤ m ∧ firstMatchIdxAux p xs idx = Int64.ofInt (m : Int) := by
  unfold firstMatchIdxAux
  by_cases hlt : idx < xs.size
  · simp only [hlt, ↓reduceDIte]
    cases p (xs[idx]'hlt)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases firstMatchIdxAux_range p xs (idx + 1) with h1 | ⟨m, hm1, hm2, hmeq⟩
      · exact Or.inl h1
      · exact Or.inr ⟨m, hm1, by omega, hmeq⟩
    · simp only [↓reduceIte]
      exact Or.inr ⟨idx, hlt, Nat.le_refl _, rfl⟩
  · simp only [hlt, ↓reduceDIte]
    exact Or.inl trivial
termination_by xs.size - idx

private theorem firstMatchIdxAux_spec {α : Type} (p : α → Bool) (xs : Array α)
    (hmax : (xs.size : Int) ≤ i64MaxInt) (idx : Nat) :
    (firstMatchIdxAux p xs idx = (-1 : I64) ↔
      ∀ j (hj : j < xs.size), idx ≤ j → p (xs[j]'hj) = false) ∧
    (∀ k (hk : k < xs.size), idx ≤ k →
      (firstMatchIdxAux p xs idx = Int64.ofInt (k : Int) ↔
        p (xs[k]'hk) = true ∧ ∀ j (hj : j < xs.size), idx ≤ j → j < k → p (xs[j]'hj) = false)) := by
  unfold firstMatchIdxAux
  by_cases hlt : idx < xs.size
  · simp only [hlt, ↓reduceDIte]
    cases hp : p (xs[idx]'hlt)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨ih_none, ih_some⟩ := firstMatchIdxAux_spec p xs hmax (idx + 1)
      constructor
      · rw [ih_none]
        constructor
        · intro hall j hj hij
          by_cases hji : j = idx
          · subst hji; exact hp
          · exact hall j hj (by omega)
        · intro hall j hj hij
          exact hall j hj (by omega)
      · intro k hk hik
        by_cases hki : k = idx
        · subst hki
          constructor
          · intro heq
            rcases firstMatchIdxAux_range p xs (k + 1) with hneg | ⟨m, hm1, hm2, hmeq⟩
            · rw [hneg] at heq
              have hti := congrArg Int64.toInt heq
              have htiL : (-1 : I64).toInt = -1 := by decide
              have htiR : (Int64.ofInt (k : Int)).toInt = (k : Int) := int64_toInt_ofInt_nat (by omega)
              omega
            · rw [hmeq] at heq
              have hti := congrArg Int64.toInt heq
              have htiL : (Int64.ofInt (m : Int)).toInt = (m : Int) := int64_toInt_ofInt_nat (by omega)
              have htiR : (Int64.ofInt (k : Int)).toInt = (k : Int) := int64_toInt_ofInt_nat (by omega)
              omega
          · intro ⟨htrue, _⟩
            rw [hp] at htrue; cases htrue
        · rw [ih_some k hk (by omega)]
          constructor
          · intro ⟨htrue, hprev⟩
            refine ⟨htrue, fun j hj hij hjk => ?_⟩
            by_cases hji : j = idx
            · subst hji; exact hp
            · exact hprev j hj (by omega) hjk
          · intro ⟨htrue, hprev⟩
            exact ⟨htrue, fun j hj hij hjk => hprev j hj (by omega) hjk⟩
    · simp only [↓reduceIte]
      constructor
      · constructor
        · intro heq
          have hti := congrArg Int64.toInt heq
          have htiL : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
          have htiR : (-1 : I64).toInt = -1 := by decide
          omega
        · intro hall
          have := hall idx hlt (Nat.le_refl _)
          rw [hp] at this; cases this
      · intro k hk hik
        constructor
        · intro heq
          have hti := congrArg Int64.toInt heq
          have htiL : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
          have htiR : (Int64.ofInt (k : Int)).toInt = (k : Int) := int64_toInt_ofInt_nat (by omega)
          have hki : k = idx := by omega
          subst hki
          exact ⟨hp, fun j _ hij hjk => by omega⟩
        · intro ⟨_, hprev⟩
          by_cases hki : k = idx
          · subst hki; rfl
          · have := hprev idx hlt (Nat.le_refl _) (by omega)
            rw [hp] at this; cases this
  · simp only [hlt, ↓reduceDIte]
    constructor
    · constructor
      · intro _ j hj hij; omega
      · intro _; trivial
    · intro k hk hik; omega
termination_by xs.size - idx

/-! ## Audited Theorems: `safe_widening` -/

/-- Exact specification of `migrate.odin:safe_widening` over all 144 `(Type_, Type_)` pairs. -/
theorem safe_widening_exact (from_ to : Type_) :
    safe_widening from_ to = Result.ok (expectedSafeWidening from_ to) := by
  cases from_ <;> cases to <;> rfl

/-- `safe_widening` forms a complete partial order on `Type_` (reflexive, antisymmetric,
    transitive) with unique top element `Type_.TEXT`, numeric chain
    `BOOL < INT < BIGINT < DECIMAL < FLOAT < TEXT`, and temporal edge `DATE < TIMESTAMP < TEXT`. -/
theorem safe_widening_partial_order :
    (∀ a : Type_, safe_widening a a = Result.ok true) ∧
    (∀ a b : Type_, safe_widening a b = Result.ok true → safe_widening b a = Result.ok true → a = b) ∧
    (∀ a b c : Type_, safe_widening a b = Result.ok true → safe_widening b c = Result.ok true → safe_widening a c = Result.ok true) ∧
    (∀ a : Type_, safe_widening a Type_.TEXT = Result.ok true) ∧
    (∀ b : Type_, safe_widening Type_.TEXT b = Result.ok true → b = Type_.TEXT) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a; cases a <;> rfl
  · intro a b hab hba
    cases a <;> cases b <;> first | rfl | (exfalso; revert hab hba; decide)
  · intro a b c hab hbc
    cases a <;> cases b
    all_goals
      first
      | (exfalso; revert hab; decide)
      | (cases c <;> first | rfl | (exfalso; revert hbc; decide))
  · intro a; cases a <;> rfl
  · intro b hb; cases b <;> first | rfl | (exfalso; revert hb; decide)

/-- REAL PRECISION-LOSS BUGS (`migrate.odin:53,57-58`):
    Despite `migrate.odin:49-50` claiming `safe_widening` is true iff converting `from -> to`
    "preserves all values without truncation or parse failure":
    1. `safe_widening .BIGINT .FLOAT = true` is LOSSY in IEEE-754 binary64: `n = 2^53 + 1`
       is a valid `i64` (`0 ≤ n ≤ i64MaxInt`), yet every IEEE-754 binary64 value in
       `[2^53, 2^54)` has form `(2^52 + f) * 2` (even) and cannot represent `2^53 + 1`.
    2. `safe_widening .DECIMAL .FLOAT = true` is lossy (exact base-10 decimals lose precision in binary64).
    3. `safe_widening .BYTES .TEXT = true` permits arbitrary non-UTF-8/NUL bytes into `TEXT`. -/
theorem safe_widening_precision_loss_bugs :
    safe_widening Type_.BIGINT Type_.FLOAT = Result.ok true ∧
    safe_widening Type_.DECIMAL Type_.FLOAT = Result.ok true ∧
    safe_widening Type_.BYTES Type_.TEXT = Result.ok true ∧
    ((0 : Int) ≤ (2 ^ 53 + 1 : Int) ∧ (2 ^ 53 + 1 : Int) ≤ i64MaxInt ∧
      ∀ f : Nat, f < 2 ^ 52 → ((2 ^ 52 + f : Nat) * 2 : Int) ≠ (2 ^ 53 + 1 : Int)) := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, ?_⟩
  intro f _
  omega

/-! ## Audited Theorems: `find_col` -/

/-- Exact first-match index specification of `migrate.odin:find_col` on ASCII inputs. -/
theorem find_col_exact (cols : OdinSlice Column) (name : OdinString)
    (hmax : (cols.size : Int) ≤ i64MaxInt)
    (hname : isAsciiStr name)
    (hcols : ∀ j (hj : j < cols.size), isAsciiStr (cols[j]'hj).name) :
    find_col cols name = Result.ok (expectedFindCol cols name) ∧
    (expectedFindCol cols name = (-1 : I64) ↔
      ∀ j (hj : j < cols.size), asciiEqualFold (cols[j]'hj).name name = false) ∧
    (∀ k (hk : k < cols.size),
      expectedFindCol cols name = Int64.ofInt (k : Int) ↔
        asciiEqualFold (cols[k]'hk).name name = true ∧
        ∀ j (hj : j < cols.size), j < k → asciiEqualFold (cols[j]'hj).name name = false) := by
  have hexact : find_col cols name = Result.ok (expectedFindCol cols name) := by
    unfold find_col sliceLoop expectedFindCol firstMatchIdx
    have hnot : ¬((cols.size : Int) > i64MaxInt) := by omega
    simp only [hnot, ↓reduceIte]
    exact sliceLoopAux_firstMatch cols (fun c => odinStringEqualFold c.name name)
      (fun c => asciiEqualFold c.name name)
      (fun j hj => odinStringEqualFold_ascii (hcols j hj) hname) 0
  have ⟨hnone, hsome⟩ := firstMatchIdxAux_spec (fun c : Column => asciiEqualFold c.name name) cols hmax 0
  refine ⟨hexact, ?_, ?_⟩
  · unfold expectedFindCol firstMatchIdx
    rw [hnone]
    exact ⟨fun h j hj => h j hj (Nat.zero_le _), fun h j hj _ => h j hj⟩
  · intro k hk
    unfold expectedFindCol firstMatchIdx
    rw [hsome k hk (Nat.zero_le _)]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj hjk => h2 j hj (Nat.zero_le _) hjk⟩,
           fun ⟨h1, h2⟩ => ⟨h1, fun j hj _ hjk => h2 j hj hjk⟩⟩

/-! ## Audited Theorems: `key_eq` & `find_key` -/

private theorem array_contains_eq_list_contains {α : Type} [BEq α] [LawfulBEq α] (a : Array α) (x : α) :
    a.contains x = a.toList.contains x := by
  cases h1 : a.contains x
  · cases h2 : a.toList.contains x
    · rfl
    · exfalso
      have hm : x ∈ a := Array.mem_def.mpr (List.contains_iff_mem.mp h2)
      have hc : a.contains x = true := Array.contains_iff_mem.mpr hm
      rw [h1] at hc; cases hc
  · have hm : x ∈ a.toList := Array.mem_def.mp (Array.contains_iff_mem.mp h1)
    exact (List.contains_iff_mem.mpr hm).symm

private theorem sliceLoopAux_key_cols (acols bcols : Array OdinString) (idx : Nat) :
    sliceLoopAux acols idx ()
      (fun (c : OdinString) (__idx_11 : I64) (__bst_12 : Unit) => do
        if (!(bcols.contains c)) then do
          return (LoopStep.ret false : LoopStep Unit Bool)
        return (LoopStep.cont () : LoopStep Unit Bool)) =
      if (acols.toList.drop idx).all (fun c => bcols.toList.contains c) then
        Result.ok (LoopOut.done ())
      else
        Result.ok (LoopOut.ret false) := by
  unfold sliceLoopAux
  by_cases hlt : idx < acols.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : acols.toList.drop idx = acols[idx]'hlt :: acols.toList.drop (idx + 1) := by
      have hi' : idx < acols.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hi']; rfl
    rw [hdrop, List.all_cons, array_contains_eq_list_contains]
    cases hc : bcols.toList.contains (acols[idx]'hlt)
    · simp [result_bind_ok, result_pure]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok, Bool.true_and]
      exact sliceLoopAux_key_cols acols bcols (idx + 1)
  · simp only [hlt, ↓reduceDIte]
    have hdrop : acols.toList.drop idx = [] := by
      apply List.drop_eq_nil_of_le
      have : acols.toList.length = acols.size := Array.length_toList
      omega
    rw [hdrop]
    rfl
termination_by acols.size - idx

/-- Exact specification of `schema.odin:key_eq` on ASCII `on_delete`/`on_update`. -/
theorem key_eq_exact (a b : Key)
    (ha : keyAscii a) (hb : keyAscii b)
    (hasz : (a.cols.size : Int) ≤ i64MaxInt) (hbsz : (b.cols.size : Int) ≤ i64MaxInt) :
    key_eq a b = Result.ok (expectedKeyEq a b) := by
  unfold key_eq expectedKeyEq
  by_cases hkr : a.kind = b.kind ∧ a.ref = b.ref
  · have hkr1 : (a.kind != b.kind) = false := by simp [bne, hkr.1]
    have hkr2 : (a.ref != b.ref) = false := by simp [bne, hkr.2]
    have hkr1' : (a.kind == b.kind) = true := beq_iff_eq.mpr hkr.1
    have hkr2' : (a.ref == b.ref) = true := beq_iff_eq.mpr hkr.2
    simp only [hkr1, hkr2, hkr1', hkr2', Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    rw [odinStringEqualFold_ascii ha.1 hb.1]
    simp only [result_bind_ok]
    cases hdel : asciiEqualFold a.on_delete b.on_delete
    · simp [result_pure, result_bind_ok]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      rw [odinStringEqualFold_ascii ha.2 hb.2]
      simp only [result_bind_ok, result_pure]
      cases hupd : asciiEqualFold a.on_update b.on_update
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        rw [sliceLen_of_size_le hasz, sliceLen_of_size_le hbsz]
        simp only [result_bind_ok]
        by_cases hsz : a.cols.size = b.cols.size
        · have hsz1 : (Int64.ofInt (a.cols.size : Int) != Int64.ofInt (b.cols.size : Int)) = false := by
            rw [hsz]; simp [bne]
          have hsz2 : (a.cols.size == b.cols.size) = true := beq_iff_eq.mpr hsz
          simp only [hsz1, hsz2, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          unfold sliceLoop
          have hnot : ¬((a.cols.size : Int) > i64MaxInt) := by omega
          simp only [hnot, ↓reduceIte]
          have hloop := sliceLoopAux_key_cols a.cols b.cols 0
          simp only [List.drop_zero, result_pure] at hloop
          rw [hloop]
          cases a.cols.toList.all (fun c => b.cols.toList.contains c) <;> rfl
        · have hne : Int64.ofInt (a.cols.size : Int) ≠ Int64.ofInt (b.cols.size : Int) := by
            intro heq
            have hti := congrArg Int64.toInt heq
            have h1 := int64_toInt_ofInt_nat hasz
            have h2 := int64_toInt_ofInt_nat hbsz
            omega
          have hsz1 : (Int64.ofInt (a.cols.size : Int) != Int64.ofInt (b.cols.size : Int)) = true := by
            simp [bne, beq_false_of_ne hne]
          have hsz2 : (a.cols.size == b.cols.size) = false := beq_false_of_ne hsz
          simp [hsz1, hsz2]
  · have hor : ((a.kind != b.kind) || (a.ref != b.ref)) = true := by
      by_cases h1 : a.kind = b.kind
      · have h2 : a.ref ≠ b.ref := fun hr => hkr ⟨h1, hr⟩
        simp [bne, beq_false_of_ne h2]
      · simp [bne, beq_false_of_ne h1]
    have hand : ((a.kind == b.kind) && (a.ref == b.ref)) = false := by
      by_cases h1 : a.kind = b.kind
      · have h2 : a.ref ≠ b.ref := fun hr => hkr ⟨h1, hr⟩
        simp [beq_false_of_ne h2]
      · simp [beq_false_of_ne h1]
    simp only [hor, ↓reduceIte, result_pure]
    rw [Bool.and_assoc, Bool.and_assoc, Bool.and_assoc, Bool.and_assoc]
    have hland : (a.kind == b.kind) = false ∨ (a.ref == b.ref) = false := by
      by_cases h1 : a.kind = b.kind
      · exact Or.inr (beq_false_of_ne (fun hr => hkr ⟨h1, hr⟩))
      · exact Or.inl (beq_false_of_ne h1)
    rcases hland with h1 | h2
    · simp [h1]
    · simp [h2]

/-- Reflexivity of `key_eq` on all ASCII keys with bounded `cols.size`. -/
theorem key_eq_refl (k : Key) (hk : keyAscii k) (hsz : (k.cols.size : Int) ≤ i64MaxInt) :
    key_eq k k = Result.ok true := by
  rw [key_eq_exact k k hk hk hsz hsz]
  unfold expectedKeyEq
  simp only [beq_self_eq_true, asciiEqualFold_refl, Bool.true_and]
  have hall : k.cols.toList.all (fun c => k.cols.toList.contains c) = true := by
    rw [List.all_eq_true]
    intro c hc
    exact List.contains_iff_mem.mpr hc
  rw [hall]

private theorem isAscii_of_list_all {s : OdinString}
    (h : s.toList.all (fun b => decide (b < (128 : U8))) = true) : isAsciiStr s := by
  intro j hj
  have hmem : s[j]'hj ∈ s.toList := List.mem_iff_getElem.mpr ⟨j, by simpa using hj, rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp h _ hmem)

/-- REAL BUG (`schema.odin:117-125`):
    1. `key_eq` is NOT symmetric when a key has duplicate column names:
       `keyDupA = {cols = ["id", "id"]}` vs `keyDupB = {cols = ["id", "name"]}` yields
       `key_eq keyDupA keyDupB = true` yet `key_eq keyDupB keyDupA = false`!
    2. `key_eq` compares column names case-sensitively (`"id"` ≠ `"ID"`), inconsistent with
       case-insensitive `find_col`, `index_eq`, `is_single_pk_col`, and `key_eq`'s own `on_delete`/`on_update`. -/
theorem key_eq_asymmetric_and_case_sensitive_bugs :
    key_eq keyDupA keyDupB = Result.ok true ∧
    key_eq keyDupB keyDupA = Result.ok false ∧
    key_eq keyLower keyUpper = Result.ok false := by
  have hEmp : isAsciiStr (#[] : OdinString) := isAscii_of_list_all (by decide)
  have hka : keyAscii keyDupA := ⟨hEmp, hEmp⟩
  have hkb : keyAscii keyDupB := ⟨hEmp, hEmp⟩
  have hkl : keyAscii keyLower := ⟨hEmp, hEmp⟩
  have hku : keyAscii keyUpper := ⟨hEmp, hEmp⟩
  rw [key_eq_exact keyDupA keyDupB hka hkb (by decide) (by decide),
      key_eq_exact keyDupB keyDupA hkb hka (by decide) (by decide),
      key_eq_exact keyLower keyUpper hkl hku (by decide) (by decide)]
  refine ⟨by decide, by decide, by decide⟩

/-- Exact first-match index specification of `migrate.odin:find_key` on ASCII keys. -/
theorem find_key_exact (keys : OdinSlice Key) (target : Key)
    (hmax : (keys.size : Int) ≤ i64MaxInt)
    (ht : keyAscii target) (htsz : (target.cols.size : Int) ≤ i64MaxInt)
    (hkeys : ∀ j (hj : j < keys.size), keyAscii (keys[j]'hj) ∧ ((keys[j]'hj).cols.size : Int) ≤ i64MaxInt) :
    find_key keys target = Result.ok (expectedFindKey keys target) ∧
    (expectedFindKey keys target = (-1 : I64) ↔
      ∀ j (hj : j < keys.size), expectedKeyEq (keys[j]'hj) target = false) ∧
    (∀ k (hk : k < keys.size),
      expectedFindKey keys target = Int64.ofInt (k : Int) ↔
        expectedKeyEq (keys[k]'hk) target = true ∧
        ∀ j (hj : j < keys.size), j < k → expectedKeyEq (keys[j]'hj) target = false) := by
  have hexact : find_key keys target = Result.ok (expectedFindKey keys target) := by
    unfold find_key sliceLoop expectedFindKey firstMatchIdx
    have hnot : ¬((keys.size : Int) > i64MaxInt) := by omega
    simp only [hnot, ↓reduceIte]
    exact sliceLoopAux_firstMatch keys (fun k => key_eq k target)
      (fun k => expectedKeyEq k target)
      (fun j hj => key_eq_exact (keys[j]'hj) target (hkeys j hj).1 ht (hkeys j hj).2 htsz) 0
  have ⟨hnone, hsome⟩ := firstMatchIdxAux_spec (fun k : Key => expectedKeyEq k target) keys hmax 0
  refine ⟨hexact, ?_, ?_⟩
  · unfold expectedFindKey firstMatchIdx
    rw [hnone]
    exact ⟨fun h j hj => h j hj (Nat.zero_le _), fun h j hj _ => h j hj⟩
  · intro k hk
    unfold expectedFindKey firstMatchIdx
    rw [hsome k hk (Nat.zero_le _)]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj hjk => h2 j hj (Nat.zero_le _) hjk⟩,
           fun ⟨h1, h2⟩ => ⟨h1, fun j hj _ hjk => h2 j hj hjk⟩⟩

/-! ## Audited Theorems: `index_eq` & `find_index` -/

private theorem sliceLoopAux_index_cols (acols bcols : Array OdinString)
    (hsz : acols.size = bcols.size) (hmax : (acols.size : Int) ≤ i64MaxInt)
    (ha : ∀ j (hj : j < acols.size), isAsciiStr (acols[j]'hj))
    (hb : ∀ j (hj : j < bcols.size), isAsciiStr (bcols[j]'hj))
    (idx : Nat) :
    sliceLoopAux acols idx ()
      (fun (c : OdinString) (i : I64) (__bst_22 : Unit) => do
        if (!((← odinStringEqualFold c (← sliceGet bcols i)))) then do
          return (LoopStep.ret false : LoopStep Unit Bool)
        return (LoopStep.cont () : LoopStep Unit Bool)) =
      if colsEqualFoldList (acols.toList.drop idx) (bcols.toList.drop idx) then
        Result.ok (LoopOut.done ())
      else
        Result.ok (LoopOut.ret false) := by
  unfold sliceLoopAux
  by_cases hlt : idx < acols.size
  · have hltb : idx < bcols.size := by omega
    have hbmax : (bcols.size : Int) ≤ i64MaxInt := by omega
    have hget : sliceGet bcols (Int64.ofInt (idx : Int)) = Result.ok (bcols[idx]'hltb) :=
      sliceGet_of_nat hltb hbmax
    have hfold := odinStringEqualFold_ascii (ha idx hlt) (hb idx hltb)
    have hda : acols.toList.drop idx = acols[idx]'hlt :: acols.toList.drop (idx + 1) := by
      have hi' : idx < acols.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hi']; rfl
    have hdb : bcols.toList.drop idx = bcols[idx]'hltb :: bcols.toList.drop (idx + 1) := by
      have hi' : idx < bcols.toList.length := by simpa using hltb
      rw [List.drop_eq_getElem_cons hi']; rfl
    rw [hda, hdb]
    unfold colsEqualFoldList
    simp only [hlt, ↓reduceDIte, hget, result_bind_ok, hfold]
    cases asciiEqualFold (acols[idx]'hlt) (bcols[idx]'hltb)
    · simp [result_pure, result_bind_ok]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok, Bool.true_and]
      exact sliceLoopAux_index_cols acols bcols hsz hmax ha hb (idx + 1)
  · have hda : acols.toList.drop idx = [] := by
      apply List.drop_eq_nil_of_le
      have : acols.toList.length = acols.size := Array.length_toList
      omega
    have hdb : bcols.toList.drop idx = [] := by
      apply List.drop_eq_nil_of_le
      have : bcols.toList.length = bcols.size := Array.length_toList
      omega
    rw [hda, hdb]
    simp only [hlt, ↓reduceDIte, colsEqualFoldList, ↓reduceIte]
termination_by acols.size - idx

private theorem colsEqualFoldList_refl (xs : List OdinString) :
    colsEqualFoldList xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [colsEqualFoldList, asciiEqualFold_refl, ih]

private theorem colsEqualFoldList_symm (xs ys : List OdinString) :
    colsEqualFoldList xs ys = colsEqualFoldList ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs' ih =>
    cases ys with
    | nil => rfl
    | cons y ys' =>
      simp [colsEqualFoldList, asciiEqualFold_symm x y, ih ys']

/-- Exact specification of `schema.odin:index_eq` on ASCII names and columns. -/
theorem index_eq_exact (a b : Index)
    (ha : indexAscii a) (hb : indexAscii b)
    (hasz : (a.cols.size : Int) ≤ i64MaxInt) (hbsz : (b.cols.size : Int) ≤ i64MaxInt) :
    index_eq a b = Result.ok (expectedIndexEq a b) := by
  unfold index_eq expectedIndexEq
  by_cases huw : a.unique = b.unique ∧ a.where_sql = b.where_sql
  · have h1 : (a.unique != b.unique) = false := by simp [bne, huw.1]
    have h2 : (a.where_sql != b.where_sql) = false := by simp [bne, huw.2]
    have h1' : (a.unique == b.unique) = true := beq_iff_eq.mpr huw.1
    have h2' : (a.where_sql == b.where_sql) = true := beq_iff_eq.mpr huw.2
    simp only [h1, h2, h1', h2', Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      sliceLen_of_size_le hasz, sliceLen_of_size_le hbsz, result_bind_ok, result_pure, Bool.true_and]
    by_cases hsz : a.cols.size = b.cols.size
    · have hsz1 : (Int64.ofInt (a.cols.size : Int) != Int64.ofInt (b.cols.size : Int)) = false := by
        rw [hsz]; simp [bne]
      have hsz2 : (a.cols.size == b.cols.size) = true := beq_iff_eq.mpr hsz
      simp only [hsz1, hsz2, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      by_cases hnm : a.name ≠ (#[] : OdinString) ∧ b.name ≠ (#[] : OdinString)
      · have hna1 : (a.name != (#[] : OdinString)) = true := by simp [bne, beq_false_of_ne hnm.1]
        have hnb1 : (b.name != (#[] : OdinString)) = true := by simp [bne, beq_false_of_ne hnm.2]
        have hna2 : (a.name == (#[] : OdinString)) = false := beq_false_of_ne hnm.1
        have hnb2 : (b.name == (#[] : OdinString)) = false := beq_false_of_ne hnm.2
        simp only [hna1, hnb1, hna2, hnb2, Bool.and_self, ↓reduceIte, Bool.false_or,
          odinStringEqualFold_ascii ha.1 hb.1, result_bind_ok]
        cases asciiEqualFold a.name b.name
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          unfold sliceLoop
          have hnot : ¬((a.cols.size : Int) > i64MaxInt) := by omega
          simp only [hnot, ↓reduceIte]
          have hloop := sliceLoopAux_index_cols a.cols b.cols hsz hasz ha.2 hb.2 0
          simp only [List.drop_zero, result_pure] at hloop
          rw [hloop]
          cases colsEqualFoldList a.cols.toList b.cols.toList <;> rfl
      · have hcond1 : ((a.name != (#[] : OdinString)) && (b.name != (#[] : OdinString))) = false := by
          by_cases ha0 : a.name = (#[] : OdinString)
          · simp [bne, ha0]
          · have hb0 : b.name = (#[] : OdinString) := Classical.byContradiction (fun h => hnm ⟨ha0, h⟩)
            simp [bne, hb0]
        have hcond2 : ((a.name == (#[] : OdinString)) || (b.name == (#[] : OdinString))) = true := by
          by_cases ha0 : a.name = (#[] : OdinString)
          · simp [ha0]
          · have hb0 : b.name = (#[] : OdinString) := Classical.byContradiction (fun h => hnm ⟨ha0, h⟩)
            simp [hb0]
        simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte, result_bind_ok,
          Bool.true_or, Bool.true_and]
        unfold sliceLoop
        have hnot : ¬((a.cols.size : Int) > i64MaxInt) := by omega
        simp only [hnot, ↓reduceIte]
        have hloop := sliceLoopAux_index_cols a.cols b.cols hsz hasz ha.2 hb.2 0
        simp only [List.drop_zero, result_pure] at hloop
        rw [hloop]
        cases colsEqualFoldList a.cols.toList b.cols.toList <;> rfl
    · have hne : Int64.ofInt (a.cols.size : Int) ≠ Int64.ofInt (b.cols.size : Int) := by
        intro heq
        have hti := congrArg Int64.toInt heq
        have h1 := int64_toInt_ofInt_nat hasz
        have h2 := int64_toInt_ofInt_nat hbsz
        omega
      have hsz1 : (Int64.ofInt (a.cols.size : Int) != Int64.ofInt (b.cols.size : Int)) = true := by
        simp [bne, beq_false_of_ne hne]
      have hsz2 : (a.cols.size == b.cols.size) = false := beq_false_of_ne hsz
      simp [hsz1, hsz2]
  · have hor : ((a.unique != b.unique) || (a.where_sql != b.where_sql)) = true := by
      by_cases h1 : a.unique = b.unique
      · have h2 : a.where_sql ≠ b.where_sql := fun hw => huw ⟨h1, hw⟩
        simp [bne, beq_false_of_ne h2]
      · simp [bne, beq_false_of_ne h1]
    simp only [hor, ↓reduceIte, result_bind_ok, result_pure]
    by_cases h1 : a.unique = b.unique
    · have h2 : a.where_sql ≠ b.where_sql := fun hw => huw ⟨h1, hw⟩
      simp [beq_false_of_ne h2]
    · simp [beq_false_of_ne h1]

/-- Reflexivity and symmetry of `index_eq` on ASCII indexes. -/
theorem index_eq_refl_symm (a b : Index)
    (ha : indexAscii a) (hb : indexAscii b)
    (hasz : (a.cols.size : Int) ≤ i64MaxInt) (hbsz : (b.cols.size : Int) ≤ i64MaxInt) :
    index_eq a a = Result.ok true ∧ index_eq a b = index_eq b a := by
  constructor
  · rw [index_eq_exact a a ha ha hasz hasz]
    unfold expectedIndexEq
    simp [asciiEqualFold_refl, colsEqualFoldList_refl]
  · rw [index_eq_exact a b ha hb hasz hbsz, index_eq_exact b a hb ha hbsz hasz]
    unfold expectedIndexEq
    have hu : (a.unique == b.unique) = (b.unique == a.unique) := by
      cases a.unique <;> cases b.unique <;> rfl
    have hw : (a.where_sql == b.where_sql) = (b.where_sql == a.where_sql) := by
      by_cases h : a.where_sql = b.where_sql
      · rw [h]
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    have hs : (a.cols.size == b.cols.size) = (b.cols.size == a.cols.size) := by
      by_cases h : a.cols.size = b.cols.size
      · rw [h]
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    have hnm : (a.name == (#[] : OdinString) || b.name == (#[] : OdinString) || asciiEqualFold a.name b.name) =
        (b.name == (#[] : OdinString) || a.name == (#[] : OdinString) || asciiEqualFold b.name a.name) := by
      rw [asciiEqualFold_symm a.name b.name, Bool.or_comm (a.name == (#[] : OdinString))]
    rw [hu, hw, hs, hnm, colsEqualFoldList_symm]

/-- REAL BUG (`schema.odin:129`): `index_eq` is NOT transitive!
    Because an empty index name (`""`) acts as a wildcard, `idxNamedA` (`"idx_a"`) equals
    `idxUnnamed` (`""`) and `idxUnnamed` equals `idxNamedC` (`"idx_c"`), yet
    `index_eq idxNamedA idxNamedC = false`! -/
theorem index_eq_non_transitive_bug :
    index_eq idxNamedA idxUnnamed = Result.ok true ∧
    index_eq idxUnnamed idxNamedC = Result.ok true ∧
    index_eq idxNamedA idxNamedC = Result.ok false := by
  have hId  : isAsciiStr strId   := isAscii_of_list_all (by decide)
  have hA   : isAsciiStr strIdxA := isAscii_of_list_all (by decide)
  have hC   : isAsciiStr strIdxC := isAscii_of_list_all (by decide)
  have hEmp : isAsciiStr (#[] : OdinString) := isAscii_of_list_all (by decide)
  have hia : indexAscii idxNamedA := ⟨hA, fun j hj => by cases j with | zero => exact hId | succ _ => simp [idxNamedA] at hj⟩
  have hiu : indexAscii idxUnnamed := ⟨hEmp, fun j hj => by cases j with | zero => exact hId | succ _ => simp [idxUnnamed] at hj⟩
  have hic : indexAscii idxNamedC := ⟨hC, fun j hj => by cases j with | zero => exact hId | succ _ => simp [idxNamedC] at hj⟩
  rw [index_eq_exact idxNamedA idxUnnamed hia hiu (by decide) (by decide),
      index_eq_exact idxUnnamed idxNamedC hiu hic (by decide) (by decide),
      index_eq_exact idxNamedA idxNamedC hia hic (by decide) (by decide)]
  refine ⟨by decide, by decide, by decide⟩

/-- Exact first-match index specification of `migrate.odin:find_index` on ASCII indexes. -/
theorem find_index_exact (indexes : OdinSlice Index) (target : Index)
    (hmax : (indexes.size : Int) ≤ i64MaxInt)
    (ht : indexAscii target) (htsz : (target.cols.size : Int) ≤ i64MaxInt)
    (hidxs : ∀ j (hj : j < indexes.size), indexAscii (indexes[j]'hj) ∧ ((indexes[j]'hj).cols.size : Int) ≤ i64MaxInt) :
    find_index indexes target = Result.ok (expectedFindIndex indexes target) ∧
    (expectedFindIndex indexes target = (-1 : I64) ↔
      ∀ j (hj : j < indexes.size), expectedIndexEq (indexes[j]'hj) target = false) ∧
    (∀ k (hk : k < indexes.size),
      expectedFindIndex indexes target = Int64.ofInt (k : Int) ↔
        expectedIndexEq (indexes[k]'hk) target = true ∧
        ∀ j (hj : j < indexes.size), j < k → expectedIndexEq (indexes[j]'hj) target = false) := by
  have hexact : find_index indexes target = Result.ok (expectedFindIndex indexes target) := by
    unfold find_index sliceLoop expectedFindIndex firstMatchIdx
    have hnot : ¬((indexes.size : Int) > i64MaxInt) := by omega
    simp only [hnot, ↓reduceIte]
    exact sliceLoopAux_firstMatch indexes (fun idx => index_eq idx target)
      (fun idx => expectedIndexEq idx target)
      (fun j hj => index_eq_exact (indexes[j]'hj) target (hidxs j hj).1 ht (hidxs j hj).2 htsz) 0
  have ⟨hnone, hsome⟩ := firstMatchIdxAux_spec (fun idx : Index => expectedIndexEq idx target) indexes hmax 0
  refine ⟨hexact, ?_, ?_⟩
  · unfold expectedFindIndex firstMatchIdx
    rw [hnone]
    exact ⟨fun h j hj => h j hj (Nat.zero_le _), fun h j hj _ => h j hj⟩
  · intro k hk
    unfold expectedFindIndex firstMatchIdx
    rw [hsome k hk (Nat.zero_le _)]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj hjk => h2 j hj (Nat.zero_le _) hjk⟩,
           fun ⟨h1, h2⟩ => ⟨h1, fun j hj _ hjk => h2 j hj hjk⟩⟩

end TinyQueryVerified.Stage21MigrateProof
