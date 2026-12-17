import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage24TqBuilderCaptured
import TinyQueryVerified.Stage24TqBuilderSpec

namespace TinyQueryVerified.Stage24TqBuilderProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage24TqBuilderCaptured
open TinyQueryVerified.Stage24TqBuilderSpec

/-! ## Shared `odinStringConcatenate` helpers -/

private theorem concat2_ok (a b : OdinString)
    (hsz : ((a.size + b.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b] = .ok (a ++ b) := by
  have hs : (#[a, b] : Array OdinString).size = 2 := rfl
  have hloop : odinStringJoinLoop #[a, b] #[] 1 a = a ++ b := by
    rw [odinStringJoinLoop]
    have h1 : (1 : Nat) < (#[a, b] : Array OdinString).size := by rw [hs]; decide
    simp only [h1, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h2 : ¬ ((2 : Nat) < (#[a, b] : Array OdinString).size) := by rw [hs]; decide
    simp only [h2, ↓reduceDIte]
    have hg1 : (#[a, b] : Array OdinString)[1]'h1 = b := rfl
    rw [hg1, Array.append_empty]
  unfold odinStringConcatenate odinStringJoin
  have hne : ¬ ((#[a, b] : Array OdinString).size = 0) := by rw [hs]; decide
  have h1 : ¬ ((#[a, b].size : Int) > i64MaxInt) := by rw [hs]; unfold i64MaxInt; omega
  have h2 : ¬ (((#[] : OdinString).size : Int) > i64MaxInt) := by unfold i64MaxInt; decide
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte]
  have hg0 : (#[a, b] : Array OdinString)[0]'(by rw [hs]; decide) = a := rfl
  rw [hg0, hloop]
  have hres : ¬ (((a ++ b).size : Int) > i64MaxInt) := by
    rw [Array.size_append]; omega
  simp only [hres, ↓reduceIte]

private theorem concat3_ok (a b c : OdinString)
    (hsz : ((a.size + b.size + c.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b, c] = .ok (a ++ b ++ c) := by
  have hs : (#[a, b, c] : Array OdinString).size = 3 := rfl
  have hloop : odinStringJoinLoop #[a, b, c] #[] 1 a = a ++ b ++ c := by
    rw [odinStringJoinLoop]
    have h1 : (1 : Nat) < (#[a, b, c] : Array OdinString).size := by rw [hs]; decide
    simp only [h1, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h2 : (2 : Nat) < (#[a, b, c] : Array OdinString).size := by rw [hs]; decide
    simp only [h2, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h3 : ¬ ((3 : Nat) < (#[a, b, c] : Array OdinString).size) := by rw [hs]; decide
    simp only [h3, ↓reduceDIte]
    have hg1 : (#[a, b, c] : Array OdinString)[1]'h1 = b := rfl
    have hg2 : (#[a, b, c] : Array OdinString)[2]'h2 = c := rfl
    rw [hg1, hg2, Array.append_empty, Array.append_empty]
  unfold odinStringConcatenate odinStringJoin
  have hne : ¬ ((#[a, b, c] : Array OdinString).size = 0) := by rw [hs]; decide
  have h1 : ¬ ((#[a, b, c].size : Int) > i64MaxInt) := by rw [hs]; unfold i64MaxInt; omega
  have h2 : ¬ (((#[] : OdinString).size : Int) > i64MaxInt) := by unfold i64MaxInt; decide
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte]
  have hg0 : (#[a, b, c] : Array OdinString)[0]'(by rw [hs]; decide) = a := rfl
  rw [hg0, hloop]
  have hres : ¬ (((a ++ b ++ c).size : Int) > i64MaxInt) := by
    rw [Array.size_append, Array.size_append]; omega
  simp only [hres, ↓reduceIte]

private theorem concat4_ok (a b c d : OdinString)
    (hsz : ((a.size + b.size + c.size + d.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b, c, d] = .ok (a ++ b ++ c ++ d) := by
  have hs : (#[a, b, c, d] : Array OdinString).size = 4 := rfl
  have hloop : odinStringJoinLoop #[a, b, c, d] #[] 1 a = a ++ b ++ c ++ d := by
    rw [odinStringJoinLoop]
    have h1 : (1 : Nat) < (#[a, b, c, d] : Array OdinString).size := by rw [hs]; decide
    simp only [h1, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h2 : (2 : Nat) < (#[a, b, c, d] : Array OdinString).size := by rw [hs]; decide
    simp only [h2, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h3 : (3 : Nat) < (#[a, b, c, d] : Array OdinString).size := by rw [hs]; decide
    simp only [h3, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h4 : ¬ ((4 : Nat) < (#[a, b, c, d] : Array OdinString).size) := by rw [hs]; decide
    simp only [h4, ↓reduceDIte]
    have hg1 : (#[a, b, c, d] : Array OdinString)[1]'h1 = b := rfl
    have hg2 : (#[a, b, c, d] : Array OdinString)[2]'h2 = c := rfl
    have hg3 : (#[a, b, c, d] : Array OdinString)[3]'h3 = d := rfl
    rw [hg1, hg2, hg3, Array.append_empty, Array.append_empty, Array.append_empty]
  unfold odinStringConcatenate odinStringJoin
  have hne : ¬ ((#[a, b, c, d] : Array OdinString).size = 0) := by rw [hs]; decide
  have h1 : ¬ ((#[a, b, c, d].size : Int) > i64MaxInt) := by rw [hs]; unfold i64MaxInt; omega
  have h2 : ¬ (((#[] : OdinString).size : Int) > i64MaxInt) := by unfold i64MaxInt; decide
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte]
  have hg0 : (#[a, b, c, d] : Array OdinString)[0]'(by rw [hs]; decide) = a := rfl
  rw [hg0, hloop]
  have hres : ¬ (((a ++ b ++ c ++ d).size : Int) > i64MaxInt) := by
    rw [Array.size_append, Array.size_append, Array.size_append]; omega
  simp only [hres, ↓reduceIte]

/-! ## 1. Constructors (`table`, `ref`, `column`) -/

theorem constructors_exact (tname alias cname : OdinString) (cols : OdinSlice Column) :
    table tname cols = .ok { name := tname, columns := cols } ∧
    (∀ t : Table, ref t alias = .ok { table := t, alias := alias }) ∧
    (∀ r : Ref, column r cname = .ok { ref := r, name := cname }) ∧
    (do let t ← table tname cols; let r ← ref t alias; column r cname) =
      .ok { ref := { table := { name := tname, columns := cols }, alias := alias }, name := cname } := by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  simp [table, ref, column, result_bind_ok, result_pure_eq]

/-! ## 2. `ref_alias` & `ref_name` exactness and invariants -/

theorem ref_alias_and_ref_name_exact (r : Ref)
    (hsz : ((r.table.name.size + 4 + r.alias.size : Nat) : Int) ≤ i64MaxInt) :
    ref_alias r = .ok (refAliasSpec r) ∧
    ref_name r = .ok (refNameSpec r) ∧
    (r.alias = #[] → ref_alias r = .ok r.table.name ∧ ref_name r = .ok r.table.name) ∧
    (r.alias ≠ #[] → ref_alias r = .ok r.alias ∧ ref_name r = .ok (r.table.name ++ sAs ++ r.alias)) := by
  have hAlias : ref_alias r = .ok (refAliasSpec r) := rfl
  have hName : ref_name r = .ok (refNameSpec r) := by
    unfold ref_name refNameSpec
    by_cases he : r.alias = #[]
    · simp [he, result_pure_eq]
    · have hbeq : (r.alias == #[]) = false := beq_false_of_ne he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact concat3_ok r.table.name sAs r.alias (by simpa [sAs] using hsz)
  refine ⟨hAlias, hName, ?_, ?_⟩
  · intro he
    rw [hAlias, hName]
    simp [refAliasSpec, refNameSpec, he]
  · intro hne
    rw [hAlias, hName]
    have hbeq : (r.alias == #[]) = false := beq_false_of_ne hne
    have hbne : (r.alias != #[]) = true := by simp [bne, hbeq]
    simp [refAliasSpec, refNameSpec, hbeq, hbne]

/-! ## 3. `qualified` & `order` exactness and invariants -/

theorem qualified_and_order_exact (c : Column_Ref) (descending : OdinBool)
    (hsz : (((refAliasSpec c.ref).size + 1 + c.name.size + 5 : Nat) : Int) ≤ i64MaxInt) :
    qualified c = .ok (qualifiedSpec c) ∧
    order c descending = .ok (orderSpec c descending) ∧
    order c false = qualified c ∧
    order c true = .ok (qualifiedSpec c ++ sDesc) := by
  have hQual : qualified c = .ok (qualifiedSpec c) := by
    unfold qualified qualifiedSpec
    have hRA : ref_alias c.ref = .ok (refAliasSpec c.ref) := rfl
    rw [hRA, result_bind_ok]
    exact concat3_ok (refAliasSpec c.ref) sDot c.name (by simp [sDot]; omega)
  have hOrd : order c descending = .ok (orderSpec c descending) := by
    unfold order orderSpec
    cases descending
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hQual
    · simp only [↓reduceIte]
      rw [hQual, result_bind_ok]
      have hqsz : (qualifiedSpec c).size = (refAliasSpec c.ref).size + 1 + c.name.size := by
        simp [qualifiedSpec, sDot, Array.size_append]
      exact concat2_ok (qualifiedSpec c) sDesc (by simp [sDesc, hqsz]; omega)
  have hOrdFalse : order c false = qualified c := by
    unfold order
    simp
  have hOrdTrue : order c true = .ok (qualifiedSpec c ++ sDesc) := by
    unfold order
    simp only [↓reduceIte]
    rw [hQual, result_bind_ok]
    have hqsz : (qualifiedSpec c).size = (refAliasSpec c.ref).size + 1 + c.name.size := by
      simp [qualifiedSpec, sDot, Array.size_append]
    exact concat2_ok (qualifiedSpec c) sDesc (by simp [sDesc, hqsz]; omega)
  exact ⟨hQual, hOrd, hOrdFalse, hOrdTrue⟩

/-! ## 4. `has_column` exactness, iff soundness/completeness, & metadata independence -/

private theorem hasColumnAux_loop (cols : OdinSlice Column) (name : OdinString) :
    ∀ rem i, cols.size - i = rem →
      sliceLoopAux cols i () (fun (c : Column) (_ : I64) (_ : Unit) =>
        if (c.name == name) = true then pure (LoopStep.ret true) else pure (LoopStep.cont ())) =
      .ok (if hasColumnAux cols name i rem then LoopOut.ret true else LoopOut.done ()) := by
  intro rem
  induction rem with
  | zero =>
    intro i h
    have hge : ¬ (i < cols.size) := by omega
    rw [sliceLoopAux]
    simp [hge, hasColumnAux]
  | succ k ih =>
    intro i h
    have hlt : i < cols.size := by omega
    rw [sliceLoopAux, hasColumnAux]
    simp only [hlt, ↓reduceDIte]
    by_cases hm : (cols[i]'hlt).name == name
    · simp [hm, result_pure_eq, result_bind_ok]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
      exact ih (i + 1) (by omega)

private theorem hasColumnAux_iff (cols : OdinSlice Column) (name : OdinString) :
    ∀ rem i, cols.size - i = rem →
      (hasColumnAux cols name i rem = true ↔
        ∃ j, ∃ (hj : j < cols.size), i ≤ j ∧ (cols[j]'hj).name = name) := by
  intro rem
  induction rem with
  | zero =>
    intro i h
    have hge : ¬ (i < cols.size) := by omega
    simp only [hasColumnAux, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj, hij, _⟩; omega
  | succ k ih =>
    intro i h
    have hlt : i < cols.size := by omega
    rw [hasColumnAux]
    simp only [hlt, ↓reduceDIte]
    by_cases hm : (cols[i]'hlt).name == name
    · simp only [hm, ↓reduceIte, true_iff]
      exact ⟨i, hlt, Nat.le_refl _, eq_of_beq hm⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · rintro ⟨j, hj, hij, hnm⟩
        exact ⟨j, hj, by omega, hnm⟩
      · rintro ⟨j, hj, hij, hnm⟩
        have hne : j ≠ i := by
          intro heq
          subst heq
          exact hm (beq_iff_eq.mpr hnm)
        exact ⟨j, hj, by omega, hnm⟩

theorem has_column_exact_and_soundness (t : Table) (name : OdinString)
    (hsz : (t.columns.size : Int) ≤ i64MaxInt) :
    has_column t name = .ok (hasColumnSpec t name) ∧
    (has_column t name = .ok true ↔
      ∃ j, ∃ (hj : j < t.columns.size), (t.columns[j]'hj).name = name) ∧
    (t.columns = #[] → has_column t name = .ok false) := by
  have hExact : has_column t name = .ok (hasColumnSpec t name) := by
    unfold has_column hasColumnSpec sliceLoop
    have hgt : ¬ ((t.columns.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte]
    have hl := hasColumnAux_loop t.columns name t.columns.size 0 (by omega)
    simp only [result_pure_eq] at hl ⊢
    rw [hl, result_bind_ok]
    cases hasColumnAux t.columns name 0 t.columns.size <;> rfl
  refine ⟨hExact, ?_, ?_⟩
  · rw [hExact]
    constructor
    · intro hok
      have ht : hasColumnSpec t name = true := Result.ok.inj hok
      obtain ⟨j, hj, _, hnm⟩ := (hasColumnAux_iff t.columns name t.columns.size 0 (by omega)).mp ht
      exact ⟨j, hj, hnm⟩
    · rintro ⟨j, hj, hnm⟩
      have ht : hasColumnSpec t name = true :=
        (hasColumnAux_iff t.columns name t.columns.size 0 (by omega)).mpr ⟨j, hj, Nat.zero_le _, hnm⟩
      rw [ht]
  · intro hemp
    rw [hExact]
    simp [hasColumnSpec, hasColumnAux, hemp]

theorem has_column_metadata_independent (t1 t2 : Table) (name : OdinString)
    (hsz1 : (t1.columns.size : Int) ≤ i64MaxInt)
    (hsz2 : (t2.columns.size : Int) ≤ i64MaxInt)
    (hmap : t1.columns.map Column.name = t2.columns.map Column.name) :
    has_column t1 name = has_column t2 name := by
  rw [(has_column_exact_and_soundness t1 name hsz1).1,
      (has_column_exact_and_soundness t2 name hsz2).1]
  have hiff : hasColumnSpec t1 name = true ↔ hasColumnSpec t2 name = true := by
    unfold hasColumnSpec
    rw [hasColumnAux_iff t1.columns name t1.columns.size 0 (by omega),
        hasColumnAux_iff t2.columns name t2.columns.size 0 (by omega)]
    have hsize : t1.columns.size = t2.columns.size := by
      have := congrArg Array.size hmap
      simpa using this
    constructor <;> rintro ⟨j, hj, _, hnm⟩
    · refine ⟨j, by omega, Nat.zero_le _, ?_⟩
      have hget := congrArg (fun a => a[j]?) hmap
      simp only [Array.getElem?_map, Array.getElem?_eq_getElem hj,
        Array.getElem?_eq_getElem (by omega : j < t2.columns.size),
        Option.map_some, Option.some.injEq] at hget
      exact hget.symm.trans hnm
    · refine ⟨j, by omega, Nat.zero_le _, ?_⟩
      have hget := congrArg (fun a => a[j]?) hmap
      simp only [Array.getElem?_map, Array.getElem?_eq_getElem (by omega : j < t1.columns.size),
        Array.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hget
      exact hget.trans hnm
  cases h1 : hasColumnSpec t1 name <;> cases h2 : hasColumnSpec t2 name
  · rfl
  · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
  · exact absurd (hiff.mp h1) (by rw [h2]; decide)
  · rfl

/-! ## 5. `validate` exactness, soundness/completeness iff, & alias independence -/

private theorem validate_loop_aux (cols : OdinSlice Column_Ref)
    (hcols : ∀ j (hj : j < cols.size), ((cols[j]'hj).ref.table.columns.size : Int) ≤ i64MaxInt)
    (herr : ∀ j (hj : j < cols.size),
      ((4 + (cols[j]'hj).ref.table.name.size + 15 + (cols[j]'hj).name.size : Nat) : Int) ≤ i64MaxInt) :
    ∀ rem i, cols.size - i = rem →
      sliceLoopAux cols i () (fun (c : Column_Ref) (_ : I64) (_ : Unit) => do
        if !(← has_column c.ref.table c.name) then
          return LoopStep.ret (← odinStringConcatenate #[sTqPrefix, c.ref.table.name, sHasNoCol, c.name])
        return LoopStep.cont ()) =
      .ok (match firstInvalidColAux cols i rem with
        | none => LoopOut.done ()
        | some c => LoopOut.ret (sTqPrefix ++ c.ref.table.name ++ sHasNoCol ++ c.name)) := by
  intro rem
  induction rem with
  | zero =>
    intro i h
    have hge : ¬ (i < cols.size) := by omega
    rw [sliceLoopAux]
    simp [hge, firstInvalidColAux]
  | succ k ih =>
    intro i h
    have hlt : i < cols.size := by omega
    rw [sliceLoopAux, firstInvalidColAux]
    simp only [hlt, ↓reduceDIte]
    have hhc := (has_column_exact_and_soundness (cols[i]'hlt).ref.table (cols[i]'hlt).name (hcols i hlt)).1
    rw [hhc, result_bind_ok]
    cases hb : hasColumnSpec (cols[i]'hlt).ref.table (cols[i]'hlt).name
    · simp only [Bool.not_false, ↓reduceIte]
      have hcat := concat4_ok sTqPrefix (cols[i]'hlt).ref.table.name sHasNoCol (cols[i]'hlt).name
        (by simpa [sTqPrefix, sHasNoCol] using herr i hlt)
      rw [hcat, result_bind_ok, result_pure_eq, result_bind_ok]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
      exact ih (i + 1) (by omega)

private theorem firstInvalidColAux_none_iff (cols : OdinSlice Column_Ref) :
    ∀ rem i, cols.size - i = rem →
      (firstInvalidColAux cols i rem = none ↔
        ∀ j (hj : j < cols.size), i ≤ j → hasColumnSpec (cols[j]'hj).ref.table (cols[j]'hj).name = true) := by
  intro rem
  induction rem with
  | zero =>
    intro i h
    have hge : ¬ (i < cols.size) := by omega
    simp only [firstInvalidColAux, true_iff]
    intro j hj hij; omega
  | succ k ih =>
    intro i h
    have hlt : i < cols.size := by omega
    rw [firstInvalidColAux]
    simp only [hlt, ↓reduceDIte]
    cases hb : hasColumnSpec (cols[i]'hlt).ref.table (cols[i]'hlt).name
    · simp only [Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      have := hall i hlt (Nat.le_refl _)
      rw [hb] at this; exact Bool.false_ne_true this
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · intro hall j hj hij
        by_cases heq : j = i
        · subst heq; exact hb
        · exact hall j hj (by omega)
      · intro hall j hj hij
        exact hall j hj (by omega)

theorem validate_exact_and_iff (cols : OdinSlice Column_Ref)
    (hsz : (cols.size : Int) ≤ i64MaxInt)
    (hcols : ∀ j (hj : j < cols.size), ((cols[j]'hj).ref.table.columns.size : Int) ≤ i64MaxInt)
    (herr : ∀ j (hj : j < cols.size),
      ((4 + (cols[j]'hj).ref.table.name.size + 15 + (cols[j]'hj).name.size : Nat) : Int) ≤ i64MaxInt) :
    validate cols = .ok (validateSpec cols) ∧
    (validate cols = .ok #[] ↔
      ∀ j (hj : j < cols.size),
        hasColumnSpec (cols[j]'hj).ref.table (cols[j]'hj).name = true) ∧
    (∀ c, firstInvalidCol cols = some c →
      validate cols = .ok (sTqPrefix ++ c.ref.table.name ++ sHasNoCol ++ c.name) ∧
      (sTqPrefix ++ c.ref.table.name ++ sHasNoCol ++ c.name) ≠ #[]) := by
  have hExact : validate cols = .ok (validateSpec cols) := by
    unfold validate validateSpec firstInvalidCol sliceLoop
    have hgt : ¬ ((cols.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte]
    have hl := validate_loop_aux cols hcols herr cols.size 0 (by omega)
    change (do
      match ← sliceLoopAux cols 0 () (fun (c : Column_Ref) (_ : I64) (_ : Unit) => do
        if !(← has_column c.ref.table c.name) then
          return LoopStep.ret (← odinStringConcatenate #[sTqPrefix, c.ref.table.name, sHasNoCol, c.name])
        return LoopStep.cont ()) with
      | .ret __lret_9 => return __lret_9
      | .done _ => pure ()
      return #[]) = _
    rw [hl, result_bind_ok]
    cases firstInvalidColAux cols 0 cols.size <;> rfl
  refine ⟨hExact, ?_, ?_⟩
  · rw [hExact]
    constructor
    · intro hok
      have hspec : validateSpec cols = #[] := Result.ok.inj hok
      unfold validateSpec at hspec
      cases hfi : firstInvalidCol cols with
      | none =>
        intro j hj
        exact (firstInvalidColAux_none_iff cols cols.size 0 (by omega)).mp hfi j hj (Nat.zero_le _)
      | some c =>
        rw [hfi] at hspec
        have hlen := congrArg Array.size hspec
        simp [sTqPrefix, sHasNoCol, Array.size_append] at hlen
    · intro hall
      have hnone : firstInvalidCol cols = none :=
        (firstInvalidColAux_none_iff cols cols.size 0 (by omega)).mpr (fun j hj _ => hall j hj)
      simp [validateSpec, hnone]
  · intro c hc
    rw [hExact]
    refine ⟨by simp [validateSpec, hc], ?_⟩
    intro hemp
    have hlen := congrArg Array.size hemp
    simp [sTqPrefix, sHasNoCol, Array.size_append] at hlen

theorem validate_empty_and_alias_independent (cols : OdinSlice Column_Ref) (newAlias : OdinString)
    (hsz : (cols.size : Int) ≤ i64MaxInt)
    (hcols : ∀ j (hj : j < cols.size), ((cols[j]'hj).ref.table.columns.size : Int) ≤ i64MaxInt)
    (herr : ∀ j (hj : j < cols.size),
      ((4 + (cols[j]'hj).ref.table.name.size + 15 + (cols[j]'hj).name.size : Nat) : Int) ≤ i64MaxInt) :
    validate #[] = .ok #[] ∧
    validate (cols.map (fun c => { c with ref := { c.ref with alias := newAlias } })) = validate cols := by
  refine ⟨?_, ?_⟩
  · have h := (validate_exact_and_iff #[] (by change ((0 : Nat) : Int) ≤ i64MaxInt; decide)
      (fun j hj => by simp at hj) (fun j hj => by simp at hj)).1
    rw [h]; rfl
  · let cols' := cols.map (fun c => { c with ref := { c.ref with alias := newAlias } })
    have hsz' : (cols'.size : Int) ≤ i64MaxInt := by simpa [cols'] using hsz
    have hcols' : ∀ j (hj : j < cols'.size), ((cols'[j]'hj).ref.table.columns.size : Int) ≤ i64MaxInt := by
      intro j hj
      have hj0 : j < cols.size := by simpa [cols'] using hj
      simpa [cols', Array.getElem_map] using hcols j hj0
    have herr' : ∀ j (hj : j < cols'.size),
        ((4 + (cols'[j]'hj).ref.table.name.size + 15 + (cols'[j]'hj).name.size : Nat) : Int) ≤ i64MaxInt := by
      intro j hj
      have hj0 : j < cols.size := by simpa [cols'] using hj
      simpa [cols', Array.getElem_map] using herr j hj0
    rw [(validate_exact_and_iff cols' hsz' hcols' herr').1,
        (validate_exact_and_iff cols hsz hcols herr).1]
    have hfi : ∀ rem i, cols.size - i = rem →
        (firstInvalidColAux cols' i rem).map (fun c => (c.ref.table.name, c.name)) =
        (firstInvalidColAux cols i rem).map (fun c => (c.ref.table.name, c.name)) := by
      intro rem
      induction rem with
      | zero =>
        intro i _
        rfl
      | succ k ih =>
        intro i h
        have hlt : i < cols.size := by omega
        have hlt' : i < cols'.size := by simp [cols']; omega
        rw [firstInvalidColAux, firstInvalidColAux]
        simp only [hlt, hlt', ↓reduceDIte]
        have htbl : (cols'[i]'hlt').ref.table = (cols[i]'hlt).ref.table := by simp [cols']
        have hnm : (cols'[i]'hlt').name = (cols[i]'hlt).name := by simp [cols']
        rw [htbl, hnm]
        cases hasColumnSpec (cols[i]'hlt).ref.table (cols[i]'hlt).name
        · simp only [Bool.not_false, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq]
          exact ⟨by simp [cols'], by simp [cols']⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih (i + 1) (by omega)
    have hfi0 := hfi cols.size 0 (by omega)
    have hszeq : cols'.size = cols.size := by simp [cols']
    unfold validateSpec firstInvalidCol
    rw [hszeq]
    cases h1 : firstInvalidColAux cols' 0 cols.size <;> cases h2 : firstInvalidColAux cols 0 cols.size
    · rfl
    · rw [h1, h2] at hfi0; simp at hfi0
    · rw [h1, h2] at hfi0; simp at hfi0
    · rw [h1, h2] at hfi0
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfi0
      dsimp only
      rw [hfi0.1, hfi0.2]

/-! ## 6. Machine-checked real bugs in unmodified `tq.odin` -/

private theorem validate_singleton_eval (c : Column_Ref)
    (hcols : (c.ref.table.columns.size : Int) ≤ i64MaxInt)
    (herr : ((4 + c.ref.table.name.size + 15 + c.name.size : Nat) : Int) ≤ i64MaxInt) :
    validate #[c] = .ok (validateSpec #[c]) := by
  exact (validate_exact_and_iff #[c] (by change ((1 : Nat) : Int) ≤ i64MaxInt; decide)
    (fun j hj => by
      have h0 : j = 0 := by simp at hj; exact hj
      subst h0; exact hcols)
    (fun j hj => by
      have h0 : j = 0 := by simp at hj; exact hj
      subst h0; exact herr)).1

private theorem validate_pair_eval (c0 c1 : Column_Ref)
    (hc0 : (c0.ref.table.columns.size : Int) ≤ i64MaxInt)
    (hc1 : (c1.ref.table.columns.size : Int) ≤ i64MaxInt)
    (he0 : ((4 + c0.ref.table.name.size + 15 + c0.name.size : Nat) : Int) ≤ i64MaxInt)
    (he1 : ((4 + c1.ref.table.name.size + 15 + c1.name.size : Nat) : Int) ≤ i64MaxInt) :
    validate #[c0, c1] = .ok (validateSpec #[c0, c1]) := by
  exact (validate_exact_and_iff #[c0, c1] (by change ((2 : Nat) : Int) ≤ i64MaxInt; decide)
    (fun j hj => by
      have h01 : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases h01 with rfl | rfl
      · exact hc0
      · exact hc1)
    (fun j hj => by
      have h01 : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases h01 with rfl | rfl
      · exact he0
      · exact he1)).1

/-- Real bugs formally proved on unmodified `tinyquery/tq/tq.odin`:
1. Case-sensitive `has_column` & `validate`: column `"age"` rejects `"AGE"`.
2. Empty table & empty column name pass `has_column`/`validate`, emitting invalid SQL `"."` and `". DESC"`.
3. Empty table name with valid column `"id"` passes `validate`, emitting invalid SQL `".id"`.
4. Whitespace-only alias `"   "` overrides table name, passes `validate`, and emits `"users AS    "` / `"   .age"`.
5. Duplicate columns in schema & duplicate selections both pass `validate` silently.
6. Unquoted delimiter collisions (`ref_name` `"a AS b"`, `qualified` `"a.b.c"`, `order` `"u.age DESC"`).
7. Unvalidated raw SQL injection in `alias` passes `validate = ""` and flows verbatim into `qualified`. -/
theorem tq_builder_real_bugs :
    -- Bug 1: case-sensitive schema lookup rejects "AGE" when column is "age"
    has_column usersTable wAge = .ok true ∧
    has_column usersTable wAgeUpper = .ok false ∧
    validate #[{ ref := { table := usersTable, alias := wU }, name := wAgeUpper }] = .ok wErrUsersNoAgeUpper ∧
    -- Bug 2: empty table name + empty column name pass validate, emitting "." / ". DESC"
    has_column emptyNameTable #[] = .ok true ∧
    validate #[{ ref := { table := emptyNameTable, alias := #[] }, name := #[] }] = .ok #[] ∧
    qualified { ref := { table := emptyNameTable, alias := #[] }, name := #[] } = .ok sDot ∧
    order { ref := { table := emptyNameTable, alias := #[] }, name := #[] } true = .ok wDotDesc ∧
    -- Bug 3: empty table name with non-empty column passes validate, emitting ".id"
    validate #[{ ref := { table := emptyTableNameWithId, alias := #[] }, name := wId }] = .ok #[] ∧
    qualified { ref := { table := emptyTableNameWithId, alias := #[] }, name := wId } = .ok wDotId ∧
    -- Bug 4: whitespace-only alias passes validate and emits "users AS    " and "   .age"
    ref_alias { table := usersTable, alias := wSpaces3 } = .ok wSpaces3 ∧
    ref_name { table := usersTable, alias := wSpaces3 } = .ok wUsersAsSpaces ∧
    validate #[{ ref := { table := usersTable, alias := wSpaces3 }, name := wAge }] = .ok #[] ∧
    qualified { ref := { table := usersTable, alias := wSpaces3 }, name := wAge } = .ok wSpacesDotAge ∧
    -- Bug 5: duplicate columns in schema and duplicate selections pass validate
    validate #[
      { ref := { table := dupColsTable, alias := wU }, name := wId },
      { ref := { table := dupColsTable, alias := wU }, name := wId }
    ] = .ok #[] ∧
    -- Bug 6a: ref_name collision ("a" AS "b" == "a AS b" with no alias)
    ref_name { table := { name := wA, columns := #[] }, alias := wB } = .ok wAAsB ∧
    ref_name { table := { name := wAAsB, columns := #[] }, alias := #[] } = .ok wAAsB ∧
    -- Bug 6b: qualified dot-separator collision ("a.b"."c" == "a"."b.c")
    qualified { ref := { table := { name := #[], columns := #[] }, alias := wADotB }, name := wC } = .ok wADotBDotC ∧
    qualified { ref := { table := { name := #[], columns := #[] }, alias := wA }, name := wBDotC } = .ok wADotBDotC ∧
    -- Bug 6c: order non-injectivity (order "u"."age DESC" false == order "u"."age" true)
    order { ref := { table := usersTable, alias := wU }, name := wAgeDesc } false = .ok wUAgeDesc ∧
    order { ref := { table := usersTable, alias := wU }, name := wAge } true = .ok wUAgeDesc ∧
    -- Bug 7: unvalidated SQL injection alias passes validate and flows verbatim into qualified
    validate #[{ ref := { table := usersTable, alias := wSqliAlias }, name := wId }] = .ok #[] ∧
    qualified { ref := { table := usersTable, alias := wSqliAlias }, name := wId } = .ok wSqliQualId := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(has_column_exact_and_soundness _ _ (by decide)).1]; rfl
  · rw [(has_column_exact_and_soundness _ _ (by decide)).1]; rfl
  · rw [validate_singleton_eval _ (by decide) (by decide)]; rfl
  · rw [(has_column_exact_and_soundness _ _ (by decide)).1]; rfl
  · rw [validate_singleton_eval _ (by decide) (by decide)]; rfl
  · rw [(qualified_and_order_exact _ false (by decide)).1]; rfl
  · rw [(qualified_and_order_exact _ true (by decide)).2.1]; rfl
  · rw [validate_singleton_eval _ (by decide) (by decide)]; rfl
  · rw [(qualified_and_order_exact _ false (by decide)).1]; rfl
  · rfl
  · rw [(ref_alias_and_ref_name_exact _ (by decide)).2.1]; rfl
  · rw [validate_singleton_eval _ (by decide) (by decide)]; rfl
  · rw [(qualified_and_order_exact _ false (by decide)).1]; rfl
  · rw [validate_pair_eval _ _ (by decide) (by decide) (by decide) (by decide)]; rfl
  · rw [(ref_alias_and_ref_name_exact _ (by decide)).2.1]; rfl
  · rw [(ref_alias_and_ref_name_exact _ (by decide)).2.1]; rfl
  · rw [(qualified_and_order_exact _ false (by decide)).1]; rfl
  · rw [(qualified_and_order_exact _ false (by decide)).1]; rfl
  · rw [(qualified_and_order_exact _ false (by decide)).2.1]; rfl
  · rw [(qualified_and_order_exact _ true (by decide)).2.1]; rfl
  · rw [validate_singleton_eval _ (by decide) (by decide)]; rfl
  · rw [(qualified_and_order_exact _ false (by decide)).1]; rfl

end TinyQueryVerified.Stage24TqBuilderProof
