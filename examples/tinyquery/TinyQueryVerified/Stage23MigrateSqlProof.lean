import LeadinTrusted.Semantics
import TinyQueryVerified.Stage23MigrateSqlCaptured
import TinyQueryVerified.Stage23MigrateSqlSpec

open LeadinTrusted
open TinyQueryVerified.Stage23MigrateSqlCaptured
open TinyQueryVerified.Stage23MigrateSqlSpec

namespace TinyQueryVerified.Stage23MigrateSqlProof

/-! ## Shared Helpers -/

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem array_append_assoc {α : Type} (a b c : Array α) :
    (a ++ b) ++ c = a ++ (b ++ c) := by
  apply Array.toList_inj.mp
  simp

private theorem array_append_empty_left {α : Type} (a : Array α) :
    #[] ++ a = a := by
  apply Array.toList_inj.mp
  simp

private theorem array_append_empty_right {α : Type} (a : Array α) :
    a ++ #[] = a := by
  apply Array.toList_inj.mp
  simp

private theorem joinList_tail_eq (sep : OdinString) (acc : OdinString) :
    ∀ (xs : List OdinString),
      xs.foldl (fun a x => a ++ sep ++ x) acc =
        match xs with
        | [] => acc
        | _ :: _ => acc ++ sep ++ joinList sep xs
  | [] => rfl
  | [x] => by
    simp [joinList]
  | x :: y :: rest => by
    rw [List.foldl_cons]
    have ih := joinList_tail_eq sep (acc ++ sep ++ x) (y :: rest)
    rw [ih]
    simp only [joinList, array_append_assoc]

private theorem odinStringJoinLoop_eq_foldl (a : OdinSlice OdinString) (sep : OdinString)
    (i : Nat) (acc : OdinString) :
    odinStringJoinLoop a sep i acc =
      (a.toList.drop i).foldl (fun cur x => cur ++ sep ++ x) acc := by
  unfold odinStringJoinLoop
  split
  · rename_i h
    have hdrop : a.toList.drop i = (a[i]'h) :: a.toList.drop (i + 1) := by
      have hlt : i < a.toList.length := by simpa [Array.length_toList] using h
      rw [List.drop_eq_getElem_cons hlt]
      simp
    rw [hdrop, List.foldl_cons]
    exact odinStringJoinLoop_eq_foldl a sep (i + 1) (acc ++ sep ++ a[i]'h)
  · rename_i h
    have hge : a.toList.length ≤ i := by
      simp only [Array.length_toList]
      omega
    rw [List.drop_eq_nil_of_le hge]
    rfl
termination_by a.size - i

private theorem odinStringJoinLoop_start (a : OdinSlice OdinString) (sep : OdinString)
    (h0 : a.size ≠ 0) :
    odinStringJoinLoop a sep 1 (a[0]'(by omega)) = joinBytes a sep := by
  rw [odinStringJoinLoop_eq_foldl, joinList_tail_eq]
  unfold joinBytes
  have hne : a.toList ≠ [] := by
    intro hnil
    have : a.size = 0 := by rw [← Array.length_toList, hnil]; rfl
    exact h0 this
  cases hlist : a.toList with
  | nil => exact absurd hlist hne
  | cons x xs =>
    have hx : a[0]'(by omega) = x := by
      have : a.toList[0]'(by rw [hlist]; simp) = x := by simp [hlist]
      simpa using this
    rw [hx]
    cases xs with
    | nil =>
      simp [joinList]
    | cons y ys =>
      simp [joinList]

private theorem odinStringJoin_ok (a : OdinSlice OdinString) (sep : OdinString)
    (ha : (a.size : Int) ≤ i64MaxInt)
    (hsep : (sep.size : Int) ≤ i64MaxInt)
    (hres : ((joinBytes a sep).size : Int) ≤ i64MaxInt) :
    odinStringJoin a sep = Result.ok (joinBytes a sep) := by
  unfold odinStringJoin
  have hov1 : ((a.size : Int) > i64MaxInt || (sep.size : Int) > i64MaxInt) = false := by
    have h1 : ¬ ((a.size : Int) > i64MaxInt) := by omega
    have h2 : ¬ ((sep.size : Int) > i64MaxInt) := by omega
    simp [h1, h2]
  simp only [hov1, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : a.size = 0
  · simp only [h0, ↓reduceDIte]
    have hnil : a.toList = [] := by
      cases hl : a.toList with
      | nil => rfl
      | cons x xs =>
        have : a.size = xs.length + 1 := by rw [← Array.length_toList, hl]; rfl
        omega
    simp [joinBytes, hnil, joinList]
  · simp only [h0, ↓reduceDIte]
    rw [odinStringJoinLoop_start a sep h0]
    have hgt : ¬ (((joinBytes a sep).size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte]

private theorem odinStringConcatenate_ok (parts : OdinSlice OdinString)
    (hp : (parts.size : Int) ≤ i64MaxInt)
    (hres : ((concatBytes parts).size : Int) ≤ i64MaxInt) :
    odinStringConcatenate parts = Result.ok (concatBytes parts) := by
  unfold odinStringConcatenate concatBytes at *
  have hsep : ((#[] : OdinString).size : Int) ≤ i64MaxInt := by
    unfold i64MaxInt; decide
  exact odinStringJoin_ok parts #[] hp hsep hres

private theorem concat5_eq (a b c d e : OdinString) :
    concatBytes #[a, b, c, d, e] = a ++ b ++ c ++ d ++ e := by
  unfold concatBytes joinBytes
  change joinList #[] [a, b, c, d, e] = a ++ b ++ c ++ d ++ e
  simp only [joinList]
  rw [array_append_empty_right, array_append_empty_right, array_append_empty_right, array_append_empty_right]
  rw [array_append_assoc, array_append_assoc, array_append_assoc]

private theorem concat4_eq (a b c d : OdinString) :
    concatBytes #[a, b, c, d] = a ++ b ++ c ++ d := by
  unfold concatBytes joinBytes
  change joinList #[] [a, b, c, d] = a ++ b ++ c ++ d
  simp only [joinList]
  rw [array_append_empty_right, array_append_empty_right, array_append_empty_right]
  rw [array_append_assoc, array_append_assoc]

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

private theorem asciiEqualFoldAux_trans (u v w : Array U8) (i rem : Nat)
    (h1 : odinAsciiEqualFoldAux u v i rem = true)
    (h2 : odinAsciiEqualFoldAux v w i rem = true) :
    odinAsciiEqualFoldAux u w i rem = true := by
  induction rem generalizing i with
  | zero => rfl
  | succ k ih =>
    unfold odinAsciiEqualFoldAux at h1 h2 ⊢
    split at h1
    · rename_i huv
      split at h2
      · rename_i hvw
        have huw : i < u.size ∧ i < w.size := ⟨huv.1, hvw.2⟩
        simp only [huw]
        by_cases he1 : (odinAsciiToLower (u[i]'huv.1) == odinAsciiToLower (v[i]'huv.2)) = true
        · by_cases he2 : (odinAsciiToLower (v[i]'hvw.1) == odinAsciiToLower (w[i]'hvw.2)) = true
          · simp only [he1, ↓reduceIte] at h1
            simp only [he2, ↓reduceIte] at h2
            have he3 : (odinAsciiToLower (u[i]'huw.1) == odinAsciiToLower (w[i]'huw.2)) = true :=
              beq_iff_eq.mpr ((beq_iff_eq.mp he1).trans (beq_iff_eq.mp he2))
            simp only [he3, ↓reduceIte]
            exact ih (i + 1) h1 h2
          · simp [Bool.eq_false_iff.mpr he2] at h2
        · simp [Bool.eq_false_iff.mpr he1] at h1
      · cases h2
    · cases h1

private theorem asciiEqualFold_trans (u v w : OdinString)
    (h1 : asciiEqualFold u v = true) (h2 : asciiEqualFold v w = true) :
    asciiEqualFold u w = true := by
  unfold asciiEqualFold at h1 h2 ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
  refine ⟨h1.1.trans h2.1, ?_⟩
  rw [h1.1]
  rw [h1.1] at h1
  exact asciiEqualFoldAux_trans u v w 0 v.size h1.2 h2.2

private theorem odinStringHasPrefix_append (a b : OdinString) :
    odinStringHasPrefix (a ++ b) a = true := by
  unfold odinStringHasPrefix
  have hge : (a ++ b).size ≥ a.size := by simp only [Array.size_append]; omega
  simp only [hge, decide_true, Bool.true_and, beq_iff_eq]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, Array.toList_append, List.extract_eq_take_drop, List.drop_zero,
    Nat.sub_zero, ← Array.length_toList]
  exact List.take_left

private theorem op_switch_eq (op : Migration_Op) :
    (do
      let __sw_5 : Migration_Op_Kind := op.kind
      if (__sw_5 == Migration_Op_Kind.ALTER_TYPE || __sw_5 == Migration_Op_Kind.SET_NOT_NULL ||
          __sw_5 == Migration_Op_Kind.DROP_NOT_NULL || __sw_5 == Migration_Op_Kind.SET_DEFAULT ||
          __sw_5 == Migration_Op_Kind.ADD_KEY || __sw_5 == Migration_Op_Kind.DROP_KEY) then do
        return LoopStep.ret true
      else if (__sw_5 == Migration_Op_Kind.ADD_COLUMN) then do
        if (op.col.auto_increment || ((!op.col.nullable) && (odinStringTrimSpace op.col.default == (#[] : OdinString)))) then do
          return LoopStep.ret true
      else pure ()
      return LoopStep.cont () : Result (LoopStep Unit OdinBool)) =
    Result.ok (if opForcesSqliteRebuild op then LoopStep.ret true else LoopStep.cont ()) := by
  rcases op with ⟨kind, table, col, old_type, old_def, key, index, schema⟩
  cases kind <;> simp only [opForcesSqliteRebuild, result_pure]
  all_goals
    try rfl
  · by_cases ha : col.auto_increment = true
    · simp [ha]
    · have haf : col.auto_increment = false := Bool.eq_false_iff.mpr ha
      by_cases h1 : col.nullable = false
      · by_cases h2 : odinStringTrimSpace col.default = #[]
        · simp [haf, h1, h2]
        · simp [haf, h1, h2]
      · simp [haf, h1]

private theorem sqlite_loop_aux_exact (ops : OdinSlice Migration_Op) (table : OdinString)
    (htable : isAsciiStr table)
    (hops : opsTablesAscii ops) (idx : Nat) :
    (do
      match ← sliceLoopAux ops idx ()
        (fun (op : Migration_Op) (__idx_3 : I64) (__bst_4 : Unit) => do
          if (!(← odinStringEqualFold op.table table)) then do
            return LoopStep.cont ()
          let __sw_5 : Migration_Op_Kind := op.kind
          if (__sw_5 == Migration_Op_Kind.ALTER_TYPE || __sw_5 == Migration_Op_Kind.SET_NOT_NULL ||
              __sw_5 == Migration_Op_Kind.DROP_NOT_NULL || __sw_5 == Migration_Op_Kind.SET_DEFAULT ||
              __sw_5 == Migration_Op_Kind.ADD_KEY || __sw_5 == Migration_Op_Kind.DROP_KEY) then do
            return LoopStep.ret true
          else if (__sw_5 == Migration_Op_Kind.ADD_COLUMN) then do
            if (op.col.auto_increment || ((!op.col.nullable) && (odinStringTrimSpace op.col.default == (#[] : OdinString)))) then do
              return LoopStep.ret true
          else pure ()
          return LoopStep.cont ()) with
      | .ret __lret_6 => return __lret_6
      | .done _ => pure ()
      return false) =
    Result.ok ((ops.toList.drop idx).any (fun op => asciiEqualFold op.table table && opForcesSqliteRebuild op)) := by
  unfold sliceLoopAux
  split
  · rename_i h
    have hdrop : ops.toList.drop idx = (ops[idx]'h) :: ops.toList.drop (idx + 1) := by
      have hlt : idx < ops.toList.length := by simpa [Array.length_toList] using h
      rw [List.drop_eq_getElem_cons hlt]
      simp
    rw [hdrop, List.any_cons]
    have heq := odinStringEqualFold_ascii (hops idx h) htable
    rw [heq, result_bind_ok]
    cases hmatch : asciiEqualFold (ops[idx]'h).table table
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_and, Bool.false_or, result_pure, result_bind_ok]
      exact sqlite_loop_aux_exact ops table htable hops (idx + 1)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      have hsw := op_switch_eq (ops[idx]'h)
      rw [hsw, result_bind_ok]
      cases hforce : opForcesSqliteRebuild (ops[idx]'h)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        exact sqlite_loop_aux_exact ops table htable hops (idx + 1)
      · simp only [↓reduceIte, Bool.true_or, result_pure, result_bind_ok]
  · rename_i h
    have hge : ops.toList.length ≤ idx := by
      simp only [Array.length_toList]
      omega
    rw [List.drop_eq_nil_of_le hge]
    rfl
termination_by ops.size - idx

/-! ## Audited Theorems -/

/-- `tcat` exactly concatenates its variadic byte-string slice when slice and result fit in `i64`. -/
theorem tcat_exact (parts : OdinSlice OdinString)
    (hp : (parts.size : Int) ≤ i64MaxInt)
    (hres : ((concatBytes parts).size : Int) ≤ i64MaxInt) :
    tcat parts = Result.ok (concatBytes parts) := by
  unfold tcat
  rw [odinStringConcatenate_ok parts hp hres]

/-- Explicit non-empty `k.name` unconditionally overrides auto-generation in `constraint_name`,
    independent of `table`, `k.kind`, `k.cols`, `k.ref`, `k.on_delete`, and `k.on_update`. -/
theorem constraint_name_explicit_override (table : OdinString) (k : Key)
    (hname : k.name ≠ #[]) :
    constraint_name table k = Result.ok k.name := by
  unfold constraint_name
  have hne : (k.name != #[]) = true := by simp [bne, beq_false_of_ne hname]
  simp [hne, result_pure]

/-- Exact universal specification of `migrate_sql.odin:constraint_name`. -/
theorem constraint_name_exact (table : OdinString) (k : Key)
    (hcols : (k.cols.size : Int) ≤ i64MaxInt)
    (hjoin : ((joinBytes k.cols sUnderscore).size : Int) ≤ i64MaxInt)
    (htotal : ((table.size + 4 + (joinBytes k.cols sUnderscore).size : Nat) : Int) ≤ i64MaxInt) :
    constraint_name table k = Result.ok (expectedConstraintName table k) := by
  unfold constraint_name expectedConstraintName
  by_cases hname : k.name = #[]
  · have hne : (k.name != #[]) = false := by simp [bne, hname]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hsep : (sUnderscore.size : Int) ≤ i64MaxInt := by unfold sUnderscore i64MaxInt; decide
    have hjn := odinStringJoin_ok k.cols sUnderscore hcols hsep hjoin
    have htag :
        (fun (__ek_1 : Key_Kind) =>
          match __ek_1 with
          | .PRIMARY => (#[(112 : U8), (107 : U8)] : OdinString)
          | .FOREIGN => (#[(102 : U8), (107 : U8)] : OdinString)
          | .UNIQUE => (#[(117 : U8), (113 : U8)] : OdinString)) k.kind = keyKindTag k.kind := by
      cases k.kind <;> rfl
    change (do
      let __j ← odinStringJoin k.cols sUnderscore
      tcat #[table, sUnderscore, keyKindTag k.kind, sUnderscore, __j]) = _
    rw [hjn, result_bind_ok]
    have htagSz : (keyKindTag k.kind).size = 2 := by cases k.kind <;> decide
    have hc5 := concat5_eq table sUnderscore (keyKindTag k.kind) sUnderscore (joinBytes k.cols sUnderscore)
    have hsz5 : (concatBytes #[table, sUnderscore, keyKindTag k.kind, sUnderscore, joinBytes k.cols sUnderscore]).size =
        table.size + 4 + (joinBytes k.cols sUnderscore).size := by
      rw [hc5]
      simp only [Array.size_append, htagSz]
      have h1 : sUnderscore.size = 1 := rfl
      omega
    have hp5 : ((#[table, sUnderscore, keyKindTag k.kind, sUnderscore, joinBytes k.cols sUnderscore] : OdinSlice OdinString).size : Int) ≤ i64MaxInt := by
      change (5 : Int) ≤ i64MaxInt; decide
    have hres5 : ((concatBytes #[table, sUnderscore, keyKindTag k.kind, sUnderscore, joinBytes k.cols sUnderscore]).size : Int) ≤ i64MaxInt := by
      rw [hsz5]; exact htotal
    rw [tcat_exact _ hp5 hres5, hc5]
  · have hne : (k.name != #[]) = true := by simp [bne, beq_false_of_ne hname]
    simp [hne, result_pure]

/-- Auto-generated `constraint_name` structure: exact prefix `table ++ "_" ++ tag ++ "_"`,
    exact byte length `table.size + 4 + joined.size`, independence of `ref`/`on_delete`/`on_update`,
    and pairwise distinctness across all 3 `Key_Kind` variants for fixed `(table, cols)`. -/
theorem constraint_name_auto_structure (table : OdinString) (k : Key)
    (hunnamed : k.name = #[])
    (hcols : (k.cols.size : Int) ≤ i64MaxInt)
    (hjoin : ((joinBytes k.cols sUnderscore).size : Int) ≤ i64MaxInt)
    (htotal : ((table.size + 4 + (joinBytes k.cols sUnderscore).size : Nat) : Int) ≤ i64MaxInt) :
    let res := expectedConstraintName table k
    constraint_name table k = Result.ok res ∧
    res.size = table.size + 4 + (joinBytes k.cols sUnderscore).size ∧
    odinStringHasPrefix res (table ++ sUnderscore ++ keyKindTag k.kind ++ sUnderscore) = true ∧
    (∀ ref' od' ou',
      constraint_name table { k with ref := ref', on_delete := od', on_update := ou' } = Result.ok res) ∧
    (∀ k1 k2 : Key_Kind, k1 ≠ k2 →
      constraint_name table { k with kind := k1 } ≠ constraint_name table { k with kind := k2 }) := by
  have hex := constraint_name_exact table k hcols hjoin htotal
  have hresEq : expectedConstraintName table k =
      table ++ sUnderscore ++ keyKindTag k.kind ++ sUnderscore ++ joinBytes k.cols sUnderscore := by
    unfold expectedConstraintName
    simp [hunnamed]
  have htagSz : (keyKindTag k.kind).size = 2 := by cases k.kind <;> decide
  have h1 : sUnderscore.size = 1 := rfl
  refine ⟨hex, ?_, ?_, ?_, ?_⟩
  · rw [hresEq]
    simp only [Array.size_append, htagSz, h1]
  · rw [hresEq]
    exact odinStringHasPrefix_append _ _
  · intro ref' od' ou'
    exact constraint_name_exact table { k with ref := ref', on_delete := od', on_update := ou' } hcols hjoin htotal
  · intro k1 k2 hne heq
    have h1ex := constraint_name_exact table { k with kind := k1 } hcols hjoin htotal
    have h2ex := constraint_name_exact table { k with kind := k2 } hcols hjoin htotal
    rw [h1ex, h2ex] at heq
    have hval := Result.ok.inj heq
    unfold expectedConstraintName at hval
    simp only [hunnamed, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hval
    have hlist := congrArg Array.toList hval
    simp only [Array.toList_append, List.append_assoc] at hlist
    have h1' := List.append_cancel_left hlist
    have h2' := List.append_cancel_left h1'
    have h3' := List.append_cancel_right h2'
    have htagEq : keyKindTag k1 = keyKindTag k2 := Array.toList_inj.mp h3'
    cases k1 <;> cases k2 <;> simp_all [keyKindTag, sPk, sUq, sFk]

/-- Machine-checked counterexamples for 4 real bugs/edge cases in `migrate_sql.odin:constraint_name`:
    1. Same-table column underscore collision: `["a_b", "c"]` vs `["a", "b_c"]` both yield `"t_uq_a_b_c"`.
    2. Cross-table & cross-kind collision: `("user_pk", UNIQUE["id"])` vs `("user", PRIMARY["uq","id"])` both yield `"user_pk_uq_id"`.
    3. Foreign-key `ref` collision: distinct unnamed FKs referencing `"orgs"` vs `"tenants"` both yield `"orders_fk_org_id"`.
    4. Case-sensitivity mismatch (`"Users"`/`"Email"` ≠ `"users"`/`"email"`), empty-cols trailing underscore `"users_pk_"`,
       and whitespace-only `k.name = " "` bypassing auto-generation. -/
theorem constraint_name_bugs :
    (keyColSplit1.cols ≠ keyColSplit2.cols ∧
      constraint_name strT keyColSplit1 = Result.ok strTUqABC ∧
      constraint_name strT keyColSplit2 = Result.ok strTUqABC) ∧
    (strUserPk ≠ strUser ∧ keyCrossA.kind ≠ keyCrossB.kind ∧
      constraint_name strUserPk keyCrossA = Result.ok strUserPkUqId ∧
      constraint_name strUser keyCrossB = Result.ok strUserPkUqId) ∧
    (keyFkOrgs.ref ≠ keyFkTenants.ref ∧
      constraint_name strOrders keyFkOrgs = Result.ok strOrdersFk ∧
      constraint_name strOrders keyFkTenants = Result.ok strOrdersFk) ∧
    (constraint_name strUsersCap keyEmailHi ≠ constraint_name strUsers keyEmailLo ∧
      constraint_name strUsers keyEmptyCols = Result.ok strUsersPkEnd ∧
      constraint_name strUsers keyBlankName = Result.ok strSpace) := by
  have heq : ∀ (t : OdinString) (k : Key),
      (k.cols.size : Int) ≤ i64MaxInt →
      ((joinBytes k.cols sUnderscore).size : Int) ≤ i64MaxInt →
      ((t.size + 4 + (joinBytes k.cols sUnderscore).size : Nat) : Int) ≤ i64MaxInt →
      constraint_name t k = Result.ok (expectedConstraintName t k) := constraint_name_exact
  rw [heq strT keyColSplit1 (by decide) (by decide) (by decide),
      heq strT keyColSplit2 (by decide) (by decide) (by decide),
      heq strUserPk keyCrossA (by decide) (by decide) (by decide),
      heq strUser keyCrossB (by decide) (by decide) (by decide),
      heq strOrders keyFkOrgs (by decide) (by decide) (by decide),
      heq strOrders keyFkTenants (by decide) (by decide) (by decide),
      heq strUsersCap keyEmailHi (by decide) (by decide) (by decide),
      heq strUsers keyEmailLo (by decide) (by decide) (by decide),
      heq strUsers keyEmptyCols (by decide) (by decide) (by decide),
      heq strUsers keyBlankName (by decide) (by decide) (by decide)]
  refine ⟨⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩⟩

/-- Exact specification of `ddl.odin:index_name` (called by `migrate_sql.odin:205`)
    plus identifier collision (`"a_b"`/`["c"]` vs `"a"`/`["b_c"]`) and empty-cols edge case. -/
theorem index_name_exact_and_collision :
    (∀ (table : OdinString) (idx : Index),
      (idx.cols.size : Int) ≤ i64MaxInt →
      ((joinBytes idx.cols sUnderscore).size : Int) ≤ i64MaxInt →
      ((table.size + 5 + (joinBytes idx.cols sUnderscore).size : Nat) : Int) ≤ i64MaxInt →
      index_name table idx = Result.ok (expectedIndexName table idx)) ∧
    (strAB ≠ strA ∧
      index_name strAB idxSplit1 = Result.ok strIdxABC ∧
      index_name strA idxSplit2 = Result.ok strIdxABC ∧
      index_name strUsers idxEmptyCols = Result.ok strIdxUsersEnd) := by
  have hex : ∀ (table : OdinString) (idx : Index),
      (idx.cols.size : Int) ≤ i64MaxInt →
      ((joinBytes idx.cols sUnderscore).size : Int) ≤ i64MaxInt →
      ((table.size + 5 + (joinBytes idx.cols sUnderscore).size : Nat) : Int) ≤ i64MaxInt →
      index_name table idx = Result.ok (expectedIndexName table idx) := by
    intro table idx hcols hjoin htotal
    unfold index_name expectedIndexName
    by_cases hname : idx.name = #[]
    · have hne : (idx.name != #[]) = false := by simp [bne, hname]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hsep : (sUnderscore.size : Int) ≤ i64MaxInt := by unfold sUnderscore i64MaxInt; decide
      have hjn := odinStringJoin_ok idx.cols sUnderscore hcols hsep hjoin
      change (do
        let __j ← odinStringJoin idx.cols sUnderscore
        tcat #[sIdxPrefix, table, sUnderscore, __j]) = _
      rw [hjn, result_bind_ok]
      have hc4 := concat4_eq sIdxPrefix table sUnderscore (joinBytes idx.cols sUnderscore)
      have hsz4 : (concatBytes #[sIdxPrefix, table, sUnderscore, joinBytes idx.cols sUnderscore]).size =
          table.size + 5 + (joinBytes idx.cols sUnderscore).size := by
        rw [hc4]
        simp only [Array.size_append]
        have h1 : sIdxPrefix.size = 4 := rfl
        have h2 : sUnderscore.size = 1 := rfl
        omega
      have hp4 : ((#[sIdxPrefix, table, sUnderscore, joinBytes idx.cols sUnderscore] : OdinSlice OdinString).size : Int) ≤ i64MaxInt := by
        change (4 : Int) ≤ i64MaxInt; decide
      have hres4 : ((concatBytes #[sIdxPrefix, table, sUnderscore, joinBytes idx.cols sUnderscore]).size : Int) ≤ i64MaxInt := by
        rw [hsz4]; exact htotal
      rw [tcat_exact _ hp4 hres4, hc4]
    · have hne : (idx.name != #[]) = true := by simp [bne, beq_false_of_ne hname]
      simp [hne, result_pure]
  refine ⟨hex, ?_⟩
  rw [hex strAB idxSplit1 (by decide) (by decide) (by decide),
      hex strA idxSplit2 (by decide) (by decide) (by decide),
      hex strUsers idxEmptyCols (by decide) (by decide) (by decide)]
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exact universal specification of `migrate_sql.odin:sqlite_needs_rebuild` on ASCII table names,
    including its existential characterization over `ops`. -/
theorem sqlite_needs_rebuild_exact (ops : OdinSlice Migration_Op) (table : OdinString)
    (hsz : (ops.size : Int) ≤ i64MaxInt)
    (htable : isAsciiStr table)
    (hops : opsTablesAscii ops) :
    sqlite_needs_rebuild ops table = Result.ok (expectedSqliteNeedsRebuild ops table) ∧
    (expectedSqliteNeedsRebuild ops table = true ↔
      ∃ (j : Nat) (hj : j < ops.size),
        asciiEqualFold (ops[j]'hj).table table = true ∧
        opForcesSqliteRebuild (ops[j]'hj) = true) := by
  have hmain : sqlite_needs_rebuild ops table = Result.ok (expectedSqliteNeedsRebuild ops table) := by
    unfold sqlite_needs_rebuild sliceLoop expectedSqliteNeedsRebuild
    have hgt : ¬ ((ops.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte]
    exact sqlite_loop_aux_exact ops table htable hops 0
  refine ⟨hmain, ?_⟩
  unfold expectedSqliteNeedsRebuild
  rw [List.any_eq_true]
  constructor
  · rintro ⟨op, hmem, hcond⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have hj' : j < ops.size := by simpa [Array.length_toList] using hj
    refine ⟨j, hj', ?_⟩
    simpa [Bool.and_eq_true] using hcond
  · rintro ⟨j, hj, hm, hf⟩
    refine ⟨ops[j]'hj, ?_, by simp [hm, hf]⟩
    exact Array.getElem_mem_toList hj

/-- Exact classification of all 12 `Migration_Op_Kind` variants on a matching table:
    6 unconditionally force rebuild, `ADD_COLUMN` forces rebuild iff `auto_increment` or `NOT NULL`
    without non-whitespace default, and 5 never force rebuild. -/
theorem sqlite_needs_rebuild_variant_classification (op : Migration_Op) (table : OdinString)
    (htable : isAsciiStr table) (hop : isAsciiStr op.table)
    (hmatch : asciiEqualFold op.table table = true) :
    (op.kind = .ALTER_TYPE ∨ op.kind = .SET_NOT_NULL ∨ op.kind = .DROP_NOT_NULL ∨
     op.kind = .SET_DEFAULT ∨ op.kind = .ADD_KEY ∨ op.kind = .DROP_KEY →
      sqlite_needs_rebuild #[op] table = Result.ok true) ∧
    (op.kind = .ADD_COLUMN →
      sqlite_needs_rebuild #[op] table =
        Result.ok (op.col.auto_increment || (!op.col.nullable && (odinStringTrimSpace op.col.default == #[])))) ∧
    (op.kind = .CREATE_TABLE ∨ op.kind = .DROP_TABLE ∨ op.kind = .DROP_COLUMN ∨
     op.kind = .ADD_INDEX ∨ op.kind = .DROP_INDEX →
      sqlite_needs_rebuild #[op] table = Result.ok false) := by
  have hsz : ((#[op] : OdinSlice Migration_Op).size : Int) ≤ i64MaxInt := by
    change (1 : Int) ≤ i64MaxInt; decide
  have hops : opsTablesAscii #[op] := by
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    exact hop
  have hex := (sqlite_needs_rebuild_exact #[op] table hsz htable hops).1
  have hval : expectedSqliteNeedsRebuild #[op] table = opForcesSqliteRebuild op := by
    unfold expectedSqliteNeedsRebuild
    simp [hmatch]
  rw [hval] at hex
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    rw [hex]
    rcases hk with h | h | h | h | h | h <;> simp [opForcesSqliteRebuild, h]
  · intro hk
    rw [hex]
    simp [opForcesSqliteRebuild, hk]
  · intro hk
    rw [hex]
    rcases hk with h | h | h | h | h <;> simp [opForcesSqliteRebuild, h]

/-- Table-name filtering and ASCII case-insensitivity of `sqlite_needs_rebuild`. -/
theorem sqlite_needs_rebuild_table_filter_and_case (ops : OdinSlice Migration_Op)
    (hsz : (ops.size : Int) ≤ i64MaxInt)
    (hops : opsTablesAscii ops) :
    (∀ table, isAsciiStr table →
      (∀ j (hj : j < ops.size), asciiEqualFold (ops[j]'hj).table table = false) →
      sqlite_needs_rebuild ops table = Result.ok false) ∧
    (∀ t1 t2, isAsciiStr t1 → isAsciiStr t2 → asciiEqualFold t1 t2 = true →
      sqlite_needs_rebuild ops t1 = sqlite_needs_rebuild ops t2) := by
  constructor
  · intro table htable hnone
    have ⟨hex, hiff⟩ := sqlite_needs_rebuild_exact ops table hsz htable hops
    rw [hex]
    cases hb : expectedSqliteNeedsRebuild ops table
    · rfl
    · obtain ⟨j, hj, hm, _⟩ := hiff.mp hb
      have hfalse := hnone j hj
      rw [hfalse] at hm
      cases hm
  · intro t1 t2 ht1 ht2 heq12
    have h1 := (sqlite_needs_rebuild_exact ops t1 hsz ht1 hops).1
    have h2 := (sqlite_needs_rebuild_exact ops t2 hsz ht2 hops).1
    rw [h1, h2]
    congr 1
    unfold expectedSqliteNeedsRebuild
    apply congrArg (fun f => ops.toList.any f)
    funext op
    have hfold : asciiEqualFold op.table t1 = asciiEqualFold op.table t2 := by
      cases hc1 : asciiEqualFold op.table t1
      · cases hc2 : asciiEqualFold op.table t2
        · rfl
        · have h21 := asciiEqualFold_symm t1 t2 ▸ heq12
          have := asciiEqualFold_trans op.table t2 t1 hc2 h21
          rw [this] at hc1
          cases hc1
      · exact (asciiEqualFold_trans op.table t1 t2 hc1 heq12).symm
    rw [hfold]

/-- Empty-slice base case, exact OR-homomorphism under op concatenation (`ops1 ++ ops2`),
    and left/right monotonicity under op append for `sqlite_needs_rebuild`. -/
theorem sqlite_needs_rebuild_append_and_monotone :
    (∀ table, isAsciiStr table → sqlite_needs_rebuild #[] table = Result.ok false) ∧
    (∀ (ops1 ops2 : OdinSlice Migration_Op) (table : OdinString),
      ((ops1 ++ ops2).size : Int) ≤ i64MaxInt →
      isAsciiStr table →
      opsTablesAscii ops1 →
      opsTablesAscii ops2 →
      sqlite_needs_rebuild (ops1 ++ ops2) table =
        Result.ok (expectedSqliteNeedsRebuild ops1 table || expectedSqliteNeedsRebuild ops2 table)) ∧
    (∀ (ops extra : OdinSlice Migration_Op) (table : OdinString),
      ((ops ++ extra).size : Int) ≤ i64MaxInt →
      isAsciiStr table →
      opsTablesAscii ops →
      opsTablesAscii extra →
      sqlite_needs_rebuild ops table = Result.ok true →
      sqlite_needs_rebuild (ops ++ extra) table = Result.ok true ∧
      sqlite_needs_rebuild (extra ++ ops) table = Result.ok true) := by
  have hopsApp : ∀ (a b : OdinSlice Migration_Op), opsTablesAscii a → opsTablesAscii b →
      opsTablesAscii (a ++ b) := by
    intro a b ha hb j hj
    simp only [Array.size_append] at hj
    by_cases hlt : j < a.size
    · rw [Array.getElem_append_left hlt]
      exact ha j hlt
    · have hge : a.size ≤ j := Nat.le_of_not_lt hlt
      rw [Array.getElem_append_right hge]
      exact hb (j - a.size) (by omega)
  have hconcat : ∀ (ops1 ops2 : OdinSlice Migration_Op) (table : OdinString),
      ((ops1 ++ ops2).size : Int) ≤ i64MaxInt →
      isAsciiStr table →
      opsTablesAscii ops1 →
      opsTablesAscii ops2 →
      sqlite_needs_rebuild (ops1 ++ ops2) table =
        Result.ok (expectedSqliteNeedsRebuild ops1 table || expectedSqliteNeedsRebuild ops2 table) := by
    intro ops1 ops2 table hsz htable h1 h2
    have hex := (sqlite_needs_rebuild_exact (ops1 ++ ops2) table hsz htable (hopsApp ops1 ops2 h1 h2)).1
    rw [hex]
    unfold expectedSqliteNeedsRebuild
    simp [Array.toList_append, List.any_append]
  refine ⟨?_, hconcat, ?_⟩
  · intro table htable
    have hsz : ((#[] : OdinSlice Migration_Op).size : Int) ≤ i64MaxInt := by
      unfold i64MaxInt; decide
    have hops : opsTablesAscii #[] := by intro j hj; simp at hj
    have hex := (sqlite_needs_rebuild_exact #[] table hsz htable hops).1
    rw [hex]
    rfl
  · intro ops extra table hsz htable hops hextra htrue
    have hszOps : (ops.size : Int) ≤ i64MaxInt := by
      simp only [Array.size_append] at hsz; omega
    have hexOps := (sqlite_needs_rebuild_exact ops table hszOps htable hops).1
    rw [hexOps] at htrue
    have hval : expectedSqliteNeedsRebuild ops table = true := Result.ok.inj htrue
    have hszRev : ((extra ++ ops).size : Int) ≤ i64MaxInt := by
      simp only [Array.size_append] at hsz ⊢; omega
    constructor
    · rw [hconcat ops extra table hsz htable hops hextra, hval]
      rfl
    · rw [hconcat extra ops table hszRev htable hextra hops, hval, Bool.or_true]

/-- Machine-checked fix-correctness theorems for Stage 23 bugs patched in `migrate_sql.odin`:
    1. **FIXED**: `ADD_COLUMN` with `nullable = false` and whitespace-only `default = "   "` now
       returns `true` (forces SQLite shadow-table rebuild instead of invalid `DEFAULT    `).
    2. **FIXED**: `ADD_COLUMN` with `auto_increment = true` now returns `true` (forces SQLite
       shadow-table rebuild instead of invalid `ADD COLUMN ... AUTOINCREMENT`).
    3. Case-insensitive table matching (`"Users"` matches `"users"`) and remaining structural notes. -/
theorem sqlite_needs_rebuild_fixes :
    sqlite_needs_rebuild #[opAddNotNullBlankDefault] strUsers = Result.ok true ∧
    sqlite_needs_rebuild #[opAddAutoIncCol] strUsers = Result.ok true ∧
    sqlite_needs_rebuild #[opDropPkCol] strUsers = Result.ok false ∧
    (strUsersCap ≠ strUsers ∧
      sqlite_needs_rebuild #[opAlterCapTable] strUsers = Result.ok true) ∧
    sqlite_needs_rebuild #[opAlterUsers, opDropTableUsers, opCreateTableUsers] strUsers = Result.ok true := by
  have hUsers : isAsciiStr strUsers := by
    intro j hj
    match j with
    | 0 => exact of_decide_eq_true (rfl : decide (strUsers[0]'(by decide) < (128 : U8)) = true)
    | 1 => exact of_decide_eq_true (rfl : decide (strUsers[1]'(by decide) < (128 : U8)) = true)
    | 2 => exact of_decide_eq_true (rfl : decide (strUsers[2]'(by decide) < (128 : U8)) = true)
    | 3 => exact of_decide_eq_true (rfl : decide (strUsers[3]'(by decide) < (128 : U8)) = true)
    | 4 => exact of_decide_eq_true (rfl : decide (strUsers[4]'(by decide) < (128 : U8)) = true)
    | j + 5 => exfalso; have : strUsers.size = 5 := rfl; omega
  have hUsersCap : isAsciiStr strUsersCap := by
    intro j hj
    match j with
    | 0 => exact of_decide_eq_true (rfl : decide (strUsersCap[0]'(by decide) < (128 : U8)) = true)
    | 1 => exact of_decide_eq_true (rfl : decide (strUsersCap[1]'(by decide) < (128 : U8)) = true)
    | 2 => exact of_decide_eq_true (rfl : decide (strUsersCap[2]'(by decide) < (128 : U8)) = true)
    | 3 => exact of_decide_eq_true (rfl : decide (strUsersCap[3]'(by decide) < (128 : U8)) = true)
    | 4 => exact of_decide_eq_true (rfl : decide (strUsersCap[4]'(by decide) < (128 : U8)) = true)
    | j + 5 => exfalso; have : strUsersCap.size = 5 := rfl; omega
  have hsz1 : ∀ (op : Migration_Op), ((#[op] : OdinSlice Migration_Op).size : Int) ≤ i64MaxInt := by
    intro _; change (1 : Int) ≤ i64MaxInt; decide
  have hsz3 : ((#[opAlterUsers, opDropTableUsers, opCreateTableUsers] : OdinSlice Migration_Op).size : Int) ≤ i64MaxInt := by
    change (3 : Int) ≤ i64MaxInt; decide
  have h1 : opsTablesAscii #[opAddNotNullBlankDefault] := by
    intro j hj; match j, hj with | 0, _ => exact hUsers
  have h2 : opsTablesAscii #[opAddAutoIncCol] := by
    intro j hj; match j, hj with | 0, _ => exact hUsers
  have h3 : opsTablesAscii #[opDropPkCol] := by
    intro j hj; match j, hj with | 0, _ => exact hUsers
  have h4 : opsTablesAscii #[opAlterCapTable] := by
    intro j hj; match j, hj with | 0, _ => exact hUsersCap
  have h5 : opsTablesAscii #[opAlterUsers, opDropTableUsers, opCreateTableUsers] := by
    intro j hj; match j, hj with | 0, _ | 1, _ | 2, _ => exact hUsers
  rw [(sqlite_needs_rebuild_exact _ _ (hsz1 _) hUsers h1).1,
      (sqlite_needs_rebuild_exact _ _ (hsz1 _) hUsers h2).1,
      (sqlite_needs_rebuild_exact _ _ (hsz1 _) hUsers h3).1,
      (sqlite_needs_rebuild_exact _ _ (hsz1 _) hUsers h4).1,
      (sqlite_needs_rebuild_exact _ _ hsz3 hUsers h5).1]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨by decide, by decide +kernel⟩, by decide +kernel⟩

end TinyQueryVerified.Stage23MigrateSqlProof
