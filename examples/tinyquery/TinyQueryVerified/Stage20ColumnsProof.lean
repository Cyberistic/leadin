import LeadinTrusted.Semantics
import TinyQueryVerified.Stage20ColumnsCaptured
import TinyQueryVerified.Stage20ColumnsSpec

open LeadinTrusted
open TinyQueryVerified.Stage20ColumnsCaptured
open TinyQueryVerified.Stage20ColumnsSpec

namespace TinyQueryVerified.Stage20ColumnsProof

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem sliceLen_eq {α : Type} {s : Array α}
    (hsize : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  simp only [show ¬ ((s.size : Int) > i64MaxInt) by omega, ↓reduceIte]

private theorem sliceSub_eq {α : Type} {s : Array α} {lo hi : I64}
    (hlo : 0 ≤ lo.toInt) (hleh : lo.toInt ≤ hi.toInt)
    (hhi : hi.toInt.toNat ≤ s.size) :
    sliceSub s lo hi = Result.ok (s.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold sliceSub
  simp only [show ¬ (lo.toInt < 0) by omega, show ¬ (lo.toInt > hi.toInt) by omega,
    show ¬ (hi.toInt.toNat > s.size) by omega, ↓reduceIte]

private theorem i64_ofNat_toInt {n : Nat} (hn : (n : Int) ≤ i64MaxInt) :
    (Int64.ofNat n).toInt = (n : Int) := by
  have h1 : Int64.ofNat n = Int64.ofInt (n : Int) := rfl
  rw [h1]
  apply Int64.toInt_ofInt_of_le
  · omega
  · unfold i64MaxInt at hn; omega

private theorem i64_add_toInt_of_range {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `widen_vector_kind` matches the exact join-semilattice specification on all 25 pairs. -/
theorem widen_vector_kind_exact (a b : eval_Kind) :
    widen_vector_kind a b = Result.ok (expectedWidenKind a b) := by
  cases a <;> cases b <;> rfl

/-- `widen_vector_kind` is commutative for all `a, b : eval_Kind`. -/
theorem widen_vector_kind_comm (a b : eval_Kind) :
    widen_vector_kind a b = widen_vector_kind b a := by
  cases a <;> cases b <;> rfl

/-- `widen_vector_kind` is idempotent for all `a : eval_Kind` (including `.NULL`). -/
theorem widen_vector_kind_idem (a : eval_Kind) :
    widen_vector_kind a a = Result.ok (a, true) := by
  cases a <;> rfl

/-- `widen_vector_kind` forms an associative join-semilattice on non-NULL kinds
    (`BOOL < INT < FLOAT < STRING`) where `kindRank` of the join is `max (kindRank a) (kindRank b)`. -/
theorem widen_vector_kind_lattice_laws (a b c : eval_Kind)
    (ha : a ≠ .NULL) (hb : b ≠ .NULL) (hc : c ≠ .NULL) :
    ∃ ab bc abc1 abc2 : eval_Kind,
      widen_vector_kind a b = Result.ok (ab, true) ∧
      widen_vector_kind b c = Result.ok (bc, true) ∧
      widen_vector_kind ab c = Result.ok (abc1, true) ∧
      widen_vector_kind a bc = Result.ok (abc2, true) ∧
      abc1 = abc2 ∧
      kindRank ab = max (kindRank a) (kindRank b) := by
  cases a <;> cases b <;> cases c <;>
    first | contradiction | exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `widen_vector_kind` rejects mixing `.NULL` with any non-`.NULL` kind in either order. -/
theorem widen_vector_kind_null_incompatible (a : eval_Kind) (ha : a ≠ .NULL) :
    widen_vector_kind a .NULL = Result.ok (.NULL, false) ∧
    widen_vector_kind .NULL a = Result.ok (.NULL, false) := by
  cases a
  · exact absurd rfl ha
  all_goals exact ⟨rfl, rfl⟩

private theorem lastDotBefore_lt {s : Array UInt8} {k idx : Nat}
    (h : lastDotBefore s k = some idx) :
    idx < k ∧ idx < s.size ∧ ∃ hlt : idx < s.size, s[idx]'hlt = (46 : UInt8) := by
  induction k with
  | zero => simp [lastDotBefore] at h
  | succ k ih =>
    unfold lastDotBefore at h
    split at h
    · rename_i hks
      split at h
      · rename_i heq
        injection h with hEq
        subst hEq
        exact ⟨Nat.lt_succ_self _, hks, hks, beq_iff_eq.mp heq⟩
      · obtain ⟨h1, h2, h3⟩ := ih h
        exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

private theorem lastDotBefore_none_no_dot {s : Array UInt8} {k : Nat}
    (h : lastDotBefore s k = none) :
    ∀ j, j < k → (hj : j < s.size) → s[j]'hj ≠ (46 : UInt8) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    unfold lastDotBefore at h
    intro j hj hjs
    split at h
    · rename_i hks
      split at h
      · simp at h
      · rename_i hne
        by_cases hjk : j = k
        · subst hjk
          intro heq
          exact hne (beq_iff_eq.mpr heq)
        · exact ih h j (by omega) hjs
    · rename_i hks
      have : j < k := by omega
      exact ih h j this hjs

private theorem lastDotBefore_some_no_later_dot {s : Array UInt8} {k idx : Nat}
    (h : lastDotBefore s k = some idx) :
    ∀ j, idx < j → j < k → (hj : j < s.size) → s[j]'hj ≠ (46 : UInt8) := by
  induction k with
  | zero => simp [lastDotBefore] at h
  | succ k ih =>
    unfold lastDotBefore at h
    intro j hj1 hj2 hjs
    split at h
    · rename_i hks
      split at h
      · injection h with hEq
        omega
      · rename_i hne
        by_cases hjk : j = k
        · subst hjk
          intro heq
          exact hne (beq_iff_eq.mpr heq)
        · exact ih h j hj1 (by omega) hjs
    · exact ih h j hj1 (by omega) hjs

private theorem odinStringLastIndexAux_dot_eq (s : Array UInt8) (k : Nat) :
    odinStringLastIndexAux s #[46] k =
      match lastDotBefore s k with
      | some idx => Int64.ofNat idx
      | none => -1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold odinStringLastIndexAux lastDotBefore
    have hmatch : odinStringMatchAt s #[46] k (#[46] : Array UInt8).size =
        if h : k < s.size then s[k] == (46 : UInt8) else false := by
      have hsz : (#[46] : Array UInt8).size = 1 := rfl
      rw [hsz]
      unfold odinStringMatchAt
      by_cases hks : k < s.size
      · simp only [Nat.add_zero, hks, ↓reduceDIte]
        unfold odinStringMatchAt
        by_cases heq : s[k] == (46 : UInt8)
        · simp [heq]
        · simp [heq]
      · simp [Nat.add_zero, hks]
    rw [hmatch]
    by_cases hks : k < s.size
    · simp only [hks, ↓reduceDIte]
      by_cases heq : s[k] == (46 : UInt8)
      · simp [heq]
      · simp [heq, ih]
    · simp [hks, ih]

private theorem odinStringLastIndex_dot_eq (s : OdinString)
    (hsize : (s.size : Int) ≤ i64MaxInt) :
    odinStringLastIndex s #[46] =
      Result.ok (match lastDot s with | some idx => Int64.ofNat idx | none => -1) := by
  unfold odinStringLastIndex lastDot
  have hnotgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hnotgt, ↓reduceIte]
  have hsub1 : (#[46] : Array UInt8).size = 1 := rfl
  by_cases hs0 : s.size = 0
  · simp [hsub1, hs0, lastDotBefore]
  · have hnotgt2 : ¬ ((#[46] : Array UInt8).size > s.size) := by omega
    have hne0 : ((#[46] : Array UInt8).size == 0) = false := rfl
    simp only [hne0, Bool.false_eq_true, hnotgt2, ↓reduceIte]
    have hlen : s.size - (#[46] : Array UInt8).size + 1 = s.size := by omega
    rw [hlen, odinStringLastIndexAux_dot_eq]

/-- `eval_last_segment` returns the exact suffix strictly after the last `'.'`,
    or `name` unchanged if no `'.'` occurs. -/
theorem eval_last_segment_exact (name : OdinString)
    (hsize : (name.size : Int) ≤ i64MaxInt) :
    eval_last_segment name = Result.ok (expectedLastSegment name) := by
  unfold eval_last_segment expectedLastSegment
  rw [odinStringLastIndex_dot_eq name hsize, result_bind_ok]
  cases hdot : lastDot name with
  | none =>
    simp only [show ¬ ((-1 : I64) ≥ (0 : I64)) by decide, ↓reduceIte, pure]
  | some idx =>
    obtain ⟨_, hlt, _⟩ := lastDotBefore_lt hdot
    have hidx_fit : (idx : Int) ≤ i64MaxInt := by omega
    have hidx_toInt : (Int64.ofNat idx).toInt = (idx : Int) := i64_ofNat_toInt hidx_fit
    have hge : Int64.ofNat idx ≥ (0 : I64) :=
      Int64.le_iff_toInt_le.mpr (by rw [hidx_toInt]; simp)
    simp only [hge, ↓reduceIte]
    rw [sliceLen_eq hsize, result_bind_ok]
    have h1 : (1 : I64).toInt = 1 := by decide
    have hadd_toInt : (Int64.ofNat idx + (1 : I64)).toInt = (idx : Int) + 1 := by
      have h := i64_add_toInt_of_range (a := Int64.ofNat idx) (b := (1 : I64))
        (by rw [hidx_toInt, h1]; omega)
        (by rw [hidx_toInt, h1]; unfold i64MaxInt at hsize; omega)
      rw [h, hidx_toInt, h1]
    have hlen_toInt : (Int64.ofInt (name.size : Int)).toInt = (name.size : Int) := by
      apply Int64.toInt_ofInt_of_le
      · omega
      · unfold i64MaxInt at hsize; omega
    rw [sliceSub_eq (by rw [hadd_toInt]; omega) (by rw [hadd_toInt, hlen_toInt]; omega)
      (by rw [hlen_toInt]; omega)]
    congr 2
    · rw [hadd_toInt]; omega
    · rw [hlen_toInt]; omega

/-- If `name` contains no `'.'` byte, `eval_last_segment` returns `name` unchanged. -/
theorem eval_last_segment_no_dot (name : OdinString)
    (hsize : (name.size : Int) ≤ i64MaxInt)
    (hnodot : ∀ i (hi : i < name.size), name[i]'hi ≠ (46 : UInt8)) :
    eval_last_segment name = Result.ok name := by
  rw [eval_last_segment_exact name hsize]
  unfold expectedLastSegment
  cases hdot : lastDot name with
  | none => rfl
  | some idx =>
    obtain ⟨_, hlt, hlt', heq⟩ := lastDotBefore_lt hdot
    exact absurd heq (hnodot idx hlt')

/-- The result of `eval_last_segment` contains no `'.'`, and `eval_last_segment` is idempotent. -/
theorem eval_last_segment_idempotent (name : OdinString)
    (hsize : (name.size : Int) ≤ i64MaxInt) :
    (∀ i (hi : i < (expectedLastSegment name).size),
      (expectedLastSegment name)[i]'hi ≠ (46 : UInt8)) ∧
    (eval_last_segment name >>= eval_last_segment) = eval_last_segment name := by
  have hnodot : ∀ i (hi : i < (expectedLastSegment name).size),
      (expectedLastSegment name)[i]'hi ≠ (46 : UInt8) := by
    unfold expectedLastSegment
    cases hdot : lastDot name with
    | none =>
      intro i hi
      exact lastDotBefore_none_no_dot hdot i hi hi
    | some idx =>
      intro i hi
      obtain ⟨_, hlt, _⟩ := lastDotBefore_lt hdot
      rw [Array.getElem_extract]
      have hidx_i : idx + 1 + i < name.size := by
        rw [Array.size_extract] at hi
        omega
      exact lastDotBefore_some_no_later_dot hdot (idx + 1 + i) (by omega) hidx_i hidx_i
  have hsize_seg : ((expectedLastSegment name).size : Int) ≤ i64MaxInt := by
    unfold expectedLastSegment
    cases hdot : lastDot name with
    | none => exact hsize
    | some idx =>
      rw [Array.size_extract]
      omega
  refine ⟨hnodot, ?_⟩
  rw [eval_last_segment_exact name hsize, result_bind_ok]
  exact eval_last_segment_no_dot (expectedLastSegment name) hsize_seg hnodot

private theorem sliceLoopAux_ref_reads (refs : Array OdinString) (name short : OdinString)
    (i : Nat) (hsize : (refs.size : Int) ≤ i64MaxInt) :
    sliceLoopAux refs i short
      (fun (r : OdinString) (_ : I64) (st : OdinString) => do
        let mut short : OdinString := st
        if ((r == name) || (r == short)) then do
          return LoopStep.ret true
        return LoopStep.cont short) =
    if (refs.toList.drop i).any (fun r => r == name || r == short) then
      Result.ok (LoopOut.ret true)
    else
      Result.ok (LoopOut.done short) := by
  unfold sliceLoopAux
  by_cases hi : i < refs.size
  · simp only [hi, ↓reduceDIte]
    have hdrop : refs.toList.drop i = refs[i] :: refs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hi])]
      rfl
    rw [hdrop, List.any_cons]
    by_cases hmatch : (refs[i] == name || refs[i] == short) = true
    · simp only [hmatch, Bool.true_or, ↓reduceIte, result_pure, result_bind_ok]
    · have hfalse : (refs[i] == name || refs[i] == short) = false := by
        cases hc : (refs[i] == name || refs[i] == short)
        · rfl
        · exact absurd hc hmatch
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Bool.false_or, result_pure, result_bind_ok]
      exact sliceLoopAux_ref_reads refs name short (i + 1) hsize
  · simp only [hi, ↓reduceDIte]
    have hdrop : refs.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [hdrop]
termination_by refs.size - i

/-- Empty `refs` is a wildcard that reads every column. -/
theorem ref_reads_empty_all (name : OdinString) :
    ref_reads #[] name = Result.ok true := by
  unfold ref_reads
  have hlen : sliceLen (#[] : Array OdinString) = Result.ok (0 : I64) := by
    unfold sliceLen
    have h : ¬ ((0 : Int) > i64MaxInt) := by decide
    simp [h]
  rw [hlen, result_bind_ok]
  rfl

/-- `ref_reads` matches the exact specification `expectedRefReads` for all valid `refs` and `name`. -/
theorem ref_reads_exact (refs : OdinSlice OdinString) (name : OdinString)
    (hrefs : (refs.size : Int) ≤ i64MaxInt)
    (hname : (name.size : Int) ≤ i64MaxInt) :
    ref_reads refs name = Result.ok (expectedRefReads refs name) := by
  unfold ref_reads expectedRefReads
  rw [sliceLen_eq hrefs, result_bind_ok]
  by_cases hempty : refs.size = 0
  · simp [hempty, result_pure]
  · have hne : ¬ (Int64.ofInt (refs.size : Int) == (0 : I64)) = true := by
      intro hc
      have heq : Int64.ofInt (refs.size : Int) = (0 : I64) := beq_iff_eq.mp hc
      have hti : (Int64.ofInt (refs.size : Int)).toInt = (0 : I64).toInt := congrArg Int64.toInt heq
      rw [Int64.toInt_ofInt_of_le (by omega) (by unfold i64MaxInt at hrefs; omega)] at hti
      have h0 : (0 : I64).toInt = 0 := by decide
      rw [h0] at hti
      omega
    have hsz0 : (refs.size == 0) = false := beq_false_of_ne hempty
    simp only [hne, ↓reduceIte, hsz0, Bool.false_eq_true]
    rw [eval_last_segment_exact name hname, result_bind_ok]
    unfold sliceLoop
    simp only [show ¬ ((refs.size : Int) > i64MaxInt) by omega, ↓reduceIte]
    rw [sliceLoopAux_ref_reads refs name (expectedLastSegment name) 0 hrefs]
    simp only [List.drop_zero]
    by_cases hany : refs.toList.any (fun r => r == name || r == expectedLastSegment name) = true
    · simp only [hany, ↓reduceIte, result_bind_ok, result_pure]
    · have hfalse : refs.toList.any (fun r => r == name || r == expectedLastSegment name) = false := by
        cases hc : refs.toList.any (fun r => r == name || r == expectedLastSegment name)
        · rfl
        · exact absurd hc hany
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]

/-- Concrete golden vectors verifying qualified and bare column matching in `ref_reads`. -/
theorem ref_reads_golden_vectors :
    ref_reads #[strId] strUsersId = Result.ok true ∧
    ref_reads #[strUsersId] strUsersId = Result.ok true ∧
    ref_reads #[strOrdersId] strUsersId = Result.ok false ∧
    ref_reads #[strAB] strCAB = Result.ok false ∧
    ref_reads #[strB] strCAB = Result.ok true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ref_reads_exact _ _ (by decide) (by decide)]; decide
  · rw [ref_reads_exact _ _ (by decide) (by decide)]; decide
  · rw [ref_reads_exact _ _ (by decide) (by decide)]; decide
  · rw [ref_reads_exact _ _ (by decide) (by decide)]; decide
  · rw [ref_reads_exact _ _ (by decide) (by decide)]; decide

end TinyQueryVerified.Stage20ColumnsProof
