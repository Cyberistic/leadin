import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24JsonScanCaptured
import TinyQueryVerified.Stage24JsonScanSpec

open LeadinTrusted
open TinyQueryVerified.Stage24JsonScanCaptured
open TinyQueryVerified.Stage24JsonScanSpec

namespace TinyQueryVerified.Stage24JsonScanProof

/-! ## Shared Helpers -/

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at hmax
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem sliceLen_ok {α : Type} (s : Array α) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]

private theorem sliceGet_of_nat {α : Type} {s : Array α} {idx : Nat}
    (hlt : idx < s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt (idx : Int)) = Result.ok (s[idx]'hlt) := by
  unfold sliceGet
  have hti : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
  have hnn : ¬ ((Int64.ofInt (idx : Int)).toInt < 0) := by omega
  have hnat : (Int64.ofInt (idx : Int)).toInt.toNat = idx := by omega
  simp only [hnn, ↓reduceDIte, hnat, hlt]

/-! ## 1. `merge_shape` Semilattice Laws -/

theorem merge_shape_semilattice :
    (∀ a b, merge_shape a b = Result.ok (mergeShapeSpec a b)) ∧
    (∀ x, mergeShapeSpec .Empty x = x ∧ mergeShapeSpec x .Empty = x) ∧
    (∀ x, mergeShapeSpec .Mixed x = .Mixed ∧ mergeShapeSpec x .Mixed = .Mixed) ∧
    (∀ x, mergeShapeSpec x x = x) ∧
    (∀ a b, mergeShapeSpec a b = mergeShapeSpec b a) ∧
    (∀ a b c, mergeShapeSpec (mergeShapeSpec a b) c = mergeShapeSpec a (mergeShapeSpec b c)) ∧
    (mergeShapeSpec .Scalar .Json = .Mixed) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro a b; cases a <;> cases b <;> rfl
  · intro x; cases x <;> exact ⟨rfl, rfl⟩
  · intro x; cases x <;> exact ⟨rfl, rfl⟩
  · intro x; cases x <;> rfl
  · intro a b; cases a <;> cases b <;> rfl
  · intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-! ## 2. `promote` Type-Promotion Lattice Laws -/

theorem promote_exact_and_invariants :
    (∀ k n, promote k n = Result.ok (promoteSpec k n)) ∧
    (∀ x, promoteSpec .NULL x = (x, false) ∧ promoteSpec x .NULL = (x, false)) ∧
    (∀ x, promoteSpec x x = (x, false)) ∧
    (promoteSpec .INT .FLOAT = (.FLOAT, false) ∧ promoteSpec .FLOAT .INT = (.FLOAT, false)) ∧
    (∀ a b, (promoteSpec a b).2 = (promoteSpec b a).2) ∧
    (∀ a b, (promoteSpec a b).2 = false ↔
      (a = .NULL ∨ b = .NULL ∨ a = b ∨ (a = .INT ∧ b = .FLOAT) ∨ (a = .FLOAT ∧ b = .INT))) ∧
    (∀ a b c,
      (promoteSpec a b).2 = false →
      (promoteSpec (promoteSpec a b).1 c).2 = false →
      (promoteSpec b c).2 = false ∧
      promoteSpec (promoteSpec a b).1 c = promoteSpec a (promoteSpec b c).1) := by
  refine ⟨?_, ?_, ?_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro k n; cases k <;> cases n <;> rfl
  · intro x; cases x <;> exact ⟨rfl, rfl⟩
  · intro x; cases x <;> rfl
  · intro a b; cases a <;> cases b <;> rfl
  · intro a b; cases a <;> cases b <;> decide
  · intro a b c hab habc; cases a <;> cases b <;> cases c <;> simp_all [promoteSpec]

/-! ## 3. `starts_object` Exactness & Invariants -/

private theorem starts_object_loop_exact (src : OdinString) (hmax : (src.size : Int) ≤ i64MaxInt) :
    ∀ (rem idx : Nat),
      idx + rem = src.size →
      @rangeLoopNat Unit OdinBool (idx : Int) rem ()
        (fun (i : I64) (__bst_2 : Unit) => do
          let __sw_3 : U8 := (← sliceGet src i)
          if ((__sw_3 == (32 : U8)) || (__sw_3 == (9 : U8)) || (__sw_3 == (10 : U8)) || (__sw_3 == (13 : U8))) then do
            pure ()
          else do
            return LoopStep.ret ((← sliceGet src i) == (123 : U8))
          return LoopStep.cont ()) =
      match startsObjectList (src.toList.drop idx) with
      | true  => Result.ok (LoopOut.ret true)
      | false =>
        if (src.toList.drop idx).all isJsonWs then Result.ok (LoopOut.done ())
        else Result.ok (LoopOut.ret false) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum
    have hidx : idx = src.size := by omega
    subst hidx
    unfold rangeLoopNat
    have hdrop : src.toList.drop src.size = [] := by
      rw [List.drop_eq_nil_iff, Array.length_toList]
      exact Nat.le_refl _
    rw [hdrop]
    rfl
  | succ k ih =>
    intro idx hsum
    have hlt : idx < src.size := by omega
    have hdrop : src.toList.drop idx = src[idx] :: src.toList.drop (idx + 1) := by
      rw [← Array.getElem_toList hlt]
      exact List.drop_eq_getElem_cons (by simpa [Array.length_toList] using hlt)
    unfold rangeLoopNat
    have hg : sliceGet src (Int64.ofInt (idx : Int)) = Result.ok (src[idx]'hlt) :=
      sliceGet_of_nat hlt hmax
    rw [hdrop, startsObjectList, List.all_cons]
    cases hws : isJsonWs src[idx]
    · have hws' : ((src[idx] == (32 : U8)) || (src[idx] == (9 : U8)) ||
          (src[idx] == (10 : U8)) || (src[idx] == (13 : U8))) = false := hws
      have hstep : (do
          let __sw_3 : U8 := (← sliceGet src (Int64.ofInt (idx : Int)))
          if ((__sw_3 == (32 : U8)) || (__sw_3 == (9 : U8)) || (__sw_3 == (10 : U8)) || (__sw_3 == (13 : U8))) then do
            pure ()
          else do
            return LoopStep.ret ((← sliceGet src (Int64.ofInt (idx : Int))) == (123 : U8))
          return LoopStep.cont ()) = Result.ok (LoopStep.ret (src[idx] == (123 : U8))) := by
        rw [hg, result_bind_ok]
        dsimp only
        rw [hws']
        simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
      rw [hstep, result_bind_ok]
      cases hbr : (src[idx] == (123 : U8)) <;> simp
    · have hws' : ((src[idx] == (32 : U8)) || (src[idx] == (9 : U8)) ||
          (src[idx] == (10 : U8)) || (src[idx] == (13 : U8))) = true := hws
      have hstep : (do
          let __sw_3 : U8 := (← sliceGet src (Int64.ofInt (idx : Int)))
          if ((__sw_3 == (32 : U8)) || (__sw_3 == (9 : U8)) || (__sw_3 == (10 : U8)) || (__sw_3 == (13 : U8))) then do
            pure ()
          else do
            return LoopStep.ret ((← sliceGet src (Int64.ofInt (idx : Int))) == (123 : U8))
          return LoopStep.cont ()) = Result.ok (LoopStep.cont ()) := by
        rw [hg, result_bind_ok]
        dsimp only
        rw [hws']
        simp only [↓reduceIte, result_pure]
      rw [hstep, result_bind_ok]
      dsimp only
      have hinc : (idx : Int) + 1 = ((idx + 1 : Nat) : Int) := by omega
      rw [hinc, ih (idx + 1) (by omega)]
      simp only [Bool.true_and, ↓reduceIte]

private theorem starts_object_ok_exact (src : OdinString) (hmax : (src.size : Int) ≤ i64MaxInt) :
    starts_object src = Result.ok (startsObjectSpec src) := by
  unfold starts_object startsObjectSpec
  rw [sliceLen_ok src hmax, result_bind_ok]
  unfold rangeLoop
  have h0 : (0 : I64).toInt = 0 := rfl
  have hsz : (Int64.ofInt (src.size : Int)).toInt = (src.size : Int) := int64_toInt_ofInt_nat hmax
  rw [h0, hsz]
  by_cases hpos : 0 < src.size
  · have hlt : (0 : Int) < (src.size : Int) := by omega
    simp only [hlt, ↓reduceIte, Int.sub_zero, Int.toNat_natCast]
    have hloop := starts_object_loop_exact src hmax src.size 0 (by omega)
    rw [List.drop_zero] at hloop
    change (do
      let __do_lift ← rangeLoopNat ((0 : Nat) : Int) src.size () _
      match __do_lift with
      | LoopOut.ret __lret_4 => pure __lret_4
      | LoopOut.done _ => pure false) = _
    rw [hloop]
    cases hres : startsObjectList src.toList
    · simp only
      cases hall : src.toList.all isJsonWs <;> rfl
    · rfl
  · have heq : src.size = 0 := by omega
    have hlt : ¬ ((0 : Int) < (src.size : Int)) := by omega
    have hnil : src.toList = [] := by
      cases h : src.toList with
      | nil => rfl
      | cons x xs =>
        have : src.toList.length = src.size := Array.length_toList
        rw [h] at this; simp at this; omega
    simp only [hlt, ↓reduceIte, hnil, startsObjectList, result_bind_ok, result_pure]

private theorem startsObjectList_append_ws (ws xs : List U8) (hws : ws.all isJsonWs = true) :
    startsObjectList (ws ++ xs) = startsObjectList xs := by
  induction ws with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hws
    simp only [List.cons_append, startsObjectList, hws.1, ↓reduceIte]
    exact ih hws.2

private theorem startsObjectList_iff_exists (xs : List U8) :
    startsObjectList xs = true ↔
      ∃ (idx : Nat) (hidx : idx < xs.length),
        (∀ j (hj : j < idx), isJsonWs (xs[j]'(Nat.lt_trans hj hidx)) = true) ∧
        xs[idx]'hidx = (123 : U8) := by
  induction xs with
  | nil =>
    simp [startsObjectList]
  | cons b bs ih =>
    unfold startsObjectList
    cases hws : isJsonWs b
    · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
      constructor
      · intro hb
        refine ⟨0, by simp, fun j hj => by omega, hb⟩
      · rintro ⟨idx, hidx, hall, hbr⟩
        cases idx with
        | zero => exact hbr
        | succ m =>
          have h0 := hall 0 (by omega)
          simp only [List.getElem_cons_zero] at h0
          rw [hws] at h0
          exact absurd h0 (by decide)
    · simp only [↓reduceIte, ih]
      constructor
      · rintro ⟨idx, hidx, hall, hbr⟩
        refine ⟨idx + 1, by simp; omega, ?_, hbr⟩
        intro j hj
        cases j with
        | zero => exact hws
        | succ m => exact hall m (by omega)
      · rintro ⟨idx, hidx, hall, hbr⟩
        cases idx with
        | zero =>
          simp only [List.getElem_cons_zero] at hbr
          rw [hbr] at hws
          exact absurd hws (by decide)
        | succ m =>
          refine ⟨m, by simp at hidx; omega, ?_, hbr⟩
          intro j hj
          exact hall (j + 1) (by omega)

theorem starts_object_exact_and_invariants :
    (∀ (src : OdinString), (src.size : Int) ≤ i64MaxInt →
      starts_object src = Result.ok (startsObjectSpec src)) ∧
    (∀ (src : OdinString),
      startsObjectSpec src = true ↔
        ∃ (idx : Nat) (hidx : idx < src.size),
          (∀ j (hj : j < idx), isJsonWs (src[j]'(Nat.lt_trans hj hidx)) = true) ∧
          src[idx]'hidx = (123 : U8)) ∧
    (∀ (ws src : OdinString),
      ws.toList.all isJsonWs = true →
      startsObjectSpec (ws ++ src) = startsObjectSpec src) ∧
    (starts_object #[] = Result.ok false) := by
  refine ⟨starts_object_ok_exact, ?_, ?_, ?_⟩
  · intro src
    unfold startsObjectSpec
    rw [startsObjectList_iff_exists]
    constructor
    · rintro ⟨idx, hidx, hall, hbr⟩
      have hidx' : idx < src.size := by simpa [Array.length_toList] using hidx
      refine ⟨idx, hidx', ?_, ?_⟩
      · intro j hj
        have := hall j hj
        simpa [Array.getElem_toList] using this
      · simpa [Array.getElem_toList] using hbr
    · rintro ⟨idx, hidx, hall, hbr⟩
      have hidx' : idx < src.toList.length := by simpa [Array.length_toList] using hidx
      refine ⟨idx, hidx', ?_, ?_⟩
      · intro j hj
        have := hall j hj
        simpa [Array.getElem_toList] using this
      · simpa [Array.getElem_toList] using hbr
  · intro ws src hws
    unfold startsObjectSpec
    rw [Array.toList_append]
    exact startsObjectList_append_ws ws.toList src.toList hws
  · exact starts_object_ok_exact #[] (by decide)

/-! ## 4. `scan` and `nesting_exceeds` Exactness & Invariants -/

private theorem scanStray_fields (lines : Bool) (depth : I64) (c : U8) (sc : Scan) :
    let sc1 : Scan :=
      if depth == (if lines then (0 : I64) else (1 : I64)) then
        if c == (32 : U8) || c == (9 : U8) || c == (10 : U8) || c == (13 : U8) || c == (123 : U8) then sc
        else if c == (44 : U8) || c == (93 : U8) then
          if lines then { sc with stray := true } else sc
        else { sc with stray := true }
      else sc
    sc1.ends = sc.ends ∧ sc1.lines = sc.lines := by
  dsimp only
  cases h1 : (depth == (if lines then (0 : I64) else (1 : I64)))
  · simp [Bool.false_eq_true]
  · simp only [↓reduceIte]
    cases h2 : (c == (32 : U8) || c == (9 : U8) || c == (10 : U8) || c == (13 : U8) || c == (123 : U8))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h3 : (c == (44 : U8) || c == (93 : U8))
      · simp [Bool.false_eq_true]
      · simp only [↓reduceIte]; cases lines <;> simp
    · simp

private theorem scanStepSpec_ends_size_le (limit stop_after : I64) (lines : Bool)
    (idx : Nat) (c : U8) (st st' : ScanState)
    (hstep : scanStepSpec limit stop_after lines idx c st = Sum.inr st') :
    st'.sc.ends.size ≤ st.sc.ends.size + 1 ∧ st'.sc.lines = st.sc.lines := by
  unfold scanStepSpec at hstep
  dsimp only at hstep
  cases hin : st.in_string
  · simp only [hin, Bool.false_eq_true, ↓reduceIte] at hstep
    have hsc1 := scanStray_fields lines st.depth c st.sc
    dsimp only at hsc1
    generalize hsc1_eq : (if (st.depth == if lines = true then (0 : I64) else (1 : I64)) = true then
          if (c == (32 : U8) || c == (9 : U8) || c == (10 : U8) || c == (13 : U8) || c == (123 : U8)) = true then st.sc
          else if (c == (44 : U8) || c == (93 : U8)) = true then if lines = true then { st.sc with stray := true } else st.sc
          else { st.sc with stray := true }
        else st.sc) = sc1 at hstep hsc1
    cases hq : (c == (34 : U8))
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hob : (c == (91 : U8) || c == (123 : U8))
      · simp only [hob, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hcb : (c == (125 : U8))
        · simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hrb : (c == (93 : U8))
          · simp only [hrb, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hstep; subst hstep
            exact ⟨by rw [hsc1.1]; omega, hsc1.2⟩
          · simp only [hrb, ↓reduceIte, Sum.inr.injEq] at hstep; subst hstep
            exact ⟨by rw [hsc1.1]; omega, hsc1.2⟩
        · simp only [hcb, ↓reduceIte] at hstep
          cases hd : (st.depth == (if lines = true then (0 : I64) else (1 : I64)) + (1 : I64))
          · simp only [hd, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hstep; subst hstep
            exact ⟨by rw [hsc1.1]; omega, hsc1.2⟩
          · simp only [hd, ↓reduceIte] at hstep
            cases hstop : (stop_after > (0 : I64) &&
                decide (Int64.ofInt ((sc1.ends.push (Int64.ofInt (idx : Int) + (1 : I64))).size : Int) ≥ stop_after))
            · simp only [hstop, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hstep; subst hstep
              exact ⟨by simp [hsc1.1], hsc1.2⟩
            · simp only [hstop, ↓reduceIte] at hstep; cases hstep
      · simp only [hob, ↓reduceIte] at hstep
        cases h1 : (c == (91 : U8) && st.depth == (0 : I64))
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hstep
          cases h2 : (c == (123 : U8) && st.depth == (0 : I64) && !lines)
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hdeep : st.depth + (1 : I64) > limit
            · simp only [hdeep, ↓reduceIte] at hstep; cases hstep
            · simp only [hdeep, ↓reduceIte, Sum.inr.injEq] at hstep; subst hstep
              cases (c == (123 : U8) && st.depth + (1 : I64) == (if lines = true then (0 : I64) else (1 : I64)) + (1 : I64) && sc1.ends.size == 0) <;>
                simp [hsc1.1, hsc1.2]
          · simp only [h2, ↓reduceIte] at hstep; cases hstep
        · simp only [h1, ↓reduceIte] at hstep
          by_cases hdeep : st.depth + (1 : I64) > limit
          · simp only [hdeep, ↓reduceIte] at hstep; cases hstep
          · simp only [hdeep, ↓reduceIte, Sum.inr.injEq] at hstep; subst hstep
            cases lines <;> simp [hsc1.1, hsc1.2]
    · simp only [hq, ↓reduceIte, Sum.inr.injEq] at hstep; subst hstep
      exact ⟨by rw [hsc1.1]; omega, hsc1.2⟩
  · simp only [hin, ↓reduceIte, Sum.inr.injEq] at hstep
    subst hstep
    cases hesc : st.escaped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hbs : (c == (92 : U8))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hq : (c == (34 : U8)) <;> simp
      · simp
    · simp

private theorem scanStepSpec_inl_bounds (limit stop_after : I64) (lines : Bool)
    (idx : Nat) (c : U8) (st : ScanState) (scOut : Scan)
    (hstep : scanStepSpec limit stop_after lines idx c st = Sum.inl scOut) :
    scOut.ends.size ≤ st.sc.ends.size + 1 ∧ scOut.lines = st.sc.lines := by
  unfold scanStepSpec at hstep
  dsimp only at hstep
  cases hin : st.in_string
  · simp only [hin, Bool.false_eq_true, ↓reduceIte] at hstep
    have hsc1 := scanStray_fields lines st.depth c st.sc
    dsimp only at hsc1
    generalize hsc1_eq : (if (st.depth == if lines = true then (0 : I64) else (1 : I64)) = true then
          if (c == (32 : U8) || c == (9 : U8) || c == (10 : U8) || c == (13 : U8) || c == (123 : U8)) = true then st.sc
          else if (c == (44 : U8) || c == (93 : U8)) = true then if lines = true then { st.sc with stray := true } else st.sc
          else { st.sc with stray := true }
        else st.sc) = sc1 at hstep hsc1
    cases hq : (c == (34 : U8))
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hob : (c == (91 : U8) || c == (123 : U8))
      · simp only [hob, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hcb : (c == (125 : U8))
        · simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hrb : (c == (93 : U8))
          · simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
          · simp only [hrb, ↓reduceIte] at hstep; cases hstep
        · simp only [hcb, ↓reduceIte] at hstep
          cases hd : (st.depth == (if lines = true then (0 : I64) else (1 : I64)) + (1 : I64))
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
          · simp only [hd, ↓reduceIte] at hstep
            cases hstop : (stop_after > (0 : I64) &&
                decide (Int64.ofInt ((sc1.ends.push (Int64.ofInt (idx : Int) + (1 : I64))).size : Int) ≥ stop_after))
            · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
            · simp only [hstop, ↓reduceIte, Sum.inl.injEq] at hstep; subst hstep
              exact ⟨by simp [hsc1.1], hsc1.2⟩
      · simp only [hob, ↓reduceIte] at hstep
        cases h1 : (c == (91 : U8) && st.depth == (0 : I64))
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hstep
          cases h2 : (c == (123 : U8) && st.depth == (0 : I64) && !lines)
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hdeep : st.depth + (1 : I64) > limit
            · simp only [hdeep, ↓reduceIte, Sum.inl.injEq] at hstep; subst hstep
              exact ⟨by rw [hsc1.1]; omega, hsc1.2⟩
            · simp only [hdeep, ↓reduceIte] at hstep; cases hstep
          · simp only [h2, ↓reduceIte, Sum.inl.injEq] at hstep; subst hstep
            exact ⟨by rw [hsc1.1]; omega, hsc1.2⟩
        · simp only [h1, ↓reduceIte] at hstep
          by_cases hdeep : st.depth + (1 : I64) > limit
          · simp only [hdeep, ↓reduceIte, Sum.inl.injEq] at hstep; subst hstep
            cases lines <;> simp [hsc1.1, hsc1.2]
          · simp only [hdeep, ↓reduceIte] at hstep; cases hstep
    · simp only [hq, ↓reduceIte] at hstep; cases hstep
  · simp only [hin, ↓reduceIte] at hstep; cases hstep

private theorem scanListSpec_bounds (limit stop_after : I64) (lines : Bool) :
    ∀ (idx : Nat) (cs : List U8) (st : ScanState),
      (scanListSpec limit stop_after lines idx cs st).ends.size ≤ st.sc.ends.size + cs.length ∧
      (scanListSpec limit stop_after lines idx cs st).lines = st.sc.lines := by
  intro idx cs
  induction cs generalizing idx with
  | nil => intro st; exact ⟨by simp [scanListSpec], rfl⟩
  | cons c cs ih =>
    intro st
    unfold scanListSpec
    cases hstep : scanStepSpec limit stop_after lines idx c st with
    | inl scOut =>
      have hb := scanStepSpec_inl_bounds limit stop_after lines idx c st scOut hstep
      exact ⟨by simp; omega, hb.2⟩
    | inr st' =>
      have hb := scanStepSpec_ends_size_le limit stop_after lines idx c st st' hstep
      have hr := ih (idx + 1) st'
      exact ⟨by simp; omega, by rw [hr.2, hb.2]⟩

private theorem scan_body_exact (src : OdinString) (limit stop_after : I64) (lines : Bool)
    (idx : Nat) (hlt : idx < src.size) (hmax : (src.size : Int) ≤ i64MaxInt)
    (st : ScanState) (hends : st.sc.ends.size ≤ idx) :
    let rl : I64 := if lines then (0 : I64) else (1 : I64)
    (fun (i : I64) (__bst_12 : I64 × OdinBool × OdinBool × I64 × Scan) => do
      let (__bst_12_depth, __bst_12_escaped, __bst_12_in_string, __bst_12_record_level, __bst_12_sc) := __bst_12
      let mut depth : I64 := __bst_12_depth
      let mut escaped : OdinBool := __bst_12_escaped
      let mut in_string : OdinBool := __bst_12_in_string
      let mut record_level : I64 := __bst_12_record_level
      let mut sc : Scan := __bst_12_sc
      let __init_13 : U8 := (← sliceGet src i)
      let mut c : U8 := __init_13
      if in_string then do
        if escaped then do
          let __asgn_14 : OdinBool := false
          escaped := __asgn_14
        else do
          if (c == (92 : U8)) then do
            let __asgn_15 : OdinBool := true
            escaped := __asgn_15
          else do
            if (c == (34 : U8)) then do
              let __asgn_16 : OdinBool := false
              in_string := __asgn_16
        return LoopStep.cont (depth, escaped, in_string, record_level, sc)
      if (depth == record_level) then do
        let __sw_17 : U8 := c
        if ((__sw_17 == (32 : U8)) || (__sw_17 == (9 : U8)) || (__sw_17 == (10 : U8)) || (__sw_17 == (13 : U8)) || (__sw_17 == (123 : U8))) then do
          pure ()
        else if ((__sw_17 == (44 : U8)) || (__sw_17 == (93 : U8))) then do
          if lines then do
            let __asgn_18 : OdinBool := true
            sc := ({ sc with stray := __asgn_18 } : Scan)
        else do
          let __asgn_19 : OdinBool := true
          sc := ({ sc with stray := __asgn_19 } : Scan)
      let __sw_20 : U8 := c
      if ((__sw_20 == (34 : U8))) then do
        let __asgn_21 : OdinBool := true
        in_string := __asgn_21
      else if ((__sw_20 == (91 : U8)) || (__sw_20 == (123 : U8))) then do
        if ((c == (91 : U8)) && (depth == (0 : I64))) then do
          if lines then do
            let __asgn_22 : OdinBool := true
            sc := ({ sc with stray := __asgn_22 } : Scan)
          else do
            let __asgn_23 : OdinBool := true
            sc := ({ sc with array := __asgn_23 } : Scan)
        else do
          if (((c == (123 : U8)) && (depth == (0 : I64))) && (!lines)) then do
            return LoopStep.ret sc
        let __asgn_24 : I64 := (1 : I64)
        let __upd_25 : I64 := (depth + __asgn_24)
        depth := __upd_25
        if (depth > limit) then do
          let __asgn_26 : I64 := i
          let __asgn_27 : OdinBool := true
          sc := ({ sc with pos := __asgn_26 } : Scan)
          sc := ({ sc with deep := __asgn_27 } : Scan)
          return LoopStep.ret sc
        if (← (if ((c == (123 : U8)) && (depth == (record_level + (1 : I64)))) then (do pure (((← sliceLen (sc.ends)) == (0 : I64)))) else pure false)) then do
          let __asgn_28 : I64 := i
          sc := ({ sc with first := __asgn_28 } : Scan)
      else if ((__sw_20 == (125 : U8))) then do
        if (depth == (record_level + (1 : I64))) then do
          sc := ({ sc with ends := (sc.ends).push (i + (1 : I64)) } : Scan)
          if (← (if (stop_after > (0 : I64)) then (do pure (decide (((← sliceLen (sc.ends)) >= stop_after)))) else pure false)) then do
            return LoopStep.ret sc
        if (depth > (0 : I64)) then do
          let __asgn_29 : I64 := (1 : I64)
          let __upd_30 : I64 := (depth - __asgn_29)
          depth := __upd_30
      else if ((__sw_20 == (93 : U8))) then do
        if (depth > (0 : I64)) then do
          let __asgn_31 : I64 := (1 : I64)
          let __upd_32 : I64 := (depth - __asgn_31)
          depth := __upd_32
      else pure ()
      return LoopStep.cont (depth, escaped, in_string, record_level, sc))
      (Int64.ofInt (idx : Int)) (st.depth, st.escaped, st.in_string, rl, st.sc) =
    match scanStepSpec limit stop_after lines idx (src[idx]'hlt) st with
    | Sum.inl scOut => Result.ok (LoopStep.ret scOut)
    | Sum.inr st' => Result.ok (LoopStep.cont (st'.depth, st'.escaped, st'.in_string, rl, st'.sc)) := by
  dsimp only
  rw [sliceGet_of_nat hlt hmax, result_bind_ok]
  unfold scanStepSpec
  dsimp only
  generalize (src[idx]'hlt) = c
  cases hin : st.in_string
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsc1_step : ∀ (sc1 : Scan), sc1.ends = st.sc.ends →
        (do
          let mut depth : I64 := st.depth
          let mut escaped : OdinBool := st.escaped
          let mut in_string : OdinBool := false
          let mut record_level : I64 := if lines then (0 : I64) else (1 : I64)
          let mut sc : Scan := sc1
          if (c == (34 : U8)) then do
            in_string := true
          else if ((c == (91 : U8)) || (c == (123 : U8))) then do
            if ((c == (91 : U8)) && (depth == (0 : I64))) then do
              if lines then sc := { sc with stray := true }
              else sc := { sc with array := true }
            else do
              if (((c == (123 : U8)) && (depth == (0 : I64))) && (!lines)) then do
                return LoopStep.ret sc
            depth := depth + (1 : I64)
            if (depth > limit) then do
              sc := { sc with pos := Int64.ofInt (idx : Int) }
              sc := { sc with deep := true }
              return LoopStep.ret sc
            if (← (if ((c == (123 : U8)) && (depth == (record_level + (1 : I64)))) then (do pure (((← sliceLen (sc.ends)) == (0 : I64)))) else pure false)) then do
              sc := { sc with first := Int64.ofInt (idx : Int) }
          else if (c == (125 : U8)) then do
            if (depth == (record_level + (1 : I64))) then do
              sc := { sc with ends := (sc.ends).push (Int64.ofInt (idx : Int) + (1 : I64)) }
              if (← (if (stop_after > (0 : I64)) then (do pure (decide (((← sliceLen (sc.ends)) >= stop_after)))) else pure false)) then do
                return LoopStep.ret sc
            if (depth > (0 : I64)) then do
              depth := depth - (1 : I64)
          else if (c == (93 : U8)) then do
            if (depth > (0 : I64)) then do
              depth := depth - (1 : I64)
          else pure ()
          return LoopStep.cont (depth, escaped, in_string, record_level, sc)) =
        match (if c == (34 : U8) then
            Sum.inr { st with in_string := true, sc := sc1 }
          else if c == (91 : U8) || c == (123 : U8) then
            if c == (91 : U8) && st.depth == (0 : I64) then
              let sc2 := if lines then { sc1 with stray := true } else { sc1 with array := true }
              let depth' := st.depth + (1 : I64)
              if depth' > limit then Sum.inl { sc2 with pos := Int64.ofInt (idx : Int), deep := true }
              else Sum.inr { st with depth := depth', in_string := false, sc := sc2 }
            else if c == (123 : U8) && st.depth == (0 : I64) && !lines then
              Sum.inl sc1
            else
              let depth' := st.depth + (1 : I64)
              if depth' > limit then Sum.inl { sc1 with pos := Int64.ofInt (idx : Int), deep := true }
              else
                let sc2 :=
                  if c == (123 : U8) && depth' == (if lines then (0 : I64) else (1 : I64)) + (1 : I64) && sc1.ends.size == 0 then
                    { sc1 with first := Int64.ofInt (idx : Int) }
                  else sc1
                Sum.inr { st with depth := depth', in_string := false, sc := sc2 }
          else if c == (125 : U8) then
            if st.depth == (if lines then (0 : I64) else (1 : I64)) + (1 : I64) then
              let sc2 := { sc1 with ends := sc1.ends.push (Int64.ofInt (idx : Int) + (1 : I64)) }
              if stop_after > (0 : I64) && Int64.ofInt (sc2.ends.size : Int) ≥ stop_after then
                Sum.inl sc2
              else
                let depth' := if st.depth > (0 : I64) then st.depth - (1 : I64) else st.depth
                Sum.inr { st with depth := depth', in_string := false, sc := sc2 }
            else
              let depth' := if st.depth > (0 : I64) then st.depth - (1 : I64) else st.depth
              Sum.inr { st with depth := depth', in_string := false, sc := sc1 }
          else if c == (93 : U8) then
            let depth' := if st.depth > (0 : I64) then st.depth - (1 : I64) else st.depth
            Sum.inr { st with depth := depth', in_string := false, sc := sc1 }
          else Sum.inr { st with in_string := false, sc := sc1 }) with
        | Sum.inl scOut => Result.ok (LoopStep.ret scOut)
        | Sum.inr st' => Result.ok (LoopStep.cont (st'.depth, st'.escaped, st'.in_string, if lines then (0 : I64) else (1 : I64), st'.sc)) := by
      intro sc1 hsc1e
      have hsc1_sz : (sc1.ends.size : Int) ≤ i64MaxInt := by rw [hsc1e]; omega
      cases hq : (c == (34 : U8))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hob : (c == (91 : U8) || c == (123 : U8))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hcb : (c == (125 : U8))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hrb : (c == (93 : U8))
            · simp [result_pure]
            · by_cases hdp : st.depth > (0 : I64) <;> simp [hdp, result_pure]
          · simp only [↓reduceIte]
            cases hd : (st.depth == (if lines = true then (0 : I64) else (1 : I64)) + (1 : I64))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hdp : st.depth > (0 : I64) <;> simp [hdp, result_pure]
            · simp only [↓reduceIte]
              have hpush_sz : ((sc1.ends.push (Int64.ofInt (idx : Int) + (1 : I64))).size : Int) ≤ i64MaxInt := by
                simp only [Array.size_push, hsc1e]; omega
              by_cases hsa : stop_after > (0 : I64)
              · simp only [hsa, ↓reduceIte, decide_true, Bool.true_and]
                rw [sliceLen_ok _ hpush_sz, result_bind_ok, result_pure, result_bind_ok]
                cases (decide (Int64.ofInt ((sc1.ends.push (Int64.ofInt (idx : Int) + (1 : I64))).size : Int) ≥ stop_after))
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  by_cases hdp : st.depth > (0 : I64) <;> simp [hdp, result_pure]
                · simp [result_pure]
              · simp only [hsa, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
                by_cases hdp : st.depth > (0 : I64) <;> simp [hdp, result_bind_ok, result_pure]
        · simp only [↓reduceIte]
          cases h1 : (c == (91 : U8) && st.depth == (0 : I64))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases h2 : (c == (123 : U8) && st.depth == (0 : I64) && !lines)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hdeep : st.depth + (1 : I64) > limit
              · simp [hdeep, result_pure]
              · simp only [hdeep, ↓reduceIte]
                cases hf : (c == (123 : U8) && st.depth + (1 : I64) == (if lines = true then (0 : I64) else (1 : I64)) + (1 : I64))
                · simp [result_bind_ok, result_pure]
                · simp only [↓reduceIte, Bool.true_and]
                  rw [sliceLen_ok sc1.ends hsc1_sz, result_bind_ok]
                  have hz_iff : (Int64.ofInt (sc1.ends.size : Int) == (0 : I64)) = (sc1.ends.size == 0) := by
                    by_cases hz : sc1.ends.size = 0
                    · rw [hz]; rfl
                    · have hne : (Int64.ofInt (sc1.ends.size : Int) == (0 : I64)) = false := by
                        apply beq_false_of_ne
                        intro heq
                        have hti := congrArg Int64.toInt heq
                        rw [int64_toInt_ofInt_nat hsc1_sz] at hti
                        have h0 : (0 : I64).toInt = 0 := rfl
                        omega
                      rw [hne, beq_false_of_ne hz]
                  rw [hz_iff]
                  cases (sc1.ends.size == 0) <;> simp [result_bind_ok, result_pure]
            · simp [result_pure]
          · have hc91 : c = (91 : U8) := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1
            have hne123 : (c == (123 : U8)) = false := by rw [hc91]; rfl
            simp only [↓reduceIte]
            by_cases hdeep : st.depth + (1 : I64) > limit
            · cases lines <;> simp [hdeep, result_pure]
            · cases lines <;> simp [hdeep, hne123, result_bind_ok, result_pure]
      · simp [result_pure]
    -- Apply hsc1_step to whichever `sc1` resulted from the stray check
    cases hrl : (st.depth == if lines = true then (0 : I64) else (1 : I64))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hsc1_step st.sc rfl
    · simp only [↓reduceIte]
      cases hokc : (c == (32 : U8) || c == (9 : U8) || c == (10 : U8) || c == (13 : U8) || c == (123 : U8))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hcm : (c == (44 : U8) || c == (93 : U8))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hsc1_step { st.sc with stray := true } rfl
        · simp only [↓reduceIte]
          cases lines
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hsc1_step st.sc rfl
          · simp only [↓reduceIte]
            exact hsc1_step { st.sc with stray := true } rfl
      · simp only [↓reduceIte, result_pure]
        exact hsc1_step st.sc rfl
  · simp only [↓reduceIte]
    cases hesc : st.escaped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hbs : (c == (92 : U8))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hq : (c == (34 : U8)) <;> simp [hesc, hin, result_pure]
      · simp [result_pure]
    · simp [result_pure]

private theorem scan_loop_exact (src : OdinString) (limit stop_after : I64) (lines : Bool)
    (hmax : (src.size : Int) ≤ i64MaxInt) :
    ∀ (rem idx : Nat) (st : ScanState),
      idx + rem = src.size →
      st.sc.ends.size ≤ idx →
      let rl : I64 := if lines then (0 : I64) else (1 : I64)
      ∃ out, @rangeLoopNat (I64 × OdinBool × OdinBool × I64 × Scan) Scan (idx : Int) rem
          (st.depth, st.escaped, st.in_string, rl, st.sc)
          (fun (i : I64) (__bst_12 : I64 × OdinBool × OdinBool × I64 × Scan) => do
            let (__bst_12_depth, __bst_12_escaped, __bst_12_in_string, __bst_12_record_level, __bst_12_sc) := __bst_12
            let mut depth : I64 := __bst_12_depth
            let mut escaped : OdinBool := __bst_12_escaped
            let mut in_string : OdinBool := __bst_12_in_string
            let mut record_level : I64 := __bst_12_record_level
            let mut sc : Scan := __bst_12_sc
            let __init_13 : U8 := (← sliceGet src i)
            let mut c : U8 := __init_13
            if in_string then do
              if escaped then do
                let __asgn_14 : OdinBool := false
                escaped := __asgn_14
              else do
                if (c == (92 : U8)) then do
                  let __asgn_15 : OdinBool := true
                  escaped := __asgn_15
                else do
                  if (c == (34 : U8)) then do
                    let __asgn_16 : OdinBool := false
                    in_string := __asgn_16
              return LoopStep.cont (depth, escaped, in_string, record_level, sc)
            if (depth == record_level) then do
              let __sw_17 : U8 := c
              if ((__sw_17 == (32 : U8)) || (__sw_17 == (9 : U8)) || (__sw_17 == (10 : U8)) || (__sw_17 == (13 : U8)) || (__sw_17 == (123 : U8))) then do
                pure ()
              else if ((__sw_17 == (44 : U8)) || (__sw_17 == (93 : U8))) then do
                if lines then do
                  let __asgn_18 : OdinBool := true
                  sc := ({ sc with stray := __asgn_18 } : Scan)
              else do
                let __asgn_19 : OdinBool := true
                sc := ({ sc with stray := __asgn_19 } : Scan)
            let __sw_20 : U8 := c
            if ((__sw_20 == (34 : U8))) then do
              let __asgn_21 : OdinBool := true
              in_string := __asgn_21
            else if ((__sw_20 == (91 : U8)) || (__sw_20 == (123 : U8))) then do
              if ((c == (91 : U8)) && (depth == (0 : I64))) then do
                if lines then do
                  let __asgn_22 : OdinBool := true
                  sc := ({ sc with stray := __asgn_22 } : Scan)
                else do
                  let __asgn_23 : OdinBool := true
                  sc := ({ sc with array := __asgn_23 } : Scan)
              else do
                if (((c == (123 : U8)) && (depth == (0 : I64))) && (!lines)) then do
                  return LoopStep.ret sc
              let __asgn_24 : I64 := (1 : I64)
              let __upd_25 : I64 := (depth + __asgn_24)
              depth := __upd_25
              if (depth > limit) then do
                let __asgn_26 : I64 := i
                let __asgn_27 : OdinBool := true
                sc := ({ sc with pos := __asgn_26 } : Scan)
                sc := ({ sc with deep := __asgn_27 } : Scan)
                return LoopStep.ret sc
              if (← (if ((c == (123 : U8)) && (depth == (record_level + (1 : I64)))) then (do pure (((← sliceLen (sc.ends)) == (0 : I64)))) else pure false)) then do
                let __asgn_28 : I64 := i
                sc := ({ sc with first := __asgn_28 } : Scan)
            else if ((__sw_20 == (125 : U8))) then do
              if (depth == (record_level + (1 : I64))) then do
                sc := ({ sc with ends := (sc.ends).push (i + (1 : I64)) } : Scan)
                if (← (if (stop_after > (0 : I64)) then (do pure (decide (((← sliceLen (sc.ends)) >= stop_after)))) else pure false)) then do
                  return LoopStep.ret sc
              if (depth > (0 : I64)) then do
                let __asgn_29 : I64 := (1 : I64)
                let __upd_30 : I64 := (depth - __asgn_29)
                depth := __upd_30
            else if ((__sw_20 == (93 : U8))) then do
              if (depth > (0 : I64)) then do
                let __asgn_31 : I64 := (1 : I64)
                let __upd_32 : I64 := (depth - __asgn_31)
                depth := __upd_32
            else pure ()
            return LoopStep.cont (depth, escaped, in_string, record_level, sc)) = Result.ok out ∧
        (match out with
        | LoopOut.ret r => r
        | LoopOut.done (_, _, _, _, scFin) => scFin) =
        scanListSpec limit stop_after lines idx (src.toList.drop idx) st := by
  intro rem
  induction rem with
  | zero =>
    intro idx st hsum _
    have hidx : idx = src.size := by omega
    subst hidx
    unfold rangeLoopNat
    have hdrop : src.toList.drop src.size = [] := by
      rw [List.drop_eq_nil_iff, Array.length_toList]
      exact Nat.le_refl _
    rw [hdrop]
    exact ⟨LoopOut.done (st.depth, st.escaped, st.in_string, if lines then (0 : I64) else (1 : I64), st.sc), rfl, rfl⟩
  | succ k ih =>
    intro idx st hsum hends
    have hlt : idx < src.size := by omega
    have hdrop : src.toList.drop idx = src[idx] :: src.toList.drop (idx + 1) := by
      rw [← Array.getElem_toList hlt]
      exact List.drop_eq_getElem_cons (by simpa [Array.length_toList] using hlt)
    rw [hdrop, scanListSpec]
    unfold rangeLoopNat
    dsimp only
    have hb := scan_body_exact src limit stop_after lines idx hlt hmax st hends
    dsimp only at hb
    rw [hb]
    cases hstep : scanStepSpec limit stop_after lines idx (src[idx]'hlt) st with
    | inl scOut =>
      exact ⟨LoopOut.ret scOut, rfl, rfl⟩
    | inr st' =>
      dsimp only
      rw [result_bind_ok]
      dsimp only
      have hends' := (scanStepSpec_ends_size_le limit stop_after lines idx (src[idx]'hlt) st st' hstep).1
      have hinc : (idx : Int) + 1 = ((idx + 1 : Nat) : Int) := by omega
      rw [hinc]
      exact ih (idx + 1) st' (by omega) (by omega)

private theorem scan_ok_exact (src : OdinString) (limit stop_after : I64) (lines : Bool)
    (hmax : (src.size : Int) ≤ i64MaxInt) :
    scan src limit stop_after lines = Result.ok (scanSpec src limit stop_after lines) := by
  unfold scan scanSpec scanInitState
  rw [sliceLen_ok src hmax, result_bind_ok]
  unfold rangeLoop
  have h0 : (0 : I64).toInt = 0 := rfl
  have hsz : (Int64.ofInt (src.size : Int)).toInt = (src.size : Int) := int64_toInt_ofInt_nat hmax
  rw [h0, hsz]
  by_cases hpos : 0 < src.size
  · have hlt : (0 : Int) < (src.size : Int) := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), Int.sub_zero, Int.toNat_natCast]
    obtain ⟨out, hout, heq⟩ := scan_loop_exact src limit stop_after lines hmax src.size 0 (scanInitState lines) (by omega) (by simp [scanInitState])
    rw [List.drop_zero] at heq
    dsimp only [scanInitState] at hout heq
    rw [Int.natCast_zero] at hout
    rw [hout, result_bind_ok]
    cases out with
    | ret r => exact congrArg Result.ok heq
    | done stFin => rcases stFin with ⟨_, _, _, _, scFin⟩; exact congrArg Result.ok heq
  · have heq : src.size = 0 := by omega
    have hlt : ¬ ((0 : Int) < (src.size : Int)) := by omega
    have hnil : src.toList = [] := by
      cases h : src.toList with
      | nil => rfl
      | cons x xs =>
        have : src.toList.length = src.size := Array.length_toList
        rw [h] at this; simp at this; omega
    simp only [hlt, ↓reduceIte, hnil, scanListSpec, result_bind_ok, result_pure]

private theorem nesting_exceeds_ok_exact (src : OdinString) (limit : I64)
    (hmax : (src.size : Int) ≤ i64MaxInt) :
    nesting_exceeds src limit = Result.ok (nestingExceedsSpec src limit) := by
  unfold nesting_exceeds nestingExceedsSpec
  rw [scan_ok_exact src limit (0 : I64) true hmax, result_bind_ok]
  rfl

private theorem scanListSpec_lines_depth_eq (limit : I64) :
    ∀ (idx : Nat) (cs : List U8) (st : ScanState),
      st.sc.pos = (0 : I64) →
      st.sc.deep = false →
      (st.in_string = false → st.escaped = false) →
      let sc := scanListSpec limit (0 : I64) true idx cs st
      (sc.pos, sc.deep) = nestingDepthLoop limit idx cs st.depth st.in_string st.escaped := by
  intro idx cs
  induction cs generalizing idx with
  | nil =>
    intro st hpos hdeep _
    simp [scanListSpec, nestingDepthLoop, hpos, hdeep]
  | cons c cs ih =>
    intro st hpos hdeep hesc0
    rcases st with ⟨depth, escaped, in_string, sc⟩
    dsimp only at hpos hdeep hesc0 ⊢
    unfold scanListSpec nestingDepthLoop scanStepSpec
    dsimp only
    cases in_string
    · have hescF : escaped = false := hesc0 rfl
      subst hescF
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsc1 :
          let sc1 : Scan :=
            if depth == (0 : I64) then
              if c == (32 : U8) || c == (9 : U8) || c == (10 : U8) || c == (13 : U8) || c == (123 : U8) then sc
              else if c == (44 : U8) || c == (93 : U8) then { sc with stray := true }
              else { sc with stray := true }
            else sc
          sc1.pos = (0 : I64) ∧ sc1.deep = false := by
        dsimp only
        split
        · split
          · exact ⟨hpos, hdeep⟩
          · split <;> exact ⟨hpos, hdeep⟩
        · exact ⟨hpos, hdeep⟩
      generalize hsc1_eq : (if (depth == (0 : I64)) = true then
            if (c == (32 : U8) || c == (9 : U8) || c == (10 : U8) || c == (13 : U8) || c == (123 : U8)) = true then sc
            else if (c == (44 : U8) || c == (93 : U8)) = true then { sc with stray := true }
            else { sc with stray := true }
          else sc) = sc1 at hsc1 ⊢
      obtain ⟨hpos1, hdeep1⟩ := hsc1
      cases hq : (c == (34 : U8))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hob : (c == (91 : U8) || c == (123 : U8))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hcb : (c == (125 : U8))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hrb : (c == (93 : U8))
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_self]
              exact ih (idx + 1) ⟨depth, false, false, sc1⟩ hpos1 hdeep1 (fun _ => rfl)
            · simp only [↓reduceIte, Bool.or_true]
              exact ih (idx + 1) ⟨if depth > (0 : I64) then depth - (1 : I64) else depth, false, false, sc1⟩ hpos1 hdeep1 (fun _ => rfl)
          · simp only [↓reduceIte, Bool.true_or]
            cases hd : (depth == (0 : I64) + (1 : I64))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih (idx + 1) ⟨if depth > (0 : I64) then depth - (1 : I64) else depth, false, false, sc1⟩ hpos1 hdeep1 (fun _ => rfl)
            · have hstop0 : ((0 : I64) > (0 : I64)) = false := by decide
              simp only [↓reduceIte, hstop0, Bool.false_eq_true]
              exact ih (idx + 1) ⟨if depth > (0 : I64) then depth - (1 : I64) else depth, false, false,
                { sc1 with ends := sc1.ends.push (Int64.ofInt (idx : Int) + (1 : I64)) }⟩ hpos1 hdeep1 (fun _ => rfl)
        · simp only [↓reduceIte]
          cases h1 : (c == (91 : U8) && depth == (0 : I64))
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
            by_cases hgt : depth + (1 : I64) > limit
            · simp [hgt]
            · simp only [hgt, ↓reduceIte]
              let sc2 := if (c == (123 : U8) && depth + (1 : I64) == (0 : I64) + (1 : I64) && sc1.ends.size == 0) = true then
                { sc1 with first := Int64.ofInt (idx : Int) } else sc1
              have hsc2 : sc2.pos = (0 : I64) ∧ sc2.deep = false := by
                dsimp only [sc2]; split <;> exact ⟨hpos1, hdeep1⟩
              exact ih (idx + 1) ⟨depth + (1 : I64), false, false, sc2⟩ hsc2.1 hsc2.2 (fun _ => rfl)
          · simp only [↓reduceIte]
            by_cases hgt : depth + (1 : I64) > limit
            · simp [hgt]
            · simp only [hgt, ↓reduceIte]
              exact ih (idx + 1) ⟨depth + (1 : I64), false, false, { sc1 with stray := true }⟩ hpos1 hdeep1 (fun _ => rfl)
      · simp only [↓reduceIte]
        exact ih (idx + 1) ⟨depth, false, true, sc1⟩ hpos1 hdeep1 (fun h => nomatch h)
    · simp only [↓reduceIte]
      cases escaped
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hbs : (c == (92 : U8))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hq : (c == (34 : U8))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (idx + 1) ⟨depth, false, true, sc⟩ hpos hdeep (fun h => nomatch h)
          · simp only [↓reduceIte]
            exact ih (idx + 1) ⟨depth, false, false, sc⟩ hpos hdeep (fun _ => rfl)
        · simp only [↓reduceIte]
          exact ih (idx + 1) ⟨depth, true, true, sc⟩ hpos hdeep (fun h => nomatch h)
      · simp only [↓reduceIte]
        exact ih (idx + 1) ⟨depth, false, true, sc⟩ hpos hdeep (fun h => nomatch h)

private theorem nesting_exceeds_depth_exact (src : OdinString) (limit : I64)
    (hmax : (src.size : Int) ≤ i64MaxInt) :
    nesting_exceeds src limit = Result.ok (nestingDepthSpec src limit) := by
  rw [nesting_exceeds_ok_exact src limit hmax]
  unfold nestingExceedsSpec scanSpec nestingDepthSpec
  exact congrArg Result.ok (scanListSpec_lines_depth_eq limit 0 src.toList (scanInitState true) rfl rfl (fun _ => rfl))

theorem scan_and_nesting_exceeds_exact :
    (∀ (src : OdinString) (limit stop_after : I64) (lines : Bool),
      (src.size : Int) ≤ i64MaxInt →
      scan src limit stop_after lines = Result.ok (scanSpec src limit stop_after lines)) ∧
    (∀ (src : OdinString) (limit : I64),
      (src.size : Int) ≤ i64MaxInt →
      nesting_exceeds src limit = Result.ok (nestingDepthSpec src limit)) ∧
    (∀ (src : OdinString) (limit stop_after : I64) (lines : Bool),
      (scanSpec src limit stop_after lines).lines = lines ∧
      (scanSpec src limit stop_after lines).ends.size ≤ src.size) ∧
    (scan wValidArrayEsc 128 0 false = Result.ok {
      pos := 0, first := 1, deep := false, array := true, lines := false, stray := false,
      ends := #[8, 21] }) ∧
    (scan wValidNdjson 128 0 true = Result.ok {
      pos := 0, first := 0, deep := false, array := false, lines := true, stray := false,
      ends := #[7, 15] }) ∧
    (nesting_exceeds wDeepArray 2 = Result.ok (2, true)) := by
  refine ⟨scan_ok_exact, nesting_exceeds_depth_exact, ?_, ?_, ?_, ?_⟩
  · intro src limit stop_after lines
    unfold scanSpec
    have hb := scanListSpec_bounds limit stop_after lines 0 src.toList (scanInitState lines)
    have hlen : src.toList.length = src.size := Array.length_toList
    have hsz0 : (scanInitState lines).sc.ends.size = 0 := rfl
    exact ⟨hb.2, by omega⟩
  · rw [scan_ok_exact wValidArrayEsc 128 0 false (by decide)]
    exact congrArg Result.ok (by decide +kernel)
  · rw [scan_ok_exact wValidNdjson 128 0 true (by decide)]
    exact congrArg Result.ok (by decide +kernel)
  · rw [nesting_exceeds_depth_exact wDeepArray 2 (by decide)]
    exact congrArg Result.ok (by decide +kernel)

/-! ## 5. Machine-Checked Stage 25 Fix-Correctness for `nesting_exceeds` & Remaining `scan` Notes -/

theorem json_scan_bugfixes :
    -- Fix 1a (CRITICAL, UNIVERSAL): Every `{`-prefixed JSON input now triggers `nesting_exceeds`
    -- at byte 0 whenever `limit < 1` (eliminating the universal `{`-prefix bypass)!
    (∀ (src : OdinString) (limit : I64),
      (src.size : Int) ≤ i64MaxInt →
      limit < (1 : I64) →
      ∀ (hpos : 0 < src.size), src[0]'hpos = (123 : U8) →
      nesting_exceeds src limit = Result.ok (0, true)) ∧
    -- Fix 1b (UNIVERSAL): Every `{{`-prefixed JSON input now triggers `nesting_exceeds`
    -- at byte 1 whenever `limit = 1`!
    (∀ (src : OdinString),
      (src.size : Int) ≤ i64MaxInt →
      ∀ (hpos : 1 < src.size), src[0]'(Nat.zero_lt_of_lt hpos) = (123 : U8) → src[1]'hpos = (123 : U8) →
      nesting_exceeds src (1 : I64) = Result.ok (1, true)) ∧
    -- Concrete Fix 1 witnesses: `{{{{{}}}}}` caught at byte 1 (`limit = 1`),
    -- while braces inside strings (`wObjStringBraces`) remain safe (`(0, false)`).
    (nesting_exceeds wBugDeepObj 1 = Result.ok (1, true)) ∧
    (nesting_exceeds wObjStringBraces 1 = Result.ok (0, false)) ∧
    -- Remaining `scan` / `starts_object` observations preserved for full transparency:
    (starts_object wBugBomObj = Result.ok false ∧
     (scan wBugBomArr 128 0 false = Result.ok {
       pos := 0, first := 4, deep := false, array := true, lines := false, stray := false, ends := #[6] })) ∧
    (scan wBugLeadJunk 128 0 false = Result.ok {
       pos := 0, first := 4, deep := false, array := true, lines := false, stray := false, ends := #[6] } ∧
     scan wBugTrailJunk 128 0 false = Result.ok {
       pos := 0, first := 1, deep := false, array := true, lines := false, stray := false, ends := #[3] } ∧
     scan wBugTwoArrays 128 0 false = Result.ok {
       pos := 0, first := 1, deep := false, array := true, lines := false, stray := false, ends := #[3, 7] }) ∧
    (scan wBugMismatchClose 128 0 false = Result.ok {
       pos := 0, first := 1, deep := false, array := true, lines := false, stray := false, ends := #[10] } ∧
     scan wBugMismatchBracket 128 0 false = Result.ok {
       pos := 0, first := 1, deep := false, array := true, lines := false, stray := false, ends := #[] }) ∧
    (scan wBugTruncStr 128 0 false = Result.ok {
       pos := 0, first := 1, deep := false, array := true, lines := false, stray := false, ends := #[] } ∧
     scan wBugTruncNdjson 128 0 true = Result.ok {
       pos := 0, first := 0, deep := false, array := false, lines := true, stray := false, ends := #[7] }) ∧
    (scan wBugRawNewlineInStr 128 0 false = Result.ok {
       pos := 0, first := 1, deep := false, array := true, lines := false, stray := false, ends := #[12] } ∧
     starts_object wBugJson5Comment = Result.ok false ∧
     scan wBugJson5Comment 128 0 true = Result.ok {
       pos := 0, first := 4, deep := false, array := false, lines := true, stray := true, ends := #[6] }) ∧
    (scan wBugMissingComma 128 0 false = Result.ok {
       pos := 0, first := 1, deep := false, array := true, lines := false, stray := false, ends := #[3, 5] } ∧
     scan wBugSameLineNdjson 128 0 true = Result.ok {
       pos := 0, first := 0, deep := false, array := false, lines := true, stray := false, ends := #[2, 4] }) := by
  have hfix1a : ∀ (src : OdinString) (limit : I64),
      (src.size : Int) ≤ i64MaxInt →
      limit < (1 : I64) →
      ∀ (hpos : 0 < src.size), src[0]'hpos = (123 : U8) →
      nesting_exceeds src limit = Result.ok (0, true) := by
    intro src limit hmax hlim hpos h0
    rw [nesting_exceeds_depth_exact src limit hmax]
    unfold nestingDepthSpec
    have hcons : src.toList = src[0]'hpos :: src.toList.drop 1 := by
      have h := List.drop_eq_getElem_cons (l := src.toList) (i := 0) (by simpa [Array.length_toList] using hpos)
      simpa [Array.getElem_toList] using h
    rw [hcons, h0]
    unfold nestingDepthLoop
    have hgt : (0 : I64) + (1 : I64) > limit := hlim
    have hne34 : ((123 : U8) == (34 : U8)) = false := rfl
    have heq123 : ((123 : U8) == (91 : U8) || (123 : U8) == (123 : U8)) = true := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hne34, heq123, hgt]
    rfl
  have hfix1b : ∀ (src : OdinString),
      (src.size : Int) ≤ i64MaxInt →
      ∀ (hpos : 1 < src.size), src[0]'(Nat.zero_lt_of_lt hpos) = (123 : U8) → src[1]'hpos = (123 : U8) →
      nesting_exceeds src (1 : I64) = Result.ok (1, true) := by
    intro src hmax hpos h0 h1
    rw [nesting_exceeds_depth_exact src (1 : I64) hmax]
    unfold nestingDepthSpec
    have hcons0 : src.toList = src[0]'(by omega) :: src.toList.drop 1 := by
      have h := List.drop_eq_getElem_cons (l := src.toList) (i := 0) (by simpa [Array.length_toList] using (by omega : 0 < src.size))
      simpa [Array.getElem_toList] using h
    have hcons1 : src.toList.drop 1 = src[1]'hpos :: src.toList.drop 2 := by
      have h := List.drop_eq_getElem_cons (l := src.toList) (i := 1) (by simpa [Array.length_toList] using hpos)
      simpa [Array.getElem_toList] using h
    rw [hcons0, hcons1, h0, h1]
    rfl
  refine ⟨hfix1a, hfix1b, hfix1b wBugDeepObj (by decide) (by decide) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nesting_exceeds_depth_exact wObjStringBraces 1 (by decide)]; exact congrArg Result.ok (by decide +kernel)
  · refine ⟨?_, ?_⟩
    · rw [starts_object_ok_exact wBugBomObj (by decide)]; exact congrArg Result.ok (by decide +kernel)
    · rw [scan_ok_exact wBugBomArr 128 0 false (by decide)]; exact congrArg Result.ok (by decide +kernel)
  · refine ⟨?_, ?_, ?_⟩
    · rw [scan_ok_exact wBugLeadJunk 128 0 false (by decide)]; exact congrArg Result.ok (by decide +kernel)
    · rw [scan_ok_exact wBugTrailJunk 128 0 false (by decide)]; exact congrArg Result.ok (by decide +kernel)
    · rw [scan_ok_exact wBugTwoArrays 128 0 false (by decide)]; exact congrArg Result.ok (by decide +kernel)
  · refine ⟨?_, ?_⟩
    · rw [scan_ok_exact wBugMismatchClose 128 0 false (by decide)]; exact congrArg Result.ok (by decide +kernel)
    · rw [scan_ok_exact wBugMismatchBracket 128 0 false (by decide)]; exact congrArg Result.ok (by decide +kernel)
  · refine ⟨?_, ?_⟩
    · rw [scan_ok_exact wBugTruncStr 128 0 false (by decide)]; exact congrArg Result.ok (by decide +kernel)
    · rw [scan_ok_exact wBugTruncNdjson 128 0 true (by decide)]; exact congrArg Result.ok (by decide +kernel)
  · refine ⟨?_, ?_, ?_⟩
    · rw [scan_ok_exact wBugRawNewlineInStr 128 0 false (by decide)]; exact congrArg Result.ok (by decide +kernel)
    · rw [starts_object_ok_exact wBugJson5Comment (by decide)]; exact congrArg Result.ok (by decide +kernel)
    · rw [scan_ok_exact wBugJson5Comment 128 0 true (by decide)]
      exact congrArg Result.ok (by decide +kernel)
  · refine ⟨?_, ?_⟩
    · rw [scan_ok_exact wBugMissingComma 128 0 false (by decide)]; exact congrArg Result.ok (by decide +kernel)
    · rw [scan_ok_exact wBugSameLineNdjson 128 0 true (by decide)]; exact congrArg Result.ok (by decide +kernel)

end TinyQueryVerified.Stage24JsonScanProof
