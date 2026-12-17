import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24RewriteCaptured
import TinyQueryVerified.Stage24RewriteSpec

open LeadinTrusted
open TinyQueryVerified.Stage24RewriteCaptured
open TinyQueryVerified.Stage24RewriteSpec

namespace TinyQueryVerified.Stage24RewriteProof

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

private theorem matchAt_dot_eq (s : OdinString) (i : Nat) (hi : i < s.size) :
    odinStringMatchAt s #[(46 : U8)] i 1 = (s[i]'hi == (46 : U8)) := by
  unfold odinStringMatchAt
  have h2 : (0 : Nat) < (#[(46 : U8)] : Array UInt8).size := by decide
  simp only [Nat.add_zero, hi, h2, ↓reduceDIte]
  have hd : (#[(46 : U8)] : Array UInt8)[0]'h2 = (46 : U8) := rfl
  rw [hd]
  cases h : (s[i]'hi == (46 : U8)) <;> simp [odinStringMatchAt]

private theorem indexAux_dot_eq (s : OdinString) :
    ∀ rem i, i + rem = s.size →
      odinStringIndexAux s #[(46 : U8)] i rem =
        match firstDotIndexAux s i rem with
        | some idx => Int64.ofNat idx
        | none => (-1 : I64) := by
  intro rem
  induction rem with
  | zero =>
    intro i _
    rfl
  | succ rem ih =>
    intro i hi
    unfold odinStringIndexAux firstDotIndexAux
    have hlt : i < s.size := by omega
    have hle : i + (#[(46 : U8)] : Array UInt8).size ≤ s.size := by
      have : (#[(46 : U8)] : Array UInt8).size = 1 := rfl
      omega
    simp only [hlt, hle, ↓reduceDIte, ↓reduceIte]
    have hsz : (#[(46 : U8)] : Array UInt8).size = 1 := rfl
    rw [hsz, matchAt_dot_eq s i hlt]
    cases h : (s[i]'hlt == (46 : U8))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)
    · simp only [↓reduceIte]

private theorem odinStringIndex_dot_eq (s : OdinString) (hs : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndex s #[(46 : U8)] =
      .ok (match firstDotIndex s with
        | some idx => Int64.ofNat idx
        | none => (-1 : I64)) := by
  unfold odinStringIndex firstDotIndex
  have hnotgt : ¬((s.size : Int) > i64MaxInt) := by omega
  have hsub0 : ((#[(46 : U8)] : OdinString).size == 0) = false := by decide
  simp only [hnotgt, hsub0, Bool.false_eq_true, ↓reduceIte]
  by_cases hgt : (#[(46 : U8)] : OdinString).size > s.size
  · simp only [hgt, ↓reduceIte]
    have hs0 : s.size = 0 := by
      have : (#[(46 : U8)] : OdinString).size = 1 := rfl
      omega
    rw [hs0]; rfl
  · simp only [hgt, ↓reduceIte]
    have hlen : s.size - (#[(46 : U8)] : OdinString).size + 1 = s.size := by
      have : (#[(46 : U8)] : OdinString).size = 1 := rfl
      omega
    rw [hlen]
    exact congrArg Result.ok (indexAux_dot_eq s s.size 0 (by omega))

private theorem firstDotIndexAux_some_props (s : OdinString) :
    ∀ rem i idx, i + rem = s.size → firstDotIndexAux s i rem = some idx →
      ∃ h : i ≤ idx ∧ idx < s.size, s[idx]'h.2 = (46 : U8) ∧
      ∀ j (hj : j < idx), i ≤ j → s[j]'(by omega) ≠ (46 : U8) := by
  intro rem
  induction rem with
  | zero => intro i idx _ h; cases h
  | succ rem ih =>
    intro i idx hi h
    unfold firstDotIndexAux at h
    have hlt : i < s.size := by omega
    simp only [hlt, ↓reduceDIte] at h
    split at h
    · rename_i heq
      cases h
      exact ⟨⟨Nat.le_refl _, hlt⟩, eq_of_beq heq, fun j hj hge => by omega⟩
    · rename_i hne
      have ⟨⟨h1, h2⟩, h3, h4⟩ := ih (i + 1) idx (by omega) h
      refine ⟨⟨by omega, h2⟩, h3, fun j hj hge => ?_⟩
      by_cases hji : j = i
      · subst hji; intro heq; exact hne (by simp [heq])
      · exact h4 j hj (by omega)

private theorem firstDotIndexAux_none_of_dotFree (s : OdinString) :
    ∀ rem i, i + rem = s.size →
      (∀ j (hj : j < s.size), i ≤ j → s[j]'hj ≠ (46 : U8)) →
      firstDotIndexAux s i rem = none := by
  intro rem
  induction rem with
  | zero => intro i _ _; rfl
  | succ rem ih =>
    intro i hi hall
    unfold firstDotIndexAux
    have hlt : i < s.size := by omega
    simp only [hlt, ↓reduceDIte]
    have hne : (s[i]'hlt == (46 : U8)) = false := beq_false_of_ne (hall i hlt (Nat.le_refl i))
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (i + 1) (by omega) (fun j hj hge => hall j hj (by omega))

private theorem firstDotIndexAux_append_dot (tbl col : OdinString) (hfree : isDotFree tbl) :
    ∀ rem i, i ≤ tbl.size → i + rem = (tbl ++ (sDot ++ col)).size →
      firstDotIndexAux (tbl ++ (sDot ++ col)) i rem = some tbl.size := by
  intro rem
  induction rem with
  | zero =>
    intro i hle hi
    have hsz : (tbl ++ (sDot ++ col)).size = tbl.size + (1 + col.size) := by
      have hd : sDot.size = 1 := rfl
      rw [Array.size_append, Array.size_append, hd]
    omega
  | succ rem ih =>
    intro i hle hi
    unfold firstDotIndexAux
    have hsz : (tbl ++ (sDot ++ col)).size = tbl.size + (1 + col.size) := by
      have hd : sDot.size = 1 := rfl
      rw [Array.size_append, Array.size_append, hd]
    have hlt : i < (tbl ++ (sDot ++ col)).size := by omega
    simp only [hlt, ↓reduceDIte]
    by_cases heq : i = tbl.size
    · subst heq
      have hget : (tbl ++ (sDot ++ col))[tbl.size]'hlt = (46 : U8) := by
        rw [Array.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self]
        rw [Array.getElem_append_left (by decide)]
        rfl
      simp [hget]
    · have hit : i < tbl.size := by omega
      have hget : (tbl ++ (sDot ++ col))[i]'hlt = tbl[i]'hit := Array.getElem_append_left hit
      have hne : ((tbl ++ (sDot ++ col))[i]'hlt == (46 : U8)) = false := by
        rw [hget]; exact beq_false_of_ne (hfree i hit)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega) (by omega)

private theorem array_extract_append_left (a b : OdinString) :
    (a ++ b).extract 0 a.size = a := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_extract, Nat.zero_add]
    exact Array.getElem_append_left h2

private theorem linearSearchLoop_eq (refs : OdinSlice OdinString) (ref : OdinString) :
    ∀ rem i, i + rem = refs.size →
      odinLinearSearchLoop refs ref i rem =
        match firstMatchIndexAux refs ref i rem with
        | some idx => (Int64.ofNat idx, true)
        | none => ((-1 : I64), false) := by
  intro rem
  induction rem with
  | zero => intro i _; rfl
  | succ rem ih =>
    intro i hi
    unfold odinLinearSearchLoop firstMatchIndexAux
    have hlt : i < refs.size := by omega
    simp only [hlt, ↓reduceDIte]
    cases h : (refs[i]'hlt == ref)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)
    · simp only [↓reduceIte]

private theorem firstMatchIndexAux_some_iff (refs : OdinSlice OdinString) (ref : OdinString) :
    ∀ rem i idx, i + rem = refs.size →
      (firstMatchIndexAux refs ref i rem = some idx ↔
        ∃ h : i ≤ idx ∧ idx < refs.size,
          refs[idx]'h.2 = ref ∧ ∀ j (hj : j < idx), i ≤ j → refs[j]'(by omega) ≠ ref) := by
  intro rem
  induction rem with
  | zero =>
    intro i idx hi
    simp only [firstMatchIndexAux, reduceCtorEq, false_iff, not_exists]
    intro h _; omega
  | succ rem ih =>
    intro i idx hi
    unfold firstMatchIndexAux
    have hlt : i < refs.size := by omega
    simp only [hlt, ↓reduceDIte]
    cases h : (refs[i]'hlt == ref)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) idx (by omega)]
      constructor
      · intro ⟨⟨h1, h2⟩, heq, hall⟩
        refine ⟨⟨by omega, h2⟩, heq, fun j hj hge => ?_⟩
        by_cases hji : j = i
        · subst hji; intro hmatch; rw [hmatch] at h; simp at h
        · exact hall j hj (by omega)
      · intro ⟨⟨h1, h2⟩, heq, hall⟩
        have hne : idx ≠ i := by
          intro hid; subst hid; rw [heq] at h; simp at h
        exact ⟨⟨by omega, h2⟩, heq, fun j hj hge => hall j hj (by omega)⟩
    · simp only [↓reduceIte, Option.some.injEq]
      have heq_i : refs[i]'hlt = ref := eq_of_beq h
      constructor
      · intro hid; subst hid
        exact ⟨⟨Nat.le_refl _, hlt⟩, heq_i, fun j hj hge => by omega⟩
      · intro ⟨⟨h1, h2⟩, _, hall⟩
        by_cases heq : i = idx
        · exact heq
        · exact absurd heq_i (hall i (by omega) (Nat.le_refl i))

private theorem firstMatchIndexAux_none_iff (refs : OdinSlice OdinString) (ref : OdinString) :
    ∀ rem i, i + rem = refs.size →
      (firstMatchIndexAux refs ref i rem = none ↔
        ∀ j (hj : j < refs.size), i ≤ j → refs[j]'hj ≠ ref) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    simp only [firstMatchIndexAux, true_iff]
    intro j hj hge; omega
  | succ rem ih =>
    intro i hi
    unfold firstMatchIndexAux
    have hlt : i < refs.size := by omega
    simp only [hlt, ↓reduceDIte]
    cases h : (refs[i]'hlt == ref)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · intro hall j hj hge
        by_cases hji : j = i
        · subst hji; intro hmatch; rw [hmatch] at h; simp at h
        · exact hall j hj (by omega)
      · intro hall j hj hge; exact hall j hj (by omega)
    · simp only [↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      exact hall i hlt (Nat.le_refl i) (eq_of_beq h)

/-- Exact specification, monotonicity in `relations`, antitonicity in positive `window`,
    exact threshold boundary, zero/negative window disabling, and `honors` override
    for `rewrite.odin:controls`. -/
theorem controls_exact_and_invariants :
    (∀ c r, controls c r = .ok (controlsSpec c r)) ∧
    (∀ c r1 r2, controlsSpec c r1 = true → r1 ≤ r2 → controlsSpec c r2 = true) ∧
    (∀ w1 w2 r, (0 : I64) < w1 → w1 ≤ w2 →
      controlsSpec { window := w2, honors := false } r = true →
      controlsSpec { window := w1, honors := false } r = true) ∧
    (∀ c, c.honors = false → (0 : I64) < c.window → controlsSpec c c.window = false) ∧
    (∀ c, c.honors = false → (0 : I64) < c.window → c.window.toInt < i64MaxInt →
      controlsSpec c (c.window + (1 : I64)) = true) ∧
    (∀ c r, c.honors = false → c.window ≤ (0 : I64) → controlsSpec c r = false) ∧
    (∀ c r, c.honors = true → controlsSpec c r = true) := by
  refine ⟨fun c r => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c r1 r2 h1 hle
    unfold controlsSpec at h1 ⊢
    cases hh : c.honors
    · simp only [hh, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
      obtain ⟨hw, hr⟩ := h1
      refine ⟨hw, ?_⟩
      have h1i := Int64.lt_iff_toInt_lt.mp hr
      have h2i := Int64.le_iff_toInt_le.mp hle
      exact Int64.lt_iff_toInt_lt.mpr (by omega)
    · simp
  · intro w1 w2 r hw1 hle h2
    unfold controlsSpec at h2 ⊢
    simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
    obtain ⟨_, hr⟩ := h2
    refine ⟨hw1, ?_⟩
    have h1i := Int64.le_iff_toInt_le.mp hle
    have h2i := Int64.lt_iff_toInt_lt.mp hr
    exact Int64.lt_iff_toInt_lt.mpr (by omega)
  · intro c hh _
    unfold controlsSpec
    simp only [hh, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right
    intro hlt
    have hi := Int64.lt_iff_toInt_lt.mp hlt
    omega
  · intro c hh hw hlt_max
    unfold controlsSpec
    simp only [hh, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hw, ?_⟩
    have hwi := Int64.lt_iff_toInt_lt.mp hw
    have h0 : (0 : I64).toInt = 0 := rfl
    have h1 : (1 : I64).toInt = 1 := rfl
    have hadd : (c.window + (1 : I64)).toInt = c.window.toInt + 1 := by
      rw [Int64.toInt_add, h1]
      unfold i64MaxInt at hlt_max
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    exact Int64.lt_iff_toInt_lt.mpr (by omega)
  · intro c r hh hle
    unfold controlsSpec
    simp only [hh, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left
    intro hgt
    have h1 := Int64.le_iff_toInt_le.mp hle
    have h2 := Int64.lt_iff_toInt_lt.mp hgt
    omega
  · intro c r hh
    unfold controlsSpec
    simp [hh]

/-- Exact specification, pointer-frame invariance, length & dot-free invariants,
    and qualified/unqualified round-trip for `rewrite.odin:col_prefix`. -/
theorem col_prefix_exact_and_invariants :
    (∀ e : Option Expr,
      (∀ ex, e = some ex → (ex.name.size : Int) ≤ i64MaxInt) →
      col_prefix e = .ok (colPrefixSpec e, e)) ∧
    col_prefix none = .ok (#[], none) ∧
    (∀ ex : Expr, ex.kind ≠ Expr_Kind.COLUMN → col_prefix (some ex) = .ok (#[], some ex)) ∧
    (∀ ex : Expr, (colPrefixSpec (some ex)).size ≤ ex.name.size ∧ isDotFree (colPrefixSpec (some ex))) ∧
    (∀ tbl col : OdinString, isDotFree tbl → ((tbl ++ sDot ++ col).size : Int) ≤ i64MaxInt →
      col_prefix (some (mkColExpr (tbl ++ sDot ++ col))) = .ok (tbl, some (mkColExpr (tbl ++ sDot ++ col)))) ∧
    (∀ nm : OdinString, isDotFree nm → (nm.size : Int) ≤ i64MaxInt →
      col_prefix (some (mkColExpr nm)) = .ok (#[], some (mkColExpr nm))) := by
  have hexact : ∀ e : Option Expr,
      (∀ ex, e = some ex → (ex.name.size : Int) ≤ i64MaxInt) →
      col_prefix e = .ok (colPrefixSpec e, e) := by
    intro e hmax
    cases e with
    | none => rfl
    | some ex =>
      unfold col_prefix colPrefixSpec
      dsimp only [Option.isNone, derefMut, Bind.bind, pure]
      by_cases hk : ex.kind = Expr_Kind.COLUMN
      · have hne : (ex.kind != Expr_Kind.COLUMN) = false := by simp [hk]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hnm := hmax ex rfl
        rw [odinStringIndex_dot_eq ex.name hnm]
        dsimp only [Bind.bind, pure]
        cases hf : firstDotIndex ex.name with
        | none =>
          have hlt : ((-1 : I64) < (0 : I64)) = true := by decide
          simp [hlt]
        | some idx =>
          have ⟨⟨_, hidx_lt⟩, _, _⟩ := firstDotIndexAux_some_props ex.name ex.name.size 0 idx (by omega) hf
          have hidx_max : (idx : Int) ≤ i64MaxInt := by omega
          have hto := int64_toInt_ofNat hidx_max
          have hnotlt : ¬(Int64.ofNat idx < (0 : I64)) := by
            intro hlt
            have h1 := Int64.lt_iff_toInt_lt.mp hlt
            have h0 : (0 : I64).toInt = 0 := rfl
            omega
          simp only [hnotlt, ↓reduceIte]
          unfold sliceSub
          have h0i : (0 : I64).toInt = 0 := rfl
          have hc1 : ¬((0 : Int) < 0) := by omega
          have hc2 : ¬((0 : Int) > (idx : Int)) := by omega
          have hc3 : ¬(((idx : Int).toNat) > ex.name.size) := by omega
          simp only [h0i, hto, hc1, hc2, hc3, ↓reduceIte]
          rfl
      · have hne : (ex.kind != Expr_Kind.COLUMN) = true := bne_iff_ne.mpr hk
        simp [hne]
  refine ⟨hexact, rfl, ?_, ?_, ?_, ?_⟩
  · intro ex hk
    unfold col_prefix
    have hne : (ex.kind != Expr_Kind.COLUMN) = true := bne_iff_ne.mpr hk
    dsimp only [Option.isNone, derefMut, Bind.bind, pure]
    simp [hne]
  · intro ex
    unfold colPrefixSpec
    by_cases hk : ex.kind = Expr_Kind.COLUMN
    · have hne : (ex.kind != Expr_Kind.COLUMN) = false := by simp [hk]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hf : firstDotIndex ex.name with
      | none =>
        refine ⟨Nat.zero_le _, fun i hi => by simp at hi⟩
      | some idx =>
        have ⟨⟨_, hidx_lt⟩, _, hbefore⟩ := firstDotIndexAux_some_props ex.name ex.name.size 0 idx (by omega) hf
        refine ⟨by simp [Array.size_extract]; omega, fun i hi => ?_⟩
        have hlt_idx : i < idx := by simp only [Array.size_extract] at hi; omega
        simp only [Array.getElem_extract, Nat.zero_add]
        exact hbefore i hlt_idx (Nat.zero_le i)
    · have hne : (ex.kind != Expr_Kind.COLUMN) = true := bne_iff_ne.mpr hk
      simp only [hne, ↓reduceIte]
      exact ⟨Nat.zero_le _, fun i hi => by simp at hi⟩
  · intro tbl col hfree hmax
    rw [hexact _ (fun ex h => by cases h; exact hmax)]
    unfold colPrefixSpec mkColExpr firstDotIndex
    have hne : (Expr_Kind.COLUMN != Expr_Kind.COLUMN) = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [Array.append_assoc]
    rw [firstDotIndexAux_append_dot tbl col hfree _ 0 (Nat.zero_le _) (by omega)]
    dsimp only
    rw [array_extract_append_left]
  · intro nm hfree hmax
    rw [hexact _ (fun ex h => by cases h; exact hmax)]
    unfold colPrefixSpec mkColExpr firstDotIndex
    have hne : (Expr_Kind.COLUMN != Expr_Kind.COLUMN) = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [firstDotIndexAux_none_of_dotFree nm nm.size 0 (by omega) (fun j hj _ => hfree j hj)]

/-- Exact specification, first-match optimality, not-found characterization, bounds,
    and empty-slice behavior of `rewrite.odin:ref_index`. -/
theorem ref_index_exact_and_invariants :
    (∀ (refs : OdinSlice OdinString) (ref : OdinString),
      (refs.size : Int) ≤ i64MaxInt →
      ref_index refs ref = .ok (refIndexSpec refs ref)) ∧
    (∀ (refs : OdinSlice OdinString) (ref : OdinString) (idx : I64),
      (refs.size : Int) ≤ i64MaxInt →
      (ref_index refs ref = .ok idx ∧ idx ≥ (0 : I64) ↔
        ∃ (k : Nat) (hk : k < refs.size),
          idx = Int64.ofNat k ∧ refs[k]'hk = ref ∧
          ∀ j (hj : j < k), refs[j]'(Nat.lt_trans hj hk) ≠ ref)) ∧
    (∀ (refs : OdinSlice OdinString) (ref : OdinString),
      (refs.size : Int) ≤ i64MaxInt →
      (ref_index refs ref = .ok (-1 : I64) ↔
        ∀ j (hj : j < refs.size), refs[j]'hj ≠ ref)) ∧
    (∀ (refs : OdinSlice OdinString) (ref : OdinString),
      (refs.size : Int) ≤ i64MaxInt →
      (-1 : Int) ≤ (refIndexSpec refs ref).toInt ∧ (refIndexSpec refs ref).toInt < (refs.size : Int)) ∧
    (∀ ref : OdinString, ref_index #[] ref = .ok (-1 : I64)) := by
  have hexact : ∀ (refs : OdinSlice OdinString) (ref : OdinString),
      (refs.size : Int) ≤ i64MaxInt →
      ref_index refs ref = .ok (refIndexSpec refs ref) := by
    intro refs ref hmax
    unfold ref_index refIndexSpec odinSliceLinearSearch firstMatchIndex
    have hnotgt : ¬((refs.size : Int) > i64MaxInt) := by omega
    simp only [hnotgt, ↓reduceIte, Bind.bind, pure]
    rw [linearSearchLoop_eq refs ref refs.size 0 (by omega)]
    cases firstMatchIndexAux refs ref 0 refs.size <;> rfl
  refine ⟨hexact, ?_, ?_, ?_, ?_⟩
  · intro refs ref idx hmax
    rw [hexact refs ref hmax]
    unfold refIndexSpec firstMatchIndex
    simp only [Result.ok.injEq]
    constructor
    · intro ⟨heq, hge⟩
      cases hf : firstMatchIndexAux refs ref 0 refs.size with
      | none =>
        rw [hf] at heq
        subst heq
        exfalso
        exact absurd hge (by decide)
      | some k =>
        rw [hf] at heq
        have ⟨⟨_, hk⟩, hmatch, hfirst⟩ := (firstMatchIndexAux_some_iff refs ref refs.size 0 k (by omega)).mp hf
        exact ⟨k, hk, heq.symm, hmatch, fun j hj => hfirst j hj (Nat.zero_le j)⟩
    · intro ⟨k, hk, hidx, hmatch, hfirst⟩
      have hf : firstMatchIndexAux refs ref 0 refs.size = some k :=
        (firstMatchIndexAux_some_iff refs ref refs.size 0 k (by omega)).mpr
          ⟨⟨Nat.zero_le k, hk⟩, hmatch, fun j hj _ => hfirst j hj⟩
      rw [hf]
      refine ⟨hidx.symm, ?_⟩
      rw [hidx]
      show (0 : I64) ≤ Int64.ofNat k
      rw [Int64.le_iff_toInt_le, int64_toInt_ofNat (by omega)]
      have h0 : (0 : I64).toInt = 0 := rfl
      omega
  · intro refs ref hmax
    rw [hexact refs ref hmax]
    unfold refIndexSpec firstMatchIndex
    simp only [Result.ok.injEq]
    constructor
    · intro heq
      cases hf : firstMatchIndexAux refs ref 0 refs.size with
      | none =>
        exact fun j hj => (firstMatchIndexAux_none_iff refs ref refs.size 0 (by omega)).mp hf j hj (Nat.zero_le j)
      | some k =>
        rw [hf] at heq
        have ⟨⟨_, hk⟩, _, _⟩ := (firstMatchIndexAux_some_iff refs ref refs.size 0 k (by omega)).mp hf
        have hto := int64_toInt_ofNat (n := k) (by omega)
        have hm1 : (-1 : I64).toInt = -1 := rfl
        have hcongr : (Int64.ofNat k).toInt = (-1 : I64).toInt := congrArg Int64.toInt heq
        omega
    · intro hall
      have hf : firstMatchIndexAux refs ref 0 refs.size = none :=
        (firstMatchIndexAux_none_iff refs ref refs.size 0 (by omega)).mpr (fun j hj _ => hall j hj)
      rw [hf]
  · intro refs ref hmax
    unfold refIndexSpec firstMatchIndex
    cases hf : firstMatchIndexAux refs ref 0 refs.size with
    | none =>
      dsimp only
      have hm1 : (-1 : I64).toInt = -1 := rfl
      omega
    | some k =>
      dsimp only
      have ⟨⟨_, hk⟩, _, _⟩ := (firstMatchIndexAux_some_iff refs ref refs.size 0 k (by omega)).mp hf
      have hto := int64_toInt_ofNat (n := k) (by omega)
      omega
  · intro ref
    rw [hexact #[] ref (by decide)]
    rfl

/-- End-to-end join-reference resolution pipeline composing `col_prefix` and `ref_index`:
    a dot-free table alias `tbl` occurring first at slot `k` in `refs` resolves
    `mkColExpr (tbl ++ "." ++ col)` to `Int64.ofNat k`. -/
theorem col_prefix_ref_index_pipeline (refs : OdinSlice OdinString) (tbl col : OdinString)
    (k : Nat) (hk : k < refs.size)
    (hrefs : (refs.size : Int) ≤ i64MaxInt)
    (hfree : isDotFree tbl)
    (hnm : ((tbl ++ sDot ++ col).size : Int) ≤ i64MaxInt)
    (hmatch : refs[k]'hk = tbl)
    (hfirst : ∀ j (hj : j < k), refs[j]'(Nat.lt_trans hj hk) ≠ tbl) :
    (col_prefix (some (mkColExpr (tbl ++ sDot ++ col))) >>= fun res => ref_index refs res.1) =
      .ok (Int64.ofNat k) := by
  rw [col_prefix_exact_and_invariants.2.2.2.2.1 tbl col hfree hnm]
  dsimp only [Bind.bind]
  exact ((ref_index_exact_and_invariants.2.1 refs tbl (Int64.ofNat k) hrefs).mpr
    ⟨k, hk, rfl, hmatch, hfirst⟩).1

private def isDotFreeAux (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h == (46 : U8) then false
      else isDotFreeAux s (i + 1) rem
    else true

private theorem isDotFreeAux_sound (s : OdinString) :
    ∀ rem i, isDotFreeAux s i rem = true →
      ∀ j (hj : j < s.size), i ≤ j → j < i + rem → s[j]'hj ≠ (46 : U8) := by
  intro rem
  induction rem with
  | zero => intro i _ j _ h1 h2; omega
  | succ rem ih =>
    intro i h j hj h1 h2
    unfold isDotFreeAux at h
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte] at h
    split at h
    · cases h
    · rename_i hne
      by_cases hji : j = i
      · subst hji; intro heq; exact hne (by simp [heq])
      · exact ih (i + 1) h j hj (by omega) (by omega)

private theorem isDotFree_of_bool (s : OdinString) (hb : isDotFreeAux s 0 s.size = true) :
    isDotFree s :=
  fun j hj => isDotFreeAux_sound s s.size 0 hb j hj (Nat.zero_le j) (by omega)

/-- Machine-checked proofs of REAL bugs & edge-case defects in unmodified `uop/rewrite.odin`:
    1. `controls` returns `true` for degenerate `relations ∈ {-1, 0, 1}` when `honors = true`,
       and returns `false` for all `r : I64` when `honors = false` and `window = i64Max`.
    2. `col_prefix` accepts trailing-dot empty-column `"t."` as valid prefix `"t"`.
    3. `col_prefix` misparses 3-part schema-qualified `"public.users.id"` as `"public"`
       instead of `"users"`, causing `ref_index #["users", "orders"] "public" = -1`.
    4. `col_prefix` returns whitespace-only `" "` on `" .id"` and untrimmed `" t"` on `" t.id"`.
    5. `col_prefix` + `ref_index` are case-sensitive: `"USERS.id"` extracts `"USERS"` which
       misses `"users"` in `ref_index #["users", "orders"]`.
    6. `ref_index` silently collapses duplicate aliases (`#["t", "t"]` -> `0`) and matches
       empty `""` against an anonymous empty alias (`#[""]` -> `0`). -/
theorem rewrite_real_bugs :
    controls { window := 0, honors := true } 0 = .ok true ∧
    controls { window := 0, honors := true } (-1 : I64) = .ok true ∧
    controls { window := 0, honors := true } 1 = .ok true ∧
    (∀ r : I64, controls { window := Int64.ofInt i64MaxInt, honors := false } r = .ok false) ∧
    col_prefix (some (mkColExpr sTDot)) = .ok (sT, some (mkColExpr sTDot)) ∧
    col_prefix (some (mkColExpr sPublicUsersId)) = .ok (sPublic, some (mkColExpr sPublicUsersId)) ∧
    ref_index sUsersOrders sPublic = .ok (-1 : I64) ∧
    col_prefix (some (mkColExpr sSpaceDotId)) = .ok (sSpace, some (mkColExpr sSpaceDotId)) ∧
    col_prefix (some (mkColExpr sSpaceTDotId)) = .ok (sSpaceT, some (mkColExpr sSpaceTDotId)) ∧
    col_prefix (some (mkColExpr sUsersUpperId)) = .ok (sUsersUpper, some (mkColExpr sUsersUpperId)) ∧
    ref_index sUsersOrders sUsersUpper = .ok (-1 : I64) ∧
    ref_index sDupT sT = .ok (0 : I64) ∧
    ref_index sEmptyRefSlice #[] = .ok (0 : I64) := by
  have hcp := col_prefix_exact_and_invariants.2.2.2.2.1
  have hri := ref_index_exact_and_invariants.1
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [controls_exact_and_invariants.1]
    apply congrArg Result.ok
    unfold controlsSpec
    simp only [Bool.false_or]
    have hnot : ¬(r > Int64.ofInt i64MaxInt) := by
      intro hgt
      have hlt := Int64.lt_iff_toInt_lt.mp hgt
      have hmax : (Int64.ofInt i64MaxInt).toInt = i64MaxInt := by
        rw [Int64.toInt_ofInt]
        have hsz : Int64.size = 2 ^ 64 := rfl
        rw [hsz]; unfold i64MaxInt
        rw [Int.bmod_eq_of_le (by omega) (by omega)]
      have hr_le : r.toInt ≤ i64MaxInt := by
        have hlt2 : r.toBitVec.toInt < (2 ^ 63 : Int) := by
          have := BitVec.toInt_lt (x := r.toBitVec)
          exact this
        have heq : r.toInt = r.toBitVec.toInt := rfl
        unfold i64MaxInt; omega
      omega
    have hdec : decide (r > Int64.ofInt i64MaxInt) = false := decide_eq_false hnot
    simp [hdec]
  · have h : sTDot = sT ++ sDot ++ #[] := by decide
    rw [h]
    exact hcp sT #[] (isDotFree_of_bool sT (by decide)) (by decide)
  · have h : sPublicUsersId = sPublic ++ sDot ++ #[117, 115, 101, 114, 115, 46, 105, 100] := by decide
    rw [h]
    exact hcp sPublic #[117, 115, 101, 114, 115, 46, 105, 100] (isDotFree_of_bool sPublic (by decide)) (by decide)
  · rw [hri sUsersOrders sPublic (by decide)]; decide
  · have h : sSpaceDotId = sSpace ++ sDot ++ #[105, 100] := by decide
    rw [h]
    exact hcp sSpace #[105, 100] (isDotFree_of_bool sSpace (by decide)) (by decide)
  · have h : sSpaceTDotId = sSpaceT ++ sDot ++ #[105, 100] := by decide
    rw [h]
    exact hcp sSpaceT #[105, 100] (isDotFree_of_bool sSpaceT (by decide)) (by decide)
  · have h : sUsersUpperId = sUsersUpper ++ sDot ++ #[105, 100] := by decide
    rw [h]
    exact hcp sUsersUpper #[105, 100] (isDotFree_of_bool sUsersUpper (by decide)) (by decide)
  · rw [hri sUsersOrders sUsersUpper (by decide)]; decide
  · rw [hri sDupT sT (by decide)]; decide
  · rw [hri sEmptyRefSlice #[] (by decide)]; decide

end TinyQueryVerified.Stage24RewriteProof
