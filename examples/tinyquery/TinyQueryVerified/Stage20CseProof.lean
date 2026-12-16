import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage20CseCaptured
import TinyQueryVerified.Stage20CseSpec

namespace TinyQueryVerified.Stage20CseProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage20CseCaptured
open TinyQueryVerified.Stage20CseSpec

/-! ## Helpers for ASCII folding and `odinStringEqualFold` -/

private theorem u8_add_toNat_of_lt {a b : U8} (h : a.toNat + b.toNat < 256) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt8.toNat_add]; exact Nat.mod_eq_of_lt h

private theorem u8_sub_toNat_of_le {a b : U8} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt8.toNat_sub_of_le a b (UInt8.le_iff_toNat_le.mpr h)

private theorem u8_le_true_iff (a b : U8) : decide (a ≤ b) = true ↔ a.toNat ≤ b.toNat := by
  rw [decide_eq_true_eq, UInt8.le_iff_toNat_le]

private theorem u8_ge_true_iff (a b : U8) : decide (a ≥ b) = true ↔ b.toNat ≤ a.toNat := by
  rw [decide_eq_true_eq]; exact UInt8.le_iff_toNat_le

private theorem array_any_ge128_false {s : OdinString} (hs : isAsciiString s) :
    s.any (fun b => decide (b ≥ (128 : U8))) = false := by
  rw [Array.any_eq_false]
  intro i hi hge
  have h1 : (s[i]'hi).toNat < 128 := hs i hi
  have h2 : 128 ≤ (s[i]'hi).toNat := (u8_ge_true_iff _ _).mp hge
  omega

private theorem odinStringEqualFold_ascii {u v : OdinString}
    (hu : isAsciiString u) (hv : isAsciiString v) :
    odinStringEqualFold u v = .ok (asciiCaseEq u v) := by
  unfold odinStringEqualFold asciiCaseEq
  rw [array_any_ge128_false hu, array_any_ge128_false hv]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

private theorem odinAsciiToLower_toNat (b : U8) :
    (odinAsciiToLower b).toNat =
      if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b.toNat + 32 else b.toNat := by
  unfold odinAsciiToLower
  by_cases h : 65 ≤ b.toNat ∧ b.toNat ≤ 90
  · have hc : (decide (b ≥ (65 : U8)) && decide (b ≤ (90 : U8))) = true := by
      rw [Bool.and_eq_true, u8_ge_true_iff, u8_le_true_iff]; exact h
    simp only [hc, ↓reduceIte, h]
    exact u8_add_toNat_of_lt (by change b.toNat + 32 < 256; omega)
  · have hc : (decide (b ≥ (65 : U8)) && decide (b ≤ (90 : U8))) = false := by
      cases hval : (decide (b ≥ (65 : U8)) && decide (b ≤ (90 : U8))) with
      | false => rfl
      | true =>
        rw [Bool.and_eq_true, u8_ge_true_iff, u8_le_true_iff] at hval
        exact absurd hval h
    simp only [hc, Bool.false_eq_true, ↓reduceIte, h]

private theorem asciiLowerByte_toNat (b : U8) :
    (asciiLowerByte b).toNat =
      if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b.toNat + 32 else b.toNat :=
  odinAsciiToLower_toNat b

private theorem asciiUpperByte_toNat (b : U8) :
    (asciiUpperByte b).toNat =
      if 97 ≤ b.toNat ∧ b.toNat ≤ 122 then b.toNat - 32 else b.toNat := by
  unfold asciiUpperByte
  by_cases h : 97 ≤ b.toNat ∧ b.toNat ≤ 122
  · have hc : (decide (b ≥ (97 : U8)) && decide (b ≤ (122 : U8))) = true := by
      rw [Bool.and_eq_true, u8_ge_true_iff, u8_le_true_iff]; exact h
    simp only [hc, ↓reduceIte, h]
    exact u8_sub_toNat_of_le (by change 32 ≤ b.toNat; omega)
  · have hc : (decide (b ≥ (97 : U8)) && decide (b ≤ (122 : U8))) = false := by
      cases hval : (decide (b ≥ (97 : U8)) && decide (b ≤ (122 : U8))) with
      | false => rfl
      | true =>
        rw [Bool.and_eq_true, u8_ge_true_iff, u8_le_true_iff] at hval
        exact absurd hval h
    simp only [hc, Bool.false_eq_true, ↓reduceIte, h]

private theorem asciiLowerByte_idem (b : U8) :
    odinAsciiToLower (asciiLowerByte b) = odinAsciiToLower b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (odinAsciiToLower (asciiLowerByte b)).toNat = (odinAsciiToLower b).toNat
  rw [odinAsciiToLower_toNat, asciiLowerByte_toNat, odinAsciiToLower_toNat]
  split
  · split <;> omega
  · rfl

private theorem asciiUpperByte_lower (b : U8) :
    odinAsciiToLower (asciiUpperByte b) = odinAsciiToLower b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (odinAsciiToLower (asciiUpperByte b)).toNat = (odinAsciiToLower b).toNat
  rw [odinAsciiToLower_toNat, asciiUpperByte_toNat, odinAsciiToLower_toNat]
  split
  · split
    · split <;> omega
    · split <;> omega
  · rfl

private theorem toLowerAscii_isAscii {s : OdinString} (hs : isAsciiString s) :
    isAsciiString (toLowerAscii s) := by
  intro i hi
  simp only [toLowerAscii, Array.size_map] at hi
  simp only [toLowerAscii, Array.getElem_map]
  change (asciiLowerByte (s[i]'hi)).toNat < 128
  rw [asciiLowerByte_toNat]
  have hlt : (s[i]'hi).toNat < 128 := hs i hi
  split <;> omega

private theorem toUpperAscii_isAscii {s : OdinString} (hs : isAsciiString s) :
    isAsciiString (toUpperAscii s) := by
  intro i hi
  simp only [toUpperAscii, Array.size_map] at hi
  simp only [toUpperAscii, Array.getElem_map]
  change (asciiUpperByte (s[i]'hi)).toNat < 128
  rw [asciiUpperByte_toNat]
  have hlt : (s[i]'hi).toNat < 128 := hs i hi
  split <;> omega

private theorem odinAsciiEqualFoldAux_map_left (f : U8 → U8)
    (hf : ∀ b, odinAsciiToLower (f b) = odinAsciiToLower b)
    (u v : OdinString) (i rem : Nat) :
    odinAsciiEqualFoldAux (u.map f) v i rem = odinAsciiEqualFoldAux u v i rem := by
  induction rem generalizing i with
  | zero => rfl
  | succ rem ih =>
    unfold odinAsciiEqualFoldAux
    simp only [Array.size_map]
    split
    · simp only [Array.getElem_map, hf]
      split
      · exact ih (i + 1)
      · rfl
    · rfl

private theorem asciiCaseEq_toLower (u v : OdinString) :
    asciiCaseEq (toLowerAscii u) v = asciiCaseEq u v := by
  unfold asciiCaseEq toLowerAscii
  simp only [Array.size_map]
  split
  · rfl
  · exact odinAsciiEqualFoldAux_map_left asciiLowerByte asciiLowerByte_idem u v 0 u.size

private theorem asciiCaseEq_toUpper (u v : OdinString) :
    asciiCaseEq (toUpperAscii u) v = asciiCaseEq u v := by
  unfold asciiCaseEq toUpperAscii
  simp only [Array.size_map]
  split
  · rfl
  · exact odinAsciiEqualFoldAux_map_left asciiUpperByte asciiUpperByte_lower u v 0 u.size

private theorem asciiCaseEq_size {u v : OdinString} (h : asciiCaseEq u v = true) :
    u.size = v.size := by
  unfold asciiCaseEq at h
  by_cases hne : (u.size != v.size) = true
  · simp [hne] at h
  · rw [Bool.not_eq_true, bne_eq_false_iff_eq] at hne
    exact hne

private theorem odinAsciiEqualFoldAux_true_iff (u v : OdinString) (i rem : Nat)
    (hle : i + rem ≤ u.size) (hsz : u.size = v.size) :
    odinAsciiEqualFoldAux u v i rem = true ↔
      ∀ k (_ : i ≤ k) (_ : k < i + rem),
        odinAsciiToLower (u[k]'(by omega)) = odinAsciiToLower (v[k]'(by omega)) := by
  induction rem generalizing i with
  | zero =>
    constructor
    · intro _ k h1 h2; omega
    · intro _; rfl
  | succ rem ih =>
    unfold odinAsciiEqualFoldAux
    have hi : i < u.size ∧ i < v.size := by omega
    simp only [hi, and_self, ↓reduceDIte]
    by_cases heq : (odinAsciiToLower (u[i]'hi.1) == odinAsciiToLower (v[i]'hi.2)) = true
    · simp only [heq, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      have heqi : odinAsciiToLower (u[i]'hi.1) = odinAsciiToLower (v[i]'hi.2) := beq_iff_eq.mp heq
      constructor
      · intro hrest k hk1 hk2
        by_cases hki : k = i
        · subst hki; exact heqi
        · exact hrest k (by omega) (by omega)
      · intro hall k hk1 hk2
        exact hall k (by omega) (by omega)
    · simp only [heq]
      constructor
      · intro h; exact Bool.noConfusion h
      · intro hall
        have := hall i (Nat.le_refl i) (by omega)
        exact absurd (beq_iff_eq.mpr this) heq

private theorem asciiCaseEq_true_iff (u v : OdinString) :
    asciiCaseEq u v = true ↔
      ∃ hsz : u.size = v.size,
        ∀ k (hk : k < u.size), odinAsciiToLower (u[k]'hk) = odinAsciiToLower (v[k]'(by omega)) := by
  unfold asciiCaseEq
  by_cases hsz : u.size = v.size
  · have hne : (u.size != v.size) = false := by simp [hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [odinAsciiEqualFoldAux_true_iff u v 0 u.size (by omega) hsz]
    constructor
    · intro h; exact ⟨hsz, fun k hk => h k (Nat.zero_le k) (by omega)⟩
    · intro ⟨_, h⟩ k _ hk; exact h k (by omega)
  · have hne : (u.size != v.size) = true := bne_iff_ne.mpr hsz
    simp only [hne, ↓reduceIte]
    constructor
    · intro h; exact absurd h Bool.false_ne_true
    · intro ⟨heq, _⟩; exact absurd heq hsz

private theorem isAscii_of_list_all (s : OdinString)
    (h : s.toList.all (fun b => decide (b.toNat < 128)) = true) : isAsciiString s := by
  intro i hi
  have hmem : s[i]'hi ∈ s.toList := Array.getElem_mem_toList hi
  have hall := List.all_eq_true.mp h (s[i]'hi) hmem
  exact of_decide_eq_true hall

/-! ## 1. `is_pure_func` verification -/

private theorem sliceLoopAux_equalFold_list (arr : Array OdinString) (idx : Nat) (name : OdinString)
    (hname : isAsciiString name)
    (harr : ∀ j (hj : j < arr.size), isAsciiString (arr[j]'hj)) :
    sliceLoopAux arr idx ()
      (fun (n : OdinString) (_ : I64) (_ : Unit) => do
        if (← odinStringEqualFold name n) then do return LoopStep.ret true
        return LoopStep.cont ()) =
    if (arr.toList.drop idx).any (fun n => asciiCaseEq name n) then .ok (.ret true)
    else .ok (.done ()) := by
  unfold sliceLoopAux
  split
  · rename_i hlt
    have heq := odinStringEqualFold_ascii hname (harr idx hlt)
    simp only [heq, result_bind_ok]
    have hdrop : arr.toList.drop idx = arr[idx] :: arr.toList.drop (idx + 1) := by
      have hlen : idx < arr.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlen]
      simp
    rw [hdrop, List.any_cons]
    cases asciiCaseEq name arr[idx] with
    | true =>
      simp only [↓reduceIte, Bool.true_or, result_pure_eq, result_bind_ok]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, result_pure_eq, result_bind_ok]
      exact sliceLoopAux_equalFold_list arr (idx + 1) name hname harr
  · rename_i hge
    have hdrop : arr.toList.drop idx = [] := by
      rw [List.drop_eq_nil_iff]
      simpa using (Nat.le_of_not_lt hge)
    simp [hdrop]
termination_by arr.size - idx

private theorem pureArr_ascii :
    ∀ j (hj : j < pureFuncNames.toArray.size), isAsciiString (pureFuncNames.toArray[j]'hj) := by
  intro j hj
  have h14 : j < 14 := hj
  match j with
  | 0 => exact isAscii_of_list_all _ rfl
  | 1 => exact isAscii_of_list_all _ rfl
  | 2 => exact isAscii_of_list_all _ rfl
  | 3 => exact isAscii_of_list_all _ rfl
  | 4 => exact isAscii_of_list_all _ rfl
  | 5 => exact isAscii_of_list_all _ rfl
  | 6 => exact isAscii_of_list_all _ rfl
  | 7 => exact isAscii_of_list_all _ rfl
  | 8 => exact isAscii_of_list_all _ rfl
  | 9 => exact isAscii_of_list_all _ rfl
  | 10 => exact isAscii_of_list_all _ rfl
  | 11 => exact isAscii_of_list_all _ rfl
  | 12 => exact isAscii_of_list_all _ rfl
  | 13 => exact isAscii_of_list_all _ rfl
  | _ + 14 => omega

/-- Exact specification of `cse.is_pure_func` on all ASCII inputs (zero UB). -/
theorem is_pure_func_exact (name : OdinString) (hname : isAsciiString name) :
    is_pure_func name = .ok (isPureFuncSpec name) := by
  unfold is_pure_func sliceLoop
  have hsz : ¬ ((pureFuncNames.toArray.size : Int) > i64MaxInt) := by decide
  change (do
    match ← (if (pureFuncNames.toArray.size : Int) > i64MaxInt
      then (Result.ub "slice length overflows i64" : Result (LoopOut Unit OdinBool))
      else sliceLoopAux pureFuncNames.toArray 0 ()
        (fun (n : OdinString) (_ : I64) (_ : Unit) => do
          if (← odinStringEqualFold name n) then do return LoopStep.ret true
          return LoopStep.cont ())) with
    | .ret r => return r
    | .done _ => pure ()
    return false) = .ok (isPureFuncSpec name)
  simp only [hsz, ↓reduceIte]
  rw [sliceLoopAux_equalFold_list pureFuncNames.toArray 0 name hname pureArr_ascii]
  have hlist : (pureFuncNames.toArray.toList.drop 0) = pureFuncNames := rfl
  rw [hlist]
  unfold isPureFuncSpec
  cases pureFuncNames.any (fun n => asciiCaseEq name n) <;> rfl

/-- `is_pure_func` is invariant under ASCII lowercasing and uppercasing. -/
theorem is_pure_func_case_insensitive (name : OdinString) (hname : isAsciiString name) :
    is_pure_func (toLowerAscii name) = is_pure_func name ∧
    is_pure_func (toUpperAscii name) = is_pure_func name := by
  rw [is_pure_func_exact (toLowerAscii name) (toLowerAscii_isAscii hname)]
  rw [is_pure_func_exact (toUpperAscii name) (toUpperAscii_isAscii hname)]
  rw [is_pure_func_exact name hname]
  unfold isPureFuncSpec
  simp only [asciiCaseEq_toLower, asciiCaseEq_toUpper, and_self]

private theorem is_pure_func_true_isAscii {name : OdinString} (h : is_pure_func name = .ok true) :
    isAsciiString name := by
  intro i hi
  cases hlt : decide ((name[i]'hi).toNat < 128) with
  | true => exact of_decide_eq_true hlt
  | false =>
    have hge : 128 ≤ (name[i]'hi).toNat := by
      have := of_decide_eq_false hlt; omega
    have hany : name.any (fun b => decide (b ≥ (128 : U8))) = true := by
      rw [Array.any_eq_true]
      exact ⟨i, hi, (u8_ge_true_iff _ _).mpr hge⟩
    unfold is_pure_func sliceLoop at h
    have hub : odinStringEqualFold name #[(76 : U8), 79, 87, 69, 82] =
        .ub "strings.equal_fold: non-ASCII input unsupported" := by
      unfold odinStringEqualFold
      simp [hany]
    change (do
      match ← (if ((14 : Nat) : Int) > i64MaxInt
        then (Result.ub "slice length overflows i64" : Result (LoopOut Unit OdinBool))
        else sliceLoopAux pureFuncNames.toArray 0 ()
          (fun (n : OdinString) (_ : I64) (_ : Unit) => do
            if (← odinStringEqualFold name n) then do return LoopStep.ret true
            return LoopStep.cont ())) with
      | .ret r => return r
      | .done _ => pure ()
      return false) = .ok true at h
    have hsz : ¬ (((14 : Nat) : Int) > i64MaxInt) := by decide
    simp only [hsz, ↓reduceIte] at h
    rw [sliceLoopAux] at h
    have h0 : 0 < pureFuncNames.toArray.size := by decide
    simp only [h0, ↓reduceDIte] at h
    have he0 : pureFuncNames.toArray[0]'h0 = #[(76 : U8), 79, 87, 69, 82] := rfl
    rw [he0, hub] at h
    change Result.ub _ = Result.ok true at h
    nomatch h

/-- Any accepted pure function name has byte length in `[3, 14]`. -/
theorem is_pure_func_length_bounds (name : OdinString) (h : is_pure_func name = .ok true) :
    3 ≤ name.size ∧ name.size ≤ 14 := by
  have hascii := is_pure_func_true_isAscii h
  rw [is_pure_func_exact name hascii] at h
  have hspec : isPureFuncSpec name = true := Result.ok.inj h
  unfold isPureFuncSpec pureFuncNames at hspec
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hspec
  rcases hspec with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · have := asciiCaseEq_size h1; simp at this; omega
  · have := asciiCaseEq_size h2; simp at this; omega
  · have := asciiCaseEq_size h3; simp at this; omega
  · have := asciiCaseEq_size h4; simp at this; omega
  · have := asciiCaseEq_size h5; simp at this; omega
  · have := asciiCaseEq_size h6; simp at this; omega
  · have := asciiCaseEq_size h7; simp at this; omega
  · have := asciiCaseEq_size h8; simp at this; omega
  · have := asciiCaseEq_size h9; simp at this; omega
  · have := asciiCaseEq_size h10; simp at this; omega
  · have := asciiCaseEq_size h11; simp at this; omega
  · have := asciiCaseEq_size h12; simp at this; omega
  · have := asciiCaseEq_size h13; simp at this; omega
  · have := asciiCaseEq_size h14; simp at this; omega

/-! ## 2. `is_core_agg` verification -/

private theorem aggArr_ascii :
    ∀ j (hj : j < coreAggNames.toArray.size), isAsciiString (coreAggNames.toArray[j]'hj) := by
  intro j hj
  have h5 : j < 5 := hj
  match j with
  | 0 => exact isAscii_of_list_all _ rfl
  | 1 => exact isAscii_of_list_all _ rfl
  | 2 => exact isAscii_of_list_all _ rfl
  | 3 => exact isAscii_of_list_all _ rfl
  | 4 => exact isAscii_of_list_all _ rfl
  | _ + 5 => omega

/-- Exact specification of `cse.is_core_agg` on all ASCII inputs (zero UB). -/
theorem is_core_agg_exact (name : OdinString) (hname : isAsciiString name) :
    is_core_agg name = .ok (isCoreAggSpec name) := by
  unfold is_core_agg sliceLoop
  have hsz : ¬ ((coreAggNames.toArray.size : Int) > i64MaxInt) := by decide
  change (do
    match ← (if (coreAggNames.toArray.size : Int) > i64MaxInt
      then (Result.ub "slice length overflows i64" : Result (LoopOut Unit OdinBool))
      else sliceLoopAux coreAggNames.toArray 0 ()
        (fun (n : OdinString) (_ : I64) (_ : Unit) => do
          if (← odinStringEqualFold name n) then do return LoopStep.ret true
          return LoopStep.cont ())) with
    | .ret r => return r
    | .done _ => pure ()
    return false) = .ok (isCoreAggSpec name)
  simp only [hsz, ↓reduceIte]
  rw [sliceLoopAux_equalFold_list coreAggNames.toArray 0 name hname aggArr_ascii]
  have hlist : (coreAggNames.toArray.toList.drop 0) = coreAggNames := rfl
  rw [hlist]
  unfold isCoreAggSpec
  cases coreAggNames.any (fun n => asciiCaseEq name n) <;> rfl

/-- `is_core_agg` is invariant under ASCII lowercasing and uppercasing. -/
theorem is_core_agg_case_insensitive (name : OdinString) (hname : isAsciiString name) :
    is_core_agg (toLowerAscii name) = is_core_agg name ∧
    is_core_agg (toUpperAscii name) = is_core_agg name := by
  rw [is_core_agg_exact (toLowerAscii name) (toLowerAscii_isAscii hname)]
  rw [is_core_agg_exact (toUpperAscii name) (toUpperAscii_isAscii hname)]
  rw [is_core_agg_exact name hname]
  unfold isCoreAggSpec
  simp only [asciiCaseEq_toLower, asciiCaseEq_toUpper, and_self]

private theorem is_core_agg_true_isAscii {name : OdinString} (h : is_core_agg name = .ok true) :
    isAsciiString name := by
  intro i hi
  cases hlt : decide ((name[i]'hi).toNat < 128) with
  | true => exact of_decide_eq_true hlt
  | false =>
    have hge : 128 ≤ (name[i]'hi).toNat := by
      have := of_decide_eq_false hlt; omega
    have hany : name.any (fun b => decide (b ≥ (128 : U8))) = true := by
      rw [Array.any_eq_true]
      exact ⟨i, hi, (u8_ge_true_iff _ _).mpr hge⟩
    unfold is_core_agg sliceLoop at h
    have hub : odinStringEqualFold name #[(67 : U8), 79, 85, 78, 84] =
        .ub "strings.equal_fold: non-ASCII input unsupported" := by
      unfold odinStringEqualFold
      simp [hany]
    change (do
      match ← (if ((5 : Nat) : Int) > i64MaxInt
        then (Result.ub "slice length overflows i64" : Result (LoopOut Unit OdinBool))
        else sliceLoopAux coreAggNames.toArray 0 ()
          (fun (n : OdinString) (_ : I64) (_ : Unit) => do
            if (← odinStringEqualFold name n) then do return LoopStep.ret true
            return LoopStep.cont ())) with
      | .ret r => return r
      | .done _ => pure ()
      return false) = .ok true at h
    have hsz : ¬ (((5 : Nat) : Int) > i64MaxInt) := by decide
    simp only [hsz, ↓reduceIte] at h
    rw [sliceLoopAux] at h
    have h0 : 0 < coreAggNames.toArray.size := by decide
    simp only [h0, ↓reduceDIte] at h
    have he0 : coreAggNames.toArray[0]'h0 = #[(67 : U8), 79, 85, 78, 84] := rfl
    rw [he0, hub] at h
    change Result.ub _ = Result.ok true at h
    nomatch h

/-- Any accepted core aggregate name has byte length `3` (`SUM`/`AVG`/`MIN`/`MAX`) or `5` (`COUNT`). -/
theorem is_core_agg_length_bounds (name : OdinString) (h : is_core_agg name = .ok true) :
    name.size = 3 ∨ name.size = 5 := by
  have hascii := is_core_agg_true_isAscii h
  rw [is_core_agg_exact name hascii] at h
  have hspec : isCoreAggSpec name = true := Result.ok.inj h
  unfold isCoreAggSpec coreAggNames at hspec
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hspec
  rcases hspec with h1 | h2 | h3 | h4 | h5
  · right; have := asciiCaseEq_size h1; simpa using this
  · left; have := asciiCaseEq_size h2; simpa using this
  · left; have := asciiCaseEq_size h3; simpa using this
  · left; have := asciiCaseEq_size h4; simpa using this
  · left; have := asciiCaseEq_size h5; simpa using this

private theorem asciiCaseEq_trans_false {u a b : OdinString}
    (ha : asciiCaseEq u a = true) (hb : asciiCaseEq u b = true)
    (hne : asciiCaseEq a b = false) : False := by
  rw [asciiCaseEq_true_iff] at ha hb
  obtain ⟨hsa, hfa⟩ := ha
  obtain ⟨hsb, hfb⟩ := hb
  have hab : asciiCaseEq a b = true := by
    rw [asciiCaseEq_true_iff]
    refine ⟨by omega, fun k hk => ?_⟩
    have h1 := hfa k (by omega)
    have h2 := hfb k (by omega)
    exact h1.symm.trans h2
  rw [hab] at hne
  exact Bool.noConfusion hne

/-- The 14 certified pure scalar functions and 5 core aggregates are strictly disjoint. -/
theorem pure_func_and_core_agg_disjoint (name : OdinString) :
    ¬ (is_pure_func name = .ok true ∧ is_core_agg name = .ok true) := by
  intro ⟨hp, ha⟩
  have hascii := is_pure_func_true_isAscii hp
  rw [is_pure_func_exact name hascii] at hp
  rw [is_core_agg_exact name hascii] at ha
  have hp' : isPureFuncSpec name = true := Result.ok.inj hp
  have ha' : isCoreAggSpec name = true := Result.ok.inj ha
  unfold isPureFuncSpec at hp'
  unfold isCoreAggSpec at ha'
  rw [List.any_eq_true] at hp' ha'
  obtain ⟨p, hpmem, hpeq⟩ := hp'
  obtain ⟨a, hamem, haeq⟩ := ha'
  have hall : pureFuncNames.all (fun p => coreAggNames.all (fun a => !asciiCaseEq p a)) = true := rfl
  have hpall := (List.all_eq_true.mp hall) p hpmem
  have hne := (List.all_eq_true.mp hpall) a hamem
  have hfalse : asciiCaseEq p a = false := by simpa using hne
  exact asciiCaseEq_trans_false hpeq haeq hfalse

/-! ## 3. `is_ident_name` verification -/

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem sliceGet_ofInt_nat {s : OdinString} {k : Nat}
    (hk : k < s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt k) = .ok (s[k]'hk) := by
  unfold sliceGet
  rw [int64_toInt_ofInt_nat (by omega)]
  have hneg : ¬ ((k : Int) < 0) := by omega
  simp only [hneg, ↓reduceDIte, Int.toNat_natCast, hk]

private theorem isIdentCont_eq (c : U8) :
    ((((((c >= (97 : U8)) && (c <= (122 : U8))) || ((c >= (65 : U8)) && (c <= (90 : U8)))) ||
       ((c >= (48 : U8)) && (c <= (57 : U8)))) || (c == (95 : U8)))) = isIdentCont c := by
  unfold isIdentCont isIdentStart
  cases (decide (c >= (97 : U8))) <;> cases (decide (c <= (122 : U8))) <;>
  cases (decide (c >= (65 : U8))) <;> cases (decide (c <= (90 : U8))) <;>
  cases (decide (c >= (48 : U8))) <;> cases (decide (c <= (57 : U8))) <;>
  cases (c == (95 : U8)) <;> rfl

private theorem isIdentStart_eq (c0 : U8) :
    ((((c0 >= (97 : U8)) && (c0 <= (122 : U8))) || ((c0 >= (65 : U8)) && (c0 <= (90 : U8)))) ||
      (c0 == (95 : U8))) = isIdentStart c0 := rfl

private theorem rangeLoopNat_ident (s : OdinString) (c0 : U8) (cur rem : Nat)
    (hbound : cur + rem ≤ s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    rangeLoopNat (cur : Int) rem c0
      (fun (i : I64) (st : U8) => do
        let mut c0 := st
        let c := (← sliceGet s i)
        if !((((((c >= (97 : U8)) && (c <= (122 : U8))) || ((c >= (65 : U8)) && (c <= (90 : U8)))) ||
               ((c >= (48 : U8)) && (c <= (57 : U8)))) || (c == (95 : U8)))) then do
          return LoopStep.ret false
        return LoopStep.cont c0) =
    if isIdentContFrom s cur rem then .ok (.done c0) else .ok (.ret false) := by
  induction rem generalizing cur with
  | zero => rfl
  | succ rem ih =>
    unfold rangeLoopNat isIdentContFrom
    have hlt : cur < s.size := by omega
    simp only [hlt, ↓reduceDIte]
    rw [sliceGet_ofInt_nat hlt hmax]
    simp only [result_bind_ok]
    rw [isIdentCont_eq]
    cases isIdentCont (s[cur]'hlt) with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
      have hcur1 : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
      rw [hcur1]
      exact ih (cur + 1) (by omega)
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]

/-- Exact specification of `cse.is_ident_name` on all bounded strings (zero UB). -/
theorem is_ident_name_exact (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    is_ident_name s = .ok (isIdentNameSpec s) := by
  unfold is_ident_name isIdentNameSpec sliceLen
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte, result_bind_ok]
  have hto_sz : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) :=
    int64_toInt_ofInt_nat hmax
  by_cases h0 : s.size = 0
  · have hbeq : (Int64.ofInt (s.size : Int) == (0 : I64)) = true := by simp [h0]
    have hnpos : ¬ (0 < s.size) := by omega
    simp only [hbeq, hnpos, ↓reduceIte, ↓reduceDIte, result_pure_eq]
  · have hpos : 0 < s.size := Nat.pos_of_ne_zero h0
    have hbeq : (Int64.ofInt (s.size : Int) == (0 : I64)) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have := congrArg Int64.toInt heq
      rw [hto_sz] at this
      change (s.size : Int) = 0 at this
      omega
    simp only [hbeq, Bool.false_eq_true, hpos, ↓reduceIte, ↓reduceDIte]
    have hget0 : sliceGet s (0 : I64) = .ok (s[0]'hpos) := by
      simpa using sliceGet_ofInt_nat hpos hmax
    rw [hget0]
    simp only [result_bind_ok, isIdentStart_eq]
    by_cases hs0 : isIdentStart (s[0]'hpos) = true
    · simp only [hs0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      unfold rangeLoop
      have h1 : (1 : I64).toInt = 1 := rfl
      rw [h1, hto_sz]
      by_cases h1lt : (1 : Int) < (s.size : Int)
      · simp only [h1lt, ↓reduceIte]
        have hrem : ((s.size : Int) - 1).toNat = s.size - 1 := by omega
        rw [hrem]
        have hloop := rangeLoopNat_ident s (s[0]'hpos) 1 (s.size - 1) (by omega) hmax
        have h1eq : ((1 : Nat) : Int) = (1 : Int) := rfl
        rw [h1eq] at hloop
        rw [hloop]
        cases isIdentContFrom s 1 (s.size - 1) <;> rfl
      · simp only [h1lt, ↓reduceIte, result_bind_ok, result_pure_eq]
        have hsz1 : s.size = 1 := by omega
        simp only [hsz1, Nat.sub_self, isIdentContFrom]
    · have hsf : isIdentStart (s[0]'hpos) = false := Bool.eq_false_iff.mpr hs0
      simp only [hsf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, result_pure_eq]

private theorem isIdentContFrom_true_iff (s : OdinString) (cur rem : Nat)
    (hbound : cur + rem ≤ s.size) :
    isIdentContFrom s cur rem = true ↔
      ∀ i (hi : i < s.size), cur ≤ i → i < cur + rem → isIdentCont (s[i]'hi) = true := by
  induction rem generalizing cur with
  | zero =>
    constructor
    · intro _ i _ h1 h2; omega
    · intro _; rfl
  | succ rem ih =>
    unfold isIdentContFrom
    have hlt : cur < s.size := by omega
    simp only [hlt, ↓reduceDIte]
    cases hc : isIdentCont (s[cur]'hlt) with
    | true =>
      simp only [↓reduceIte]
      rw [ih (cur + 1) (by omega)]
      constructor
      · intro hrest i hi h1 h2
        by_cases hci : i = cur
        · subst hci; exact hc
        · exact hrest i hi (by omega) (by omega)
      · intro hall i hi h1 h2
        exact hall i hi (by omega) (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; exact False.elim h
      · intro hall
        have := hall cur hlt (Nat.le_refl cur) (by omega)
        rw [hc] at this
        exact Bool.false_ne_true this

/-- Relational characterization of `cse.is_ident_name`: `[a-zA-Z_][a-zA-Z0-9_]*`. -/
theorem is_ident_name_iff (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    is_ident_name s = .ok true ↔ isIdentNameProp s := by
  rw [is_ident_name_exact s hmax, result_ok_inj]
  unfold isIdentNameSpec
  by_cases hpos : 0 < s.size
  · simp only [hpos, ↓reduceDIte]
    cases hs0 : isIdentStart (s[0]'hpos) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; exact False.elim h
      · intro ⟨_, h0, _⟩; rw [hs0] at h0; exact Bool.false_ne_true h0
    | true =>
      simp only [↓reduceIte]
      rw [isIdentContFrom_true_iff s 1 (s.size - 1) (by omega)]
      unfold isIdentNameProp
      constructor
      · intro h; exact ⟨hpos, hs0, fun i hi h1 => h i hi h1 (by omega)⟩
      · intro ⟨_, _, h⟩ i hi h1 _; exact h i hi h1
  · simp only [hpos, ↓reduceDIte]
    unfold isIdentNameProp
    constructor
    · intro h; exact Bool.noConfusion h
    · intro ⟨hp, _⟩; exact absurd hp hpos

/-- Empty string is rejected by `is_ident_name`. -/
theorem is_ident_name_empty_false : is_ident_name #[] = .ok false := by
  rw [is_ident_name_exact #[] (by decide)]; rfl

private theorem isIdentStart_true_iff (b : U8) :
    isIdentStart b = true ↔
      (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨ b.toNat = 95 := by
  unfold isIdentStart
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      u8_ge_true_iff, u8_le_true_iff, u8_ge_true_iff, u8_le_true_iff, beq_iff_eq]
  constructor
  · intro h
    rcases h with (h1 | h2) | h3
    · left; exact h1
    · right; left; exact h2
    · right; right; rw [h3]; rfl
  · intro h
    rcases h with h1 | h2 | h3
    · left; left; exact h1
    · left; right; exact h2
    · right
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h3

private theorem isIdentCont_true_iff (b : U8) :
    isIdentCont b = true ↔
      (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨
      b.toNat = 95 ∨ (48 ≤ b.toNat ∧ b.toNat ≤ 57) := by
  unfold isIdentCont
  rw [Bool.or_eq_true, isIdentStart_true_iff, Bool.and_eq_true, u8_ge_true_iff, u8_le_true_iff]
  constructor
  · intro h
    rcases h with (h1 | h2 | h3) | h4
    · left; exact h1
    · right; left; exact h2
    · right; right; left; exact h3
    · right; right; right; exact h4
  · intro h
    rcases h with h1 | h2 | h3 | h4
    · left; left; exact h1
    · left; right; left; exact h2
    · left; right; right; exact h3
    · right; exact h4

/-- Any string starting with an ASCII digit `'0'..'9'` is rejected by `is_ident_name`. -/
theorem is_ident_name_leading_digit_false (s : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt)
    (hpos : 0 < s.size)
    (hlo : (48 : U8) ≤ s[0]'hpos) (hhi : s[0]'hpos ≤ (57 : U8)) :
    is_ident_name s = .ok false := by
  rw [is_ident_name_exact s hmax, result_ok_inj]
  unfold isIdentNameSpec
  simp only [hpos, ↓reduceDIte]
  have h1 : 48 ≤ (s[0]'hpos).toNat := hlo
  have h2 : (s[0]'hpos).toNat ≤ 57 := hhi
  have hnot : isIdentStart (s[0]'hpos) = false := by
    cases hst : isIdentStart (s[0]'hpos) with
    | false => rfl
    | true =>
      have := (isIdentStart_true_iff _).mp hst
      omega
  simp [hnot]

/-! ## 4. Every certified-core function/aggregate name is a valid SQL identifier -/

private theorem isIdentStart_of_lower_eq {b c : U8}
    (heq : odinAsciiToLower b = odinAsciiToLower c)
    (hc : isIdentStart c = true) : isIdentStart b = true := by
  have hn := congrArg UInt8.toNat heq
  rw [odinAsciiToLower_toNat, odinAsciiToLower_toNat] at hn
  rw [isIdentStart_true_iff] at hc ⊢
  split at hn <;> split at hn <;> omega

private theorem isIdentCont_of_lower_eq {b c : U8}
    (heq : odinAsciiToLower b = odinAsciiToLower c)
    (hc : isIdentCont c = true) : isIdentCont b = true := by
  have hn := congrArg UInt8.toNat heq
  rw [odinAsciiToLower_toNat, odinAsciiToLower_toNat] at hn
  rw [isIdentCont_true_iff] at hc ⊢
  split at hn <;> split at hn <;> omega

private theorem isIdentNameProp_of_asciiCaseEq {u v : OdinString}
    (heq : asciiCaseEq u v = true) (hv : isIdentNameSpec v = true) :
    isIdentNameProp u := by
  rw [asciiCaseEq_true_iff] at heq
  obtain ⟨hsz, hbytes⟩ := heq
  unfold isIdentNameSpec at hv
  by_cases hpos : 0 < v.size
  · simp only [hpos, ↓reduceDIte] at hv
    cases hv0 : isIdentStart (v[0]'hpos) with
    | false => simp [hv0] at hv
    | true =>
      simp only [hv0, ↓reduceIte] at hv
      have hrest := (isIdentContFrom_true_iff v 1 (v.size - 1) (by omega)).mp hv
      refine ⟨by omega, ?_, ?_⟩
      · exact isIdentStart_of_lower_eq (hbytes 0 (by omega)) hv0
      · intro i hi h1
        exact isIdentCont_of_lower_eq (hbytes i hi) (hrest i (by omega) h1 (by omega))
  · simp [hpos] at hv

/-- Every string accepted by `is_pure_func` or `is_core_agg` is also a valid identifier (`is_ident_name = .ok true`). -/
theorem certified_core_names_are_valid_idents (name : OdinString)
    (h : is_pure_func name = .ok true ∨ is_core_agg name = .ok true) :
    is_ident_name name = .ok true := by
  have hmax : (name.size : Int) ≤ i64MaxInt := by
    rcases h with hp | ha
    · have ⟨_, hle⟩ := is_pure_func_length_bounds name hp; unfold i64MaxInt; omega
    · have hlen := is_core_agg_length_bounds name ha; unfold i64MaxInt; omega
  rw [is_ident_name_iff name hmax]
  rcases h with hp | ha
  · have hascii := is_pure_func_true_isAscii hp
    rw [is_pure_func_exact name hascii] at hp
    have hspec : isPureFuncSpec name = true := Result.ok.inj hp
    unfold isPureFuncSpec at hspec
    rw [List.any_eq_true] at hspec
    obtain ⟨n, hnmem, hneq⟩ := hspec
    have hall : pureFuncNames.all isIdentNameSpec = true := rfl
    exact isIdentNameProp_of_asciiCaseEq hneq ((List.all_eq_true.mp hall) n hnmem)
  · have hascii := is_core_agg_true_isAscii ha
    rw [is_core_agg_exact name hascii] at ha
    have hspec : isCoreAggSpec name = true := Result.ok.inj ha
    unfold isCoreAggSpec at hspec
    rw [List.any_eq_true] at hspec
    obtain ⟨n, hnmem, hneq⟩ := hspec
    have hall : coreAggNames.all isIdentNameSpec = true := rfl
    exact isIdentNameProp_of_asciiCaseEq hneq ((List.all_eq_true.mp hall) n hnmem)

/-! ## 5. Golden vectors -/

/-- Golden vectors for `is_pure_func`, `is_core_agg`, and `is_ident_name`. -/
theorem cse_golden_vectors :
    -- Case-insensitive pure scalar functions
    is_pure_func #[(108 : U8), 111, 119, 101, 114] = .ok true ∧                       -- "lower"
    is_pure_func #[(68 : U8), 97, 116, 101, 95, 84, 114, 117, 110, 99] = .ok true ∧   -- "Date_Trunc"
    is_pure_func #[(114 : U8), 101, 103, 101, 120, 112, 95, 109, 97, 116, 99, 104, 101, 115] = .ok true ∧ -- "regexp_matches"
    -- Impure/non-pure functions rejected by is_pure_func
    is_pure_func #[(82 : U8), 65, 78, 68, 79, 77] = .ok false ∧                       -- "RANDOM"
    is_pure_func #[(78 : U8), 79, 87] = .ok false ∧                                   -- "NOW"
    is_pure_func #[(67 : U8), 65, 83, 84] = .ok false ∧                               -- "CAST"
    is_pure_func #[] = .ok false ∧                                                    -- ""
    -- Case-insensitive core aggregates
    is_core_agg #[(99 : U8), 111, 117, 110, 116] = .ok true ∧                         -- "count"
    is_core_agg #[(83 : U8), 117, 109] = .ok true ∧                                   -- "Sum"
    is_core_agg #[(77 : U8), 97, 120] = .ok true ∧                                    -- "Max"
    is_core_agg #[(65 : U8), 66, 83] = .ok false ∧                                    -- "ABS" (scalar, not agg)
    is_core_agg #[(83 : U8), 84, 68, 68, 69, 86] = .ok false ∧                        -- "STDDEV"
    -- Identifier boundary checks
    is_ident_name #[(95 : U8), 97, 49] = .ok true ∧                                   -- "_a1"
    is_ident_name #[(65 : U8), 95, 57] = .ok true ∧                                   -- "A_9"
    is_ident_name #[(48 : U8), 97, 98, 99] = .ok false ∧                              -- "0abc"
    is_ident_name #[(97 : U8), 45, 98] = .ok false ∧                                  -- "a-b"
    is_ident_name #[(97 : U8), 46, 98] = .ok false := by                              -- "a.b"
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [is_pure_func_exact _ (isAscii_of_list_all _ rfl)]; rfl
  · rw [is_pure_func_exact _ (isAscii_of_list_all _ rfl)]; rfl
  · rw [is_pure_func_exact _ (isAscii_of_list_all _ rfl)]; rfl
  · rw [is_pure_func_exact _ (isAscii_of_list_all _ rfl)]; rfl
  · rw [is_pure_func_exact _ (isAscii_of_list_all _ rfl)]; rfl
  · rw [is_pure_func_exact _ (isAscii_of_list_all _ rfl)]; rfl
  · rw [is_pure_func_exact _ (isAscii_of_list_all _ rfl)]; rfl
  · rw [is_core_agg_exact _ (isAscii_of_list_all _ rfl)]; rfl
  · rw [is_core_agg_exact _ (isAscii_of_list_all _ rfl)]; rfl
  · rw [is_core_agg_exact _ (isAscii_of_list_all _ rfl)]; rfl
  · rw [is_core_agg_exact _ (isAscii_of_list_all _ rfl)]; rfl
  · rw [is_core_agg_exact _ (isAscii_of_list_all _ rfl)]; rfl
  · rw [is_ident_name_exact _ (by decide)]; rfl
  · rw [is_ident_name_exact _ (by decide)]; rfl
  · rw [is_ident_name_exact _ (by decide)]; rfl
  · rw [is_ident_name_exact _ (by decide)]; rfl
  · rw [is_ident_name_exact _ (by decide)]; rfl

end TinyQueryVerified.Stage20CseProof
