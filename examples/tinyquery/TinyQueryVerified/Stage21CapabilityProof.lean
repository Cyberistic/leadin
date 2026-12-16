import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage21CapabilityCaptured
import TinyQueryVerified.Stage21CapabilitySpec

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage21CapabilityCaptured
open TinyQueryVerified.Stage21CapabilitySpec

namespace TinyQueryVerified.Stage21CapabilityProof

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) :=
  Int64.toBitVec_inj.mp (by simp [Int64.toBitVec_ofInt, BitVec.ofInt_natCast])

private theorem int64_toInt_ofNat_le {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofNat n).toInt = (n : Int) := by
  rw [int64_ofNat_eq_ofInt]
  exact int64_toInt_ofInt_nat hmax

private theorem int64_ge_zero_ofNat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    decide (Int64.ofNat n ≥ (0 : I64)) = true := by
  have hle : (0 : I64) ≤ Int64.ofNat n := by
    rw [Int64.le_iff_toInt_le, int64_toInt_ofNat_le hmax]
    have h0 : (0 : I64).toInt = 0 := by decide
    omega
  exact decide_eq_true hle

private theorem int64_neg1_ge_zero : decide ((-1 : I64) ≥ (0 : I64)) = false := by
  decide

private theorem odinStringToUpper_ok_of_ascii (s : OdinString) (hascii : isAsciiStr s) :
    odinStringToUpper s = .ok (upperAscii s) := by
  unfold odinStringToUpper upperAscii
  have hnot : s.any (fun b => b >= (128 : U8)) = false := by
    rw [Bool.eq_false_iff]
    intro hany
    rw [Array.any_eq_true] at hany
    obtain ⟨j, hj, hge⟩ := hany
    have hlt := hascii j hj
    have hge' : (128 : U8) ≤ s[j]'hj := of_decide_eq_true hge
    exact absurd hlt (UInt8.not_lt.mpr hge')
  simp [hnot]

private theorem odinStringIndexAux_ge_zero (s sub : OdinString) (i rem : Nat)
    (hbound : ((i + rem : Nat) : Int) ≤ i64MaxInt) :
    decide (odinStringIndexAux s sub i rem ≥ (0 : I64)) = containsSubBoolAux s sub i rem := by
  induction rem generalizing i with
  | zero =>
    unfold odinStringIndexAux containsSubBoolAux
    exact int64_neg1_ge_zero
  | succ rem ih =>
    unfold odinStringIndexAux containsSubBoolAux
    split
    · split
      · exact int64_ge_zero_ofNat (by omega)
      · exact ih (i + 1) (by omega)
    · exact int64_neg1_ge_zero

private theorem odinStringContains_ok (s sub : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) :
    odinStringContains s sub = .ok (containsSubBool s sub) := by
  unfold odinStringContains odinStringIndex containsSubBool
  have hnotgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hnotgt, ↓reduceIte]
  by_cases h0 : sub.size = 0
  · simp [h0]
  · have h0b : (sub.size == 0) = false := beq_eq_false_iff_ne.mpr h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : sub.size > s.size
    · simp only [hgt, ↓reduceIte, result_bind_ok, result_pure_eq]
      congr 1
    · simp only [hgt, ↓reduceIte, result_bind_ok, result_pure_eq]
      congr 1
      have hsubpos : 1 ≤ sub.size := by omega
      exact odinStringIndexAux_ge_zero s sub 0 (s.size - sub.size + 1) (by omega)

private theorem odinStringMatchAt_iff (s sub : OdinString) (pos k : Nat) (hk : k ≤ sub.size) :
    odinStringMatchAt s sub pos k = true ↔
      (k = 0 ∨ ∃ hsz : pos + k ≤ s.size, ∀ j (hj : j < k), s[pos + j]'(by omega) = sub[j]'(by omega)) := by
  induction k with
  | zero =>
    simp [odinStringMatchAt]
  | succ k ih =>
    unfold odinStringMatchAt
    constructor
    · intro h
      split at h
      · rename_i h1
        split at h
        · rename_i h2
          split at h
          · rename_i heq
            have hprev := (ih (by omega)).mp h
            right
            refine ⟨by omega, ?_⟩
            intro j hj
            by_cases hjk : j = k
            · subst hjk
              exact eq_of_beq heq
            · rcases hprev with hz | ⟨_, hall⟩
              · omega
              · exact hall j (by omega)
          · cases h
        · cases h
      · cases h
    · intro h
      rcases h with hz | ⟨hsz, hall⟩
      · omega
      · have h1 : pos + k < s.size := by omega
        have h2 : k < sub.size := by omega
        have heq : (s[pos + k]'h1 == sub[k]'h2) = true := beq_iff_eq.mpr (hall k (by omega))
        simp only [h1, h2, heq, ↓reduceDIte, ↓reduceIte]
        apply (ih (by omega)).mpr
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · exact Or.inr ⟨by omega, fun j hj => hall j (by omega)⟩

private theorem containsSubBoolAux_iff (s sub : OdinString) (i rem : Nat) (hne : sub.size > 0) :
    containsSubBoolAux s sub i rem = true ↔
      ∃ pos, i ≤ pos ∧ pos < i + rem ∧ hasSubAt s sub pos := by
  induction rem generalizing i with
  | zero =>
    unfold containsSubBoolAux
    constructor
    · intro h; cases h
    · intro ⟨pos, h1, h2, _⟩; omega
  | succ rem ih =>
    unfold containsSubBoolAux
    by_cases hle : i + sub.size ≤ s.size
    · simp only [hle, ↓reduceIte]
      by_cases hm : odinStringMatchAt s sub i sub.size = true
      · simp only [hm, ↓reduceIte, true_iff]
        have hma := (odinStringMatchAt_iff s sub i sub.size (Nat.le_refl _)).mp hm
        rcases hma with hz | ⟨hsz, hall⟩
        · omega
        · exact ⟨i, Nat.le_refl _, by omega, ⟨hsz, hall⟩⟩
      · have hmf : odinStringMatchAt s sub i sub.size = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        rw [ih (i + 1)]
        constructor
        · intro ⟨pos, h1, h2, hsub⟩
          exact ⟨pos, by omega, by omega, hsub⟩
        · intro ⟨pos, h1, h2, hsub⟩
          by_cases hpi : pos = i
          · subst hpi
            exfalso
            apply hm
            rcases hsub with ⟨hsz, hall⟩
            exact (odinStringMatchAt_iff s sub pos sub.size (Nat.le_refl _)).mpr (Or.inr ⟨hsz, hall⟩)
          · exact ⟨pos, by omega, by omega, hsub⟩
    · simp only [hle, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro ⟨pos, h1, _, hsz, _⟩
      omega

private theorem containsSubBool_iff (s sub : OdinString) (hne : sub.size > 0) :
    containsSubBool s sub = true ↔ containsSubProp s sub := by
  unfold containsSubBool containsSubProp
  have h0 : (sub.size == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  by_cases hgt : sub.size > s.size
  · simp only [hgt, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨pos, hsz, _⟩
    omega
  · simp only [hgt, ↓reduceIte]
    rw [containsSubBoolAux_iff s sub 0 (s.size - sub.size + 1) hne]
    constructor
    · intro ⟨pos, _, _, hsub⟩; exact ⟨pos, hsub⟩
    · intro ⟨pos, hsub⟩
      rcases hsub with ⟨hsz, hall⟩
      exact ⟨pos, Nat.zero_le _, by omega, ⟨hsz, hall⟩⟩

private theorem colHasNullsOrderSpec_iff (c : OdinString) :
    colHasNullsOrderSpec c = true ↔ colHasNullsOrderProp c := by
  unfold colHasNullsOrderSpec colHasNullsOrderProp
  simp only [Bool.or_eq_true]
  have h1 : nullsFirstBytes.size > 0 := by decide
  have h2 : nullsLastBytes.size > 0 := by decide
  rw [containsSubBool_iff (upperAscii c) nullsFirstBytes h1,
      containsSubBool_iff (upperAscii c) nullsLastBytes h2]

private def anyFrom (cols : OdinSlice OdinString) (idx : Nat) : Bool :=
  if h : idx < cols.size then
    if colHasNullsOrderSpec (cols[idx]'h) then true else anyFrom cols (idx + 1)
  else false
termination_by cols.size - idx

private theorem anyFrom_iff (cols : OdinSlice OdinString) (idx : Nat) :
    anyFrom cols idx = true ↔ ∃ (j : Nat) (hj : j < cols.size), idx ≤ j ∧ colHasNullsOrderSpec (cols[j]'hj) = true := by
  unfold anyFrom
  split
  · rename_i hlt
    by_cases hc : colHasNullsOrderSpec (cols[idx]'hlt) = true
    · simp only [hc, ↓reduceIte, true_iff]
      exact ⟨idx, hlt, Nat.le_refl _, hc⟩
    · have hcf : colHasNullsOrderSpec (cols[idx]'hlt) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      rw [anyFrom_iff cols (idx + 1)]
      constructor
      · intro ⟨j, hj, hge, hcol⟩; exact ⟨j, hj, by omega, hcol⟩
      · intro ⟨j, hj, hge, hcol⟩
        by_cases hji : j = idx
        · subst hji; exact absurd hcol hc
        · exact ⟨j, hj, by omega, hcol⟩
  · rename_i hge
    simp only [Bool.false_eq_true, false_iff]
    intro ⟨j, hj, hle, _⟩
    omega
termination_by cols.size - idx

private theorem anyFrom_zero_eq_any (cols : OdinSlice OdinString) :
    anyFrom cols 0 = hasNullsOrderSpec cols := by
  apply Bool.eq_iff_iff.mpr
  rw [anyFrom_iff, hasNullsOrderSpec, Array.any_eq_true]
  constructor
  · intro ⟨j, hj, _, hc⟩; exact ⟨j, hj, hc⟩
  · intro ⟨j, hj, hc⟩; exact ⟨j, hj, Nat.zero_le _, hc⟩

private theorem has_nulls_order_loop_aux (cols : OdinSlice OdinString) (idx : Nat)
    (hascii : ∀ j (hj : j < cols.size), isAsciiStr (cols[j]'hj))
    (hsz : ∀ j (hj : j < cols.size), ((cols[j]'hj).size : Int) ≤ i64MaxInt) :
    (sliceLoopAux cols idx ()
      (fun (c : OdinString) (__idx_2 : I64) (__bst_3 : Unit) => do
        let __init_4 : OdinString := (← odinStringToUpper (c))
        let mut u : OdinString := __init_4
        if (← (if (← odinStringContains (u) nullsFirstBytes) then pure true else (do pure ((← odinStringContains (u) nullsLastBytes))))) then do
          return LoopStep.ret (true)
        return LoopStep.cont ()) : Result (LoopOut Unit OdinBool)) =
      .ok (if anyFrom cols idx then LoopOut.ret true else LoopOut.done ()) := by
  unfold sliceLoopAux anyFrom
  split
  · rename_i hlt
    have hup := odinStringToUpper_ok_of_ascii (cols[idx]'hlt) (hascii idx hlt)
    have husz : ((upperAscii (cols[idx]'hlt)).size : Int) ≤ i64MaxInt := by
      have : (upperAscii (cols[idx]'hlt)).size = (cols[idx]'hlt).size := by
        unfold upperAscii; simp
      rw [this]; exact hsz idx hlt
    have hc1 := odinStringContains_ok (upperAscii (cols[idx]'hlt)) nullsFirstBytes husz
    have hc2 := odinStringContains_ok (upperAscii (cols[idx]'hlt)) nullsLastBytes husz
    simp only [hup, result_bind_ok, hc1]
    cases h1 : containsSubBool (upperAscii (cols[idx]'hlt)) nullsFirstBytes
    · simp only [Bool.false_eq_true, ↓reduceIte, hc2, result_bind_ok, result_pure_eq]
      cases h2 : containsSubBool (upperAscii (cols[idx]'hlt)) nullsLastBytes
      · have hspec : colHasNullsOrderSpec (cols[idx]'hlt) = false := by
          unfold colHasNullsOrderSpec; simp [h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte, hspec, result_bind_ok]
        exact has_nulls_order_loop_aux cols (idx + 1) hascii hsz
      · have hspec : colHasNullsOrderSpec (cols[idx]'hlt) = true := by
          unfold colHasNullsOrderSpec; simp [h1, h2]
        simp only [↓reduceIte, hspec]
        rfl
    · have hspec : colHasNullsOrderSpec (cols[idx]'hlt) = true := by
        unfold colHasNullsOrderSpec; simp [h1]
      simp only [↓reduceIte, hspec]
      rfl
  · simp
termination_by cols.size - idx

/-- Universal exact specification and UB-freedom of `capability.odin:has_nulls_order`
    on ASCII column lists within `i64` length bounds. -/
theorem has_nulls_order_exact (cols : OdinSlice OdinString)
    (hcols : (cols.size : Int) ≤ i64MaxInt)
    (hascii : ∀ j (hj : j < cols.size), isAsciiStr (cols[j]'hj))
    (hsz : ∀ j (hj : j < cols.size), ((cols[j]'hj).size : Int) ≤ i64MaxInt) :
    has_nulls_order cols = Result.ok (hasNullsOrderSpec cols) := by
  unfold has_nulls_order sliceLoop
  have hnotgt : ¬ ((cols.size : Int) > i64MaxInt) := by omega
  simp only [hnotgt, ↓reduceIte]
  have hloop := has_nulls_order_loop_aux cols 0 hascii hsz
  have hbody :
      (sliceLoopAux cols 0 ()
        (fun (c : OdinString) (__idx_2 : I64) (__bst_3 : Unit) => do
          let __init_4 : OdinString := (← odinStringToUpper (c))
          let mut u : OdinString := __init_4
          if (← (if (← odinStringContains (u) ((#[(78 : U8), (85 : U8), (76 : U8), (76 : U8), (83 : U8), (32 : U8), (70 : U8), (73 : U8), (82 : U8), (83 : U8), (84 : U8)] : OdinString))) then pure true else (do pure ((← odinStringContains (u) ((#[(78 : U8), (85 : U8), (76 : U8), (76 : U8), (83 : U8), (32 : U8), (76 : U8), (65 : U8), (83 : U8), (84 : U8)] : OdinString))))))) then do
            return LoopStep.ret (true)
          return LoopStep.cont ()) : Result (LoopOut Unit OdinBool)) =
      .ok (if anyFrom cols 0 then LoopOut.ret true else LoopOut.done ()) := hloop
  rw [hbody, anyFrom_zero_eq_any]
  cases hasNullsOrderSpec cols <;> rfl

/-- Propositional iff characterization of `capability.odin:has_nulls_order`. -/
theorem has_nulls_order_iff (cols : OdinSlice OdinString)
    (hcols : (cols.size : Int) ≤ i64MaxInt)
    (hascii : ∀ j (hj : j < cols.size), isAsciiStr (cols[j]'hj))
    (hsz : ∀ j (hj : j < cols.size), ((cols[j]'hj).size : Int) ≤ i64MaxInt) :
    has_nulls_order cols = Result.ok true ↔ hasNullsOrderProp cols := by
  rw [has_nulls_order_exact cols hcols hascii hsz]
  constructor
  · intro h
    have hany : cols.any colHasNullsOrderSpec = true := Result.ok.inj h
    rw [Array.any_eq_true] at hany
    obtain ⟨j, hj, hc⟩ := hany
    exact ⟨j, hj, (colHasNullsOrderSpec_iff _).mp hc⟩
  · intro ⟨j, hj, hc⟩
    congr 1
    unfold hasNullsOrderSpec
    rw [Array.any_eq_true]
    exact ⟨j, hj, (colHasNullsOrderSpec_iff _).mpr hc⟩

/-- Empty sort-column list never has a `NULLS` ordering clause. -/
theorem has_nulls_order_empty :
    has_nulls_order #[] = Result.ok false := by
  rw [has_nulls_order_exact #[] (by unfold i64MaxInt; decide)
      (fun j hj => by simp at hj) (fun j hj => by simp at hj)]
  unfold hasNullsOrderSpec
  simp

/-- Appending two ASCII sort-column slices preserves `has_nulls_order` as a disjunction. -/
theorem has_nulls_order_append (a b : OdinSlice OdinString)
    (hab : ((a ++ b).size : Int) ≤ i64MaxInt)
    (hasciiA : ∀ j (hj : j < a.size), isAsciiStr (a[j]'hj))
    (hasciiB : ∀ j (hj : j < b.size), isAsciiStr (b[j]'hj))
    (hszA : ∀ j (hj : j < a.size), ((a[j]'hj).size : Int) ≤ i64MaxInt)
    (hszB : ∀ j (hj : j < b.size), ((b[j]'hj).size : Int) ≤ i64MaxInt) :
    has_nulls_order (a ++ b) = Result.ok true ↔
      has_nulls_order a = Result.ok true ∨ has_nulls_order b = Result.ok true := by
  have ha_le : (a.size : Int) ≤ i64MaxInt := by simp only [Array.size_append] at hab; omega
  have hb_le : (b.size : Int) ≤ i64MaxInt := by simp only [Array.size_append] at hab; omega
  have hasciiAB : ∀ j (hj : j < (a ++ b).size), isAsciiStr ((a ++ b)[j]'hj) := by
    intro j hj
    by_cases hlt : j < a.size
    · rw [Array.getElem_append_left hlt]; exact hasciiA j hlt
    · have hge : a.size ≤ j := Nat.le_of_not_lt hlt
      rw [Array.getElem_append_right hge]
      exact hasciiB (j - a.size) (by simp only [Array.size_append] at hj; omega)
  have hszAB : ∀ j (hj : j < (a ++ b).size), (((a ++ b)[j]'hj).size : Int) ≤ i64MaxInt := by
    intro j hj
    by_cases hlt : j < a.size
    · rw [Array.getElem_append_left hlt]; exact hszA j hlt
    · have hge : a.size ≤ j := Nat.le_of_not_lt hlt
      rw [Array.getElem_append_right hge]
      exact hszB (j - a.size) (by simp only [Array.size_append] at hj; omega)
  rw [has_nulls_order_iff (a ++ b) hab hasciiAB hszAB,
      has_nulls_order_iff a ha_le hasciiA hszA,
      has_nulls_order_iff b hb_le hasciiB hszB]
  unfold hasNullsOrderProp
  constructor
  · intro ⟨j, hj, hc⟩
    by_cases hlt : j < a.size
    · left
      rw [Array.getElem_append_left hlt] at hc
      exact ⟨j, hlt, hc⟩
    · right
      have hge : a.size ≤ j := Nat.le_of_not_lt hlt
      rw [Array.getElem_append_right hge] at hc
      exact ⟨j - a.size, by simp only [Array.size_append] at hj; omega, hc⟩
  · intro h
    rcases h with ⟨j, hj, hc⟩ | ⟨j, hj, hc⟩
    · refine ⟨j, by simp only [Array.size_append]; omega, ?_⟩
      rw [Array.getElem_append_left hj]; exact hc
    · refine ⟨a.size + j, by simp only [Array.size_append]; omega, ?_⟩
      rw [Array.getElem_append_right (Nat.le_add_right _ _)]
      simpa [Nat.add_sub_cancel_left] using hc

private theorem odinAsciiToUpper_idempotent (b : U8) :
    odinAsciiToUpper (odinAsciiToUpper b) = odinAsciiToUpper b := by
  unfold odinAsciiToUpper
  by_cases h : (decide (b ≥ (97 : U8)) && decide (b ≤ (122 : U8))) = true
  · simp only [h, ↓reduceIte]
    have hge : (97 : U8) ≤ b := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
    have hle : b ≤ (122 : U8) := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
    have h1 : b.toNat ≥ 97 := hge
    have h2 : b.toNat ≤ 122 := hle
    have h32 : (32 : U8) ≤ b := UInt8.le_iff_toNat_le.mpr (by have : (32 : U8).toNat = 32 := rfl; omega)
    have hsub : (b - (32 : U8)).toNat = b.toNat - 32 := by
      rw [UInt8.toNat_sub_of_le b 32 h32]; rfl
    have hnot : ¬ (b - (32 : U8) ≥ (97 : U8)) := by
      intro hc
      have hcn : (97 : U8).toNat ≤ (b - (32 : U8)).toNat := hc
      have h97 : (97 : U8).toNat = 97 := rfl
      omega
    simp [hnot]
  · simp [h]

private theorem upperAscii_idempotent (c : OdinString) :
    upperAscii (upperAscii c) = upperAscii c := by
  unfold upperAscii
  rw [Array.map_map]
  have hfn : odinAsciiToUpper ∘ odinAsciiToUpper = odinAsciiToUpper := by
    funext b; exact odinAsciiToUpper_idempotent b
  rw [hfn]

private theorem upperAscii_isAscii (c : OdinString) (hascii : isAsciiStr c) :
    isAsciiStr (upperAscii c) := by
  intro j hj
  unfold upperAscii at hj ⊢
  rw [Array.getElem_map]
  have hlt := hascii j (by simpa using hj)
  unfold odinAsciiToUpper
  by_cases h : (decide (c[j]'(by simpa using hj) ≥ (97 : U8)) && decide (c[j]'(by simpa using hj) ≤ (122 : U8))) = true
  · simp only [h, ↓reduceIte]
    have hge : (97 : U8) ≤ c[j]'(by simpa using hj) := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
    have hle : c[j]'(by simpa using hj) ≤ (122 : U8) := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
    have h1 : (c[j]'(by simpa using hj)).toNat ≥ 97 := hge
    have h2 : (c[j]'(by simpa using hj)).toNat ≤ 122 := hle
    have h32 : (32 : U8) ≤ c[j]'(by simpa using hj) := UInt8.le_iff_toNat_le.mpr (by have : (32 : U8).toNat = 32 := rfl; omega)
    have hsub : ((c[j]'(by simpa using hj)) - (32 : U8)).toNat = (c[j]'(by simpa using hj)).toNat - 32 := by
      rw [UInt8.toNat_sub_of_le _ 32 h32]; rfl
    have h128 : (128 : U8).toNat = 128 := rfl
    exact UInt8.lt_iff_toNat_lt.mpr (by omega)
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact hlt

/-- ASCII case-insensitivity: uppercasing a column leaves `has_nulls_order` unchanged,
    and mixed-case clauses (`"x nulls first"`, `"x Nulls Last"`) are detected. -/
theorem has_nulls_order_case_insensitive_ascii (c : OdinString)
    (hascii : isAsciiStr c) (hsz : (c.size : Int) ≤ i64MaxInt) :
    has_nulls_order #[c] = has_nulls_order #[upperAscii c] := by
  have hc1 : (#[c].size : Int) ≤ i64MaxInt := by simp only [Array.size_singleton]; unfold i64MaxInt; decide
  have hc2 : (#[upperAscii c].size : Int) ≤ i64MaxInt := by simp only [Array.size_singleton]; unfold i64MaxInt; decide
  have ha1 : ∀ j (hj : j < #[c].size), isAsciiStr (#[c][j]'hj) := by
    intro j hj; have : j = 0 := by simp at hj; omega
    subst this; exact hascii
  have hs1 : ∀ j (hj : j < #[c].size), ((#[c][j]'hj).size : Int) ≤ i64MaxInt := by
    intro j hj; have : j = 0 := by simp at hj; omega
    subst this; exact hsz
  have ha2 : ∀ j (hj : j < #[upperAscii c].size), isAsciiStr (#[upperAscii c][j]'hj) := by
    intro j hj; have : j = 0 := by simp at hj; omega
    subst this; exact upperAscii_isAscii c hascii
  have hs2 : ∀ j (hj : j < #[upperAscii c].size), ((#[upperAscii c][j]'hj).size : Int) ≤ i64MaxInt := by
    intro j hj; have : j = 0 := by simp at hj; omega
    subst this; unfold upperAscii; simpa using hsz
  rw [has_nulls_order_exact #[c] hc1 ha1 hs1,
      has_nulls_order_exact #[upperAscii c] hc2 ha2 hs2]
  congr 1
  unfold hasNullsOrderSpec colHasNullsOrderSpec
  simp [upperAscii_idempotent]

private theorem eval_single_ascii (c : OdinString) (b : Bool)
    (hascii : c.toList.all (fun x => decide (x < (128 : U8))) = true)
    (hsz : (c.size : Int) ≤ i64MaxInt)
    (hspec : colHasNullsOrderSpec c = b) :
    has_nulls_order #[c] = Result.ok b := by
  have hc1 : (#[c].size : Int) ≤ i64MaxInt := by simp only [Array.size_singleton]; unfold i64MaxInt; decide
  have ha : isAsciiStr c := by
    intro j hj
    have hmem : c[j]'hj ∈ c.toList := Array.getElem_mem_toList hj
    exact of_decide_eq_true (List.all_eq_true.mp hascii (c[j]'hj) hmem)
  rw [has_nulls_order_exact #[c] hc1
      (fun j hj => by have h0 : j = 0 := by simp at hj; omega
                      subst h0; exact ha)
      (fun j hj => by have h0 : j = 0 := by simp at hj; omega
                      subst h0; exact hsz)]
  congr 1
  unfold hasNullsOrderSpec
  rw [← Array.any_toList]
  simp [hspec]

private theorem colHasNullsOrderSpec_eq_list (c : OdinString) :
    colHasNullsOrderSpec c =
      (containsSubBool (List.toArray (c.toList.map odinAsciiToUpper)) nullsFirstBytes ||
       containsSubBool (List.toArray (c.toList.map odinAsciiToUpper)) nullsLastBytes) := by
  unfold colHasNullsOrderSpec upperAscii
  have hm : c.map odinAsciiToUpper = (c.toList.map odinAsciiToUpper).toArray := by
    rw [← Array.toList_map, Array.toArray_toList]
  rw [hm]

/-- Machine-checked substring false-positive bugs in `capability.odin:186-192`:
    `has_nulls_order` performs raw `strings.contains` rather than SQL token parsing, so
    1. Identifier `"my_nulls first_col"` falsely triggers `true`.
    2. Quoted string literal `"'NULLS FIRST'"` falsely triggers `true`.
    3. Embedded `"a_nulls last_b"` falsely triggers `true`. -/
theorem has_nulls_order_substring_false_positive_bugs :
    let identCol : OdinString :=
      #[109, 121, 95, 110, 117, 108, 108, 115, 32, 102, 105, 114, 115, 116, 95, 99, 111, 108]
    let strLitCol : OdinString :=
      #[39, 78, 85, 76, 76, 83, 32, 70, 73, 82, 83, 84, 39]
    let embedCol : OdinString :=
      #[97, 95, 110, 117, 108, 108, 115, 32, 108, 97, 115, 116, 95, 98]
    has_nulls_order #[identCol] = Result.ok true ∧
    has_nulls_order #[strLitCol] = Result.ok true ∧
    has_nulls_order #[embedCol] = Result.ok true := by
  refine ⟨?_, ?_, ?_⟩
  · exact eval_single_ascii _ true (by decide) (by unfold i64MaxInt; decide) (by rw [colHasNullsOrderSpec_eq_list]; decide)
  · exact eval_single_ascii _ true (by decide) (by unfold i64MaxInt; decide) (by rw [colHasNullsOrderSpec_eq_list]; decide)
  · exact eval_single_ascii _ true (by decide) (by unfold i64MaxInt; decide) (by rw [colHasNullsOrderSpec_eq_list]; decide)

/-- Machine-checked whitespace false-negative bugs in `capability.odin:186-192`:
    valid SQL `NULLS` clauses with two spaces (`"x NULLS  FIRST"`) or a tab
    (`"x NULLS\tLAST"`) are silently missed (`false`), so legacy targets like MySQL
    skip the `IS NULL` rewrite! -/
theorem has_nulls_order_whitespace_false_negative_bugs :
    let dblSpace : OdinString :=
      #[120, 32, 78, 85, 76, 76, 83, 32, 32, 70, 73, 82, 83, 84]
    let tabSep : OdinString :=
      #[120, 32, 78, 85, 76, 76, 83, 9, 76, 65, 83, 84]
    has_nulls_order #[dblSpace] = Result.ok false ∧
    has_nulls_order #[tabSep] = Result.ok false := by
  refine ⟨?_, ?_⟩
  · exact eval_single_ascii _ false (by decide) (by unfold i64MaxInt; decide) (by rw [colHasNullsOrderSpec_eq_list]; decide)
  · exact eval_single_ascii _ false (by decide) (by unfold i64MaxInt; decide) (by rw [colHasNullsOrderSpec_eq_list]; decide)

/-- Golden positive/negative vectors for standard SQL ORDER BY clauses. -/
theorem has_nulls_order_golden_vectors :
    let nullsFirstLower : OdinString :=
      #[120, 32, 110, 117, 108, 108, 115, 32, 102, 105, 114, 115, 116]
    let nullsLastMixed : OdinString :=
      #[120, 32, 68, 69, 83, 67, 32, 78, 117, 108, 108, 115, 32, 76, 97, 115, 116]
    let plainAsc : OdinString := #[120, 32, 65, 83, 67]
    has_nulls_order #[plainAsc, nullsFirstLower] = Result.ok true ∧
    has_nulls_order #[nullsLastMixed] = Result.ok true ∧
    has_nulls_order #[plainAsc] = Result.ok false := by
  refine ⟨?_, ?_, ?_⟩
  · have h2 := eval_single_ascii #[120, 32, 110, 117, 108, 108, 115, 32, 102, 105, 114, 115, 116]
      true (by decide) (by unfold i64MaxInt; decide) (by rw [colHasNullsOrderSpec_eq_list]; decide)
    have ha1 : isAsciiStr #[120, 32, 65, 83, 67] := fun j hj =>
      of_decide_eq_true (List.all_eq_true.mp (by decide : (#[120, 32, 65, 83, 67] : OdinString).toList.all (fun x => decide (x < (128 : U8))) = true) _ (Array.getElem_mem_toList hj))
    have ha2 : isAsciiStr #[120, 32, 110, 117, 108, 108, 115, 32, 102, 105, 114, 115, 116] := fun j hj =>
      of_decide_eq_true (List.all_eq_true.mp (by decide : (#[120, 32, 110, 117, 108, 108, 115, 32, 102, 105, 114, 115, 116] : OdinString).toList.all (fun x => decide (x < (128 : U8))) = true) _ (Array.getElem_mem_toList hj))
    have hsplit : (#[#[120, 32, 65, 83, 67], #[120, 32, 110, 117, 108, 108, 115, 32, 102, 105, 114, 115, 116]] : OdinSlice OdinString) =
        #[#[120, 32, 65, 83, 67]] ++ #[#[120, 32, 110, 117, 108, 108, 115, 32, 102, 105, 114, 115, 116]] := rfl
    rw [hsplit]
    exact (has_nulls_order_append _ _ (by unfold i64MaxInt; decide)
      (fun j hj => by have h0 : j = 0 := by simp at hj; omega
                      subst h0; exact ha1)
      (fun j hj => by have h0 : j = 0 := by simp at hj; omega
                      subst h0; exact ha2)
      (fun j hj => by have h0 : j = 0 := by simp at hj; omega
                      subst h0; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun j hj => by have h0 : j = 0 := by simp at hj; omega
                      subst h0; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)).mpr (Or.inr h2)
  · exact eval_single_ascii _ true (by decide) (by unfold i64MaxInt; decide) (by rw [colHasNullsOrderSpec_eq_list]; decide)
  · exact eval_single_ascii _ false (by decide) (by unfold i64MaxInt; decide) (by rw [colHasNullsOrderSpec_eq_list]; decide)

end TinyQueryVerified.Stage21CapabilityProof
