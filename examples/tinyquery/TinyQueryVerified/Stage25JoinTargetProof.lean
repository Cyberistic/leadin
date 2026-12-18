import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage25JoinTargetCaptured
import TinyQueryVerified.Stage25JoinTargetSpec

namespace TinyQueryVerified.Stage25JoinTargetProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage25JoinTargetCaptured
open TinyQueryVerified.Stage25JoinTargetSpec

/-! ## Shared `Int64` / `slice` / `BitVec` helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  unfold i64MaxInt at h
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int64_toInt_ofNat {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofNat n).toInt = (n : Int) := by
  have heq : Int64.ofNat n = Int64.ofInt (n : Int) := by
    apply Int64.toBitVec_inj.mp
    simp [Int64.ofNat, Int64.ofInt]
  rw [heq]
  exact int64_toInt_ofInt_nat h

private theorem int64_ge_iff (a b : I64) : (a ≥ b) ↔ a.toInt ≥ b.toInt :=
  Int64.le_iff_toInt_le

private theorem int64_gt_iff (a b : I64) : (a > b) ↔ a.toInt > b.toInt :=
  Int64.lt_iff_toInt_lt

private theorem int64_sub_nat {a b : Nat} (hle : b ≤ a) (ha : (a : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) - Int64.ofInt (b : Int)).toInt = ((a - b : Nat) : Int) := by
  rw [Int64.toInt_sub, int64_toInt_ofInt_nat ha, int64_toInt_ofInt_nat (by omega)]
  unfold i64MaxInt at ha
  have hdiff : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
  rw [hdiff]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int64_add_nat {a b : Nat} (hsum : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) + Int64.ofInt (b : Int)) = Int64.ofInt ((a + b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_add, int64_toInt_ofInt_nat (by omega), int64_toInt_ofInt_nat (by omega),
    int64_toInt_ofInt_nat hsum]
  unfold i64MaxInt at hsum
  have hs : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by omega
  rw [hs]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int64_add_one_nat {a : Nat} (h : ((a + 1 : Nat) : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) + (1 : I64)).toInt = ((a + 1 : Nat) : Int) := by
  have h1 : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := rfl
  rw [h1, int64_add_nat h, int64_toInt_ofInt_nat h]

private theorem sliceLen_ok {α : Type} (s : Array α) (h : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hng : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp [hng]

private theorem sliceSub_ok_toInt {α : Type} (s : Array α) (lo hi : I64) (loN hiN : Nat)
    (hlo : lo.toInt = (loN : Int)) (hhi : hi.toInt = (hiN : Int))
    (hle : loN ≤ hiN) (hbound : hiN ≤ s.size) :
    sliceSub s lo hi = .ok (s.extract loN hiN) := by
  unfold sliceSub
  have h1 : ¬ (lo.toInt < 0) := by omega
  have h2 : ¬ (lo.toInt > hi.toInt) := by omega
  have hloN : lo.toInt.toNat = loN := by omega
  have hhiN : hi.toInt.toNat = hiN := by omega
  have h3 : ¬ (hiN > s.size) := by omega
  simp only [h1, h2, hloN, hhiN, h3, ↓reduceIte]

private theorem sliceGet_ok_toInt {α : Type} (s : Array α) (idx : I64) (idxN : Nat)
    (hidx : idx.toInt = (idxN : Int)) (hlt : idxN < s.size) :
    sliceGet s idx = .ok (s[idxN]'hlt) := by
  unfold sliceGet
  have h1 : ¬ (idx.toInt < 0) := by omega
  have hidxN : idx.toInt.toNat = idxN := by omega
  simp only [h1, ↓reduceDIte, hidxN, hlt]

/-! ## 1. `strings_has_suffix` (`#no_bounds_check` at `strings.odin:616`) & `last_segment` -/

private theorem strings_has_suffix_ok (s suffix : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) (hsuf : (suffix.size : Int) ≤ i64MaxInt) :
    strings_has_suffix s suffix = .ok (hasSuffixSpec s suffix) := by
  unfold strings_has_suffix hasSuffixSpec
  rw [sliceLen_ok s hs, sliceLen_ok suffix hsuf, result_bind_ok, result_bind_ok]
  have hge_iff : (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) ↔ s.size ≥ suffix.size := by
    rw [int64_ge_iff, int64_toInt_ofInt_nat hs, int64_toInt_ofInt_nat hsuf]; omega
  by_cases hle : s.size ≥ suffix.size
  · have hge : Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int) := hge_iff.mpr hle
    simp only [hge, hle, ↓reduceIte]
    rw [result_bind_ok, result_bind_ok, result_bind_ok]
    have hsub := sliceSub_ok_toInt s (Int64.ofInt s.size - Int64.ofInt suffix.size) (Int64.ofInt s.size)
      (s.size - suffix.size) s.size (int64_sub_nat hle hs) (int64_toInt_ofInt_nat hs) (by omega) (Nat.le_refl _)
    rw [hsub, result_bind_ok, result_pure_eq]
  · have hnge : ¬ (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) := fun h => hle (hge_iff.mp h)
    simp only [hnge, hle, ↓reduceIte, result_pure_eq]

private theorem matchAt_dot (s : OdinString) (pos : Nat) :
    odinStringMatchAt s #[(46 : U8)] pos 1 =
      if h : pos < s.size then s[pos]'h == (46 : U8) else false := by
  unfold odinStringMatchAt
  by_cases h : pos < s.size
  · have h1 : pos + 0 < s.size := by omega
    have h2 : (0 : Nat) < (#[(46 : U8)] : OdinString).size := by decide
    simp only [h, h1, h2, ↓reduceDIte]
    have hg0 : (#[(46 : U8)] : OdinString)[0]'h2 = (46 : U8) := rfl
    have hg1 : s[pos + 0]'h1 = s[pos]'h := by simp
    simp only [hg0, hg1]
    cases s[pos]'h == (46 : U8) <;> rfl
  · simp [h]

private theorem lastIndexAux_dot_eq (s : OdinString) :
    ∀ k, k ≤ s.size →
      odinStringLastIndexAux s #[(46 : U8)] k =
        match lastDotIndexAux s k with
        | some idx => Int64.ofNat idx
        | none => (-1 : I64) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hle
    have hlt : m < s.size := by omega
    unfold odinStringLastIndexAux lastDotIndexAux
    have hsz1 : (#[(46 : U8)] : OdinString).size = 1 := rfl
    rw [hsz1, matchAt_dot]
    simp only [hlt, ↓reduceDIte]
    by_cases hm : s[m]'hlt == (46 : U8)
    · simp [hm]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)

private theorem lastDotIndexAux_some_bounds (s : OdinString) :
    ∀ k idx (hle : k ≤ s.size), lastDotIndexAux s k = some idx →
      idx < k ∧ idx < s.size ∧
      ∀ j, idx < j → ∀ (hj : j < k), (s[j]'(Nat.lt_of_lt_of_le hj hle)) ≠ (46 : U8) := by
  intro k
  induction k with
  | zero => intro _ _ h; simp [lastDotIndexAux] at h
  | succ m ih =>
    intro idx hle hs
    have hlt : m < s.size := by omega
    unfold lastDotIndexAux at hs
    simp only [hlt, ↓reduceDIte] at hs
    by_cases hm : s[m]'hlt == (46 : U8)
    · simp only [hm, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      exact ⟨by omega, hlt, fun j hj1 hj2 => by omega⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨h1, h2, h4⟩ := ih idx (by omega) hs
      refine ⟨by omega, h2, fun j hj1 hj2 => ?_⟩
      by_cases hjm : j = m
      · subst hjm; exact fun heq => hm (beq_iff_eq.mpr heq)
      · exact h4 j hj1 (by omega)

private theorem lastDotIndexAux_none_nodot (s : OdinString) :
    ∀ k (hle : k ≤ s.size), lastDotIndexAux s k = none →
      ∀ j (hj : j < k), (s[j]'(Nat.lt_of_lt_of_le hj hle)) ≠ (46 : U8) := by
  intro k
  induction k with
  | zero => intro _ _ j hj; omega
  | succ m ih =>
    intro hle hn j hj
    have hlt : m < s.size := by omega
    unfold lastDotIndexAux at hn
    simp only [hlt, ↓reduceDIte] at hn
    by_cases hm : s[m]'hlt == (46 : U8)
    · simp [hm] at hn
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hn
      by_cases hjm : j = m
      · subst hjm; exact fun heq => hm (beq_iff_eq.mpr heq)
      · exact ih (by omega) hn j (by omega)

private theorem lastDotIndexAux_of_nodot (s : OdinString)
    (hnd : ∀ j (hj : j < s.size), s[j]'hj ≠ (46 : U8)) :
    ∀ k, k ≤ s.size → lastDotIndexAux s k = none := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hle
    have hlt : m < s.size := by omega
    unfold lastDotIndexAux
    simp only [hlt, ↓reduceDIte]
    have hne : (s[m]'hlt == (46 : U8)) = false := beq_false_of_ne (hnd m hlt)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (by omega)

private theorem last_segment_ok (s : OdinString) (hs : (s.size : Int) ≤ i64MaxInt) :
    last_segment s = .ok (lastSegmentSpec s) := by
  unfold last_segment lastSegmentSpec lastDotIndex odinStringLastIndex
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  have hsubsz : (#[(46 : U8)] : OdinString).size = 1 := rfl
  simp only [hgt, ↓reduceIte, hsubsz]
  by_cases he : s.size = 0
  · have h1 : (1 : Nat) > s.size := by omega
    simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, h1, result_bind_ok]
    have hneg : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
    simp [hneg, he, lastDotIndexAux, result_pure_eq]
  · have h1 : ¬ ((1 : Nat) > s.size) := by omega
    have hcnt : s.size - 1 + 1 = s.size := by omega
    simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, h1, hcnt, result_bind_ok]
    rw [lastIndexAux_dot_eq s s.size (Nat.le_refl _)]
    cases hld : lastDotIndexAux s s.size with
    | none =>
      have hneg : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
      simp [hneg, result_pure_eq]
    | some idx =>
      obtain ⟨_, hlt, _⟩ := lastDotIndexAux_some_bounds s s.size idx (Nat.le_refl _) hld
      have hge : Int64.ofNat idx ≥ (0 : I64) := by
        rw [int64_ge_iff, int64_toInt_ofNat (by omega)]
        have h0 : (0 : I64).toInt = 0 := rfl; omega
      simp only [hge, ↓reduceIte]
      rw [sliceLen_ok s hs, result_bind_ok]
      have hof : Int64.ofNat idx = Int64.ofInt (idx : Int) := by
        apply Int64.toInt_inj.mp; rw [int64_toInt_ofNat (by omega), int64_toInt_ofInt_nat (by omega)]
      have hlo : (Int64.ofNat idx + (1 : I64)).toInt = ((idx + 1 : Nat) : Int) := by
        rw [hof]; exact int64_add_one_nat (by omega)
      exact sliceSub_ok_toInt s (Int64.ofNat idx + (1 : I64)) (Int64.ofInt (s.size : Int))
        (idx + 1) s.size hlo (int64_toInt_ofInt_nat hs) (by omega) (Nat.le_refl _)

theorem strings_has_suffix_and_last_segment_exact (s suffix name : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) (hsuf : (suffix.size : Int) ≤ i64MaxInt)
    (hname : (name.size : Int) ≤ i64MaxInt) :
    strings_has_suffix s suffix = .ok (hasSuffixSpec s suffix) ∧
    last_segment name = .ok (lastSegmentSpec name) ∧
    (lastSegmentSpec name).size ≤ name.size ∧
    (∀ j (hj : j < (lastSegmentSpec name).size), (lastSegmentSpec name)[j]'hj ≠ (46 : U8)) ∧
    last_segment (lastSegmentSpec name) = .ok (lastSegmentSpec name) := by
  have hLen : (lastSegmentSpec name).size ≤ name.size := by
    unfold lastSegmentSpec lastDotIndex
    cases lastDotIndexAux name name.size with
    | none => exact Nat.le_refl _
    | some idx => rw [Array.size_extract]; omega
  have hNoDot : ∀ j (hj : j < (lastSegmentSpec name).size), (lastSegmentSpec name)[j]'hj ≠ (46 : U8) := by
    intro j hj
    unfold lastSegmentSpec lastDotIndex at hj ⊢
    revert hj
    cases hld : lastDotIndexAux name name.size with
    | none =>
      intro hj; exact lastDotIndexAux_none_nodot name name.size (Nat.le_refl _) hld j hj
    | some idx =>
      intro hj
      obtain ⟨_, hlt, hafter⟩ := lastDotIndexAux_some_bounds name name.size idx (Nat.le_refl _) hld
      rw [Array.getElem_extract]
      rw [Array.size_extract] at hj
      exact hafter (idx + 1 + j) (by omega) (by omega)
  have hIdem : last_segment (lastSegmentSpec name) = .ok (lastSegmentSpec name) := by
    let t := lastSegmentSpec name
    have ht_sz : (t.size : Int) ≤ i64MaxInt := by
      change ((lastSegmentSpec name).size : Int) ≤ i64MaxInt; omega
    have ht_eq : lastSegmentSpec t = t := by
      unfold lastSegmentSpec lastDotIndex
      rw [lastDotIndexAux_of_nodot t hNoDot t.size (Nat.le_refl _)]
    change last_segment t = .ok t
    rw [last_segment_ok t ht_sz, ht_eq]
  exact ⟨strings_has_suffix_ok s suffix hs hsuf, last_segment_ok name hname, hLen, hNoDot, hIdem⟩

/-! ## 2. `find` exactness and bounds -/

private theorem indexAux_dot_eq (s : OdinString) (hsz : (s.size : Int) ≤ i64MaxInt) :
    ∀ rem i, i + rem = s.size →
      ((odinStringIndexAux s #[(46 : U8)] i rem >= (0 : I64)) ↔ hasDotAux s i rem = true) := by
  intro rem
  induction rem with
  | zero => intro i _; unfold odinStringIndexAux hasDotAux; decide
  | succ k ih =>
    intro i hi
    have hlt : i < s.size := by omega
    have hsub : (#[(46 : U8)] : OdinString).size = 1 := rfl
    unfold odinStringIndexAux hasDotAux
    rw [hsub, matchAt_dot]
    have hle : i + 1 ≤ s.size := by omega
    simp only [hle, hlt, ↓reduceIte, ↓reduceDIte]
    by_cases hm : s[i]'hlt == (46 : U8)
    · simp only [hm, ↓reduceIte, iff_true]
      rw [int64_ge_iff, int64_toInt_ofNat (by omega)]
      have h0 : (0 : I64).toInt = 0 := rfl; omega
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)

private theorem odinStringContains_dot (s : OdinString) (hsz : (s.size : Int) ≤ i64MaxInt) :
    odinStringContains s #[(46 : U8)] = .ok (hasDot s) := by
  unfold odinStringContains odinStringIndex hasDot
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  have hsub : (#[(46 : U8)] : OdinString).size = 1 := rfl
  simp only [hgt, ↓reduceIte, hsub]
  by_cases he : s.size = 0
  · have h1 : (1 : Nat) > 0 := by decide
    simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, he, h1, hasDotAux, result_bind_ok, result_pure_eq]
    decide
  · have h1 : ¬ ((1 : Nat) > s.size) := by omega
    have hcnt : s.size - 1 + 1 = s.size := by omega
    simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, h1, hcnt, result_bind_ok, result_pure_eq]
    have hiff := indexAux_dot_eq s hsz s.size 0 (by omega)
    cases hd : hasDotAux s 0 s.size
    · have hf : ¬ (odinStringIndexAux s #[46] 0 s.size ≥ (0 : I64)) := by
        intro h; exact Bool.false_ne_true (hd ▸ hiff.mp h)
      exact congrArg Result.ok (decide_eq_false hf)
    · exact congrArg Result.ok (decide_eq_true (hiff.mpr hd))

private theorem findExact_loop (names : OdinSlice OdinString) (name : OdinString) :
    ∀ rem i, names.size - i = rem →
      sliceLoopAux names i () (fun (n : OdinString) (idx : I64) (_ : Unit) =>
        if (n == name) = true then pure (LoopStep.ret idx) else pure (LoopStep.cont ())) =
      .ok (match findExactAux names name i rem with
        | some j => LoopOut.ret (Int64.ofInt j)
        | none => LoopOut.done ()) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ (i < names.size) := by omega
    rw [sliceLoopAux]; simp [hge, findExactAux]
  | succ k ih =>
    intro i hi
    have hlt : i < names.size := by omega
    rw [sliceLoopAux, findExactAux]
    simp only [hlt, ↓reduceDIte]
    by_cases hm : names[i]'hlt == name
    · simp [hm, result_pure_eq, result_bind_ok]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
      exact ih (i + 1) (by omega)

private theorem findSuffix_loop (names : OdinSlice OdinString) (name : OdinString)
    (hname : (name.size : Int) ≤ i64MaxInt)
    (hnames : ∀ j (hj : j < names.size), ((names[j]'hj).size : Int) ≤ i64MaxInt) :
    ∀ rem i found, names.size - i = rem →
      (do
        match ← sliceLoopAux names i found (fun (n : OdinString) (idx : I64) (st : I64) => do
          let mut found : I64 := st
          if (← (if (← (if (← sliceLen n) > (← sliceLen name) then
                          (do pure (← strings_has_suffix n name))
                        else pure false)) = true
                 then (do pure ((← sliceGet n (((← sliceLen n) - (← sliceLen name)) - (1 : I64))) == (46 : U8)))
                 else pure false)) = true then do
            if found >= (0 : I64) then do
              return LoopStep.ret (-((1 : I64)))
            found := idx
          return LoopStep.cont found) with
        | .ret r => return r
        | .done d => return d) = .ok (findSuffixAux names name i found rem) := by
  intro rem
  induction rem with
  | zero =>
    intro i found hi
    have hge : ¬ (i < names.size) := by omega
    rw [sliceLoopAux, findSuffixAux]
    simp [hge, result_bind_ok, result_pure_eq]
  | succ k ih =>
    intro i found hi
    have hlt : i < names.size := by omega
    have hn : ((names[i]'hlt).size : Int) ≤ i64MaxInt := hnames i hlt
    let body := fun (n : OdinString) (idx : I64) (st : I64) => (do
      let mut found : I64 := st
      if (← (if (← (if (← sliceLen n) > (← sliceLen name) then
                      (do pure (← strings_has_suffix n name))
                    else pure false)) = true
             then (do pure ((← sliceGet n (((← sliceLen n) - (← sliceLen name)) - (1 : I64))) == (46 : U8)))
             else pure false)) = true then do
        if found >= (0 : I64) then do
          return LoopStep.ret (-((1 : I64)))
        found := idx
      return LoopStep.cont found : Result (LoopStep I64 I64))
    have hbody : body (names[i]'hlt) (Int64.ofInt i) found =
        if isDotSuffix (names[i]'hlt) name = true then
          if found >= (0 : I64) then .ok (LoopStep.ret (-((1 : I64))))
          else .ok (LoopStep.cont (Int64.ofInt i))
        else .ok (LoopStep.cont found) := by
      dsimp only [body]
      rw [sliceLen_ok (names[i]'hlt) hn, sliceLen_ok name hname, result_bind_ok, result_bind_ok]
      unfold isDotSuffix
      have hgt_iff : (Int64.ofInt ((names[i]'hlt).size : Int) > Int64.ofInt (name.size : Int)) ↔
          (names[i]'hlt).size > name.size := by
        rw [int64_gt_iff, int64_toInt_ofInt_nat hn, int64_toInt_ofInt_nat hname]; omega
      by_cases hgt : (names[i]'hlt).size > name.size
      · have hgtI : Int64.ofInt ((names[i]'hlt).size : Int) > Int64.ofInt (name.size : Int) := hgt_iff.mpr hgt
        simp only [hgt, hgtI, ↓reduceIte, ↓reduceDIte]
        rw [strings_has_suffix_ok (names[i]'hlt) name hn hname, result_bind_ok, result_pure_eq, result_bind_ok]
        cases hsuf : hasSuffixSpec (names[i]'hlt) name
        · simp [result_pure_eq]
        · simp only [↓reduceIte, Bool.true_and, result_bind_ok]
          have hdiff_toInt : (Int64.ofInt ((names[i]'hlt).size : Int) - Int64.ofInt (name.size : Int) - (1 : I64)).toInt =
              (((names[i]'hlt).size - name.size - 1 : Nat) : Int) := by
            rw [Int64.toInt_sub, int64_sub_nat (by omega) hn]
            have h1 : (1 : I64).toInt = 1 := rfl
            rw [h1]
            have heq : (((names[i]'hlt).size - name.size : Nat) : Int) - 1 =
                (((names[i]'hlt).size - name.size - 1 : Nat) : Int) := by omega
            rw [heq]
            unfold i64MaxInt at hn
            exact Int.bmod_eq_of_le (by omega) (by omega)
          rw [sliceGet_ok_toInt (names[i]'hlt) _ ((names[i]'hlt).size - name.size - 1) hdiff_toInt (by omega),
            result_bind_ok, result_pure_eq, result_bind_ok]
          cases hdot : (names[i]'hlt)[(names[i]'hlt).size - name.size - 1]'(by omega) == (46 : U8)
          · simp [result_pure_eq]
          · by_cases hf : found >= (0 : I64) <;> simp [hf, result_pure_eq]
      · have hngt : ¬ (Int64.ofInt ((names[i]'hlt).size : Int) > Int64.ofInt (name.size : Int)) :=
          fun h => hgt (hgt_iff.mp h)
        simp [hgt, hngt, result_pure_eq, result_bind_ok]
    change (do match ← sliceLoopAux names i found body with | .ret r => return r | .done d => return d) = _
    rw [sliceLoopAux, findSuffixAux]
    simp only [hlt, ↓reduceDIte, hbody]
    cases hds : isDotSuffix (names[i]'hlt) name
    · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
      exact ih (i + 1) found (by omega)
    · simp only [↓reduceIte]
      by_cases hf : found >= (0 : I64)
      · simp [hf, result_bind_ok, result_pure_eq]
      · simp only [hf, ↓reduceIte, result_bind_ok]
        exact ih (i + 1) (Int64.ofInt i) (by omega)

private theorem findExactAux_bounds (names : OdinSlice OdinString) (name : OdinString) :
    ∀ rem i j, i + rem = names.size → findExactAux names name i rem = some j →
      i ≤ j ∧ j < names.size := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h; simp [findExactAux] at h
  | succ k ih =>
    intro i j hi h
    have hlt : i < names.size := by omega
    unfold findExactAux at h
    simp only [hlt, ↓reduceDIte] at h
    by_cases hm : names[i]'hlt == name
    · simp only [hm, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨Nat.le_refl _, hlt⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨h1, h2⟩ := ih (i + 1) j (by omega) h
      exact ⟨by omega, h2⟩

private theorem findSuffixAux_bounds (names : OdinSlice OdinString) (name : OdinString)
    (hsz : (names.size : Int) ≤ i64MaxInt) :
    ∀ rem i found, i + rem = names.size →
      (found.toInt = -1 ∨ (0 ≤ found.toInt ∧ found.toInt < (names.size : Int))) →
      let r := findSuffixAux names name i found rem
      r.toInt = -1 ∨ (0 ≤ r.toInt ∧ r.toInt < (names.size : Int)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hf; exact hf
  | succ k ih =>
    intro i found hi hf
    have hlt : i < names.size := by omega
    unfold findSuffixAux
    simp only [hlt, ↓reduceDIte]
    cases isDotSuffix (names[i]'hlt) name
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) found (by omega) hf
    · simp only [↓reduceIte]
      by_cases hfg : found >= (0 : I64)
      · simp only [hfg, ↓reduceIte]; left; rfl
      · simp only [hfg, ↓reduceIte]
        apply ih (i + 1) (Int64.ofInt i) (by omega)
        right
        rw [int64_toInt_ofInt_nat (by omega)]
        omega

theorem find_exact_and_bounds (names : OdinSlice OdinString) (name : OdinString)
    (hsz : (names.size : Int) ≤ i64MaxInt) (hname : (name.size : Int) ≤ i64MaxInt)
    (hnames : ∀ j (hj : j < names.size), ((names[j]'hj).size : Int) ≤ i64MaxInt) :
    find names name = .ok (findSpec names name) ∧
    ((findSpec names name).toInt = -1 ∨
      (0 ≤ (findSpec names name).toInt ∧ (findSpec names name).toInt < (names.size : Int))) := by
  have hExact : find names name = .ok (findSpec names name) := by
    unfold find findSpec sliceLoop
    have hng : ¬ ((names.size : Int) > i64MaxInt) := by omega
    simp only [hng, ↓reduceIte]
    have hfl := findExact_loop names name names.size 0 (by omega)
    rw [hfl, result_bind_ok]
    cases hf : findExactAux names name 0 names.size with
    | some j => simp [result_pure_eq]
    | none =>
      simp only [result_pure_eq]
      rw [odinStringContains_dot name hname, result_bind_ok]
      cases hd : hasDot name
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact findSuffix_loop names name hname hnames names.size 0 (-1 : I64) (by omega)
      · simp
  have hBnd : (findSpec names name).toInt = -1 ∨
      (0 ≤ (findSpec names name).toInt ∧ (findSpec names name).toInt < (names.size : Int)) := by
    unfold findSpec
    cases hf : findExactAux names name 0 names.size with
    | some j =>
      have ⟨_, hlt⟩ := findExactAux_bounds names name names.size 0 j (by omega) hf
      right; rw [int64_toInt_ofInt_nat (by omega)]; omega
    | none =>
      cases hasDot name
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact findSuffixAux_bounds names name hsz names.size 0 (-1 : I64) (by omega) (Or.inl rfl)
      · left; rfl
  exact ⟨hExact, hBnd⟩

/-! ## 3. `col_target` exactness, bounds, & inner-fallback characterization -/

private theorem findLastSeg_loop (pair : OdinSlice OdinString) (ref : OdinString)
    (off : Nat) (hoff : off ≤ pair.size) (hsz : (pair.size : Int) ≤ i64MaxInt)
    (hpairs : ∀ j (hj : j < pair.size), ((pair[j]'hj).size : Int) ≤ i64MaxInt) :
    let sub := pair.extract off pair.size
    ∀ rem i, sub.size - i = rem →
      sliceLoopAux sub i () (fun (n : OdinString) (idx : I64) (_ : Unit) => do
        if ((← last_segment n) == ref) = true then
          return LoopStep.ret (Int64.ofInt (off : Int) + idx)
        return LoopStep.cont ()) =
      .ok (match findLastSegAux pair ref off i rem with
        | some j => LoopOut.ret (Int64.ofInt (j : Int))
        | none => LoopOut.done ()) := by
  intro sub rem
  have hsub_sz : sub.size = pair.size - off := by
    simp only [sub, Array.size_extract]; omega
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ (i < sub.size) := by omega
    rw [sliceLoopAux, findLastSegAux]
    simp [hge]
  | succ k ih =>
    intro i hi
    have hlt_sub : i < sub.size := by omega
    have hlt_pair : off + i < pair.size := by omega
    rw [sliceLoopAux, findLastSegAux]
    simp only [hlt_sub, hlt_pair, ↓reduceDIte]
    have hget : sub[i]'hlt_sub = pair[off + i]'hlt_pair := by
      simp only [sub, Array.getElem_extract]
    rw [hget, last_segment_ok (pair[off + i]'hlt_pair) (hpairs (off + i) hlt_pair), result_bind_ok]
    by_cases hm : lastSegmentSpec (pair[off + i]'hlt_pair) == ref
    · simp only [hm, ↓reduceIte, result_pure_eq, result_bind_ok]
      rw [int64_add_nat (by omega)]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
      exact ih (i + 1) (by omega)

private theorem findLastSegAux_bounds (pair : OdinSlice OdinString) (ref : OdinString) (off : Nat) :
    ∀ rem i j, off + i + rem = pair.size → findLastSegAux pair ref off i rem = some j →
      off + i ≤ j ∧ j < pair.size := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h; simp [findLastSegAux] at h
  | succ k ih =>
    intro i j hi h
    have hlt : off + i < pair.size := by omega
    unfold findLastSegAux at h
    simp only [hlt, ↓reduceDIte] at h
    by_cases hm : lastSegmentSpec (pair[off + i]'hlt) == ref
    · simp only [hm, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨Nat.le_refl _, hlt⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨h1, h2⟩ := ih (i + 1) j (by omega) h
      exact ⟨by omega, h2⟩

theorem col_target_exact_and_bounds (pair : OdinSlice OdinString) (nouter : I64) (ref : OdinString)
    (hsz : (pair.size : Int) ≤ i64MaxInt) (href : (ref.size : Int) ≤ i64MaxInt)
    (hpairs : ∀ j (hj : j < pair.size), ((pair[j]'hj).size : Int) ≤ i64MaxInt) :
    let res := colTargetSpec pair nouter ref
    col_target pair nouter ref = .ok res ∧
    (res.toInt = -1 ∨ (0 ≤ res.toInt ∧ res.toInt < (pair.size : Int))) ∧
    ((findSpec pair ref).toInt < 0 → 0 ≤ res.toInt →
      hasDot ref = false ∧ nouter.toInt ≤ res.toInt ∧ res.toInt < (pair.size : Int)) := by
  have ⟨hFindEq, hFindBnd⟩ := find_exact_and_bounds pair ref hsz href hpairs
  have hExact : col_target pair nouter ref = .ok (colTargetSpec pair nouter ref) := by
    unfold col_target colTargetSpec
    have h0i : (0 : I64).toInt = 0 := rfl
    have hlt0_iff : (nouter < (0 : I64)) ↔ nouter.toInt < 0 := by
      rw [Int64.lt_iff_toInt_lt, h0i]
    have hgt_iff : (nouter > Int64.ofInt (pair.size : Int)) ↔ nouter.toInt > (pair.size : Int) := by
      rw [int64_gt_iff, int64_toInt_ofInt_nat hsz]
    have href0_iff : (Int64.ofInt (ref.size : Int) == (0 : I64)) = true ↔ ref.size = 0 := by
      rw [beq_iff_eq]
      constructor
      · intro h
        have := congrArg Int64.toInt h
        rw [int64_toInt_ofInt_nat href, h0i] at this; omega
      · intro h
        apply Int64.toInt_inj.mp
        rw [int64_toInt_ofInt_nat href, h, h0i]; rfl
    by_cases hneg : nouter.toInt < 0
    · have h1 : nouter < (0 : I64) := hlt0_iff.mpr hneg
      have hbad : nouter.toInt < 0 ∨ nouter.toInt > (pair.size : Int) ∨ ref.size = 0 := Or.inl hneg
      simp only [h1, hbad, ↓reduceIte, result_pure_eq, result_bind_ok]
    · have h1 : ¬ (nouter < (0 : I64)) := fun h => hneg (hlt0_iff.mp h)
      simp only [h1, ↓reduceIte]
      rw [sliceLen_ok pair hsz, result_bind_ok]
      by_cases hgt : nouter.toInt > (pair.size : Int)
      · have h2 : decide (nouter > Int64.ofInt (pair.size : Int)) = true := decide_eq_true (hgt_iff.mpr hgt)
        have hbad : nouter.toInt < 0 ∨ nouter.toInt > (pair.size : Int) ∨ ref.size = 0 := Or.inr (Or.inl hgt)
        simp only [h2, hbad, ↓reduceIte, result_pure_eq, result_bind_ok]
      · have h2 : decide (nouter > Int64.ofInt (pair.size : Int)) = false :=
          decide_eq_false (fun h => hgt (hgt_iff.mp h))
        simp only [h2, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
        rw [sliceLen_ok ref href, result_bind_ok]
        by_cases href0 : ref.size = 0
        · have h3 : (Int64.ofInt (ref.size : Int) == (0 : I64)) = true := href0_iff.mpr href0
          have hbad : nouter.toInt < 0 ∨ nouter.toInt > (pair.size : Int) ∨ ref.size = 0 := Or.inr (Or.inr href0)
          simp only [h3, hbad, ↓reduceIte, result_bind_ok]
        · have h3 : (Int64.ofInt (ref.size : Int) == (0 : I64)) = false := by
            cases h : (Int64.ofInt (ref.size : Int) == (0 : I64))
            · rfl
            · exact absurd (href0_iff.mp h) href0
          have hok : ¬ (nouter.toInt < 0 ∨ nouter.toInt > (pair.size : Int) ∨ ref.size = 0) := by omega
          simp only [h3, hok, Bool.false_eq_true, ↓reduceIte, result_bind_ok]
          rw [hFindEq, result_bind_ok]
          by_cases hge : findSpec pair ref ≥ (0 : I64)
          · simp [hge]
          · simp only [hge, ↓reduceIte]
            rw [odinStringContains_dot ref href, result_bind_ok]
            cases hd : hasDot ref
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hoff_eq : nouter.toInt = (nouter.toInt.toNat : Int) := by omega
              have hnouter_ofInt : nouter = Int64.ofInt (nouter.toInt.toNat : Int) := by
                apply Int64.toInt_inj.mp; rw [int64_toInt_ofInt_nat (by omega)]; omega
              have hsub := sliceSub_ok_toInt pair nouter (Int64.ofInt pair.size)
                nouter.toInt.toNat pair.size hoff_eq (int64_toInt_ofInt_nat hsz) (by omega) (Nat.le_refl _)
              rw [hsub, result_bind_ok]
              unfold sliceLoop
              have hsub_sz : (pair.extract nouter.toInt.toNat pair.size).size = pair.size - nouter.toInt.toNat := by
                rw [Array.size_extract]; omega
              have hng : ¬ (((pair.extract nouter.toInt.toNat pair.size).size : Int) > i64MaxInt) := by omega
              simp only [hng, ↓reduceIte]
              have hfl := findLastSeg_loop pair ref nouter.toInt.toNat (by omega) hsz hpairs
                (pair.size - nouter.toInt.toNat) 0 (by rw [hsub_sz]; omega)
              rw [← hnouter_ofInt] at hfl
              simp only [result_pure_eq] at hfl
              rw [hfl, result_bind_ok]
              cases findLastSegAux pair ref nouter.toInt.toNat 0 (pair.size - nouter.toInt.toNat) with
              | some j => simp
              | none => simp
            · simp
  have hBnd : (colTargetSpec pair nouter ref).toInt = -1 ∨
      (0 ≤ (colTargetSpec pair nouter ref).toInt ∧ (colTargetSpec pair nouter ref).toInt < (pair.size : Int)) := by
    unfold colTargetSpec
    by_cases hbad : nouter.toInt < 0 ∨ nouter.toInt > (pair.size : Int) ∨ ref.size = 0
    · simp only [hbad, ↓reduceIte]; left; rfl
    · simp only [hbad, ↓reduceIte]
      by_cases hge : findSpec pair ref ≥ (0 : I64)
      · simp only [hge, ↓reduceIte]; exact hFindBnd
      · simp only [hge, ↓reduceIte]
        cases hasDot ref
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hls : findLastSegAux pair ref nouter.toInt.toNat 0 (pair.size - nouter.toInt.toNat) with
          | none => left; rfl
          | some j =>
            have ⟨hlo, hhi⟩ := findLastSegAux_bounds pair ref nouter.toInt.toNat
              (pair.size - nouter.toInt.toNat) 0 j (by omega) hls
            right; rw [int64_toInt_ofInt_nat (by omega)]; omega
        · left; rfl
  have hFallback : (findSpec pair ref).toInt < 0 → 0 ≤ (colTargetSpec pair nouter ref).toInt →
      hasDot ref = false ∧ nouter.toInt ≤ (colTargetSpec pair nouter ref).toInt ∧
      (colTargetSpec pair nouter ref).toInt < (pair.size : Int) := by
    intro hfneg hrespos
    unfold colTargetSpec at hrespos ⊢
    by_cases hbad : nouter.toInt < 0 ∨ nouter.toInt > (pair.size : Int) ∨ ref.size = 0
    · simp only [hbad, ↓reduceIte] at hrespos
      have hm1 : (-1 : I64).toInt = -1 := rfl; omega
    · simp only [hbad, ↓reduceIte] at hrespos ⊢
      have hnge : ¬ (findSpec pair ref ≥ (0 : I64)) := by
        rw [int64_ge_iff]; have h0 : (0 : I64).toInt = 0 := rfl; omega
      simp only [hnge, ↓reduceIte] at hrespos ⊢
      cases hd : hasDot ref
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrespos ⊢
        cases hls : findLastSegAux pair ref nouter.toInt.toNat 0 (pair.size - nouter.toInt.toNat) with
        | none =>
          simp only [hls] at hrespos
          have hm1 : (-1 : I64).toInt = -1 := rfl
          omega
        | some j =>
          simp only [hls] at hrespos ⊢
          have ⟨hlo, hhi⟩ := findLastSegAux_bounds pair ref nouter.toInt.toNat
            (pair.size - nouter.toInt.toNat) 0 j (by omega) hls
          rw [int64_toInt_ofInt_nat (by omega)]
          exact ⟨trivial, by omega, by omega⟩
      · simp only [hd, ↓reduceIte] at hrespos
        have hm1 : (-1 : I64).toInt = -1 := rfl
        omega
  exact ⟨hExact, hBnd, hFallback⟩

/-! ## 4. Machine-checked bugfix verification for patched `rel_join.odin:col_target` -/

/-- Fix-correctness for patched `tinyquery/runtime/eval/rel_join.odin:col_target`:
1. **Out-of-range `nouter` UB eliminated universally**: `nouter < 0` and `nouter > len(pair)`
   now return `.ok (-1)` unconditionally (never panicking with slice-bounds UB and never
   silently ignoring invalid `nouter`).
2. **Empty `ref = ""` rejected universally**: `ref.size = 0` always returns `.ok (-1)`,
   eliminating spurious matching against trailing-dot columns (`"t."`, `"a."`, `"b."`).
3. **Valid column resolution preserved** across qualified, bare, inner-fallback, and 3-part names. -/
private theorem arr_elem_sz1 {a : OdinString} (ha : (a.size : Int) ≤ i64MaxInt) :
    ∀ j (hj : j < (#[a] : OdinSlice OdinString).size), (((#[a] : OdinSlice OdinString)[j]'hj).size : Int) ≤ i64MaxInt := by
  intro j hj
  have hs : (#[a] : OdinSlice OdinString).size = 1 := rfl
  match j with
  | 0 => exact ha
  | _ + 1 => omega

private theorem arr_elem_sz2 {a b : OdinString}
    (ha : (a.size : Int) ≤ i64MaxInt) (hb : (b.size : Int) ≤ i64MaxInt) :
    ∀ j (hj : j < (#[a, b] : OdinSlice OdinString).size), (((#[a, b] : OdinSlice OdinString)[j]'hj).size : Int) ≤ i64MaxInt := by
  intro j hj
  have hs : (#[a, b] : OdinSlice OdinString).size = 2 := rfl
  match j with
  | 0 => exact ha
  | 1 => exact hb
  | _ + 2 => omega

private theorem arr_elem_sz3 {a b c : OdinString}
    (ha : (a.size : Int) ≤ i64MaxInt) (hb : (b.size : Int) ≤ i64MaxInt) (hc : (c.size : Int) ≤ i64MaxInt) :
    ∀ j (hj : j < (#[a, b, c] : OdinSlice OdinString).size), (((#[a, b, c] : OdinSlice OdinString)[j]'hj).size : Int) ≤ i64MaxInt := by
  intro j hj
  have hs : (#[a, b, c] : OdinSlice OdinString).size = 3 := rfl
  match j with
  | 0 => exact ha
  | 1 => exact hb
  | 2 => exact hc
  | _ + 3 => omega

theorem col_target_bugfixes :
    -- Fix 1a (universal): nouter < 0 returns .ok (-1) with zero UB
    (∀ (pair : OdinSlice OdinString) (nouter : I64) (ref : OdinString),
      (pair.size : Int) ≤ i64MaxInt → (ref.size : Int) ≤ i64MaxInt →
      (∀ j (hj : j < pair.size), ((pair[j]'hj).size : Int) ≤ i64MaxInt) →
      nouter.toInt < 0 →
      col_target pair nouter ref = .ok (-1 : I64)) ∧
    -- Fix 1b (universal): nouter > len(pair) returns .ok (-1) with zero UB
    (∀ (pair : OdinSlice OdinString) (nouter : I64) (ref : OdinString),
      (pair.size : Int) ≤ i64MaxInt → (ref.size : Int) ≤ i64MaxInt →
      (∀ j (hj : j < pair.size), ((pair[j]'hj).size : Int) ≤ i64MaxInt) →
      nouter.toInt > (pair.size : Int) →
      col_target pair nouter ref = .ok (-1 : I64)) ∧
    -- Fix 2 (universal): empty ref returns .ok (-1), never matching trailing-dot columns
    (∀ (pair : OdinSlice OdinString) (nouter : I64),
      (pair.size : Int) ≤ i64MaxInt →
      (∀ j (hj : j < pair.size), ((pair[j]'hj).size : Int) ≤ i64MaxInt) →
      col_target pair nouter #[] = .ok (-1 : I64)) ∧
    -- Concrete checks for patched cases
    col_target #[wAX] (-1 : I64) wY = .ok (-1 : I64) ∧
    col_target #[wAX] (2 : I64) wY = .ok (-1 : I64) ∧
    col_target #[wAX] (-1 : I64) wAX = .ok (-1 : I64) ∧
    col_target #[wAX] (99 : I64) wBY = .ok (-1 : I64) ∧
    col_target #[wAX, wTDot] (1 : I64) #[] = .ok (-1 : I64) ∧
    col_target #[wADot, wBDot] (1 : I64) #[] = .ok (-1 : I64) ∧
    -- Valid resolutions remain intact
    col_target #[wAX, wS1Id, wS2Id] (1 : I64) wId = .ok (1 : I64) ∧
    col_target #[wAId, wSId] (1 : I64) wId = .ok (1 : I64) ∧
    col_target #[wId, wSId] (1 : I64) wId = .ok (0 : I64) ∧
    col_target #[wAId, wAId] (1 : I64) wAId = .ok (0 : I64) ∧
    col_target #[wDbTId] (0 : I64) wId = .ok (0 : I64) ∧
    col_target #[wDbTId] (0 : I64) wTId = .ok (-1 : I64) := by
  have hNeg : ∀ (pair : OdinSlice OdinString) (nouter : I64) (ref : OdinString),
      (pair.size : Int) ≤ i64MaxInt → (ref.size : Int) ≤ i64MaxInt →
      (∀ j (hj : j < pair.size), ((pair[j]'hj).size : Int) ≤ i64MaxInt) →
      nouter.toInt < 0 →
      col_target pair nouter ref = .ok (-1 : I64) := by
    intro pair nouter ref hsz href hpairs hlo
    rw [(col_target_exact_and_bounds pair nouter ref hsz href hpairs).1]
    unfold colTargetSpec
    have hbad : nouter.toInt < 0 ∨ nouter.toInt > (pair.size : Int) ∨ ref.size = 0 := Or.inl hlo
    simp only [hbad, ↓reduceIte]
  have hHigh : ∀ (pair : OdinSlice OdinString) (nouter : I64) (ref : OdinString),
      (pair.size : Int) ≤ i64MaxInt → (ref.size : Int) ≤ i64MaxInt →
      (∀ j (hj : j < pair.size), ((pair[j]'hj).size : Int) ≤ i64MaxInt) →
      nouter.toInt > (pair.size : Int) →
      col_target pair nouter ref = .ok (-1 : I64) := by
    intro pair nouter ref hsz href hpairs hhi
    rw [(col_target_exact_and_bounds pair nouter ref hsz href hpairs).1]
    unfold colTargetSpec
    have hbad : nouter.toInt < 0 ∨ nouter.toInt > (pair.size : Int) ∨ ref.size = 0 := Or.inr (Or.inl hhi)
    simp only [hbad, ↓reduceIte]
  have hEmpty : ∀ (pair : OdinSlice OdinString) (nouter : I64),
      (pair.size : Int) ≤ i64MaxInt →
      (∀ j (hj : j < pair.size), ((pair[j]'hj).size : Int) ≤ i64MaxInt) →
      col_target pair nouter #[] = .ok (-1 : I64) := by
    intro pair nouter hsz hpairs
    rw [(col_target_exact_and_bounds pair nouter #[] hsz (by decide) hpairs).1]
    unfold colTargetSpec
    simp
  refine ⟨hNeg, hHigh, hEmpty, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hNeg #[wAX] (-1 : I64) wY (by decide) (by decide) (arr_elem_sz1 (by decide)) (by decide)
  · exact hHigh #[wAX] (2 : I64) wY (by decide) (by decide) (arr_elem_sz1 (by decide)) (by decide)
  · exact hNeg #[wAX] (-1 : I64) wAX (by decide) (by decide) (arr_elem_sz1 (by decide)) (by decide)
  · exact hHigh #[wAX] (99 : I64) wBY (by decide) (by decide) (arr_elem_sz1 (by decide)) (by decide)
  · exact hEmpty #[wAX, wTDot] (1 : I64) (by decide) (arr_elem_sz2 (by decide) (by decide))
  · exact hEmpty #[wADot, wBDot] (1 : I64) (by decide) (arr_elem_sz2 (by decide) (by decide))
  · rw [(col_target_exact_and_bounds #[wAX, wS1Id, wS2Id] 1 wId (by decide) (by decide)
      (arr_elem_sz3 (by decide) (by decide) (by decide))).1]; decide
  · rw [(col_target_exact_and_bounds #[wAId, wSId] 1 wId (by decide) (by decide)
      (arr_elem_sz2 (by decide) (by decide))).1]; decide
  · rw [(col_target_exact_and_bounds #[wId, wSId] 1 wId (by decide) (by decide)
      (arr_elem_sz2 (by decide) (by decide))).1]; decide
  · rw [(col_target_exact_and_bounds #[wAId, wAId] 1 wAId (by decide) (by decide)
      (arr_elem_sz2 (by decide) (by decide))).1]; decide
  · rw [(col_target_exact_and_bounds #[wDbTId] 0 wId (by decide) (by decide)
      (arr_elem_sz1 (by decide))).1]; decide
  · rw [(col_target_exact_and_bounds #[wDbTId] 0 wTId (by decide) (by decide)
      (arr_elem_sz1 (by decide))).1]; decide

/-! ## 5. `bloom_bits` exactness, bit-level characterization, non-zero, & low-46-bit independence -/

private theorem u64_shiftRight_toBitVec (x k : U64) (hk : k.toNat < 64) :
    (x >>> k).toBitVec = x.toBitVec >>> k.toNat := by
  have hmod : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt hk
  change x.toBitVec >>> (k.toBitVec % 64#64) = x.toBitVec >>> k.toNat
  simp [BitVec.ushiftRight_eq', hmod]

private theorem u64_shiftLeft_toBitVec (x k : U64) (hk : k.toNat < 64) :
    (x <<< k).toBitVec = x.toBitVec <<< k.toNat := by
  have hmod : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt hk
  change x.toBitVec <<< (k.toBitVec % 64#64) = x.toBitVec <<< k.toNat
  simp [BitVec.shiftLeft_eq', hmod]

private theorem u64_shr58_lt64 (fh : U64) : (fh >>> (58 : U64)).toNat < 64 := by
  have h1 : (fh >>> (58 : U64)).toNat = fh.toNat >>> 58 := by
    change (fh >>> (58 : U64)).toBitVec.toNat = fh.toBitVec.toNat >>> 58
    rw [u64_shiftRight_toBitVec fh 58 (by decide), BitVec.toNat_ushiftRight]
    rfl
  rw [h1, Nat.shiftRight_eq_div_pow]
  have hlt : fh.toNat < 2 ^ 64 := fh.toBitVec.isLt
  omega

private theorem u64_and63_lt64 (x : U64) : (x &&& (63 : U64)).toNat < 64 := by
  have h1 : (x &&& (63 : U64)).toNat = x.toNat &&& 63 := by
    change (x.toBitVec &&& (63#64)).toNat = x.toBitVec.toNat &&& 63
    simp [BitVec.toNat_and]
  rw [h1]
  exact Nat.and_lt_two_pow x.toNat (n := 6) (by decide)

theorem bloom_bits_exact_and_properties (fh fh1 fh2 : U64) :
    bloom_bits fh = .ok (bloomBitsSpec fh) ∧
    bloomBitsSpec fh ≠ (0 : U64) ∧
    (∀ k (hk : k < 64),
      (bloomBitsSpec fh).toBitVec[k]'hk =
        (k == (fh >>> (58 : U64)).toNat ||
         k == ((fh >>> (52 : U64)) &&& (63 : U64)).toNat ||
         k == ((fh >>> (46 : U64)) &&& (63 : U64)).toNat)) ∧
    (fh1 >>> (46 : U64) = fh2 >>> (46 : U64) → bloom_bits fh1 = bloom_bits fh2) ∧
    bloom_bits (0 : U64) = .ok (1 : U64) := by
  have hExact : ∀ x : U64, bloom_bits x = .ok (bloomBitsSpec x) := by
    intro x
    unfold bloom_bits bloomBitsSpec u64Shr u64Shl
    have h58 : ¬ ((58 : U64).toNat ≥ 64) := by decide
    have h52 : ¬ ((52 : U64).toNat ≥ 64) := by decide
    have h46 : ¬ ((46 : U64).toNat ≥ 64) := by decide
    have hb1 : ¬ ((x >>> (58 : U64)).toNat ≥ 64) := Nat.not_le_of_lt (u64_shr58_lt64 x)
    have hb2 : ¬ (((x >>> (52 : U64)) &&& (63 : U64)).toNat ≥ 64) := Nat.not_le_of_lt (u64_and63_lt64 _)
    have hb3 : ¬ (((x >>> (46 : U64)) &&& (63 : U64)).toNat ≥ 64) := Nat.not_le_of_lt (u64_and63_lt64 _)
    simp only [h58, h52, h46, hb1, hb2, hb3, ↓reduceIte, result_bind_ok, result_pure_eq]
  have hBit : ∀ (x : U64) (k : Nat) (hk : k < 64),
      (bloomBitsSpec x).toBitVec[k]'hk =
        (k == (x >>> (58 : U64)).toNat ||
         k == ((x >>> (52 : U64)) &&& (63 : U64)).toNat ||
         k == ((x >>> (46 : U64)) &&& (63 : U64)).toNat) := by
    intro x k hk
    have hsh1 : ∀ s : U64, s.toNat < 64 →
        ((1 : U64) <<< s).toBitVec[k]'hk = (k == s.toNat) := by
      intro s hs
      rw [u64_shiftLeft_toBitVec (1 : U64) s hs, BitVec.getElem_shiftLeft]
      by_cases hks : k < s.toNat
      · have hne : (k == s.toNat) = false := beq_false_of_ne (by omega)
        simp [hks, hne]
      · simp only [hks, decide_false]
        have h1bv : (1 : U64).toBitVec = 1#64 := rfl
        rw [h1bv, BitVec.getElem_eq_testBit_toNat]
        have h1nat : (1#64).toNat = 1 := rfl
        rw [h1nat]
        by_cases heq : k = s.toNat
        · subst heq; simp
        · have hne : (k == s.toNat) = false := beq_false_of_ne heq
          have hpos : k - s.toNat ≥ 1 := by omega
          have hzero : (1 : Nat).testBit (k - s.toNat) = false := by
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have h2 : 2 ^ (k - s.toNat) ≥ 2 := by
              have := Nat.pow_le_pow_right (n := 2) (by decide) hpos
              simpa using this
            have hd : 1 / 2 ^ (k - s.toNat) = 0 := Nat.div_eq_of_lt (by omega)
            rw [hd]; rfl
          simp [hzero, hne]
    unfold bloomBitsSpec
    simp only [UInt64.toBitVec_or, BitVec.getElem_or]
    rw [hsh1 _ (u64_shr58_lt64 x), hsh1 _ (u64_and63_lt64 _), hsh1 _ (u64_and63_lt64 _)]
  have hNe0 : bloomBitsSpec fh ≠ (0 : U64) := by
    intro h0
    have hlt := u64_shr58_lt64 fh
    have hb := hBit fh (fh >>> (58 : U64)).toNat hlt
    rw [h0] at hb
    simp only [beq_self_eq_true, Bool.true_or] at hb
    have hz : (0 : U64).toBitVec[(fh >>> (58 : U64)).toNat]'hlt = false := by
      change (0#64)[(fh >>> (58 : U64)).toNat]'hlt = false
      simp
    rw [hz] at hb
    exact Bool.false_ne_true hb
  have hIndep : fh1 >>> (46 : U64) = fh2 >>> (46 : U64) → bloom_bits fh1 = bloom_bits fh2 := by
    intro htop
    rw [hExact fh1, hExact fh2]
    have h46 : fh1.toBitVec >>> 46 = fh2.toBitVec >>> 46 := by
      have ha : (46 : U64).toNat = 46 := rfl
      have h1 := u64_shiftRight_toBitVec fh1 46 (by decide)
      have h2 := u64_shiftRight_toBitVec fh2 46 (by decide)
      rw [ha] at h1 h2
      rw [← h1, ← h2, htop]
    have h52 : fh1 >>> (52 : U64) = fh2 >>> (52 : U64) := by
      apply UInt64.eq_of_toBitVec_eq
      rw [u64_shiftRight_toBitVec _ 52 (by decide), u64_shiftRight_toBitVec _ 52 (by decide)]
      have h52n : (52 : U64).toNat = 52 := rfl
      rw [h52n]
      have h1 : fh1.toBitVec >>> 52 = (fh1.toBitVec >>> 46) >>> 6 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight]
      have h2 : fh2.toBitVec >>> 52 = (fh2.toBitVec >>> 46) >>> 6 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight]
      rw [h1, h2, h46]
    have h58 : fh1 >>> (58 : U64) = fh2 >>> (58 : U64) := by
      apply UInt64.eq_of_toBitVec_eq
      rw [u64_shiftRight_toBitVec _ 58 (by decide), u64_shiftRight_toBitVec _ 58 (by decide)]
      have h58n : (58 : U64).toNat = 58 := rfl
      rw [h58n]
      have h1 : fh1.toBitVec >>> 58 = (fh1.toBitVec >>> 46) >>> 12 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight]
      have h2 : fh2.toBitVec >>> 58 = (fh2.toBitVec >>> 46) >>> 12 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight]
      rw [h1, h2, h46]
    unfold bloomBitsSpec
    rw [htop, h52, h58]
  exact ⟨hExact fh, hNe0, hBit fh, hIndep, by rw [hExact 0]; decide⟩

/-! ## 6. `int_hash` exactness & full $2^{64}$ bijectivity -/

private theorem bv64_shiftRight_eq_zero_of_ge {x : BitVec 64} {n : Nat} (hn : 64 ≤ n) :
    x >>> n = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hn))

private theorem bv64_shiftRight_xor (a b : BitVec 64) (n : Nat) :
    (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
  ext i hi; simp [BitVec.getElem_ushiftRight, BitVec.getElem_xor]

private theorem bv64_shiftRight_add (a : BitVec 64) (m n : Nat) :
    (a >>> m) >>> n = a >>> (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight]
  rw [Nat.shiftRight_add]

private theorem bv64_unXorShift_left (k : Nat) (hk3 : 64 ≤ 3 * k) (x : BitVec 64) :
    let y := x ^^^ (x >>> k)
    let y1 := y ^^^ (y >>> k)
    y1 ^^^ (y1 >>> (2 * k)) = x := by
  dsimp only
  have h1 : (x ^^^ (x >>> k)) >>> k = (x >>> k) ^^^ (x >>> (2 * k)) := by
    rw [bv64_shiftRight_xor, bv64_shiftRight_add]
    have : k + k = 2 * k := by omega
    rw [this]
  have hy1 : (x ^^^ (x >>> k)) ^^^ ((x ^^^ (x >>> k)) >>> k) = x ^^^ (x >>> (2 * k)) := by
    rw [h1, ← BitVec.xor_assoc, BitVec.xor_assoc x (x >>> k) (x >>> k),
        BitVec.xor_self, BitVec.xor_zero]
  rw [hy1]
  have h2 : (x ^^^ (x >>> (2 * k))) >>> (2 * k) = (x >>> (2 * k)) ^^^ (x >>> (4 * k)) := by
    rw [bv64_shiftRight_xor, bv64_shiftRight_add]
    have : 2 * k + 2 * k = 4 * k := by omega
    rw [this]
  have h4 : x >>> (4 * k) = 0#64 := bv64_shiftRight_eq_zero_of_ge (by omega)
  rw [h2, h4, BitVec.xor_zero, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem bv64_unXorShift_right (k : Nat) (hk3 : 64 ≤ 3 * k) (y : BitVec 64) :
    let y1 := y ^^^ (y >>> k)
    let x := y1 ^^^ (y1 >>> (2 * k))
    x ^^^ (x >>> k) = y := by
  dsimp only
  have h3y : y >>> (3 * k) = 0#64 := bv64_shiftRight_eq_zero_of_ge hk3
  have hy1k : (y ^^^ (y >>> k)) >>> k = (y >>> k) ^^^ (y >>> (2 * k)) := by
    rw [bv64_shiftRight_xor, bv64_shiftRight_add]
    have : k + k = 2 * k := by omega
    rw [this]
  have hy12k : (y ^^^ (y >>> k)) >>> (2 * k) = y >>> (2 * k) := by
    rw [bv64_shiftRight_xor, bv64_shiftRight_add]
    have : k + 2 * k = 3 * k := by omega
    rw [this, h3y, BitVec.xor_zero]
  have h2k_k : (y >>> (2 * k)) >>> k = 0#64 := by
    rw [bv64_shiftRight_add]
    have : 2 * k + k = 3 * k := by omega
    rw [this, h3y]
  rw [hy12k, bv64_shiftRight_xor, hy1k, h2k_k, BitVec.xor_zero]
  rw [BitVec.xor_assoc (y ^^^ (y >>> k)) (y >>> (2 * k)),
      BitVec.xor_comm (y >>> (2 * k)) ((y >>> k) ^^^ (y >>> (2 * k))),
      BitVec.xor_assoc (y >>> k) (y >>> (2 * k)) (y >>> (2 * k)),
      BitVec.xor_self, BitVec.xor_zero,
      BitVec.xor_assoc y (y >>> k) (y >>> k),
      BitVec.xor_self, BitVec.xor_zero]

private theorem unXorShift64_left (k : U64) (hk2 : 2 * k.toNat < 64) (hk3 : 64 ≤ 3 * k.toNat) (x : U64) :
    unXorShift64 k (x ^^^ (x >>> k)) = x := by
  apply UInt64.eq_of_toBitVec_eq
  have hk : k.toNat < 64 := by omega
  have hkk : (k + k).toNat = 2 * k.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [unXorShift64, UInt64.toBitVec_xor, u64_shiftRight_toBitVec _ k hk,
    u64_shiftRight_toBitVec _ (k + k) (by omega), hkk]
  exact bv64_unXorShift_left k.toNat hk3 x.toBitVec

private theorem unXorShift64_right (k : U64) (hk2 : 2 * k.toNat < 64) (hk3 : 64 ≤ 3 * k.toNat) (y : U64) :
    unXorShift64 k y ^^^ (unXorShift64 k y >>> k) = y := by
  apply UInt64.eq_of_toBitVec_eq
  have hk : k.toNat < 64 := by omega
  have hkk : (k + k).toNat = 2 * k.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [unXorShift64, UInt64.toBitVec_xor, u64_shiftRight_toBitVec _ k hk,
    u64_shiftRight_toBitVec _ (k + k) (by omega), hkk]
  exact bv64_unXorShift_right k.toNat hk3 y.toBitVec

private theorem intHashConst_mul_inv : intHashConst * intHashConstInv = (1 : U64) := rfl
private theorem intHashConstInv_mul : intHashConstInv * intHashConst = (1 : U64) := rfl

private theorem i64ToU64_u64ToI64 (x : U64) : i64ToU64 (u64ToI64 x) = x := by
  apply UInt64.eq_of_toBitVec_eq; rfl

private theorem u64ToI64_i64ToU64 (x : I64) : u64ToI64 (i64ToU64 x) = x := by
  cases x; rfl

theorem int_hash_exact_and_bijective :
    (∀ v : I64, int_hash v = .ok (intHashSpec v)) ∧
    (∀ v : I64, intHashInv (intHashSpec v) = v) ∧
    (∀ h : U64, intHashSpec (intHashInv h) = h) ∧
    (∀ v1 v2 : I64, int_hash v1 = int_hash v2 ↔ v1 = v2) ∧
    int_hash (0 : I64) = .ok (0 : U64) := by
  have hExact : ∀ v : I64, int_hash v = .ok (intHashSpec v) := by
    intro v
    unfold int_hash intHashSpec intHashConst u64Shr
    have h30 : ¬ ((30 : U64).toNat ≥ 64) := by decide
    have h31 : ¬ ((31 : U64).toNat ≥ 64) := by decide
    simp only [h30, h31, ↓reduceIte, result_bind_ok, result_pure_eq]
  have hLeft : ∀ v : I64, intHashInv (intHashSpec v) = v := by
    intro v
    unfold intHashInv intHashSpec
    dsimp only
    rw [unXorShift64_left (31 : U64) (by decide) (by decide),
        UInt64.mul_assoc, intHashConst_mul_inv, UInt64.mul_one,
        unXorShift64_left (30 : U64) (by decide) (by decide),
        u64ToI64_i64ToU64]
  have hRight : ∀ h : U64, intHashSpec (intHashInv h) = h := by
    intro h
    unfold intHashSpec intHashInv
    dsimp only
    rw [i64ToU64_u64ToI64,
        unXorShift64_right (30 : U64) (by decide) (by decide),
        UInt64.mul_assoc, intHashConstInv_mul, UInt64.mul_one,
        unXorShift64_right (31 : U64) (by decide) (by decide)]
  refine ⟨hExact, hLeft, hRight, ?_, by rw [hExact 0]; decide⟩
  intro v1 v2
  constructor
  · intro h
    rw [hExact v1, hExact v2] at h
    have hs := Result.ok.inj h
    have hi := congrArg intHashInv hs
    rw [hLeft v1, hLeft v2] at hi
    exact hi
  · intro h; rw [h]

/-! ## 7. `pair_hash` exactness, per-argument bijectivity, & non-commutativity -/

private theorem i64_xor_cancel_right (a b : I64) : (a ^^^ b) ^^^ b = a := by
  cases a with | ofUInt64 ua =>
  cases b with | ofUInt64 ub =>
  apply congrArg Int64.ofUInt64
  apply UInt64.eq_of_toBitVec_eq
  change (ua.toBitVec ^^^ ub.toBitVec) ^^^ ub.toBitVec = ua.toBitVec
  simp [BitVec.xor_assoc]

private theorem i64_xor_cancel_left (a b : I64) : a ^^^ (a ^^^ b) = b := by
  cases a with | ofUInt64 ua =>
  cases b with | ofUInt64 ub =>
  apply congrArg Int64.ofUInt64
  apply UInt64.eq_of_toBitVec_eq
  change ua.toBitVec ^^^ (ua.toBitVec ^^^ ub.toBitVec) = ub.toBitVec
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem pair_hash_exact_and_properties :
    (∀ a b : I64, pair_hash a b = .ok (pairHashSpec a b)) ∧
    (∀ a1 a2 b : I64, pair_hash a1 b = pair_hash a2 b ↔ a1 = a2) ∧
    (∀ a b1 b2 : I64, pair_hash a b1 = pair_hash a b2 ↔ b1 = b2) ∧
    pair_hash (0 : I64) (1 : I64) ≠ pair_hash (1 : I64) (0 : I64) ∧
    pair_hash (0 : I64) (0 : I64) = .ok (0 : U64) := by
  have hExact : ∀ a b : I64, pair_hash a b = .ok (pairHashSpec a b) := by
    intro a b
    unfold pair_hash pairHashSpec
    rw [int_hash_exact_and_bijective.1 b, result_bind_ok, int_hash_exact_and_bijective.1]
  refine ⟨hExact, ?_, ?_, ?_, by rw [hExact 0 0]; decide⟩
  · intro a1 a2 b
    constructor
    · intro h
      rw [hExact a1 b, hExact a2 b] at h
      have hs := Result.ok.inj h
      unfold pairHashSpec at hs
      have hx : a1 ^^^ u64ToI64 (intHashSpec b) = a2 ^^^ u64ToI64 (intHashSpec b) := by
        have hi := congrArg intHashInv hs
        rw [int_hash_exact_and_bijective.2.1, int_hash_exact_and_bijective.2.1] at hi
        exact hi
      have := congrArg (fun x => x ^^^ u64ToI64 (intHashSpec b)) hx
      rw [i64_xor_cancel_right, i64_xor_cancel_right] at this
      exact this
    · intro h; rw [h]
  · intro a b1 b2
    constructor
    · intro h
      rw [hExact a b1, hExact a b2] at h
      have hs := Result.ok.inj h
      unfold pairHashSpec at hs
      have hx : a ^^^ u64ToI64 (intHashSpec b1) = a ^^^ u64ToI64 (intHashSpec b2) := by
        have hi := congrArg intHashInv hs
        rw [int_hash_exact_and_bijective.2.1, int_hash_exact_and_bijective.2.1] at hi
        exact hi
      have hxb := congrArg (fun x => a ^^^ x) hx
      rw [i64_xor_cancel_left, i64_xor_cancel_left] at hxb
      have hu : intHashSpec b1 = intHashSpec b2 := by
        have := congrArg i64ToU64 hxb
        rw [i64ToU64_u64ToI64, i64ToU64_u64ToI64] at this
        exact this
      have hi := congrArg intHashInv hu
      rw [int_hash_exact_and_bijective.2.1, int_hash_exact_and_bijective.2.1] at hi
      exact hi
    · intro h; rw [h]
  · rw [hExact 0 1, hExact 1 0]; decide

/-! ## 8. `sorted_bucket` exactness, `[0, 4096)` safety, monotonicity, & underflow bug witness -/

private theorem u128_ofNat_toNat {n : Nat} (hlt : n < 2 ^ 128) :
    (U128.ofNat n).toNat = n := by
  unfold U128.ofNat U128.toNat
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

private theorem i64ToU64_sub_toNat {base top : I64} (hle : base.toInt ≤ top.toInt) :
    ((i64ToU64 top - i64ToU64 base).toNat : Int) = top.toInt - base.toInt := by
  have hblo := Int64.le_toInt base
  have hbhi := Int64.toInt_lt base
  have htlo := Int64.le_toInt top
  have hthi := Int64.toInt_lt top
  have hsub : (i64ToU64 top - i64ToU64 base).toNat =
      (top.toUInt64.toNat + (2 ^ 64 - base.toUInt64.toNat)) % 2 ^ 64 := by
    unfold i64ToU64; rw [UInt64.toNat_sub, Nat.add_comm]
  have hbt : (base.toUInt64.toNat : Int) =
      if base.toInt < 0 then base.toInt + 2 ^ 64 else base.toInt := by
    have hbv : base.toInt = base.toBitVec.toInt := rfl
    have hun : base.toUInt64.toNat = base.toBitVec.toNat := rfl
    rw [hun, hbv, BitVec.toInt_eq_toNat_cond]
    have hlt := base.toBitVec.isLt
    split <;> omega
  have htt : (top.toUInt64.toNat : Int) =
      if top.toInt < 0 then top.toInt + 2 ^ 64 else top.toInt := by
    have hbv : top.toInt = top.toBitVec.toInt := rfl
    have hun : top.toUInt64.toNat = top.toBitVec.toNat := rfl
    rw [hun, hbv, BitVec.toInt_eq_toNat_cond]
    have hlt := top.toBitVec.isLt
    split <;> omega
  rw [hsub]
  have hbn_le : base.toUInt64.toNat ≤ 2 ^ 64 := Nat.le_of_lt base.toUInt64.toBitVec.isLt
  have hmod : (((top.toUInt64.toNat + (2 ^ 64 - base.toUInt64.toNat)) % 2 ^ 64 : Nat) : Int) =
      (((top.toUInt64.toNat : Int) + (2 ^ 64 - (base.toUInt64.toNat : Int))) % (2 ^ 64 : Int)) := by
    omega
  rw [hmod, hbt, htt]
  split <;> split <;> omega

theorem sorted_bucket_exact_bounds_monotone_and_clamped :
    (∀ (v smin : I64) (sspan : U64),
      sorted_bucket v smin sspan = .ok (sortedBucketSpec v smin sspan)) ∧
    (∀ (v smin : I64) (sspan : U64),
      (v ≤ smin ∨ (i64ToU64 v - i64ToU64 smin).toNat ≤ sspan.toNat) →
      0 ≤ (sortedBucketSpec v smin sspan).toInt ∧ (sortedBucketSpec v smin sspan).toInt < 4096) ∧
    (∀ (v1 v2 smin : I64) (sspan : U64),
      v1 ≤ v2 → (v2 ≤ smin ∨ (i64ToU64 v2 - i64ToU64 smin).toNat ≤ sspan.toNat) →
      sortedBucketSpec v1 smin sspan ≤ sortedBucketSpec v2 smin sspan) ∧
    (∀ (v smin : I64) (sspan : U64), v ≤ smin → sorted_bucket v smin sspan = .ok (0 : I64)) ∧
    -- Extreme full-i64 span (sspan = 2^64 - 1): zero div-by-zero, hits max bucket 4095!
    sorted_bucket wI64Max wI64Min wU64Max = .ok (4095 : I64) ∧
    -- Patched underflow fix: v < smin now cleanly clamps to 0 (no -4096 wraparound)!
    sorted_bucket (0 : I64) (1 : I64) (0 : U64) = .ok (0 : I64) ∧
    sorted_bucket wI64Min wI64Max wU64Max = .ok (0 : I64) := by
  have hExact : ∀ (v smin : I64) (sspan : U64),
      sorted_bucket v smin sspan = .ok (sortedBucketSpec v smin sspan) := by
    intro v smin sspan
    unfold sorted_bucket sortedBucketSpec
    by_cases hle : v ≤ smin
    · simp [hle, result_pure_eq]
    · simp only [hle, ↓reduceIte]
      unfold u128Div u128ToI64 u64ToU128 i64ToU128
      have hd_lt : (i64ToU64 v - i64ToU64 smin).toNat < 2 ^ 64 := (i64ToU64 v - i64ToU64 smin).toBitVec.isLt
      have hs_lt : sspan.toNat < 2 ^ 64 := sspan.toBitVec.isLt
      have hdenom_toNat : (U128.ofNat sspan.toNat + (1 : U128)).toNat = sspan.toNat + 1 := by
        change ((BitVec.ofNat 128 sspan.toNat + BitVec.ofNat 128 1).toNat) = sspan.toNat + 1
        have h1lt : (1 : Nat) < 2 ^ 128 := by decide
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (by omega)]
      have hdenom_ne0 : ((U128.ofNat sspan.toNat + (1 : U128)) == (0 : U128)) = false := by
        apply beq_false_of_ne
        intro heq
        have ht := congrArg U128.toNat heq
        rw [hdenom_toNat] at ht
        have hz : (0 : U128).toNat = 0 := rfl
        omega
      have hnum_toNat : (U128.ofNat (i64ToU64 v - i64ToU64 smin).toNat * U128.ofInt (4096 : I64).toInt).toNat =
          (i64ToU64 v - i64ToU64 smin).toNat * 4096 := by
        change ((BitVec.ofNat 128 (i64ToU64 v - i64ToU64 smin).toNat * (U128.ofInt (4096 : I64).toInt).toBitVec).toNat) = _
        have h4096bv : (U128.ofInt (4096 : I64).toInt).toBitVec.toNat = 4096 := rfl
        have hmod1 : (i64ToU64 v - i64ToU64 smin).toNat % 2 ^ 128 = (i64ToU64 v - i64ToU64 smin).toNat :=
          Nat.mod_eq_of_lt (by omega)
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hmod1, h4096bv]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hdenom_ne0, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure_eq]
      rw [hnum_toNat, hdenom_toNat]
      have hq_lt : (i64ToU64 v - i64ToU64 smin).toNat * 4096 / (sspan.toNat + 1) < 2 ^ 128 := by
        have hle := Nat.div_le_self ((i64ToU64 v - i64ToU64 smin).toNat * 4096) (sspan.toNat + 1)
        omega
      rw [u128_ofNat_toNat hq_lt]
      rfl
  have hBnd : ∀ (v smin : I64) (sspan : U64),
      (v ≤ smin ∨ (i64ToU64 v - i64ToU64 smin).toNat ≤ sspan.toNat) →
      0 ≤ (sortedBucketSpec v smin sspan).toInt ∧ (sortedBucketSpec v smin sspan).toInt < 4096 := by
    intro v smin sspan hdom
    unfold sortedBucketSpec
    by_cases hle : v ≤ smin
    · simp only [hle, ↓reduceIte]
      have h0i : (0 : I64).toInt = 0 := rfl; omega
    · simp only [hle, ↓reduceIte]
      have hspan : (i64ToU64 v - i64ToU64 smin).toNat ≤ sspan.toNat := hdom.resolve_left hle
      have hq_lt : (i64ToU64 v - i64ToU64 smin).toNat * 4096 / (sspan.toNat + 1) < 4096 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        omega
      rw [int64_toInt_ofInt_nat (by unfold i64MaxInt; omega)]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hq_lt⟩
  have hMono : ∀ (v1 v2 smin : I64) (sspan : U64),
      v1 ≤ v2 → (v2 ≤ smin ∨ (i64ToU64 v2 - i64ToU64 smin).toNat ≤ sspan.toNat) →
      sortedBucketSpec v1 smin sspan ≤ sortedBucketSpec v2 smin sspan := by
    intro v1 v2 smin sspan h12 hdom2
    have h12I := Int64.le_iff_toInt_le.mp h12
    by_cases h1 : v1 ≤ smin
    · have hb1 : sortedBucketSpec v1 smin sspan = (0 : I64) := by unfold sortedBucketSpec; simp [h1]
      rw [hb1]
      have ⟨h2ge, _⟩ := hBnd v2 smin sspan hdom2
      apply Int64.le_iff_toInt_le.mpr
      have h0i : (0 : I64).toInt = 0 := rfl; omega
    · have h1gt : smin.toInt < v1.toInt := by
        have : ¬ (v1.toInt ≤ smin.toInt) := fun h => h1 (Int64.le_iff_toInt_le.mpr h)
        omega
      have h2gt : ¬ (v2 ≤ smin) := fun h => by
        have := Int64.le_iff_toInt_le.mp h; omega
      have hle2 : (i64ToU64 v2 - i64ToU64 smin).toNat ≤ sspan.toNat := hdom2.resolve_left h2gt
      have hd1 := i64ToU64_sub_toNat (by omega : smin.toInt ≤ v1.toInt)
      have hd2 := i64ToU64_sub_toNat (by omega : smin.toInt ≤ v2.toInt)
      have hle12 : (i64ToU64 v1 - i64ToU64 smin).toNat ≤ (i64ToU64 v2 - i64ToU64 smin).toNat := by omega
      have hle1 : (i64ToU64 v1 - i64ToU64 smin).toNat ≤ sspan.toNat := by omega
      have hq1_lt : (i64ToU64 v1 - i64ToU64 smin).toNat * 4096 / (sspan.toNat + 1) < 4096 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
      have hq2_lt : (i64ToU64 v2 - i64ToU64 smin).toNat * 4096 / (sspan.toNat + 1) < 4096 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
      apply Int64.le_iff_toInt_le.mpr
      unfold sortedBucketSpec
      simp only [h1, h2gt, ↓reduceIte]
      rw [int64_toInt_ofInt_nat (by unfold i64MaxInt; omega),
          int64_toInt_ofInt_nat (by unfold i64MaxInt; omega)]
      have hdiv_le := Nat.div_le_div_right (c := sspan.toNat + 1) (Nat.mul_le_mul_right 4096 hle12)
      omega
  refine ⟨hExact, hBnd, hMono, ?_, ?_, ?_, ?_⟩
  · intro v smin sspan hle
    rw [hExact v smin sspan]
    unfold sortedBucketSpec
    simp [hle]
  · rw [hExact wI64Max wI64Min wU64Max]; decide
  · rw [hExact 0 1 0]; decide
  · rw [hExact wI64Min wI64Max wU64Max]; decide

end TinyQueryVerified.Stage25JoinTargetProof
