import TinyQueryVerified.Stage20FooterBoundsCaptured
import TinyQueryVerified.Stage20FooterBoundsSpec
import LeadinTheory

namespace TinyQueryVerified.Stage20FooterBoundsProof

open LeadinTrusted
open TinyQueryVerified.Stage20FooterBoundsCaptured
open TinyQueryVerified.Stage20FooterBoundsSpec

/-! ## Small arithmetic, slice, and string helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at h
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem int64_ofNat_eq_ofInt (n : Nat) :
    Int64.ofNat n = Int64.ofInt (n : Int) := rfl

private theorem int64_add_one_toInt {x : I64} (hlo : -1 ≤ x.toInt) (hhi : x.toInt < i64MaxInt) :
    (x + (1 : I64)).toInt = x.toInt + 1 := by
  unfold i64MaxInt at hhi
  have h1 : (1 : I64).toInt = 1 := rfl
  have hmod : (Int64.ofInt (x.toInt + 1)).toInt = x.toInt + 1 :=
    Int64.toInt_ofInt_of_le (by omega) (by omega)
  rw [Int64.toInt_add, h1]
  rw [Int64.toInt_ofInt] at hmod
  exact hmod

private theorem sliceLen_of_size_le {α : Type} {s : Array α}
    (h : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hnot : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]

private theorem sliceSub_of_le {α : Type} {s : Array α} {lo hi : I64}
    (hlo : 0 ≤ lo.toInt) (hle : lo.toInt ≤ hi.toInt)
    (hhi : hi.toInt.toNat ≤ s.size) :
    sliceSub s lo hi = .ok (s.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold sliceSub
  have h1 : ¬(lo.toInt < 0) := by omega
  have h2 : ¬(lo.toInt > hi.toInt) := by omega
  have h3 : ¬(hi.toInt.toNat > s.size) := by omega
  simp only [h1, h2, h3, ↓reduceIte]

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (Result.ok a >>= f) = f a := rfl

private theorem trimSpace_size_le (s : OdinString) :
    (odinStringTrimSpace s).size ≤ s.size := by
  unfold odinStringTrimSpace
  simp only [Array.size_extract]
  omega

private theorem indexByteAux_eq_findByteAux (s : OdinString) (b : U8) (i rem : Nat)
    (hbound : i + rem = s.size) :
    odinStringIndexByteAux s b i =
      match findByteAux s b i rem with
      | none => (-1 : I64)
      | some idx => Int64.ofInt (idx : Int) := by
  induction rem generalizing i with
  | zero =>
    rw [odinStringIndexByteAux]
    have hnot : ¬(i < s.size) := by omega
    simp only [hnot, ↓reduceDIte]
    rfl
  | succ k ih =>
    rw [odinStringIndexByteAux]
    unfold findByteAux
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte]
    cases hEq : (s[i]'hi == b)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)
    · simp only [↓reduceIte]
      exact int64_ofNat_eq_ofInt i

private theorem odinStringIndexByte_eq_findByte (s : OdinString) (b : U8)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndexByte s b =
      .ok (match findByte s b with
           | none => (-1 : I64)
           | some idx => Int64.ofInt (idx : Int)) := by
  unfold odinStringIndexByte findByte
  have hnot : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  rw [indexByteAux_eq_findByteAux s b 0 s.size (by omega)]

private theorem findByteAux_some_props (s : OdinString) (b : U8) (i rem idx : Nat)
    (hbound : i + rem ≤ s.size)
    (h : findByteAux s b i rem = some idx) :
    i ≤ idx ∧ idx < i + rem ∧ (∃ hlt : idx < s.size, s[idx]'hlt = b) ∧
    ∀ j (hj : j < s.size), i ≤ j → j < idx → s[j]'hj ≠ b := by
  induction rem generalizing i with
  | zero =>
    unfold findByteAux at h
    cases h
  | succ k ih =>
    unfold findByteAux at h
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte] at h
    cases hEq : (s[i]'hi == b)
    · rw [hEq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have ⟨h1, h2, h3, h4⟩ := ih (i + 1) (by omega) h
      refine ⟨by omega, by omega, h3, ?_⟩
      intro j hj hge hlt
      by_cases hjEq : j = i
      · subst hjEq
        intro hEq'
        have : (s[j]'hi == b) = true := by simp [hEq']
        rw [hEq] at this
        exact Bool.false_ne_true this
      · exact h4 j hj (by omega) hlt
    · rw [hEq] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨Nat.le_refl _, by omega, ⟨hi, beq_iff_eq.mp hEq⟩, ?_⟩
      intro j _ hge hlt
      omega

private theorem findByteAux_of_first (s : OdinString) (b : U8) (i rem idx : Nat)
    (hge : i ≤ idx) (hlt : idx < i + rem) (hsz : idx < s.size)
    (hat : s[idx]'hsz = b)
    (hprev : ∀ j (hj : j < s.size), i ≤ j → j < idx → s[j]'hj ≠ b) :
    findByteAux s b i rem = some idx := by
  induction rem generalizing i with
  | zero => omega
  | succ k ih =>
    unfold findByteAux
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte]
    by_cases heq : i = idx
    · subst heq
      have hbeq : (s[i]'hi == b) = true := beq_iff_eq.mpr hat
      simp only [hbeq, ↓reduceIte]
    · have hne : s[i]'hi ≠ b := hprev i hi (Nat.le_refl _) (by omega)
      have hbeq : (s[i]'hi == b) = false := beq_eq_false_iff_ne.mpr hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega) (by omega) (fun j hj h1 h2 => hprev j hj (by omega) h2)

private theorem array_any_iff_exists {α : Type} (s : Array α) (p : α → Bool) :
    s.any p = true ↔ ∃ (i : Nat) (hi : i < s.size), p (s[i]'hi) = true := by
  rw [Array.any_iff_exists]
  constructor
  · rintro ⟨i, hi, _, _, hp⟩; exact ⟨i, hi, hp⟩
  · rintro ⟨i, hi, hp⟩; exact ⟨i, hi, Nat.zero_le _, hi, hp⟩

private theorem array_any_eq_false_iff {α : Type} (s : Array α) (p : α → Bool) :
    s.any p = false ↔ ∀ (i : Nat) (hi : i < s.size), p (s[i]'hi) = false := by
  constructor
  · intro h i hi
    cases hp : p (s[i]'hi)
    · rfl
    · exfalso
      have htrue := (array_any_iff_exists s p).mpr ⟨i, hi, hp⟩
      rw [h] at htrue
      exact Bool.false_ne_true htrue
  · intro hall
    cases h : s.any p
    · rfl
    · exfalso
      have ⟨i, hi, hp⟩ := (array_any_iff_exists s p).mp h
      rw [hall i hi] at hp
      exact Bool.false_ne_true hp

private theorem u8_lt_128_not_ge_128 {b : U8} (h : b < (128 : U8)) : ¬(b ≥ (128 : U8)) := by
  intro hge
  have h1 : b.toNat < 128 := h
  have h2 : 128 ≤ b.toNat := hge
  omega

private def isAsciiAllAux (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h < (128 : U8) then isAsciiAllAux s (i + 1) rem else false
    else true

private theorem isAsciiAllAux_sound (s : OdinString) (i rem : Nat) (hbound : i + rem = s.size)
    (h : isAsciiAllAux s i rem = true) :
    ∀ j (hj : j < s.size), i ≤ j → s[j]'hj < (128 : U8) := by
  induction rem generalizing i with
  | zero => intro j hj hle; omega
  | succ k ih =>
    unfold isAsciiAllAux at h
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte] at h
    split at h
    · next hlt =>
      intro j hj hle
      by_cases hjEq : j = i
      · subst hjEq; exact hlt
      · exact ih (i + 1) (by omega) h j hj (by omega)
    · exact absurd h Bool.false_ne_true

private theorem ascii_of_all (s : OdinString) (h : isAsciiAllAux s 0 s.size = true) :
    isAsciiString s :=
  fun i hi => isAsciiAllAux_sound s 0 s.size (by omega) h i hi (Nat.zero_le _)

private theorem globChars_ascii :
    globChars.any (fun b => b >= (128 : U8)) = false := by
  rw [array_any_eq_false_iff]
  have hasc : isAsciiString globChars := ascii_of_all globChars rfl
  intro i hi
  exact decide_eq_false (u8_lt_128_not_ge_128 (hasc i hi))

private theorem odinStringContainsAny_globChars (s : OdinString) :
    odinStringContainsAny s globChars = .ok (s.any (fun b => globChars.contains b)) := by
  unfold odinStringContainsAny
  rw [globChars_ascii]
  rfl

private theorem globChars_contains_iff (b : U8) :
    globChars.contains b = true ↔ b = (42 : U8) ∨ b = (63 : U8) ∨ b = (91 : U8) := by
  unfold globChars
  simp only [Array.contains]
  rw [array_any_iff_exists]
  constructor
  · rintro ⟨i, hi, hbeq⟩
    have heq : b = (#[(42 : U8), 63, 91][i]'hi) := beq_iff_eq.mp hbeq
    have hsz : (#[(42 : U8), 63, 91] : OdinString).size = 3 := rfl
    match i with
    | 0 => left; exact heq
    | 1 => right; left; exact heq
    | 2 => right; right; exact heq
    | n + 3 => omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩

private def hasGlobAux (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if h : i < s.size then
      let b := s[i]'h
      if b == (42 : U8) || b == (63 : U8) || b == (91 : U8) then true
      else hasGlobAux s (i + 1) rem
    else false

private theorem hasGlobAux_iff (s : OdinString) (i rem : Nat) (hbound : i + rem = s.size) :
    hasGlobAux s i rem = true ↔
      ∃ (j : Nat) (hj : j < s.size), i ≤ j ∧
        (s[j]'hj = (42 : U8) ∨ s[j]'hj = (63 : U8) ∨ s[j]'hj = (91 : U8)) := by
  induction rem generalizing i with
  | zero =>
    unfold hasGlobAux
    constructor
    · intro h; cases h
    · rintro ⟨j, hj, hge, _⟩; omega
  | succ k ih =>
    unfold hasGlobAux
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte]
    cases hc : ((s[i]'hi == (42 : U8)) || (s[i]'hi == (63 : U8)) || (s[i]'hi == (91 : U8)))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · rintro ⟨j, hj, hge, hg⟩; exact ⟨j, hj, by omega, hg⟩
      · rintro ⟨j, hj, hge, hg⟩
        by_cases hji : j = i
        · subst hji
          exfalso
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
          rcases hg with h1 | h2 | h3
          · exact hc.1.1 h1
          · exact hc.1.2 h2
          · exact hc.2 h3
        · exact ⟨j, hj, by omega, hg⟩
    · simp only [↓reduceIte, true_iff]
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      refine ⟨i, hi, Nat.le_refl _, ?_⟩
      rcases hc with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)

private theorem array_any_globChars_eq (s : OdinString) :
    s.any (fun b => globChars.contains b) = hasGlobAux s 0 s.size := by
  apply Bool.eq_iff_iff.mpr
  rw [array_any_iff_exists, hasGlobAux_iff s 0 s.size (by omega)]
  constructor
  · rintro ⟨i, hi, hc⟩
    exact ⟨i, hi, Nat.zero_le _, (globChars_contains_iff _).mp hc⟩
  · rintro ⟨i, hi, _, hg⟩
    exact ⟨i, hi, (globChars_contains_iff _).mpr hg⟩

private theorem result_pure_eq {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

/-! ## 1. `single_parquet_scan_path` Theorems -/

/-- Exact functional equivalence between captured `single_parquet_scan_path` and its pure spec. -/
theorem single_parquet_scan_path_exact (call : OdinString)
    (hmax : (call.size : Int) ≤ i64MaxInt) :
    single_parquet_scan_path call = .ok (singleParquetScanPathSpec call) := by
  unfold single_parquet_scan_path singleParquetScanPathSpec
  dsimp only
  generalize hs_def : odinStringTrimSpace call = s
  have hs_max : (s.size : Int) ≤ i64MaxInt := by
    rw [← hs_def]
    have := trimSpace_size_le call
    omega
  change (if (!odinStringHasPrefix s readParquetPrefix) = true then pure (#[], false)
    else do
      let rest ← sliceSub s (← sliceLen readParquetPrefix) (← sliceLen s)
      let end_ ← odinStringIndexByte rest (39 : U8)
      if (← (if (← (if end_ ≤ (0 : I64) then pure true else do pure (odinStringTrimSpace (← sliceSub rest (end_ + (1 : I64)) (← sliceLen rest)) != #[(41 : U8)]))) = true then pure true else do pure (← odinStringContainsAny (← sliceSub rest (0 : I64) end_) globChars))) = true then
        pure (#[], false)
      else
        pure ((← sliceSub rest (0 : I64) end_), true)) = _
  cases hpref : odinStringHasPrefix s readParquetPrefix
  · simp only [Bool.not_false, ↓reduceIte]
    rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hpref_le : readParquetPrefix.size ≤ s.size := by
      unfold odinStringHasPrefix at hpref
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpref
      exact hpref.1
    have hplen : sliceLen readParquetPrefix = .ok (Int64.ofInt (readParquetPrefix.size : Int)) := by
      apply sliceLen_of_size_le
      unfold readParquetPrefix i64MaxInt
      decide
    have hslen : sliceLen s = .ok (Int64.ofInt (s.size : Int)) := sliceLen_of_size_le hs_max
    have hpto : (Int64.ofInt (readParquetPrefix.size : Int)).toInt = (readParquetPrefix.size : Int) := by
      apply int64_toInt_ofInt_nat
      unfold readParquetPrefix i64MaxInt
      decide
    have hsto : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat hs_max
    have hsub_rest : sliceSub s (Int64.ofInt (readParquetPrefix.size : Int)) (Int64.ofInt (s.size : Int)) =
        .ok (s.extract readParquetPrefix.size s.size) := by
      have h := sliceSub_of_le (s := s)
        (lo := Int64.ofInt (readParquetPrefix.size : Int))
        (hi := Int64.ofInt (s.size : Int))
        (by omega) (by omega) (by omega)
      have hnat1 : (Int64.ofInt (readParquetPrefix.size : Int)).toInt.toNat = readParquetPrefix.size := by omega
      have hnat2 : (Int64.ofInt (s.size : Int)).toInt.toNat = s.size := by omega
      rw [hnat1, hnat2] at h
      exact h
    rw [hplen, result_bind_ok, hslen, result_bind_ok, hsub_rest, result_bind_ok]
    generalize hrest_def : s.extract readParquetPrefix.size s.size = rest
    have hrest_sz : rest.size = s.size - readParquetPrefix.size := by
      rw [← hrest_def, Array.size_extract]
      omega
    have hrest_max : (rest.size : Int) ≤ i64MaxInt := by omega
    have hrest_len : sliceLen rest = .ok (Int64.ofInt (rest.size : Int)) := sliceLen_of_size_le hrest_max
    have hrest_to : (Int64.ofInt (rest.size : Int)).toInt = (rest.size : Int) := int64_toInt_ofInt_nat hrest_max
    rw [odinStringIndexByte_eq_findByte rest (39 : U8) hrest_max, result_bind_ok]
    cases hfb : findByte rest (39 : U8) with
    | none =>
      have hle0 : ((-1 : I64) ≤ (0 : I64)) := by decide
      simp only [hle0, ↓reduceIte]
      rfl
    | some endIdx =>
      have ⟨_, hend_lt, _, _⟩ := findByteAux_some_props rest (39 : U8) 0 rest.size endIdx (by omega) hfb
      have hend_max : (endIdx : Int) ≤ i64MaxInt := by omega
      have hend_to : (Int64.ofInt (endIdx : Int)).toInt = (endIdx : Int) := int64_toInt_ofInt_nat hend_max
      by_cases hend0 : endIdx = 0
      · subst hend0
        simp only [↓reduceIte, beq_self_eq_true]
        rfl
      · have hgt0 : ¬(Int64.ofInt (endIdx : Int) ≤ (0 : I64)) := by
          intro hle
          have hle' : (Int64.ofInt (endIdx : Int)).toInt ≤ (0 : I64).toInt := Int64.le_iff_toInt_le.mp hle
          have h0 : (0 : I64).toInt = 0 := rfl
          rw [hend_to, h0] at hle'
          omega
        have hbeq0 : (endIdx == 0) = false := beq_eq_false_iff_ne.mpr hend0
        have he1_to : (Int64.ofInt (endIdx : Int) + (1 : I64)).toInt = (endIdx : Int) + 1 := by
          have h := int64_add_one_toInt (x := Int64.ofInt (endIdx : Int)) (by omega) (by omega)
          rw [hend_to] at h
          exact h
        have hsub_tail : sliceSub rest (Int64.ofInt (endIdx : Int) + (1 : I64)) (Int64.ofInt (rest.size : Int)) =
            .ok (rest.extract (endIdx + 1) rest.size) := by
          have h := sliceSub_of_le (s := rest)
            (lo := Int64.ofInt (endIdx : Int) + (1 : I64))
            (hi := Int64.ofInt (rest.size : Int))
            (by omega) (by omega) (by omega)
          have hnat1 : (Int64.ofInt (endIdx : Int) + (1 : I64)).toInt.toNat = endIdx + 1 := by omega
          have hnat2 : (Int64.ofInt (rest.size : Int)).toInt.toNat = rest.size := by omega
          rw [hnat1, hnat2] at h
          exact h
        have hsub_path : sliceSub rest (0 : I64) (Int64.ofInt (endIdx : Int)) =
            .ok (rest.extract 0 endIdx) := by
          have h0 : (0 : I64).toInt = 0 := rfl
          have h := sliceSub_of_le (s := rest)
            (lo := (0 : I64))
            (hi := Int64.ofInt (endIdx : Int))
            (by omega) (by omega) (by omega)
          have hnat1 : (0 : I64).toInt.toNat = 0 := rfl
          have hnat2 : (Int64.ofInt (endIdx : Int)).toInt.toNat = endIdx := by omega
          rw [hnat1, hnat2] at h
          exact h
        simp only [hgt0, ↓reduceIte, hbeq0, Bool.false_eq_true]
        rw [hrest_len, result_bind_ok, hsub_tail, result_bind_ok]
        cases htail : (odinStringTrimSpace (rest.extract (endIdx + 1) rest.size) != #[(41 : U8)])
        · simp only [Bool.false_or]
          rw [result_pure_eq, result_bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hsub_path, result_bind_ok, odinStringContainsAny_globChars, result_bind_ok]
          cases hglob : (rest.extract 0 endIdx).any (fun b => globChars.contains b)
          · rw [result_pure_eq, result_bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rfl
          · rw [result_pure_eq, result_bind_ok]
            simp only [↓reduceIte]
        · simp only [Bool.true_or]
          rw [result_pure_eq, result_bind_ok]
          simp only [↓reduceIte]
          rfl

/-- `single_parquet_scan_path` is universally UB-free on all strings fitting in `i64`. -/
theorem single_parquet_scan_path_no_ub (call : OdinString)
    (hmax : (call.size : Int) ≤ i64MaxInt) :
    ∃ path ok, single_parquet_scan_path call = .ok (path, ok) := by
  have h := single_parquet_scan_path_exact call hmax
  cases hs : singleParquetScanPathSpec call with
  | mk path ok =>
    rw [hs] at h
    exact ⟨path, ok, h⟩

private theorem array_extract_append_split {α : Type} (s : Array α) (k : Nat) (hk : k ≤ s.size) :
    s.extract 0 k ++ s.extract k s.size = s := by
  apply Array.ext
  · simp [Array.size_append, Array.size_extract]; omega
  · intro i h1 h2
    simp only [Array.getElem_append, Array.size_extract]
    split
    · next hlt =>
      rw [Array.getElem_extract]
      congr 1; omega
    · next hge =>
      rw [Array.getElem_extract]
      congr 1; omega

private theorem array_extract_prefix_eq {α : Type} (a b : Array α) :
    (a ++ b).extract 0 a.size = a := by
  apply Array.ext
  · simp [Array.size_extract, Array.size_append]
  · intro i h1 h2
    rw [Array.getElem_extract]
    have hlt : 0 + i < a.size := by omega
    rw [Array.getElem_append_left hlt]
    congr 1; omega

private theorem array_extract_suffix_eq {α : Type} (a b : Array α) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Array.ext
  · simp [Array.size_extract, Array.size_append]
  · intro i h1 h2
    rw [Array.getElem_extract]
    have hge : a.size ≤ a.size + i := by omega
    rw [Array.getElem_append_right hge]
    congr 1; omega

/-- Complete biconditional characterization of when `single_parquet_scan_path` accepts `(call, path)`. -/
theorem single_parquet_scan_path_sound_iff (call path : OdinString)
    (hmax : (call.size : Int) ≤ i64MaxInt) :
    single_parquet_scan_path call = .ok (path, true) ↔ isValidSingleParquetScan call path := by
  rw [single_parquet_scan_path_exact call hmax]
  simp only [Result.ok.injEq]
  unfold singleParquetScanPathSpec isValidSingleParquetScan
  dsimp only
  generalize hs_def : odinStringTrimSpace call = s
  constructor
  · intro h
    cases hpref : odinStringHasPrefix s readParquetPrefix
    · rw [hpref] at h; simp at h
    · rw [hpref] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      unfold odinStringHasPrefix at hpref
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpref
      have ⟨hple, hpext⟩ := hpref
      generalize hrest_def : s.extract readParquetPrefix.size s.size = rest at h
      cases hfb : findByte rest (39 : U8) with
      | none => rw [hfb] at h; simp at h
      | some endIdx =>
        rw [hfb] at h
        dsimp only at h
        have ⟨_, hend_lt, ⟨hend_sz, hend_eq⟩, hend_prev⟩ :=
          findByteAux_some_props rest (39 : U8) 0 rest.size endIdx (by omega) hfb
        cases hend0 : (endIdx == 0)
        · rw [hend0] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          generalize hp_def : rest.extract 0 endIdx = p at h
          generalize htail_def : rest.extract (endIdx + 1) rest.size = tail at h
          cases hcond : (odinStringTrimSpace tail != #[(41 : U8)] || p.any (fun b => globChars.contains b))
          · rw [hcond] at h
            simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true] at h
            subst h
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcond
            have ⟨htail_eq, hnoglob⟩ := hcond
            refine ⟨tail, ?_, ?_, ?_, htail_eq⟩
            · have hs_split : s = readParquetPrefix ++ rest := by
                have hsp := array_extract_append_split s readParquetPrefix.size hple
                rw [hpext, hrest_def] at hsp
                exact hsp.symm
              have hrest_split : rest = p ++ #[(39 : U8)] ++ tail := by
                have h1 := array_extract_append_split rest endIdx (by omega)
                rw [hp_def] at h1
                have h2 : rest.extract endIdx rest.size = #[(39 : U8)] ++ tail := by
                  subst htail_def
                  apply Array.ext
                  · simp [Array.size_extract]; omega
                  · intro i hi1 hi2
                    rw [Array.getElem_extract]
                    by_cases hi0 : i = 0
                    · subst hi0
                      rw [Array.getElem_append_left (by decide)]
                      simp only [Nat.add_zero, hend_eq]
                      rfl
                    · rw [Array.getElem_append_right (by simp; omega)]
                      have hsz1 : (#[(39 : U8)] : OdinString).size = 1 := rfl
                      simp only [hsz1]
                      rw [Array.getElem_extract]
                      congr 1; omega
                rw [h2] at h1
                rw [Array.append_assoc]
                exact h1.symm
              rw [hs_split, hrest_split]
              simp only [Array.append_assoc]
            · rw [← hp_def, Array.size_extract]; have : endIdx ≠ 0 := beq_eq_false_iff_ne.mp hend0; omega
            · intro i hi
              have hi_lt : i < endIdx := by rw [← hp_def, Array.size_extract] at hi; omega
              have hpi : p[i]'hi = rest[i]'(by omega) := by
                subst hp_def
                rw [Array.getElem_extract]
                congr 1; omega
              have hne39 : p[i]'hi ≠ (39 : U8) := by
                rw [hpi]
                exact hend_prev i (by omega) (Nat.zero_le _) hi_lt
              have hnotg : globChars.contains (p[i]'hi) = false :=
                (array_any_eq_false_iff p (fun b => globChars.contains b)).mp hnoglob i hi
              have hng_iff := globChars_contains_iff (p[i]'hi)
              refine ⟨hne39, ?_, ?_, ?_⟩
              · intro h42; have := hng_iff.mpr (Or.inl h42); rw [hnotg] at this; exact Bool.false_ne_true this
              · intro h63; have := hng_iff.mpr (Or.inr (Or.inl h63)); rw [hnotg] at this; exact Bool.false_ne_true this
              · intro h91; have := hng_iff.mpr (Or.inr (Or.inr h91)); rw [hnotg] at this; exact Bool.false_ne_true this
          · rw [hcond] at h; simp at h
        · rw [hend0] at h; simp at h
  · rintro ⟨tail, hs_eq, hpos, hchars, htail_eq⟩
    have hs_eq' : s = readParquetPrefix ++ (path ++ (#[(39 : U8)] ++ tail)) := by
      rw [hs_eq, Array.append_assoc, Array.append_assoc]
    have hpref : odinStringHasPrefix s readParquetPrefix = true := by
      unfold odinStringHasPrefix
      rw [hs_eq', array_extract_prefix_eq]
      simp only [Array.size_append, Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, and_true]
      omega
    rw [hpref]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hrest : s.extract readParquetPrefix.size s.size = path ++ (#[(39 : U8)] ++ tail) := by
      rw [hs_eq', array_extract_suffix_eq]
    rw [hrest]
    have hsz : path.size < (path ++ (#[(39 : U8)] ++ tail)).size := by
      have hsz1 : (#[(39 : U8)] : OdinString).size = 1 := rfl
      rw [Array.size_append, Array.size_append, hsz1]
      omega
    have hat : (path ++ (#[(39 : U8)] ++ tail))[path.size]'hsz = (39 : U8) := by
      rw [Array.getElem_append_right (Nat.le_refl _)]
      have h0 : path.size - path.size = 0 := Nat.sub_self _
      simp [h0]
    have hfb : findByte (path ++ (#[(39 : U8)] ++ tail)) (39 : U8) = some path.size := by
      unfold findByte
      apply findByteAux_of_first (path ++ (#[(39 : U8)] ++ tail)) (39 : U8) 0
        (path ++ (#[(39 : U8)] ++ tail)).size path.size (Nat.zero_le _) (by omega) hsz hat
      intro j hj _ hjlt
      rw [Array.getElem_append_left hjlt]
      exact (hchars j hjlt).1
    rw [hfb]
    dsimp only
    have hne0 : (path.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    have hp_ext : (path ++ (#[(39 : U8)] ++ tail)).extract 0 path.size = path :=
      array_extract_prefix_eq path (#[(39 : U8)] ++ tail)
    have hrest2 : path ++ (#[(39 : U8)] ++ tail) = (path ++ #[(39 : U8)]) ++ tail := by
      rw [Array.append_assoc]
    have ht_ext : (path ++ (#[(39 : U8)] ++ tail)).extract (path.size + 1) (path ++ (#[(39 : U8)] ++ tail)).size = tail := by
      have hsz2 : (path ++ #[(39 : U8)]).size = path.size + 1 := by
        simp [Array.size_append]
      rw [hrest2, ← hsz2]
      exact array_extract_suffix_eq (path ++ #[(39 : U8)]) tail
    rw [hp_ext, ht_ext, htail_eq]
    have hnoglob : path.any (fun b => globChars.contains b) = false := by
      rw [array_any_eq_false_iff]
      intro i hi
      cases hc : globChars.contains (path[i]'hi)
      · rfl
      · exfalso
        have hmem := (globChars_contains_iff (path[i]'hi)).mp hc
        have ⟨_, h42, h63, h91⟩ := hchars i hi
        rcases hmem with h1 | h2 | h3
        · exact h42 h1
        · exact h63 h2
        · exact h91 h3
    simp only [bne_self_eq_false, hnoglob, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem u8_lt_128_ne {b c : U8} (hb : b < (128 : U8)) (hc : (128 : U8) ≤ c) : b ≠ c := by
  intro heq
  rw [heq] at hb
  exact u8_lt_128_not_ge_128 hb hc

private theorem isSpace2_false_of_lt128_fst {b0 b1 : U8} (h : b0 < (128 : U8)) :
    odinIsSpace2 b0 b1 = false := by
  unfold odinIsSpace2
  have hne : (b0 == (0xC2 : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  simp [hne]

private theorem isSpace2_false_of_lt128_snd {b0 b1 : U8} (h : b1 < (128 : U8)) :
    odinIsSpace2 b0 b1 = false := by
  unfold odinIsSpace2
  have hn1 : (b1 == (0x85 : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  have hn2 : (b1 == (0xA0 : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  simp [hn1, hn2]

private theorem isSpace3_false_of_lt128_fst {b0 b1 b2 : U8} (h : b0 < (128 : U8)) :
    odinIsSpace3 b0 b1 b2 = false := by
  unfold odinIsSpace3
  have hn1 : (b0 == (0xE1 : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  have hn2 : (b0 == (0xE2 : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  have hn3 : (b0 == (0xE3 : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  simp [hn1, hn2, hn3]

private theorem isSpace3_false_of_lt128_snd {b0 b1 b2 : U8} (h : b1 < (128 : U8)) :
    odinIsSpace3 b0 b1 b2 = false := by
  unfold odinIsSpace3
  have hn1 : (b1 == (0x9A : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  have hn2 : (b1 == (0x80 : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  have hn3 : (b1 == (0x81 : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  simp [hn1, hn2, hn3]

private theorem isSpace3_false_of_lt128_thd {b0 b1 b2 : U8} (h : b2 < (128 : U8)) :
    odinIsSpace3 b0 b1 b2 = false := by
  unfold odinIsSpace3
  have hge : decide (b2 ≥ (0x80 : U8)) = false := decide_eq_false (u8_lt_128_not_ge_128 h)
  have hn80 : (b2 == (0x80 : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  have hnA8 : (b2 == (0xA8 : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  have hnA9 : (b2 == (0xA9 : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  have hnAF : (b2 == (0xAF : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  have hn9F : (b2 == (0x9F : U8)) = false := beq_eq_false_iff_ne.mpr (u8_lt_128_ne h (by decide))
  simp [hge, hn80, hnA8, hnA9, hnAF, hn9F]

private theorem trimLeftSpaceAux_stop_at_nonspace (s : OdinString) (k : Nat) (hk : k < s.size)
    (hascii : odinIsAsciiSpace (s[k]'hk) = false)
    (hnonutf : (s[k]'hk) < (128 : U8)) :
    ∀ rem i, i ≤ k → odinTrimLeftSpaceAux s i rem ≤ k := by
  intro rem
  refine Nat.strongRecOn (motive := fun rem => ∀ i, i ≤ k → odinTrimLeftSpaceAux s i rem ≤ k) rem ?_
  intro rem ih i hi
  cases rem with
  | zero =>
    unfold odinTrimLeftSpaceAux
    exact hi
  | succ m =>
    unfold odinTrimLeftSpaceAux
    have hlt0 : i < s.size := by omega
    simp only [hlt0, ↓reduceDIte]
    by_cases heq : i = k
    · subst heq
      simp only [hascii, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : i + 1 < s.size
      · simp only [h1, ↓reduceDIte, isSpace2_false_of_lt128_fst hnonutf, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : i + 2 < s.size
        · simp only [h2, ↓reduceDIte, isSpace3_false_of_lt128_fst hnonutf, Bool.false_eq_true, ↓reduceIte]
          exact Nat.le_refl _
        · simp only [h2, ↓reduceDIte]; exact Nat.le_refl _
      · simp only [h1, ↓reduceDIte]; exact Nat.le_refl _
    · cases hsp1 : odinIsAsciiSpace (s[i]'hlt0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : i + 1 < s.size
        · simp only [h1, ↓reduceDIte]
          cases hsp2 : odinIsSpace2 (s[i]'hlt0) (s[i + 1]'h1)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : i + 2 < s.size
            · simp only [h2, ↓reduceDIte]
              cases hsp3 : odinIsSpace3 (s[i]'hlt0) (s[i + 1]'h1) (s[i + 2]'h2)
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hi
              · simp only [↓reduceIte]
                have hne1 : i + 1 ≠ k := by
                  intro h1k
                  have hb : s[i + 1]'h1 < (128 : U8) := by simpa [h1k] using hnonutf
                  rw [isSpace3_false_of_lt128_snd hb] at hsp3
                  exact Bool.false_ne_true hsp3
                have hne2 : i + 2 ≠ k := by
                  intro h2k
                  have hb : s[i + 2]'h2 < (128 : U8) := by simpa [h2k] using hnonutf
                  rw [isSpace3_false_of_lt128_thd hb] at hsp3
                  exact Bool.false_ne_true hsp3
                exact ih (m - 2) (by omega) (i + 3) (by omega)
            · simp only [h2, ↓reduceDIte]; exact hi
          · simp only [↓reduceIte]
            have hne1 : i + 1 ≠ k := by
              intro h1k
              have hb : s[i + 1]'h1 < (128 : U8) := by simpa [h1k] using hnonutf
              rw [isSpace2_false_of_lt128_snd hb] at hsp2
              exact Bool.false_ne_true hsp2
            exact ih (m - 1) (by omega) (i + 2) (by omega)
        · simp only [h1, ↓reduceDIte]; exact hi
      · simp only [↓reduceIte]
        exact ih m (by omega) (i + 1) (by omega)

private theorem trimRightSpaceAux_stop_at_nonspace (s : OdinString) (lo rem : Nat)
    (hlo : lo < s.size)
    (hascii : odinIsAsciiSpace (s[s.size - 1]'(by omega)) = false)
    (hnonutf : (s[s.size - 1]'(by omega)) < (128 : U8)) :
    odinTrimRightSpaceAux s lo s.size rem = s.size := by
  cases rem with
  | zero => unfold odinTrimRightSpaceAux; rfl
  | succ m =>
    unfold odinTrimRightSpaceAux
    have hc : lo < s.size ∧ s.size ≤ s.size := ⟨hlo, Nat.le_refl _⟩
    rw [dif_pos hc]
    dsimp only
    rw [hascii]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : lo + 2 ≤ s.size
    · rw [dif_pos h1]
      rw [isSpace2_false_of_lt128_snd hnonutf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : lo + 3 ≤ s.size
      · rw [dif_pos h2]
        rw [isSpace3_false_of_lt128_thd hnonutf]
        simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [dif_neg h2]
    · rw [dif_neg h1]

private theorem trimSpace_id_of_endpoints (s : OdinString) (hpos : 0 < s.size)
    (h0a : odinIsAsciiSpace (s[0]'hpos) = false) (h0u : s[0]'hpos < (128 : U8))
    (hla : odinIsAsciiSpace (s[s.size - 1]'(by omega)) = false)
    (hlu : s[s.size - 1]'(by omega) < (128 : U8)) :
    odinStringTrimSpace s = s := by
  unfold odinStringTrimSpace
  dsimp only
  have hlo : odinTrimLeftSpaceAux s 0 s.size = 0 := by
    have hle := trimLeftSpaceAux_stop_at_nonspace s 0 hpos h0a h0u s.size 0 (Nat.le_refl 0)
    omega
  rw [hlo]
  have hhi : odinTrimRightSpaceAux s 0 s.size (s.size - 0) = s.size :=
    trimRightSpaceAux_stop_at_nonspace s 0 (s.size - 0) hpos hla hlu
  rw [hhi]
  exact Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)

private theorem trimLeft_ascii_step (s : OdinString) (i rem : Nat)
    (hi : i < s.size) (hsp : odinIsAsciiSpace (s[i]'hi) = true) :
    odinTrimLeftSpaceAux s i (rem + 1) = odinTrimLeftSpaceAux s (i + 1) rem := by
  conv => lhs; unfold odinTrimLeftSpaceAux
  rw [dif_pos hi]
  dsimp only
  rw [hsp]
  simp only [↓reduceIte]

private theorem trimLeft_ascii_stop (s : OdinString) (i rem : Nat)
    (hi : i < s.size) (hsp : odinIsAsciiSpace (s[i]'hi) = false) (hu : s[i]'hi < (128 : U8)) :
    odinTrimLeftSpaceAux s i (rem + 1) = i := by
  unfold odinTrimLeftSpaceAux
  rw [dif_pos hi]
  dsimp only
  rw [hsp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : i + 1 < s.size
  · rw [dif_pos h1, isSpace2_false_of_lt128_fst hu]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : i + 2 < s.size
    · rw [dif_pos h2, isSpace3_false_of_lt128_fst hu]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [dif_neg h2]
  · rw [dif_neg h1]

private theorem trimRight_ascii_step (s : OdinString) (lo hi rem : Nat)
    (hc : lo < hi ∧ hi ≤ s.size) (hsp : odinIsAsciiSpace (s[hi - 1]'(by omega)) = true) :
    odinTrimRightSpaceAux s lo hi (rem + 1) = odinTrimRightSpaceAux s lo (hi - 1) rem := by
  conv => lhs; unfold odinTrimRightSpaceAux
  rw [dif_pos hc]
  dsimp only
  rw [hsp]
  simp only [↓reduceIte]

private theorem trimRight_ascii_stop (s : OdinString) (lo hi rem : Nat)
    (hc : lo < hi ∧ hi ≤ s.size) (hsp : odinIsAsciiSpace (s[hi - 1]'(by omega)) = false)
    (hu : s[hi - 1]'(by omega) < (128 : U8)) :
    odinTrimRightSpaceAux s lo hi (rem + 1) = hi := by
  unfold odinTrimRightSpaceAux
  rw [dif_pos hc]
  dsimp only
  rw [hsp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : lo + 2 ≤ hi
  · rw [dif_pos h1]
    rw [isSpace2_false_of_lt128_snd hu]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : lo + 3 ≤ hi
    · rw [dif_pos h2]
      rw [isSpace3_false_of_lt128_thd hu]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [dif_neg h2]
  · rw [dif_neg h1]

/-- Rejects any `read_parquet('<path>')` whose path contains a glob metacharacter `*`, `?`, or `[`. -/
theorem single_parquet_scan_path_rejects_globs (path : OdinString)
    (hmax : ((readParquetPrefix ++ path ++ #[(39 : U8), (41 : U8)]).size : Int) ≤ i64MaxInt)
    (hglob : ∃ (i : Nat) (hi : i < path.size),
      path[i]'hi = (42 : U8) ∨ path[i]'hi = (63 : U8) ∨ path[i]'hi = (91 : U8)) :
    single_parquet_scan_path (readParquetPrefix ++ path ++ #[(39 : U8), (41 : U8)]) =
      .ok (#[], false) := by
  let u := readParquetPrefix ++ path ++ #[(39 : U8), (41 : U8)]
  have hnot_true : ∀ p, single_parquet_scan_path u ≠ .ok (p, true) := by
    intro p hok
    have ⟨tail, htrim, _, hchars, htail_eq⟩ := (single_parquet_scan_path_sound_iff u p hmax).mp hok
    have hps : readParquetPrefix.size = 14 := rfl
    have hsz2 : (#[(39 : U8), (41 : U8)] : OdinString).size = 2 := rfl
    have hsz1 : (#[(39 : U8)] : OdinString).size = 1 := rfl
    have hszu : u.size = 14 + path.size + 2 := by
      show (readParquetPrefix ++ path ++ #[(39 : U8), (41 : U8)]).size = _
      rw [Array.size_append, Array.size_append, hps, hsz2]
    have hu_sz : 0 < u.size := by omega
    have h0 : u[0]'hu_sz = (114 : U8) := by
      show (readParquetPrefix ++ path ++ #[(39 : U8), (41 : U8)])[0]'hu_sz = (114 : U8)
      rw [Array.getElem_append_left (by rw [Array.size_append, hps]; omega)]
      rw [Array.getElem_append_left (by omega)]
      rfl
    have hlast : u[u.size - 1]'(by omega) = (41 : U8) := by
      have hprp : (readParquetPrefix ++ path).size = 14 + path.size := by
        rw [Array.size_append, hps]
      have hlt_u : u.size - 1 < (readParquetPrefix ++ path ++ #[(39 : U8), (41 : U8)]).size := by
        rw [Array.size_append, Array.size_append, hps, hsz2]; omega
      show (readParquetPrefix ++ path ++ #[(39 : U8), (41 : U8)])[u.size - 1]'hlt_u = (41 : U8)
      have hge_last : (readParquetPrefix ++ path).size ≤ u.size - 1 := by omega
      rw [Array.getElem_append_right hge_last]
      have hidx_lt : u.size - 1 - (readParquetPrefix ++ path).size < (#[(39 : U8), (41 : U8)] : OdinString).size := by
        rw [hsz2]; omega
      have heq : (#[(39 : U8), (41 : U8)])[u.size - 1 - (readParquetPrefix ++ path).size]'hidx_lt =
          (#[(39 : U8), (41 : U8)])[1]'(by decide) := by congr 1; omega
      exact heq
    have hcall_eq : odinStringTrimSpace u = u :=
      trimSpace_id_of_endpoints u hu_sz (by rw [h0]; rfl) (by rw [h0]; decide)
        (by rw [hlast]; rfl) (by rw [hlast]; decide)
    rw [hcall_eq] at htrim
    have hleft : u.extract readParquetPrefix.size u.size = path ++ #[(39 : U8), (41 : U8)] := by
      have hu_assoc : u = readParquetPrefix ++ (path ++ #[(39 : U8), (41 : U8)]) := by
        show readParquetPrefix ++ path ++ #[(39 : U8), (41 : U8)] = _
        rw [Array.append_assoc]
      rw [hu_assoc]
      exact array_extract_suffix_eq readParquetPrefix (path ++ #[(39 : U8), (41 : U8)])
    have hright : (readParquetPrefix ++ p ++ #[(39 : U8)] ++ tail).extract readParquetPrefix.size
        (readParquetPrefix ++ p ++ #[(39 : U8)] ++ tail).size = p ++ #[(39 : U8)] ++ tail := by
      have hr : readParquetPrefix ++ p ++ #[(39 : U8)] ++ tail =
          readParquetPrefix ++ (p ++ #[(39 : U8)] ++ tail) := by
        simp only [Array.append_assoc]
      rw [hr]
      exact array_extract_suffix_eq readParquetPrefix (p ++ #[(39 : U8)] ++ tail)
    have hrest_eq : path ++ #[(39 : U8), (41 : U8)] = p ++ #[(39 : U8)] ++ tail := by
      rw [← hleft, ← hright, htrim]
    have hsz_eq : (path ++ #[(39 : U8), (41 : U8)]).size = (p ++ #[(39 : U8)] ++ tail).size :=
      congrArg Array.size hrest_eq
    simp only [Array.size_append, hsz2, hsz1] at hsz_eq
    rcases hglob with ⟨gi, hgi, hgc⟩
    by_cases hlt : gi < p.size
    · have hget_l : (path ++ #[(39 : U8), (41 : U8)])[gi]'(by simp [Array.size_append]; omega) = path[gi]'hgi :=
        Array.getElem_append_left hgi
      have hget_r : (p ++ #[(39 : U8)] ++ tail)[gi]'(by simp [Array.size_append]; omega) = p[gi]'hlt := by
        rw [Array.getElem_append_left (by simp [Array.size_append]; omega)]
        exact Array.getElem_append_left hlt
      have hpeq : path[gi]'hgi = p[gi]'hlt := by
        rw [← hget_l, ← hget_r]
        simp [hrest_eq]
      have ⟨_, h42, h63, h91⟩ := hchars gi hlt
      rw [← hpeq] at h42 h63 h91
      rcases hgc with h1 | h2 | h3
      · exact h42 h1
      · exact h63 h2
      · exact h91 h3
    · have htail_ge2 : 2 ≤ tail.size := by omega
      have hidx_q : (path ++ #[(39 : U8), (41 : U8)])[path.size]'(by simp [Array.size_append, hsz2]) = (39 : U8) := by
        rw [Array.getElem_append_right (Nat.le_refl _)]
        have h0 : path.size - path.size = 0 := Nat.sub_self _
        have heq : (#[(39 : U8), (41 : U8)])[path.size - path.size]'(by omega) = (#[(39 : U8), (41 : U8)])[0]'(by decide) := by congr 1
        exact heq
      have htail_q : tail[tail.size - 2]'(by omega) = (39 : U8) := by
        have h1 : (p ++ #[(39 : U8)] ++ tail)[path.size]'(by simp [Array.size_append, hsz1]; omega) =
            tail[path.size - (p.size + 1)]'(by omega) := by
          rw [Array.getElem_append_right (by simp [Array.size_append, hsz1]; omega)]
          simp [Array.size_append, hsz1]
        have h3 : tail[tail.size - 2]'(by omega) = tail[path.size - (p.size + 1)]'(by omega) := by
          congr 1; omega
        rw [h3, ← h1]
        have h4 : (p ++ #[(39 : U8)] ++ tail)[path.size]'(by simp [Array.size_append, hsz1]; omega) =
            (path ++ #[(39 : U8), (41 : U8)])[path.size]'(by simp [Array.size_append, hsz2]) := by
          simp [hrest_eq]
        rw [h4, hidx_q]
      have htail_p : tail[tail.size - 1]'(by omega) = (41 : U8) := by
        have h1 : (p ++ #[(39 : U8)] ++ tail)[path.size + 1]'(by simp [Array.size_append, hsz1]; omega) =
            tail[path.size + 1 - (p.size + 1)]'(by omega) := by
          rw [Array.getElem_append_right (by simp [Array.size_append, hsz1]; omega)]
          simp [Array.size_append, hsz1]
        have h3 : tail[tail.size - 1]'(by omega) = tail[path.size + 1 - (p.size + 1)]'(by omega) := by
          congr 1; omega
        have hidx_p : (path ++ #[(39 : U8), (41 : U8)])[path.size + 1]'(by simp [Array.size_append, hsz2]) = (41 : U8) := by
          rw [Array.getElem_append_right (by omega)]
          have h1d : path.size + 1 - path.size = 1 := by omega
          have heq : (#[(39 : U8), (41 : U8)])[path.size + 1 - path.size]'(by omega) = (#[(39 : U8), (41 : U8)])[1]'(by decide) := by congr 1
          exact heq
        rw [h3, ← h1]
        have h4 : (p ++ #[(39 : U8)] ++ tail)[path.size + 1]'(by simp [Array.size_append, hsz1]; omega) =
            (path ++ #[(39 : U8), (41 : U8)])[path.size + 1]'(by simp [Array.size_append, hsz2]) := by
          simp [hrest_eq]
        rw [h4, hidx_p]
      have hlo_le : odinTrimLeftSpaceAux tail 0 tail.size ≤ tail.size - 2 :=
        trimLeftSpaceAux_stop_at_nonspace tail (tail.size - 2) (by omega)
          (by rw [htail_q]; rfl) (by rw [htail_q]; decide) tail.size 0 (Nat.zero_le _)
      have hhi_eq : odinTrimRightSpaceAux tail (odinTrimLeftSpaceAux tail 0 tail.size) tail.size
          (tail.size - odinTrimLeftSpaceAux tail 0 tail.size) = tail.size :=
        trimRightSpaceAux_stop_at_nonspace tail (odinTrimLeftSpaceAux tail 0 tail.size)
          (tail.size - odinTrimLeftSpaceAux tail 0 tail.size) (by omega)
          (by rw [htail_p]; rfl) (by rw [htail_p]; decide)
      have hsz_trim : (odinStringTrimSpace tail).size ≥ 2 := by
        unfold odinStringTrimSpace
        dsimp only
        rw [hhi_eq]
        simp only [Array.size_extract]
        omega
      rw [htail_eq] at hsz_trim
      have hsz41 : (#[(41 : U8)] : OdinString).size = 1 := rfl
      omega
  have ⟨p, ok, hres⟩ := single_parquet_scan_path_no_ub u hmax
  cases ok
  · have hfalse_empty : ∀ call, (singleParquetScanPathSpec call).2 = false →
        singleParquetScanPathSpec call = (#[], false) := by
      intro c hf
      unfold singleParquetScanPathSpec at hf ⊢
      dsimp only at hf ⊢
      cases h1 : odinStringHasPrefix (odinStringTrimSpace c) readParquetPrefix
      · simp [h1]
      · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        cases h2 : findByte ((odinStringTrimSpace c).extract readParquetPrefix.size (odinStringTrimSpace c).size) (39 : U8) with
        | none => rfl
        | some e =>
          simp only [h2] at hf ⊢
          cases h3 : (e == 0)
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hf ⊢
            cases h4 : (odinStringTrimSpace (((odinStringTrimSpace c).extract readParquetPrefix.size (odinStringTrimSpace c).size).extract (e + 1) ((odinStringTrimSpace c).extract readParquetPrefix.size (odinStringTrimSpace c).size).size) != #[(41 : U8)] || (((odinStringTrimSpace c).extract readParquetPrefix.size (odinStringTrimSpace c).size).extract 0 e).any (fun b => globChars.contains b))
            · rw [h4] at hf; simp at hf
            · simp [h4]
          · simp [h3]
    rw [single_parquet_scan_path_exact u hmax]
    have hf2 : (singleParquetScanPathSpec u).2 = false := by
      rw [single_parquet_scan_path_exact u hmax] at hres
      have hEq : singleParquetScanPathSpec u = (p, false) := Result.ok.inj hres
      rw [hEq]
    rw [hfalse_empty u hf2]
  · exact absurd hres (hnot_true p)

private theorem scan_vec_eval (call expectedPath : OdinString) (expectedOk : Bool)
    (hmax : (call.size : Int) ≤ i64MaxInt)
    (htrim : odinStringTrimSpace call = call)
    (hspec :
      (if !odinStringHasPrefix call readParquetPrefix then (#[], false)
       else
         let rest := call.extract readParquetPrefix.size call.size
         match findByte rest (39 : U8) with
         | none => (#[], false)
         | some endIdx =>
           if endIdx == 0 then (#[], false)
           else
             let path := rest.extract 0 endIdx
             let tail := rest.extract (endIdx + 1) rest.size
             if odinStringTrimSpace tail != #[(41 : U8)] || path.any (fun b => globChars.contains b) then (#[], false)
             else (path, true)) = (expectedPath, expectedOk)) :
    single_parquet_scan_path call = .ok (expectedPath, expectedOk) := by
  rw [single_parquet_scan_path_exact call hmax]
  unfold singleParquetScanPathSpec
  dsimp only
  rw [htrim]
  exact congrArg Result.ok hspec

/-- Concrete golden vectors and machine-checked bug counterexamples for `single_parquet_scan_path`:
    asymmetric whitespace (`"read_parquet( 'a.parquet')"` rejected while `"read_parquet('a.parquet'  )"` accepted),
    case-sensitive SQL function name (`"READ_PARQUET('a.parquet')"` rejected),
    and aliased scan (`"read_parquet('a.parquet') AS t"` rejected — exposing `footer_bounds.odin:291` passing `leaf.arg.name`). -/
theorem single_parquet_scan_path_vectors :
    single_parquet_scan_path vecScanSimple = .ok (vecPathSimple, true) ∧
    single_parquet_scan_path vecScanTrimmed = .ok (vecPathSimple, true) ∧
    single_parquet_scan_path vecScanGlobStar = .ok (#[], false) ∧
    single_parquet_scan_path vecScanGlobQ = .ok (#[], false) ∧
    single_parquet_scan_path vecScanGlobBrk = .ok (#[], false) ∧
    single_parquet_scan_path vecScanEmptyPath = .ok (#[], false) ∧
    single_parquet_scan_path vecScanLeadingSpaceBug = .ok (#[], false) ∧
    single_parquet_scan_path vecScanUpperCaseBug = .ok (#[], false) ∧
    single_parquet_scan_path vecScanAliasedBug = .ok (#[], false) := by
  have htClose : odinStringTrimSpace (#[(41 : U8)] : OdinString) = #[(41 : U8)] :=
    trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have htSpacesClose : odinStringTrimSpace (#[(32 : U8), 32, 41] : OdinString) = #[(41 : U8)] := by
    unfold odinStringTrimSpace
    have hlo : odinTrimLeftSpaceAux (#[(32 : U8), 32, 41] : OdinString) 0 3 = 2 := by
      rw [trimLeft_ascii_step _ 0 2 (by decide) (by decide),
          trimLeft_ascii_step _ 1 1 (by decide) (by decide),
          trimLeft_ascii_stop _ 2 0 (by decide) (by decide) (by decide)]
    change (#[(32 : U8), 32, 41] : OdinString).extract
      (odinTrimLeftSpaceAux _ 0 3) (odinTrimRightSpaceAux _ (odinTrimLeftSpaceAux _ 0 3) 3 (3 - odinTrimLeftSpaceAux _ 0 3)) = _
    rw [hlo]
    have hhi : odinTrimRightSpaceAux (#[(32 : U8), 32, 41] : OdinString) 2 3 1 = 3 :=
      trimRight_ascii_stop _ 2 3 0 (by decide) (by decide) (by decide)
    rw [hhi]; decide
  have htAlias : odinStringTrimSpace (#[(41 : U8), 32, 65, 83, 32, 116] : OdinString) = #[(41 : U8), 32, 65, 83, 32, 116] :=
    trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have htTrimmed : odinStringTrimSpace vecScanTrimmed = vecScanTrimmed.extract 2 29 := by
    unfold odinStringTrimSpace
    dsimp only
    have hsz31 : vecScanTrimmed.size = 31 := rfl
    rw [hsz31]
    have hlo : odinTrimLeftSpaceAux vecScanTrimmed 0 31 = 2 := by
      rw [trimLeft_ascii_step _ 0 30 (by decide) (by decide),
          trimLeft_ascii_step _ 1 29 (by decide) (by decide),
          trimLeft_ascii_stop _ 2 28 (by decide) (by decide) (by decide)]
    rw [hlo]
    have hhi : odinTrimRightSpaceAux vecScanTrimmed 2 31 (31 - 2) = 29 := by
      change odinTrimRightSpaceAux vecScanTrimmed 2 31 29 = 29
      rw [trimRight_ascii_step _ 2 31 28 (by decide) (by decide),
          trimRight_ascii_step _ 2 30 27 (by decide) (by decide),
          trimRight_ascii_stop _ 2 29 26 (by decide) (by decide) (by decide)]
    rw [hhi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply scan_vec_eval _ _ _ (by decide)
      (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have heq : (vecScanSimple.extract readParquetPrefix.size vecScanSimple.size).extract (9 + 1)
        (vecScanSimple.extract readParquetPrefix.size vecScanSimple.size).size = #[(41 : U8)] := by decide
    have hfb : findByte (vecScanSimple.extract readParquetPrefix.size vecScanSimple.size) (39 : U8) = some 9 := by decide
    have hpr : odinStringHasPrefix vecScanSimple readParquetPrefix = true := by decide
    dsimp only; rw [hpr, hfb]; dsimp only; rw [heq, htClose, array_any_globChars_eq]; decide
  · rw [single_parquet_scan_path_exact vecScanTrimmed (by decide)]
    unfold singleParquetScanPathSpec; dsimp only; rw [htTrimmed]
    have hpr : odinStringHasPrefix (vecScanTrimmed.extract 2 29) readParquetPrefix = true := by decide
    have hfb : findByte ((vecScanTrimmed.extract 2 29).extract readParquetPrefix.size (vecScanTrimmed.extract 2 29).size) (39 : U8) = some 9 := by decide
    have heq : ((vecScanTrimmed.extract 2 29).extract readParquetPrefix.size (vecScanTrimmed.extract 2 29).size).extract (9 + 1)
        ((vecScanTrimmed.extract 2 29).extract readParquetPrefix.size (vecScanTrimmed.extract 2 29).size).size = #[(32 : U8), 32, 41] := by decide
    rw [hpr, hfb]; dsimp only; rw [heq, htSpacesClose, array_any_globChars_eq]; decide
  · apply scan_vec_eval _ _ _ (by decide)
      (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have hpr : odinStringHasPrefix vecScanGlobStar readParquetPrefix = true := by decide
    have hfb : findByte (vecScanGlobStar.extract readParquetPrefix.size vecScanGlobStar.size) (39 : U8) = some 9 := by decide
    have heq : (vecScanGlobStar.extract readParquetPrefix.size vecScanGlobStar.size).extract (9 + 1)
        (vecScanGlobStar.extract readParquetPrefix.size vecScanGlobStar.size).size = #[(41 : U8)] := by decide
    dsimp only; rw [hpr, hfb]; dsimp only; rw [heq, htClose, array_any_globChars_eq]; decide
  · apply scan_vec_eval _ _ _ (by decide)
      (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have hpr : odinStringHasPrefix vecScanGlobQ readParquetPrefix = true := by decide
    have hfb : findByte (vecScanGlobQ.extract readParquetPrefix.size vecScanGlobQ.size) (39 : U8) = some 10 := by decide
    have heq : (vecScanGlobQ.extract readParquetPrefix.size vecScanGlobQ.size).extract (10 + 1)
        (vecScanGlobQ.extract readParquetPrefix.size vecScanGlobQ.size).size = #[(41 : U8)] := by decide
    dsimp only; rw [hpr, hfb]; dsimp only; rw [heq, htClose, array_any_globChars_eq]; decide
  · apply scan_vec_eval _ _ _ (by decide)
      (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have hpr : odinStringHasPrefix vecScanGlobBrk readParquetPrefix = true := by decide
    have hfb : findByte (vecScanGlobBrk.extract readParquetPrefix.size vecScanGlobBrk.size) (39 : U8) = some 12 := by decide
    have heq : (vecScanGlobBrk.extract readParquetPrefix.size vecScanGlobBrk.size).extract (12 + 1)
        (vecScanGlobBrk.extract readParquetPrefix.size vecScanGlobBrk.size).size = #[(41 : U8)] := by decide
    dsimp only; rw [hpr, hfb]; dsimp only; rw [heq, htClose, array_any_globChars_eq]; decide
  · apply scan_vec_eval _ _ _ (by decide)
      (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have hpr : odinStringHasPrefix vecScanEmptyPath readParquetPrefix = true := by decide
    have hfb : findByte (vecScanEmptyPath.extract readParquetPrefix.size vecScanEmptyPath.size) (39 : U8) = some 0 := by decide
    dsimp only; rw [hpr, hfb]; rfl
  · apply scan_vec_eval _ _ _ (by decide)
      (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have hpr : odinStringHasPrefix vecScanLeadingSpaceBug readParquetPrefix = false := by decide
    dsimp only; rw [hpr]; rfl
  · apply scan_vec_eval _ _ _ (by decide)
      (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have hpr : odinStringHasPrefix vecScanUpperCaseBug readParquetPrefix = false := by decide
    dsimp only; rw [hpr]; rfl
  · apply scan_vec_eval _ _ _ (by decide)
      (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have hpr : odinStringHasPrefix vecScanAliasedBug readParquetPrefix = true := by decide
    have hfb : findByte (vecScanAliasedBug.extract readParquetPrefix.size vecScanAliasedBug.size) (39 : U8) = some 9 := by decide
    have heq : (vecScanAliasedBug.extract readParquetPrefix.size vecScanAliasedBug.size).extract (9 + 1)
        (vecScanAliasedBug.extract readParquetPrefix.size vecScanAliasedBug.size).size = #[(41 : U8), 32, 65, 83, 32, 116] := by decide
    dsimp only; rw [hpr, hfb]; dsimp only; rw [heq, htAlias, array_any_globChars_eq]; decide

/-! ## 2. `find_leaf_index` Theorems -/

private theorem odinStringEqualFold_ascii (u v : OdinString)
    (hu : isAsciiString u) (hv : isAsciiString v) :
    odinStringEqualFold u v = .ok (asciiCaseEq u v) := by
  unfold odinStringEqualFold asciiCaseEq
  have hnu : u.any (fun b => b >= (128 : U8)) = false := by
    rw [array_any_eq_false_iff]
    intro i hi
    exact decide_eq_false (u8_lt_128_not_ge_128 (hu i hi))
  have hnv : v.any (fun b => b >= (128 : U8)) = false := by
    rw [array_any_eq_false_iff]
    intro i hi
    exact decide_eq_false (u8_lt_128_not_ge_128 (hv i hi))
  rw [hnu, hnv]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases hsz : (u.size != v.size) <;> simp

private def findLeafBody (name : OdinString) : Leaf → I64 → Unit → Result (LoopStep Unit I64) :=
  fun (leaf : Leaf) (i : I64) (__bst_6 : Unit) => do
    if (← odinStringEqualFold leaf.name name) then do
      return LoopStep.ret i
    return LoopStep.cont ()

private theorem sliceLoopAux_find_leaf (leaves : OdinSlice Leaf) (name : OdinString)
    (cur rem : Nat) (hbound : cur + rem = leaves.size)
    (hname : isAsciiString name)
    (hleaves : ∀ i (hi : i < leaves.size), isAsciiString (leaves[i]'hi).name) :
    sliceLoopAux leaves cur () (findLeafBody name) =
      if findLeafIndexAux leaves name cur rem >= 0 then
        .ok (.ret (Int64.ofInt (findLeafIndexAux leaves name cur rem)))
      else
        .ok (.done ()) := by
  induction rem generalizing cur with
  | zero =>
    rw [sliceLoopAux]
    unfold findLeafIndexAux
    have hnot : ¬(cur < leaves.size) := by omega
    have hneg : ¬((-1 : Int) ≥ 0) := by omega
    simp only [hnot, ↓reduceDIte, hneg, ↓reduceIte]
  | succ k ih =>
    rw [sliceLoopAux]
    unfold findLeafIndexAux
    have hcur : cur < leaves.size := by omega
    simp only [hcur, ↓reduceDIte]
    have hstep : findLeafBody name (leaves[cur]'hcur) (Int64.ofInt (cur : Int)) () =
        if asciiCaseEq (leaves[cur]'hcur).name name then
          .ok (.ret (Int64.ofInt (cur : Int)))
        else
          .ok (.cont ()) := by
      unfold findLeafBody
      rw [odinStringEqualFold_ascii _ _ (hleaves cur hcur) hname, result_bind_ok]
      cases asciiCaseEq (leaves[cur]'hcur).name name <;> rfl
    rw [hstep]
    cases hm : asciiCaseEq (leaves[cur]'hcur).name name
    · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
      exact ih (cur + 1) (by omega)
    · have hge : ((cur : Int) ≥ 0) := by omega
      simp only [↓reduceIte, hge, result_bind_ok]

/-- Exact specification equivalence for `find_leaf_index` over all ASCII column schemas. -/
theorem find_leaf_index_spec (leaves : OdinSlice Leaf) (name : OdinString)
    (hmax : (leaves.size : Int) ≤ i64MaxInt)
    (hname : isAsciiString name)
    (hleaves : ∀ i (hi : i < leaves.size), isAsciiString (leaves[i]'hi).name) :
    find_leaf_index leaves name = .ok (Int64.ofInt (findLeafIndexSpec leaves name)) := by
  have hrew : find_leaf_index leaves name = (do
      match ← sliceLoop leaves () (findLeafBody name) with
      | .ret r => return r
      | .done _ => pure ()
      return (-(1 : I64))) := rfl
  rw [hrew]
  unfold sliceLoop
  have hnot : ¬((leaves.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  rw [sliceLoopAux_find_leaf leaves name 0 leaves.size (by omega) hname hleaves]
  unfold findLeafIndexSpec
  by_cases hge : findLeafIndexAux leaves name 0 leaves.size ≥ 0
  · simp only [hge, ↓reduceIte, result_bind_ok]
    rfl
  · simp only [hge, ↓reduceIte, result_bind_ok]
    have hneg1 : findLeafIndexAux leaves name 0 leaves.size = -1 := by
      have hall : ∀ cur rem, cur + rem = leaves.size →
          findLeafIndexAux leaves name cur rem = -1 ∨ findLeafIndexAux leaves name cur rem ≥ 0 := by
        intro cur rem
        induction rem generalizing cur with
        | zero => intro _; left; rfl
        | succ k ih =>
          intro hb
          unfold findLeafIndexAux
          have hc : cur < leaves.size := by omega
          simp only [hc, ↓reduceDIte]
          cases asciiCaseEq (leaves[cur]'hc).name name
          · exact ih (cur + 1) (by omega)
          · right; exact Int.natCast_nonneg cur
      rcases hall 0 leaves.size (by omega) with h1 | h2
      · exact h1
      · exact absurd h2 hge
    rw [hneg1]
    rfl

private theorem findLeafIndexAux_props (leaves : OdinSlice Leaf) (name : OdinString)
    (cur rem : Nat) (hbound : cur + rem = leaves.size) :
    (findLeafIndexAux leaves name cur rem = -1 ∧
      ∀ j (hj : j < leaves.size), cur ≤ j → asciiCaseEq (leaves[j]'hj).name name = false) ∨
    (∃ (i : Nat) (hi : i < leaves.size), cur ≤ i ∧
      findLeafIndexAux leaves name cur rem = (i : Int) ∧
      asciiCaseEq (leaves[i]'hi).name name = true ∧
      ∀ j (hj : j < leaves.size), cur ≤ j → j < i → asciiCaseEq (leaves[j]'hj).name name = false) := by
  induction rem generalizing cur with
  | zero =>
    left
    refine ⟨rfl, ?_⟩
    intro j hj hle; omega
  | succ k ih =>
    unfold findLeafIndexAux
    have hc : cur < leaves.size := by omega
    simp only [hc, ↓reduceDIte]
    cases hm : asciiCaseEq (leaves[cur]'hc).name name
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ih (cur + 1) (by omega) with ⟨hneg, hnone⟩ | ⟨i, hi, hge, heq, hmat, hprev⟩
      · left
        refine ⟨hneg, ?_⟩
        intro j hj hle
        by_cases hjc : j = cur
        · subst hjc; exact hm
        · exact hnone j hj (by omega)
      · right
        refine ⟨i, hi, by omega, heq, hmat, ?_⟩
        intro j hj hle hlt
        by_cases hjc : j = cur
        · subst hjc; exact hm
        · exact hprev j hj (by omega) hlt
    · right
      refine ⟨cur, hc, Nat.le_refl _, rfl, hm, ?_⟩
      intro j _ hle hlt; omega

/-- Complete first-match correctness for `find_leaf_index`: returns either the smallest matching
    index `i ∈ [0, leaves.size)` (with all earlier indices non-matching), or `-1` iff no leaf matches. -/
theorem find_leaf_index_first_match (leaves : OdinSlice Leaf) (name : OdinString)
    (hmax : (leaves.size : Int) ≤ i64MaxInt)
    (hname : isAsciiString name)
    (hleaves : ∀ i (hi : i < leaves.size), isAsciiString (leaves[i]'hi).name) :
    ∀ idx : I64, find_leaf_index leaves name = .ok idx →
      ((0 ≤ idx.toInt →
        ∃ hi : idx.toInt.toNat < leaves.size,
          asciiCaseEq (leaves[idx.toInt.toNat]'hi).name name = true ∧
          ∀ j (hj : j < idx.toInt.toNat),
            asciiCaseEq (leaves[j]'(Nat.lt_trans hj hi)).name name = false) ∧
       (idx = -(1 : I64) →
        ∀ j (hj : j < leaves.size), asciiCaseEq (leaves[j]'hj).name name = false) ∧
       (idx = -(1 : I64) ∨ (0 ≤ idx.toInt ∧ idx.toInt < (leaves.size : Int)))) := by
  intro idx hres
  rw [find_leaf_index_spec leaves name hmax hname hleaves] at hres
  cases hres
  unfold findLeafIndexSpec
  rcases findLeafIndexAux_props leaves name 0 leaves.size (by omega) with ⟨hneg, hnone⟩ | ⟨i, hi, _, heq, hmat, hprev⟩
  · rw [hneg]
    have hto : (Int64.ofInt (-1)).toInt = -1 := rfl
    refine ⟨?_, ?_, Or.inl rfl⟩
    · intro hge; rw [hto] at hge; omega
    · intro _ j hj; exact hnone j hj (Nat.zero_le _)
  · rw [heq]
    have hto : (Int64.ofInt (i : Int)).toInt = (i : Int) := int64_toInt_ofInt_nat (by omega)
    have hnat : (Int64.ofInt (i : Int)).toInt.toNat = i := by omega
    refine ⟨?_, ?_, Or.inr ⟨by omega, by omega⟩⟩
    · intro _
      refine ⟨by omega, ?_, ?_⟩
      · have heqL : leaves[(Int64.ofInt (i : Int)).toInt.toNat]'(by omega) = leaves[i]'hi := by
          congr 1
        rw [heqL]
        exact hmat
      · intro j hj
        exact hprev j (by omega) (Nat.zero_le _) (by omega)
    · intro hneg1
      have h1 : (Int64.ofInt (i : Int)).toInt = (-(1 : I64)).toInt := congrArg Int64.toInt hneg1
      have h2 : (-(1 : I64)).toInt = -1 := rfl
      rw [hto, h2] at h1
      omega

private theorem vecLeaves_ascii :
    ∀ i (hi : i < vecLeaves.size), isAsciiString (vecLeaves[i]'hi).name := by
  intro i hi
  have hsz : vecLeaves.size = 3 := rfl
  match i with
  | 0 => exact ascii_of_all leafId.name rfl
  | 1 => exact ascii_of_all leafUserId.name rfl
  | 2 => exact ascii_of_all leafIDUpper.name rfl
  | n + 3 => omega

/-- Concrete golden vectors for `find_leaf_index` (case-insensitive match, first-match on duplicates, missing, empty). -/
theorem find_leaf_index_vectors :
    find_leaf_index vecLeaves vecColUserIdUpper = .ok (1 : I64) ∧
    find_leaf_index vecLeaves vecColIdMixed = .ok (0 : I64) ∧
    find_leaf_index vecLeaves vecColMissing = .ok (-(1 : I64)) ∧
    find_leaf_index (#[] : OdinSlice Leaf) vecColIdMixed = .ok (-(1 : I64)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [find_leaf_index_spec vecLeaves vecColUserIdUpper (by decide) (ascii_of_all _ rfl) vecLeaves_ascii]; rfl
  · rw [find_leaf_index_spec vecLeaves vecColIdMixed (by decide) (ascii_of_all _ rfl) vecLeaves_ascii]; rfl
  · rw [find_leaf_index_spec vecLeaves vecColMissing (by decide) (ascii_of_all _ rfl) vecLeaves_ascii]; rfl
  · rw [find_leaf_index_spec #[] vecColIdMixed (by decide) (ascii_of_all _ rfl) (fun i hi => by simp at hi)]; rfl

end TinyQueryVerified.Stage20FooterBoundsProof
