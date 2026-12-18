import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21HiveCaptured
import TinyQueryVerified.Stage21HiveSpec

open LeadinTrusted
open TinyQueryVerified.Stage21HiveCaptured
open TinyQueryVerified.Stage21HiveSpec

namespace TinyQueryVerified.Stage21HiveProof

/-! ## Shared Arithmetic, Slice, and String Helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at h
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem int64_add_ofNat {a b : Nat} (h : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    Int64.ofInt (a : Int) + Int64.ofInt (b : Int) = Int64.ofInt ((a + b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  have ha : (Int64.ofInt (a : Int)).toInt = (a : Int) := int64_toInt_ofInt_nat (by omega)
  have hb : (Int64.ofInt (b : Int)).toInt = (b : Int) := int64_toInt_ofInt_nat (by omega)
  have hab : (Int64.ofInt ((a + b : Nat) : Int)).toInt = ((a + b : Nat) : Int) :=
    int64_toInt_ofInt_nat h
  rw [Int64.toInt_add, ha, hb, hab]
  have hcast : ((a : Int) + (b : Int)) = ((a + b : Nat) : Int) := by omega
  rw [hcast]
  have hmod := hab
  rw [Int64.toInt_ofInt] at hmod
  exact hmod

private theorem i64_lt_iff (a b : I64) : (a < b) ↔ a.toInt < b.toInt :=
  Int64.lt_iff_toInt_lt

private theorem i64_le_iff (a b : I64) : (a ≤ b) ↔ a.toInt ≤ b.toInt :=
  Int64.le_iff_toInt_le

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

private theorem sliceSub_of_nat {α : Type} {s : Array α} {lo hi : Nat}
    (hle : lo ≤ hi) (hhi : hi ≤ s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceSub s (Int64.ofInt (lo : Int)) (Int64.ofInt (hi : Int)) = Result.ok (s.extract lo hi) := by
  unfold sliceSub
  have hlo : (Int64.ofInt (lo : Int)).toInt = (lo : Int) := int64_toInt_ofInt_nat (by omega)
  have hhi' : (Int64.ofInt (hi : Int)).toInt = (hi : Int) := int64_toInt_ofInt_nat (by omega)
  have hn1 : (Int64.ofInt (lo : Int)).toInt.toNat = lo := by omega
  have hn2 : (Int64.ofInt (hi : Int)).toInt.toNat = hi := by omega
  split
  · omega
  · split
    · omega
    · split
      · omega
      · rw [hn1, hn2]

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_bind_ub {α β : Type} (m : String) (f : α → Result β) :
    ((Result.ub m : Result α) >>= f) = Result.ub m := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

/-! ## Single-Byte `odinStringContains` Characterization -/

private theorem matchAt_single (s : Array U8) (c : U8) (pos : Nat) (h : pos < s.size) :
    odinStringMatchAt s #[c] pos 1 = (s[pos]'h == c) := by
  unfold odinStringMatchAt
  have h1 : pos + 0 < s.size := by omega
  have h2 : 0 < (#[c] : Array U8).size := by simp
  simp only [h1, h2, ↓reduceDIte]
  have hidx0 : (#[c] : Array U8)[0]'h2 = c := rfl
  have hs0 : s[pos + 0]'h1 = s[pos]'h := by simp
  rw [hidx0, hs0]
  cases (s[pos]'h == c) <;> rfl

private theorem indexAux_single_ge_zero_iff (s : Array U8) (c : U8) (i rem : Nat)
    (hbound : i + rem = s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    ((odinStringIndexAux s #[c] i rem ≥ (0 : I64)) ↔
      ∃ j, i ≤ j ∧ ∃ hj : j < s.size, s[j]'hj = c) := by
  induction rem generalizing i with
  | zero =>
    unfold odinStringIndexAux
    constructor
    · intro h
      have hge : (-1 : I64) ≥ (0 : I64) := h
      have : ¬((-1 : I64) ≥ (0 : I64)) := by decide
      exact absurd hge this
    · rintro ⟨j, hij, hj, _⟩
      omega
  | succ k ih =>
    unfold odinStringIndexAux
    have hle : i + (#[c] : Array U8).size ≤ s.size := by
      have : (#[c] : Array U8).size = 1 := rfl
      omega
    have hi : i < s.size := by omega
    simp only [hle, ↓reduceIte]
    have hsz1 : (#[c] : Array U8).size = 1 := rfl
    rw [hsz1, matchAt_single s c i hi]
    by_cases hEq : s[i]'hi = c
    · have hb : (s[i]'hi == c) = true := beq_iff_eq.mpr hEq
      simp only [hb, ↓reduceIte]
      constructor
      · intro _
        exact ⟨i, Nat.le_refl _, hi, hEq⟩
      · intro _
        have h0 : (0 : I64).toInt = 0 := by decide
        have hti : (Int64.ofNat i).toInt = (i : Int) := by
          have : Int64.ofNat i = Int64.ofInt (i : Int) := rfl
          rw [this]
          exact int64_toInt_ofInt_nat (by omega)
        exact (i64_le_iff 0 (Int64.ofNat i)).mpr (by omega)
    · have hb : (s[i]'hi == c) = false := beq_false_of_ne hEq
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · rintro ⟨j, hj1, hj2, hjeq⟩
        exact ⟨j, by omega, hj2, hjeq⟩
      · rintro ⟨j, hj1, hj2, hjeq⟩
        by_cases hji : j = i
        · subst hji; exact absurd hjeq hEq
        · exact ⟨j, by omega, hj2, hjeq⟩

private theorem odinStringContains_single_iff (s : OdinString) (c : U8)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    ∃ b : Bool,
      odinStringContains s #[c] = Result.ok b ∧
      (b = true ↔ ∃ j, ∃ hj : j < s.size, s[j]'hj = c) := by
  unfold odinStringContains odinStringIndex
  have hnot : ¬((s.size : Int) > i64MaxInt) := by omega
  have hne0 : ¬((#[c] : OdinString).size == 0) := by simp
  simp only [hnot, hne0, ↓reduceIte]
  by_cases hsz : s.size = 0
  · have hgt : (#[c] : OdinString).size > s.size := by
      have : (#[c] : OdinString).size = 1 := rfl
      omega
    simp only [hgt, ↓reduceIte, result_pure]
    refine ⟨decide ((-1 : I64) ≥ (0 : I64)), rfl, ?_⟩
    constructor
    · intro h; simp at h
    · rintro ⟨j, hj, _⟩; omega
  · have hnotgt : ¬((#[c] : OdinString).size > s.size) := by
      have : (#[c] : OdinString).size = 1 := rfl
      omega
    simp only [hnotgt, ↓reduceIte, result_pure]
    have hrem : 0 + (s.size - (#[c] : OdinString).size + 1) = s.size := by
      have : (#[c] : OdinString).size = 1 := rfl
      omega
    refine ⟨decide (odinStringIndexAux s #[c] 0 (s.size - (#[c] : OdinString).size + 1) ≥ (0 : I64)), rfl, ?_⟩
    rw [decide_eq_true_iff, indexAux_single_ge_zero_iff s c 0 _ hrem hmax]
    constructor
    · rintro ⟨j, _, hj, heq⟩; exact ⟨j, hj, heq⟩
    · rintro ⟨j, hj, heq⟩; exact ⟨j, Nat.zero_le _, hj, heq⟩

/-! ## Hex Decode & List Specification Helpers -/

private theorem odinHexDecodeSequence_two (b0 b1 : U8) :
    odinHexDecodeSequence #[b0, b1] =
      if isHexByte b0 && isHexByte b1 then (hexPairByte b0 b1, true)
      else ((0 : U8), false) := by
  unfold odinHexDecodeSequence isHexByte hexPairByte
  have h2 : 2 ≤ (#[b0, b1] : Array U8).size := by simp
  simp only [h2, ↓reduceDIte]
  by_cases h0x : b0 == (48 : U8) && (b1 == (120 : U8) || b1 == (88 : U8))
  · have h0x' : (#[b0, b1] : Array U8)[0] == (48 : U8) &&
        ((#[b0, b1] : Array U8)[1] == (120 : U8) || (#[b0, b1] : Array U8)[1] == (88 : U8)) := h0x
    simp only [h0x', ↓reduceIte]
    have hex0 : ((#[b0, b1] : Array U8).extract 2 (#[b0, b1] : Array U8).size).size = 0 := by
      simp
    have hne2 : ¬((#[b0, b1] : Array U8).extract 2 (#[b0, b1] : Array U8).size).size = 2 := by
      omega
    simp only [hne2, ↓reduceDIte]
    have hb1_cases : b1 = (120 : U8) ∨ b1 = (88 : U8) := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h0x
      exact h0x.2
    rcases hb1_cases with rfl | rfl
    · have hfalse : (decide (odinDigitVal (120 : U8) < 16)) = false := by decide
      simp [hfalse]
    · have hfalse : (decide (odinDigitVal (88 : U8) < 16)) = false := by decide
      simp [hfalse]
  · have h0x' : ((#[b0, b1] : Array U8)[0] == (48 : U8) &&
        ((#[b0, b1] : Array U8)[1] == (120 : U8) || (#[b0, b1] : Array U8)[1] == (88 : U8))) = false :=
      Bool.eq_false_iff.mpr h0x
    simp only [h0x', Bool.false_eq_true, ↓reduceIte]
    have heq2 : (#[b0, b1] : Array U8).size = 2 := rfl
    simp only [heq2, ↓reduceDIte]
    have e0 : (#[b0, b1] : Array U8)[0] = b0 := rfl
    have e1 : (#[b0, b1] : Array U8)[1] = b1 := rfl
    simp only [e0, e1]

private theorem array_extract_two (s : Array U8) (k : Nat) (hk : k + 2 ≤ s.size) :
    s.extract k (k + 2) = #[s[k]'(by omega), s[k + 1]'(by omega)] := by
  apply Array.ext
  · simp [Array.size_extract]; omega
  · intro i hi1 hi2
    have hi_lt : i < 2 := by simpa using hi2
    rw [Array.getElem_extract]
    match i with
    | 0 => simp
    | 1 => simp

private theorem list_drop_cons_of_lt {α : Type} (a : Array α) (i : Nat) (hi : i < a.size) :
    a.toList.drop i = a[i]'hi :: a.toList.drop (i + 1) := by
  have hi' : i < a.toList.length := by simpa using hi
  rw [List.drop_eq_getElem_cons hi']
  rfl

private theorem expectedHiveDecodeList_cons_short (b : U8) (rest : List U8)
    (hb : b == (37 : U8)) (hlen : rest.length < 2) :
    expectedHiveDecodeList (b :: rest) = b :: expectedHiveDecodeList rest := by
  cases rest with
  | nil => simp [expectedHiveDecodeList, hb]
  | cons a tl =>
    cases tl with
    | nil => simp [expectedHiveDecodeList, hb]
    | cons _ _ => simp at hlen; omega

private theorem expectedHiveDecodeList_cons_ne37 (b : U8) (rest : List U8)
    (hb : ¬(b == (37 : U8)) = true) :
    expectedHiveDecodeList (b :: rest) = b :: expectedHiveDecodeList rest := by
  have hbf : (b == (37 : U8)) = false := Bool.eq_false_iff.mpr hb
  conv => lhs; unfold expectedHiveDecodeList
  simp only [hbf, Bool.false_eq_true, ↓reduceIte]

private theorem expectedHiveDecodeList_plain (xs : List U8)
    (h : ∀ x ∈ xs, x ≠ (37 : U8)) :
    expectedHiveDecodeList xs = xs := by
  induction xs with
  | nil => simp [expectedHiveDecodeList]
  | cons b rest ih =>
    have hb := h b (List.mem_cons_self ..)
    have hne37 : (b == (37 : U8)) = false := beq_false_of_ne hb
    unfold expectedHiveDecodeList
    simp only [hne37, Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact ih (fun x hx => h x (List.mem_cons_of_mem b hx))

private theorem expectedHiveDecodeList_length_le (xs : List U8) :
    (expectedHiveDecodeList xs).length ≤ xs.length := by
  match xs with
  | [] => simp [expectedHiveDecodeList]
  | b :: rest =>
    unfold expectedHiveDecodeList
    by_cases h37 : b == (37 : U8)
    · simp only [h37, ↓reduceIte]
      match rest with
      | [] => simp [expectedHiveDecodeList]
      | [h1] =>
        have ih := expectedHiveDecodeList_length_le [h1]
        simp only [List.length_cons] at ih ⊢
        omega
      | h1 :: h2 :: tail =>
        by_cases hh : isHexByte h1 && isHexByte h2
        · simp only [hh, ↓reduceIte]
          have ih := expectedHiveDecodeList_length_le tail
          simp only [List.length_cons]
          omega
        · simp only [hh, Bool.false_eq_true, ↓reduceIte]
          have ih := expectedHiveDecodeList_length_le (h1 :: h2 :: tail)
          simp only [List.length_cons] at ih ⊢
          omega
    · simp only [h37, Bool.false_eq_true, ↓reduceIte]
      have ih := expectedHiveDecodeList_length_le rest
      simp only [List.length_cons]
      omega
termination_by xs.length

private theorem hexUpperDigit_isHex (n : Nat) (hn : n < 16) :
    isHexByte (hexUpperDigit n) = true := by
  unfold isHexByte hexUpperDigit odinDigitVal
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | n + 16 => omega

private theorem hexUpperDigit_val (n : Nat) (hn : n < 16) :
    odinDigitVal (hexUpperDigit n) = n := by
  unfold hexUpperDigit odinDigitVal
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | n + 16 => omega

private theorem hexPairByte_upper_roundtrip (b : U8) :
    hexPairByte (hexUpperDigit (b.toNat / 16)) (hexUpperDigit (b.toNat % 16)) = b := by
  unfold hexPairByte
  have hhi : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
  have hlo : b.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
  rw [hexUpperDigit_val _ hhi, hexUpperDigit_val _ hlo]
  have hre : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
  rw [hre]
  exact UInt8.ofNat_toNat

private theorem expectedHiveDecodeList_hiveEncodeList (xs : List U8) :
    expectedHiveDecodeList (hiveEncodeList xs) = xs := by
  induction xs with
  | nil => simp [hiveEncodeList, expectedHiveDecodeList]
  | cons b rest ih =>
    unfold hiveEncodeList
    by_cases hsp : b == (37 : U8)
    · simp only [hsp, ↓reduceIte]
      unfold expectedHiveDecodeList
      have h37 : ((37 : U8) == (37 : U8)) = true := rfl
      have hhi : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
      have hlo : b.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
      have hh1 := hexUpperDigit_isHex (b.toNat / 16) hhi
      have hh2 := hexUpperDigit_isHex (b.toNat % 16) hlo
      simp only [h37, hh1, hh2, Bool.and_self, ↓reduceIte]
      rw [hexPairByte_upper_roundtrip b, ih]
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      have hne37 : (b == (37 : U8)) = false := Bool.eq_false_iff.mpr hsp
      unfold expectedHiveDecodeList
      simp only [hne37, Bool.false_eq_true, ↓reduceIte]
      rw [ih]

private theorem hiveEncodeList_length_le (xs : List U8) :
    (hiveEncodeList xs).length ≤ 3 * xs.length := by
  induction xs with
  | nil => simp [hiveEncodeList]
  | cons b rest ih =>
    unfold hiveEncodeList
    split <;> simp only [List.length_cons] <;> omega

/-! ## Core `whileLoop` Verification for `hive_decode` -/

private theorem whileLoop_congr {σ ρ : Type} (fuel : Nat)
    {c1 c2 : σ → Result Bool} {b1 b2 : σ → Result (LoopStep σ ρ)}
    (hc : ∀ x, c1 x = c2 x) (hb : ∀ x, b1 x = b2 x) (s : σ) :
    whileLoop fuel c1 b1 s = whileLoop fuel c2 b2 s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold whileLoop
    rw [hc s]
    cases c2 s with
    | ub m => rfl
    | ok cond =>
      cases cond
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_bind_ok]
        rw [hb s]
        cases b2 s with
        | ub m => rfl
        | ok step =>
          cases step with
          | cont s' => exact ih s'
          | brk s' => rfl
          | ret r => rfl

private def hiveDecodeCond (s : OdinString) (st : OdinString × I64) : Result Bool := do
  let n ← sliceLen s
  pure (decide (st.2 < n))

private def hiveDecodeBody (s : OdinString) (st : OdinString × I64) :
    Result (LoopStep (OdinString × I64) OdinString) := do
  let b := st.1
  let i := st.2
  let c0 ← sliceGet s i
  let isPct : Bool ←
    if c0 == (37 : U8) then do
      let n ← sliceLen s
      pure (decide (i + (2 : I64) < n))
    else pure false
  if isPct then do
    let sub ← sliceSub s (i + (1 : I64)) (i + (3 : I64))
    let tup := odinHexDecodeSequence sub
    if tup.2 then
      pure (LoopStep.cont (b.push tup.1, i + (3 : I64)))
    else do
      let c1 ← sliceGet s i
      pure (LoopStep.cont (b.push c1, i + (1 : I64)))
  else do
    let c1 ← sliceGet s i
    pure (LoopStep.cont (b.push c1, i + (1 : I64)))

private theorem whileLoop_succ {σ ρ : Type} (k : Nat) (cond : σ → Result Bool)
    (body : σ → Result (LoopStep σ ρ)) (s : σ) :
    whileLoop (k + 1) cond body s =
      (do
        if !(← cond s) then .ok (.done s)
        else
          match ← body s with
          | .cont s' => whileLoop k cond body s'
          | .brk s' => .ok (.done s')
          | .ret r => .ok (.ret r)) := rfl

private theorem hive_decode_loop_exact (s : OdinString) (hmax : (s.size : Int) + 2 ≤ i64MaxInt) :
    ∀ (fuel idx : Nat) (acc : OdinString),
      idx ≤ s.size →
      s.size - idx + 1 ≤ fuel →
      whileLoop fuel (hiveDecodeCond s) (hiveDecodeBody s) (acc, Int64.ofInt (idx : Int))
      = Result.ok (LoopOut.done ((acc.toList ++ expectedHiveDecodeList (s.toList.drop idx)).toArray, Int64.ofInt (s.size : Int))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx acc hle hfuel
    omega
  | succ k ih =>
    intro idx acc hle hfuel
    rw [whileLoop_succ]
    have hmax0 : (s.size : Int) ≤ i64MaxInt := by omega
    have hlen : sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := sliceLen_of_size_le hmax0
    have hti_idx : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
    have hti_sz : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat hmax0
    by_cases hlt : idx < s.size
    · have hcond : hiveDecodeCond s (acc, Int64.ofInt (idx : Int)) = Result.ok true := by
        unfold hiveDecodeCond
        have hlt_b : decide (Int64.ofInt (idx : Int) < Int64.ofInt (s.size : Int)) = true := by
          rw [decide_eq_true_iff, i64_lt_iff, hti_idx, hti_sz]; omega
        simp only [hlen, result_bind_ok, result_pure, hlt_b]
      rw [hcond]
      simp only [result_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hget0 : sliceGet s (Int64.ofInt (idx : Int)) = Result.ok (s[idx]'hlt) :=
        sliceGet_of_nat hlt hmax0
      have hdrop0 : s.toList.drop idx = s[idx]'hlt :: s.toList.drop (idx + 1) :=
        list_drop_cons_of_lt s idx hlt
      by_cases h37 : s[idx]'hlt == (37 : U8)
      · have h2eq : Int64.ofInt (idx : Int) + (2 : I64) = Int64.ofInt ((idx + 2 : Nat) : Int) :=
          int64_add_ofNat (a := idx) (b := 2) (by omega)
        have hti_idx2 : (Int64.ofInt ((idx + 2 : Nat) : Int)).toInt = ((idx + 2 : Nat) : Int) :=
          int64_toInt_ofInt_nat (by omega)
        by_cases hlt2 : idx + 2 < s.size
        · have hcond2 : decide (Int64.ofInt (idx : Int) + (2 : I64) < Int64.ofInt (s.size : Int)) = true := by
            rw [h2eq, decide_eq_true_iff, i64_lt_iff, hti_idx2, hti_sz]; omega
          have h1eq : Int64.ofInt (idx : Int) + (1 : I64) = Int64.ofInt ((idx + 1 : Nat) : Int) :=
            int64_add_ofNat (a := idx) (b := 1) (by omega)
          have h3eq : Int64.ofInt (idx : Int) + (3 : I64) = Int64.ofInt ((idx + 3 : Nat) : Int) :=
            int64_add_ofNat (a := idx) (b := 3) (by omega)
          have hsub : sliceSub s (Int64.ofInt ((idx + 1 : Nat) : Int)) (Int64.ofInt ((idx + 3 : Nat) : Int)) =
              Result.ok (s.extract (idx + 1) (idx + 3)) :=
            sliceSub_of_nat (by omega) (by omega) hmax0
          have hext : s.extract (idx + 1) (idx + 3) = #[s[idx + 1]'(by omega), s[idx + 2]'(by omega)] := by
            have := array_extract_two s (idx + 1) (by omega)
            simpa [Nat.add_assoc] using this
          have hdrop1 : s.toList.drop (idx + 1) = s[idx + 1]'(by omega) :: s.toList.drop (idx + 2) :=
            list_drop_cons_of_lt s (idx + 1) (by omega)
          have hdrop2 : s.toList.drop (idx + 2) = s[idx + 2]'(by omega) :: s.toList.drop (idx + 3) :=
            list_drop_cons_of_lt s (idx + 2) (by omega)
          by_cases hhex : isHexByte (s[idx + 1]'(by omega)) && isHexByte (s[idx + 2]'(by omega))
          · have hdec : odinHexDecodeSequence #[s[idx + 1]'(by omega), s[idx + 2]'(by omega)] =
                (hexPairByte (s[idx + 1]'(by omega)) (s[idx + 2]'(by omega)), true) := by
              rw [odinHexDecodeSequence_two]
              simp only [hhex, ↓reduceIte]
            have hbody : hiveDecodeBody s (acc, Int64.ofInt (idx : Int)) =
                Result.ok (LoopStep.cont (acc.push (hexPairByte (s[idx + 1]'(by omega)) (s[idx + 2]'(by omega))), Int64.ofInt ((idx + 3 : Nat) : Int))) := by
              unfold hiveDecodeBody
              simp only [hget0, result_bind_ok, h37, ↓reduceIte, hlen, result_pure, hcond2,
                h1eq, h3eq, hsub, hext, hdec]
            rw [hbody]
            simp only [result_bind_ok]
            rw [ih (idx + 3) (acc.push (hexPairByte (s[idx + 1]'(by omega)) (s[idx + 2]'(by omega)))) (by omega) (by omega)]
            have hlist : expectedHiveDecodeList (s.toList.drop idx) =
                hexPairByte (s[idx + 1]'(by omega)) (s[idx + 2]'(by omega)) :: expectedHiveDecodeList (s.toList.drop (idx + 3)) := by
              rw [hdrop0, hdrop1, hdrop2, expectedHiveDecodeList]
              simp only [h37, hhex, ↓reduceIte]
            rw [hlist]
            simp only [Array.toList_push, List.append_assoc, List.singleton_append]
          · have hdec : odinHexDecodeSequence #[s[idx + 1]'(by omega), s[idx + 2]'(by omega)] =
                ((0 : U8), false) := by
              rw [odinHexDecodeSequence_two]
              simp only [hhex, Bool.false_eq_true, ↓reduceIte]
            have hbody : hiveDecodeBody s (acc, Int64.ofInt (idx : Int)) =
                Result.ok (LoopStep.cont (acc.push (s[idx]'hlt), Int64.ofInt ((idx + 1 : Nat) : Int))) := by
              unfold hiveDecodeBody
              simp only [hget0, result_bind_ok, h37, ↓reduceIte, hlen, result_pure, hcond2,
                h1eq, h3eq, hsub, hext, hdec, Bool.false_eq_true]
            rw [hbody]
            simp only [result_bind_ok]
            rw [ih (idx + 1) (acc.push (s[idx]'hlt)) (by omega) (by omega)]
            have hlist : expectedHiveDecodeList (s.toList.drop idx) =
                s[idx]'hlt :: expectedHiveDecodeList (s.toList.drop (idx + 1)) := by
              have h1 : s.toList.drop idx = s[idx]'hlt :: s[idx + 1]'(by omega) :: s[idx + 2]'(by omega) :: s.toList.drop (idx + 3) := by
                rw [hdrop0, hdrop1, hdrop2]
              have h2 : s.toList.drop (idx + 1) = s[idx + 1]'(by omega) :: s[idx + 2]'(by omega) :: s.toList.drop (idx + 3) := by
                rw [hdrop1, hdrop2]
              rw [h1, h2]
              conv => lhs; rw [expectedHiveDecodeList]
              simp only [h37, hhex, Bool.false_eq_true, ↓reduceIte]
            rw [hlist]
            simp only [Array.toList_push, List.append_assoc, List.singleton_append]
        · have hcond2 : decide (Int64.ofInt (idx : Int) + (2 : I64) < Int64.ofInt (s.size : Int)) = false := by
            rw [h2eq, decide_eq_false_iff_not, i64_lt_iff, hti_idx2, hti_sz]; omega
          have h1eq : Int64.ofInt (idx : Int) + (1 : I64) = Int64.ofInt ((idx + 1 : Nat) : Int) :=
            int64_add_ofNat (a := idx) (b := 1) (by omega)
          have hbody : hiveDecodeBody s (acc, Int64.ofInt (idx : Int)) =
              Result.ok (LoopStep.cont (acc.push (s[idx]'hlt), Int64.ofInt ((idx + 1 : Nat) : Int))) := by
            unfold hiveDecodeBody
            simp only [hget0, result_bind_ok, h37, ↓reduceIte, hlen, result_pure, hcond2,
              Bool.false_eq_true, h1eq]
          rw [hbody]
          simp only [result_bind_ok]
          rw [ih (idx + 1) (acc.push (s[idx]'hlt)) (by omega) (by omega)]
          have htail_len : (s.toList.drop (idx + 1)).length < 2 := by
            simp only [List.length_drop, Array.length_toList]; omega
          have hlist : expectedHiveDecodeList (s.toList.drop idx) =
              s[idx]'hlt :: expectedHiveDecodeList (s.toList.drop (idx + 1)) := by
            rw [hdrop0]
            exact expectedHiveDecodeList_cons_short _ _ h37 htail_len
          rw [hlist]
          simp only [Array.toList_push, List.append_assoc, List.singleton_append]
      · have h1eq : Int64.ofInt (idx : Int) + (1 : I64) = Int64.ofInt ((idx + 1 : Nat) : Int) :=
          int64_add_ofNat (a := idx) (b := 1) (by omega)
        have hbody : hiveDecodeBody s (acc, Int64.ofInt (idx : Int)) =
            Result.ok (LoopStep.cont (acc.push (s[idx]'hlt), Int64.ofInt ((idx + 1 : Nat) : Int))) := by
          unfold hiveDecodeBody
          simp only [hget0, result_bind_ok, h37, Bool.false_eq_true, ↓reduceIte,
            result_pure, h1eq]
        rw [hbody]
        simp only [result_bind_ok]
        rw [ih (idx + 1) (acc.push (s[idx]'hlt)) (by omega) (by omega)]
        have hlist : expectedHiveDecodeList (s.toList.drop idx) =
            s[idx]'hlt :: expectedHiveDecodeList (s.toList.drop (idx + 1)) := by
          rw [hdrop0, expectedHiveDecodeList_cons_ne37 _ _ h37]
        rw [hlist]
        simp only [Array.toList_push, List.append_assoc, List.singleton_append]
    · have heq : idx = s.size := by omega
      subst heq
      have hcond : hiveDecodeCond s (acc, Int64.ofInt (s.size : Int)) = Result.ok false := by
        unfold hiveDecodeCond
        have hlt_b : decide (Int64.ofInt (s.size : Int) < Int64.ofInt (s.size : Int)) = false := by
          rw [decide_eq_false_iff_not, i64_lt_iff]; omega
        simp only [hlen, result_bind_ok, result_pure, hlt_b]
      rw [hcond]
      simp only [result_bind_ok, Bool.not_false, ↓reduceIte]
      have hdrop : s.toList.drop s.size = [] := by
        apply List.drop_eq_nil_of_le
        simp
      rw [hdrop]
      simp [expectedHiveDecodeList]

/-! ## Audited Theorems: `hive_decode` -/

/-- Exact specification of patched `hive.odin:hive_decode` (RFC 3986 percent-decoding):
    UB-free for all strings with `s.size + 2 ≤ i64MaxInt` and `fuel ≥ s.size + 1`. -/
theorem hive_decode_exact (s : OdinString) (hmax : (s.size : Int) + 2 ≤ i64MaxInt)
    (fuel : Nat) (hfuel : s.size + 1 ≤ fuel) :
    hive_decode fuel s = Result.ok (expectedHiveDecode s) := by
  unfold hive_decode
  have hmax0 : (s.size : Int) ≤ i64MaxInt := by omega
  obtain ⟨b37, hc37, hiff37⟩ := odinStringContains_single_iff s (37 : U8) hmax0
  simp only [hc37, result_bind_ok]
  cases b37
  · simp only [Bool.not_false, ↓reduceIte, result_pure]
    have hplain : ∀ x ∈ s.toList, x ≠ (37 : U8) := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hx
      have hj' : j < s.size := by simpa using hj
      intro heq
      have : false = true := hiff37.mpr ⟨j, hj', by simpa [heq] using hxj⟩
      cases this
    unfold expectedHiveDecode
    rw [expectedHiveDecodeList_plain s.toList hplain]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_pure]
    have h0 : (0 : I64) = Int64.ofInt ((0 : Nat) : Int) := rfl
    rw [h0]
    have hloop := hive_decode_loop_exact s hmax fuel 0 (#[] : OdinString) (Nat.zero_le _) (by omega)
    rw [whileLoop_congr (c2 := hiveDecodeCond s) (b2 := hiveDecodeBody s)]
    · rw [hloop]
      simp [result_bind_ok, expectedHiveDecode]
    · intro _; rfl
    · intro x; unfold hiveDecodeBody
      cases hg : sliceGet s x.snd with
      | ub _ => simp [hg, result_bind_ub]
      | ok c0 =>
        simp only [hg, result_bind_ok, result_pure]
        split
        · cases hl : sliceLen s with
          | ub _ => simp [result_bind_ub]
          | ok _ => simp [result_bind_ok]
        · simp [result_bind_ok]

/-- Length contraction: `hive_decode` never expands a string (`out.size ≤ s.size`). -/
theorem hive_decode_size_le (s : OdinString) (hmax : (s.size : Int) + 2 ≤ i64MaxInt)
    (fuel : Nat) (hfuel : s.size + 1 ≤ fuel) :
    ∃ out : OdinString, hive_decode fuel s = Result.ok out ∧ out.size ≤ s.size := by
  refine ⟨expectedHiveDecode s, hive_decode_exact s hmax fuel hfuel, ?_⟩
  unfold expectedHiveDecode
  simpa using expectedHiveDecodeList_length_le s.toList

/-- Fast-path identity: strings containing no `'%'` (even if they contain `'+'`!) are returned
    unchanged with zero loop iterations (even at `fuel = 0`). -/
theorem hive_decode_plain_id (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt)
    (hnoPct : ∀ j (hj : j < s.size), s[j]'hj ≠ (37 : U8))
    (fuel : Nat) :
    hive_decode fuel s = Result.ok s := by
  unfold hive_decode
  obtain ⟨b37, hc37, hiff37⟩ := odinStringContains_single_iff s (37 : U8) hmax
  have hb37 : b37 = false := by
    cases b37
    · rfl
    · obtain ⟨j, hj, heq⟩ := hiff37.mp rfl
      exact absurd heq (hnoPct j hj)
  simp [hc37, hb37, result_bind_ok, result_pure]

/-- Universal percent-encoding round-trip: for every arbitrary byte string `s`,
    `hive_decode` is a left-inverse of `hiveEncode` (`hive_decode (hiveEncode s) = s`). -/
theorem hive_decode_roundtrip (s : OdinString)
    (hmax : (3 * s.size : Int) + 2 ≤ i64MaxInt)
    (fuel : Nat) (hfuel : (hiveEncode s).size + 1 ≤ fuel) :
    hive_decode fuel (hiveEncode s) = Result.ok s := by
  have henc_le : (hiveEncode s).size ≤ 3 * s.size := by
    unfold hiveEncode
    simpa using hiveEncodeList_length_le s.toList
  have hmax_enc : ((hiveEncode s).size : Int) + 2 ≤ i64MaxInt := by omega
  rw [hive_decode_exact (hiveEncode s) hmax_enc fuel hfuel]
  unfold expectedHiveDecode hiveEncode
  simp only [expectedHiveDecodeList_hiveEncodeList, Array.toArray_toList]

/-- Malformed/truncated escape & valid hex escape golden suite:
    `%ZZ`, `%A`, `%`, and `%0x` are preserved verbatim, while `%2f`, `%2F`, and `%aB`
    decode to `'/'` and `0xAB`. -/
theorem hive_decode_malformed_and_valid_escapes :
    hive_decode 16 strPctZZ = Result.ok strPctZZ ∧
    hive_decode 16 strPctA  = Result.ok strPctA ∧
    hive_decode 16 strPct   = Result.ok strPct ∧
    hive_decode 16 strPct0x = Result.ok strPct0x ∧
    hive_decode 16 strPct2f = Result.ok strSlash ∧
    hive_decode 16 strPct2F = Result.ok strSlash ∧
    hive_decode 16 strPctAB = Result.ok strByteAB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Fixed Stage 21 bug (`hive.odin:17-34`): `hive_decode` now follows standard RFC 3986
    percent-decoding, preserving literal `'+'` verbatim (`"A+" -> "A+"`, `"+42" -> "+42"`),
    decoding `"%2B"` idempotently to `"+"`, and decoding `"%20"` to `" "`. -/
theorem hive_decode_preserves_plus_fixed :
    hive_decode 16 strAPlus = Result.ok strAPlus ∧
    hive_decode 16 strPlus42 = Result.ok strPlus42 ∧
    hive_decode 16 strPct2B = Result.ok strPlus ∧
    hive_decode 16 strPlus = Result.ok strPlus ∧
    hive_decode 16 strPct20 = Result.ok strSpace ∧
    hive_decode 16 strPct2520 = Result.ok strPct20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Audited Theorems: `hive_value_type` -/

private theorem odinStrconvParseInt_base10_ok (v : OdinString) :
    ∃ p : I64 × Bool, odinStrconvParseInt v (10 : I64) = Result.ok p := by
  unfold odinStrconvParseInt
  have h10 : ((10 : I64).toInt < 1 || (10 : I64).toInt > 16) = false := by decide
  simp only [h10, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem hive_digits_loop_exact (v : OdinString) (hmax : (v.size : Int) ≤ i64MaxInt)
    (stVal : I64) :
    ∀ (rem idx : Nat),
      idx + rem = v.size →
      rangeLoopNat (idx : Int) rem stVal
        (fun (i : I64) (__bst : I64) => do
          let mut start : I64 := __bst
          if (← (if ((← sliceGet v i) < (48 : U8)) then pure true
                 else (do pure (decide ((← sliceGet v i) > (57 : U8)))))) then do
            return (LoopStep.ret Hive_Type.TEXT : LoopStep I64 Hive_Type)
          return (LoopStep.cont start : LoopStep I64 Hive_Type)) =
      if (v.extract idx v.size).all isAsciiDigit then
        Result.ok (LoopOut.done stVal)
      else
        Result.ok (LoopOut.ret Hive_Type.TEXT) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum
    have hge : idx = v.size := by omega
    subst hge
    unfold rangeLoopNat
    simp
  | succ k ih =>
    intro idx hsum
    have hlt : idx < v.size := by omega
    unfold rangeLoopNat
    have hget : sliceGet v (Int64.ofInt (idx : Int)) = Result.ok (v[idx]'hlt) :=
      sliceGet_of_nat hlt hmax
    have hbody :
        (do
          let mut start : I64 := stVal
          if (← (if ((← sliceGet v (Int64.ofInt (idx : Int))) < (48 : U8)) then pure true
                 else (do pure (decide ((← sliceGet v (Int64.ofInt (idx : Int))) > (57 : U8)))))) then do
            return (LoopStep.ret Hive_Type.TEXT : LoopStep I64 Hive_Type)
          return (LoopStep.cont start : LoopStep I64 Hive_Type)) =
        Result.ok (if isAsciiDigit (v[idx]'hlt) then LoopStep.cont stVal else LoopStep.ret Hive_Type.TEXT) := by
      simp only [hget, result_bind_ok, result_pure]
      by_cases h1 : v[idx]'hlt < (48 : U8)
      · simp [h1, isAsciiDigit, result_bind_ok]
      · by_cases h2 : v[idx]'hlt > (57 : U8)
        · simp [h1, h2, isAsciiDigit, result_bind_ok]
        · simp [h1, h2, isAsciiDigit, result_bind_ok]
    rw [hbody, result_bind_ok]
    have hall_step : (v.extract idx v.size).all isAsciiDigit =
        (isAsciiDigit (v[idx]'hlt) && (v.extract (idx + 1) v.size).all isAsciiDigit) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Array.all_eq_true, Bool.and_eq_true]
      constructor
      · intro hall
        refine ⟨?_, ?_⟩
        · have h0 := hall 0 (by simp [Array.size_extract]; omega)
          rw [Array.getElem_extract] at h0; simpa using h0
        · intro j hj
          have hj' : j + 1 < (v.extract idx v.size).size := by simp [Array.size_extract] at hj ⊢; omega
          have h1 := hall (j + 1) hj'
          rw [Array.getElem_extract] at h1 ⊢
          have heq : idx + (j + 1) = idx + 1 + j := by omega
          simpa [heq] using h1
      · rintro ⟨hd0, hrest⟩ j hj
        rw [Array.getElem_extract]
        cases j with
        | zero => simpa using hd0
        | succ j' =>
          have hj' : j' < (v.extract (idx + 1) v.size).size := by simp [Array.size_extract] at hj ⊢; omega
          have h1 := hrest j' hj'
          rw [Array.getElem_extract] at h1
          have heq : idx + (j' + 1) = idx + 1 + j' := by omega
          simpa [heq] using h1
    rw [hall_step]
    cases hd : isAsciiDigit (v[idx]'hlt)
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      have hinc : (idx : Int) + 1 = ((idx + 1 : Nat) : Int) := by omega
      rw [hinc]
      exact ih (idx + 1) (by omega)

/-- Exact specification of patched `hive.odin:hive_value_type`: universally UB-free for
    all strings with `v.size ≤ i64MaxInt`, returning `.INT` iff `v` has strict canonical
    decimal shape (`-?[0-9]+`) AND fits in base-10 `i64`. -/
theorem hive_value_type_exact (v : OdinString) (hmax : (v.size : Int) ≤ i64MaxInt) :
    hive_value_type v = Result.ok (expectedHiveValueType v) := by
  unfold hive_value_type expectedHiveValueType isCanonicalDecimalStr
  rw [sliceLen_of_size_le hmax]
  simp only [result_bind_ok]
  have hgt0_iff : (Int64.ofInt (v.size : Int) > (0 : I64)) ↔ 0 < v.size := by
    change ((0 : I64) < Int64.ofInt (v.size : Int)) ↔ 0 < v.size
    rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax]
    have h0i : (0 : I64).toInt = 0 := by decide
    omega
  by_cases h0 : v.size = 0
  · have hngt : ¬ (Int64.ofInt (v.size : Int) > (0 : I64)) := by
      intro h; have := hgt0_iff.mp h; omega
    have hge0 : (0 : I64) ≥ Int64.ofInt (v.size : Int) := by rw [h0]; decide
    simp [h0, hngt, hge0, result_pure, result_bind_ok]
  · have hv0 : 0 < v.size := by omega
    have hgt0 : Int64.ofInt (v.size : Int) > (0 : I64) := hgt0_iff.mpr hv0
    have hget0 : sliceGet v (0 : I64) = Result.ok (v[0]'hv0) := by
      have hz : (0 : I64) = Int64.ofInt ((0 : Nat) : Int) := rfl
      rw [hz]; exact sliceGet_of_nat hv0 hmax
    simp only [h0, ↓reduceDIte, hgt0, ↓reduceIte, hget0, result_bind_ok]
    rw [result_pure, result_bind_ok]
    by_cases hminus : v[0]'hv0 == (45 : U8)
    · simp only [hminus, ↓reduceIte]
      by_cases h1 : v.size = 1
      · have hge1 : (1 : I64) ≥ Int64.ofInt (v.size : Int) := by rw [h1]; decide
        have hnotlt : decide (1 < v.size) = false := by rw [h1]; decide
        simp [hge1, hnotlt, result_pure]
      · have hlt1 : 1 < v.size := by omega
        have hnge1 : ¬ ((1 : I64) ≥ Int64.ofInt (v.size : Int)) := by
          change ¬ (Int64.ofInt (v.size : Int) ≤ (1 : I64))
          rw [Int64.le_iff_toInt_le, int64_toInt_ofInt_nat hmax]
          have h1i : (1 : I64).toInt = 1 := by decide
          omega
        simp only [hnge1, ↓reduceIte, hlt1, decide_true, Bool.true_and]
        unfold rangeLoop
        have h1ti : (1 : I64).toInt = (1 : Int) := by decide
        have hszti : (Int64.ofInt (v.size : Int)).toInt = (v.size : Int) := int64_toInt_ofInt_nat hmax
        have hlt_int : (1 : Int) < (v.size : Int) := by omega
        have htoNat : ((v.size : Int) - 1).toNat = v.size - 1 := by omega
        simp only [h1ti, hszti, hlt_int, ↓reduceIte, htoNat]
        have hloop := hive_digits_loop_exact v hmax (1 : I64) (v.size - 1) 1 (by omega)
        simp only [Int.ofNat_one] at hloop
        change (do
          match ← rangeLoopNat 1 (v.size - 1) (1 : I64) _ with
          | .ret r => pure r
          | .done _ => do
            let __tup ← odinStrconvParseInt v (10 : I64)
            pure (if __tup.2 then Hive_Type.INT else Hive_Type.TEXT)) = _
        rw [hloop]
        cases hall : (v.extract 1 v.size).all isAsciiDigit
        · simp [result_bind_ok, result_pure]
        · simp only [↓reduceIte, result_bind_ok]
          obtain ⟨⟨val, ok⟩, hp⟩ := odinStrconvParseInt_base10_ok v
          rw [hp]
          cases ok <;> rfl
    · have hnge0 : ¬ ((0 : I64) ≥ Int64.ofInt (v.size : Int)) := by
        change ¬ (Int64.ofInt (v.size : Int) ≤ (0 : I64))
        rw [Int64.le_iff_toInt_le, int64_toInt_ofInt_nat hmax]
        have h0i : (0 : I64).toInt = 0 := by decide
        omega
      simp only [hminus, Bool.false_eq_true, ↓reduceIte, hnge0, hv0, decide_true, Bool.true_and]
      unfold rangeLoop
      have h0ti : (0 : I64).toInt = (0 : Int) := by decide
      have hszti : (Int64.ofInt (v.size : Int)).toInt = (v.size : Int) := int64_toInt_ofInt_nat hmax
      have hlt_int : (0 : Int) < (v.size : Int) := by omega
      have htoNat : ((v.size : Int) - 0).toNat = v.size := by omega
      simp only [h0ti, hszti, hlt_int, ↓reduceIte, htoNat]
      have hloop := hive_digits_loop_exact v hmax (0 : I64) v.size 0 (by omega)
      simp only [Int.ofNat_zero] at hloop
      change (do
        match ← rangeLoopNat 0 v.size (0 : I64) _ with
        | .ret r => pure r
        | .done _ => do
          let __tup ← odinStrconvParseInt v (10 : I64)
          pure (if __tup.2 then Hive_Type.INT else Hive_Type.TEXT)) = _
      rw [hloop]
      cases hall : (v.extract 0 v.size).all isAsciiDigit
      · simp [result_bind_ok, result_pure]
      · simp only [↓reduceIte, result_bind_ok]
        obtain ⟨⟨val, ok⟩, hp⟩ := odinStrconvParseInt_base10_ok v
        rw [hp]
        cases ok <;> rfl

/-- Universal fix theorem for patched `hive.odin:hive_value_type`: ANY string containing
    `'_'` (ASCII 95) is guaranteed to classify as `Hive_Type.TEXT` (never `.INT`). -/
theorem hive_value_type_rejects_underscores (v : OdinString)
    (hmax : (v.size : Int) ≤ i64MaxInt)
    (hunder : ∃ (j : Nat) (hj : j < v.size), v[j]'hj = (95 : U8)) :
    hive_value_type v = Result.ok Hive_Type.TEXT := by
  rw [hive_value_type_exact v hmax]
  unfold expectedHiveValueType isCanonicalDecimalStr
  obtain ⟨j, hj, hvj⟩ := hunder
  have hne0 : v.size ≠ 0 := by omega
  simp only [hne0, ↓reduceDIte]
  have h95_not_dig : isAsciiDigit (95 : U8) = false := by decide
  by_cases hminus : v[0]'(by omega) == (45 : U8)
  · simp only [hminus, ↓reduceIte]
    by_cases hlt1 : 1 < v.size
    · have hj_ne0 : j ≠ 0 := by
        intro h0; subst h0
        have h45 : v[0]'(by omega) = (45 : U8) := beq_iff_eq.mp hminus
        rw [hvj] at h45; cases h45
      have hall_f : (v.extract 1 v.size).all isAsciiDigit = false := by
        rw [Bool.eq_false_iff]
        intro hall
        have hmem := (Array.all_eq_true.mp hall) (j - 1) (by simp [Array.size_extract]; omega)
        rw [Array.getElem_extract] at hmem
        have heq : 1 + (j - 1) = j := by omega
        simp only [heq, hvj, h95_not_dig] at hmem
        cases hmem
      simp only [hall_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [hlt1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [hminus, Bool.false_eq_true, ↓reduceIte]
    have hall_f : (v.extract 0 v.size).all isAsciiDigit = false := by
      rw [Bool.eq_false_iff]
      intro hall
      have hmem := (Array.all_eq_true.mp hall) j (by simp; omega)
      rw [Array.getElem_extract] at hmem
      simp only [Nat.zero_add, hvj, h95_not_dig] at hmem
      cases hmem
    simp only [hall_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Boundary & regression suite for patched `hive_value_type`:
    canonical decimal `i64` values (`"0"`, `"42"`, `"-42"`, `i64.max`, `i64.min`) classify as `.INT`,
    while empty, `i64.max + 1`, floats (`"3.14"`), whitespace (`" 42"`), signs (`"+"`, `"-"`, `"+42"`),
    and underscore labels (`"2024_01"`, `"1_000"`, `"_0"`, `"__"`) all classify as `.TEXT`. -/
theorem hive_value_type_boundaries :
    hive_value_type (#[] : OdinString) = Result.ok Hive_Type.TEXT ∧
    hive_value_type strZero     = Result.ok Hive_Type.INT ∧
    hive_value_type str42       = Result.ok Hive_Type.INT ∧
    hive_value_type strNeg42    = Result.ok Hive_Type.INT ∧
    hive_value_type strPlus42   = Result.ok Hive_Type.TEXT ∧
    hive_value_type strI64Max   = Result.ok Hive_Type.INT ∧
    hive_value_type strI64Min   = Result.ok Hive_Type.INT ∧
    hive_value_type strI64Over  = Result.ok Hive_Type.TEXT ∧
    hive_value_type strPi       = Result.ok Hive_Type.TEXT ∧
    hive_value_type strSpace42  = Result.ok Hive_Type.TEXT ∧
    hive_value_type strPlus     = Result.ok Hive_Type.TEXT ∧
    hive_value_type strMinus    = Result.ok Hive_Type.TEXT ∧
    hive_value_type str2024_01  = Result.ok Hive_Type.TEXT ∧
    hive_value_type str1_000    = Result.ok Hive_Type.TEXT ∧
    hive_value_type strUnder0   = Result.ok Hive_Type.TEXT ∧
    hive_value_type strUnder2   = Result.ok Hive_Type.TEXT := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Audited Theorems: `hive_merge_type` -/

/-- Exact specification of `hive.odin:hive_merge_type` on all `Hive_Type` pairs. -/
theorem hive_merge_type_exact (a b : Hive_Type) :
    hive_merge_type a b = Result.ok (expectedHiveMergeType a b) := by
  cases a <;> cases b <;> rfl

/-- Complete bounded join-semilattice laws for `hive_merge_type`:
    commutativity, associativity, idempotence, bottom identity (`.INT`),
    top absorber (`.TEXT`), and exact least-upper-bound characterization w.r.t. `hiveTypeLe`. -/
theorem hive_merge_type_semilattice :
    (∀ a b : Hive_Type, hive_merge_type a b = hive_merge_type b a) ∧
    (∀ a b c : Hive_Type,
      (do let ab ← hive_merge_type a b; hive_merge_type ab c) =
      (do let bc ← hive_merge_type b c; hive_merge_type a bc)) ∧
    (∀ a : Hive_Type, hive_merge_type a a = Result.ok a) ∧
    (∀ a : Hive_Type, hive_merge_type Hive_Type.INT a = Result.ok a ∧
                      hive_merge_type a Hive_Type.INT = Result.ok a) ∧
    (∀ a : Hive_Type, hive_merge_type Hive_Type.TEXT a = Result.ok Hive_Type.TEXT ∧
                      hive_merge_type a Hive_Type.TEXT = Result.ok Hive_Type.TEXT) ∧
    (∀ a b c : Hive_Type,
      hive_merge_type a b = Result.ok c ↔
        (hiveTypeLe a c = true ∧ hiveTypeLe b c = true ∧
         ∀ u : Hive_Type, hiveTypeLe a u = true → hiveTypeLe b u = true → hiveTypeLe c u = true)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; cases a <;> cases b <;> rfl
  · intro a b c; cases a <;> cases b <;> cases c <;> rfl
  · intro a; cases a <;> rfl
  · intro a; cases a <;> exact ⟨rfl, rfl⟩
  · intro a; cases a <;> exact ⟨rfl, rfl⟩
  · intro a b c
    cases a <;> cases b <;> cases c
    · constructor
      · intro _; exact ⟨rfl, rfl, fun u hu _ => hu⟩
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro ⟨_, _, hmin⟩
        have := hmin Hive_Type.INT rfl rfl
        cases this
    · constructor
      · intro h; cases h
      · intro ⟨_, h2, _⟩; cases h2
    · constructor
      · intro _; exact ⟨rfl, rfl, fun u _ hu => hu⟩
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro ⟨h1, _, _⟩; cases h1
    · constructor
      · intro _; exact ⟨rfl, rfl, fun u hu _ => hu⟩
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro ⟨h1, _, _⟩; cases h1
    · constructor
      · intro _; exact ⟨rfl, rfl, fun u hu _ => hu⟩
      · intro _; rfl

end TinyQueryVerified.Stage21HiveProof
