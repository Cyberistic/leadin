import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage23MysqlCaptured
import TinyQueryVerified.Stage23MysqlSpec

namespace TinyQueryVerified.Stage23MysqlProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage23MysqlCaptured
open TinyQueryVerified.Stage23MysqlSpec

/-! ## Shared `Int64` / ASCII / Array helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) := by
  exact Int64.toBitVec_inj.mp (by simp [Int64.toBitVec_ofInt, BitVec.ofInt_natCast])

private theorem int64_toInt_ofNat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofNat n).toInt = (n : Int) := by
  rw [int64_ofNat_eq_ofInt]
  exact int64_toInt_ofInt_nat hmax

private theorem int64_sub_nat {a b : Nat} (hle : b ≤ a) (hmax : (a : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) - Int64.ofInt (b : Int)).toInt = ((a - b : Nat) : Int) := by
  rw [Int64.toInt_sub, int64_toInt_ofInt_nat hmax, int64_toInt_ofInt_nat (by omega)]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem sliceLen_ok {α : Type} (s : Array α) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]

private theorem sliceSub_ok_toInt {α : Type} (s : Array α) (lo hi : Int64)
    (loN hiN : Nat)
    (hlo : lo.toInt = (loN : Int)) (hhi : hi.toInt = (hiN : Int))
    (hle : loN ≤ hiN) (hsz : hiN ≤ s.size) :
    sliceSub s lo hi = .ok (s.extract loN hiN) := by
  unfold sliceSub
  rw [hlo, hhi]
  have h1 : ¬ ((loN : Int) < 0) := by omega
  have h2 : ¬ ((loN : Int) > (hiN : Int)) := by omega
  have h3 : ¬ (hiN > s.size) := by omega
  simp only [h1, h2, Int.toNat_natCast, h3, ↓reduceIte]

private theorem int64_ge_iff (a b : Int64) : (a ≥ b) ↔ b.toInt ≤ a.toInt := by
  change b ≤ a ↔ b.toInt ≤ a.toInt
  exact Int64.le_iff_toInt_le

private theorem isAscii_const {s : OdinString}
    (h : s.toList.all (fun b => decide (b < (128 : U8))) = true) :
    isAsciiStr s := by
  intro j hj
  have hmem : s[j]'hj ∈ s.toList := List.mem_iff_getElem.mpr ⟨j, by simpa using hj, rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp h _ hmem)

private theorem isAscii_extract {s : OdinString} (h : isAsciiStr s) (lo hi : Nat) :
    isAsciiStr (s.extract lo hi) := by
  intro j hj
  rw [Array.getElem_extract]
  exact h (lo + j) (by simp only [Array.size_extract] at hj; omega)

private theorem isAscii_trimSpace {s : OdinString} (h : isAsciiStr s) :
    isAsciiStr (odinStringTrimSpace s) := by
  unfold odinStringTrimSpace
  exact isAscii_extract h _ _

private theorem trimSpace_size_le (s : OdinString) :
    (odinStringTrimSpace s).size ≤ s.size := by
  unfold odinStringTrimSpace
  rw [Array.size_extract]
  omega

private theorem isAscii_any_ge128_false {s : OdinString} (h : isAsciiStr s) :
    s.any (fun b => b >= (128 : U8)) = false := by
  cases ha : s.any (fun b => b >= (128 : U8))
  · rfl
  · rw [Array.any_iff_exists] at ha
    obtain ⟨j, hj, _, _, hge⟩ := ha
    have hlt : (s[j]'hj).toNat < 128 := UInt8.lt_iff_toNat_lt.mp (h j hj)
    have hge' : 128 ≤ (s[j]'hj).toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hge)
    omega

private theorem odinStringToLower_ascii {s : OdinString} (hs : isAsciiStr s) :
    odinStringToLower s = .ok (asciiToLowerStr s) := by
  unfold odinStringToLower asciiToLowerStr
  simp only [isAscii_any_ge128_false hs, Bool.false_eq_true, ↓reduceIte]

/-! ## `strings_has_suffix` exact verification -/

/-- Theorem 1: `core:strings.has_suffix` (captured with `#no_bounds_check` verified) matches
`hasSuffixSpec` on all `i64MaxInt`-bounded strings. -/
theorem strings_has_suffix_exact (s suffix : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) (hsuf : (suffix.size : Int) ≤ i64MaxInt) :
    strings_has_suffix s suffix = .ok (hasSuffixSpec s suffix) := by
  unfold strings_has_suffix hasSuffixSpec
  dsimp only
  rw [sliceLen_ok s hs, result_bind_ok, sliceLen_ok suffix hsuf, result_bind_ok]
  have hge_iff : (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) ↔ s.size ≥ suffix.size := by
    rw [int64_ge_iff, int64_toInt_ofInt_nat hs, int64_toInt_ofInt_nat hsuf]
    omega
  by_cases hle : s.size ≥ suffix.size
  · have hge : Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int) := hge_iff.mpr hle
    simp only [hge, hle, ↓reduceIte, result_bind_ok]
    have hsub := sliceSub_ok_toInt s (Int64.ofInt (s.size : Int) - Int64.ofInt (suffix.size : Int))
      (Int64.ofInt (s.size : Int)) (s.size - suffix.size) s.size
      (int64_sub_nat hle hs) (int64_toInt_ofInt_nat hs) (by omega) (Nat.le_refl _)
    rw [hsub, result_bind_ok, result_pure_eq]
  · have hnge : ¬ (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) := fun h => hle (hge_iff.mp h)
    simp only [hnge, hle, ↓reduceIte, result_pure_eq]

/-! ## `odinStringIndex` for 1-byte `'('` pattern -/

private theorem matchAt_lparen (s : Array UInt8) (i : Nat) (hi : i < s.size) :
    odinStringMatchAt s #[(40 : U8)] i 1 = (s[i]'hi == (40 : U8)) := by
  unfold odinStringMatchAt
  have h2 : 0 < (#[(40 : U8)] : Array UInt8).size := by decide
  simp only [Nat.add_zero, hi, h2, ↓reduceDIte]
  have hq : (#[(40 : U8)] : Array UInt8)[0]'h2 = (40 : U8) := rfl
  rw [hq]
  cases h : (s[i]'hi == (40 : U8)) <;> simp [odinStringMatchAt]

private theorem indexAux_lparen_eq (s : OdinString) (i rem : Nat)
    (hrem : s.size - i = rem) :
    odinStringIndexAux s #[(40 : U8)] i rem =
      match firstByteIndexAux s (40 : U8) i rem with
      | some idx => Int64.ofNat idx
      | none => (-1 : Int64) := by
  induction rem generalizing i with
  | zero =>
    rfl
  | succ rem ih =>
    unfold odinStringIndexAux firstByteIndexAux
    have hi : i < s.size := by omega
    have hsz1 : (#[(40 : U8)] : OdinString).size = 1 := rfl
    have hle : i + 1 ≤ s.size := by omega
    rw [hsz1]
    simp only [hle, hi, ↓reduceIte, ↓reduceDIte, matchAt_lparen s i hi]
    cases h : (s[i]'hi == (40 : U8))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)
    · simp only [↓reduceIte]

private theorem firstByteIndexAux_lt (s : OdinString) (c : U8) (i rem idx : Nat)
    (h : firstByteIndexAux s c i rem = some idx) :
    idx < s.size := by
  induction rem generalizing i with
  | zero => simp [firstByteIndexAux] at h
  | succ rem ih =>
    unfold firstByteIndexAux at h
    split at h
    · rename_i hi
      split at h
      · cases h; exact hi
      · exact ih (i + 1) h
    · simp at h

private theorem firstByteIndexAux_none_no_byte (s : OdinString) (c : U8) (i rem : Nat)
    (hrem : s.size - i ≤ rem) (h : firstByteIndexAux s c i rem = none) :
    ∀ j (hj : j < s.size), i ≤ j → s[j]'hj ≠ c := by
  induction rem generalizing i with
  | zero =>
    intro j hj hij; omega
  | succ rem ih =>
    unfold firstByteIndexAux at h
    split at h
    · rename_i hi
      split at h
      · cases h
      · rename_i hne
        intro j hj hij
        by_cases hje : j = i
        · subst hje
          intro heq
          exact hne (beq_iff_eq.mpr heq)
        · exact ih (i + 1) (by omega) h j hj (by omega)
    · intro j hj hij; omega

private theorem firstByteIndexAux_some_before (s : OdinString) (c : U8) (i rem idx : Nat)
    (h : firstByteIndexAux s c i rem = some idx) :
    ∀ j (hj : j < s.size), i ≤ j → j < idx → s[j]'hj ≠ c := by
  induction rem generalizing i with
  | zero => simp [firstByteIndexAux] at h
  | succ rem ih =>
    unfold firstByteIndexAux at h
    split at h
    · rename_i hi
      split at h
      · cases h
        intro j _ hij hjlt; omega
      · rename_i hne
        intro j hj hij hjlt
        by_cases hje : j = i
        · subst hje
          intro heq
          exact hne (beq_iff_eq.mpr heq)
        · exact ih (i + 1) h j hj (by omega) hjlt
    · simp at h

private theorem odinStringIndex_lparen_eq (s : OdinString) (hs : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndex s #[(40 : U8)] = .ok (match firstByteIndex s (40 : U8) with
      | some idx => Int64.ofNat idx
      | none => (-1 : Int64)) := by
  unfold odinStringIndex firstByteIndex
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  have hsz1 : (#[(40 : U8)] : OdinString).size = 1 := rfl
  have hne0 : ((#[(40 : U8)] : OdinString).size == 0) = false := by decide
  simp only [hgt, hne0, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : s.size = 0
  · simp only [h0, hsz1, show (1 : Nat) > 0 by omega, ↓reduceIte, firstByteIndexAux]
  · have hnlt : ¬ ((#[(40 : U8)] : OdinString).size > s.size) := by rw [hsz1]; omega
    have hrem : s.size - (#[(40 : U8)] : OdinString).size + 1 = s.size := by rw [hsz1]; omega
    simp only [hnlt, ↓reduceIte]
    rw [hrem, indexAux_lparen_eq s 0 s.size (by omega)]

/-! ## `base_type` exact verification & structural invariants -/

private theorem no_upper_extract {s : OdinString}
    (h : ∀ j (hj : j < s.size), ¬ ((65 : U8) ≤ s[j]'hj ∧ s[j]'hj ≤ (90 : U8))) (lo hi : Nat) :
    ∀ j (hj : j < (s.extract lo hi).size),
      ¬ ((65 : U8) ≤ (s.extract lo hi)[j]'hj ∧ (s.extract lo hi)[j]'hj ≤ (90 : U8)) := by
  intro j hj
  rw [Array.getElem_extract]
  exact h (lo + j) (by simp only [Array.size_extract] at hj; omega)

private theorem no_upper_trimSpace {s : OdinString}
    (h : ∀ j (hj : j < s.size), ¬ ((65 : U8) ≤ s[j]'hj ∧ s[j]'hj ≤ (90 : U8))) :
    ∀ j (hj : j < (odinStringTrimSpace s).size),
      ¬ ((65 : U8) ≤ (odinStringTrimSpace s)[j]'hj ∧ (odinStringTrimSpace s)[j]'hj ≤ (90 : U8)) := by
  unfold odinStringTrimSpace
  exact no_upper_extract h _ _

private theorem no_byte_extract {s : OdinString} {c : U8}
    (h : ∀ j (hj : j < s.size), s[j]'hj ≠ c) (lo hi : Nat) :
    ∀ j (hj : j < (s.extract lo hi).size), (s.extract lo hi)[j]'hj ≠ c := by
  intro j hj
  rw [Array.getElem_extract]
  exact h (lo + j) (by simp only [Array.size_extract] at hj; omega)

private theorem no_byte_trimSpace {s : OdinString} {c : U8}
    (h : ∀ j (hj : j < s.size), s[j]'hj ≠ c) :
    ∀ j (hj : j < (odinStringTrimSpace s).size), (odinStringTrimSpace s)[j]'hj ≠ c := by
  unfold odinStringTrimSpace
  exact no_byte_extract h _ _

private theorem odinAsciiToLower_no_upper (b : U8) :
    ¬ ((65 : U8) ≤ odinAsciiToLower b ∧ odinAsciiToLower b ≤ (90 : U8)) := by
  revert b
  decide

private theorem hasSuffixOr_exact (b suf1 suf2 : OdinString)
    (hb : (b.size : Int) ≤ i64MaxInt)
    (hs1 : (suf1.size : Int) ≤ i64MaxInt) (hs2 : (suf2.size : Int) ≤ i64MaxInt) :
    (do
      if (← strings_has_suffix b suf1) then pure true
      else do pure (← strings_has_suffix b suf2)) =
    .ok (hasSuffixSpec b suf1 || hasSuffixSpec b suf2) := by
  rw [strings_has_suffix_exact b suf1 hb hs1, result_bind_ok]
  cases hasSuffixSpec b suf1 with
  | true => simp only [↓reduceIte, Bool.true_or, result_pure_eq]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    rw [strings_has_suffix_exact b suf2 hb hs2]

private theorem hasSuffixOr_ge {b suf1 suf2 : OdinString} {k : Nat}
    (hs1 : suf1.size = k) (hs2 : suf2.size = k)
    (h : (hasSuffixSpec b suf1 || hasSuffixSpec b suf2) = true) :
    k ≤ b.size := by
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · unfold hasSuffixSpec at h1; rw [hs1] at h1
    by_cases hge : b.size ≥ k
    · omega
    · simp only [hge, ↓reduceIte] at h1; cases h1
  · unfold hasSuffixSpec at h2; rw [hs2] at h2
    by_cases hge : b.size ≥ k
    · omega
    · simp only [hge, ↓reduceIte] at h2; cases h2

private theorem trimRightAux_size_le (s cutset : OdinString) (n : Nat) (hn : n ≤ s.size) :
    (odinStringTrimRightAux s cutset n).size ≤ s.size := by
  induction n with
  | zero => simp [odinStringTrimRightAux]
  | succ k ih =>
    unfold odinStringTrimRightAux
    have hk : k < s.size := by omega
    simp only [hk, ↓reduceDIte]
    split
    · exact ih (by omega)
    · rw [Array.size_extract]; omega

/-- Theorem 2: `mysql.odin:base_type` (patched) matches `baseTypeSpec` on all ASCII inputs,
shrinks length (`|out| ≤ |t|`), produces no uppercase ASCII bytes, and produces no `'('` byte. -/
theorem base_type_exact_and_invariants (t : OdinString)
    (hascii : isAsciiStr t) (hmax : (t.size : Int) ≤ i64MaxInt) :
    base_type t = .ok (baseTypeSpec t) ∧
    (baseTypeSpec t).size ≤ t.size ∧
    (∀ j (hj : j < (baseTypeSpec t).size),
      ¬ ((65 : U8) ≤ (baseTypeSpec t)[j]'hj ∧ (baseTypeSpec t)[j]'hj ≤ (90 : U8))) ∧
    (∀ j (hj : j < (baseTypeSpec t).size), (baseTypeSpec t)[j]'hj ≠ (40 : U8)) := by
  have htrim_a : isAsciiStr (odinStringTrimSpace t) := isAscii_trimSpace hascii
  have hlow := odinStringToLower_ascii htrim_a
  have hb0_sz : (asciiToLowerStr (odinStringTrimSpace t)).size ≤ t.size := by
    have h1 : (asciiToLowerStr (odinStringTrimSpace t)).size = (odinStringTrimSpace t).size := Array.size_map
    have h2 := trimSpace_size_le t
    omega
  have hb0_noupper : ∀ j (hj : j < (asciiToLowerStr (odinStringTrimSpace t)).size),
      ¬ ((65 : U8) ≤ (asciiToLowerStr (odinStringTrimSpace t))[j]'hj ∧
         (asciiToLowerStr (odinStringTrimSpace t))[j]'hj ≤ (90 : U8)) := by
    intro j hj
    unfold asciiToLowerStr at hj ⊢
    rw [Array.getElem_map]
    exact odinAsciiToLower_no_upper _
  have hmain : base_type t = .ok (baseTypeSpec t) := by
    unfold base_type baseTypeSpec
    rw [hlow, result_bind_ok]
    generalize hb0_def : asciiToLowerStr (odinStringTrimSpace t) = b0 at hb0_sz ⊢
    have hb0_max : (b0.size : Int) ≤ i64MaxInt := by omega
    dsimp only
    rw [odinStringIndex_lparen_eq b0 hb0_max, result_bind_ok]
    have htail : ∀ (b1 : OdinString), b1.size ≤ t.size →
        (do
          let mut b : OdinString := odinStringTrimSpace b1
          if (← (if (← strings_has_suffix b sSpaceZerofill) then pure true else (do pure (← strings_has_suffix b sTabZerofill)))) then do
            let __asgn_6 : OdinString := odinStringTrimSpace (← sliceSub b (0 : I64) ((← sliceLen b) - (9 : I64)))
            b := __asgn_6
          if (← (if (← strings_has_suffix b sSpaceUnsigned) then pure true else (do pure (← strings_has_suffix b sTabUnsigned)))) then do
            let __asgn_7 : OdinString := odinStringTrimSpace (← sliceSub b (0 : I64) ((← sliceLen b) - (9 : I64)))
            b := __asgn_7
          else do
            if (← (if (← strings_has_suffix b sSpaceSigned) then pure true else (do pure (← strings_has_suffix b sTabSigned)))) then do
              let __asgn_8 : OdinString := odinStringTrimSpace (← sliceSub b (0 : I64) ((← sliceLen b) - (7 : I64)))
              b := __asgn_8
          if (b == sDoublePrecision) then do
            let __asgn_9 : OdinString := (← sliceSub b (0 : I64) (6 : I64))
            b := __asgn_9
          return b) =
        .ok (let b2 := odinStringTrimSpace b1
             let b3 := if hasSuffixSpec b2 sSpaceZerofill || hasSuffixSpec b2 sTabZerofill then odinStringTrimSpace (b2.extract 0 (b2.size - 9)) else b2
             let b4 :=
               if hasSuffixSpec b3 sSpaceUnsigned || hasSuffixSpec b3 sTabUnsigned then odinStringTrimSpace (b3.extract 0 (b3.size - 9))
               else if hasSuffixSpec b3 sSpaceSigned || hasSuffixSpec b3 sTabSigned then odinStringTrimSpace (b3.extract 0 (b3.size - 7))
               else b3
             if b4 == sDoublePrecision then b4.extract 0 6 else b4) := by
      intro b1 hb1_sz
      have hsz9_1 : (sSpaceZerofill.size : Int) ≤ i64MaxInt := by unfold sSpaceZerofill i64MaxInt; decide
      have hsz9_2 : (sTabZerofill.size : Int) ≤ i64MaxInt := by unfold sTabZerofill i64MaxInt; decide
      have hsz9_3 : (sSpaceUnsigned.size : Int) ≤ i64MaxInt := by unfold sSpaceUnsigned i64MaxInt; decide
      have hsz9_4 : (sTabUnsigned.size : Int) ≤ i64MaxInt := by unfold sTabUnsigned i64MaxInt; decide
      have hsz7_1 : (sSpaceSigned.size : Int) ≤ i64MaxInt := by unfold sSpaceSigned i64MaxInt; decide
      have hsz7_2 : (sTabSigned.size : Int) ≤ i64MaxInt := by unfold sTabSigned i64MaxInt; decide
      have h9 : (9 : I64) = Int64.ofInt (9 : Int) := rfl
      have h7 : (7 : I64) = Int64.ofInt (7 : Int) := rfl
      have h6 : (6 : I64) = Int64.ofInt (6 : Int) := rfl
      have hdp_step : ∀ b4 : OdinString,
          (do
            let mut b : OdinString := b4
            if (b == sDoublePrecision) then do
              let __asgn_9 : OdinString := (← sliceSub b (0 : I64) (6 : I64))
              b := __asgn_9
            return b) =
          .ok (if b4 == sDoublePrecision then b4.extract 0 6 else b4) := by
        intro b4
        dsimp only
        cases hdp : (b4 == sDoublePrecision) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq]
        | true =>
          simp only [↓reduceIte]
          have heq : b4 = sDoublePrecision := beq_iff_eq.mp hdp
          subst heq
          have hsub := sliceSub_ok_toInt sDoublePrecision (0 : I64) (6 : I64) 0 6 rfl (by rw [h6]; decide) (by omega) (by decide)
          rw [hsub, result_bind_ok, result_pure_eq]
      have hb4_step : ∀ b3 : OdinString, b3.size ≤ t.size →
          (do
            let mut b : OdinString := b3
            if (← (if (← strings_has_suffix b sSpaceUnsigned) then pure true else (do pure (← strings_has_suffix b sTabUnsigned)))) then do
              let __asgn_7 : OdinString := odinStringTrimSpace (← sliceSub b (0 : I64) ((← sliceLen b) - (9 : I64)))
              b := __asgn_7
            else do
              if (← (if (← strings_has_suffix b sSpaceSigned) then pure true else (do pure (← strings_has_suffix b sTabSigned)))) then do
                let __asgn_8 : OdinString := odinStringTrimSpace (← sliceSub b (0 : I64) ((← sliceLen b) - (7 : I64)))
                b := __asgn_8
            if (b == sDoublePrecision) then do
              let __asgn_9 : OdinString := (← sliceSub b (0 : I64) (6 : I64))
              b := __asgn_9
            return b) =
          .ok (let b4 :=
                 if hasSuffixSpec b3 sSpaceUnsigned || hasSuffixSpec b3 sTabUnsigned then odinStringTrimSpace (b3.extract 0 (b3.size - 9))
                 else if hasSuffixSpec b3 sSpaceSigned || hasSuffixSpec b3 sTabSigned then odinStringTrimSpace (b3.extract 0 (b3.size - 7))
                 else b3
               if b4 == sDoublePrecision then b4.extract 0 6 else b4) := by
        intro b3 hb3_sz
        have hb3_max : (b3.size : Int) ≤ i64MaxInt := by omega
        dsimp only
        rw [strings_has_suffix_exact b3 sSpaceUnsigned hb3_max hsz9_3, result_bind_ok]
        have hor1 : (if hasSuffixSpec b3 sSpaceUnsigned = true then pure true else strings_has_suffix b3 sTabUnsigned) =
            .ok (hasSuffixSpec b3 sSpaceUnsigned || hasSuffixSpec b3 sTabUnsigned) := by
          cases hasSuffixSpec b3 sSpaceUnsigned with
          | true => simp only [↓reduceIte, Bool.true_or, result_pure_eq]
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]; exact strings_has_suffix_exact b3 sTabUnsigned hb3_max hsz9_4
        rw [hor1, result_bind_ok]
        cases hu : (hasSuffixSpec b3 sSpaceUnsigned || hasSuffixSpec b3 sTabUnsigned) with
        | true =>
          simp only [↓reduceIte]
          have hge9 : 9 ≤ b3.size := hasSuffixOr_ge rfl rfl hu
          rw [sliceLen_ok b3 hb3_max, result_bind_ok]
          have hsub := sliceSub_ok_toInt b3 (0 : I64) (Int64.ofInt (b3.size : Int) - (9 : I64))
            0 (b3.size - 9) rfl (by rw [h9]; exact int64_sub_nat hge9 hb3_max) (Nat.zero_le _) (by omega)
          rw [hsub, result_bind_ok]
          exact hdp_step _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [strings_has_suffix_exact b3 sSpaceSigned hb3_max hsz7_1, result_bind_ok]
          have hor2 : (if hasSuffixSpec b3 sSpaceSigned = true then pure true else strings_has_suffix b3 sTabSigned) =
              .ok (hasSuffixSpec b3 sSpaceSigned || hasSuffixSpec b3 sTabSigned) := by
            cases hasSuffixSpec b3 sSpaceSigned with
            | true => simp only [↓reduceIte, Bool.true_or, result_pure_eq]
            | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]; exact strings_has_suffix_exact b3 sTabSigned hb3_max hsz7_2
          rw [hor2, result_bind_ok]
          cases hs : (hasSuffixSpec b3 sSpaceSigned || hasSuffixSpec b3 sTabSigned) with
          | true =>
            simp only [↓reduceIte]
            have hge7 : 7 ≤ b3.size := hasSuffixOr_ge rfl rfl hs
            rw [sliceLen_ok b3 hb3_max, result_bind_ok]
            have hsub := sliceSub_ok_toInt b3 (0 : I64) (Int64.ofInt (b3.size : Int) - (7 : I64))
              0 (b3.size - 7) rfl (by rw [h7]; exact int64_sub_nat hge7 hb3_max) (Nat.zero_le _) (by omega)
            rw [hsub, result_bind_ok]
            exact hdp_step _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hdp_step b3
      dsimp only
      have hb2_sz : (odinStringTrimSpace b1).size ≤ t.size := Nat.le_trans (trimSpace_size_le b1) hb1_sz
      generalize odinStringTrimSpace b1 = b2 at hb2_sz ⊢
      have hb2_max : (b2.size : Int) ≤ i64MaxInt := by omega
      rw [strings_has_suffix_exact b2 sSpaceZerofill hb2_max hsz9_1, result_bind_ok]
      have hor0 : (if hasSuffixSpec b2 sSpaceZerofill = true then pure true else strings_has_suffix b2 sTabZerofill) =
          .ok (hasSuffixSpec b2 sSpaceZerofill || hasSuffixSpec b2 sTabZerofill) := by
        cases hasSuffixSpec b2 sSpaceZerofill with
        | true => simp only [↓reduceIte, Bool.true_or, result_pure_eq]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]; exact strings_has_suffix_exact b2 sTabZerofill hb2_max hsz9_2
      rw [hor0, result_bind_ok]
      cases hz : (hasSuffixSpec b2 sSpaceZerofill || hasSuffixSpec b2 sTabZerofill) with
      | true =>
        simp only [↓reduceIte]
        have hge9 : 9 ≤ b2.size := hasSuffixOr_ge rfl rfl hz
        rw [sliceLen_ok b2 hb2_max, result_bind_ok]
        have hsub := sliceSub_ok_toInt b2 (0 : I64) (Int64.ofInt (b2.size : Int) - (9 : I64))
          0 (b2.size - 9) rfl (by rw [h9]; exact int64_sub_nat hge9 hb2_max) (Nat.zero_le _) (by omega)
        rw [hsub, result_bind_ok]
        have hb3_sz : (odinStringTrimSpace (b2.extract 0 (b2.size - 9))).size ≤ t.size := by
          have h1 := trimSpace_size_le (b2.extract 0 (b2.size - 9))
          rw [Array.size_extract] at h1
          omega
        exact hb4_step _ hb3_sz
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hb4_step b2 hb2_sz
    cases hfb : firstByteIndex b0 (40 : U8) with
    | none =>
      have hneg : ¬ ((-1 : Int64) ≥ (0 : Int64)) := by decide
      simp only [hneg, ↓reduceIte]
      exact htail b0 hb0_sz
    | some idx =>
      have hlt : idx < b0.size := firstByteIndexAux_lt b0 (40 : U8) 0 b0.size idx hfb
      have htoInt : (Int64.ofNat idx).toInt = (idx : Int) := int64_toInt_ofNat (by omega)
      have hge0 : Int64.ofNat idx ≥ (0 : Int64) := by
        rw [int64_ge_iff, htoInt]
        have h0 : (0 : Int64).toInt = 0 := rfl
        omega
      have hsub : sliceSub b0 (0 : I64) (Int64.ofNat idx) = .ok (b0.extract 0 idx) :=
        sliceSub_ok_toInt b0 (0 : I64) (Int64.ofNat idx) 0 idx rfl htoInt (Nat.zero_le _) (Nat.le_of_lt hlt)
      simp only [hge0, ↓reduceIte, hsub, result_bind_ok]
      have hb1_sz : (b0.extract 0 idx).size ≤ t.size := by
        rw [Array.size_extract]; omega
      exact htail (b0.extract 0 idx) hb1_sz
  -- Invariants on `baseTypeSpec t`
  have hb1_lem : ∀ (s : OdinString),
      s.size ≤ t.size →
      (∀ j (hj : j < s.size), ¬ ((65 : U8) ≤ s[j]'hj ∧ s[j]'hj ≤ (90 : U8))) →
      let b1 := match firstByteIndex s (40 : U8) with | some idx => s.extract 0 idx | none => s
      b1.size ≤ t.size ∧
      (∀ j (hj : j < b1.size), ¬ ((65 : U8) ≤ b1[j]'hj ∧ b1[j]'hj ≤ (90 : U8))) ∧
      (∀ j (hj : j < b1.size), b1[j]'hj ≠ (40 : U8)) := by
    intro s hs_sz hs_nu
    cases hfb : firstByteIndex s (40 : U8) with
    | none =>
      refine ⟨hs_sz, hs_nu, ?_⟩
      intro j hj
      exact firstByteIndexAux_none_no_byte s (40 : U8) 0 s.size (by omega) hfb j hj (Nat.zero_le _)
    | some idx =>
      have hlt : idx < s.size := firstByteIndexAux_lt s (40 : U8) 0 s.size idx hfb
      refine ⟨by rw [Array.size_extract]; omega, no_upper_extract hs_nu 0 idx, ?_⟩
      intro j hj
      rw [Array.getElem_extract]
      have hjlt : j < idx := by rw [Array.size_extract] at hj; omega
      exact firstByteIndexAux_some_before s (40 : U8) 0 s.size idx hfb (0 + j) (by omega) (Nat.zero_le _) (by omega)
  have hstep_pres : ∀ (b : OdinString) (cond : Bool) (k : Nat),
      b.size ≤ t.size →
      (∀ j (hj : j < b.size), ¬ ((65 : U8) ≤ b[j]'hj ∧ b[j]'hj ≤ (90 : U8))) →
      (∀ j (hj : j < b.size), b[j]'hj ≠ (40 : U8)) →
      let b' := if cond then odinStringTrimSpace (b.extract 0 (b.size - k)) else b
      b'.size ≤ t.size ∧
      (∀ j (hj : j < b'.size), ¬ ((65 : U8) ≤ b'[j]'hj ∧ b'[j]'hj ≤ (90 : U8))) ∧
      (∀ j (hj : j < b'.size), b'[j]'hj ≠ (40 : U8)) := by
    intro b cond k hsz hnu hnl
    dsimp only
    split
    · refine ⟨by have h1 := trimSpace_size_le (b.extract 0 (b.size - k)); rw [Array.size_extract] at h1; omega,
              no_upper_trimSpace (no_upper_extract hnu 0 _),
              no_byte_trimSpace (no_byte_extract hnl 0 _)⟩
    · exact ⟨hsz, hnu, hnl⟩
  have hinv_all : (baseTypeSpec t).size ≤ t.size ∧
      (∀ j (hj : j < (baseTypeSpec t).size),
        ¬ ((65 : U8) ≤ (baseTypeSpec t)[j]'hj ∧ (baseTypeSpec t)[j]'hj ≤ (90 : U8))) ∧
      (∀ j (hj : j < (baseTypeSpec t).size), (baseTypeSpec t)[j]'hj ≠ (40 : U8)) := by
    unfold baseTypeSpec
    have hstep4 : ∀ (b4 : OdinString),
        b4.size ≤ t.size →
        (∀ j (hj : j < b4.size), ¬ ((65 : U8) ≤ b4[j]'hj ∧ b4[j]'hj ≤ (90 : U8))) →
        (∀ j (hj : j < b4.size), b4[j]'hj ≠ (40 : U8)) →
        let b5 := if b4 == sDoublePrecision then b4.extract 0 6 else b4
        b5.size ≤ t.size ∧
        (∀ j (hj : j < b5.size), ¬ ((65 : U8) ≤ b5[j]'hj ∧ b5[j]'hj ≤ (90 : U8))) ∧
        (∀ j (hj : j < b5.size), b5[j]'hj ≠ (40 : U8)) := by
      intro b4 hsz hnu hnl
      dsimp only
      split
      · exact ⟨by rw [Array.size_extract]; omega, no_upper_extract hnu 0 6, no_byte_extract hnl 0 6⟩
      · exact ⟨hsz, hnu, hnl⟩
    have hstep3 : ∀ (b3 : OdinString),
        b3.size ≤ t.size →
        (∀ j (hj : j < b3.size), ¬ ((65 : U8) ≤ b3[j]'hj ∧ b3[j]'hj ≤ (90 : U8))) →
        (∀ j (hj : j < b3.size), b3[j]'hj ≠ (40 : U8)) →
        let b4 :=
          if hasSuffixSpec b3 sSpaceUnsigned || hasSuffixSpec b3 sTabUnsigned then odinStringTrimSpace (b3.extract 0 (b3.size - 9))
          else if hasSuffixSpec b3 sSpaceSigned || hasSuffixSpec b3 sTabSigned then odinStringTrimSpace (b3.extract 0 (b3.size - 7))
          else b3
        b4.size ≤ t.size ∧
        (∀ j (hj : j < b4.size), ¬ ((65 : U8) ≤ b4[j]'hj ∧ b4[j]'hj ≤ (90 : U8))) ∧
        (∀ j (hj : j < b4.size), b4[j]'hj ≠ (40 : U8)) := by
      intro b3 hsz hnu hnl
      dsimp only
      split
      · exact ⟨by have h1 := trimSpace_size_le (b3.extract 0 (b3.size - 9)); rw [Array.size_extract] at h1; omega,
               no_upper_trimSpace (no_upper_extract hnu 0 _),
               no_byte_trimSpace (no_byte_extract hnl 0 _)⟩
      · exact hstep_pres b3 (hasSuffixSpec b3 sSpaceSigned || hasSuffixSpec b3 sTabSigned) 7 hsz hnu hnl
    obtain ⟨hb1_sz, hb1_nu, hb1_nl⟩ := hb1_lem (asciiToLowerStr (odinStringTrimSpace t)) hb0_sz hb0_noupper
    have hb2_sz : (odinStringTrimSpace _).size ≤ t.size := Nat.le_trans (trimSpace_size_le _) hb1_sz
    have hb2_nu := no_upper_trimSpace hb1_nu
    have hb2_nl := no_byte_trimSpace hb1_nl
    obtain ⟨hb3_sz, hb3_nu, hb3_nl⟩ := hstep_pres _ _ 9 hb2_sz hb2_nu hb2_nl
    obtain ⟨hb4_sz, hb4_nu, hb4_nl⟩ := hstep3 _ hb3_sz hb3_nu hb3_nl
    exact hstep4 _ hb4_sz hb4_nu hb4_nl
  exact ⟨hmain, hinv_all.1, hinv_all.2.1, hinv_all.2.2⟩

/-! ## `is_int_type` and `is_float_type`: exactness, disjointness, and golden pipeline -/

/-- Theorem 3: `mysql.odin:is_int_type` and `is_float_type` (patched) match their exact
case-insensitive trimmed specs on all ASCII strings, are universally disjoint (`¬ (int ∧ float)`
for ALL strings), and classify all standard MySQL types end-to-end through `base_type`. -/
theorem is_int_and_float_exact_disjoint_and_pipeline :
    (∀ t : OdinString, isAsciiStr t → is_int_type t = .ok (isIntTypeSpec t)) ∧
    (∀ t : OdinString, isAsciiStr t → is_float_type t = .ok (isFloatTypeSpec t)) ∧
    (∀ t : OdinString, ¬ (is_int_type t = .ok true ∧ is_float_type t = .ok true)) ∧
    -- End-to-end `base_type` → `is_int_type` / `is_float_type` golden witnesses
    (base_type wInt11Unsigned = .ok sInt ∧ is_int_type sInt = .ok true) ∧
    (base_type wBigintSpaced = .ok sBigint ∧ is_int_type sBigint = .ok true) ∧
    (base_type wTinyint1 = .ok sTinyint ∧ is_int_type sTinyint = .ok true) ∧
    (base_type wYear4 = .ok sYear ∧ is_int_type sYear = .ok true) ∧
    (base_type wFloat74 = .ok sFloat ∧ is_float_type sFloat = .ok true) ∧
    (base_type wDoubleUnsigned = .ok sDouble ∧ is_float_type sDouble = .ok true) ∧
    (base_type wDecimal102 = .ok sDecimal ∧ is_int_type sDecimal = .ok false ∧ is_float_type sDecimal = .ok false) ∧
    (base_type wVarchar255 = .ok sVarchar ∧ is_int_type sVarchar = .ok false ∧ is_float_type sVarchar = .ok false) := by
  have hint : ∀ t : OdinString, isAsciiStr t → is_int_type t = .ok (isIntTypeSpec t) := by
    intro t ht
    unfold is_int_type isIntTypeSpec
    rw [odinStringToLower_ascii (isAscii_trimSpace ht), result_bind_ok]
    generalize asciiToLowerStr (odinStringTrimSpace t) = s
    change (if (s == sTinyint || s == sSmallint || s == sMediumint || s == sInt ||
                s == sInteger || s == sBigint || s == sBit || s == sYear) = true
            then Result.ok true else Result.ok false) = _
    cases (s == sTinyint || s == sSmallint || s == sMediumint || s == sInt ||
           s == sInteger || s == sBigint || s == sBit || s == sYear) <;> rfl
  have hflt : ∀ t : OdinString, isAsciiStr t → is_float_type t = .ok (isFloatTypeSpec t) := by
    intro t ht
    unfold is_float_type isFloatTypeSpec
    rw [odinStringToLower_ascii (isAscii_trimSpace ht), result_bind_ok]
    generalize asciiToLowerStr (odinStringTrimSpace t) = s
    change (if (s == sFloat || s == sDouble || s == sDoublePrecision || s == sReal) = true
            then Result.ok true else Result.ok false) = _
    cases (s == sFloat || s == sDouble || s == sDoublePrecision || s == sReal) <;> rfl
  have hdisj : ∀ t : OdinString, ¬ (is_int_type t = .ok true ∧ is_float_type t = .ok true) := by
    intro t ⟨hi, hf⟩
    unfold is_int_type at hi
    unfold is_float_type at hf
    cases hlow : odinStringToLower (odinStringTrimSpace t) with
    | ub msg =>
      rw [hlow] at hi; cases hi
    | ok s =>
      rw [hlow, result_bind_ok] at hi hf
      change (if (s == sTinyint || s == sSmallint || s == sMediumint || s == sInt ||
                  s == sInteger || s == sBigint || s == sBit || s == sYear) = true
              then Result.ok true else Result.ok false) = .ok true at hi
      change (if (s == sFloat || s == sDouble || s == sDoublePrecision || s == sReal) = true
              then Result.ok true else Result.ok false) = .ok true at hf
      have hi' : (s == sTinyint || s == sSmallint || s == sMediumint || s == sInt ||
                  s == sInteger || s == sBigint || s == sBit || s == sYear) = true := by
        cases hc : (s == sTinyint || s == sSmallint || s == sMediumint || s == sInt ||
                    s == sInteger || s == sBigint || s == sBit || s == sYear)
        · rw [hc] at hi; cases hi
        · rfl
      have hf' : (s == sFloat || s == sDouble || s == sDoublePrecision || s == sReal) = true := by
        cases hc : (s == sFloat || s == sDouble || s == sDoublePrecision || s == sReal)
        · rw [hc] at hf; cases hf
        · rfl
      simp only [Bool.or_eq_true, beq_iff_eq] at hi' hf'
      rcases hf' with ((rfl | rfl) | rfl) | rfl
      all_goals
        rcases hi' with (((((((h | h) | h) | h) | h) | h) | h) | h) <;>
          exact absurd h (by decide)
  have hbt := fun s ha hm => (base_type_exact_and_invariants s ha hm).1
  refine ⟨hint, hflt, hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by rw [hint _ (isAscii_const (by decide))]; decide +kernel⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by rw [hint _ (isAscii_const (by decide))]; decide +kernel⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by rw [hint _ (isAscii_const (by decide))]; decide +kernel⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by rw [hint _ (isAscii_const (by decide))]; decide +kernel⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by rw [hflt _ (isAscii_const (by decide))]; decide +kernel⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by rw [hflt _ (isAscii_const (by decide))]; decide +kernel⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel,
           by rw [hint _ (isAscii_const (by decide))]; decide +kernel,
           by rw [hflt _ (isAscii_const (by decide))]; decide +kernel⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel,
           by rw [hint _ (isAscii_const (by decide))]; decide +kernel,
           by rw [hflt _ (isAscii_const (by decide))]; decide +kernel⟩

/-! ## `typed_script` exact verification & framing -/

private theorem odinStringConcatenate_eleven (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : OdinString)
    (hsz : ((p0.size + p1.size + p2.size + p3.size + p4.size + p5.size + p6.size + p7.size + p8.size + p9.size + p10.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate (#[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] : OdinSlice OdinString) =
      .ok ((p0 ++ p1 ++ p2) ++ p3 ++ (p4 ++ p5 ++ p6 ++ p7 ++ p8) ++ p9 ++ p10) := by
  unfold odinStringConcatenate odinStringJoin
  have hsz11 : (#[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] : OdinSlice OdinString).size = 11 := rfl
  have hgt : (((#[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] : OdinSlice OdinString).size : Int) > i64MaxInt ||
              ((#[] : OdinString).size : Int) > i64MaxInt) = false := by
    rw [hsz11]; unfold i64MaxInt; decide
  have hne0 : ¬ ((#[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] : OdinSlice OdinString).size = 0) := by
    rw [hsz11]; omega
  simp only [hgt, hne0, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  have hloop : odinStringJoinLoop #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] #[] 1
      ((#[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] : OdinSlice OdinString)[0]'(by rw [hsz11]; omega)) =
      (p0 ++ p1 ++ p2) ++ p3 ++ (p4 ++ p5 ++ p6 ++ p7 ++ p8) ++ p9 ++ p10 := by
    change odinStringJoinLoop #[p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] #[] 1 p0 = _
    unfold odinStringJoinLoop; simp only [hsz11, show (1 : Nat) < 11 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz11, show (2 : Nat) < 11 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz11, show (3 : Nat) < 11 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz11, show (4 : Nat) < 11 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz11, show (5 : Nat) < 11 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz11, show (6 : Nat) < 11 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz11, show (7 : Nat) < 11 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz11, show (8 : Nat) < 11 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz11, show (9 : Nat) < 11 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz11, show (10 : Nat) < 11 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz11, show ¬ ((11 : Nat) < 11) by omega, ↓reduceDIte]
    apply Array.toList_inj.mp
    simp only [Array.toList_append, List.append_nil, List.append_assoc]
    rfl
  rw [hloop]
  have hres_sz : ((p0 ++ p1 ++ p2) ++ p3 ++ (p4 ++ p5 ++ p6 ++ p7 ++ p8) ++ p9 ++ p10).size =
      p0.size + p1.size + p2.size + p3.size + p4.size + p5.size + p6.size + p7.size + p8.size + p9.size + p10.size := by
    simp only [Array.size_append]; omega
  have hngt : ¬ ((((p0 ++ p1 ++ p2) ++ p3 ++ (p4 ++ p5 ++ p6 ++ p7 ++ p8) ++ p9 ++ p10).size : Int) > i64MaxInt) := by
    rw [hres_sz]; omega
  simp only [hngt, ↓reduceIte]

/-- Theorem 4: `mysql.odin:typed_script` (patched) matches `typedScriptSpec` on all bounded SQL
inputs, strips ALL trailing `;` and whitespace, and embeds the exact same `body` in both the
`CREATE TEMPORARY TABLE ... AS SELECT * FROM (body)` probe and the trailing execution. -/
theorem typed_script_exact_and_framing :
    (∀ sql : OdinString, ((2 * sql.size + 123 : Nat) : Int) ≤ i64MaxInt →
      typed_script sql = .ok (typedScriptSpec sql)) ∧
    typed_script wSelect1 = typed_script wSelect1SemiSpaced ∧
    typed_script wSelect1 = typed_script wSelect1DoubleSemi := by
  have hmain : ∀ sql : OdinString, ((2 * sql.size + 123 : Nat) : Int) ≤ i64MaxInt →
      typed_script sql = .ok (typedScriptSpec sql) := by
    intro sql hmax
    unfold typed_script typedScriptSpec typedScriptBody
    have htr : odinStringTrimRight (odinStringTrimSpace sql) sSemiCutset =
        .ok (odinStringTrimRightAux (odinStringTrimSpace sql) sSemiCutset (odinStringTrimSpace sql).size) := by
      unfold odinStringTrimRight sSemiCutset
      have hno : (#[(59 : U8), 32, 9, 13, 10] : OdinString).any (fun b => b >= (128 : U8)) = false := by decide +kernel
      simp only [hno, Bool.false_eq_true, ↓reduceIte]
    change (do
      let body ← odinStringTrimRight (odinStringTrimSpace sql) sSemiCutset
      odinStringConcatenate #[sTsPart0, sProbeTable, sTsPart2, body, sTsPart4, sProbeTable,
                              sTsPart6, sDataMarker, sTsPart8, body, sSemi]) = _
    rw [htr, result_bind_ok]
    have hbody_sz : (odinStringTrimRightAux (odinStringTrimSpace sql) sSemiCutset (odinStringTrimSpace sql).size).size ≤ sql.size :=
      Nat.le_trans (trimRightAux_size_le _ _ _ (Nat.le_refl _)) (trimSpace_size_le sql)
    unfold sTypedPrefix sTypedMiddle
    exact odinStringConcatenate_eleven sTsPart0 sProbeTable sTsPart2 _ sTsPart4 sProbeTable
      sTsPart6 sDataMarker sTsPart8 _ sSemi (by
        have h0 : sTsPart0.size = 23 := rfl
        have h1 : sProbeTable.size = 13 := rfl
        have h2 : sTsPart2.size = 19 := rfl
        have h4 : sTsPart4.size = 30 := rfl
        have h6 : sTsPart6.size = 10 := rfl
        have h7 : sDataMarker.size = 11 := rfl
        have h8 : sTsPart8.size = 3 := rfl
        have h10 : sSemi.size = 1 := rfl
        omega)
  refine ⟨hmain, ?_, ?_⟩
  · rw [hmain wSelect1 (by unfold wSelect1 i64MaxInt; decide),
        hmain wSelect1SemiSpaced (by unfold wSelect1SemiSpaced i64MaxInt; decide)]
    unfold typedScriptSpec
    have hbody : typedScriptBody wSelect1 = typedScriptBody wSelect1SemiSpaced := by decide +kernel
    rw [hbody]
  · rw [hmain wSelect1 (by unfold wSelect1 i64MaxInt; decide),
        hmain wSelect1DoubleSemi (by unfold wSelect1DoubleSemi i64MaxInt; decide)]
    unfold typedScriptSpec
    have hbody : typedScriptBody wSelect1 = typedScriptBody wSelect1DoubleSemi := by decide +kernel
    rw [hbody]

/-! ## Machine-checked fix-correctness theorems for patched `mysql.odin` -/

/-- Theorem 5: Machine-checked fix-correctness proofs verifying all 5 Stage 23 MySQL bugs are
eliminated in patched `mysql.odin`:
1. **`base_type` strips `" zerofill"` BEFORE `" unsigned"`**: `"int unsigned zerofill"` → `"int"`
   (classified as int) and `"float unsigned zerofill"` → `"float"` (classified as float);
   idempotence restored (`base_type("int unsigned zerofill") = "int" = base_type("int unsigned")`).
2. **`"DOUBLE PRECISION"` normalized & classified**: `base_type("DOUBLE PRECISION") = "double"`
   and `is_float_type("double precision") = true` & `is_float_type("DOUBLE PRECISION") = true`.
3. **`"int signed"` and tab-separated `"int\tunsigned"` handled**: both normalize to `"int"` and
   are classified as int.
4. **`is_int_type` / `is_float_type` are case-insensitive**: `"INT"` and `"FLOAT"` return `true`.
5. **`typed_script` strips ALL trailing semicolons**: `"SELECT 1;;"` yields clean `body = "SELECT 1"`
   (identical to `"SELECT 1"`). -/
theorem mysql_bugfixes :
    -- Fix 1: `unsigned zerofill` strips cleanly & idempotently
    base_type wIntUnsignedZerofill = .ok sInt ∧
    is_int_type sInt = .ok true ∧
    base_type wIntUnsigned = .ok sInt ∧
    base_type wFloatUnsignedZerofill = .ok sFloat ∧
    is_float_type sFloat = .ok true ∧
    -- Fix 2: `DOUBLE PRECISION` normalized to `double` and recognized as float
    base_type wDoublePrecisionUpper = .ok sDouble ∧
    is_float_type wDoublePrecisionLower = .ok true ∧
    is_float_type wDoublePrecisionUpper = .ok true ∧
    -- Fix 3: `int signed` and tab-separated `int\tunsigned` normalized to `int`
    base_type wIntSigned = .ok sInt ∧
    base_type wIntTabUnsigned = .ok sInt ∧
    -- Fix 4: `is_int_type` and `is_float_type` are case-insensitive
    is_int_type wIntUpper = .ok true ∧
    is_float_type wFloatUpper = .ok true ∧
    -- Fix 5: `typed_script` strips all trailing `;` cleanly
    typed_script wSelect1DoubleSemi =
      .ok (sTypedPrefix ++ wSelect1 ++ sTypedMiddle ++ wSelect1 ++ sSemi) := by
  have hbt := fun s ha hm => (base_type_exact_and_invariants s ha hm).1
  have hint := is_int_and_float_exact_disjoint_and_pipeline.1
  have hflt := is_int_and_float_exact_disjoint_and_pipeline.2.1
  have hts := typed_script_exact_and_framing.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hint _ (isAscii_const (by decide))]; decide +kernel
  · rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hflt _ (isAscii_const (by decide))]; decide +kernel
  · rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hflt _ (isAscii_const (by decide))]; decide +kernel
  · rw [hflt _ (isAscii_const (by decide))]; decide +kernel
  · rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hint _ (isAscii_const (by decide))]; decide +kernel
  · rw [hflt _ (isAscii_const (by decide))]; decide +kernel
  · rw [hts wSelect1DoubleSemi (by unfold wSelect1DoubleSemi i64MaxInt; decide)]
    unfold typedScriptSpec
    have hbody : typedScriptBody wSelect1DoubleSemi = wSelect1 := by decide +kernel
    rw [hbody]

end TinyQueryVerified.Stage23MysqlProof
