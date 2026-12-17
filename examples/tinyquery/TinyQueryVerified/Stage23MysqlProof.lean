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

private theorem stripSuffix9_step (b suf : OdinString)
    (hb : (b.size : Int) ≤ i64MaxInt) (hsuf_sz : suf.size = 9) :
    (do
      let cond ← strings_has_suffix b suf
      if cond = true then do
        let len ← sliceLen b
        let sub ← sliceSub b (0 : I64) (len - (9 : I64))
        pure (odinStringTrimSpace sub)
      else pure b) =
    .ok (if hasSuffixSpec b suf then odinStringTrimSpace (b.extract 0 (b.size - 9)) else b) := by
  have hsuf_max : (suf.size : Int) ≤ i64MaxInt := by rw [hsuf_sz]; unfold i64MaxInt; decide
  rw [strings_has_suffix_exact b suf hb hsuf_max, result_bind_ok]
  cases hs : hasSuffixSpec b suf with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq]
  | true =>
    simp only [↓reduceIte]
    have hge9 : 9 ≤ b.size := by
      unfold hasSuffixSpec at hs
      rw [hsuf_sz] at hs
      split at hs
      · omega
      · cases hs
    rw [sliceLen_ok b hb, result_bind_ok]
    have h9 : (9 : I64) = Int64.ofInt (9 : Int) := rfl
    have hsub := sliceSub_ok_toInt b (0 : I64) (Int64.ofInt (b.size : Int) - (9 : I64))
      0 (b.size - 9) rfl (by rw [h9]; exact int64_sub_nat hge9 hb) (Nat.zero_le _) (by omega)
    rw [hsub, result_bind_ok, result_pure_eq]

/-- Theorem 2: `mysql.odin:base_type` matches `baseTypeSpec` on all ASCII inputs, shrinks length
(`|out| ≤ |t|`), produces no uppercase ASCII bytes, and produces no `'('` byte. -/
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
        (let b2 := odinStringTrimSpace b1
         do
          let __c1 ← strings_has_suffix b2 sSpaceUnsigned
          let b3 ← if __c1 = true then do
              let __l1 ← sliceLen b2
              let __s1 ← sliceSub b2 (0 : I64) (__l1 - (9 : I64))
              pure (odinStringTrimSpace __s1)
            else pure b2
          let __c2 ← strings_has_suffix b3 sSpaceZerofill
          if __c2 = true then do
            let __l2 ← sliceLen b3
            let __s2 ← sliceSub b3 (0 : I64) (__l2 - (9 : I64))
            pure (odinStringTrimSpace __s2)
          else pure b3) =
        .ok (let b2 := odinStringTrimSpace b1
             let b3 := if hasSuffixSpec b2 sSpaceUnsigned then odinStringTrimSpace (b2.extract 0 (b2.size - 9)) else b2
             if hasSuffixSpec b3 sSpaceZerofill then odinStringTrimSpace (b3.extract 0 (b3.size - 9)) else b3) := by
      intro b1 hb1_sz
      dsimp only
      have hb2_sz : (odinStringTrimSpace b1).size ≤ t.size := Nat.le_trans (trimSpace_size_le b1) hb1_sz
      have hb2_max : ((odinStringTrimSpace b1).size : Int) ≤ i64MaxInt := by omega
      have hsuf_max : (sSpaceUnsigned.size : Int) ≤ i64MaxInt := by unfold sSpaceUnsigned i64MaxInt; decide
      rw [strings_has_suffix_exact (odinStringTrimSpace b1) sSpaceUnsigned hb2_max hsuf_max, result_bind_ok]
      cases hs : hasSuffixSpec (odinStringTrimSpace b1) sSpaceUnsigned with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
        exact stripSuffix9_step (odinStringTrimSpace b1) sSpaceZerofill hb2_max rfl
      | true =>
        simp only [↓reduceIte]
        have hge9 : 9 ≤ (odinStringTrimSpace b1).size := by
          unfold hasSuffixSpec sSpaceUnsigned at hs
          split at hs
          · omega
          · cases hs
        rw [sliceLen_ok (odinStringTrimSpace b1) hb2_max, result_bind_ok]
        have h9 : (9 : I64) = Int64.ofInt (9 : Int) := rfl
        have hsub := sliceSub_ok_toInt (odinStringTrimSpace b1) (0 : I64)
          (Int64.ofInt ((odinStringTrimSpace b1).size : Int) - (9 : I64))
          0 ((odinStringTrimSpace b1).size - 9) rfl (by rw [h9]; exact int64_sub_nat hge9 hb2_max)
          (Nat.zero_le _) (by omega)
        rw [hsub, result_bind_ok, result_pure_eq, result_bind_ok]
        have hb3_sz : (odinStringTrimSpace ((odinStringTrimSpace b1).extract 0 ((odinStringTrimSpace b1).size - 9))).size ≤ t.size := by
          have h1 := trimSpace_size_le ((odinStringTrimSpace b1).extract 0 ((odinStringTrimSpace b1).size - 9))
          rw [Array.size_extract] at h1
          omega
        exact stripSuffix9_step _ sSpaceZerofill (by omega) rfl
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
  let b0 := asciiToLowerStr (odinStringTrimSpace t)
  let b1 := match firstByteIndex b0 (40 : U8) with | some idx => b0.extract 0 idx | none => b0
  obtain ⟨hb1_sz, hb1_nu, hb1_nl⟩ := hb1_lem b0 hb0_sz hb0_noupper
  have hstep_pres : ∀ (b suf : OdinString),
      b.size ≤ t.size →
      (∀ j (hj : j < b.size), ¬ ((65 : U8) ≤ b[j]'hj ∧ b[j]'hj ≤ (90 : U8))) →
      (∀ j (hj : j < b.size), b[j]'hj ≠ (40 : U8)) →
      let b' := if hasSuffixSpec b suf then odinStringTrimSpace (b.extract 0 (b.size - 9)) else b
      b'.size ≤ t.size ∧
      (∀ j (hj : j < b'.size), ¬ ((65 : U8) ≤ b'[j]'hj ∧ b'[j]'hj ≤ (90 : U8))) ∧
      (∀ j (hj : j < b'.size), b'[j]'hj ≠ (40 : U8)) := by
    intro b suf hsz hnu hnl
    dsimp only
    split
    · refine ⟨by have h1 := trimSpace_size_le (b.extract 0 (b.size - 9)); rw [Array.size_extract] at h1; omega,
              no_upper_trimSpace (no_upper_extract hnu 0 _),
              no_byte_trimSpace (no_byte_extract hnl 0 _)⟩
    · exact ⟨hsz, hnu, hnl⟩
  let b2 := odinStringTrimSpace b1
  have hb2_sz : b2.size ≤ t.size := Nat.le_trans (trimSpace_size_le b1) hb1_sz
  have hb2_nu := no_upper_trimSpace hb1_nu
  have hb2_nl := no_byte_trimSpace hb1_nl
  obtain ⟨hb3_sz, hb3_nu, hb3_nl⟩ := hstep_pres b2 sSpaceUnsigned hb2_sz hb2_nu hb2_nl
  let b3 := if hasSuffixSpec b2 sSpaceUnsigned then odinStringTrimSpace (b2.extract 0 (b2.size - 9)) else b2
  obtain ⟨hb4_sz, hb4_nu, hb4_nl⟩ := hstep_pres b3 sSpaceZerofill hb3_sz hb3_nu hb3_nl
  exact ⟨hmain, hb4_sz, hb4_nu, hb4_nl⟩

/-! ## `is_int_type` and `is_float_type`: exactness, disjointness, and golden pipeline -/

/-- Theorem 3: `mysql.odin:is_int_type` and `is_float_type` match their exact specs for all
strings, are universally disjoint (`¬ (int ∧ float)`), and classify all standard MySQL types
end-to-end through `base_type`. -/
theorem is_int_and_float_exact_disjoint_and_pipeline :
    (∀ t : OdinString, is_int_type t = .ok (isIntTypeSpec t)) ∧
    (∀ t : OdinString, is_float_type t = .ok (isFloatTypeSpec t)) ∧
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
  have hint : ∀ t : OdinString, is_int_type t = .ok (isIntTypeSpec t) := by
    intro t
    unfold is_int_type isIntTypeSpec
    change (if (t == sTinyint || t == sSmallint || t == sMediumint || t == sInt ||
                t == sInteger || t == sBigint || t == sBit || t == sYear) = true
            then Result.ok true else Result.ok false) = _
    cases (t == sTinyint || t == sSmallint || t == sMediumint || t == sInt ||
           t == sInteger || t == sBigint || t == sBit || t == sYear) <;> rfl
  have hflt : ∀ t : OdinString, is_float_type t = .ok (isFloatTypeSpec t) := by
    intro t
    unfold is_float_type isFloatTypeSpec
    change (if (t == sFloat || t == sDouble || t == sReal) = true
            then Result.ok true else Result.ok false) = _
    cases (t == sFloat || t == sDouble || t == sReal) <;> rfl
  have hdisj : ∀ t : OdinString, ¬ (is_int_type t = .ok true ∧ is_float_type t = .ok true) := by
    intro t ⟨hi, hf⟩
    rw [hint t] at hi
    rw [hflt t] at hf
    have hi' : isIntTypeSpec t = true := Result.ok.inj hi
    have hf' : isFloatTypeSpec t = true := Result.ok.inj hf
    unfold isIntTypeSpec at hi'
    unfold isFloatTypeSpec at hf'
    simp only [Bool.or_eq_true, beq_iff_eq] at hi' hf'
    rcases hf' with (rfl | rfl) | rfl
    all_goals
      rcases hi' with (((((((h | h) | h) | h) | h) | h) | h) | h) <;>
        exact absurd h (by decide)
  have hbt := fun s ha hm => (base_type_exact_and_invariants s ha hm).1
  refine ⟨hint, hflt, hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by decide⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by decide⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by decide⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by decide⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by decide⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by decide⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by decide, by decide⟩
  · exact ⟨by rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel, by decide, by decide⟩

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

/-- Theorem 4: `mysql.odin:typed_script` matches `typedScriptSpec` on all bounded SQL inputs,
strips at most one trailing `;` with surrounding whitespace, and embeds the exact same `body` in
both the `CREATE TEMPORARY TABLE ... AS SELECT * FROM (body)` probe and the trailing execution. -/
theorem typed_script_exact_and_framing :
    (∀ sql : OdinString, ((2 * sql.size + 123 : Nat) : Int) ≤ i64MaxInt →
      typed_script sql = .ok (typedScriptSpec sql)) ∧
    typed_script wSelect1 = typed_script wSelect1SemiSpaced := by
  have hmain : ∀ sql : OdinString, ((2 * sql.size + 123 : Nat) : Int) ≤ i64MaxInt →
      typed_script sql = .ok (typedScriptSpec sql) := by
    intro sql hmax
    unfold typed_script typedScriptSpec typedScriptBody
    have hb0_sz : (odinStringTrimSpace sql).size ≤ sql.size := trimSpace_size_le sql
    have hb0_max : ((odinStringTrimSpace sql).size : Int) ≤ i64MaxInt := by omega
    have hsemi_max : (sSemi.size : Int) ≤ i64MaxInt := by unfold sSemi i64MaxInt; decide
    change (do
      let __c ← strings_has_suffix (odinStringTrimSpace sql) sSemi
      if __c = true then do
        let __l ← sliceLen (odinStringTrimSpace sql)
        let __s ← sliceSub (odinStringTrimSpace sql) (0 : I64) (__l - (1 : I64))
        let body := odinStringTrimSpace __s
        odinStringConcatenate #[sTsPart0, sProbeTable, sTsPart2, body, sTsPart4, sProbeTable,
                                sTsPart6, sDataMarker, sTsPart8, body, sSemi]
      else
        let body := odinStringTrimSpace sql
        odinStringConcatenate #[sTsPart0, sProbeTable, sTsPart2, body, sTsPart4, sProbeTable,
                                sTsPart6, sDataMarker, sTsPart8, body, sSemi]) = _
    rw [strings_has_suffix_exact (odinStringTrimSpace sql) sSemi hb0_max hsemi_max, result_bind_ok]
    have hcat : ∀ body : OdinString, body.size ≤ sql.size →
        odinStringConcatenate #[sTsPart0, sProbeTable, sTsPart2, body, sTsPart4, sProbeTable,
                                sTsPart6, sDataMarker, sTsPart8, body, sSemi] =
          .ok (sTypedPrefix ++ body ++ sTypedMiddle ++ body ++ sSemi) := by
      intro body hbody_sz
      unfold sTypedPrefix sTypedMiddle
      exact odinStringConcatenate_eleven sTsPart0 sProbeTable sTsPart2 body sTsPart4 sProbeTable
        sTsPart6 sDataMarker sTsPart8 body sSemi (by
          have h0 : sTsPart0.size = 23 := rfl
          have h1 : sProbeTable.size = 13 := rfl
          have h2 : sTsPart2.size = 19 := rfl
          have h4 : sTsPart4.size = 30 := rfl
          have h6 : sTsPart6.size = 10 := rfl
          have h7 : sDataMarker.size = 11 := rfl
          have h8 : sTsPart8.size = 3 := rfl
          have h10 : sSemi.size = 1 := rfl
          omega)
    by_cases hs : hasSuffixSpec (odinStringTrimSpace sql) sSemi = true
    · simp only [hs, ↓reduceIte]
      have hge1 : 1 ≤ (odinStringTrimSpace sql).size := by
        unfold hasSuffixSpec sSemi at hs
        split at hs
        · omega
        · cases hs
      rw [sliceLen_ok (odinStringTrimSpace sql) hb0_max, result_bind_ok]
      have h1_i64 : (1 : I64) = Int64.ofInt (1 : Int) := rfl
      have hsub := sliceSub_ok_toInt (odinStringTrimSpace sql) (0 : I64)
        (Int64.ofInt ((odinStringTrimSpace sql).size : Int) - (1 : I64))
        0 ((odinStringTrimSpace sql).size - 1) rfl (by rw [h1_i64]; exact int64_sub_nat hge1 hb0_max)
        (Nat.zero_le _) (by omega)
      rw [hsub, result_bind_ok]
      have hb1_sz : (odinStringTrimSpace ((odinStringTrimSpace sql).extract 0 ((odinStringTrimSpace sql).size - 1))).size ≤ sql.size := by
        have h1 := trimSpace_size_le ((odinStringTrimSpace sql).extract 0 ((odinStringTrimSpace sql).size - 1))
        rw [Array.size_extract] at h1
        omega
      exact hcat _ hb1_sz
    · simp only [hs]
      exact hcat (odinStringTrimSpace sql) hb0_sz
  refine ⟨hmain, ?_⟩
  rw [hmain wSelect1 (by unfold wSelect1 i64MaxInt; decide),
      hmain wSelect1SemiSpaced (by unfold wSelect1SemiSpaced i64MaxInt; decide)]
  unfold typedScriptSpec
  have hbody : typedScriptBody wSelect1 = typedScriptBody wSelect1SemiSpaced := by decide +kernel
  rw [hbody]

/-! ## Machine-checked bug-witness theorems for unmodified `mysql.odin` -/

/-- Theorem 5: Concrete machine-checked proofs of 5 real bugs in unmodified `mysql.odin`:
1. **`base_type` strips `" unsigned"` before `" zerofill"` (wrong order!)**: MySQL 8.0+
   `DESCRIBE` reports `int unsigned zerofill` / `float unsigned zerofill` (without display width),
   so `" unsigned"` check fails first, `" zerofill"` is stripped, leaving `"int unsigned"` /
   `"float unsigned"` which `is_int_type` / `is_float_type` REJECT (`false`) — silently decoding
   unsigned zerofill numeric columns as text! This also breaks idempotence:
   `base_type("int unsigned zerofill") = "int unsigned" ≠ "int" = base_type("int unsigned")`.
2. **`base_type` / `is_float_type` reject `"DOUBLE PRECISION"`**: returns `"double precision"`,
   which `is_float_type` classifies as `false`.
3. **`base_type` misses `"int signed"` and tab-separated `"int\tunsigned"`**: both fail
   `is_int_type` (`false`).
4. **`is_int_type` / `is_float_type` are strictly lowercase**: `"INT"` and `"FLOAT"` return
   `false` unless pre-normalized via `base_type`.
5. **`typed_script` strips only one trailing semicolon**: `"SELECT 1;;"` yields `body = "SELECT 1;"`,
   embedding an invalid semicolon inside `SELECT * FROM (SELECT 1;) AS tq_sub LIMIT 0; ...`. -/
theorem mysql_real_bugs :
    -- Bug 1: Wrong strip order on `unsigned zerofill` + non-idempotence of `base_type`
    base_type wIntUnsignedZerofill = .ok wIntUnsigned ∧
    is_int_type wIntUnsigned = .ok false ∧
    base_type wIntUnsigned = .ok sInt ∧
    base_type wFloatUnsignedZerofill = .ok wFloatUnsigned ∧
    is_float_type wFloatUnsigned = .ok false ∧
    -- Bug 2: `DOUBLE PRECISION` not recognized as float
    base_type wDoublePrecisionUpper = .ok wDoublePrecisionLower ∧
    is_float_type wDoublePrecisionLower = .ok false ∧
    -- Bug 3: `int signed` and tab-separated `int\tunsigned` rejected
    base_type wIntSigned = .ok wIntSigned ∧
    is_int_type wIntSigned = .ok false ∧
    base_type wIntTabUnsigned = .ok wIntTabUnsigned ∧
    is_int_type wIntTabUnsigned = .ok false ∧
    -- Bug 4: `is_int_type` and `is_float_type` are case-sensitive
    is_int_type wIntUpper = .ok false ∧
    is_float_type wFloatUpper = .ok false ∧
    -- Bug 5: `typed_script` strips only a single trailing `;`
    typed_script wSelect1DoubleSemi =
      .ok (sTypedPrefix ++ wSelect1SingleSemi ++ sTypedMiddle ++ wSelect1SingleSemi ++ sSemi) := by
  have hbt := fun s ha hm => (base_type_exact_and_invariants s ha hm).1
  have hts := typed_script_exact_and_framing.1
  refine ⟨?_, by decide, ?_, ?_, by decide,
          ?_, by decide,
          ?_, by decide, ?_, by decide,
          by decide, by decide, ?_⟩
  · rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hbt _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hts wSelect1DoubleSemi (by unfold wSelect1DoubleSemi i64MaxInt; decide)]
    unfold typedScriptSpec
    have hbody : typedScriptBody wSelect1DoubleSemi = wSelect1SingleSemi := by decide +kernel
    rw [hbody]

end TinyQueryVerified.Stage23MysqlProof
