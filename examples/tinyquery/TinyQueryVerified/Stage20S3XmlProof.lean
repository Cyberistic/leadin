import TinyQueryVerified.Stage20S3XmlCaptured
import TinyQueryVerified.Stage20S3XmlSpec
import LeadinTheory

namespace TinyQueryVerified.Stage20S3XmlProof

open LeadinTrusted
open TinyQueryVerified.Stage20S3XmlCaptured
open TinyQueryVerified.Stage20S3XmlSpec

/-! ## Shared Arithmetic, Slice, TrimSpace, and Index Helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at h
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem int64_ofNat_eq_ofInt (n : Nat) :
    Int64.ofNat n = Int64.ofInt (n : Int) := rfl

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

private theorem int64_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : (a : Int) ≤ i64MaxInt) :
    Int64.ofInt (a : Int) - Int64.ofInt (b : Int) = Int64.ofInt ((a - b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  have hta : (Int64.ofInt (a : Int)).toInt = (a : Int) := int64_toInt_ofInt_nat ha
  have htb : (Int64.ofInt (b : Int)).toInt = (b : Int) := int64_toInt_ofInt_nat (by omega)
  have htab : (Int64.ofInt ((a - b : Nat) : Int)).toInt = ((a - b : Nat) : Int) :=
    int64_toInt_ofInt_nat (by omega)
  rw [Int64.toInt_sub, hta, htb, htab]
  have hcast : ((a : Int) - (b : Int)) = ((a - b : Nat) : Int) := by omega
  rw [hcast]
  have hmod := htab
  rw [Int64.toInt_ofInt] at hmod
  exact hmod

private theorem sliceLen_of_size_le {α : Type} {s : Array α}
    (h : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hnot : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]

private theorem sliceGet_of_lt {α : Type} {s : Array α} {i : I64} {idx : Nat}
    (hi : i.toInt = (idx : Int)) (hlt : idx < s.size) :
    sliceGet s i = .ok (s[idx]'hlt) := by
  unfold sliceGet
  have hnn : ¬(i.toInt < 0) := by omega
  have hnat : i.toInt.toNat = idx := by omega
  simp only [hnn, ↓reduceDIte, hnat, hlt]

private theorem sliceSub_of_nat {α : Type} {s : Array α} {lo hi : Nat}
    (hle : lo ≤ hi) (hhi : hi ≤ s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceSub s (Int64.ofInt (lo : Int)) (Int64.ofInt (hi : Int)) = .ok (s.extract lo hi) := by
  unfold sliceSub
  have hlo : (Int64.ofInt (lo : Int)).toInt = (lo : Int) := int64_toInt_ofInt_nat (by omega)
  have hhi' : (Int64.ofInt (hi : Int)).toInt = (hi : Int) := int64_toInt_ofInt_nat (by omega)
  have h1 : ¬((Int64.ofInt (lo : Int)).toInt < 0) := by omega
  have h2 : ¬((Int64.ofInt (lo : Int)).toInt > (Int64.ofInt (hi : Int)).toInt) := by omega
  have h3 : ¬((Int64.ofInt (hi : Int)).toInt.toNat > s.size) := by omega
  have hn1 : (Int64.ofInt (lo : Int)).toInt.toNat = lo := by omega
  have hn2 : (Int64.ofInt (hi : Int)).toInt.toNat = hi := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, hn1, hn2]

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (Result.ok a >>= f) = f a := rfl

private theorem result_pure_eq {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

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
  | zero => unfold findByteAux at h; cases h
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
      intro j _ hge hlt; omega

private theorem findByteAux_none_implies (s : OdinString) (b : U8) (i rem : Nat)
    (h : findByteAux s b i rem = none) :
    ∀ j (hj : j < s.size), i ≤ j → j < i + rem → s[j]'hj ≠ b := by
  induction rem generalizing i with
  | zero => intro j _ h1 h2; omega
  | succ k ih =>
    unfold findByteAux at h
    intro j hj h1 h2
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte] at h
    cases hb : (s[i]'hi == b)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hji : j = i
      · subst hji; exact beq_eq_false_iff_ne.mp hb
      · exact ih (i + 1) h j hj (by omega) (by omega)
    · simp only [hb, ↓reduceIte] at h; cases h

private theorem findByteAux_none_of_all_ne (s : OdinString) (b : U8) (i rem : Nat)
    (hbound : i + rem ≤ s.size)
    (hne : ∀ j (hj : j < s.size), i ≤ j → j < i + rem → s[j]'hj ≠ b) :
    findByteAux s b i rem = none := by
  induction rem generalizing i with
  | zero => rfl
  | succ k ih =>
    unfold findByteAux
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte]
    have hneq : (s[i]'hi == b) = false := beq_eq_false_iff_ne.mpr (hne i hi (Nat.le_refl _) (by omega))
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    exact ih (i + 1) (by omega) (fun j hj h1 h2 => hne j hj (by omega) (by omega))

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

private theorem u8_lt_128_not_ge_128 {b : U8} (h : b < (128 : U8)) : ¬(b ≥ (128 : U8)) := by
  intro hge
  have h1 : b.toNat < 128 := h
  have h2 : 128 ≤ b.toNat := hge
  omega

private theorem u8_lt_128_ne {b c : U8} (hb : b < (128 : U8)) (hc : (128 : U8) ≤ c) : b ≠ c := by
  intro heq; rw [heq] at hb; exact u8_lt_128_not_ge_128 hb hc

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

private theorem trimLeft_ascii_step (s : OdinString) (i rem : Nat)
    (hi : i < s.size) (hsp : odinIsAsciiSpace (s[i]'hi) = true) :
    odinTrimLeftSpaceAux s i (rem + 1) = odinTrimLeftSpaceAux s (i + 1) rem := by
  conv => lhs; unfold odinTrimLeftSpaceAux
  rw [dite_eq_left hi]; dsimp only; rw [hsp]; simp only [↓reduceIte]

private theorem trimLeft_ascii_stop (s : OdinString) (i rem : Nat)
    (hi : i < s.size) (hsp : odinIsAsciiSpace (s[i]'hi) = false) (hu : s[i]'hi < (128 : U8)) :
    odinTrimLeftSpaceAux s i (rem + 1) = i := by
  unfold odinTrimLeftSpaceAux
  rw [dite_eq_left hi]; dsimp only; rw [hsp]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : i + 1 < s.size
  · rw [dite_eq_left h1, isSpace2_false_of_lt128_fst hu]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : i + 2 < s.size
    · rw [dite_eq_left h2, isSpace3_false_of_lt128_fst hu]; simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [dite_eq_right h2]
  · rw [dite_eq_right h1]

private theorem trimRight_ascii_step (s : OdinString) (lo hi rem : Nat)
    (hc : lo < hi ∧ hi ≤ s.size) (hsp : odinIsAsciiSpace (s[hi - 1]'(by omega)) = true) :
    odinTrimRightSpaceAux s lo hi (rem + 1) = odinTrimRightSpaceAux s lo (hi - 1) rem := by
  conv => lhs; unfold odinTrimRightSpaceAux
  rw [dite_eq_left hc]; dsimp only; rw [hsp]; simp only [↓reduceIte]

private theorem trimRight_ascii_stop (s : OdinString) (lo hi rem : Nat)
    (hc : lo < hi ∧ hi ≤ s.size) (hsp : odinIsAsciiSpace (s[hi - 1]'(by omega)) = false)
    (hu : s[hi - 1]'(by omega) < (128 : U8)) :
    odinTrimRightSpaceAux s lo hi (rem + 1) = hi := by
  unfold odinTrimRightSpaceAux
  rw [dite_eq_left hc]; dsimp only; rw [hsp]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : lo + 2 ≤ hi
  · rw [dite_eq_left h1, isSpace2_false_of_lt128_snd hu]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : lo + 3 ≤ hi
    · rw [dite_eq_left h2, isSpace3_false_of_lt128_thd hu]; simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [dite_eq_right h2]
  · rw [dite_eq_right h1]

private theorem trimSpace_id_of_endpoints (s : OdinString) (hpos : 0 < s.size)
    (h0a : odinIsAsciiSpace (s[0]'hpos) = false) (h0u : s[0]'hpos < (128 : U8))
    (hla : odinIsAsciiSpace (s[s.size - 1]'(by omega)) = false)
    (hlu : s[s.size - 1]'(by omega) < (128 : U8)) :
    odinStringTrimSpace s = s := by
  unfold odinStringTrimSpace
  dsimp only
  cases hsz : s.size with
  | zero => omega
  | succ m =>
    have hlo : odinTrimLeftSpaceAux s 0 (m + 1) = 0 :=
      trimLeft_ascii_stop s 0 m hpos h0a h0u
    rw [hlo]
    simp only [Nat.sub_zero]
    have hhi : odinTrimRightSpaceAux s 0 (m + 1) (m + 1) = m + 1 :=
      trimRight_ascii_stop s 0 (m + 1) m ⟨by omega, by omega⟩
        (by simpa [hsz] using hla) (by simpa [hsz] using hlu)
    rw [hhi, ← hsz]
    exact Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)

/-! ## 1. `xml_escape` Proofs -/

private def xmlEscapeBody (s : OdinString) : I64 → OdinString → Result (LoopStep OdinString OdinString) :=
  fun (i : I64) (__bst_3 : OdinString) => do
    let mut b : OdinString := __bst_3
    let __sw_4 : U8 := (← sliceGet s i)
    if (__sw_4 == (38 : U8)) then do
      b := b ++ (#[(38 : U8), 97, 109, 112, 59] : OdinString)
    else if (__sw_4 == (60 : U8)) then do
      b := b ++ (#[(38 : U8), 108, 116, 59] : OdinString)
    else if (__sw_4 == (62 : U8)) then do
      b := b ++ (#[(38 : U8), 103, 116, 59] : OdinString)
    else if (__sw_4 == (34 : U8)) then do
      b := b ++ (#[(38 : U8), 113, 117, 111, 116, 59] : OdinString)
    else if (__sw_4 == (39 : U8)) then do
      b := b ++ (#[(38 : U8), 97, 112, 111, 115, 59] : OdinString)
    else do
      b := b.push (← sliceGet s i)
    return LoopStep.cont b

private theorem array_push_eq_append_singleton {α : Type} (a : Array α) (x : α) :
    a.push x = a ++ #[x] := by
  apply Array.ext
  · simp [Array.size_push, Array.size_append]
  · intro i h1 h2
    by_cases hlt : i < a.size
    · rw [Array.getElem_push_lt hlt, Array.getElem_append_left hlt]
    · have heq : i = a.size := by simp [Array.size_push] at h1; omega
      subst heq
      rw [Array.getElem_push_eq, Array.getElem_append_right (Nat.le_refl _)]
      simp

private theorem rangeLoopNat_xml_escape (s : OdinString) (cur rem : Nat) (acc : OdinString)
    (hbound : cur + rem = s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    rangeLoopNat (cur : Int) rem acc (xmlEscapeBody s) =
      .ok (.done (xmlEscapeAux s cur acc rem)) := by
  induction rem generalizing cur acc with
  | zero => rfl
  | succ k ih =>
    unfold rangeLoopNat xmlEscapeAux
    have hcur_lt : cur < s.size := by omega
    have hto : (Int64.ofInt (cur : Int)).toInt = (cur : Int) := int64_toInt_ofInt_nat (by omega)
    simp only [hcur_lt, ↓reduceDIte]
    have hstep : xmlEscapeBody s (Int64.ofInt (cur : Int)) acc =
        .ok (.cont (acc ++ xmlEscapeByte (s[cur]'hcur_lt))) := by
      unfold xmlEscapeBody xmlEscapeByte
      rw [sliceGet_of_lt hto hcur_lt, result_bind_ok]
      dsimp only
      by_cases h38 : (s[cur]'hcur_lt == (38 : U8)) = true
      · rw [if_pos h38, if_pos h38]; rfl
      · rw [if_neg h38, if_neg h38]
        by_cases h60 : (s[cur]'hcur_lt == (60 : U8)) = true
        · rw [if_pos h60, if_pos h60]; rfl
        · rw [if_neg h60, if_neg h60]
          by_cases h62 : (s[cur]'hcur_lt == (62 : U8)) = true
          · rw [if_pos h62, if_pos h62]; rfl
          · rw [if_neg h62, if_neg h62]
            by_cases h34 : (s[cur]'hcur_lt == (34 : U8)) = true
            · rw [if_pos h34, if_pos h34]; rfl
            · rw [if_neg h34, if_neg h34]
              by_cases h39 : (s[cur]'hcur_lt == (39 : U8)) = true
              · rw [if_pos h39, if_pos h39]; rfl
              · rw [if_neg h39, if_neg h39]
                rw [result_bind_ok, array_push_eq_append_singleton]
                rfl
    rw [hstep, result_bind_ok]
    have hcast : (cur : Int) + 1 = ((cur + 1 : Nat) : Int) := by omega
    rw [hcast]
    exact ih (cur + 1) (acc ++ xmlEscapeByte (s[cur]'hcur_lt)) (by omega)

/-- Exact functional specification of `xml_escape`. -/
theorem xml_escape_spec (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    xml_escape s = .ok (xmlEscapeSpec s) := by
  have hrew : xml_escape s = (do
      let mut b : OdinString := #[]
      match ← rangeLoop (0 : I64) (← sliceLen s) b (xmlEscapeBody s) with
      | .ret r => return r
      | .done b' => b := b'
      return b) := rfl
  rw [hrew, sliceLen_of_size_le hmax, result_bind_ok]
  unfold rangeLoop
  have hto : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat hmax
  have h0 : (0 : I64).toInt = 0 := rfl
  by_cases hsz0 : s.size = 0
  · have hle : ¬((0 : I64).toInt < (Int64.ofInt (s.size : Int)).toInt) := by omega
    rw [h0] at hle ⊢
    simp only [hle, ↓reduceIte, result_bind_ok]
    unfold xmlEscapeSpec
    rw [hsz0]
    rfl
  · have hgt : (0 : I64).toInt < (Int64.ofInt (s.size : Int)).toInt := by omega
    rw [h0] at hgt ⊢
    simp only [hgt, ↓reduceIte]
    have hsteps : ((Int64.ofInt (s.size : Int)).toInt - 0).toNat = s.size := by omega
    rw [hsteps]
    have hloop := rangeLoopNat_xml_escape s 0 s.size #[] (by omega) hmax
    have h0' : ((0 : Nat) : Int) = 0 := rfl
    rw [h0'] at hloop
    rw [hloop, result_bind_ok]
    rfl

private theorem xmlEscapeByte_size_bounds (b : U8) :
    1 ≤ (xmlEscapeByte b).size ∧ (xmlEscapeByte b).size ≤ 6 := by
  unfold xmlEscapeByte
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · split
          · decide
          · simp

private theorem xmlEscapeAux_size_bounds (s : OdinString) (cur rem : Nat) (acc : OdinString)
    (hbound : cur + rem = s.size) :
    acc.size + rem ≤ (xmlEscapeAux s cur acc rem).size ∧
    (xmlEscapeAux s cur acc rem).size ≤ acc.size + 6 * rem := by
  induction rem generalizing cur acc with
  | zero =>
    unfold xmlEscapeAux
    omega
  | succ k ih =>
    unfold xmlEscapeAux
    have hc : cur < s.size := by omega
    simp only [hc, ↓reduceDIte]
    have ⟨hlo, hhi⟩ := xmlEscapeByte_size_bounds (s[cur]'hc)
    have ⟨ih1, ih2⟩ := ih (cur + 1) (acc ++ xmlEscapeByte (s[cur]'hc)) (by omega)
    rw [Array.size_append] at ih1 ih2
    omega

/-- Tight size bounds for `xml_escape`: `s.size ≤ out.size ≤ 6 * s.size`. -/
theorem xml_escape_size_bounds (s out : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt)
    (h : xml_escape s = .ok out) :
    s.size ≤ out.size ∧ out.size ≤ 6 * s.size := by
  rw [xml_escape_spec s hmax] at h
  have hout : out = xmlEscapeSpec s := (Result.ok.inj h).symm
  rw [hout]
  unfold xmlEscapeSpec
  have ⟨h1, h2⟩ := xmlEscapeAux_size_bounds s 0 s.size #[] (by omega)
  have h0 : (#[] : OdinString).size = 0 := rfl
  omega

private theorem no_raw_special_of_all (s : OdinString)
    (h : (s.extract 0 s.size).size = s.size) : True := trivial

private def noRawSpecialAll (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < s.size then
      let b := s[i]'h
      if b != (60 : U8) && b != (62 : U8) && b != (34 : U8) && b != (39 : U8) then
        noRawSpecialAll s (i + 1) rem
      else false
    else true

private theorem noRawSpecialAll_sound (s : OdinString) (i rem : Nat) (hbound : i + rem = s.size)
    (h : noRawSpecialAll s i rem = true) :
    ∀ j (hj : j < s.size), i ≤ j →
      s[j]'hj ≠ (60 : U8) ∧ s[j]'hj ≠ (62 : U8) ∧ s[j]'hj ≠ (34 : U8) ∧ s[j]'hj ≠ (39 : U8) := by
  induction rem generalizing i with
  | zero => intro j hj hle; omega
  | succ k ih =>
    unfold noRawSpecialAll at h
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte] at h
    cases hc : ((s[i]'hi != (60 : U8)) && (s[i]'hi != (62 : U8)) && (s[i]'hi != (34 : U8)) && (s[i]'hi != (39 : U8)))
    · rw [hc] at h; simp at h
    · rw [hc] at h; simp only [↓reduceIte] at h
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      intro j hj hle
      by_cases hji : j = i
      · subst hji; exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
      · exact ih (i + 1) (by omega) h j hj (by omega)

private theorem xmlEscapeByte_no_raw_special (b : U8) :
    ∀ i (hi : i < (xmlEscapeByte b).size),
      (xmlEscapeByte b)[i]'hi ≠ (60 : U8) ∧
      (xmlEscapeByte b)[i]'hi ≠ (62 : U8) ∧
      (xmlEscapeByte b)[i]'hi ≠ (34 : U8) ∧
      (xmlEscapeByte b)[i]'hi ≠ (39 : U8) := by
  unfold xmlEscapeByte
  by_cases h38 : (b == (38 : U8)) = true
  · rw [if_pos h38]; exact fun i hi => noRawSpecialAll_sound _ 0 5 rfl rfl i hi (Nat.zero_le _)
  · rw [if_neg h38]
    by_cases h60 : (b == (60 : U8)) = true
    · rw [if_pos h60]; exact fun i hi => noRawSpecialAll_sound _ 0 4 rfl rfl i hi (Nat.zero_le _)
    · rw [if_neg h60]
      by_cases h62 : (b == (62 : U8)) = true
      · rw [if_pos h62]; exact fun i hi => noRawSpecialAll_sound _ 0 4 rfl rfl i hi (Nat.zero_le _)
      · rw [if_neg h62]
        by_cases h34 : (b == (34 : U8)) = true
        · rw [if_pos h34]; exact fun i hi => noRawSpecialAll_sound _ 0 6 rfl rfl i hi (Nat.zero_le _)
        · rw [if_neg h34]
          by_cases h39 : (b == (39 : U8)) = true
          · rw [if_pos h39]; exact fun i hi => noRawSpecialAll_sound _ 0 6 rfl rfl i hi (Nat.zero_le _)
          · rw [if_neg h39]
            intro i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            have hget : (#[b] : OdinString)[0]'(by simp) = b := rfl
            rw [hget]
            exact ⟨beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h60),
                   beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h62),
                   beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h34),
                   beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h39)⟩

private theorem xmlEscapeAux_no_raw_special (s : OdinString) (cur rem : Nat) (acc : OdinString)
    (hbound : cur + rem = s.size)
    (hacc : ∀ i (hi : i < acc.size),
      acc[i]'hi ≠ (60 : U8) ∧ acc[i]'hi ≠ (62 : U8) ∧ acc[i]'hi ≠ (34 : U8) ∧ acc[i]'hi ≠ (39 : U8)) :
    ∀ i (hi : i < (xmlEscapeAux s cur acc rem).size),
      (xmlEscapeAux s cur acc rem)[i]'hi ≠ (60 : U8) ∧
      (xmlEscapeAux s cur acc rem)[i]'hi ≠ (62 : U8) ∧
      (xmlEscapeAux s cur acc rem)[i]'hi ≠ (34 : U8) ∧
      (xmlEscapeAux s cur acc rem)[i]'hi ≠ (39 : U8) := by
  induction rem generalizing cur acc with
  | zero => exact hacc
  | succ k ih =>
    unfold xmlEscapeAux
    have hc : cur < s.size := by omega
    simp only [hc, ↓reduceDIte]
    apply ih (cur + 1) (acc ++ xmlEscapeByte (s[cur]'hc)) (by omega)
    intro i hi
    by_cases hlt : i < acc.size
    · rw [Array.getElem_append_left hlt]
      exact hacc i hlt
    · rw [Array.getElem_append_right (by omega)]
      exact xmlEscapeByte_no_raw_special (s[cur]'hc) (i - acc.size) (by rw [Array.size_append] at hi; omega)

/-- Output safety of `xml_escape`: never emits raw `<`, `>`, `"`, or `'`. -/
theorem xml_escape_no_raw_special (s out : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt)
    (h : xml_escape s = .ok out) :
    ∀ i (hi : i < out.size),
      out[i]'hi ≠ (60 : U8) ∧ out[i]'hi ≠ (62 : U8) ∧ out[i]'hi ≠ (34 : U8) ∧ out[i]'hi ≠ (39 : U8) := by
  rw [xml_escape_spec s hmax] at h
  have hout : out = xmlEscapeSpec s := (Result.ok.inj h).symm
  rw [hout]
  unfold xmlEscapeSpec
  exact xmlEscapeAux_no_raw_special s 0 s.size #[] (by omega) (fun i hi => by simp at hi)

private theorem xmlEscapeAux_plain_id (s : OdinString) (cur rem : Nat) (acc : OdinString)
    (hbound : cur + rem = s.size)
    (hplain : ∀ j (hj : j < s.size), cur ≤ j → isXmlSpecialByte (s[j]'hj) = false) :
    xmlEscapeAux s cur acc rem = acc ++ s.extract cur s.size := by
  induction rem generalizing cur acc with
  | zero =>
    unfold xmlEscapeAux
    apply Array.ext
    · simp [Array.size_append, Array.size_extract]; omega
    · intro i h1 h2
      rw [Array.getElem_append_left h1]
  | succ k ih =>
    unfold xmlEscapeAux
    have hc : cur < s.size := by omega
    simp only [hc, ↓reduceDIte]
    have hsp := hplain cur hc (Nat.le_refl _)
    unfold isXmlSpecialByte at hsp
    simp only [Bool.or_eq_false_iff] at hsp
    have hbyte : xmlEscapeByte (s[cur]'hc) = #[s[cur]'hc] := by
      unfold xmlEscapeByte
      simp [hsp.1.1.1.1, hsp.1.1.1.2, hsp.1.1.2, hsp.1.2, hsp.2]
    rw [hbyte, ih (cur + 1) (acc ++ #[s[cur]'hc]) (by omega) (fun j hj hge => hplain j hj (by omega))]
    rw [Array.append_assoc]
    congr 1
    apply Array.ext
    · simp [Array.size_append, Array.size_extract]; omega
    · intro i h1 h2
      rw [Array.getElem_extract]
      by_cases hi0 : i = 0
      · subst hi0
        have hlt1 : 0 < (#[s[cur]'hc] : OdinString).size := by simp
        rw [Array.getElem_append_left hlt1]
        simp
      · rw [Array.getElem_append_right (by simp; omega)]
        have hsz1 : (#[s[cur]'hc] : OdinString).size = 1 := rfl
        simp only [hsz1]
        rw [Array.getElem_extract]
        congr 1; omega

/-- Identity of `xml_escape` on inputs containing no XML special bytes (`& < > " '`). -/
theorem xml_escape_plain_identity (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt)
    (hplain : ∀ i (hi : i < s.size), isXmlSpecialByte (s[i]'hi) = false) :
    xml_escape s = .ok s := by
  rw [xml_escape_spec s hmax]
  unfold xmlEscapeSpec
  rw [xmlEscapeAux_plain_id s 0 s.size #[] (by omega) (fun j hj _ => hplain j hj)]
  simp only [Array.empty_append]
  have hself : s.extract 0 s.size = s := Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
  rw [hself]

/-! ## 2. `xml_unescape` & Universal Round-Trip `xml_unescape (xml_escape s) = s` -/

/-- Fast-path identity: if `s` contains no `'&'`, `xml_unescape` returns `s` immediately for ANY `fuel` (including `0`). -/
theorem xml_unescape_no_amp_identity (fuel : Nat) (s : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt)
    (hno : ∀ i (hi : i < s.size), s[i]'hi ≠ (38 : U8)) :
    xml_unescape fuel s = .ok s := by
  unfold xml_unescape
  rw [odinStringIndexByte_eq_findByte s (38 : U8) hmax, result_bind_ok]
  have hnone : findByte s (38 : U8) = none :=
    findByteAux_none_of_all_ne s (38 : U8) 0 s.size (by omega) (fun j hj _ _ => hno j hj)
  rw [hnone]
  have hlt : ((-1 : I64) < (0 : I64)) := by decide
  simp only [hlt, ↓reduceIte]
  rfl

private def xmlUnescapeCond (s : OdinString) : (OdinString × I64) → Result Bool :=
  fun (__cst_9 : (OdinString × I64)) => do
    let (_, i) := __cst_9
    pure (decide (i < (← sliceLen s)))

private def xmlUnescapeBody (s : OdinString) :
    (OdinString × I64) → Result (LoopStep (OdinString × I64) OdinString) :=
  fun (__bst_10 : (OdinString × I64)) => do
    let (__bst_10_b, __bst_10_i) := __bst_10
    let mut b : OdinString := __bst_10_b
    let mut i : I64 := __bst_10_i
    if ((← sliceGet s i) == (38 : U8)) then do
      let __init_11 : I64 := (← odinStringIndexByte (← sliceSub s i (← sliceLen s)) (59 : U8))
      let mut semi : I64 := __init_11
      if (semi > (1 : I64)) then do
        let __init_12 : OdinString := (← sliceSub s (i + (1 : I64)) (i + semi))
        let __init_13 : OdinBool := true
        let mut ent : OdinString := __init_12
        let mut ok : OdinBool := __init_13
        let __sw_14 : OdinString := ent
        if (__sw_14 == (#[(97 : U8), 109, 112] : OdinString)) then do
          b := b.push (38 : U8)
        else if (__sw_14 == (#[(108 : U8), 116] : OdinString)) then do
          b := b.push (60 : U8)
        else if (__sw_14 == (#[(103 : U8), 116] : OdinString)) then do
          b := b.push (62 : U8)
        else if (__sw_14 == (#[(113 : U8), 117, 111, 116] : OdinString)) then do
          b := b.push (34 : U8)
        else if (__sw_14 == (#[(97 : U8), 112, 111, 115] : OdinString)) then do
          b := b.push (39 : U8)
        else do
          let __asgn_15 : OdinBool := false
          ok := __asgn_15
          if (← (if ((← sliceLen ent) > (1 : I64)) then (do pure ((← sliceGet ent (0 : I64)) == (35 : U8))) else pure false)) then do
            let __init_16 : OdinBool := (← (if ((← sliceLen ent) > (2 : I64)) then (do pure ((← (if ((← sliceGet ent (1 : I64)) == (120 : U8)) then pure true else (do pure ((← sliceGet ent (1 : I64)) == (88 : U8))))))) else pure false))
            let mut hex_m : OdinBool := __init_16
            let __init_17 : OdinString := (← (if hex_m then (do pure (← sliceSub ent (2 : I64) (← sliceLen ent))) else (do pure (← sliceSub ent (1 : I64) (← sliceLen ent)))))
            let mut digits : OdinString := __init_17
            if (← (if (← (if ((← sliceLen digits) > (0 : I64)) then (do pure ((← sliceGet digits (0 : I64)) != (43 : U8))) else pure false)) then (do pure (decide ((← odinStringIndexByte digits (95 : U8)) < (0 : I64)))) else pure false)) then do
              let __tup_18 := (← odinStrconvParseU64 digits (if hex_m then (16 : I64) else (10 : I64)))
              let mut code : U64 := __tup_18.1
              let mut pok : OdinBool := __tup_18.2
              if (((pok && (code > (0 : U64))) && (code <= (1114111 : U64))) && ((code < (55296 : U64)) || (code > (57343 : U64)))) then do
                let __tup_19 := odinUtf8EncodeRune (u64ToI32 code)
                let mut rbuf : (Vector U8 4) := __tup_19.1
                let mut rlen : I64 := __tup_19.2
                b := b ++ (← sliceSub rbuf.toArray (0 : I64) rlen)
                let __asgn_20 : OdinBool := true
                ok := __asgn_20
        if ok then do
          let __asgn_20 : I64 := (semi + (1 : I64))
          let __upd_21 : I64 := (i + __asgn_20)
          i := __upd_21
          return LoopStep.cont (b, i)
    b := b.push (← sliceGet s i)
    let __asgn_22 : I64 := (1 : I64)
    let __upd_23 : I64 := (i + __asgn_22)
    i := __upd_23
    return LoopStep.cont (b, i)

private theorem odinUtf8EncodeRune_len_bounds (r : I32) :
    1 ≤ (odinUtf8EncodeRune r).2.toInt ∧ (odinUtf8EncodeRune r).2.toInt ≤ 4 := by
  unfold odinUtf8EncodeRune
  dsimp only
  suffices h : ∀ c : UInt32,
      1 ≤ (if c ≤ (0x7F : UInt32) then (#v[c.toUInt8, (0 : UInt8), (0 : UInt8), (0 : UInt8)], (1 : Int64))
           else if c ≤ (0x7FF : UInt32) then
             (#v[(0xC0 : UInt8) ||| (c >>> (6 : UInt32)).toUInt8, (0x80 : UInt8) ||| (c.toUInt8 &&& (0x3F : UInt8)), (0 : UInt8), (0 : UInt8)], (2 : Int64))
           else if c ≤ (0xFFFF : UInt32) then
             (#v[(0xE0 : UInt8) ||| (c >>> (12 : UInt32)).toUInt8, (0x80 : UInt8) ||| ((c >>> (6 : UInt32)).toUInt8 &&& (0x3F : UInt8)), (0x80 : UInt8) ||| (c.toUInt8 &&& (0x3F : UInt8)), (0 : UInt8)], (3 : Int64))
           else
             (#v[(0xF0 : UInt8) ||| (c >>> (18 : UInt32)).toUInt8, (0x80 : UInt8) ||| ((c >>> (12 : UInt32)).toUInt8 &&& (0x3F : UInt8)), (0x80 : UInt8) ||| ((c >>> (6 : UInt32)).toUInt8 &&& (0x3F : UInt8)), (0x80 : UInt8) ||| (c.toUInt8 &&& (0x3F : UInt8))], (4 : Int64))).2.toInt ∧
      (if c ≤ (0x7F : UInt32) then (#v[c.toUInt8, (0 : UInt8), (0 : UInt8), (0 : UInt8)], (1 : Int64))
       else if c ≤ (0x7FF : UInt32) then
         (#v[(0xC0 : UInt8) ||| (c >>> (6 : UInt32)).toUInt8, (0x80 : UInt8) ||| (c.toUInt8 &&& (0x3F : UInt8)), (0 : UInt8), (0 : UInt8)], (2 : Int64))
       else if c ≤ (0xFFFF : UInt32) then
         (#v[(0xE0 : UInt8) ||| (c >>> (12 : UInt32)).toUInt8, (0x80 : UInt8) ||| ((c >>> (6 : UInt32)).toUInt8 &&& (0x3F : UInt8)), (0x80 : UInt8) ||| (c.toUInt8 &&& (0x3F : UInt8)), (0 : UInt8)], (3 : Int64))
       else
         (#v[(0xF0 : UInt8) ||| (c >>> (18 : UInt32)).toUInt8, (0x80 : UInt8) ||| ((c >>> (12 : UInt32)).toUInt8 &&& (0x3F : UInt8)), (0x80 : UInt8) ||| ((c >>> (6 : UInt32)).toUInt8 &&& (0x3F : UInt8)), (0x80 : UInt8) ||| (c.toUInt8 &&& (0x3F : UInt8))], (4 : Int64))).2.toInt ≤ 4 from h _
  intro c
  by_cases h1 : c ≤ (0x7F : UInt32)
  · simp only [h1, ↓reduceIte]; decide
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c ≤ (0x7FF : UInt32)
    · simp only [h2, ↓reduceIte]; decide
    · simp only [h2, ↓reduceIte]
      by_cases h3 : c ≤ (0xFFFF : UInt32)
      · simp only [h3, ↓reduceIte]; decide
      · simp only [h3, ↓reduceIte]; decide

private theorem xmlUnescapeBody_step (s acc : OdinString) (idx : Nat)
    (hlt : idx < s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    xmlUnescapeBody s (acc, Int64.ofInt (idx : Int)) =
      if s[idx]'hlt == (38 : U8) then
        match findByte (s.extract idx s.size) (59 : U8) with
        | some semi =>
          if semi > 1 then
            match decodeXmlEntity (s.extract (idx + 1) (idx + semi)) with
            | some rep => .ok (.cont (acc ++ rep, Int64.ofInt ((idx + semi + 1 : Nat) : Int)))
            | none => .ok (.cont (acc.push (s[idx]'hlt), Int64.ofInt ((idx + 1 : Nat) : Int)))
          else
            .ok (.cont (acc.push (s[idx]'hlt), Int64.ofInt ((idx + 1 : Nat) : Int)))
        | none => .ok (.cont (acc.push (s[idx]'hlt), Int64.ofInt ((idx + 1 : Nat) : Int)))
      else
        .ok (.cont (acc.push (s[idx]'hlt), Int64.ofInt ((idx + 1 : Nat) : Int))) := by
  unfold xmlUnescapeBody
  dsimp only
  have hto : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
  have hget := sliceGet_of_lt hto hlt
  have hadd1 : Int64.ofInt (idx : Int) + (1 : I64) = Int64.ofInt ((idx + 1 : Nat) : Int) :=
    int64_add_ofNat (a := idx) (b := 1) (by omega)
  rw [hget, result_bind_ok]
  cases h38 : (s[idx]'hlt == (38 : U8))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [result_bind_ok, hadd1]
    rfl
  · simp only [↓reduceIte]
    rw [sliceLen_of_size_le hmax, result_bind_ok, sliceSub_of_nat (by omega) (Nat.le_refl _) hmax, result_bind_ok]
    have hex_sz : (s.extract idx s.size).size = s.size - idx := by simp [Array.size_extract]
    have hex_max : ((s.extract idx s.size).size : Int) ≤ i64MaxInt := by omega
    rw [odinStringIndexByte_eq_findByte (s.extract idx s.size) (59 : U8) hex_max, result_bind_ok]
    cases hfb : findByte (s.extract idx s.size) (59 : U8) with
    | none =>
      have hnot : ¬((-1 : I64) > (1 : I64)) := by decide
      simp only [hnot, ↓reduceIte]
      rw [result_bind_ok, hadd1]
      rfl
    | some semi =>
      have ⟨_, hsemi_lt, _, _⟩ := findByteAux_some_props (s.extract idx s.size) (59 : U8) 0 (s.extract idx s.size).size semi (by omega) hfb
      have hsemi_to : (Int64.ofInt (semi : Int)).toInt = (semi : Int) := int64_toInt_ofInt_nat (by omega)
      by_cases hgt1 : semi > 1
      · have hgt1_i64 : Int64.ofInt (semi : Int) > (1 : I64) :=
          Int64.lt_iff_toInt_lt.mpr (by have h1 : (1 : I64).toInt = 1 := rfl; omega)
        simp only [hgt1, hgt1_i64, ↓reduceIte]
        have hadd_semi : Int64.ofInt (idx : Int) + Int64.ofInt (semi : Int) = Int64.ofInt ((idx + semi : Nat) : Int) :=
          int64_add_ofNat (by omega)
        have hsemi_p1 : Int64.ofInt (semi : Int) + (1 : I64) = Int64.ofInt ((semi + 1 : Nat) : Int) :=
          int64_add_ofNat (a := semi) (b := 1) (by omega)
        have hidx_adv : Int64.ofInt (idx : Int) + Int64.ofInt ((semi + 1 : Nat) : Int) = Int64.ofInt ((idx + semi + 1 : Nat) : Int) := by
          have h := int64_add_ofNat (a := idx) (b := semi + 1) (by omega)
          have heq : idx + (semi + 1) = idx + semi + 1 := by omega
          rw [heq] at h
          exact h
        rw [hadd1, hadd_semi, sliceSub_of_nat (by omega) (by omega) hmax, result_bind_ok]
        generalize hent_def : s.extract (idx + 1) (idx + semi) = ent
        have hent_sz : ent.size = semi - 1 := by rw [← hent_def, Array.size_extract]; omega
        have hent_max : (ent.size : Int) ≤ i64MaxInt := by omega
        unfold decodeXmlEntity
        by_cases hamp : (ent == #[(97 : U8), 109, 112]) = true
        · simp only [hamp, ↓reduceIte]
          rw [hsemi_p1, hidx_adv, array_push_eq_append_singleton]; rfl
        · simp only [hamp, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt_e : (ent == #[(108 : U8), 116]) = true
          · simp only [hlt_e, ↓reduceIte]
            rw [hsemi_p1, hidx_adv, array_push_eq_append_singleton]; rfl
          · simp only [hlt_e, Bool.false_eq_true, ↓reduceIte]
            by_cases hgt_e : (ent == #[(103 : U8), 116]) = true
            · simp only [hgt_e, ↓reduceIte]
              rw [hsemi_p1, hidx_adv, array_push_eq_append_singleton]; rfl
            · simp only [hgt_e, Bool.false_eq_true, ↓reduceIte]
              by_cases hquot : (ent == #[(113 : U8), 117, 111, 116]) = true
              · simp only [hquot, ↓reduceIte]
                rw [hsemi_p1, hidx_adv, array_push_eq_append_singleton]; rfl
              · simp only [hquot, Bool.false_eq_true, ↓reduceIte]
                by_cases hapos : (ent == #[(97 : U8), 112, 111, 115]) = true
                · simp only [hapos, ↓reduceIte]
                  rw [hsemi_p1, hidx_adv, array_push_eq_append_singleton]; rfl
                · simp only [hapos, Bool.false_eq_true, ↓reduceIte]
                  rw [sliceLen_of_size_le hent_max, result_bind_ok]
                  have hent_to : (Int64.ofInt (ent.size : Int)).toInt = (ent.size : Int) := int64_toInt_ofInt_nat hent_max
                  by_cases he1 : 1 < ent.size
                  · have he1_i64 : Int64.ofInt (ent.size : Int) > (1 : I64) :=
                      Int64.lt_iff_toInt_lt.mpr (by have h1 : (1 : I64).toInt = 1 := rfl; omega)
                    simp only [he1, he1_i64, ↓reduceDIte, ↓reduceIte]
                    rw [sliceGet_of_lt (idx := 0) rfl (by omega), result_bind_ok, result_pure_eq, result_bind_ok]
                    cases hhash : (ent[0]'(by omega) == (35 : U8))
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [result_bind_ok]; rfl
                    · simp only [↓reduceIte, result_pure_eq, result_bind_ok]
                      have hhex_eq :
                          (if Int64.ofInt (ent.size : Int) > (2 : I64) then
                            (do pure (← (if (← sliceGet ent (1 : I64)) == (120 : U8) then Result.ok true else do let b ← sliceGet ent (1 : I64); Result.ok (b == (88 : U8)))))
                          else Result.ok false) =
                          .ok (if h2 : 2 < ent.size then ent[1]'(by omega) == (120 : U8) || ent[1]'(by omega) == (88 : U8) else false) := by
                        by_cases he2 : 2 < ent.size
                        · have he2_i64 : Int64.ofInt (ent.size : Int) > (2 : I64) :=
                            Int64.lt_iff_toInt_lt.mpr (by have h2' : (2 : I64).toInt = 2 := rfl; omega)
                          simp only [he2, he2_i64, ↓reduceDIte, ↓reduceIte]
                          rw [sliceGet_of_lt (idx := 1) rfl (by omega), result_bind_ok]
                          cases hx : (ent[1]'(by omega) == (120 : U8))
                          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, result_bind_ok]
                          · simp only [↓reduceIte, Bool.true_or, result_bind_ok]
                        · have hne2 : ¬(Int64.ofInt (ent.size : Int) > (2 : I64)) := by
                            intro hlt2
                            have hlt2' := Int64.lt_iff_toInt_lt.mp hlt2
                            have h2' : (2 : I64).toInt = 2 := rfl; omega
                          simp only [he2, hne2, ↓reduceDIte, ↓reduceIte]
                      rw [hhex_eq, result_bind_ok]
                      have hhex_imp : (if h2 : 2 < ent.size then ent[1]'(by omega) == (120 : U8) || ent[1]'(by omega) == (88 : U8) else false) = true → 2 < ent.size := by
                        by_cases h2 : 2 < ent.size
                        · intro _; exact h2
                        · simp only [h2, ↓reduceDIte]; intro h; cases h
                      have hparse_finish : ∀ (numStr : OdinString) (bNat : Nat) (bI64 : I64),
                          (numStr.size : Int) ≤ i64MaxInt →
                          ((bNat = 16 ∧ bI64 = (16 : I64)) ∨ (bNat = 10 ∧ bI64 = (10 : I64))) →
                          (do
                            if (← (if (← (if ((← sliceLen numStr) > (0 : I64)) then (do pure ((← sliceGet numStr (0 : I64)) != (43 : U8))) else pure false)) then (do pure (decide ((← odinStringIndexByte numStr (95 : U8)) < (0 : I64)))) else pure false)) then do
                              let p ← odinStrconvParseU64 numStr bI64
                              if (((p.2 && decide (p.1 > (0 : U64))) && decide (p.1 ≤ (1114111 : U64))) && (decide (p.1 < (55296 : U64)) || decide (p.1 > (57343 : U64)))) = true then do
                                let sub ← sliceSub (odinUtf8EncodeRune (u64ToI32 p.1)).1.toArray (0 : I64) (odinUtf8EncodeRune (u64ToI32 p.1)).2
                                Result.ok (@LoopStep.cont (OdinString × I64) OdinString (acc ++ sub, Int64.ofInt (idx : Int) + (Int64.ofInt (semi : Int) + (1 : I64))))
                              else Result.ok (@LoopStep.cont (OdinString × I64) OdinString (acc.push (s[idx]'hlt), Int64.ofInt ((idx + 1 : Nat) : Int)))
                            else Result.ok (@LoopStep.cont (OdinString × I64) OdinString (acc.push (s[idx]'hlt), Int64.ofInt ((idx + 1 : Nat) : Int)))) =
                          (match
                            (if hns : 0 < numStr.size then
                               if numStr[0]'hns != (43 : U8) && (findByte numStr (95 : U8)).isNone then
                                 let (code, pok) := odinParseU64Loop numStr bNat 0 0 0 numStr.size
                                 if pok && isValidXmlCodepoint code then
                                   let (rbuf, rlen) := odinUtf8EncodeRune (u64ToI32 code)
                                   some (rbuf.toArray.extract 0 rlen.toInt.toNat)
                                 else none
                               else none
                             else none) with
                           | some rep => Result.ok (@LoopStep.cont (OdinString × I64) OdinString (acc ++ rep, Int64.ofInt ((idx + semi + 1 : Nat) : Int)))
                           | none => Result.ok (@LoopStep.cont (OdinString × I64) OdinString (acc.push (s[idx]'hlt), Int64.ofInt ((idx + 1 : Nat) : Int)))) := by
                        intro numStr bNat bI64 hns_max hb
                        rw [sliceLen_of_size_le hns_max, result_bind_ok]
                        have hns_to : (Int64.ofInt (numStr.size : Int)).toInt = (numStr.size : Int) := int64_toInt_ofInt_nat hns_max
                        by_cases hns : 0 < numStr.size
                        · have hgt0 : Int64.ofInt (numStr.size : Int) > (0 : I64) :=
                            Int64.lt_iff_toInt_lt.mpr (by have h0 : (0 : I64).toInt = 0 := rfl; omega)
                          simp only [hns, hgt0, ↓reduceDIte, ↓reduceIte]
                          rw [sliceGet_of_lt (idx := 0) rfl hns, result_bind_ok]
                          cases hplus : (numStr[0]'hns != (43 : U8))
                          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, result_pure_eq, result_bind_ok]
                          · simp only [↓reduceIte, Bool.true_and, result_pure_eq, result_bind_ok]
                            rw [odinStringIndexByte_eq_findByte numStr (95 : U8) hns_max, result_bind_ok]
                            cases hfb95 : findByte numStr (95 : U8) with
                            | some pos95 =>
                              have ⟨_, hpos_lt, _, _⟩ := findByteAux_some_props numStr (95 : U8) 0 numStr.size pos95 (by omega) hfb95
                              have hpos_to : (Int64.ofInt (pos95 : Int)).toInt = (pos95 : Int) := int64_toInt_ofInt_nat (by omega)
                              have hnotlt : ¬(Int64.ofInt (pos95 : Int) < (0 : I64)) := by
                                intro hlt0; have hlt0' := Int64.lt_iff_toInt_lt.mp hlt0; have h0 : (0 : I64).toInt = 0 := rfl; omega
                              simp only [Option.isNone_some, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
                            | none =>
                              have hltm1 : ((-1 : I64) < (0 : I64)) := by decide
                              simp only [Option.isNone_none, decide_eq_true hltm1, ↓reduceIte, result_pure_eq, result_bind_ok]
                              have hnot43 : (numStr[0]'hns == (43 : U8)) = false := by
                                cases h43 : (numStr[0]'hns == (43 : U8)) <;> simp [bne, h43] at hplus ⊢
                              have hns_ne0 : (numStr.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
                              have hparse : odinStrconvParseU64 numStr bI64 = .ok (odinParseU64Loop numStr bNat 0 0 0 numStr.size) := by
                                rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
                                  unfold odinStrconvParseU64
                                  dsimp only
                                  simp only [hns_ne0, Bool.false_eq_true, ↓reduceIte]
                                  by_cases h1lt : 1 < numStr.size
                                  · simp only [h1lt, ↓reduceDIte, hnot43, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; rfl
                                  · simp only [h1lt, ↓reduceDIte, Nat.sub_zero]; rfl)
                              rw [hparse, result_bind_ok]
                              generalize hp_def : odinParseU64Loop numStr bNat 0 0 0 numStr.size = parsed
                              cases hp_mk : parsed with
                              | mk code pok =>
                                dsimp only
                                unfold isValidXmlCodepoint
                                have hcond_eq : (((pok && decide (code > (0 : U64))) && decide (code ≤ (1114111 : U64))) && (decide (code < (55296 : U64)) || decide (code > (57343 : U64)))) =
                                    (pok && ((decide (code > (0 : U64)) && decide (code ≤ (1114111 : U64))) && (decide (code < (55296 : U64)) || decide (code > (57343 : U64))))) := by
                                  cases pok <;> simp
                                rw [hcond_eq]
                                cases hcond : (pok && ((decide (code > (0 : U64)) && decide (code ≤ (1114111 : U64))) && (decide (code < (55296 : U64)) || decide (code > (57343 : U64)))))
                                · simp only [Bool.false_eq_true, ↓reduceIte]
                                · simp only [↓reduceIte]
                                  have ⟨hr1, hr4⟩ := odinUtf8EncodeRune_len_bounds (u64ToI32 code)
                                  generalize hru_def : odinUtf8EncodeRune (u64ToI32 code) = enc
                                  rw [hru_def] at hr1 hr4
                                  cases enc with
                                  | mk rbuf rlen =>
                                    dsimp only at hr1 hr4 ⊢
                                    have hsub_r : sliceSub rbuf.toArray (0 : I64) rlen = .ok (rbuf.toArray.extract 0 rlen.toInt.toNat) := by
                                      unfold sliceSub
                                      have h0 : (0 : I64).toInt = 0 := rfl
                                      have hr_sz : rbuf.toArray.size = 4 := rbuf.size_toArray
                                      have h1 : ¬((0 : I64).toInt < 0) := by decide
                                      have h2 : ¬((0 : I64).toInt > rlen.toInt) := by omega
                                      have h3 : ¬(rlen.toInt.toNat > rbuf.toArray.size) := by omega
                                      simp only [h1, h2, h3, ↓reduceIte]
                                      rfl
                                    rw [hsub_r, result_bind_ok, hsemi_p1, hidx_adv]
                        · have hngt0 : ¬(Int64.ofInt (numStr.size : Int) > (0 : I64)) := by
                            intro hgt0; have hgt0' := Int64.lt_iff_toInt_lt.mp hgt0; have h0 : (0 : I64).toInt = 0 := rfl; omega
                          simp only [hns, hngt0, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, result_pure_eq, result_bind_ok]
                      by_cases hhex_t : (if h2 : 2 < ent.size then ent[1]'(by omega) == (120 : U8) || ent[1]'(by omega) == (88 : U8) else false) = true
                      · have he2 : 2 < ent.size := hhex_imp hhex_t
                        simp only [hhex_t, ↓reduceIte]
                        rw [show (2 : I64) = Int64.ofInt ((2 : Nat) : Int) from rfl,
                            sliceSub_of_nat (lo := 2) (hi := ent.size) (by omega) (Nat.le_refl _) hent_max,
                            result_bind_ok]
                        have hns_sz : ((ent.extract 2 ent.size).size : Int) ≤ i64MaxInt := by simp [Array.size_extract]; omega
                        exact hparse_finish (ent.extract 2 ent.size) 16 (16 : I64) hns_sz (Or.inl ⟨rfl, rfl⟩)
                      · simp only [hhex_t, Bool.false_eq_true, ↓reduceIte]
                        rw [show (1 : I64) = Int64.ofInt ((1 : Nat) : Int) from rfl,
                            sliceSub_of_nat (lo := 1) (hi := ent.size) (by omega) (Nat.le_refl _) hent_max,
                            result_bind_ok]
                        have hns_sz : ((ent.extract 1 ent.size).size : Int) ≤ i64MaxInt := by simp [Array.size_extract]; omega
                        exact hparse_finish (ent.extract 1 ent.size) 10 (10 : I64) hns_sz (Or.inr ⟨rfl, rfl⟩)
                  · have hne1 : ¬(Int64.ofInt (ent.size : Int) > (1 : I64)) := by
                      intro hlt1
                      have hlt1' := Int64.lt_iff_toInt_lt.mp hlt1
                      have h1 : (1 : I64).toInt = 1 := rfl; omega
                    simp only [he1, hne1, ↓reduceDIte, ↓reduceIte]
                    rw [result_pure_eq, result_bind_ok]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [result_bind_ok]; rfl
      · have hnot : ¬(Int64.ofInt (semi : Int) > (1 : I64)) := by
          intro hlt1
          have hlt1' := Int64.lt_iff_toInt_lt.mp hlt1
          have h1 : (1 : I64).toInt = 1 := rfl; omega
        simp only [hgt1, hnot, ↓reduceIte]
        rw [result_bind_ok, hadd1]; rfl

private theorem whileLoop_xml_unescape (s acc : OdinString) (idx fuel : Nat)
    (hle : idx ≤ s.size) (hfuel : s.size - idx + 1 ≤ fuel) (hmax : (s.size : Int) ≤ i64MaxInt) :
    whileLoop fuel (xmlUnescapeCond s) (xmlUnescapeBody s) (acc, Int64.ofInt (idx : Int)) =
      .ok (.done (xmlUnescapeLoopSpec s idx acc fuel, Int64.ofInt (s.size : Int))) := by
  induction fuel generalizing idx acc with
  | zero => omega
  | succ f ih =>
    unfold whileLoop xmlUnescapeLoopSpec
    by_cases hlt : idx < s.size
    · have hcond : xmlUnescapeCond s (acc, Int64.ofInt (idx : Int)) = .ok true := by
        unfold xmlUnescapeCond
        dsimp only
        rw [sliceLen_of_size_le hmax, result_bind_ok]
        have h1 : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
        have h2 : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat hmax
        have hlt_i64 : Int64.ofInt (idx : Int) < Int64.ofInt (s.size : Int) :=
          Int64.lt_iff_toInt_lt.mpr (by omega)
        simp only [decide_eq_true hlt_i64]; rfl
      rw [hcond, result_bind_ok]
      simp only [hlt, ↓reduceDIte, ↓reduceIte]
      rw [xmlUnescapeBody_step s acc idx hlt hmax]
      cases h38 : (s[idx]'hlt == (38 : U8))
      · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
        exact ih (acc.push (s[idx]'hlt)) (idx + 1) (by omega) (by omega)
      · simp only [↓reduceIte]
        cases hfb : findByte (s.extract idx s.size) (59 : U8) with
        | none =>
          rw [result_bind_ok]
          exact ih (acc.push (s[idx]'hlt)) (idx + 1) (by omega) (by omega)
        | some semi =>
          have ⟨_, hsemi_lt, _, _⟩ := findByteAux_some_props (s.extract idx s.size) (59 : U8) 0 (s.extract idx s.size).size semi (by omega) hfb
          have hex_sz : (s.extract idx s.size).size = s.size - idx := by simp [Array.size_extract]
          by_cases hgt1 : semi > 1
          · simp only [hgt1, ↓reduceIte]
            cases hdec : decodeXmlEntity (s.extract (idx + 1) (idx + semi)) with
            | none =>
              rw [result_bind_ok]
              exact ih (acc.push (s[idx]'hlt)) (idx + 1) (by omega) (by omega)
            | some rep =>
              rw [result_bind_ok]
              exact ih (acc ++ rep) (idx + semi + 1) (by omega) (by omega)
          · simp only [hgt1, ↓reduceIte, result_bind_ok]
            exact ih (acc.push (s[idx]'hlt)) (idx + 1) (by omega) (by omega)
    · have heq : idx = s.size := by omega
      subst heq
      have hcond : xmlUnescapeCond s (acc, Int64.ofInt (s.size : Int)) = .ok false := by
        unfold xmlUnescapeCond
        dsimp only
        rw [sliceLen_of_size_le hmax, result_bind_ok]
        have hnot : ¬(Int64.ofInt (s.size : Int) < Int64.ofInt (s.size : Int)) := by
          intro h; exact Int.lt_irrefl _ (Int64.lt_iff_toInt_lt.mp h)
        simp only [decide_eq_false hnot]; rfl
      rw [hcond, result_bind_ok]
      simp only [hlt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem xmlUnescapeLoopSpec_fuel_irrel (s acc : OdinString) (idx f1 f2 : Nat)
    (hle : idx ≤ s.size) (hf1 : s.size - idx ≤ f1) (hf2 : s.size - idx ≤ f2) :
    xmlUnescapeLoopSpec s idx acc f1 = xmlUnescapeLoopSpec s idx acc f2 := by
  induction f1 generalizing idx acc f2 with
  | zero =>
    have heq : idx = s.size := by omega
    subst heq
    unfold xmlUnescapeLoopSpec
    cases f2 with
    | zero => rfl
    | succ k => unfold xmlUnescapeLoopSpec; simp
  | succ k1 ih =>
    cases f2 with
    | zero =>
      have heq : idx = s.size := by omega
      subst heq
      unfold xmlUnescapeLoopSpec; simp
    | succ k2 =>
      unfold xmlUnescapeLoopSpec
      by_cases hlt : idx < s.size
      · simp only [hlt, ↓reduceDIte]
        cases h38 : (s[idx]'hlt == (38 : U8))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (acc.push (s[idx]'hlt)) (idx + 1) k2 (by omega) (by omega) (by omega)
        · simp only [↓reduceIte]
          cases hfb : findByte (s.extract idx s.size) (59 : U8) with
          | none => exact ih (acc.push (s[idx]'hlt)) (idx + 1) k2 (by omega) (by omega) (by omega)
          | some semi =>
            have ⟨_, hsemi_lt, _, _⟩ := findByteAux_some_props (s.extract idx s.size) (59 : U8) 0 (s.extract idx s.size).size semi (by omega) hfb
            have hex_sz : (s.extract idx s.size).size = s.size - idx := by rw [Array.size_extract]; omega
            by_cases hgt1 : semi > 1
            · simp only [hgt1, ↓reduceIte]
              cases decodeXmlEntity (s.extract (idx + 1) (idx + semi)) with
              | none => exact ih (acc.push (s[idx]'hlt)) (idx + 1) k2 (by omega) (by omega) (by omega)
              | some rep => exact ih (acc ++ rep) (idx + semi + 1) k2 (by omega) (by omega) (by omega)
            · simp only [hgt1, ↓reduceIte]
              exact ih (acc.push (s[idx]'hlt)) (idx + 1) k2 (by omega) (by omega) (by omega)
      · simp only [hlt, ↓reduceDIte]

/-- Universal termination, UB-freedom, and exact functional specification of `xml_unescape`. -/
theorem xml_unescape_exact (fuel : Nat) (s : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt) (hfuel : s.size + 1 ≤ fuel) :
    xml_unescape fuel s = .ok (xmlUnescapeSpec s) := by
  have hrew : xml_unescape fuel s = (do
      if (← odinStringIndexByte s (38 : U8)) < (0 : I64) then
        return s
      let mut b : OdinString := #[]
      let mut i : I64 := (0 : I64)
      match ← whileLoop fuel (xmlUnescapeCond s) (xmlUnescapeBody s) (b, i) with
      | .ret r => return r
      | .done st => b := st.1; i := st.2
      return b) := rfl
  rw [hrew, odinStringIndexByte_eq_findByte s (38 : U8) hmax, result_bind_ok]
  unfold xmlUnescapeSpec
  cases hfb : findByte s (38 : U8) with
  | none =>
    have hlt : ((-1 : I64) < (0 : I64)) := by decide
    simp only [hlt, ↓reduceIte]; rfl
  | some idx =>
    have ⟨_, hidx_lt, _, _⟩ := findByteAux_some_props s (38 : U8) 0 s.size idx (by omega) hfb
    have hidx_to : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
    have hnot : ¬(Int64.ofInt (idx : Int) < (0 : I64)) := by
      intro hlt
      have hlt' : (Int64.ofInt (idx : Int)).toInt < (0 : I64).toInt := Int64.lt_iff_toInt_lt.mp hlt
      have h0 : (0 : I64).toInt = 0 := rfl; omega
    simp only [hnot, ↓reduceIte]
    have hloop := whileLoop_xml_unescape s #[] 0 fuel (Nat.zero_le _) (by omega) hmax
    have h0_eq : (Int64.ofInt ((0 : Nat) : Int)) = (0 : I64) := rfl
    rw [h0_eq] at hloop
    rw [hloop, result_bind_ok]
    dsimp only
    rw [xmlUnescapeLoopSpec_fuel_irrel s #[] 0 fuel s.size (Nat.zero_le _) (by omega) (by omega)]
    rfl

private theorem xmlEscapeAux_append_left (s : OdinString) (cur rem : Nat) (a b : OdinString) :
    xmlEscapeAux s cur (a ++ b) rem = a ++ xmlEscapeAux s cur b rem := by
  induction rem generalizing cur b with
  | zero => rfl
  | succ k ih =>
    unfold xmlEscapeAux
    split
    · rw [Array.append_assoc, ih]
    · rfl

private theorem array_extract_middle {α : Type} (a b c : Array α) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  apply Array.ext
  · rw [Array.size_extract, Array.size_append, Array.size_append]; omega
  · intro i h1 h2
    rw [Array.getElem_extract]
    have hlt : a.size + i < (a ++ b).size := by rw [Array.size_append]; omega
    rw [Array.getElem_append_left hlt, Array.getElem_append_right (by omega)]
    congr 1; omega

private theorem array_extract_suffix {α : Type} (a b : Array α) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Array.ext
  · simp [Array.size_extract, Array.size_append]
  · intro i h1 h2
    rw [Array.getElem_extract]
    rw [Array.getElem_append_right (by omega)]
    congr 1; omega

private theorem whileLoop_succ {σ α : Type} (f : Nat) (cond : σ → Result Bool)
    (step : σ → Result (LoopStep σ α)) (s : σ) :
    whileLoop (f + 1) cond step s = do
      let c ← cond s
      if !c then return .done s
      match ← step s with
      | .cont s' => whileLoop f cond step s'
      | .brk s' => return .done s'
      | .ret r => return .ret r := rfl

private theorem whileLoop_unescape_escape_aux (s pref acc : OdinString) (cur rem fuel : Nat)
    (hbound : cur + rem = s.size)
    (hfuel : rem + 1 ≤ fuel)
    (hmax : ((pref ++ xmlEscapeAux s cur #[] rem).size : Int) ≤ i64MaxInt) :
    whileLoop fuel (xmlUnescapeCond (pref ++ xmlEscapeAux s cur #[] rem))
      (xmlUnescapeBody (pref ++ xmlEscapeAux s cur #[] rem))
      (acc, Int64.ofInt (pref.size : Int)) =
    .ok (.done (acc ++ s.extract cur s.size, Int64.ofInt ((pref ++ xmlEscapeAux s cur #[] rem).size : Int))) := by
  induction rem generalizing cur pref acc fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      unfold xmlEscapeAux at hmax ⊢
      have heq : cur = s.size := by omega
      subst heq
      have hsz_eq : (pref ++ #[]).size = pref.size := by simp
      have hcond : xmlUnescapeCond (pref ++ #[]) (acc, Int64.ofInt (pref.size : Int)) = .ok false := by
        unfold xmlUnescapeCond
        dsimp only
        rw [sliceLen_of_size_le hmax, result_bind_ok, hsz_eq]
        have hnot : ¬(Int64.ofInt (pref.size : Int) < Int64.ofInt (pref.size : Int)) := by
          intro h; exact Int.lt_irrefl _ (Int64.lt_iff_toInt_lt.mp h)
        simp only [decide_eq_false hnot]; rfl
      have hrest_empty : acc ++ s.extract s.size s.size = acc := by
        apply Array.ext
        · simp
        · intro i h1 h2; rw [Array.getElem_append_left h2]
      unfold whileLoop
      rw [hcond, result_bind_ok, hsz_eq, hrest_empty]
      rfl
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hc : cur < s.size := by omega
      have hstep_esc : xmlEscapeAux s cur #[] (k + 1) =
          xmlEscapeByte (s[cur]'hc) ++ xmlEscapeAux s (cur + 1) #[] k := by
        conv => lhs; unfold xmlEscapeAux
        simp only [hc, ↓reduceDIte, Array.empty_append]
        have h := xmlEscapeAux_append_left s (cur + 1) k (xmlEscapeByte (s[cur]'hc)) #[]
        simpa using h
      have hstr_eq : pref ++ xmlEscapeAux s cur #[] (k + 1) =
          (pref ++ xmlEscapeByte (s[cur]'hc)) ++ xmlEscapeAux s (cur + 1) #[] k := by
        rw [hstep_esc, Array.append_assoc]
      rw [hstr_eq] at hmax ⊢
      let str := (pref ++ xmlEscapeByte (s[cur]'hc)) ++ xmlEscapeAux s (cur + 1) #[] k
      have hstr_max : (str.size : Int) ≤ i64MaxInt := hmax
      have hbyte_pos : 1 ≤ (xmlEscapeByte (s[cur]'hc)).size := (xmlEscapeByte_size_bounds _).1
      have hpref_lt : pref.size < str.size := by
        show pref.size < ((pref ++ xmlEscapeByte (s[cur]'hc)) ++ xmlEscapeAux s (cur + 1) #[] k).size
        rw [Array.size_append, Array.size_append]; omega
      have hcond : xmlUnescapeCond str (acc, Int64.ofInt (pref.size : Int)) = .ok true := by
        unfold xmlUnescapeCond
        dsimp only
        rw [sliceLen_of_size_le hstr_max, result_bind_ok]
        have h1 : (Int64.ofInt (pref.size : Int)).toInt = (pref.size : Int) := int64_toInt_ofInt_nat (by omega)
        have h2 : (Int64.ofInt (str.size : Int)).toInt = (str.size : Int) := int64_toInt_ofInt_nat hstr_max
        have hlt_i64 : Int64.ofInt (pref.size : Int) < Int64.ofInt (str.size : Int) :=
          Int64.lt_iff_toInt_lt.mpr (by omega)
        rw [decide_eq_true hlt_i64]; rfl
      rw [whileLoop_succ, hcond, result_bind_ok]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [xmlUnescapeBody_step str acc pref.size hpref_lt hstr_max]
      -- Helper to close each entity case cleanly:
      have htail_eq : ∀ b : U8, b = s[cur]'hc →
          acc.push b ++ s.extract (cur + 1) s.size = acc ++ s.extract cur s.size := by
        intro b hb
        rw [array_push_eq_append_singleton, Array.append_assoc]
        congr 1
        apply Array.ext
        · simp [Array.size_append, Array.size_extract]; omega
        · intro i h1 h2
          rw [Array.getElem_extract]
          by_cases hi0 : i = 0
          · subst hi0
            have hlt1 : 0 < (#[b] : OdinString).size := by simp
            rw [Array.getElem_append_left hlt1]
            simpa using hb
          · rw [Array.getElem_append_right (by simp; omega)]
            have hsz1 : (#[b] : OdinString).size = 1 := rfl
            simp only [hsz1]
            rw [Array.getElem_extract]
            congr 1; omega
      have hget_pref : str[pref.size]'hpref_lt = (xmlEscapeByte (s[cur]'hc))[0]'(by omega) := by
        show ((pref ++ xmlEscapeByte (s[cur]'hc)) ++ xmlEscapeAux s (cur + 1) #[] k)[pref.size]'hpref_lt = _
        rw [Array.getElem_append_left (by rw [Array.size_append]; omega)]
        rw [Array.getElem_append_right (Nat.le_refl _)]
        simp
      have h_entity_step : ∀ (entBytes : OdinString) (semi : Nat),
          xmlEscapeByte (s[cur]'hc) = entBytes →
          (hsz : entBytes.size = semi + 1) →
          semi > 1 →
          entBytes[0]'(by omega) = (38 : U8) →
          entBytes[semi]'(by omega) = (59 : U8) →
          (∀ j (hj : j < entBytes.size), j < semi → entBytes[j]'hj ≠ (59 : U8)) →
          decodeXmlEntity (entBytes.extract 1 semi) = some #[s[cur]'hc] →
          (if str[pref.size]'hpref_lt == (38 : U8) then
            match findByte (str.extract pref.size str.size) (59 : U8) with
            | some semi' =>
              if semi' > 1 then
                match decodeXmlEntity (str.extract (pref.size + 1) (pref.size + semi')) with
                | some rep => Result.ok (@LoopStep.cont (OdinString × I64) OdinString (acc ++ rep, Int64.ofInt ((pref.size + semi' + 1 : Nat) : Int)))
                | none => Result.ok (@LoopStep.cont (OdinString × I64) OdinString (acc.push (str[pref.size]'hpref_lt), Int64.ofInt ((pref.size + 1 : Nat) : Int)))
              else Result.ok (@LoopStep.cont (OdinString × I64) OdinString (acc.push (str[pref.size]'hpref_lt), Int64.ofInt ((pref.size + 1 : Nat) : Int)))
            | none => Result.ok (@LoopStep.cont (OdinString × I64) OdinString (acc.push (str[pref.size]'hpref_lt), Int64.ofInt ((pref.size + 1 : Nat) : Int)))
           else Result.ok (@LoopStep.cont (OdinString × I64) OdinString (acc.push (str[pref.size]'hpref_lt), Int64.ofInt ((pref.size + 1 : Nat) : Int)))) =
          Result.ok (@LoopStep.cont (OdinString × I64) OdinString (acc ++ #[s[cur]'hc], Int64.ofInt (((pref ++ xmlEscapeByte (s[cur]'hc)).size : Nat) : Int))) := by
        intro entBytes semi hent_eq hsz_e hgt1 h0 hsemi hprev hdec
        have hstr0 : str[pref.size]'hpref_lt = (38 : U8) := by
          rw [hget_pref]; simpa [hent_eq] using h0
        have h38t : (str[pref.size]'hpref_lt == (38 : U8)) = true := beq_iff_eq.mpr hstr0
        have hex_str : str.extract pref.size str.size = entBytes ++ xmlEscapeAux s (cur + 1) #[] k := by
          have h1 : str = pref ++ (entBytes ++ xmlEscapeAux s (cur + 1) #[] k) := by
            simp only [str, hent_eq, Array.append_assoc]
          rw [h1]
          exact array_extract_suffix pref (entBytes ++ xmlEscapeAux s (cur + 1) #[] k)
        have hfb_semi : findByte (str.extract pref.size str.size) (59 : U8) = some semi := by
          rw [hex_str]
          unfold findByte
          have hsz_t : semi < (entBytes ++ xmlEscapeAux s (cur + 1) #[] k).size := by
            rw [Array.size_append]; omega
          have hat_s : (entBytes ++ xmlEscapeAux s (cur + 1) #[] k)[semi]'hsz_t = (59 : U8) := by
            rw [Array.getElem_append_left (by omega)]
            exact hsemi
          apply findByteAux_of_first _ (59 : U8) 0 _ semi (Nat.zero_le _) (by omega) hsz_t hat_s
          intro j hj _ hjlt
          rw [Array.getElem_append_left (by omega)]
          exact hprev j (by omega) hjlt
        have hstr_sz : pref.size + entBytes.size ≤ str.size := by
          show pref.size + entBytes.size ≤ ((pref ++ xmlEscapeByte (s[cur]'hc)) ++ xmlEscapeAux s (cur + 1) #[] k).size
          rw [Array.size_append, Array.size_append, hent_eq]; omega
        have hent_sub : str.extract (pref.size + 1) (pref.size + semi) = entBytes.extract 1 semi := by
          apply Array.ext
          · simp [Array.size_extract]; omega
          · intro j hj1 hj2
            rw [Array.getElem_extract, Array.getElem_extract]
            have hlt_j : 1 + j < entBytes.size := by simp [Array.size_extract] at hj2; omega
            have h1 : str = pref ++ (entBytes ++ xmlEscapeAux s (cur + 1) #[] k) := by
              simp only [str, hent_eq, Array.append_assoc]
            have hidx_eq : pref.size + 1 + j = pref.size + (1 + j) := by omega
            have hget_s : str[pref.size + 1 + j]'(by simp [Array.size_extract] at hj1; omega) =
                (pref ++ (entBytes ++ xmlEscapeAux s (cur + 1) #[] k))[pref.size + (1 + j)]'(by rw [← h1]; simp [Array.size_extract] at hj1; omega) := by
              simp [h1, hidx_eq]
            rw [hget_s, Array.getElem_append_right (by omega)]
            have hsub_eq : pref.size + (1 + j) - pref.size = 1 + j := by omega
            have hget_e : (entBytes ++ xmlEscapeAux s (cur + 1) #[] k)[pref.size + (1 + j) - pref.size]'(by rw [Array.size_append]; omega) =
                entBytes[1 + j]'hlt_j := by
              rw [Array.getElem_append_left (by omega)]
              congr 1
            exact hget_e
        simp only [h38t, ↓reduceIte, hfb_semi, hgt1, hent_sub, hdec]
        have hpref_sz_eq : pref.size + semi + 1 = (pref ++ xmlEscapeByte (s[cur]'hc)).size := by
          rw [Array.size_append, hent_eq, hsz_e]; omega
        rw [hpref_sz_eq]
      have hne_lt : ∀ (a : OdinString) (k : Nat), findByteAux a (59 : U8) 0 k = none →
          ∀ j (hj : j < a.size), j < k → a[j]'hj ≠ (59 : U8) := by
        intro a k hf
        have hgen : ∀ i rem, findByteAux a (59 : U8) i rem = none →
            ∀ j (hj : j < a.size), i ≤ j → j < i + rem → a[j]'hj ≠ (59 : U8) := by
          intro i rem
          induction rem generalizing i with
          | zero => intro _ j _ h1 h2; omega
          | succ m ih =>
            intro hfn j hj h1 h2
            unfold findByteAux at hfn
            have hi : i < a.size := by omega
            simp only [hi, ↓reduceDIte] at hfn
            cases heq : (a[i]'hi == (59 : U8))
            · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hfn
              by_cases hji : j = i
              · subst hji; exact beq_eq_false_iff_ne.mp heq
              · exact ih (i + 1) hfn j hj (by omega) (by omega)
            · simp only [heq, ↓reduceIte] at hfn; cases hfn
        intro j hj hlt
        exact hgen 0 k hf j hj (Nat.zero_le _) (by omega)
      by_cases h38 : s[cur]'hc = (38 : U8)
      · rw [h_entity_step #[38, 97, 109, 112, 59] 4
          (by unfold xmlEscapeByte; simp [h38]) rfl (by decide) rfl rfl
          (hne_lt #[38, 97, 109, 112, 59] 4 (by decide))
          (by rw [h38]; rfl), result_bind_ok]
        dsimp only
        have hih := ih (pref ++ xmlEscapeByte (s[cur]'hc)) (acc ++ #[s[cur]'hc]) (cur + 1) f (by omega) (by omega) hmax
        rw [hih, ← array_push_eq_append_singleton, htail_eq (s[cur]'hc) rfl]
      · by_cases h60 : s[cur]'hc = (60 : U8)
        · rw [h_entity_step #[38, 108, 116, 59] 3
            (by unfold xmlEscapeByte; simp [h60]) rfl (by decide) rfl rfl
            (hne_lt #[38, 108, 116, 59] 3 (by decide))
            (by rw [h60]; rfl), result_bind_ok]
          dsimp only
          have hih := ih (pref ++ xmlEscapeByte (s[cur]'hc)) (acc ++ #[s[cur]'hc]) (cur + 1) f (by omega) (by omega) hmax
          rw [hih, ← array_push_eq_append_singleton, htail_eq (s[cur]'hc) rfl]
        · by_cases h62 : s[cur]'hc = (62 : U8)
          · rw [h_entity_step #[38, 103, 116, 59] 3
              (by unfold xmlEscapeByte; simp [h62]) rfl (by decide) rfl rfl
              (hne_lt #[38, 103, 116, 59] 3 (by decide))
              (by rw [h62]; rfl), result_bind_ok]
            dsimp only
            have hih := ih (pref ++ xmlEscapeByte (s[cur]'hc)) (acc ++ #[s[cur]'hc]) (cur + 1) f (by omega) (by omega) hmax
            rw [hih, ← array_push_eq_append_singleton, htail_eq (s[cur]'hc) rfl]
          · by_cases h34 : s[cur]'hc = (34 : U8)
            · rw [h_entity_step #[38, 113, 117, 111, 116, 59] 5
                (by unfold xmlEscapeByte; simp [h34]) rfl (by decide) rfl rfl
                (hne_lt #[38, 113, 117, 111, 116, 59] 5 (by decide))
                (by rw [h34]; rfl), result_bind_ok]
              dsimp only
              have hih := ih (pref ++ xmlEscapeByte (s[cur]'hc)) (acc ++ #[s[cur]'hc]) (cur + 1) f (by omega) (by omega) hmax
              rw [hih, ← array_push_eq_append_singleton, htail_eq (s[cur]'hc) rfl]
            · by_cases h39 : s[cur]'hc = (39 : U8)
              · rw [h_entity_step #[38, 97, 112, 111, 115, 59] 5
                  (by unfold xmlEscapeByte; simp [h39]) rfl (by decide) rfl rfl
                  (hne_lt #[38, 97, 112, 111, 115, 59] 5 (by decide))
                  (by rw [h39]; rfl), result_bind_ok]
                dsimp only
                have hih := ih (pref ++ xmlEscapeByte (s[cur]'hc)) (acc ++ #[s[cur]'hc]) (cur + 1) f (by omega) (by omega) hmax
                rw [hih, ← array_push_eq_append_singleton, htail_eq (s[cur]'hc) rfl]
              · -- Non-special byte: `xmlEscapeByte = #[b]` with `b ≠ 38`.
                have hbyte : xmlEscapeByte (s[cur]'hc) = #[s[cur]'hc] := by
                  unfold xmlEscapeByte
                  simp [beq_eq_false_iff_ne.mpr h38, beq_eq_false_iff_ne.mpr h60,
                        beq_eq_false_iff_ne.mpr h62, beq_eq_false_iff_ne.mpr h34,
                        beq_eq_false_iff_ne.mpr h39]
                have hstr0 : str[pref.size]'hpref_lt = s[cur]'hc := by
                  rw [hget_pref]; simp [hbyte]
                have h38f : (str[pref.size]'hpref_lt == (38 : U8)) = false := by
                  rw [hstr0]; exact beq_eq_false_iff_ne.mpr h38
                rw [h38f]
                simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, hstr0]
                have hpref_sz_eq : pref.size + 1 = (pref ++ xmlEscapeByte (s[cur]'hc)).size := by
                  rw [Array.size_append, hbyte]; rfl
                rw [hpref_sz_eq]
                have hih := ih (pref ++ xmlEscapeByte (s[cur]'hc)) (acc.push (s[cur]'hc)) (cur + 1) f (by omega) (by omega) hmax
                rw [hih, htail_eq (s[cur]'hc) rfl]

private def noByteAll (s : OdinString) (b : U8) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h != b then noByteAll s b (i + 1) rem else false
    else true

private theorem noByteAll_sound (s : OdinString) (b : U8) (i rem : Nat) (hbound : i + rem = s.size)
    (h : noByteAll s b i rem = true) :
    ∀ j (hj : j < s.size), i ≤ j → j < i + rem → s[j]'hj ≠ b := by
  induction rem generalizing i with
  | zero => intro j hj h1 h2; omega
  | succ k ih =>
    unfold noByteAll at h
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte] at h
    cases hc : (s[i]'hi != b)
    · rw [hc] at h; simp at h
    · rw [hc] at h; simp only [↓reduceIte] at h
      intro j hj h1 h2
      by_cases hji : j = i
      · subst hji; exact bne_iff_ne.mp hc
      · exact ih (i + 1) (by omega) h j hj (by omega) (by omega)

/-- Universal round-trip theorem: for EVERY byte string `s` (even containing `&amp;`, numeric
    entities, quotes, angle brackets, or arbitrary bytes) and any `fuel ≥ s.size + 1`,
    `xml_unescape fuel (xml_escape s) = s`. -/
theorem xml_unescape_xml_escape_roundtrip (fuel : Nat) (s esc : OdinString)
    (hmax : (6 * s.size : Int) ≤ i64MaxInt) (hfuel : s.size + 1 ≤ fuel)
    (hesc : xml_escape s = .ok esc) :
    xml_unescape fuel esc = .ok s := by
  have hs_max : (s.size : Int) ≤ i64MaxInt := by omega
  have ⟨_, hesc_hi⟩ := xml_escape_size_bounds s esc hs_max hesc
  have hesc_max : (esc.size : Int) ≤ i64MaxInt := by omega
  have hesc_eq : esc = xmlEscapeSpec s := by
    rw [xml_escape_spec s hs_max] at hesc
    exact (Result.ok.inj hesc).symm
  subst hesc_eq
  have hrew : xml_unescape fuel (xmlEscapeSpec s) = (do
      if (← odinStringIndexByte (xmlEscapeSpec s) (38 : U8)) < (0 : I64) then
        return (xmlEscapeSpec s)
      let mut b : OdinString := #[]
      let mut i : I64 := (0 : I64)
      match ← whileLoop fuel (xmlUnescapeCond (xmlEscapeSpec s)) (xmlUnescapeBody (xmlEscapeSpec s)) (b, i) with
      | .ret r => return r
      | .done st => b := st.1; i := st.2
      return b) := rfl
  rw [hrew, odinStringIndexByte_eq_findByte (xmlEscapeSpec s) (38 : U8) hesc_max, result_bind_ok]
  cases hfb : findByte (xmlEscapeSpec s) (38 : U8) with
  | none =>
    have hlt : ((-1 : I64) < (0 : I64)) := by decide
    simp only [hlt, ↓reduceIte]
    have hplain : ∀ j (hj : j < s.size), isXmlSpecialByte (s[j]'hj) = false := by
      intro j hj
      cases hsp : isXmlSpecialByte (s[j]'hj)
      · rfl
      · exfalso
        have hhas38 : ∀ cur rem acc, cur + rem = s.size →
            (∃ (k : Nat) (hk : k < s.size), cur ≤ k ∧ isXmlSpecialByte (s[k]'hk) = true) →
            ∃ (m : Nat) (hm : m < (xmlEscapeAux s cur acc rem).size),
              (xmlEscapeAux s cur acc rem)[m]'hm = (38 : U8) := by
          intro cur rem
          induction rem generalizing cur with
          | zero => intro acc hb ⟨k, hk, hge, _⟩; omega
          | succ r ih =>
            intro acc hb ⟨k, hk, hge, hsk⟩
            unfold xmlEscapeAux
            have hc : cur < s.size := by omega
            simp only [hc, ↓reduceDIte]
            by_cases hkc : k = cur
            · subst hkc
              have hkb : 1 ≤ (xmlEscapeByte (s[k]'hc)).size := (xmlEscapeByte_size_bounds (s[k]'hc)).1
              have h38_at : (xmlEscapeByte (s[k]'hc))[0]'(by omega) = (38 : U8) := by
                unfold isXmlSpecialByte at hsk
                simp only [Bool.or_eq_true, beq_iff_eq] at hsk
                unfold xmlEscapeByte
                rcases hsk with (((h | h) | h) | h) | h <;> simp [h]
              have hpref_app := xmlEscapeAux_append_left s (k + 1) r (acc ++ xmlEscapeByte (s[k]'hc)) #[]
              have hfull : xmlEscapeAux s (k + 1) (acc ++ xmlEscapeByte (s[k]'hc)) r =
                  (acc ++ xmlEscapeByte (s[k]'hc)) ++ xmlEscapeAux s (k + 1) #[] r := by
                simpa using hpref_app
              have hpos_m : acc.size < ((acc ++ xmlEscapeByte (s[k]'hc)) ++ xmlEscapeAux s (k + 1) #[] r).size := by
                rw [Array.size_append, Array.size_append]; omega
              have hval : ((acc ++ xmlEscapeByte (s[k]'hc)) ++ xmlEscapeAux s (k + 1) #[] r)[acc.size]'hpos_m = (38 : U8) := by
                rw [Array.getElem_append_left (by rw [Array.size_append]; omega)]
                rw [Array.getElem_append_right (Nat.le_refl _)]
                simpa using h38_at
              refine ⟨acc.size, ?_, ?_⟩
              · rw [hfull]; exact hpos_m
              · simpa [hfull] using hval
            · exact ih (cur + 1) (acc ++ xmlEscapeByte (s[cur]'hc)) (by omega) ⟨k, hk, by omega, hsk⟩
        have ⟨m, hm, hm38⟩ := hhas38 0 s.size #[] (by omega) ⟨j, hj, Nat.zero_le _, hsp⟩
        have hfind_not_none : ∀ t i rem, i + rem = t.size →
            (∃ (m : Nat) (hm : m < t.size), i ≤ m ∧ t[m]'hm = (38 : U8)) →
            findByteAux t (38 : U8) i rem ≠ none := by
          intro t i rem
          induction rem generalizing i with
          | zero => intro hb ⟨m, hm, hge, _⟩; omega
          | succ r ih =>
            intro hb ⟨m, hm, hge, hm38'⟩
            unfold findByteAux
            have hi : i < t.size := by omega
            simp only [hi, ↓reduceDIte]
            cases hEq : (t[i]'hi == (38 : U8))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hne : m ≠ i := by
                intro heq; subst heq
                have := beq_iff_eq.mpr hm38'
                rw [hEq] at this; exact Bool.false_ne_true this
              exact ih (i + 1) (by omega) ⟨m, hm, by omega, hm38'⟩
            · simp
        exact hfind_not_none (xmlEscapeSpec s) 0 (xmlEscapeSpec s).size (by omega) ⟨m, hm, Nat.zero_le _, hm38⟩ hfb
    have hid := xml_escape_plain_identity s hs_max hplain
    rw [xml_escape_spec s hs_max] at hid
    exact hid
  | some idx =>
    have ⟨_, hidx_lt, _, _⟩ := findByteAux_some_props (xmlEscapeSpec s) (38 : U8) 0 (xmlEscapeSpec s).size idx (by omega) hfb
    have hidx_to : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
    have hnot : ¬(Int64.ofInt (idx : Int) < (0 : I64)) := by
      intro hlt
      have hlt' : (Int64.ofInt (idx : Int)).toInt < (0 : I64).toInt := Int64.lt_iff_toInt_lt.mp hlt
      have h0 : (0 : I64).toInt = 0 := rfl; omega
    simp only [hnot, ↓reduceIte]
    have hloop := whileLoop_unescape_escape_aux s #[] #[] 0 s.size fuel (by omega) hfuel (by simpa [xmlEscapeSpec] using hesc_max)
    have hstr_id : #[] ++ xmlEscapeAux s 0 #[] s.size = xmlEscapeSpec s := by
      simp [xmlEscapeSpec]
    have hsz0 : (#[] : OdinString).size = 0 := rfl
    have hres_id : #[] ++ s.extract 0 s.size = s := by
      simp only [Array.empty_append]
      exact Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
    rw [hstr_id, hsz0, hres_id] at hloop
    have h0_eq : (Int64.ofInt ((0 : Nat) : Int)) = (0 : I64) := rfl
    rw [h0_eq] at hloop
    rw [hloop, result_bind_ok]
    rfl

private theorem unescapeLoop_step_entity (s acc rep : OdinString) (i semi fuel : Nat)
    (hlt : i < s.size) (h38 : s[i]'hlt = (38 : U8))
    (hfb : findByte (s.extract i s.size) (59 : U8) = some semi) (hgt1 : semi > 1)
    (hdec : decodeXmlEntity (s.extract (i + 1) (i + semi)) = some rep) :
    xmlUnescapeLoopSpec s i acc (fuel + 1) = xmlUnescapeLoopSpec s (i + semi + 1) (acc ++ rep) fuel := by
  conv => lhs; unfold xmlUnescapeLoopSpec
  rw [dite_eq_left hlt, h38]
  simp only [beq_self_eq_true, ↓reduceIte, hfb, hgt1, hdec]

private theorem unescapeLoop_step_lit (s acc : OdinString) (i fuel : Nat)
    (hlt : i < s.size)
    (hnot : s[i]'hlt ≠ (38 : U8) ∨
            (∃ semi, findByte (s.extract i s.size) (59 : U8) = some semi ∧ semi > 1 ∧
              decodeXmlEntity (s.extract (i + 1) (i + semi)) = none)) :
    xmlUnescapeLoopSpec s i acc (fuel + 1) = xmlUnescapeLoopSpec s (i + 1) (acc.push (s[i]'hlt)) fuel := by
  conv => lhs; unfold xmlUnescapeLoopSpec
  rw [dite_eq_left hlt]
  rcases hnot with hne | ⟨semi, hfb, hgt1, hdec⟩
  · have hf : (s[i]'hlt == (38 : U8)) = false := beq_eq_false_iff_ne.mpr hne
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
  · cases h38 : (s[i]'hlt == (38 : U8))
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, hfb, hgt1, hdec]

private theorem vec_escape_all_special : xml_escape vecAllSpecial = .ok vecAllSpecialEsc := by
  rw [xml_escape_spec _ (by decide)]; decide

private theorem vec_unescape_all_special : xml_unescape 32 vecAllSpecialEsc = .ok vecAllSpecial := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]; decide

private theorem decodeXmlEntity_num_eq (ent numStr : OdinString) (hex_m : Bool) (base : Nat)
    (code : U64) (rbuf : Vector U8 4) (rlen : I64) (out : OdinString)
    (h1 : 1 < ent.size)
    (hnot : (ent == #[97, 109, 112]) = false ∧ (ent == #[108, 116]) = false ∧
            (ent == #[103, 116]) = false ∧ (ent == #[113, 117, 111, 116]) = false ∧
            (ent == #[97, 112, 111, 115]) = false)
    (hhash : ent[0]'(by omega) = (35 : U8))
    (hhex : (if _h2 : 2 < ent.size then ent[1]'(by omega) == (120 : U8) || ent[1]'(by omega) == (88 : U8) else false) = hex_m)
    (hnum : (if hex_m then ent.extract 2 ent.size else ent.extract 1 ent.size) = numStr)
    (hbase : (if hex_m then 16 else 10) = base)
    (hns : 0 < numStr.size)
    (hnoplus : (numStr[0]'hns != (43 : U8)) = true)
    (hnound : (findByte numStr (95 : U8)).isNone = true)
    (hparse : odinParseU64Loop numStr base 0 0 0 numStr.size = (code, true))
    (hvalid : isValidXmlCodepoint code = true)
    (henc : odinUtf8EncodeRune (u64ToI32 code) = (rbuf, rlen))
    (hout : rbuf.toArray.extract 0 rlen.toInt.toNat = out) :
    decodeXmlEntity ent = some out := by
  unfold decodeXmlEntity
  simp only [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2,
    Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte, hhash, beq_self_eq_true]
  subst hhex; subst hnum; subst hbase
  simp only [hns, ↓reduceDIte, hnoplus, hnound, Bool.and_self, ↓reduceIte]
  rw [hparse]
  simp only [Bool.true_and, hvalid, ↓reduceIte, henc, hout]

private theorem vec_unescape_num_entities : xml_unescape 32 vecNumEntities = .ok vecNumEntitiesOut := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]
  unfold xmlUnescapeSpec
  have hfb0 : findByte vecNumEntities (38 : U8) = some 0 := by decide
  rw [hfb0]
  have hsz : vecNumEntities.size = 19 := rfl
  rw [hsz]
  have he1 : vecNumEntities.extract 1 4 = #[35, 54, 53] := by decide
  have hd1 : decodeXmlEntity (vecNumEntities.extract 1 4) = some #[65] := by rw [he1]; decide
  have he2 : vecNumEntities.extract 6 10 = #[35, 120, 52, 50] := by decide
  have hd2 : decodeXmlEntity (vecNumEntities.extract 6 10) = some #[66] := by rw [he2]; decide
  have he3 : vecNumEntities.extract 12 18 = #[35, 120, 50, 48, 65, 67] := by decide
  have hd3 : decodeXmlEntity (vecNumEntities.extract 12 18) = some #[0xE2, 0x82, 0xAC] := by
    rw [he3]
    exact decodeXmlEntity_num_eq #[35, 120, 50, 48, 65, 67] #[50, 48, 65, 67] true 16
      (0x20AC : U64) #v[0xE2, 0x82, 0xAC, 0] (3 : I64) #[0xE2, 0x82, 0xAC]
      (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show (19 : Nat) = 18 + 1 from rfl,
      unescapeLoop_step_entity vecNumEntities #[] #[65] 0 4 18 (by decide) rfl (by decide) (by decide) hd1]
  rw [show (#[] ++ #[(65 : U8)] : OdinString) = #[65] from rfl,
      show (0 + 4 + 1 : Nat) = 5 from rfl,
      show (18 : Nat) = 17 + 1 from rfl,
      unescapeLoop_step_entity vecNumEntities #[65] #[66] 5 5 17 (by decide) rfl (by decide) (by decide) hd2]
  rw [show (#[(65 : U8)] ++ #[66] : OdinString) = #[65, 66] from rfl,
      show (5 + 5 + 1 : Nat) = 11 from rfl,
      show (17 : Nat) = 16 + 1 from rfl,
      unescapeLoop_step_entity vecNumEntities #[65, 66] #[0xE2, 0x82, 0xAC] 11 7 16 (by decide) rfl (by decide) (by decide) hd3]
  rw [show (11 + 7 + 1 : Nat) = 19 from rfl, show (16 : Nat) = 15 + 1 from rfl]
  unfold xmlUnescapeLoopSpec; decide

private theorem vec_unescape_unknown : xml_unescape 32 vecUnknownEnt = .ok vecUnknownEnt := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]; decide

private theorem vec_unescape_amp_then_valid : xml_unescape 32 vecAmpThenValid = .ok vecAmpThenValidOut := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]; decide

private theorem vec_unescape_out_of_range : xml_unescape 32 vecOutOfRangeCharRef = .ok vecOutOfRangeCharRef := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]; decide

private theorem vec_unescape_fix_plus_dec : xml_unescape 16 vecBugPlusDec = .ok vecBugPlusDec := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]; decide

private theorem vec_unescape_fix_under_dec : xml_unescape 16 vecBugUnderDec = .ok vecBugUnderDec := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]; decide

private theorem vec_unescape_fix_plus_hex : xml_unescape 16 vecBugPlusHex = .ok vecBugPlusHex := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]; decide

private theorem vec_unescape_fix_under_hex : xml_unescape 16 vecBugUnderHex = .ok vecBugUnderHex := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]; decide

private theorem vec_unescape_fix_nul_dec : xml_unescape 16 vecBugNulDec = .ok vecBugNulDec := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]; decide

private theorem vec_unescape_fix_nul_hex : xml_unescape 16 vecBugNulHex = .ok vecBugNulHex := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]; decide

private theorem vec_unescape_fix_surrogate_dec : xml_unescape 16 vecBugSurrogateDec = .ok vecBugSurrogateDec := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]; decide

private theorem vec_unescape_fix_surrogate_hex : xml_unescape 16 vecBugSurrogateHex = .ok vecBugSurrogateHex := by
  rw [xml_unescape_exact _ _ (by decide) (by decide)]; decide

/-- Universal + concrete fix-correctness theorem for former Stage 20 `xml_unescape` bugs (`xml.odin:41-43`):
    1. Universal: `decodeXmlEntity` rejects EVERY numeric entity whose digits start with `'+'`, contain `'_'`,
       or decode to `0`, a UTF-16 surrogate (`0xD800..0xDFFF`), or `> 0x10FFFF`.
    2. Concrete: all former counterexamples (`"&#+65;"`, `"&#6_5;"`, `"&#x+41;"`, `"&#x4_1;"`, `"&#0;"`,
       `"&#x0;"`, `"&#55296;"`, `"&#xD800;"`, `"&#x110000;"`) are preserved verbatim, while valid named
       and numeric entities (`"&#65;&#x42;&#x20AC;"` -> `"AB€"`) still decode cleanly! -/
theorem xml_unescape_rejects_non_xml_numeric_and_surrogates :
    (∀ ent : OdinString, isInvalidXmlNumericEntity ent → decodeXmlEntity ent = none) ∧
    xml_escape vecAllSpecial = .ok vecAllSpecialEsc ∧
    xml_unescape 32 vecAllSpecialEsc = .ok vecAllSpecial ∧
    xml_unescape 32 vecNumEntities = .ok vecNumEntitiesOut ∧
    xml_unescape 32 vecUnknownEnt = .ok vecUnknownEnt ∧
    xml_unescape 32 vecAmpThenValid = .ok vecAmpThenValidOut ∧
    xml_unescape 32 vecOutOfRangeCharRef = .ok vecOutOfRangeCharRef ∧
    xml_unescape 16 vecBugPlusDec = .ok vecBugPlusDec ∧
    xml_unescape 16 vecBugUnderDec = .ok vecBugUnderDec ∧
    xml_unescape 16 vecBugPlusHex = .ok vecBugPlusHex ∧
    xml_unescape 16 vecBugUnderHex = .ok vecBugUnderHex ∧
    xml_unescape 16 vecBugNulDec = .ok vecBugNulDec ∧
    xml_unescape 16 vecBugNulHex = .ok vecBugNulHex ∧
    xml_unescape 16 vecBugSurrogateDec = .ok vecBugSurrogateDec ∧
    xml_unescape 16 vecBugSurrogateHex = .ok vecBugSurrogateHex := by
  refine ⟨?_, vec_escape_all_special, vec_unescape_all_special, vec_unescape_num_entities,
   vec_unescape_unknown, vec_unescape_amp_then_valid, vec_unescape_out_of_range,
   vec_unescape_fix_plus_dec, vec_unescape_fix_under_dec, vec_unescape_fix_plus_hex,
   vec_unescape_fix_under_hex, vec_unescape_fix_nul_dec, vec_unescape_fix_nul_hex,
   vec_unescape_fix_surrogate_dec, vec_unescape_fix_surrogate_hex⟩
  intro ent ⟨h1, hhash, hbad⟩
  let hex_m := if h2 : 2 < ent.size then ent[1]'(by omega) == (120 : U8) || ent[1]'(by omega) == (88 : U8) else false
  let numStr := if hex_m then ent.extract 2 ent.size else ent.extract 1 ent.size
  let base := if hex_m then 16 else 10
  have hne_named : (ent == #[97, 109, 112]) = false ∧ (ent == #[108, 116]) = false ∧
      (ent == #[103, 116]) = false ∧ (ent == #[113, 117, 111, 116]) = false ∧
      (ent == #[97, 112, 111, 115]) = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (
      apply beq_eq_false_iff_ne.mpr
      intro heq
      subst heq
      simp at hhash)
  unfold decodeXmlEntity
  simp only [hne_named.1, hne_named.2.1, hne_named.2.2.1, hne_named.2.2.2.1, hne_named.2.2.2.2,
    Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte, hhash, beq_self_eq_true]
  by_cases hns : 0 < numStr.size
  · simp only [show (if h2 : 2 < ent.size then ent[1]'(by omega) == (120 : U8) || ent[1]'(by omega) == (88 : U8) else false) = hex_m from rfl,
      show (if hex_m = true then ent.extract 2 ent.size else ent.extract 1 ent.size) = numStr from rfl,
      show (if hex_m = true then 16 else 10) = base from rfl, hns, ↓reduceDIte]
    rcases hbad with ⟨_, h43⟩ | ⟨j, hj, h95⟩ | hinv
    · have hne43 : (numStr[0]'hns != (43 : U8)) = false := by rw [h43]; rfl
      simp [hne43]
    · have hnotnone : (findByte numStr (95 : U8)).isNone = false := by
        cases hfb : findByte numStr (95 : U8) with
        | some _ => rfl
        | none =>
          exfalso
          have hne := findByteAux_none_implies numStr (95 : U8) 0 numStr.size hfb j hj (Nat.zero_le _) (by rw [Nat.zero_add]; exact hj)
          exact hne h95
      simp [hnotnone]
    · cases hchk : (numStr[0]'hns != (43 : U8) && (findByte numStr (95 : U8)).isNone)
      · simp
      · simp only [↓reduceIte]
        cases hp : odinParseU64Loop numStr base 0 0 0 numStr.size with
        | mk code pok =>
          rw [hp] at hinv
          dsimp only at hinv ⊢
          simp [hinv]
  · simp only [show (if h2 : 2 < ent.size then ent[1]'(by omega) == (120 : U8) || ent[1]'(by omega) == (88 : U8) else false) = hex_m from rfl,
      show (if hex_m = true then ent.extract 2 ent.size else ent.extract 1 ent.size) = numStr from rfl,
      hns, ↓reduceDIte]

/-! ## 3. `strip_etag_quotes` Proofs -/

private theorem decodeXmlEntity_size_bound (ent rep : OdinString)
    (hdec : decodeXmlEntity ent = some rep) :
    rep.size ≤ 4 ∧ (rep.size > 1 → 1 < ent.size) := by
  unfold decodeXmlEntity at hdec
  by_cases h1 : (ent == #[97, 109, 112]) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at hdec; subst hdec
    exact ⟨by decide, fun h => absurd h (by decide)⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases h2 : (ent == #[108, 116]) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at hdec; subst hdec
      exact ⟨by decide, fun h => absurd h (by decide)⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hdec
      by_cases h3 : (ent == #[103, 116]) = true
      · simp only [h3, ↓reduceIte, Option.some.injEq] at hdec; subst hdec
        exact ⟨by decide, fun h => absurd h (by decide)⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hdec
        by_cases h4 : (ent == #[113, 117, 111, 116]) = true
        · simp only [h4, ↓reduceIte, Option.some.injEq] at hdec; subst hdec
          exact ⟨by decide, fun h => absurd h (by decide)⟩
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hdec
          by_cases h5 : (ent == #[97, 112, 111, 115]) = true
          · simp only [h5, ↓reduceIte, Option.some.injEq] at hdec; subst hdec
            exact ⟨by decide, fun h => absurd h (by decide)⟩
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hdec
            by_cases hlen : 1 < ent.size
            · simp only [hlen, ↓reduceDIte] at hdec
              by_cases hhash : (ent[0]'(by omega) == (35 : U8)) = true
              · simp only [hhash, ↓reduceIte] at hdec
                have hnum : ∀ (p : U64 × Bool),
                    (match p with
                     | (code, pok) =>
                       if (pok && isValidXmlCodepoint code) = true then
                         match odinUtf8EncodeRune (u64ToI32 code) with
                         | (rbuf, rlen) => some (rbuf.toArray.extract 0 rlen.toInt.toNat)
                       else none) = some rep → rep.size ≤ 4 := by
                  intro ⟨code, pok⟩ hp
                  by_cases hc : (pok && isValidXmlCodepoint code) = true
                  · simp only [hc, ↓reduceIte] at hp
                    cases henc : odinUtf8EncodeRune (u64ToI32 code) with
                    | mk rbuf rlen =>
                      rw [henc] at hp
                      simp only [Option.some.injEq] at hp
                      subst hp
                      rw [Array.size_extract]
                      have h4v := rbuf.size_toArray
                      omega
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
                let hex_m := if h2 : 2 < ent.size then ent[1]'(by omega) == (120 : U8) || ent[1]'(by omega) == (88 : U8) else false
                let numStr := if hex_m then ent.extract 2 ent.size else ent.extract 1 ent.size
                let base := if hex_m then 16 else 10
                by_cases hns : 0 < numStr.size
                · simp only [show (if h2 : 2 < ent.size then ent[1]'(by omega) == (120 : U8) || ent[1]'(by omega) == (88 : U8) else false) = hex_m from rfl,
                    show (if hex_m = true then ent.extract 2 ent.size else ent.extract 1 ent.size) = numStr from rfl,
                    show (if hex_m = true then 16 else 10) = base from rfl, hns, ↓reduceDIte] at hdec
                  by_cases hchk : (numStr[0]'hns != (43 : U8) && (findByte numStr (95 : U8)).isNone) = true
                  · simp only [hchk, ↓reduceIte] at hdec
                    exact ⟨hnum _ hdec, fun _ => hlen⟩
                  · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
                · simp only [show (if h2 : 2 < ent.size then ent[1]'(by omega) == (120 : U8) || ent[1]'(by omega) == (88 : U8) else false) = hex_m from rfl,
                    show (if hex_m = true then ent.extract 2 ent.size else ent.extract 1 ent.size) = numStr from rfl,
                    hns, ↓reduceDIte] at hdec; cases hdec
              · simp only [hhash, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
            · simp only [hlen, ↓reduceDIte] at hdec; cases hdec

private theorem xmlUnescapeSpec_size_le (s : OdinString) :
    (xmlUnescapeSpec s).size ≤ s.size := by
  have haux : ∀ idx acc fuel, idx ≤ s.size →
      (xmlUnescapeLoopSpec s idx acc fuel).size ≤ acc.size + (s.size - idx) := by
    intro idx acc fuel
    induction fuel generalizing idx acc with
    | zero => intro _; unfold xmlUnescapeLoopSpec; omega
    | succ f ih =>
      intro hle
      unfold xmlUnescapeLoopSpec
      by_cases hlt : idx < s.size
      · simp only [hlt, ↓reduceDIte]
        cases h38 : (s[idx]'hlt == (38 : U8))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h := ih (idx + 1) (acc.push (s[idx]'hlt)) (by omega)
          rw [Array.size_push] at h; omega
        · simp only [↓reduceIte]
          cases hfb : findByte (s.extract idx s.size) (59 : U8) with
          | none =>
            dsimp only
            have h := ih (idx + 1) (acc.push (s[idx]'hlt)) (by omega)
            rw [Array.size_push] at h; omega
          | some semi =>
            dsimp only
            have ⟨_, hsemi_lt, _, _⟩ := findByteAux_some_props (s.extract idx s.size) (59 : U8) 0 (s.extract idx s.size).size semi (by omega) hfb
            have hex_sz : (s.extract idx s.size).size = s.size - idx := by rw [Array.size_extract]; omega
            by_cases hgt1 : semi > 1
            · simp only [hgt1, ↓reduceIte]
              cases hdec : decodeXmlEntity (s.extract (idx + 1) (idx + semi)) with
              | none =>
                dsimp only
                have h := ih (idx + 1) (acc.push (s[idx]'hlt)) (by omega)
                rw [Array.size_push] at h; omega
              | some rep =>
                dsimp only
                have ⟨hrep4, hrep1⟩ := decodeXmlEntity_size_bound _ _ hdec
                have hsz_e : (s.extract (idx + 1) (idx + semi)).size = semi - 1 := by
                  rw [Array.size_extract]; omega
                have hrep_le : rep.size ≤ semi + 1 := by
                  by_cases h1 : rep.size > 1
                  · have := hrep1 h1; omega
                  · omega
                have h := ih (idx + semi + 1) (acc ++ rep) (by omega)
                rw [Array.size_append] at h
                omega
            · simp only [hgt1, ↓reduceIte]
              have h := ih (idx + 1) (acc.push (s[idx]'hlt)) (by omega)
              rw [Array.size_push] at h; omega
      · simp only [hlt, ↓reduceDIte]; omega
  unfold xmlUnescapeSpec
  cases findByte s (38 : U8) with
  | none => exact Nat.le_refl _
  | some _ =>
    dsimp only
    have h := haux 0 #[] s.size (Nat.zero_le _)
    have h0 : (#[] : OdinString).size = 0 := rfl
    omega

private theorem strip_etag_quotes_from_u (u : OdinString)
    (hu_max : (u.size : Int) ≤ i64MaxInt) :
    (do
      let mut u : OdinString := u
      if (← (if (← (if ((← sliceLen u) >= (2 : I64)) then (do pure (((← sliceGet u (0 : I64)) == (34 : U8)))) else pure false)) then (do pure (((← sliceGet u ((← sliceLen u) - (1 : I64))) == (34 : U8)))) else pure false)) then do
        let __asgn_46 : OdinString := (← sliceSub u (1 : I64) ((← sliceLen u) - (1 : I64)))
        u := __asgn_46
      return u) =
    .ok (if h : 2 ≤ u.size then
          if u[0]'(by omega) == (34 : U8) && u[u.size - 1]'(by omega) == (34 : U8) then
            u.extract 1 (u.size - 1)
          else u
        else u) := by
  dsimp only
  have hu_to : (Int64.ofInt (u.size : Int)).toInt = (u.size : Int) := int64_toInt_ofInt_nat hu_max
  rw [sliceLen_of_size_le hu_max, result_bind_ok]
  by_cases h2 : 2 ≤ u.size
  · have h2_i64 : Int64.ofInt (u.size : Int) ≥ (2 : I64) :=
      Int64.le_iff_toInt_le.mpr (by have h2' : (2 : I64).toInt = 2 := rfl; omega)
    simp only [h2, h2_i64, ↓reduceDIte, ↓reduceIte]
    rw [sliceGet_of_lt (idx := 0) rfl (by omega), result_bind_ok, result_pure_eq, result_bind_ok]
    cases h0 : (u[0]'(by omega) == (34 : U8))
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      rw [result_pure_eq, result_bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte, Bool.true_and, result_bind_ok]
      have hsub1 : Int64.ofInt (u.size : Int) - (1 : I64) = Int64.ofInt ((u.size - 1 : Nat) : Int) :=
        int64_sub_ofNat (a := u.size) (b := 1) (by omega) hu_max
      have hsub1_to : (Int64.ofInt ((u.size - 1 : Nat) : Int)).toInt = ((u.size - 1 : Nat) : Int) :=
        int64_toInt_ofInt_nat (by omega)
      rw [hsub1, sliceGet_of_lt hsub1_to (by omega), result_bind_ok, result_pure_eq, result_bind_ok]
      cases hl : (u[u.size - 1]'(by omega) == (34 : U8))
      · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [↓reduceIte]
        rw [show (1 : I64) = Int64.ofInt ((1 : Nat) : Int) from rfl,
            sliceSub_of_nat (lo := 1) (hi := u.size - 1) (by omega) (by omega) hu_max, result_bind_ok]; rfl
  · have hnot2 : ¬(Int64.ofInt (u.size : Int) ≥ (2 : I64)) := by
      intro hge
      have hge' := Int64.le_iff_toInt_le.mp hge
      have h2' : (2 : I64).toInt = 2 := rfl; omega
    simp only [h2, hnot2, ↓reduceDIte, ↓reduceIte]
    rw [result_pure_eq, result_bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [result_pure_eq, result_bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]

/-- Exact functional specification and universal UB-freedom of `strip_etag_quotes`. -/
theorem strip_etag_quotes_exact (fuel : Nat) (raw : OdinString)
    (hmax : (raw.size : Int) ≤ i64MaxInt) (hfuel : raw.size + 1 ≤ fuel) :
    strip_etag_quotes fuel raw = .ok (stripEtagQuotesSpec raw) := by
  unfold strip_etag_quotes stripEtagQuotesSpec
  have htr_le : (odinStringTrimSpace raw).size ≤ raw.size := trimSpace_size_le raw
  rw [xml_unescape_exact fuel (odinStringTrimSpace raw) (by omega) (by omega), result_bind_ok]
  dsimp only
  have hu_le : (xmlUnescapeSpec (odinStringTrimSpace raw)).size ≤ raw.size :=
    Nat.le_trans (xmlUnescapeSpec_size_le _) htr_le
  exact strip_etag_quotes_from_u (xmlUnescapeSpec (odinStringTrimSpace raw)) (by omega)

/-- On any clean ETag `e` (trimmed, no `'&'`, not wrapped in `"`..`"`), `strip_etag_quotes` is
    both an exact quote-stripper on `"\"" ++ e ++ "\""` and idempotent (`strip_etag_quotes e = e`). -/
theorem strip_etag_quotes_clean_idempotent (fuel : Nat) (e : OdinString)
    (hmax : ((e.size + 2 : Nat) : Int) ≤ i64MaxInt)
    (hclean : isCleanEtag e) :
    strip_etag_quotes fuel e = .ok e ∧
    strip_etag_quotes fuel (#[(34 : U8)] ++ e ++ #[(34 : U8)]) = .ok e := by
  have ⟨htrim, hnoamp, hnowrap⟩ := hclean
  constructor
  · unfold strip_etag_quotes
    rw [htrim, xml_unescape_no_amp_identity fuel e (by omega) hnoamp, result_bind_ok]
    dsimp only
    rw [strip_etag_quotes_from_u e (by omega)]
    by_cases h2 : 2 ≤ e.size
    · simp only [h2, ↓reduceDIte]
      cases h0 : (e[0]'(by omega) == (34 : U8))
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · simp only [Bool.true_and]
        have hlast_ne : (e[e.size - 1]'(by omega) == (34 : U8)) = false := by
          apply beq_eq_false_iff_ne.mpr
          intro hlast
          exact hnowrap ⟨h2, beq_iff_eq.mp h0, hlast⟩
        simp only [hlast_ne, Bool.false_eq_true, ↓reduceIte]
    · simp only [h2, ↓reduceDIte]
  · let q := #[(34 : U8)] ++ e ++ #[(34 : U8)]
    have hq_sz : q.size = e.size + 2 := by
      simp [q, Array.size_append]; omega
    have hq_max : (q.size : Int) ≤ i64MaxInt := by omega
    have hq0 : q[0]'(by omega) = (34 : U8) := by
      simp only [q]
      rw [Array.getElem_append_left (by simp [Array.size_append]; omega)]
      rw [Array.getElem_append_left (by decide)]
      rfl
    have hqlast : q[q.size - 1]'(by omega) = (34 : U8) := by
      simp only [q]
      have hge : (#[(34 : U8)] ++ e).size ≤ q.size - 1 := by simp [q, Array.size_append]; omega
      rw [Array.getElem_append_right hge]
      have hidx : q.size - 1 - (#[(34 : U8)] ++ e).size = 0 := by simp [q, Array.size_append]; omega
      have heq : (#[(34 : U8)])[q.size - 1 - (#[(34 : U8)] ++ e).size]'(by simp [q, Array.size_append]; omega) =
          (#[(34 : U8)])[0]'(by decide) := by congr 1
      exact heq
    have hq_trim : odinStringTrimSpace q = q :=
      trimSpace_id_of_endpoints q (by omega)
        (by rw [hq0]; rfl) (by rw [hq0]; decide)
        (by rw [hqlast]; rfl) (by rw [hqlast]; decide)
    have hq_noamp : ∀ i (hi : i < q.size), q[i]'hi ≠ (38 : U8) := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; rw [hq0]; decide
      · by_cases hil : i = q.size - 1
        · subst hil; rw [hqlast]; decide
        · have hlt1 : i < (#[(34 : U8)] ++ e).size := by simp [q, Array.size_append] at hi ⊢; omega
          simp only [q]
          rw [Array.getElem_append_left hlt1, Array.getElem_append_right (by simp; omega)]
          exact hnoamp (i - 1) (by simp [Array.size_append] at hlt1; omega)
    unfold strip_etag_quotes
    rw [hq_trim, xml_unescape_no_amp_identity fuel q hq_max hq_noamp, result_bind_ok]
    dsimp only
    rw [strip_etag_quotes_from_u q hq_max]
    have h2 : 2 ≤ q.size := by omega
    simp only [h2, ↓reduceDIte, hq0, hqlast, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have hext : q.extract 1 (q.size - 1) = e := by
      have h1 : q.size - 1 = (#[(34 : U8)] : OdinString).size + e.size := by simp [q, Array.size_append]; omega
      rw [h1]
      exact array_extract_middle #[(34 : U8)] e #[(34 : U8)]
    rw [hext]

private def stripEtagFromTrimmed (trimmed : OdinString) : OdinString :=
  let u := xmlUnescapeSpec trimmed
  if h : 2 ≤ u.size then
    if u[0]'(by omega) == (34 : U8) && u[u.size - 1]'(by omega) == (34 : U8) then
      u.extract 1 (u.size - 1)
    else u
  else u

private theorem stripEtagQuotesSpec_eq_fromTrimmed (raw trimmed : OdinString)
    (ht : odinStringTrimSpace raw = trimmed) :
    stripEtagQuotesSpec raw = stripEtagFromTrimmed trimmed := by
  unfold stripEtagQuotesSpec stripEtagFromTrimmed
  cases ht; rfl

/-- Golden S3 ETag vectors AND 3 machine-checked counterexamples proving `strip_etag_quotes` is
    NOT universally idempotent (`"\"\"abc\"\""`, `"\" abc \""`, and `"&amp;quot;abc&amp;quot;"`). -/
theorem strip_etag_quotes_vectors_and_non_idempotent_bugs :
    strip_etag_quotes 32 vecEtagQuoted = .ok vecEtagClean ∧
    strip_etag_quotes 32 vecEtagEntSpaced = .ok vecEtagClean ∧
    (strip_etag_quotes 16 vecEtagDoubleQuote = .ok vecEtagSingleQuote ∧
     strip_etag_quotes 16 vecEtagSingleQuote = .ok vecEtagAbc ∧
     vecEtagSingleQuote ≠ vecEtagAbc) ∧
    (strip_etag_quotes 16 vecEtagSpacedInner = .ok vecEtagSpacedMid ∧
     strip_etag_quotes 16 vecEtagSpacedMid = .ok vecEtagAbc ∧
     vecEtagSpacedMid ≠ vecEtagAbc) ∧
    (strip_etag_quotes 32 vecEtagDoubleEsc = .ok vecEtagOnceEsc ∧
     strip_etag_quotes 32 vecEtagOnceEsc = .ok vecEtagAbc ∧
     vecEtagOnceEsc ≠ vecEtagAbc) := by
  have htEntSp : odinStringTrimSpace vecEtagEntSpaced = vecEtagEntSpaced.extract 1 18 := by
    unfold odinStringTrimSpace; dsimp only
    have hsz : vecEtagEntSpaced.size = 19 := rfl
    rw [hsz]
    have hlo : odinTrimLeftSpaceAux vecEtagEntSpaced 0 19 = 1 := by
      rw [trimLeft_ascii_step _ 0 18 (by decide) (by decide),
          trimLeft_ascii_stop _ 1 17 (by decide) (by decide) (by decide)]
    rw [hlo]
    have hhi : odinTrimRightSpaceAux vecEtagEntSpaced 1 19 (19 - 1) = 18 := by
      change odinTrimRightSpaceAux vecEtagEntSpaced 1 19 18 = 18
      rw [trimRight_ascii_step _ 1 19 17 (by decide) (by decide),
          trimRight_ascii_stop _ 1 18 16 (by decide) (by decide) (by decide)]
    rw [hhi]
  have htSpMid : odinStringTrimSpace vecEtagSpacedMid = vecEtagAbc := by
    unfold odinStringTrimSpace; dsimp only
    have hsz : vecEtagSpacedMid.size = 5 := rfl
    rw [hsz]
    have hlo : odinTrimLeftSpaceAux vecEtagSpacedMid 0 5 = 1 := by
      rw [trimLeft_ascii_step _ 0 4 (by decide) (by decide),
          trimLeft_ascii_stop _ 1 3 (by decide) (by decide) (by decide)]
    rw [hlo]
    have hhi : odinTrimRightSpaceAux vecEtagSpacedMid 1 5 (5 - 1) = 4 := by
      change odinTrimRightSpaceAux vecEtagSpacedMid 1 5 4 = 4
      rw [trimRight_ascii_step _ 1 5 3 (by decide) (by decide),
          trimRight_ascii_stop _ 1 4 2 (by decide) (by decide) (by decide)]
    rw [hhi]; decide
  refine ⟨?_, ?_, ⟨?_, ?_, by decide⟩, ⟨?_, ?_, by decide⟩, ⟨?_, ?_, by decide⟩⟩
  · rw [strip_etag_quotes_exact _ _ (by decide) (by decide),
        stripEtagQuotesSpec_eq_fromTrimmed _ _ (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))]; decide
  · rw [strip_etag_quotes_exact _ _ (by decide) (by decide),
        stripEtagQuotesSpec_eq_fromTrimmed _ _ htEntSp]; decide
  · rw [strip_etag_quotes_exact _ _ (by decide) (by decide),
        stripEtagQuotesSpec_eq_fromTrimmed _ _ (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))]; decide
  · rw [strip_etag_quotes_exact _ _ (by decide) (by decide),
        stripEtagQuotesSpec_eq_fromTrimmed _ _ (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))]; decide
  · rw [strip_etag_quotes_exact _ _ (by decide) (by decide),
        stripEtagQuotesSpec_eq_fromTrimmed _ _ (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))]; decide
  · rw [strip_etag_quotes_exact _ _ (by decide) (by decide),
        stripEtagQuotesSpec_eq_fromTrimmed _ _ htSpMid]; decide
  · rw [strip_etag_quotes_exact _ _ (by decide) (by decide),
        stripEtagQuotesSpec_eq_fromTrimmed _ _ (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))]; decide
  · rw [strip_etag_quotes_exact _ _ (by decide) (by decide),
        stripEtagQuotesSpec_eq_fromTrimmed _ _ (trimSpace_id_of_endpoints _ (by decide) (by decide) (by decide) (by decide) (by decide))]; decide

/-! ## 4. `xml_next_tag`, `parse_s3_error`, and `xml_is_truncated` Proofs -/

private def findSubstrAux (s sub : OdinString) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if s.extract i (i + sub.size) == sub then some i
    else findSubstrAux s sub (i + 1) rem

private def findSubstr (s sub : OdinString) : Option Nat :=
  if sub.size == 0 then some 0
  else if sub.size > s.size then none
  else findSubstrAux s sub 0 (s.size - sub.size + 1)

private theorem odinStringMatchAt_iff (s sub : OdinString) (pos k : Nat)
    (h1 : pos + k ≤ s.size) (h2 : k ≤ sub.size) :
    odinStringMatchAt s sub pos k = true ↔
      ∀ j (hj : j < k), s[pos + j]'(by omega) = sub[j]'(by omega) := by
  induction k with
  | zero =>
    simp [odinStringMatchAt]
  | succ k ih =>
    unfold odinStringMatchAt
    have hlt1 : pos + k < s.size := by omega
    have hlt2 : k < sub.size := by omega
    simp only [hlt1, hlt2, ↓reduceDIte]
    constructor
    · intro h j hj
      split at h
      · rename_i heq
        have heq' : s[pos + k]'hlt1 = sub[k]'hlt2 := beq_iff_eq.mp heq
        by_cases hjk : j < k
        · exact (ih (by omega) (by omega)).mp h j hjk
        · have : j = k := by omega
          subst this; exact heq'
      · cases h
    · intro hall
      have hk : (s[pos + k]'hlt1 == sub[k]'hlt2) = true := beq_iff_eq.mpr (hall k (by omega))
      simp only [hk, ↓reduceIte]
      exact (ih (by omega) (by omega)).mpr (fun j hj => hall j (by omega))

private theorem odinStringMatchAt_eq_extract_beq (s sub : OdinString) (i : Nat)
    (hle : i + sub.size ≤ s.size) :
    odinStringMatchAt s sub i sub.size = (s.extract i (i + sub.size) == sub) := by
  apply Bool.eq_iff_iff.mpr
  rw [odinStringMatchAt_iff s sub i sub.size hle (Nat.le_refl _), beq_iff_eq]
  have hsz : (s.extract i (i + sub.size)).size = sub.size := by
    rw [Array.size_extract]; omega
  constructor
  · intro hall
    apply Array.ext
    · exact hsz
    · intro j hj1 hj2
      rw [Array.getElem_extract]
      exact hall j hj2
  · intro heq j hj
    have hget := congrArg (fun a : Array UInt8 => a[j]?) heq
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hj, Array.getElem_extract] at hget
    exact Option.some.inj hget

private theorem odinStringIndexAux_eq_findSubstrAux (s sub : OdinString) (i rem : Nat)
    (hbound : i + rem + sub.size ≤ s.size + 1) :
    odinStringIndexAux s sub i rem =
      match findSubstrAux s sub i rem with
      | none => (-1 : I64)
      | some idx => Int64.ofInt (idx : Int) := by
  induction rem generalizing i with
  | zero => rfl
  | succ k ih =>
    unfold odinStringIndexAux findSubstrAux
    have hle : i + sub.size ≤ s.size := by omega
    simp only [hle, ↓reduceIte, odinStringMatchAt_eq_extract_beq s sub i hle]
    cases hEq : (s.extract i (i + sub.size) == sub)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)
    · simp only [↓reduceIte]; rfl

private theorem odinStringIndex_eq_findSubstr (s sub : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndex s sub =
      .ok (match findSubstr s sub with
           | none => (-1 : I64)
           | some idx => Int64.ofInt (idx : Int)) := by
  unfold odinStringIndex findSubstr
  have hnot : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  cases h0 : (sub.size == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : sub.size > s.size
    · simp only [hgt, ↓reduceIte]
    · simp only [hgt, ↓reduceIte]
      rw [odinStringIndexAux_eq_findSubstrAux _ _ _ _ (by omega)]
  · simp only [↓reduceIte]; rfl

private theorem findSubstrAux_some_props (s sub : OdinString) (i rem idx : Nat)
    (h : findSubstrAux s sub i rem = some idx) :
    i ≤ idx ∧ idx < i + rem ∧ s.extract idx (idx + sub.size) = sub := by
  induction rem generalizing i with
  | zero => unfold findSubstrAux at h; cases h
  | succ k ih =>
    unfold findSubstrAux at h
    cases hEq : (s.extract i (i + sub.size) == sub)
    · rw [hEq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have ⟨h1, h2, h3⟩ := ih (i + 1) h
      exact ⟨by omega, by omega, h3⟩
    · rw [hEq] at h; simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, by omega, beq_iff_eq.mp hEq⟩

private theorem findSubstr_some_bounds (s sub : OdinString) (idx : Nat)
    (h : findSubstr s sub = some idx) :
    idx + sub.size ≤ s.size ∧ s.extract idx (idx + sub.size) = sub := by
  unfold findSubstr at h
  cases h0 : (sub.size == 0)
  · rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : sub.size > s.size
    · rw [ite_eq_left hgt] at h; cases h
    · rw [ite_eq_right hgt] at h
      have ⟨_, hlt, heq⟩ := findSubstrAux_some_props s sub 0 (s.size - sub.size + 1) idx h
      exact ⟨by omega, heq⟩
  · rw [h0] at h; simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    have hsub0 : sub.size = 0 := beq_iff_eq.mp h0
    refine ⟨by omega, ?_⟩
    apply Array.ext
    · simp [hsub0]
    · intro i hi _; simp [hsub0] at hi

/-- Pure structural mirror of `xml_next_tag`'s inner closing-tag scan. -/
private def xmlNextTagCloseSpec (body tag : OdinString) (ci : Nat) : Nat → OdinString × OdinString × Bool
  | 0 => (#[], #[], false)
  | fuel + 1 =>
    let rem := body.extract (ci + 2) body.size
    if odinStringHasPrefix rem tag && decide (rem.size > tag.size) then
      if h : tag.size < rem.size then
        if rem[tag.size]'h == (62 : U8) then
          (body.extract 0 ci, rem.extract (tag.size + 1) rem.size, true)
        else
          match findSubstr rem #[60, 47] with
          | none => (#[], #[], false)
          | some nr => xmlNextTagCloseSpec body tag (ci + (2 + nr)) fuel
      else (#[], #[], false)
    else
      match findSubstr rem #[60, 47] with
      | none => (#[], #[], false)
      | some nr => xmlNextTagCloseSpec body tag (ci + (2 + nr)) fuel

/-- Pure structural mirror of `xml_next_tag`. -/
private def xmlNextTagSpec (cur tag : OdinString) : Nat → OdinString × OdinString × Bool
  | 0 => (#[], #[], false)
  | fuel + 1 =>
    if cur.size == 0 then (#[], #[], false)
    else
      match findByte cur (60 : U8) with
      | none => (#[], #[], false)
      | some lt =>
        if lt + 1 + tag.size >= cur.size then (#[], #[], false)
        else
          let cur1 := cur.extract (lt + 1) cur.size
          if !odinStringHasPrefix cur1 tag then xmlNextTagSpec cur1 tag fuel
          else if hnc : tag.size < cur1.size then
            let nc := cur1[tag.size]'hnc
            if nc == (47 : U8) then
              if h2 : tag.size + 1 < cur1.size then
                if cur1[tag.size + 1]'h2 == (62 : U8) then
                  (#[], cur1.extract (tag.size + 2) cur1.size, true)
                else xmlNextTagSpec cur1 tag fuel
              else xmlNextTagSpec cur1 tag fuel
            else if nc != (62 : U8) && nc != (32 : U8) && nc != (9 : U8) && nc != (13 : U8) && nc != (10 : U8) then
              xmlNextTagSpec cur1 tag fuel
            else
              match findByte (cur1.extract tag.size cur1.size) (62 : U8) with
              | none => (#[], #[], false)
              | some gt =>
                if hgt : gt > 0 ∧ tag.size + gt - 1 < cur1.size then
                  if cur1[tag.size + gt - 1]'(hgt.2) == (47 : U8) then
                    (#[], cur1.extract (tag.size + gt + 1) cur1.size, true)
                  else
                    let body := cur1.extract (tag.size + gt + 1) cur1.size
                    match findSubstr body #[60, 47] with
                    | none => (#[], #[], false)
                    | some ci => xmlNextTagCloseSpec body tag ci (fuel + 1)
                else
                  let body := cur1.extract (tag.size + gt + 1) cur1.size
                  match findSubstr body #[60, 47] with
                  | none => (#[], #[], false)
                  | some ci => xmlNextTagCloseSpec body tag ci (fuel + 1)
          else (#[], #[], false)

private theorem xmlNextTagCloseSpec_bounds (body tag : OdinString) (ci fuel : Nat)
    (hci : ci + 2 ≤ body.size) :
    let r := xmlNextTagCloseSpec body tag ci fuel
    r.1.size ≤ body.size ∧ r.2.1.size ≤ body.size ∧
    (r.2.2 = true → r.2.1.size < body.size) ∧
    (r.2.2 = false → r.1 = #[] ∧ r.2.1 = #[]) := by
  induction fuel generalizing ci with
  | zero => simp [xmlNextTagCloseSpec]
  | succ f ih =>
    unfold xmlNextTagCloseSpec
    dsimp only
    let rem := body.extract (ci + 2) body.size
    have hrem_sz : rem.size = body.size - (ci + 2) := by simp [rem, Array.size_extract]
    split
    · split
      · next hlt =>
        split
        · refine ⟨by simp [Array.size_extract]; omega,
                  by simp [Array.size_extract]; omega,
                  fun _ => by simp [Array.size_extract]; omega,
                  fun h => by cases h⟩
        · cases hfs : findSubstr rem #[60, 47] with
          | none => simp
          | some nr =>
            have ⟨hnb, _⟩ := findSubstr_some_bounds rem #[60, 47] nr hfs
            have hsz2 : (#[(60 : U8), 47] : OdinString).size = 2 := rfl
            exact ih (ci + (2 + nr)) (by omega)
      · simp
    · cases hfs : findSubstr rem #[60, 47] with
      | none => simp
      | some nr =>
        have ⟨hnb, _⟩ := findSubstr_some_bounds rem #[60, 47] nr hfs
        have hsz2 : (#[(60 : U8), 47] : OdinString).size = 2 := rfl
        exact ih (ci + (2 + nr)) (by omega)

private theorem xmlNextTagSpec_bounds (cur tag : OdinString) (fuel : Nat) :
    let r := xmlNextTagSpec cur tag fuel
    r.1.size ≤ cur.size ∧ r.2.1.size ≤ cur.size ∧
    (r.2.2 = true → r.2.1.size < cur.size) ∧
    (r.2.2 = false → r.1 = #[] ∧ r.2.1 = #[]) := by
  induction fuel generalizing cur with
  | zero => simp [xmlNextTagSpec]
  | succ f ih =>
    unfold xmlNextTagSpec
    cases h0 : (cur.size == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfb : findByte cur (60 : U8) with
      | none => simp
      | some lt =>
        have ⟨_, hlt_lt, _, _⟩ := findByteAux_some_props cur (60 : U8) 0 cur.size lt (by omega) hfb
        by_cases hge : lt + 1 + tag.size ≥ cur.size
        · simp [hge]
        · simp only [hge, ↓reduceIte]
          suffices hcur1_bd : ∀ cur1 : OdinString, cur1 = cur.extract (lt + 1) cur.size →
              let r :=
                if (!odinStringHasPrefix cur1 tag) = true then xmlNextTagSpec cur1 tag f
                else if hnc : tag.size < cur1.size then
                  let nc := cur1[tag.size]'hnc
                  if nc == (47 : U8) then
                    if h2 : tag.size + 1 < cur1.size then
                      if cur1[tag.size + 1]'h2 == (62 : U8) then
                        (#[], cur1.extract (tag.size + 2) cur1.size, true)
                      else xmlNextTagSpec cur1 tag f
                    else xmlNextTagSpec cur1 tag f
                  else if nc != (62 : U8) && nc != (32 : U8) && nc != (9 : U8) && nc != (13 : U8) && nc != (10 : U8) then
                    xmlNextTagSpec cur1 tag f
                  else
                    match findByte (cur1.extract tag.size cur1.size) (62 : U8) with
                    | none => (#[], #[], false)
                    | some gt =>
                      if hgt : gt > 0 ∧ tag.size + gt - 1 < cur1.size then
                        if cur1[tag.size + gt - 1]'(hgt.2) == (47 : U8) then
                          (#[], cur1.extract (tag.size + gt + 1) cur1.size, true)
                        else
                          let body := cur1.extract (tag.size + gt + 1) cur1.size
                          match findSubstr body #[60, 47] with
                          | none => (#[], #[], false)
                          | some ci => xmlNextTagCloseSpec body tag ci (f + 1)
                      else
                        let body := cur1.extract (tag.size + gt + 1) cur1.size
                        match findSubstr body #[60, 47] with
                        | none => (#[], #[], false)
                        | some ci => xmlNextTagCloseSpec body tag ci (f + 1)
                else (#[], #[], false)
              r.1.size ≤ cur.size ∧ r.2.1.size ≤ cur.size ∧
              (r.2.2 = true → r.2.1.size < cur.size) ∧
              (r.2.2 = false → r.1 = #[] ∧ r.2.1 = #[]) from hcur1_bd (cur.extract (lt + 1) cur.size) rfl
          intro cur1 hc1_def
          dsimp only
          have hc1_sz : cur1.size = cur.size - (lt + 1) := by rw [hc1_def, Array.size_extract]; omega
          cases hp : odinStringHasPrefix cur1 tag
          · simp only [Bool.not_false, ↓reduceIte]
            have ⟨h1, h2, h3, h4⟩ := ih cur1
            exact ⟨by omega, by omega, fun ht => by have := h3 ht; omega, h4⟩
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hnc : tag.size < cur1.size := by omega
            simp only [hnc, ↓reduceDIte]
            by_cases hsl47 : (cur1[tag.size]'hnc == (47 : U8)) = true
            · simp only [hsl47, ↓reduceIte]
              by_cases h2 : tag.size + 1 < cur1.size
              · simp only [h2, ↓reduceDIte]
                cases (cur1[tag.size + 1]'h2 == (62 : U8))
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  have ⟨h1, h2', h3, h4⟩ := ih cur1
                  exact ⟨by omega, by omega, fun ht => by have := h3 ht; omega, h4⟩
                · simp only [↓reduceIte]
                  exact ⟨by simp, by simp [Array.size_extract]; omega,
                         fun _ => by simp [Array.size_extract]; omega,
                         fun h => by cases h⟩
              · simp only [h2, ↓reduceDIte]
                have ⟨h1, h2', h3, h4⟩ := ih cur1
                exact ⟨by omega, by omega, fun ht => by have := h3 ht; omega, h4⟩
            · simp only [hsl47, Bool.false_eq_true, ↓reduceIte]
              by_cases hbad : (cur1[tag.size]'hnc != (62 : U8) && cur1[tag.size]'hnc != (32 : U8) && cur1[tag.size]'hnc != (9 : U8) && cur1[tag.size]'hnc != (13 : U8) && cur1[tag.size]'hnc != (10 : U8)) = true
              · simp only [hbad, ↓reduceIte]
                have ⟨h1, h2, h3, h4⟩ := ih cur1
                exact ⟨by omega, by omega, fun ht => by have := h3 ht; omega, h4⟩
              simp only [hbad, Bool.false_eq_true, ↓reduceIte]
              cases hgt : findByte (cur1.extract tag.size cur1.size) (62 : U8) with
              | none => simp
              | some gt =>
                dsimp only
                have ⟨_, hgt_lt, _, _⟩ := findByteAux_some_props (cur1.extract tag.size cur1.size) (62 : U8) 0 _ gt (by omega) hgt
                have hgt_sz : (cur1.extract tag.size cur1.size).size = cur1.size - tag.size := by
                  simp [Array.size_extract]
                have hbody_bounds : ∀ body : OdinString, body = cur1.extract (tag.size + gt + 1) cur1.size →
                    (match findSubstr body #[60, 47] with
                     | none => (#[], #[], false)
                     | some ci => xmlNextTagCloseSpec body tag ci (f + 1)).1.size ≤ cur.size ∧
                    (match findSubstr body #[60, 47] with
                     | none => (#[], #[], false)
                     | some ci => xmlNextTagCloseSpec body tag ci (f + 1)).2.1.size ≤ cur.size ∧
                    ((match findSubstr body #[60, 47] with
                      | none => (#[], #[], false)
                      | some ci => xmlNextTagCloseSpec body tag ci (f + 1)).2.2 = true →
                     (match findSubstr body #[60, 47] with
                      | none => (#[], #[], false)
                      | some ci => xmlNextTagCloseSpec body tag ci (f + 1)).2.1.size < cur.size) ∧
                    ((match findSubstr body #[60, 47] with
                      | none => (#[], #[], false)
                      | some ci => xmlNextTagCloseSpec body tag ci (f + 1)).2.2 = false →
                     (match findSubstr body #[60, 47] with
                      | none => (#[], #[], false)
                      | some ci => xmlNextTagCloseSpec body tag ci (f + 1)).1 = #[] ∧
                     (match findSubstr body #[60, 47] with
                      | none => (#[], #[], false)
                      | some ci => xmlNextTagCloseSpec body tag ci (f + 1)).2.1 = #[]) := by
                  intro body hbd
                  have hbd_sz : body.size = cur1.size - (tag.size + gt + 1) := by
                    rw [hbd, Array.size_extract]; omega
                  cases hci : findSubstr body #[60, 47] with
                  | none => simp
                  | some ci =>
                    dsimp only
                    have ⟨hcb, _⟩ := findSubstr_some_bounds body #[60, 47] ci hci
                    have hsz2 : (#[(60 : U8), 47] : OdinString).size = 2 := rfl
                    have ⟨hb1, hb2, hb3, hb4⟩ := xmlNextTagCloseSpec_bounds body tag ci (f + 1) (by omega)
                    exact ⟨by omega, by omega, fun ht => by have := hb3 ht; omega, hb4⟩
                by_cases hgtpos : gt > 0 ∧ tag.size + gt - 1 < cur1.size
                · rw [dite_eq_left hgtpos]
                  cases h47 : (cur1[tag.size + gt - 1]'(hgtpos.2) == (47 : U8))
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact hbody_bounds _ rfl
                  · simp only [↓reduceIte]
                    refine ⟨by simp, by simp [Array.size_extract]; omega,
                            fun _ => by simp [Array.size_extract]; omega,
                            fun h => by cases h⟩
                · rw [dite_eq_right hgtpos]
                  exact hbody_bounds _ rfl
    · simp

private abbrev XmlOuterSt := OdinString × OdinString × OdinString × OdinBool
private abbrev XmlInnerSt := OdinString × OdinString × I64 × OdinString × I64 × OdinString × I64 × U8 × OdinBool
private abbrev XmlTagRet := OdinString × OdinString × OdinBool

private def xmlCloseCond : XmlInnerSt → Result Bool :=
  fun st => pure (decide (st.2.2.1 ≥ (0 : I64)))

private def xmlCloseStep (tag : OdinString) : XmlInnerSt → Result (LoopStep XmlInnerSt XmlTagRet) :=
  fun st => do
    let (after, body, ci, cur, gt, inner, lt, nc, ok) := st
    let rem ← sliceSub body (ci + (2 : I64)) (← sliceLen body)
    if (← (if (← (if odinStringHasPrefix rem tag then do pure (decide ((← sliceLen rem) > (← sliceLen tag))) else pure false)) then do pure ((← sliceGet rem (← sliceLen tag)) == (62 : U8)) else pure false)) then
      return LoopStep.ret (← sliceSub body (0 : I64) ci, ← sliceSub rem ((← sliceLen tag) + (1 : I64)) (← sliceLen rem), true)
    let nr ← odinStringIndex rem #[(60 : U8), 47]
    if nr < (0 : I64) then
      return LoopStep.brk (after, body, ci, cur, gt, inner, lt, nc, ok)
    return LoopStep.cont (after, body, ci + ((2 : I64) + nr), cur, gt, inner, lt, nc, ok)

private def xmlOuterCond : XmlOuterSt → Result Bool :=
  fun st => do
    let (_, cur, _, _) := st
    pure (decide ((← sliceLen cur) > (0 : I64)))

private def xmlOuterStep (fuel : Nat) (tag : OdinString) : XmlOuterSt → Result (LoopStep XmlOuterSt XmlTagRet) :=
  fun st => do
    let (after, cur, inner, ok) := st
    let lt ← odinStringIndexByte cur (60 : U8)
    if (← (if lt < (0 : I64) then pure true else (do pure (decide (((lt + (1 : I64)) + (← sliceLen tag)) >= (← sliceLen cur)))))) then
      return LoopStep.ret (#[], #[], false)
    let cur ← sliceSub cur (lt + (1 : I64)) (← sliceLen cur)
    if !odinStringHasPrefix cur tag then
      return LoopStep.cont (after, cur, inner, ok)
    let nc ← sliceGet cur (← sliceLen tag)
    if nc == (47 : U8) then
      if (← (if ((← sliceLen tag) + (1 : I64)) < (← sliceLen cur) then (do pure ((← sliceGet cur ((← sliceLen tag) + (1 : I64))) == (62 : U8))) else pure false)) then
        return LoopStep.ret (#[], ← sliceSub cur ((← sliceLen tag) + (2 : I64)) (← sliceLen cur), true)
      return LoopStep.cont (after, cur, inner, ok)
    if nc != (62 : U8) && nc != (32 : U8) && nc != (9 : U8) && nc != (13 : U8) && nc != (10 : U8) then
      return LoopStep.cont (after, cur, inner, ok)
    let gt ← odinStringIndexByte (← sliceSub cur (← sliceLen tag) (← sliceLen cur)) (62 : U8)
    if gt < (0 : I64) then
      return LoopStep.ret (#[], #[], false)
    if (← (if gt > (0 : I64) then (do pure ((← sliceGet cur (((← sliceLen tag) + gt) - (1 : I64))) == (47 : U8))) else pure false)) then
      return LoopStep.ret (#[], ← sliceSub cur (((← sliceLen tag) + gt) + (1 : I64)) (← sliceLen cur), true)
    let body ← sliceSub cur (((← sliceLen tag) + gt) + (1 : I64)) (← sliceLen cur)
    let ci ← odinStringIndex body #[(60 : U8), 47]
    let lo_in ← whileLoop fuel xmlCloseCond (xmlCloseStep tag) (after, body, ci, cur, gt, inner, lt, nc, ok)
    match lo_in with
    | .ret r => pure (@LoopStep.ret XmlOuterSt XmlTagRet r)
    | .done _ => pure (@LoopStep.ret XmlOuterSt XmlTagRet (#[], #[], false))

private theorem xmlNextTagClose_while_eq (body tag : OdinString) (after cur inner : OdinString)
    (gt lt : I64) (nc : U8) (ok : OdinBool) (ci : Nat) (fuel : Nat)
    (hci : ci + 2 ≤ body.size) (hfuel : body.size - ci ≤ fuel) (hmax : (body.size : Int) ≤ i64MaxInt)
    (htag_max : (tag.size : Int) ≤ i64MaxInt) :
    (do
      let lo ← whileLoop fuel xmlCloseCond (xmlCloseStep tag) (after, body, Int64.ofInt (ci : Int), cur, gt, inner, lt, nc, ok)
      match lo with
      | .ret r => pure (@LoopStep.ret XmlOuterSt XmlTagRet r)
      | .done _ => pure (@LoopStep.ret XmlOuterSt XmlTagRet (#[], #[], false))) =
    .ok (@LoopStep.ret XmlOuterSt XmlTagRet (xmlNextTagCloseSpec body tag ci fuel)) := by
  induction fuel generalizing ci with
  | zero => omega
  | succ f ih =>
    rw [whileLoop_succ]
    conv => rhs; unfold xmlNextTagCloseSpec
    have hci_to : (Int64.ofInt (ci : Int)).toInt = (ci : Int) := int64_toInt_ofInt_nat (by omega)
    have hge0 : Int64.ofInt (ci : Int) ≥ (0 : I64) :=
      Int64.le_iff_toInt_le.mpr (by have h0 : (0 : I64).toInt = 0 := rfl; omega)
    have hcond_ok : xmlCloseCond (after, body, Int64.ofInt (ci : Int), cur, gt, inner, lt, nc, ok) = .ok true := by
      unfold xmlCloseCond; simp only [decide_eq_true hge0]; rfl
    rw [hcond_ok, result_bind_ok]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hstep_unfold : xmlCloseStep tag (after, body, Int64.ofInt (ci : Int), cur, gt, inner, lt, nc, ok) =
        (do
          let rem ← sliceSub body (Int64.ofInt (ci : Int) + (2 : I64)) (← sliceLen body)
          if (← (if (← (if odinStringHasPrefix rem tag then do pure (decide ((← sliceLen rem) > (← sliceLen tag))) else pure false)) then do pure ((← sliceGet rem (← sliceLen tag)) == (62 : U8)) else pure false)) then
            return LoopStep.ret (← sliceSub body (0 : I64) (Int64.ofInt (ci : Int)), ← sliceSub rem ((← sliceLen tag) + (1 : I64)) (← sliceLen rem), true)
          let nr ← odinStringIndex rem #[(60 : U8), 47]
          if nr < (0 : I64) then
            return LoopStep.brk (after, body, Int64.ofInt (ci : Int), cur, gt, inner, lt, nc, ok)
          return LoopStep.cont (after, body, Int64.ofInt (ci : Int) + ((2 : I64) + nr), cur, gt, inner, lt, nc, ok)) := rfl
    rw [hstep_unfold]
    have hci2 : Int64.ofInt (ci : Int) + (2 : I64) = Int64.ofInt ((ci + 2 : Nat) : Int) :=
      int64_add_ofNat (a := ci) (b := 2) (by omega)
    rw [hci2, sliceLen_of_size_le hmax, result_bind_ok]
    rw [sliceSub_of_nat (lo := ci + 2) (hi := body.size) (by omega) (Nat.le_refl _) hmax, result_bind_ok]
    generalize hrem_def : body.extract (ci + 2) body.size = rem
    have hrem_sz : rem.size = body.size - (ci + 2) := by rw [← hrem_def, Array.size_extract]; omega
    have hrem_max : (rem.size : Int) ≤ i64MaxInt := by omega
    have hrem_to : (Int64.ofInt (rem.size : Int)).toInt = (rem.size : Int) := int64_toInt_ofInt_nat hrem_max
    have htag_to : (Int64.ofInt (tag.size : Int)).toInt = (tag.size : Int) := int64_toInt_ofInt_nat htag_max
    have hnr_step :
        (do
          let nr ← odinStringIndex rem #[(60 : U8), 47]
          if nr < (0 : I64) then Result.ok (@LoopStep.brk XmlInnerSt XmlTagRet (after, body, Int64.ofInt (ci : Int), cur, gt, inner, lt, nc, ok))
          else Result.ok (@LoopStep.cont XmlInnerSt XmlTagRet (after, body, Int64.ofInt (ci : Int) + ((2 : I64) + nr), cur, gt, inner, lt, nc, ok))) =
        Result.ok (match findSubstr rem #[60, 47] with
          | none => @LoopStep.brk XmlInnerSt XmlTagRet (after, body, Int64.ofInt (ci : Int), cur, gt, inner, lt, nc, ok)
          | some nr => @LoopStep.cont XmlInnerSt XmlTagRet (after, body, Int64.ofInt ((ci + (2 + nr) : Nat) : Int), cur, gt, inner, lt, nc, ok)) := by
      rw [odinStringIndex_eq_findSubstr rem #[60, 47] hrem_max, result_bind_ok]
      cases hfs : findSubstr rem #[60, 47] with
      | none =>
        have hlt : ((-1 : I64) < (0 : I64)) := by decide
        simp only [hlt, ↓reduceIte]
      | some nr =>
        have ⟨hnb, _⟩ := findSubstr_some_bounds rem #[60, 47] nr hfs
        have hsz2 : (#[(60 : U8), 47] : OdinString).size = 2 := rfl
        have hnr_to : (Int64.ofInt (nr : Int)).toInt = (nr : Int) := int64_toInt_ofInt_nat (by omega)
        have hnot : ¬(Int64.ofInt (nr : Int) < (0 : I64)) := by
          intro hlt
          have hlt' : (Int64.ofInt (nr : Int)).toInt < (0 : I64).toInt := Int64.lt_iff_toInt_lt.mp hlt
          have h0 : (0 : I64).toInt = 0 := rfl; omega
        simp only [hnot, ↓reduceIte]
        have h2nr : (2 : I64) + Int64.ofInt (nr : Int) = Int64.ofInt ((2 + nr : Nat) : Int) :=
          int64_add_ofNat (a := 2) (b := nr) (by omega)
        have hcinr : Int64.ofInt (ci : Int) + Int64.ofInt ((2 + nr : Nat) : Int) =
            Int64.ofInt ((ci + (2 + nr) : Nat) : Int) := int64_add_ofNat (by omega)
        rw [h2nr, hcinr]
    cases hpref : odinStringHasPrefix rem tag
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, result_pure_eq, result_bind_ok]
      rw [hnr_step, result_bind_ok]
      cases hfs : findSubstr rem #[60, 47] with
      | none => rfl
      | some nr =>
        have ⟨hnb, _⟩ := findSubstr_some_bounds rem #[60, 47] nr hfs
        have hsz2 : (#[(60 : U8), 47] : OdinString).size = 2 := rfl
        have h := ih (ci + (2 + nr)) (by omega) (by omega)
        simpa only [result_pure_eq] using h
    · simp only [↓reduceIte, Bool.true_and]
      rw [sliceLen_of_size_le hrem_max, result_bind_ok, sliceLen_of_size_le htag_max, result_bind_ok]
      by_cases hgt_t : rem.size > tag.size
      · have hgt_i64 : Int64.ofInt (rem.size : Int) > Int64.ofInt (tag.size : Int) :=
          Int64.lt_iff_toInt_lt.mpr (by omega)
        simp only [decide_eq_true hgt_i64, hgt_t, decide_true, ↓reduceDIte, ↓reduceIte,
          result_pure_eq, result_bind_ok]
        rw [sliceGet_of_lt htag_to hgt_t, result_bind_ok]
        cases h62 : (rem[tag.size]'hgt_t == (62 : U8))
        · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
          rw [hnr_step, result_bind_ok]
          cases hfs : findSubstr rem #[60, 47] with
          | none => rfl
          | some nr =>
            have ⟨hnb, _⟩ := findSubstr_some_bounds rem #[60, 47] nr hfs
            have hsz2 : (#[(60 : U8), 47] : OdinString).size = 2 := rfl
            have h := ih (ci + (2 + nr)) (by omega) (by omega)
            simpa only [result_pure_eq] using h
        · simp only [↓reduceIte, result_bind_ok]
          rw [show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) from rfl,
              sliceSub_of_nat (lo := 0) (hi := ci) (Nat.zero_le _) (by omega) hmax, result_bind_ok]
          have ht1 : Int64.ofInt (tag.size : Int) + (1 : I64) = Int64.ofInt ((tag.size + 1 : Nat) : Int) :=
            int64_add_ofNat (a := tag.size) (b := 1) (by omega)
          rw [ht1, sliceSub_of_nat (lo := tag.size + 1) (hi := rem.size) (by omega) (Nat.le_refl _) hrem_max, result_bind_ok]
          rfl
      · have hnot_i64 : ¬(Int64.ofInt (rem.size : Int) > Int64.ofInt (tag.size : Int)) := by
          intro hlt
          have hlt' := Int64.lt_iff_toInt_lt.mp hlt; omega
        simp only [decide_eq_false hnot_i64, decide_eq_false hgt_t, Bool.false_eq_true, ↓reduceIte,
          result_pure_eq, result_bind_ok]
        rw [hnr_step, result_bind_ok]
        cases hfs : findSubstr rem #[60, 47] with
        | none => rfl
        | some nr =>
          have ⟨hnb, _⟩ := findSubstr_some_bounds rem #[60, 47] nr hfs
          have hsz2 : (#[(60 : U8), 47] : OdinString).size = 2 := rfl
          have h := ih (ci + (2 + nr)) (by omega) (by omega)
          simpa only [result_pure_eq] using h

private theorem xmlNextTagCloseSpec_fuel_irrel (body tag : OdinString) (ci f1 f2 : Nat)
    (hci : ci + 2 ≤ body.size) (hf1 : body.size - ci ≤ f1) (hf2 : body.size - ci ≤ f2) :
    xmlNextTagCloseSpec body tag ci f1 = xmlNextTagCloseSpec body tag ci f2 := by
  induction f1 generalizing ci f2 with
  | zero => omega
  | succ k1 ih =>
    cases f2 with
    | zero => omega
    | succ k2 =>
      unfold xmlNextTagCloseSpec
      dsimp only
      let rem := body.extract (ci + 2) body.size
      have hrem_sz : rem.size = body.size - (ci + 2) := by simp [rem, Array.size_extract]
      split
      · split
        · split
          · rfl
          · cases hfs : findSubstr rem #[60, 47] with
            | none => rfl
            | some nr =>
              have ⟨hnb, _⟩ := findSubstr_some_bounds rem #[60, 47] nr hfs
              have hsz2 : (#[(60 : U8), 47] : OdinString).size = 2 := rfl
              exact ih (ci + (2 + nr)) k2 (by omega) (by omega) (by omega)
        · rfl
      · cases hfs : findSubstr rem #[60, 47] with
        | none => rfl
        | some nr =>
          have ⟨hnb, _⟩ := findSubstr_some_bounds rem #[60, 47] nr hfs
          have hsz2 : (#[(60 : U8), 47] : OdinString).size = 2 := rfl
          exact ih (ci + (2 + nr)) k2 (by omega) (by omega) (by omega)

private theorem xml_next_tag_eq_spec (fuel : Nat) (src tag : OdinString)
    (hmax : ((src.size + tag.size : Nat) : Int) ≤ i64MaxInt)
    (hfuel : src.size + 1 ≤ fuel) :
    xml_next_tag fuel src tag = .ok (xmlNextTagSpec src tag fuel) := by
  have htag_max : (tag.size : Int) ≤ i64MaxInt := by omega
  have houter : ∀ f (cur after inner : OdinString) (ok : OdinBool),
      ((cur.size + tag.size : Nat) : Int) ≤ i64MaxInt → cur.size + 1 ≤ f → cur.size + 1 ≤ fuel →
      (do
        let lo_out ← whileLoop f xmlOuterCond (xmlOuterStep fuel tag) (after, cur, inner, ok)
        match lo_out with
        | .ret r => pure r
        | .done _ => pure (#[], #[], false)) =
      .ok (xmlNextTagSpec cur tag f) := by
    intro f
    induction f with
    | zero =>
      intro cur after inner ok _ hcur_le _
      omega
    | succ k ih =>
      intro cur after inner ok hcur_max hcur_le hcur_fuel
      rw [whileLoop_succ]
      conv => rhs; unfold xmlNextTagSpec
      have hcur_sz_max : (cur.size : Int) ≤ i64MaxInt := by omega
      have hcur_to : (Int64.ofInt (cur.size : Int)).toInt = (cur.size : Int) := int64_toInt_ofInt_nat hcur_sz_max
      by_cases hc0 : cur.size = 0
      · have hnot : ¬(Int64.ofInt (cur.size : Int) > (0 : I64)) := by rw [hc0]; decide
        have hcond_f : xmlOuterCond (after, cur, inner, ok) = .ok false := by
          unfold xmlOuterCond; dsimp only; rw [sliceLen_of_size_le hcur_sz_max, result_bind_ok, decide_eq_false hnot]; rfl
        rw [hcond_f, result_bind_ok]
        simp only [Bool.not_false, hc0, beq_self_eq_true, result_pure_eq, result_bind_ok, ↓reduceIte]
      · have hpos : Int64.ofInt (cur.size : Int) > (0 : I64) :=
          Int64.lt_iff_toInt_lt.mpr (by have h0 : (0 : I64).toInt = 0 := rfl; omega)
        have hcond_t : xmlOuterCond (after, cur, inner, ok) = .ok true := by
          unfold xmlOuterCond; dsimp only; rw [sliceLen_of_size_le hcur_sz_max, result_bind_ok, decide_eq_true hpos]; rfl
        have hne0 : (cur.size == 0) = false := beq_eq_false_iff_ne.mpr hc0
        rw [hcond_t, result_bind_ok]
        simp only [Bool.not_true, hne0, Bool.false_eq_true, ↓reduceIte]
        have hstep_u : xmlOuterStep fuel tag (after, cur, inner, ok) =
            (do
              let lt ← odinStringIndexByte cur (60 : U8)
              if (← (if lt < (0 : I64) then pure true else (do pure (decide (((lt + (1 : I64)) + (← sliceLen tag)) >= (← sliceLen cur)))))) then
                return LoopStep.ret (#[], #[], false)
              let cur ← sliceSub cur (lt + (1 : I64)) (← sliceLen cur)
              if !odinStringHasPrefix cur tag then
                return LoopStep.cont (after, cur, inner, ok)
              let nc ← sliceGet cur (← sliceLen tag)
              if nc == (47 : U8) then
                if (← (if ((← sliceLen tag) + (1 : I64)) < (← sliceLen cur) then (do pure ((← sliceGet cur ((← sliceLen tag) + (1 : I64))) == (62 : U8))) else pure false)) then
                  return LoopStep.ret (#[], ← sliceSub cur ((← sliceLen tag) + (2 : I64)) (← sliceLen cur), true)
                return LoopStep.cont (after, cur, inner, ok)
              if nc != (62 : U8) && nc != (32 : U8) && nc != (9 : U8) && nc != (13 : U8) && nc != (10 : U8) then
                return LoopStep.cont (after, cur, inner, ok)
              let gt ← odinStringIndexByte (← sliceSub cur (← sliceLen tag) (← sliceLen cur)) (62 : U8)
              if gt < (0 : I64) then
                return LoopStep.ret (#[], #[], false)
              if (← (if gt > (0 : I64) then (do pure ((← sliceGet cur (((← sliceLen tag) + gt) - (1 : I64))) == (47 : U8))) else pure false)) then
                return LoopStep.ret (#[], ← sliceSub cur (((← sliceLen tag) + gt) + (1 : I64)) (← sliceLen cur), true)
              let body ← sliceSub cur (((← sliceLen tag) + gt) + (1 : I64)) (← sliceLen cur)
              let ci ← odinStringIndex body #[(60 : U8), 47]
              let lo_in ← whileLoop fuel xmlCloseCond (xmlCloseStep tag) (after, body, ci, cur, gt, inner, lt, nc, ok)
              match lo_in with
              | .ret r => pure (@LoopStep.ret XmlOuterSt XmlTagRet r)
              | .done _ => pure (@LoopStep.ret XmlOuterSt XmlTagRet (#[], #[], false))) := rfl
        rw [hstep_u, odinStringIndexByte_eq_findByte cur (60 : U8) hcur_sz_max, result_bind_ok]
        cases hfb : findByte cur (60 : U8) with
        | none =>
          have hlt0 : ((-1 : I64) < (0 : I64)) := by decide
          simp only [hlt0, ↓reduceIte, result_pure_eq, result_bind_ok]
        | some lt =>
          have ⟨_, hlt_lt, _, _⟩ := findByteAux_some_props cur (60 : U8) 0 cur.size lt (by omega) hfb
          have hlt_to : (Int64.ofInt (lt : Int)).toInt = (lt : Int) := int64_toInt_ofInt_nat (by omega)
          have hnot_neg : ¬(Int64.ofInt (lt : Int) < (0 : I64)) := by
            intro h; have h' := Int64.lt_iff_toInt_lt.mp h; have h0 : (0 : I64).toInt = 0 := rfl; omega
          simp only [hnot_neg, ↓reduceIte]
          rw [sliceLen_of_size_le htag_max, result_bind_ok, sliceLen_of_size_le hcur_sz_max, result_bind_ok]
          have hlt1 : Int64.ofInt (lt : Int) + (1 : I64) = Int64.ofInt ((lt + 1 : Nat) : Int) :=
            int64_add_ofNat (a := lt) (b := 1) (by omega)
          have hlt1_tag : Int64.ofInt ((lt + 1 : Nat) : Int) + Int64.ofInt (tag.size : Int) =
              Int64.ofInt ((lt + 1 + tag.size : Nat) : Int) := int64_add_ofNat (by omega)
          have hlt1_tag_to : (Int64.ofInt ((lt + 1 + tag.size : Nat) : Int)).toInt = ((lt + 1 + tag.size : Nat) : Int) :=
            int64_toInt_ofInt_nat (by omega)
          rw [hlt1, hlt1_tag]
          by_cases hge : lt + 1 + tag.size ≥ cur.size
          · have hge_i64 : Int64.ofInt ((lt + 1 + tag.size : Nat) : Int) ≥ Int64.ofInt (cur.size : Int) :=
              Int64.le_iff_toInt_le.mpr (by omega)
            simp only [hge, decide_eq_true hge_i64, ↓reduceIte, result_pure_eq, result_bind_ok]
          · have hnot_ge : ¬(Int64.ofInt ((lt + 1 + tag.size : Nat) : Int) ≥ Int64.ofInt (cur.size : Int)) := by
              intro h; have h' := Int64.le_iff_toInt_le.mp h; omega
            simp only [hge, decide_eq_false hnot_ge, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
            rw [sliceSub_of_nat (lo := lt + 1) (hi := cur.size) (by omega) (Nat.le_refl _) hcur_sz_max, result_bind_ok]
            let cur1 := cur.extract (lt + 1) cur.size
            have hc1_sz_raw : (cur.extract (lt + 1) cur.size).size = cur.size - (lt + 1) := by simp [Array.size_extract]
            have hc1_sz : cur1.size = cur.size - (lt + 1) := hc1_sz_raw
            have hc1_max : (cur1.size : Int) ≤ i64MaxInt := by omega
            cases hp : odinStringHasPrefix cur1 tag
            · simp only [Bool.not_false, ↓reduceIte, result_bind_ok]
              have h := ih cur1 after inner ok (by omega) (by omega) (by omega)
              simpa only [result_pure_eq] using h
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hnc : tag.size < (cur.extract (lt + 1) cur.size).size := by omega
              have htag_to : (Int64.ofInt (tag.size : Int)).toInt = (tag.size : Int) := int64_toInt_ofInt_nat htag_max
              rw [dite_eq_left hnc]
              rw [sliceGet_of_lt htag_to hnc, result_bind_ok]
              generalize hnc_def : cur1[tag.size]'hnc = nc
              by_cases hsl47 : (nc == (47 : U8)) = true
              · simp only [hsl47, ↓reduceIte]
                rw [sliceLen_of_size_le hc1_max, result_bind_ok]
                have ht1 : Int64.ofInt (tag.size : Int) + (1 : I64) = Int64.ofInt ((tag.size + 1 : Nat) : Int) :=
                  int64_add_ofNat (a := tag.size) (b := 1) (by omega)
                have ht1_to : (Int64.ofInt ((tag.size + 1 : Nat) : Int)).toInt = ((tag.size + 1 : Nat) : Int) :=
                  int64_toInt_ofInt_nat (by omega)
                have hc1_to : (Int64.ofInt (cur1.size : Int)).toInt = (cur1.size : Int) := int64_toInt_ofInt_nat hc1_max
                rw [ht1]
                by_cases h2 : tag.size + 1 < (cur.extract (lt + 1) cur.size).size
                · have h2_i64 : Int64.ofInt ((tag.size + 1 : Nat) : Int) < Int64.ofInt (cur1.size : Int) :=
                    Int64.lt_iff_toInt_lt.mpr (by omega)
                  rw [dite_eq_left h2]
                  simp only [h2_i64, ↓reduceIte]
                  rw [sliceGet_of_lt ht1_to h2, result_bind_ok]
                  cases h62 : ((cur.extract (lt + 1) cur.size)[tag.size + 1]'h2 == (62 : U8))
                  · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
                    have h := ih cur1 after inner ok (by omega) (by omega) (by omega)
                    simpa only [result_pure_eq] using h
                  · simp only [↓reduceIte, result_bind_ok]
                    have ht2 : Int64.ofInt (tag.size : Int) + (2 : I64) = Int64.ofInt ((tag.size + 2 : Nat) : Int) :=
                      int64_add_ofNat (a := tag.size) (b := 2) (by omega)
                    rw [ht2, sliceSub_of_nat (lo := tag.size + 2) (hi := cur1.size) (by omega) (Nat.le_refl _) hc1_max, result_bind_ok]
                    rfl
                · have hnot2 : ¬(Int64.ofInt ((tag.size + 1 : Nat) : Int) < Int64.ofInt (cur1.size : Int)) := by
                    intro hlt2; have hlt2' := Int64.lt_iff_toInt_lt.mp hlt2; omega
                  rw [dite_eq_right h2]
                  simp only [hnot2, Bool.false_eq_true, ↓reduceIte, result_bind_ok]
                  have h := ih cur1 after inner ok (by omega) (by omega) (by omega)
                  simpa only [result_pure_eq] using h
              · simp only [hsl47, Bool.false_eq_true, ↓reduceIte]
                by_cases hbad : (nc != (62 : U8) && nc != (32 : U8) && nc != (9 : U8) && nc != (13 : U8) && nc != (10 : U8)) = true
                · simp only [hbad, ↓reduceIte, result_bind_ok]
                  have h := ih cur1 after inner ok (by omega) (by omega) (by omega)
                  simpa only [result_pure_eq] using h
                simp only [hbad, Bool.false_eq_true, ↓reduceIte]
                rw [sliceLen_of_size_le hc1_max, result_bind_ok]
                rw [sliceSub_of_nat (lo := tag.size) (hi := cur1.size) (by omega) (Nat.le_refl _) hc1_max, result_bind_ok]
                have hgt_sz : (cur1.extract tag.size cur1.size).size = cur1.size - tag.size := by
                  simp [Array.size_extract]
                rw [odinStringIndexByte_eq_findByte (cur1.extract tag.size cur1.size) (62 : U8) (by omega), result_bind_ok]
                cases hgt : findByte (cur1.extract tag.size cur1.size) (62 : U8) with
                | none =>
                  have hlt0 : ((-1 : I64) < (0 : I64)) := by decide
                  simp only [hlt0, ↓reduceIte, result_bind_ok]
                | some gt =>
                  dsimp only
                  have ⟨_, hgt_lt, _, _⟩ := findByteAux_some_props (cur1.extract tag.size cur1.size) (62 : U8) 0 _ gt (by omega) hgt
                  have hgt_to : (Int64.ofInt (gt : Int)).toInt = (gt : Int) := int64_toInt_ofInt_nat (by omega)
                  have hgt_notneg : ¬(Int64.ofInt (gt : Int) < (0 : I64)) := by
                    intro h; have h' := Int64.lt_iff_toInt_lt.mp h; have h0 : (0 : I64).toInt = 0 := rfl; omega
                  simp only [hgt_notneg, ↓reduceIte]
                  have htag_gt : Int64.ofInt (tag.size : Int) + Int64.ofInt (gt : Int) = Int64.ofInt ((tag.size + gt : Nat) : Int) :=
                    int64_add_ofNat (by omega)
                  have htag_gt_p1 : Int64.ofInt ((tag.size + gt : Nat) : Int) + (1 : I64) = Int64.ofInt ((tag.size + gt + 1 : Nat) : Int) :=
                    int64_add_ofNat (a := tag.size + gt) (b := 1) (by omega)
                  have hbody_inner :
                      (do
                        let body ← sliceSub cur1 (Int64.ofInt ((tag.size + gt : Nat) : Int) + (1 : I64)) (Int64.ofInt (cur1.size : Int))
                        let ci ← odinStringIndex body #[(60 : U8), 47]
                        let lo_in ← whileLoop fuel xmlCloseCond (xmlCloseStep tag)
                          (after, body, ci, cur1, Int64.ofInt (gt : Int), inner, Int64.ofInt (lt : Int), nc, ok)
                        match lo_in with
                        | .ret r => Result.ok (@LoopStep.ret XmlOuterSt XmlTagRet r)
                        | .done _ => Result.ok (@LoopStep.ret XmlOuterSt XmlTagRet (#[], #[], false))) =
                      Result.ok (@LoopStep.ret XmlOuterSt XmlTagRet
                        (let body := cur1.extract (tag.size + gt + 1) cur1.size
                         match findSubstr body #[60, 47] with
                         | none => (#[], #[], false)
                         | some ci => xmlNextTagCloseSpec body tag ci (k + 1))) := by
                    rw [htag_gt_p1,
                        sliceSub_of_nat (lo := tag.size + gt + 1) (hi := cur1.size) (by omega) (Nat.le_refl _) hc1_max,
                        result_bind_ok]
                    generalize hbd_def : cur1.extract (tag.size + gt + 1) cur1.size = body
                    have hbd_sz : body.size = cur1.size - (tag.size + gt + 1) := by rw [← hbd_def, Array.size_extract]; omega
                    rw [odinStringIndex_eq_findSubstr body #[60, 47] (by omega), result_bind_ok]
                    cases hci : findSubstr body #[60, 47] with
                    | none =>
                      dsimp only
                      have hneg : ¬((-1 : I64) ≥ (0 : I64)) := by decide
                      cases hfuel_eq : fuel with
                      | zero => omega
                      | succ f' =>
                        rw [whileLoop_succ]
                        have hcf : xmlCloseCond (after, body, (-1 : I64), cur1, Int64.ofInt (gt : Int), inner, Int64.ofInt (lt : Int), nc, ok) = .ok false := by
                          unfold xmlCloseCond; simp only [decide_eq_false hneg]; rfl
                        rw [hcf, result_bind_ok]
                        simp only [Bool.not_false, ↓reduceIte, result_pure_eq, result_bind_ok, hci]
                    | some ci =>
                      dsimp only
                      have ⟨hcb, _⟩ := findSubstr_some_bounds body #[60, 47] ci hci
                      have hsz2 : (#[(60 : U8), 47] : OdinString).size = 2 := rfl
                      have hclose := xmlNextTagClose_while_eq body tag after cur1 inner
                        (Int64.ofInt (gt : Int)) (Int64.ofInt (lt : Int)) nc ok ci fuel
                        (by omega) (by omega) (by omega) htag_max
                      simp only [result_pure_eq] at hclose
                      rw [hclose, hci]
                      dsimp only
                      rw [xmlNextTagCloseSpec_fuel_irrel body tag ci fuel (k + 1) (by omega) (by omega) (by omega)]
                  by_cases hgt0 : gt > 0
                  · have hgt_pos_i64 : Int64.ofInt (gt : Int) > (0 : I64) :=
                      Int64.lt_iff_toInt_lt.mpr (by have h0 : (0 : I64).toInt = 0 := rfl; omega)
                    have hcond_gt : gt > 0 ∧ tag.size + gt - 1 < cur1.size := ⟨hgt0, by omega⟩
                    rw [dite_eq_left hcond_gt]
                    simp only [hgt_pos_i64, ↓reduceIte]
                    rw [htag_gt]
                    have hsub1 : Int64.ofInt ((tag.size + gt : Nat) : Int) - (1 : I64) = Int64.ofInt ((tag.size + gt - 1 : Nat) : Int) :=
                      int64_sub_ofNat (a := tag.size + gt) (b := 1) (by omega) (by omega)
                    have hsub1_to : (Int64.ofInt ((tag.size + gt - 1 : Nat) : Int)).toInt = ((tag.size + gt - 1 : Nat) : Int) :=
                      int64_toInt_ofInt_nat (by omega)
                    rw [hsub1, sliceGet_of_lt hsub1_to (by omega), result_bind_ok, result_bind_ok]
                    cases hslash : (cur1[tag.size + gt - 1]'(by omega) == (47 : U8))
                    · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
                      rw [hbody_inner, result_bind_ok]; rfl
                    · simp only [↓reduceIte, result_bind_ok]
                      rw [htag_gt_p1,
                          sliceSub_of_nat (lo := tag.size + gt + 1) (hi := cur1.size) (by omega) (Nat.le_refl _) hc1_max,
                          result_bind_ok]; rfl
                  · have hgt_not_i64 : ¬(Int64.ofInt (gt : Int) > (0 : I64)) := by
                      intro h; have h' := Int64.lt_iff_toInt_lt.mp h
                      have h0 : (0 : I64).toInt = 0 := rfl; omega
                    have hcond_neg : ¬(gt > 0 ∧ tag.size + gt - 1 < cur1.size) := by omega
                    rw [dite_eq_right hcond_neg]
                    simp only [hgt_not_i64, ↓reduceIte, result_bind_ok, Bool.false_eq_true]
                    rw [htag_gt, hbody_inner, result_bind_ok]; rfl
  have hrew : xml_next_tag fuel src tag =
      (do
        let lo_out ← whileLoop fuel xmlOuterCond (xmlOuterStep fuel tag) (#[], src, #[], false)
        match lo_out with
        | .ret r => pure r
        | .done _ => pure (#[], #[], false)) := rfl
  rw [hrew]
  exact houter fuel src #[] #[] false hmax hfuel hfuel

/-- Universal termination, UB-freedom, and strictly-shrinking progress theorem for `xml_next_tag`:
    on any `(src, tag)` with `src.size + tag.size ≤ i64MaxInt` and `fuel ≥ src.size + 1`,
    `xml_next_tag` never hits UB, always returns bounded slices, and whenever `ok = true`,
    `after.size < src.size` (guaranteeing termination of all S3 ListObjectsV2/ListParts scan loops). -/
theorem xml_next_tag_terminates_and_shrinks (fuel : Nat) (src tag : OdinString)
    (hmax : ((src.size + tag.size : Nat) : Int) ≤ i64MaxInt)
    (hfuel : src.size + 1 ≤ fuel) :
    ∃ inner after ok,
      xml_next_tag fuel src tag = .ok (inner, after, ok) ∧
      inner.size ≤ src.size ∧
      after.size ≤ src.size ∧
      (ok = true → after.size < src.size) ∧
      (ok = false → inner = #[] ∧ after = #[]) := by
  have heq := xml_next_tag_eq_spec fuel src tag hmax hfuel
  have hbd := xmlNextTagSpec_bounds src tag fuel
  cases h : xmlNextTagSpec src tag fuel with
  | mk inner rest =>
    cases rest with
    | mk after ok =>
      rw [h] at heq hbd
      exact ⟨inner, after, ok, heq, hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2⟩

/-- Exact extraction of a well-formed self-closing tag `<tag/>after`. -/
theorem xml_next_tag_self_closing (fuel : Nat) (tag after : OdinString)
    (hfuel : (#[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after).size + 1 ≤ fuel)
    (hmax : (((#[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after).size + tag.size : Nat) : Int) ≤ i64MaxInt) :
    xml_next_tag fuel (#[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after) tag = .ok (#[], after, true) := by
  let src := #[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after
  have hsz_src : src.size = 1 + tag.size + 2 + after.size := by
    show (#[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after).size = _
    have h1 : (#[(60 : U8)] : OdinString).size = 1 := rfl
    have h2 : (#[(47 : U8), 62] : OdinString).size = 2 := rfl
    rw [Array.size_append, Array.size_append, Array.size_append, h1, h2]
  rw [xml_next_tag_eq_spec fuel src tag hmax hfuel]
  cases hf : fuel with
  | zero => omega
  | succ k =>
    unfold xmlNextTagSpec
    have hne0 : (src.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    have hsrc0 : src[0]'(by omega) = (60 : U8) := by
      have h0lt : 0 < src.size := by omega
      show (#[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after)[0]'h0lt = (60 : U8)
      rw [Array.getElem_append_left (by simp [Array.size_append]; omega)]
      rw [Array.getElem_append_left (by simp [Array.size_append]; omega)]
      rw [Array.getElem_append_left (by decide)]; rfl
    have hfb0 : findByte src (60 : U8) = some 0 := by
      unfold findByte
      exact findByteAux_of_first src (60 : U8) 0 src.size 0 (Nat.zero_le _) (by omega) (by omega) hsrc0 (fun _ _ _ h => by omega)
    rw [hfb0]
    have hlt_sz : ¬(0 + 1 + tag.size ≥ src.size) := by omega
    simp only [hlt_sz, ↓reduceIte]
    have hcur1 : src.extract (0 + 1) src.size = tag ++ #[(47 : U8), 62] ++ after := by
      have hs : src = #[(60 : U8)] ++ (tag ++ #[(47 : U8), 62] ++ after) := by
        show #[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after = _
        simp only [Array.append_assoc]
      have h1 : (#[(60 : U8)] : OdinString).size = 1 := rfl
      rw [hs]; exact array_extract_suffix #[(60 : U8)] (tag ++ #[(47 : U8), 62] ++ after)
    suffices hbody : ∀ cur1 : OdinString, cur1 = tag ++ #[(47 : U8), 62] ++ after →
        Result.ok
          (if (!odinStringHasPrefix cur1 tag) = true then xmlNextTagSpec cur1 tag k
           else if hnc : tag.size < cur1.size then
             let nc := cur1[tag.size]'hnc
             if nc == (47 : U8) then
               if h2 : tag.size + 1 < cur1.size then
                 if cur1[tag.size + 1]'h2 == (62 : U8) then
                   (#[], cur1.extract (tag.size + 2) cur1.size, true)
                 else xmlNextTagSpec cur1 tag k
               else xmlNextTagSpec cur1 tag k
             else if nc != (62 : U8) && nc != (32 : U8) && nc != (9 : U8) && nc != (13 : U8) && nc != (10 : U8) then
               xmlNextTagSpec cur1 tag k
             else
               match findByte (cur1.extract tag.size cur1.size) (62 : U8) with
               | none => (#[], #[], false)
               | some gt =>
                 if hgt : gt > 0 ∧ tag.size + gt - 1 < cur1.size then
                   if cur1[tag.size + gt - 1]'(hgt.2) == (47 : U8) then
                     (#[], cur1.extract (tag.size + gt + 1) cur1.size, true)
                   else
                     let body := cur1.extract (tag.size + gt + 1) cur1.size
                     match findSubstr body #[60, 47] with
                     | none => (#[], #[], false)
                     | some ci => xmlNextTagCloseSpec body tag ci (k + 1)
                 else
                   let body := cur1.extract (tag.size + gt + 1) cur1.size
                   match findSubstr body #[60, 47] with
                   | none => (#[], #[], false)
                   | some ci => xmlNextTagCloseSpec body tag ci (k + 1)
           else (#[], #[], false)) =
        .ok (#[], after, true) from hbody (src.extract (0 + 1) src.size) hcur1
    intro cur1 hcur1_eq
    subst hcur1_eq
    have hpref : odinStringHasPrefix (tag ++ #[(47 : U8), 62] ++ after) tag = true := by
      unfold odinStringHasPrefix
      have h1 : (tag ++ #[(47 : U8), 62] ++ after).extract 0 tag.size = tag := by
        rw [Array.append_assoc]
        apply Array.ext
        · simp
        · intro i h1 h2; rw [Array.getElem_extract, Array.getElem_append_left (by omega)]; congr 1; exact Nat.zero_add i
      rw [h1]
      simp only [Array.size_append, Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, and_true]; omega
    simp only [hpref, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hnc_lt : tag.size < (tag ++ #[(47 : U8), 62] ++ after).size := by
      have h2 : (#[(47 : U8), 62] : OdinString).size = 2 := rfl
      rw [Array.size_append, Array.size_append, h2]; omega
    simp only [hnc_lt, ↓reduceDIte]
    have hnc47 : (tag ++ #[(47 : U8), 62] ++ after)[tag.size]'hnc_lt = (47 : U8) := by
      rw [Array.getElem_append_left (by have h2 : (#[(47 : U8), 62] : OdinString).size = 2 := rfl; rw [Array.size_append, h2]; omega)]
      rw [Array.getElem_append_right (Nat.le_refl _)]
      have h0 : tag.size - tag.size = 0 := Nat.sub_self _
      have heq : (#[(47 : U8), 62])[tag.size - tag.size]'(by rw [h0]; decide) = (#[(47 : U8), 62])[0]'(by decide) := by congr 1
      exact heq
    rw [hnc47]
    have h2_lt : tag.size + 1 < (tag ++ #[(47 : U8), 62] ++ after).size := by
      have h2 : (#[(47 : U8), 62] : OdinString).size = 2 := rfl
      rw [Array.size_append, Array.size_append, h2]; omega
    have h62 : (tag ++ #[(47 : U8), 62] ++ after)[tag.size + 1]'h2_lt = (62 : U8) := by
      rw [Array.getElem_append_left (by have h2 : (#[(47 : U8), 62] : OdinString).size = 2 := rfl; rw [Array.size_append, h2]; omega)]
      rw [Array.getElem_append_right (by omega)]
      have h1 : tag.size + 1 - tag.size = 1 := by omega
      have heq : (#[(47 : U8), 62])[tag.size + 1 - tag.size]'(by rw [h1]; decide) = (#[(47 : U8), 62])[1]'(by decide) := by congr 1
      exact heq
    simp only [beq_self_eq_true, h2_lt, ↓reduceDIte, ↓reduceIte, h62]
    have hafter : (tag ++ #[(47 : U8), 62] ++ after).extract (tag.size + 2) (tag ++ #[(47 : U8), 62] ++ after).size = after := by
      have hszp : (tag ++ #[(47 : U8), 62]).size = tag.size + 2 := by
        have h2 : (#[(47 : U8), 62] : OdinString).size = 2 := rfl
        rw [Array.size_append, h2]
      rw [← hszp]
      exact array_extract_suffix (tag ++ #[(47 : U8), 62]) after
    rw [hafter]

/-- Fix-correctness theorem for former Stage 20 `xml_next_tag` slash-in-name bug (`xml.odin:75`):
    `<Code/foo>err</Code>` is now REJECTED (`Result.ok (#[], #[], false)`), while remaining
    lightweight-scanner scope boundaries (attribute `>`, nested same-name tags, closing-tag whitespace,
    and XML comments) are documented verbatim. -/
theorem xml_next_tag_rejects_slash_in_name :
    xml_next_tag 32 vecTagBugSlash tagCode = .ok (#[], #[], false) ∧
    xml_next_tag 32 vecTagBugAttrGt tagCode = .ok (vecAttrGtCorrupt, #[], true) ∧
    xml_next_tag 32 vecTagBugNested vecTagT = .ok (vecNestedInner, vecNestedAfter, true) ∧
    xml_next_tag 32 vecTagBugCloseWs tagCode = .ok (#[], #[], false) ∧
    (∃ after, xml_next_tag 64 vecTagBugComment tagCode = .ok (vecFake, after, true)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
  · rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
  · rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
  · rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
  · rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]
    exact ⟨(xmlNextTagSpec vecTagBugComment tagCode 64).2.1, by decide⟩

/-- Universal UB-freedom and termination of `parse_s3_error` on all S3 XML payloads. -/
theorem parse_s3_error_no_ub (fuel : Nat) (xml_text : OdinString)
    (hmax : ((xml_text.size + 7 : Nat) : Int) ≤ i64MaxInt) (hfuel : xml_text.size + 1 ≤ fuel) :
    ∃ code message ok, parse_s3_error fuel xml_text = .ok (code, message, ok) := by
  have ⟨eb, _, has_e, hE, heb_le, _, _, _⟩ :=
    xml_next_tag_terminates_and_shrinks fuel xml_text tagError (by change ((xml_text.size + 5 : Nat) : Int) ≤ i64MaxInt; omega) hfuel
  unfold parse_s3_error
  rw [show (#[(69 : U8), 114, 114, 111, 114] : OdinString) = tagError from rfl, hE, result_bind_ok]
  dsimp only
  generalize hsc_def : (if has_e = true then eb else xml_text) = scope
  have hsc_le : scope.size ≤ xml_text.size := by
    rw [← hsc_def]; cases has_e <;> simp [heb_le]
  have ⟨rc, _, hc, hC, hrc_le, _, _, _⟩ :=
    xml_next_tag_terminates_and_shrinks fuel scope tagCode (by change ((scope.size + 4 : Nat) : Int) ≤ i64MaxInt; omega) (by omega)
  have ⟨rm, _, hm, hM, hrm_le, _, _, _⟩ :=
    xml_next_tag_terminates_and_shrinks fuel scope tagMessage (by change ((scope.size + 7 : Nat) : Int) ≤ i64MaxInt; omega) (by omega)
  rw [show (#[(67 : U8), 111, 100, 101] : OdinString) = tagCode from rfl, hC, result_bind_ok]
  rw [show (#[(77 : U8), 101, 115, 115, 97, 103, 101] : OdinString) = tagMessage from rfl, hM, result_bind_ok]
  dsimp only
  cases hc <;> cases hm
  · exact ⟨#[], #[], false, rfl⟩
  · simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    have htrm := trimSpace_size_le rm
    rw [xml_unescape_exact fuel (odinStringTrimSpace rm) (by omega) (by omega), result_bind_ok]
    exact ⟨#[], xmlUnescapeSpec (odinStringTrimSpace rm), true, rfl⟩
  · simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have htrc := trimSpace_size_le rc
    rw [xml_unescape_exact fuel (odinStringTrimSpace rc) (by omega) (by omega), result_bind_ok]
    exact ⟨xmlUnescapeSpec (odinStringTrimSpace rc), #[], true, rfl⟩
  · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have htrc := trimSpace_size_le rc
    have htrm := trimSpace_size_le rm
    rw [xml_unescape_exact fuel (odinStringTrimSpace rc) (by omega) (by omega), result_bind_ok]
    rw [xml_unescape_exact fuel (odinStringTrimSpace rm) (by omega) (by omega), result_bind_ok]
    exact ⟨xmlUnescapeSpec (odinStringTrimSpace rc), xmlUnescapeSpec (odinStringTrimSpace rm), true, rfl⟩

private def vecS3ErrFullBody : OdinString :=
  #[60,67,111,100,101,62,78,111,83,117,99,104,75,101,121,60,47,67,111,100,101,62,60,77,101,115,115,97,103,101,62,97,38,97,109,112,59,98,60,47,77,101,115,115,97,103,101,62]

private theorem vec_s3_err_full_e :
    xml_next_tag 64 vecS3ErrFull tagError = .ok (vecS3ErrFullBody, #[], true) := by
  have h1 := xml_next_tag_eq_spec 64 vecS3ErrFull tagError (by decide) (by decide)
  have h2 : xmlNextTagSpec vecS3ErrFull tagError 64 = (vecS3ErrFullBody, #[], true) := by decide
  rw [h1, h2]

private theorem vec_s3_err_full_c :
    xml_next_tag 64 vecS3ErrFullBody tagCode =
      .ok (vecNoSuchKey, #[60,77,101,115,115,97,103,101,62,97,38,97,109,112,59,98,60,47,77,101,115,115,97,103,101,62], true) := by
  have h1 := xml_next_tag_eq_spec 64 vecS3ErrFullBody tagCode (by decide) (by decide)
  have h2 : xmlNextTagSpec vecS3ErrFullBody tagCode 64 =
      (vecNoSuchKey, #[60,77,101,115,115,97,103,101,62,97,38,97,109,112,59,98,60,47,77,101,115,115,97,103,101,62], true) := by decide
  rw [h1, h2]

private theorem vec_s3_err_full_m :
    xml_next_tag 64 vecS3ErrFullBody tagMessage = .ok (#[97,38,97,109,112,59,98], #[], true) := by
  have h1 := xml_next_tag_eq_spec 64 vecS3ErrFullBody tagMessage (by decide) (by decide)
  have h2 : xmlNextTagSpec vecS3ErrFullBody tagMessage 64 = (#[97,38,97,109,112,59,98], #[], true) := by decide
  rw [h1, h2]

private theorem vec_s3_err_full :
    parse_s3_error 64 vecS3ErrFull = .ok (vecNoSuchKey, vecAampB, true) := by
  unfold parse_s3_error
  rw [show (#[(69 : U8), 114, 114, 111, 114] : OdinString) = tagError from rfl, vec_s3_err_full_e, result_bind_ok]
  simp only [↓reduceIte]
  rw [show (#[(67 : U8), 111, 100, 101] : OdinString) = tagCode from rfl, vec_s3_err_full_c, result_bind_ok]
  rw [show (#[(77 : U8), 101, 115, 115, 97, 103, 101] : OdinString) = tagMessage from rfl, vec_s3_err_full_m, result_bind_ok]
  simp only [Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  rw [trimSpace_id_of_endpoints vecNoSuchKey (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [xml_unescape_exact 64 vecNoSuchKey (by decide) (by decide), result_bind_ok]
  rw [trimSpace_id_of_endpoints (#[97,38,97,109,112,59,98] : OdinString) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [xml_unescape_exact 64 (#[97,38,97,109,112,59,98] : OdinString) (by decide) (by decide), result_bind_ok]
  decide

private theorem vec_s3_err_bare :
    parse_s3_error 32 vecS3ErrBare = .ok (vecDenied, #[], true) := by
  unfold parse_s3_error
  have hE : xml_next_tag 32 vecS3ErrBare tagError = .ok (#[], #[], false) := by
    rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
  have hC : xml_next_tag 32 vecS3ErrBare tagCode = .ok (vecDenied, #[], true) := by
    rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
  have hM : xml_next_tag 32 vecS3ErrBare tagMessage = .ok (#[], #[], false) := by
    rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
  rw [show (#[(69 : U8), 114, 114, 111, 114] : OdinString) = tagError from rfl, hE, result_bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show (#[(67 : U8), 111, 100, 101] : OdinString) = tagCode from rfl, hC, result_bind_ok]
  rw [show (#[(77 : U8), 101, 115, 115, 97, 103, 101] : OdinString) = tagMessage from rfl, hM, result_bind_ok]
  simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [trimSpace_id_of_endpoints vecDenied (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [xml_unescape_exact 32 vecDenied (by decide) (by decide), result_bind_ok]
  decide

private theorem vec_s3_err_none :
    parse_s3_error 16 vecS3ErrNone = .ok (#[], #[], false) := by
  unfold parse_s3_error
  have hE : xml_next_tag 16 vecS3ErrNone tagError = .ok (#[], #[], false) := by
    rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
  have hC : xml_next_tag 16 vecS3ErrNone tagCode = .ok (#[], #[], false) := by
    rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
  have hM : xml_next_tag 16 vecS3ErrNone tagMessage = .ok (#[], #[], false) := by
    rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
  rw [show (#[(69 : U8), 114, 114, 111, 114] : OdinString) = tagError from rfl, hE, result_bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show (#[(67 : U8), 111, 100, 101] : OdinString) = tagCode from rfl, hC, result_bind_ok]
  rw [show (#[(77 : U8), 101, 115, 115, 97, 103, 101] : OdinString) = tagMessage from rfl, hM, result_bind_ok]
  rfl

/-- Golden AWS S3 `<Error>` XML parsing vectors for `parse_s3_error`. -/
theorem parse_s3_error_vectors :
    parse_s3_error 64 vecS3ErrFull = .ok (vecNoSuchKey, vecAampB, true) ∧
    parse_s3_error 32 vecS3ErrBare = .ok (vecDenied, #[], true) ∧
    parse_s3_error 16 vecS3ErrNone = .ok (#[], #[], false) :=
  ⟨vec_s3_err_full, vec_s3_err_bare, vec_s3_err_none⟩

private def isAsciiAllAux (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h < (128 : U8) then isAsciiAllAux s (i + 1) rem else false
    else true

private theorem isAsciiString_of_aux (s : OdinString) (h : isAsciiAllAux s 0 s.size = true) :
    isAsciiString s := by
  have hgen : ∀ i rem, i + rem = s.size → isAsciiAllAux s i rem = true →
      ∀ j (hj : j < s.size), i ≤ j → s[j]'hj < (128 : U8) := by
    intro i rem
    induction rem generalizing i with
    | zero => intro heq _ j hj hge; omega
    | succ k ih =>
      intro heq hall j hj hge
      unfold isAsciiAllAux at hall
      have hi : i < s.size := by omega
      simp only [hi, ↓reduceDIte] at hall
      by_cases hlt : s[i]'hi < (128 : U8)
      · simp only [hlt, ↓reduceIte] at hall
        by_cases heqj : j = i
        · subst heqj; exact hlt
        · exact ih (i + 1) (by omega) hall j hj (by omega)
      · simp only [hlt, ↓reduceIte] at hall; cases hall
  intro j hj
  exact hgen 0 s.size (by omega) h j hj (Nat.zero_le _)

private theorem array_any_eq_false_of_ascii (s : OdinString) (h : isAsciiString s) :
    s.any (fun b => b >= (128 : U8)) = false := by
  cases ha : s.any (fun b => b >= (128 : U8))
  · rfl
  · exfalso
    rw [Array.any_iff_exists] at ha
    rcases ha with ⟨i, hi, _, _, hge⟩
    exact u8_lt_128_not_ge_128 (h i hi) (of_decide_eq_true hge)

private theorem odinStringEqualFold_ascii (u v : OdinString)
    (hu : isAsciiString u) (hv : isAsciiString v) :
    odinStringEqualFold u v = .ok (asciiCaseEq u v) := by
  unfold odinStringEqualFold asciiCaseEq
  rw [array_any_eq_false_of_ascii u hu, array_any_eq_false_of_ascii v hv]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases u.size != v.size <;> simp

private theorem trimSpace_ascii (s : OdinString) (h : isAsciiString s) :
    isAsciiString (odinStringTrimSpace s) := by
  unfold odinStringTrimSpace
  intro i hi
  rw [Array.getElem_extract]
  exact h _ _

/-- Universal specification of `xml_is_truncated` in terms of `xml_next_tag` and case-insensitive `"true"`. -/
theorem xml_is_truncated_spec (fuel : Nat) (root tr after : OdinString) (ok : OdinBool)
    (htag : xml_next_tag fuel root tagIsTruncated = .ok (tr, after, ok))
    (hasc : ok = true → isAsciiString tr) :
    xml_is_truncated fuel root =
      .ok (if ok then asciiCaseEq (odinStringTrimSpace tr) strTrueLower else false) := by
  unfold xml_is_truncated
  rw [show (#[(73 : U8), 115, 84, 114, 117, 110, 99, 97, 116, 101, 100] : OdinString) = tagIsTruncated from rfl,
      htag, result_bind_ok]
  dsimp only
  cases ok
  · rfl
  · simp only [↓reduceIte]
    have htr_asc : isAsciiString (odinStringTrimSpace tr) := trimSpace_ascii tr (hasc rfl)
    have htrue_asc : isAsciiString strTrueLower := isAsciiString_of_aux strTrueLower (by decide)
    rw [show (#[(116 : U8), 114, 117, 101] : OdinString) = strTrueLower from rfl,
        odinStringEqualFold_ascii _ _ htr_asc htrue_asc]

/-- Concrete AWS S3 `ListBucketResult` `<IsTruncated>` golden vectors. -/
theorem xml_is_truncated_vectors :
    xml_is_truncated 40 vecTruncTrue = .ok true ∧
    xml_is_truncated 40 vecTruncUpperSp = .ok true ∧
    xml_is_truncated 40 vecTruncFalse = .ok false ∧
    xml_is_truncated 40 vecTruncSelfClose = .ok false ∧
    xml_is_truncated 16 vecS3ErrNone = .ok false := by
  have htUpSp : odinStringTrimSpace (#[(32 : U8), 84, 82, 85, 69, 32] : OdinString) = #[84, 82, 85, 69] := by
    unfold odinStringTrimSpace; dsimp only
    have hsz : (#[(32 : U8), 84, 82, 85, 69, 32] : OdinString).size = 6 := rfl
    rw [hsz]
    have hlo : odinTrimLeftSpaceAux (#[(32 : U8), 84, 82, 85, 69, 32] : OdinString) 0 6 = 1 := by
      rw [trimLeft_ascii_step _ 0 5 (by decide) (by decide),
          trimLeft_ascii_stop _ 1 4 (by decide) (by decide) (by decide)]
    rw [hlo]
    have hhi : odinTrimRightSpaceAux (#[(32 : U8), 84, 82, 85, 69, 32] : OdinString) 1 6 (6 - 1) = 5 := by
      change odinTrimRightSpaceAux _ 1 6 5 = 5
      rw [trimRight_ascii_step _ 1 6 4 (by decide) (by decide),
          trimRight_ascii_stop _ 1 5 3 (by decide) (by decide) (by decide)]
    rw [hhi]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : xml_next_tag 40 vecTruncTrue tagIsTruncated = .ok (strTrueLower, #[], true) := by
      rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
    rw [xml_is_truncated_spec 40 vecTruncTrue strTrueLower #[] true h1 (fun _ => isAsciiString_of_aux _ (by decide))]
    rw [trimSpace_id_of_endpoints strTrueLower (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
  · have h1 : xml_next_tag 40 vecTruncUpperSp tagIsTruncated = .ok (#[32, 84, 82, 85, 69, 32], #[], true) := by
      rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
    rw [xml_is_truncated_spec 40 vecTruncUpperSp #[32, 84, 82, 85, 69, 32] #[] true h1 (fun _ => isAsciiString_of_aux _ (by decide))]
    rw [htUpSp]; decide
  · have h1 : xml_next_tag 40 vecTruncFalse tagIsTruncated = .ok (#[102, 97, 108, 115, 101], #[], true) := by
      rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
    rw [xml_is_truncated_spec 40 vecTruncFalse #[102, 97, 108, 115, 101] #[] true h1 (fun _ => isAsciiString_of_aux _ (by decide))]
    rw [trimSpace_id_of_endpoints (#[102, 97, 108, 115, 101] : OdinString) (by decide) (by decide) (by decide) (by decide) (by decide)]; decide
  · have h1 : xml_next_tag 40 vecTruncSelfClose tagIsTruncated = .ok (#[], #[], true) := by
      rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
    rw [xml_is_truncated_spec 40 vecTruncSelfClose #[] #[] true h1 (fun _ => isAsciiString_of_aux _ (by decide))]
    have ht0 : odinStringTrimSpace (#[] : OdinString) = #[] := by
      unfold odinStringTrimSpace odinTrimLeftSpaceAux odinTrimRightSpaceAux; decide
    rw [ht0]; decide
  · have h1 : xml_next_tag 16 vecS3ErrNone tagIsTruncated = .ok (#[], #[], false) := by
      rw [xml_next_tag_eq_spec _ _ _ (by decide) (by decide)]; decide
    rw [xml_is_truncated_spec 16 vecS3ErrNone #[] #[] false h1 (fun h => by cases h)]
    rfl

end TinyQueryVerified.Stage20S3XmlProof
