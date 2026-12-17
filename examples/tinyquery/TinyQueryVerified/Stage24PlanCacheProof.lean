import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24PlanCacheCaptured
import TinyQueryVerified.Stage24PlanCacheSpec

open LeadinTrusted
open TinyQueryVerified.Stage24PlanCacheCaptured
open TinyQueryVerified.Stage24PlanCacheSpec

namespace TinyQueryVerified.Stage24PlanCacheProof

private theorem not_isSpace2_of_ascii {b0 b1 : U8} (h : b0 < (128 : U8)) :
    odinIsSpace2 b0 b1 = false := by
  unfold odinIsSpace2
  have hne : b0 ≠ (0xC2 : U8) := by
    intro heq; subst heq; exact absurd h (by decide)
  have hbeq : (b0 == (0xC2 : U8)) = false := beq_false_of_ne hne
  simp [hbeq]

private theorem not_isSpace3_of_ascii {b0 b1 b2 : U8} (h : b0 < (128 : U8)) :
    odinIsSpace3 b0 b1 b2 = false := by
  unfold odinIsSpace3
  have h1 : (b0 == (0xE1 : U8)) = false := beq_false_of_ne (by intro heq; subst heq; exact absurd h (by decide))
  have h2 : (b0 == (0xE2 : U8)) = false := beq_false_of_ne (by intro heq; subst heq; exact absurd h (by decide))
  have h3 : (b0 == (0xE3 : U8)) = false := beq_false_of_ne (by intro heq; subst heq; exact absurd h (by decide))
  simp [h1, h2, h3]

private theorem trimLeftSpaceAux_at_nonspace (s : OdinString) (i rem : Nat)
    (hi : i < s.size) (hascii : s[i]'hi < (128 : U8))
    (hns : odinIsAsciiSpace (s[i]'hi) = false) :
    odinTrimLeftSpaceAux s i (rem + 1) = i := by
  unfold odinTrimLeftSpaceAux
  simp only [hi, ↓reduceDIte, hns, Bool.false_eq_true, ↓reduceIte]
  split
  · rw [not_isSpace2_of_ascii hascii]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rw [not_isSpace3_of_ascii hascii]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rfl
  · rfl

private theorem trimLeftSpaceAux_all_ascii_space (s : OdinString) :
    ∀ rem i, i + rem = s.size →
      (∀ j (hj : j < s.size), i ≤ j → odinIsAsciiSpace (s[j]'hj) = true) →
      odinTrimLeftSpaceAux s i rem = s.size := by
  intro rem
  induction rem with
  | zero =>
    intro i hi _
    simp only [odinTrimLeftSpaceAux]; omega
  | succ rem ih =>
    intro i hi hall
    unfold odinTrimLeftSpaceAux
    have hlt : i < s.size := by omega
    have hsp : odinIsAsciiSpace (s[i]'hlt) = true := hall i hlt (Nat.le_refl i)
    simp only [hlt, ↓reduceDIte, hsp, ↓reduceIte]
    exact ih (i + 1) (by omega) (fun j hj hge => hall j hj (by omega))

private theorem scanNonSpaceAux_stop_ascii (s : OdinString) (stop : Nat) (hstop : stop ≤ s.size)
    (hend : ∀ (hs : stop < s.size), odinIsAsciiSpace (s[stop]'hs) = true) :
    ∀ rem i, i ≤ stop → i + rem = s.size →
      (∀ j (hj : j < stop), i ≤ j → s[j]'(by omega) < (128 : U8) ∧ odinIsAsciiSpace (s[j]'(by omega)) = false) →
      odinScanNonSpaceAux s i rem = stop := by
  intro rem
  induction rem with
  | zero =>
    intro i hle hi _
    simp only [odinScanNonSpaceAux]; omega
  | succ rem ih =>
    intro i hle hi hall
    unfold odinScanNonSpaceAux
    by_cases heq : i = stop
    · subst heq
      by_cases hlt : i < s.size
      · have hsp := hend hlt
        simp only [hlt, ↓reduceDIte, hsp, ↓reduceIte]
      · simp only [hlt, ↓reduceDIte]
    · have hlt_stop : i < stop := by omega
      have hlt : i < s.size := by omega
      have ⟨hascii, hns⟩ := hall i hlt_stop (Nat.le_refl i)
      simp only [hlt, ↓reduceDIte, hns, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (i + 1) (by omega) (by omega) (fun j hj hge => hall j hj (by omega))
      split
      · rw [not_isSpace2_of_ascii hascii]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rw [not_isSpace3_of_ascii hascii]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hrec
        · exact hrec
      · exact hrec

private theorem scanNonSpaceAux_stop_space2 (s : OdinString) (stop : Nat) (hstop : stop + 1 < s.size)
    (hns0 : odinIsAsciiSpace (s[stop]'(by omega)) = false)
    (hsp2 : odinIsSpace2 (s[stop]'(by omega)) (s[stop + 1]'hstop) = true) :
    ∀ rem i, i ≤ stop → i + rem = s.size →
      (∀ j (hj : j < stop), i ≤ j → s[j]'(by omega) < (128 : U8) ∧ odinIsAsciiSpace (s[j]'(by omega)) = false) →
      odinScanNonSpaceAux s i rem = stop := by
  intro rem
  induction rem with
  | zero =>
    intro i hle hi _
    simp only [odinScanNonSpaceAux]; omega
  | succ rem ih =>
    intro i hle hi hall
    unfold odinScanNonSpaceAux
    by_cases heq : i = stop
    · subst heq
      have hlt : i < s.size := by omega
      simp only [hlt, ↓reduceDIte, hns0, Bool.false_eq_true, ↓reduceIte, hstop, hsp2]
    · have hlt_stop : i < stop := by omega
      have hlt : i < s.size := by omega
      have ⟨hascii, hns⟩ := hall i hlt_stop (Nat.le_refl i)
      simp only [hlt, ↓reduceDIte, hns, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (i + 1) (by omega) (by omega) (fun j hj hge => hall j hj (by omega))
      split
      · rw [not_isSpace2_of_ascii hascii]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rw [not_isSpace3_of_ascii hascii]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hrec
        · exact hrec
      · exact hrec

private theorem array_extract_append_left (a b : OdinString) :
    (a ++ b).extract 0 a.size = a := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append]; omega
  · intro i h1 h2
    simp only [Array.getElem_extract, Nat.zero_add]
    exact Array.getElem_append_left h2

private theorem array_extract_append_right (a b : OdinString) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append]; omega
  · intro i h1 h2
    simp only [Array.getElem_extract]
    rw [Array.getElem_append_right (by omega)]
    have hidx : a.size + i - a.size = i := by omega
    simp only [hidx]

private theorem array_extract_self (a : OdinString) :
    a.extract 0 a.size = a := by
  apply Array.ext
  · simp only [Array.size_extract]; omega
  · intro i h1 h2
    simp only [Array.getElem_extract, Nat.zero_add]

private theorem array_extract_empty (a : OdinString) :
    a.extract a.size a.size = #[] := by
  apply Array.ext
  · have h0 : (#[] : OdinString).size = 0 := rfl
    simp only [Array.size_extract]; omega
  · intro i h1 h2; simp at h2

private theorem fieldsIterator_of_ascii_whitespace (s : OdinString) (hw : isAsciiWhitespace s) :
    odinStringFieldsIterator s = (#[], false, s) := by
  unfold odinStringFieldsIterator
  have ht : odinTrimLeftSpaceAux s 0 s.size = s.size :=
    trimLeftSpaceAux_all_ascii_space s s.size 0 (by omega) (fun j hj _ => hw j hj)
  rw [ht]
  simp only [Nat.le_refl, ↓reduceIte]

private theorem fieldsIterator_token_only (t : OdinString) (ht : isAsciiToken t) :
    odinStringFieldsIterator t = (t, true, #[]) := by
  obtain ⟨hpos, hall⟩ := ht
  unfold odinStringFieldsIterator
  have hstart : odinTrimLeftSpaceAux t 0 t.size = 0 := by
    cases hsz : t.size with
    | zero => omega
    | succ m =>
      have h0 : 0 < t.size := by omega
      have ⟨ha, hns⟩ := hall 0 h0
      exact trimLeftSpaceAux_at_nonspace t 0 m h0 ha hns
  rw [hstart]
  have hnotge : ¬(0 ≥ t.size) := by omega
  simp only [hnotge, ↓reduceIte, Nat.sub_zero]
  have hfin : odinScanNonSpaceAux t 0 t.size = t.size :=
    scanNonSpaceAux_stop_ascii t t.size (Nat.le_refl _) (fun hs => absurd hs (Nat.lt_irrefl _))
      t.size 0 (Nat.zero_le _) (by omega) (fun j hj _ => hall j hj)
  rw [hfin, array_extract_self, array_extract_empty]

private theorem fieldsIterator_token_sp1_tail (sp : U8) (hsp : odinIsAsciiSpace sp = true)
    (t tail : OdinString) (ht : isAsciiToken t) :
    odinStringFieldsIterator (t ++ (#[sp] ++ tail)) = (t, true, #[sp] ++ tail) := by
  obtain ⟨hpos, hall⟩ := ht
  generalize hs_def : t ++ (#[sp] ++ tail) = s
  have hsp_sz : (#[sp] : OdinString).size = 1 := rfl
  have hsz : s.size = t.size + (1 + tail.size) := by
    rw [← hs_def, Array.size_append, Array.size_append, hsp_sz]
  unfold odinStringFieldsIterator
  have hstart : odinTrimLeftSpaceAux s 0 s.size = 0 := by
    cases hs : s.size with
    | zero => omega
    | succ m =>
      have h0 : 0 < s.size := by omega
      have hget : s[0]'h0 = t[0]'hpos := by
        subst hs_def; exact Array.getElem_append_left hpos
      have ⟨ha, hns⟩ := hall 0 hpos
      rw [← hget] at ha hns
      exact trimLeftSpaceAux_at_nonspace s 0 m h0 ha hns
  rw [hstart]
  have hnotge : ¬(0 ≥ s.size) := by omega
  simp only [hnotge, ↓reduceIte, Nat.sub_zero]
  have hfin : odinScanNonSpaceAux s 0 s.size = t.size := by
    apply scanNonSpaceAux_stop_ascii s t.size (by omega)
    · intro hs
      have hget : s[t.size]'hs = sp := by
        subst hs_def
        rw [Array.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self]
        rw [Array.getElem_append_left (by rw [hsp_sz]; omega)]
        rfl
      rw [hget]; exact hsp
    · exact Nat.zero_le _
    · omega
    · intro j hj _
      have hget : s[j]'(by omega) = t[j]'hj := by
        subst hs_def; exact Array.getElem_append_left hj
      rw [hget]
      exact hall j hj
  rw [hfin, ← hs_def, array_extract_append_left, array_extract_append_right]

private theorem fieldsIterator_sp1_token (sp : U8) (hsp : odinIsAsciiSpace sp = true)
    (t : OdinString) (ht : isAsciiToken t) :
    odinStringFieldsIterator (#[sp] ++ t) = (t, true, #[]) := by
  obtain ⟨hpos, hall⟩ := ht
  generalize hs_def : #[sp] ++ t = s
  have hsp_sz : (#[sp] : OdinString).size = 1 := rfl
  have hsz : s.size = 1 + t.size := by
    rw [← hs_def, Array.size_append, hsp_sz]
  unfold odinStringFieldsIterator
  have hstart : odinTrimLeftSpaceAux s 0 s.size = 1 := by
    have hsz2 : s.size = t.size + 1 := by omega
    rw [hsz2]
    unfold odinTrimLeftSpaceAux
    have h0 : 0 < s.size := by omega
    have hget0 : s[0]'h0 = sp := by
      subst hs_def
      rw [Array.getElem_append_left (by rw [hsp_sz]; omega)]
      rfl
    simp only [h0, ↓reduceDIte, hget0, hsp, ↓reduceIte, Nat.zero_add]
    cases ht_sz : t.size with
    | zero => omega
    | succ m =>
      have h1 : 1 < s.size := by omega
      have hget1 : s[1]'h1 = t[0]'(by omega) := by
        subst hs_def
        rw [Array.getElem_append_right (by rw [hsp_sz]; exact Nat.le_refl _)]
        rfl
      have ⟨ha, hns⟩ := hall 0 (by omega)
      rw [← hget1] at ha hns
      exact trimLeftSpaceAux_at_nonspace s 1 m h1 ha hns
  rw [hstart]
  have hnotge : ¬(1 ≥ s.size) := by omega
  simp only [hnotge, ↓reduceIte]
  have hfin : odinScanNonSpaceAux s 1 (s.size - 1) = s.size := by
    apply scanNonSpaceAux_stop_ascii s s.size (Nat.le_refl _) (fun hs => absurd hs (Nat.lt_irrefl _))
    · omega
    · omega
    · intro j hj hge
      have hget : s[j]'hj = t[j - 1]'(by omega) := by
        subst hs_def
        rw [Array.getElem_append_right (by rw [hsp_sz]; omega)]
        rfl
      rw [hget]
      exact hall (j - 1) (by omega)
  rw [hfin]
  have hex1 : s.extract 1 s.size = t := by
    subst hs_def
    exact array_extract_append_right #[sp] t
  rw [hex1, array_extract_empty]

private theorem fieldsIterator_sp1_token_sp1_tail (sp : U8) (hsp : odinIsAsciiSpace sp = true)
    (t tail : OdinString) (ht : isAsciiToken t) :
    odinStringFieldsIterator (#[sp] ++ (t ++ (#[sp] ++ tail))) = (t, true, #[sp] ++ tail) := by
  obtain ⟨hpos, hall⟩ := ht
  generalize hs_def : #[sp] ++ (t ++ (#[sp] ++ tail)) = s
  have hsp_sz : (#[sp] : OdinString).size = 1 := rfl
  have hsz : s.size = 1 + t.size + (1 + tail.size) := by
    rw [← hs_def, Array.size_append, Array.size_append, Array.size_append, hsp_sz]
    omega
  unfold odinStringFieldsIterator
  have hstart : odinTrimLeftSpaceAux s 0 s.size = 1 := by
    have hsz2 : s.size = (t.size + (1 + tail.size)) + 1 := by omega
    rw [hsz2]
    unfold odinTrimLeftSpaceAux
    have h0 : 0 < s.size := by omega
    have hget0 : s[0]'h0 = sp := by
      subst hs_def
      rw [Array.getElem_append_left (by rw [hsp_sz]; omega)]
      rfl
    simp only [h0, ↓reduceDIte, hget0, hsp, ↓reduceIte, Nat.zero_add]
    have h1 : 1 < s.size := by omega
    have hget1 : s[1]'h1 = t[0]'hpos := by
      subst hs_def
      rw [Array.getElem_append_right (by rw [hsp_sz]; exact Nat.le_refl _)]
      exact Array.getElem_append_left hpos
    have ⟨ha, hns⟩ := hall 0 hpos
    rw [← hget1] at ha hns
    have hrem : t.size + (1 + tail.size) = (t.size + tail.size) + 1 := by omega
    rw [hrem]
    exact trimLeftSpaceAux_at_nonspace s 1 (t.size + tail.size) h1 ha hns
  rw [hstart]
  have hnotge : ¬(1 ≥ s.size) := by omega
  simp only [hnotge, ↓reduceIte]
  have hfin : odinScanNonSpaceAux s 1 (s.size - 1) = 1 + t.size := by
    apply scanNonSpaceAux_stop_ascii s (1 + t.size) (by omega)
    · intro hs
      have hget : s[1 + t.size]'hs = sp := by
        subst hs_def
        rw [Array.getElem_append_right (by rw [hsp_sz]; omega)]
        have hidx : 1 + t.size - (#[sp] : OdinString).size = t.size := by rw [hsp_sz]; omega
        simp only [hidx]
        rw [Array.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self]
        rw [Array.getElem_append_left (by rw [hsp_sz]; omega)]
        rfl
      rw [hget]; exact hsp
    · omega
    · omega
    · intro j hj hge
      have hget : s[j]'(by omega) = t[j - 1]'(by omega) := by
        subst hs_def
        rw [Array.getElem_append_right (by rw [hsp_sz]; omega)]
        have hidx : j - (#[sp] : OdinString).size = j - 1 := by rw [hsp_sz]
        simp only [hidx]
        exact Array.getElem_append_left (by omega)
      rw [hget]
      exact hall (j - 1) (by omega)
  rw [hfin]
  have hex1 : s.extract 1 (1 + t.size) = t := by
    apply Array.ext
    · simp only [Array.size_extract]; omega
    · intro i h1 h2
      simp only [Array.getElem_extract]
      subst hs_def
      rw [Array.getElem_append_right (by rw [hsp_sz]; omega)]
      have hidx : 1 + i - (#[sp] : OdinString).size = i := by rw [hsp_sz]; omega
      simp only [hidx]
      exact Array.getElem_append_left h2
  have hex2 : s.extract (1 + t.size) s.size = #[sp] ++ tail := by
    apply Array.ext
    · simp only [Array.size_extract, Array.size_append, hsp_sz]; omega
    · intro i h1 h2
      simp only [Array.getElem_extract]
      subst hs_def
      rw [Array.getElem_append_right (by rw [hsp_sz]; omega)]
      have hidx : 1 + t.size + i - (#[sp] : OdinString).size = t.size + i := by rw [hsp_sz]; omega
      simp only [hidx]
      rw [Array.getElem_append_right (by omega)]
      have hidx2 : t.size + i - t.size = i := by omega
      simp only [hidx2]
  rw [hex1, hex2]

private theorem fieldsIterator_token_nbsp_token (t1 t2 : OdinString)
    (ht1 : isAsciiToken t1) (ht2 : isAsciiToken t2) :
    let nbsp : OdinString := #[(194 : U8), (160 : U8)]
    odinStringFieldsIterator (t1 ++ (nbsp ++ t2)) = (t1, true, nbsp ++ t2) ∧
    odinStringFieldsIterator (nbsp ++ t2) = (t2, true, #[]) := by
  intro nbsp
  have hnb_sz : nbsp.size = 2 := rfl
  constructor
  · obtain ⟨hpos, hall⟩ := ht1
    generalize hs_def : t1 ++ (nbsp ++ t2) = s
    have hsz : s.size = t1.size + (2 + t2.size) := by
      rw [← hs_def, Array.size_append, Array.size_append, hnb_sz]
    unfold odinStringFieldsIterator
    have hstart : odinTrimLeftSpaceAux s 0 s.size = 0 := by
      cases hs : s.size with
      | zero => omega
      | succ m =>
        have h0 : 0 < s.size := by omega
        have hget : s[0]'h0 = t1[0]'hpos := by
          subst hs_def; exact Array.getElem_append_left hpos
        have ⟨ha, hns⟩ := hall 0 hpos
        rw [← hget] at ha hns
        exact trimLeftSpaceAux_at_nonspace s 0 m h0 ha hns
    rw [hstart]
    have hnotge : ¬(0 ≥ s.size) := by omega
    simp only [hnotge, ↓reduceIte, Nat.sub_zero]
    have hst1 : t1.size + 1 < s.size := by omega
    have hget0 : s[t1.size]'(by omega) = (194 : U8) := by
      subst hs_def
      rw [Array.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self]
      rw [Array.getElem_append_left (by rw [hnb_sz]; omega)]
      rfl
    have hget1 : s[t1.size + 1]'hst1 = (160 : U8) := by
      subst hs_def
      rw [Array.getElem_append_right (by omega)]
      have hidx : t1.size + 1 - t1.size = 1 := by omega
      simp only [hidx]
      rw [Array.getElem_append_left (by rw [hnb_sz]; omega)]
      rfl
    have hfin : odinScanNonSpaceAux s 0 s.size = t1.size := by
      apply scanNonSpaceAux_stop_space2 s t1.size hst1
      · rw [hget0]; decide
      · rw [hget0, hget1]; decide
      · exact Nat.zero_le _
      · omega
      · intro j hj _
        have hget : s[j]'(by omega) = t1[j]'hj := by
          subst hs_def; exact Array.getElem_append_left hj
        rw [hget]; exact hall j hj
    rw [hfin, ← hs_def, array_extract_append_left, array_extract_append_right]
  · obtain ⟨hpos, hall⟩ := ht2
    generalize hs_def : nbsp ++ t2 = s
    have hsz : s.size = 2 + t2.size := by
      rw [← hs_def, Array.size_append, hnb_sz]
    unfold odinStringFieldsIterator
    have hstart : odinTrimLeftSpaceAux s 0 s.size = 2 := by
      have hsz2 : s.size = (1 + t2.size) + 1 := by omega
      rw [hsz2]
      unfold odinTrimLeftSpaceAux
      have h0 : 0 < s.size := by omega
      have h1 : 1 < s.size := by omega
      have hget0 : s[0]'h0 = (194 : U8) := by
        subst hs_def; rw [Array.getElem_append_left (by rw [hnb_sz]; omega)]; rfl
      have hget1 : s[1]'h1 = (160 : U8) := by
        subst hs_def; rw [Array.getElem_append_left (by rw [hnb_sz]; omega)]; rfl
      have hns0 : odinIsAsciiSpace (194 : U8) = false := by decide
      have hsp2 : odinIsSpace2 (194 : U8) (160 : U8) = true := by decide
      simp only [h0, h1, ↓reduceDIte, hget0, hget1, hns0, hsp2, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add, Nat.add_sub_cancel_left]
      cases ht_sz : t2.size with
      | zero => omega
      | succ m =>
        have h2 : 2 < s.size := by omega
        have hget2 : s[2]'h2 = t2[0]'(by omega) := by
          subst hs_def
          rw [Array.getElem_append_right (by rw [hnb_sz]; exact Nat.le_refl _)]
          rfl
        have ⟨ha, hns⟩ := hall 0 (by omega)
        rw [← hget2] at ha hns
        exact trimLeftSpaceAux_at_nonspace s 2 m h2 ha hns
    rw [hstart]
    have hnotge : ¬(2 ≥ s.size) := by omega
    simp only [hnotge, ↓reduceIte]
    have hfin : odinScanNonSpaceAux s 2 (s.size - 2) = s.size := by
      apply scanNonSpaceAux_stop_ascii s s.size (Nat.le_refl _) (fun hs => absurd hs (Nat.lt_irrefl _))
      · omega
      · omega
      · intro j hj hge
        have hget : s[j]'hj = t2[j - 2]'(by omega) := by
          subst hs_def
          rw [Array.getElem_append_right (by rw [hnb_sz]; omega)]
          rfl
        rw [hget]; exact hall (j - 2) (by omega)
    rw [hfin]
    have hex1 : s.extract 2 s.size = t2 := by
      subst hs_def; exact array_extract_append_right nbsp t2
    rw [hex1, array_extract_empty]

private theorem decimalValAux_mono (d : OdinString) :
    ∀ rem i acc, acc ≤ decimalValAux d i acc rem := by
  intro rem
  induction rem with
  | zero => intro i acc; exact Nat.le_refl _
  | succ rem ih =>
    intro i acc
    unfold decimalValAux
    split
    · have hstep : acc ≤ acc * 10 + (d[i] - (48 : U8)).toNat := by omega
      exact Nat.le_trans hstep (ih (i + 1) _)
    · exact Nat.le_refl _

private theorem digitVal_of_dec {b : U8} (hlo : (48 : U8) ≤ b) (hhi : b ≤ (57 : U8)) :
    odinDigitVal b = (b - (48 : U8)).toNat ∧ (b - (48 : U8)).toNat < 10 := by
  unfold odinDigitVal
  have h1 : decide (b ≥ (48 : U8)) = true := decide_eq_true hlo
  have h2 : decide (b ≤ (57 : U8)) = true := decide_eq_true hhi
  simp only [h1, h2, Bool.and_self, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  have hb1 : 48 ≤ b.toNat := hlo
  have hb2 : b.toNat ≤ 57 := hhi
  have hsub : (b - (48 : U8)).toNat = b.toNat - 48 := by
    rw [UInt8.toNat_sub_of_le b (48 : U8) hlo]
    rfl
  omega

private theorem odinParseU64Loop_of_dec (d : OdinString) :
    ∀ rem i val digits,
      i + rem = d.size →
      (∀ j (hj : j < d.size), i ≤ j → (48 : U8) ≤ d[j]'hj ∧ d[j]'hj ≤ (57 : U8)) →
      decimalValAux d i val rem ≤ u64MaxNat →
      odinParseU64Loop d 10 i val digits rem =
        (UInt64.ofNat (decimalValAux d i val rem), decide (digits + rem > 0)) := by
  intro rem
  induction rem with
  | zero =>
    intro i val digits hi _ _
    unfold odinParseU64Loop decimalValAux
    have heq : (i == d.size) = true := beq_iff_eq.mpr (by omega)
    simp only [heq, Bool.true_and, Nat.add_zero]
  | succ rem ih =>
    intro i val digits hi hdec hmax
    unfold odinParseU64Loop
    have hlt : i < d.size := by omega
    simp only [hlt, ↓reduceDIte]
    have ⟨hlo, hhi⟩ := hdec i hlt (Nat.le_refl i)
    have hnot95 : (d[i]'hlt == (95 : U8)) = false := by
      apply beq_false_of_ne
      intro heq
      have h57 : d[i].toNat ≤ 57 := hhi
      have h95 : d[i].toNat = 95 := by rw [heq]; rfl
      omega
    simp only [hnot95, Bool.false_eq_true, ↓reduceIte]
    have ⟨hdv, hdv_lt⟩ := digitVal_of_dec hlo hhi
    rw [hdv]
    have hnotge : ¬((d[i]'hlt - (48 : U8)).toNat ≥ 10) := by omega
    simp only [hnotge, ↓reduceIte]
    have hdec_step : decimalValAux d i val (rem + 1) =
        decimalValAux d (i + 1) (val * 10 + (d[i]'hlt - (48 : U8)).toNat) rem := by
      simp only [decimalValAux, hlt, ↓reduceDIte]
    have hnext_le : val * 10 + (d[i]'hlt - (48 : U8)).toNat ≤ decimalValAux d i val (rem + 1) := by
      rw [hdec_step]
      exact decimalValAux_mono d rem (i + 1) _
    have hnotover : ¬(val * 10 + (d[i]'hlt - (48 : U8)).toNat > u64MaxNat) := by omega
    simp only [hnotover, ↓reduceIte]
    have hrec := ih (i + 1) (val * 10 + (d[i]'hlt - (48 : U8)).toNat) (digits + 1) (by omega)
      (fun j hj hge => hdec j hj (by omega)) (by rw [← hdec_step]; exact hmax)
    rw [hrec, ← hdec_step]
    have hpos : (digits + 1 + rem) = digits + (rem + 1) := by omega
    rw [hpos]

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at hmax
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem sliceLen_ok {α : Type} (s : Array α) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]

private theorem sliceGet_of_nat {α : Type} {s : Array α} {idx : Nat}
    (hlt : idx < s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt (idx : Int)) = .ok (s[idx]'hlt) := by
  unfold sliceGet
  have hti : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
  have hnn : ¬ ((Int64.ofInt (idx : Int)).toInt < 0) := by omega
  have hnat : (Int64.ofInt (idx : Int)).toInt.toNat = idx := by omega
  simp only [hnn, ↓reduceDIte, hnat, hlt]

private theorem isAllAsciiDigitsAux_iff (s : OdinString) :
    ∀ rem i, i + rem = s.size →
      (isAllAsciiDigitsAux s i rem = true ↔
        ∀ j (hj : j < s.size), i ≤ j → (48 : U8) ≤ s[j]'hj ∧ s[j]'hj ≤ (57 : U8)) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    simp only [isAllAsciiDigitsAux, true_iff]
    intro j hj hge; omega
  | succ k ih =>
    intro i hi
    have hlt : i < s.size := by omega
    unfold isAllAsciiDigitsAux
    simp only [hlt, ↓reduceDIte]
    have hord : ∀ b : U8, (decide (b < (48 : U8)) || decide (b > (57 : U8))) = false ↔
        ((48 : U8) ≤ b ∧ b ≤ (57 : U8)) := by
      intro b
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le]
      change (¬ b.toNat < 48 ∧ ¬ 57 < b.toNat) ↔ (48 ≤ b.toNat ∧ b.toNat ≤ 57)
      omega
    cases hc : (decide (s[i]'hlt < (48 : U8)) || decide (s[i]'hlt > (57 : U8)))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      have hbi := (hord (s[i]'hlt)).mp hc
      constructor
      · intro htail j hj hge
        by_cases hji : j = i
        · subst hji; exact hbi
        · exact htail j hj (by omega)
      · intro hall j hj hge
        exact hall j hj (by omega)
    · simp only [↓reduceIte, Bool.false_eq_true, false_iff]
      intro hall
      have hbi := hall i hlt (Nat.le_refl i)
      have hf := (hord (s[i]'hlt)).mpr hbi
      rw [hf] at hc; cases hc

private theorem parseDecimal_loop_exact (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    ∀ rem (i : Nat), i + rem = s.size →
      @rangeLoopNat Unit (U64 × OdinBool) (i : Int) rem ()
        (fun (idx : I64) (_ : Unit) => do
          if (← (if ((← sliceGet s idx) < (48 : U8)) then pure true else (do pure (((← sliceGet s idx) > (57 : U8)))))) then do
            return LoopStep.ret ((0 : U64), false)
          return LoopStep.cont ()) =
      if isAllAsciiDigitsAux s i rem then .ok (.done ()) else .ok (.ret ((0 : U64), false)) := by
  intro rem
  induction rem with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i hi
    have hlt : i < s.size := by omega
    have hget := sliceGet_of_nat hlt hmax
    unfold rangeLoopNat isAllAsciiDigitsAux
    simp only [hlt, ↓reduceDIte]
    rw [hget]
    dsimp only [Bind.bind, pure]
    by_cases hlo : s[i]'hlt < (48 : U8)
    · simp only [hlo, ↓reduceIte, decide_true, Bool.true_or, Bool.false_eq_true]
    · simp only [hlo, ↓reduceIte, decide_false, Bool.false_or]
      by_cases hhi : s[i]'hlt > (57 : U8)
      · simp only [hhi, ↓reduceIte, decide_true, Bool.false_eq_true]
      · simp only [hhi, decide_false]
        have hinc : (i : Int) + 1 = ((i + 1 : Nat) : Int) := by omega
        rw [hinc]
        exact ih (i + 1) (by omega)

private theorem parse_decimal_u64_ok_exact (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    parse_decimal_u64 s = .ok (parseDecimalU64Spec s) := by
  unfold parse_decimal_u64 parseDecimalU64Spec
  rw [sliceLen_ok s hmax]
  dsimp only [Bind.bind]
  have hzero_iff : (Int64.ofInt (s.size : Int) == (0 : I64)) = (s.size == 0) := by
    by_cases hz : s.size = 0
    · rw [hz]; rfl
    · have hne : (Int64.ofInt (s.size : Int) == (0 : I64)) = false := by
        apply beq_false_of_ne; intro heq
        have hti := congrArg Int64.toInt heq
        rw [int64_toInt_ofInt_nat hmax] at hti
        have h0 : (0 : I64).toInt = 0 := rfl
        omega
      rw [hne, beq_false_of_ne hz]
  rw [hzero_iff]
  by_cases hz : s.size = 0
  · simp [hz, pure]
  · have hne0 : (s.size == 0) = false := beq_false_of_ne hz
    simp only [hne0, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
    unfold rangeLoop
    have h0 : (0 : I64).toInt = 0 := rfl
    have hsz : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat hmax
    rw [h0, hsz]
    have hlt0 : (0 : Int) < (s.size : Int) := by omega
    simp only [hlt0, ↓reduceIte, Int.sub_zero, Int.toNat_natCast]
    have hloop := parseDecimal_loop_exact s hmax s.size 0 (by omega)
    rw [Int.natCast_zero] at hloop
    dsimp only [Bind.bind] at hloop
    rw [hloop]
    cases had : isAllAsciiDigitsAux s 0 s.size
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, pure]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      have hall := (isAllAsciiDigitsAux_iff s s.size 0 (by omega)).mp had
      unfold odinStrconvParseU64
      have h10 : (10 : I64).toInt = 10 := rfl
      have h10n : (10 : Int).toNat = 10 := rfl
      have hok : (decide ((10 : Int) < 1) || decide ((10 : Int) > 16)) = false := by decide
      rw [h10]
      simp only [hok, hne0, Bool.false_eq_true, ↓reduceIte, h10n]
      have hstart : (if h : 1 < s.size then if s[0] == (43 : U8) then 1 else 0 else 0) = 0 := by
        split
        · have ⟨hlo, _⟩ := hall 0 (by omega) (Nat.zero_le 0)
          have hne43 : (s[0]'(by omega) == (43 : U8)) = false := by
            apply beq_false_of_ne; intro heq
            have h48 : 48 ≤ (s[0]'(by omega)).toNat := hlo
            have h43 : (s[0]'(by omega)).toNat = 43 := by rw [heq]; rfl
            omega
          simp [hne43]
        · rfl
      simp only [hstart, Nat.sub_zero]
      cases hlp : odinParseU64Loop s 10 0 0 0 s.size with
      | mk v ok =>
        cases ok <;> simp [pure]

private theorem parseDecimalU64Spec_of_canonical (d : OdinString) (v : U64)
    (hc : isCanonicalDecimalStr d v) :
    parseDecimalU64Spec d = (v, true) := by
  obtain ⟨hpos, hdec, hval⟩ := hc
  unfold parseDecimalU64Spec
  have hne0 : (d.size == 0) = false := beq_false_of_ne (by omega)
  have had : isAllAsciiDigitsAux d 0 d.size = true :=
    (isAllAsciiDigitsAux_iff d d.size 0 (by omega)).mpr (fun j hj _ => hdec j hj)
  simp only [hne0, had, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hv_le : v.toNat ≤ u64MaxNat := by
    unfold u64MaxNat; have hlt := v.toNat_lt; omega
  have hloop := odinParseU64Loop_of_dec d d.size 0 0 0 (by omega)
    (fun j hj _ => hdec j hj) (by unfold decimalVal at hval; rw [hval]; exact hv_le)
  rw [hloop]
  unfold decimalVal at hval
  rw [hval, UInt64.ofNat_toNat]
  have hdne : d ≠ #[] := fun heq => by rw [heq] at hpos; simp at hpos
  simp [hdne]

private theorem fieldsIterator_sizes_le (s : OdinString) :
    (odinStringFieldsIterator s).1.size ≤ s.size ∧
    (odinStringFieldsIterator s).2.2.size ≤ s.size := by
  unfold odinStringFieldsIterator
  dsimp only
  split
  · exact ⟨by simp, Nat.le_refl _⟩
  · simp only [Array.size_extract]; omega

private theorem canonicalDecimal_isAsciiToken (d : OdinString) (v : U64)
    (hc : isCanonicalDecimalStr d v) : isAsciiToken d := by
  obtain ⟨hpos, hdec, _⟩ := hc
  refine ⟨hpos, fun i hi => ?_⟩
  have ⟨hlo, hhi⟩ := hdec i hi
  have h48 : 48 ≤ (d[i]'hi).toNat := hlo
  have h57 : (d[i]'hi).toNat ≤ 57 := hhi
  refine ⟨?_, ?_⟩
  · show (d[i]'hi).toNat < 128; omega
  · unfold odinIsAsciiSpace
    have hne : ∀ (k : U8), k.toNat < 48 → (d[i]'hi == k) = false := by
      intro k hk
      apply beq_false_of_ne
      intro heq
      have : (d[i]'hi).toNat = k.toNat := congrArg UInt8.toNat heq
      omega
    simp [hne 9 (by decide), hne 10 (by decide), hne 11 (by decide),
          hne 12 (by decide), hne 13 (by decide), hne 32 (by decide)]

private def isAsciiTokenAux (t : OdinString) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < t.size then
      if t[i]'h < (128 : U8) && !odinIsAsciiSpace (t[i]'h) then isAsciiTokenAux t (i + 1) rem
      else false
    else true

private theorem isAsciiTokenAux_sound (t : OdinString) :
    ∀ rem i, isAsciiTokenAux t i rem = true →
      ∀ j (hj : j < t.size), i ≤ j → j < i + rem →
        t[j]'hj < (128 : U8) ∧ odinIsAsciiSpace (t[j]'hj) = false := by
  intro rem
  induction rem with
  | zero => intro i _ j _ h1 h2; omega
  | succ rem ih =>
    intro i h j hj h1 h2
    unfold isAsciiTokenAux at h
    have hi : i < t.size := by omega
    simp only [hi, ↓reduceDIte] at h
    split at h
    · rename_i hc
      have ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc
      by_cases hji : j = i
      · subst hji
        exact ⟨of_decide_eq_true hc1, by cases hsp : odinIsAsciiSpace (t[j]'hj) <;> simp_all⟩
      · exact ih (i + 1) h j hj (by omega) (by omega)
    · cases h

private theorem isAsciiToken_of_bool (t : OdinString)
    (hpos : 0 < t.size) (hb : isAsciiTokenAux t 0 t.size = true) :
    isAsciiToken t :=
  ⟨hpos, fun j hj => isAsciiTokenAux_sound t t.size 0 hb j hj (Nat.zero_le j) (by omega)⟩

private theorem parseTableHashSpec_two_sp1 (sp : U8) (hsp : odinIsAsciiSpace sp = true)
    (t hv : OdinString) (ht : isAsciiToken t) (hhv : isAsciiToken hv) :
    parseTableHashSpec (t ++ (#[sp] ++ hv)) =
      if (parseDecimalU64Spec hv).2 then (t, (parseDecimalU64Spec hv).1, true)
      else (#[], (0 : U64), false) := by
  unfold parseTableHashSpec
  have h1 := fieldsIterator_token_sp1_tail sp hsp t hv ht
  have h2 := fieldsIterator_sp1_token sp hsp hv hhv
  have h3 : odinStringFieldsIterator (#[] : OdinString) = (#[], false, #[]) := rfl
  have ht_eq : (t == (#[] : OdinString)) = false := by
    have hpos := ht.1
    exact beq_false_of_ne (fun heq => by rw [heq] at hpos; simp at hpos)
  simp only [h1, h2, h3, ht_eq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases hp : parseDecimalU64Spec hv with
  | mk v ok => cases ok <;> rfl

private theorem parseTableHashSpec_three_sp (t1 t2 t3 : OdinString)
    (ht1 : isAsciiToken t1) (ht2 : isAsciiToken t2) (ht3 : isAsciiToken t3) :
    parseTableHashSpec (t1 ++ (sSpace ++ (t2 ++ (sSpace ++ t3)))) = (#[], (0 : U64), false) := by
  unfold parseTableHashSpec
  have h1 := fieldsIterator_token_sp1_tail (32 : U8) (by decide) t1 (t2 ++ (sSpace ++ t3)) ht1
  have h2 := fieldsIterator_sp1_token_sp1_tail (32 : U8) (by decide) t2 t3 ht2
  have h3 := fieldsIterator_sp1_token (32 : U8) (by decide) t3 ht3
  simp only [sSpace] at h1 h2 h3 ⊢
  simp only [h1, h2, h3, Bool.or_true, ↓reduceIte]

private theorem parseFlagHashSpec_two_sp (f hv : OdinString)
    (hf : isAsciiToken f) (hhv : isAsciiToken hv) :
    parseFlagHashSpec (f ++ (sSpace ++ hv)) =
      if (f != sZero) && (f != sOne) then (false, (0 : U64), false)
      else if (parseDecimalU64Spec hv).2 then (f == sOne, (parseDecimalU64Spec hv).1, true)
      else (false, (0 : U64), false) := by
  unfold parseFlagHashSpec
  have h1 := fieldsIterator_token_sp1_tail (32 : U8) (by decide) f hv hf
  have h2 := fieldsIterator_sp1_token (32 : U8) (by decide) hv hhv
  have h3 : odinStringFieldsIterator (#[] : OdinString) = (#[], false, #[]) := rfl
  simp only [sSpace, sZero, sOne] at h1 h2 ⊢
  simp only [h1, h2, h3, Bool.or_false]
  by_cases hc : ((f != #[(48 : U8)]) && (f != #[(49 : U8)])) = true
  · simp only [hc, ↓reduceIte]
  · simp only [hc]
    cases (parseDecimalU64Spec hv).2 <;> rfl

private theorem parseFlagHashSpec_three_sp (f hv ex : OdinString)
    (hf : isAsciiToken f) (hhv : isAsciiToken hv) (hex : isAsciiToken ex) :
    parseFlagHashSpec (f ++ (sSpace ++ (hv ++ (sSpace ++ ex)))) = (false, (0 : U64), false) := by
  unfold parseFlagHashSpec
  have h1 := fieldsIterator_token_sp1_tail (32 : U8) (by decide) f (hv ++ (sSpace ++ ex)) hf
  have h2 := fieldsIterator_sp1_token_sp1_tail (32 : U8) (by decide) hv ex hhv
  have h3 := fieldsIterator_sp1_token (32 : U8) (by decide) ex hex
  simp only [sSpace] at h1 h2 h3 ⊢
  simp only [h1, h2, h3, Bool.or_true, ↓reduceIte]

/-- Universal exact specification and UB-freedom of `plan_cache.odin:parse_decimal_u64`. -/
theorem parse_decimal_u64_exact (s : OdinString) (hs : (s.size : Int) ≤ i64MaxInt) :
    parse_decimal_u64 s = .ok (parseDecimalU64Spec s) :=
  parse_decimal_u64_ok_exact s hs

/-- Universal exact specification and UB-freedom of `plan_cache.odin:parse_table_hash`. -/
theorem parse_table_hash_exact (rest : OdinString) (hrest : (rest.size : Int) ≤ i64MaxInt) :
    parse_table_hash rest = .ok (parseTableHashSpec rest) := by
  unfold parse_table_hash parseTableHashSpec
  dsimp only
  have hsz1 := fieldsIterator_sizes_le rest
  have hsz2 := fieldsIterator_sizes_le (odinStringFieldsIterator rest).2.2
  have hhv_sz : ((odinStringFieldsIterator (odinStringFieldsIterator rest).2.2).1.size : Int) ≤ i64MaxInt := by
    omega
  by_cases hbad : (((odinStringFieldsIterator rest).1 == (#[] : OdinString)) ||
      (odinStringFieldsIterator (odinStringFieldsIterator (odinStringFieldsIterator rest).2.2).2.2).2.1) = true
  · simp only [hbad, ↓reduceIte, pure]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    rw [parse_decimal_u64_ok_exact _ hhv_sz]
    dsimp only [Bind.bind, pure]
    cases (parseDecimalU64Spec (odinStringFieldsIterator (odinStringFieldsIterator rest).2.2).1).2 <;> rfl

/-- Universal exact specification and UB-freedom of `plan_cache.odin:parse_flag_hash`. -/
theorem parse_flag_hash_exact (rest : OdinString) (hrest : (rest.size : Int) ≤ i64MaxInt) :
    parse_flag_hash rest = .ok (parseFlagHashSpec rest) := by
  unfold parse_flag_hash parseFlagHashSpec
  dsimp only
  have hsz1 := fieldsIterator_sizes_le rest
  have hsz2 := fieldsIterator_sizes_le (odinStringFieldsIterator rest).2.2
  have hhv_sz : ((odinStringFieldsIterator (odinStringFieldsIterator rest).2.2).1.size : Int) ≤ i64MaxInt := by
    omega
  by_cases hbad : ((((odinStringFieldsIterator rest).1 != #[(48 : U8)]) &&
      ((odinStringFieldsIterator rest).1 != #[(49 : U8)])) ||
      (odinStringFieldsIterator (odinStringFieldsIterator (odinStringFieldsIterator rest).2.2).2.2).2.1) = true
  · simp only [hbad, ↓reduceIte, pure]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    rw [parse_decimal_u64_ok_exact _ hhv_sz]
    dsimp only [Bind.bind, pure]
    cases (parseDecimalU64Spec (odinStringFieldsIterator (odinStringFieldsIterator rest).2.2).1).2 <;> rfl

/-- Universal `write_plan` → `parse_table_hash` round-trip for every non-empty
    whitespace-free ASCII table name and every canonical decimal `u64` hash. -/
theorem parse_table_hash_roundtrip (t d : OdinString) (v : U64)
    (ht : isAsciiToken t) (hd : isCanonicalDecimalStr d v)
    (hsz : ((t ++ sSpace ++ d).size : Int) ≤ i64MaxInt) :
    parse_table_hash (t ++ sSpace ++ d) = .ok (t, v, true) := by
  rw [parse_table_hash_exact _ hsz, Array.append_assoc]
  have hd_tok := canonicalDecimal_isAsciiToken d v hd
  have h2 := parseTableHashSpec_two_sp1 (32 : U8) (by decide) t d ht hd_tok
  have h4 := parseDecimalU64Spec_of_canonical d v hd
  simp only [sSpace] at h2 ⊢
  rw [h2, h4]
  rfl

/-- Universal `write_plan` → `parse_flag_hash` round-trip for every boolean flag
    (`"0"`/`"1"`) and every canonical decimal `u64` hash. -/
theorem parse_flag_hash_roundtrip (flag : Bool) (d : OdinString) (v : U64)
    (hd : isCanonicalDecimalStr d v)
    (hsz : (((if flag then sOne else sZero) ++ sSpace ++ d).size : Int) ≤ i64MaxInt) :
    parse_flag_hash ((if flag then sOne else sZero) ++ sSpace ++ d) = .ok (flag, v, true) := by
  rw [parse_flag_hash_exact _ hsz, Array.append_assoc]
  have hf_tok : isAsciiToken (if flag then sOne else sZero) := by
    cases flag
    · exact isAsciiToken_of_bool sZero (by decide) (by decide)
    · exact isAsciiToken_of_bool sOne (by decide) (by decide)
  have hd_tok := canonicalDecimal_isAsciiToken d v hd
  have h2 := parseFlagHashSpec_two_sp (if flag then sOne else sZero) d hf_tok hd_tok
  have h4 := parseDecimalU64Spec_of_canonical d v hd
  rw [h2, h4]
  cases flag
  · have h0 : (sZero == sOne) = false := by decide
    simp [h0]
  · simp

/-- Universal malformed-line rejection & zero-on-failure safety for `parse_table_hash`:
    whitespace-only lines, single-token lines, lines with a third trailing token, AND every
    failed parse unconditionally return `(#[] , 0, false)` (zero stale payload leak). -/
theorem parse_table_hash_rejects_malformed :
    (∀ s : OdinString, isAsciiWhitespace s → parseTableHashSpec s = (#[], (0 : U64), false)) ∧
    (∀ t : OdinString, isAsciiToken t → parseTableHashSpec t = (#[], (0 : U64), false)) ∧
    (∀ t1 t2 t3 : OdinString, isAsciiToken t1 → isAsciiToken t2 → isAsciiToken t3 →
      parseTableHashSpec (t1 ++ sSpace ++ (t2 ++ sSpace ++ t3)) = (#[], (0 : U64), false)) ∧
    (∀ rest : OdinString, (parseTableHashSpec rest).2.2 = false →
      parseTableHashSpec rest = (#[], (0 : U64), false)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hw
    unfold parseTableHashSpec
    simp [fieldsIterator_of_ascii_whitespace s hw]
  · intro t ht
    unfold parseTableHashSpec
    have h1 := fieldsIterator_token_only t ht
    have h0 : odinStringFieldsIterator (#[] : OdinString) = (#[], false, #[]) := rfl
    have hp0 : parseDecimalU64Spec (#[] : OdinString) = (0, false) := rfl
    simp [h1, h0, hp0]
  · intro t1 t2 t3 ht1 ht2 ht3
    rw [Array.append_assoc, Array.append_assoc]
    exact parseTableHashSpec_three_sp t1 t2 t3 ht1 ht2 ht3
  · intro rest hf
    unfold parseTableHashSpec at hf ⊢
    dsimp only at hf ⊢
    split
    · rfl
    · rename_i h1
      simp only [h1] at hf
      split
      · rfl
      · rename_i h2
        simp only [h2] at hf
        simp at hf

/-- Universal malformed-line rejection & zero-on-failure safety for `parse_flag_hash`:
    whitespace-only lines, single-token lines, invalid flag tokens (`∉ {"0", "1"}`), lines with
    a third trailing token, AND every failed parse unconditionally return `(false, 0, false)`. -/
theorem parse_flag_hash_rejects_malformed :
    (∀ s : OdinString, isAsciiWhitespace s → parseFlagHashSpec s = (false, (0 : U64), false)) ∧
    (∀ t : OdinString, isAsciiToken t → parseFlagHashSpec t = (false, (0 : U64), false)) ∧
    (∀ f d : OdinString, isAsciiToken f → isAsciiToken d → f ≠ sZero → f ≠ sOne →
      parseFlagHashSpec (f ++ sSpace ++ d) = (false, (0 : U64), false)) ∧
    (∀ t1 t2 t3 : OdinString, isAsciiToken t1 → isAsciiToken t2 → isAsciiToken t3 →
      parseFlagHashSpec (t1 ++ sSpace ++ (t2 ++ sSpace ++ t3)) = (false, (0 : U64), false)) ∧
    (∀ rest : OdinString, (parseFlagHashSpec rest).2.2 = false →
      parseFlagHashSpec rest = (false, (0 : U64), false)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hw
    unfold parseFlagHashSpec
    simp [fieldsIterator_of_ascii_whitespace s hw]
  · intro t ht
    unfold parseFlagHashSpec
    have h1 := fieldsIterator_token_only t ht
    have h0 : odinStringFieldsIterator (#[] : OdinString) = (#[], false, #[]) := rfl
    have hp0 : parseDecimalU64Spec (#[] : OdinString) = (0, false) := rfl
    simp [h1, h0, hp0]
  · intro f d hf hd hne0 hne1
    rw [Array.append_assoc, parseFlagHashSpec_two_sp f d hf hd]
    have h0 : (f != sZero) = true := bne_iff_ne.mpr hne0
    have h1 : (f != sOne) = true := bne_iff_ne.mpr hne1
    simp [h0, h1]
  · intro t1 t2 t3 ht1 ht2 ht3
    rw [Array.append_assoc, Array.append_assoc]
    exact parseFlagHashSpec_three_sp t1 t2 t3 ht1 ht2 ht3
  · intro rest hf
    unfold parseFlagHashSpec at hf ⊢
    dsimp only at hf ⊢
    split
    · rfl
    · rename_i h1
      simp only [h1] at hf
      split
      · rfl
      · rename_i h2
        simp only [h2] at hf
        simp at hf

private theorem eval_table_two_ok (w t hv : OdinString) (sp : U8) (hsp : odinIsAsciiSpace sp = true)
    (hw : w = t ++ (#[sp] ++ hv)) (hsz : (w.size : Int) ≤ i64MaxInt)
    (ht : isAsciiToken t) (hhv : isAsciiToken hv)
    (v : U64) (hp : parseDecimalU64Spec hv = (v, true)) :
    parse_table_hash w = .ok (t, v, true) := by
  rw [parse_table_hash_exact w hsz, hw, parseTableHashSpec_two_sp1 sp hsp t hv ht hhv, hp]
  rfl

private theorem eval_table_two_fail (w t hv : OdinString) (sp : U8) (hsp : odinIsAsciiSpace sp = true)
    (hw : w = t ++ (#[sp] ++ hv)) (hsz : (w.size : Int) ≤ i64MaxInt)
    (ht : isAsciiToken t) (hhv : isAsciiToken hv)
    (hp : parseDecimalU64Spec hv = ((0 : U64), false)) :
    parse_table_hash w = .ok (#[], (0 : U64), false) := by
  rw [parse_table_hash_exact w hsz, hw, parseTableHashSpec_two_sp1 sp hsp t hv ht hhv, hp]
  rfl

private theorem eval_table_three_fail (w t1 t2 t3 : OdinString)
    (hw : w = t1 ++ (sSpace ++ (t2 ++ (sSpace ++ t3)))) (hsz : (w.size : Int) ≤ i64MaxInt)
    (ht1 : isAsciiToken t1) (ht2 : isAsciiToken t2) (ht3 : isAsciiToken t3) :
    parse_table_hash w = .ok (#[], (0 : U64), false) := by
  rw [parse_table_hash_exact w hsz, hw, parseTableHashSpec_three_sp t1 t2 t3 ht1 ht2 ht3]

private theorem eval_flag_two_fail (w f hv : OdinString)
    (hw : w = f ++ (sSpace ++ hv)) (hsz : (w.size : Int) ≤ i64MaxInt)
    (hf : isAsciiToken f) (hhv : isAsciiToken hv)
    (hbad : ((f != sZero) && (f != sOne)) = true ∨ parseDecimalU64Spec hv = ((0 : U64), false)) :
    parse_flag_hash w = .ok (false, (0 : U64), false) := by
  rw [parse_flag_hash_exact w hsz, hw, parseFlagHashSpec_two_sp f hv hf hhv]
  rcases hbad with h1 | h2
  · simp [h1]
  · cases ((f != sZero) && (f != sOne)) <;> simp [h2]

private theorem eval_flag_three_fail (w f hv ex : OdinString)
    (hw : w = f ++ (sSpace ++ (hv ++ (sSpace ++ ex)))) (hsz : (w.size : Int) ≤ i64MaxInt)
    (hf : isAsciiToken f) (hhv : isAsciiToken hv) (hex : isAsciiToken ex) :
    parse_flag_hash w = .ok (false, (0 : U64), false) := by
  rw [parse_flag_hash_exact w hsz, hw, parseFlagHashSpec_three_sp f hv ex hf hhv hex]

/-- Machine-checked Stage 25 fix-correctness theorems for patched `engine/plan_cache.odin`
    (`parse_decimal_u64`, `parse_table_hash`, and `parse_flag_hash`):
    1. Universal non-digit rejection: ANY non-ASCII-digit byte in `hv` (`0x`, `0o`, `0b`, `0z`,
       `+`, `_`, `-`, letters) is rejected with zeroed output `(0, false)`.
    2. Concrete fixes: ALL radix prefixes (`0x`, `0o`, `0b`, `0z`, `0X`), leading `+`, and `_`
       separators now return `(#[] , 0, false)` / `(false, 0, false)`.
    3. Zero stale payload leak: ALL failure cases (`wTableExtra`, `wFlagExtra`, `wFlagBad`,
       `wFlagTwo`, `wSpacedTable`, `wUsersU64Over`, `wUsersNeg`) return zeroed payloads.
    4. Valid decimal boundary (`u64.max = 18446744073709551615`) and whitespace separators
       still succeed cleanly. -/
theorem plan_cache_bugfixes :
    (∀ s : OdinString, (s.size : Int) ≤ i64MaxInt →
      (∃ (i : Nat) (hi : i < s.size), s[i]'hi < (48 : U8) ∨ s[i]'hi > (57 : U8)) →
      parse_decimal_u64 s = .ok ((0 : U64), false)) ∧
    parse_table_hash wUsersHex = .ok (#[], (0 : U64), false) ∧
    parse_table_hash wUsersOct = .ok (#[], (0 : U64), false) ∧
    parse_table_hash wUsersBin = .ok (#[], (0 : U64), false) ∧
    parse_table_hash wUsersDoz = .ok (#[], (0 : U64), false) ∧
    parse_table_hash wUsersPlus = .ok (#[], (0 : U64), false) ∧
    parse_table_hash wUsersUnderscore = .ok (#[], (0 : U64), false) ∧
    parse_table_hash wUsersUpperHex = .ok (#[], (0 : U64), false) ∧
    parse_flag_hash wFlagHex = .ok (false, (0 : U64), false) ∧
    parse_flag_hash wFlagUnderscore = .ok (false, (0 : U64), false) ∧
    parse_table_hash wSpacedTable = .ok (#[], (0 : U64), false) ∧
    parse_table_hash wTableExtra = .ok (#[], (0 : U64), false) ∧
    parse_flag_hash wFlagExtra = .ok (false, (0 : U64), false) ∧
    parse_flag_hash wFlagBad = .ok (false, (0 : U64), false) ∧
    parse_flag_hash wFlagTwo = .ok (false, (0 : U64), false) ∧
    parse_table_hash wUsersTab = .ok (sUsers, (42 : U64), true) ∧
    parse_table_hash wUsersCr = .ok (sUsers, (42 : U64), true) ∧
    parse_table_hash wUsersNbsp = .ok (sUsers, (42 : U64), true) ∧
    parse_table_hash wUsersU64Max = .ok (sUsers, (18446744073709551615 : U64), true) ∧
    parse_table_hash wUsersU64Over = .ok (#[], (0 : U64), false) ∧
    parse_table_hash wUsersNeg = .ok (#[], (0 : U64), false) := by
  have htUsers : isAsciiToken sUsers := isAsciiToken_of_bool _ (by decide) (by decide)
  have htMy : isAsciiToken sMy := isAsciiToken_of_bool _ (by decide) (by decide)
  have htZero : isAsciiToken sZero := isAsciiToken_of_bool _ (by decide) (by decide)
  have htOne : isAsciiToken sOne := isAsciiToken_of_bool _ (by decide) (by decide)
  have ht42 : isAsciiToken #[52, 50] := isAsciiToken_of_bool _ (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs ⟨i, hi, hbad⟩
    rw [parse_decimal_u64_ok_exact s hs]
    unfold parseDecimalU64Spec
    have hnot : isAllAsciiDigitsAux s 0 s.size = false := by
      cases had : isAllAsciiDigitsAux s 0 s.size
      · rfl
      · exfalso
        have hall := (isAllAsciiDigitsAux_iff s s.size 0 (by omega)).mp had
        have ⟨hlo, hhi⟩ := hall i hi (Nat.zero_le i)
        have hlo' : 48 ≤ (s[i]'hi).toNat := hlo
        have hhi' : (s[i]'hi).toNat ≤ 57 := hhi
        rcases hbad with hlt | hgt
        · have : (s[i]'hi).toNat < 48 := hlt; omega
        · have : 57 < (s[i]'hi).toNat := hgt; omega
    simp [hnot]
  · exact eval_table_two_fail wUsersHex sUsers #[48, 120, 49, 48] 32 (by decide) (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) (by decide)
  · exact eval_table_two_fail wUsersOct sUsers #[48, 111, 49, 48] 32 (by decide) (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) (by decide)
  · exact eval_table_two_fail wUsersBin sUsers #[48, 98, 49, 48, 49, 48] 32 (by decide) (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) (by decide)
  · exact eval_table_two_fail wUsersDoz sUsers #[48, 122, 49, 48] 32 (by decide) (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) (by decide)
  · exact eval_table_two_fail wUsersPlus sUsers #[43, 52, 50] 32 (by decide) (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) (by decide)
  · exact eval_table_two_fail wUsersUnderscore sUsers #[49, 95, 48, 48, 48] 32 (by decide) (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) (by decide)
  · exact eval_table_two_fail wUsersUpperHex sUsers #[48, 88, 49, 48] 32 (by decide) (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) (by decide)
  · exact eval_flag_two_fail wFlagHex sOne #[48, 120, 49, 48] (by decide) (by decide) htOne (isAsciiToken_of_bool _ (by decide) (by decide)) (Or.inr (by decide))
  · exact eval_flag_two_fail wFlagUnderscore sZero #[49, 95, 48, 48, 48] (by decide) (by decide) htZero (isAsciiToken_of_bool _ (by decide) (by decide)) (Or.inr (by decide))
  · exact eval_table_three_fail wSpacedTable sMy #[116, 97, 98, 108, 101] #[52, 50] (by decide) (by decide) htMy (isAsciiToken_of_bool _ (by decide) (by decide)) ht42
  · exact eval_table_three_fail wTableExtra sUsers #[52, 50] #[101, 120, 116, 114, 97] (by decide) (by decide) htUsers ht42 (isAsciiToken_of_bool _ (by decide) (by decide))
  · exact eval_flag_three_fail wFlagExtra sOne #[52, 50] #[101, 120, 116, 114, 97] (by decide) (by decide) htOne ht42 (isAsciiToken_of_bool _ (by decide) (by decide))
  · exact eval_flag_two_fail wFlagBad sOne #[98, 97, 100] (by decide) (by decide) htOne (isAsciiToken_of_bool _ (by decide) (by decide)) (Or.inr (by decide))
  · exact eval_flag_two_fail wFlagTwo #[50] #[52, 50] (by decide) (by decide) (isAsciiToken_of_bool _ (by decide) (by decide)) ht42 (Or.inl (by decide))
  · exact eval_table_two_ok wUsersTab sUsers #[52, 50] 9 (by decide) (by decide) (by decide) htUsers ht42 42 (by decide)
  · exact eval_table_two_ok wUsersCr sUsers #[52, 50] 13 (by decide) (by decide) (by decide) htUsers ht42 42 (by decide)
  · rw [parse_table_hash_exact wUsersNbsp (by decide)]
    have hw : wUsersNbsp = sUsers ++ (#[(194 : U8), (160 : U8)] ++ #[52, 50]) := by decide
    rw [hw]
    unfold parseTableHashSpec
    have ⟨h1, h2⟩ := fieldsIterator_token_nbsp_token sUsers #[52, 50] htUsers ht42
    have h3 : odinStringFieldsIterator (#[] : OdinString) = (#[], false, #[]) := rfl
    have h4 : parseDecimalU64Spec #[52, 50] = (42, true) := by decide
    have hne : (sUsers == (#[] : OdinString)) = false := by decide
    simp only [h1, h2, h3, h4, hne, Bool.or_self, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  · exact eval_table_two_ok wUsersU64Max sUsers #[49, 56, 52, 52, 54, 55, 52, 52, 48, 55, 51, 55, 48, 57, 53, 53, 49, 54, 49, 53] 32 (by decide) (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) 18446744073709551615 (by decide)
  · exact eval_table_two_fail wUsersU64Over sUsers #[49, 56, 52, 52, 54, 55, 52, 52, 48, 55, 51, 55, 48, 57, 53, 53, 49, 54, 49, 54] 32 (by decide) (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) (by decide)
  · exact eval_table_two_fail wUsersNeg sUsers #[45, 49] 32 (by decide) (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) (by decide)

end TinyQueryVerified.Stage24PlanCacheProof
