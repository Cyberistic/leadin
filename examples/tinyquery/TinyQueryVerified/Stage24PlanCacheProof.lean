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

private theorem parseU64MaybePrefixed_of_canonical (d : OdinString) (v : U64)
    (hc : isCanonicalDecimalStr d v) :
    odinStrconvParseU64MaybePrefixed d = .ok (v, true) := by
  obtain ⟨hpos, hdec, hval⟩ := hc
  unfold odinStrconvParseU64MaybePrefixed
  have hne0 : (d.size == 0) = false := beq_false_of_ne (by omega)
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  have hidx0 : (if h : 1 < d.size then if d[0]'(by omega) == (43 : U8) then 1 else 0 else 0) = 0 := by
    split
    · have ⟨hlo, _⟩ := hdec 0 hpos
      have hne43 : (d[0]'hpos == (43 : U8)) = false := by
        apply beq_false_of_ne; intro heq
        have h48 : 48 ≤ d[0].toNat := hlo
        have h43 : d[0].toNat = 43 := by rw [heq]; rfl
        omega
      simp [hne43]
    · rfl
  simp only [hidx0]
  have hbase : (if h : 0 + 2 < d.size then
      if d[0]'(by omega) == (48 : U8) then
        let p := d[0 + 1]'(by omega)
        if p == (98 : U8) then (2, 0 + 2)
        else if p == (111 : U8) then (8, 0 + 2)
        else if p == (100 : U8) then (10, 0 + 2)
        else if p == (122 : U8) then (12, 0 + 2)
        else if p == (120 : U8) then (16, 0 + 2)
        else (10, 0)
      else (10, 0)
    else (10, 0)) = (10, 0) := by
    split
    · rename_i h2
      split
      · have ⟨_, hhi⟩ := hdec 1 (by omega)
        have h57 : (d[1]'(by omega)).toNat ≤ 57 := hhi
        have hne : ∀ (k : U8), 57 < k.toNat → (d[1]'(by omega) == k) = false := by
          intro k hk
          apply beq_false_of_ne; intro heq
          have : (d[1]'(by omega)).toNat = k.toNat := congrArg UInt8.toNat heq
          omega
        simp [hne 98 (by decide), hne 111 (by decide), hne 100 (by decide),
              hne 122 (by decide), hne 120 (by decide)]
      · rfl
    · rfl
  simp only [hbase, Nat.sub_zero]
  have hv_le : v.toNat ≤ u64MaxNat := by
    unfold u64MaxNat
    have hlt := v.toNat_lt
    omega
  have hloop := odinParseU64Loop_of_dec d d.size 0 0 0 (by omega)
    (fun j hj _ => hdec j hj) (by unfold decimalVal at hval; rw [hval]; exact hv_le)
  rw [hloop]
  unfold decimalVal at hval
  rw [hval, UInt64.ofNat_toNat]
  have hpos_dec : decide (0 + d.size > 0) = true := decide_eq_true (by omega)
  rw [hpos_dec]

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

private theorem parseU64MaybePrefixed_eq_spec (s : OdinString) :
    odinStrconvParseU64MaybePrefixed s = .ok (parseU64MaybePrefixedSpec s) := by
  unfold odinStrconvParseU64MaybePrefixed parseU64MaybePrefixedSpec
  split <;> rfl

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
      (t, (parseU64MaybePrefixedSpec hv).1, (parseU64MaybePrefixedSpec hv).2) := by
  unfold parseTableHashSpec
  have h1 := fieldsIterator_token_sp1_tail sp hsp t hv ht
  have h2 := fieldsIterator_sp1_token sp hsp hv hhv
  have h3 : odinStringFieldsIterator (#[] : OdinString) = (#[], false, #[]) := rfl
  have ht_ne : (t != (#[] : OdinString)) = true := by
    have hpos := ht.1
    exact bne_iff_ne.mpr (fun heq => by rw [heq] at hpos; simp at hpos)
  simp only [h1, h2, h3, ht_ne, Bool.true_and, Bool.not_false, Bool.and_true]

private theorem parseTableHashSpec_three_sp (t1 t2 t3 : OdinString)
    (ht1 : isAsciiToken t1) (ht2 : isAsciiToken t2) (ht3 : isAsciiToken t3) :
    parseTableHashSpec (t1 ++ (sSpace ++ (t2 ++ (sSpace ++ t3)))) =
      (t1, (parseU64MaybePrefixedSpec t2).1, false) := by
  unfold parseTableHashSpec
  have h1 := fieldsIterator_token_sp1_tail (32 : U8) (by decide) t1 (t2 ++ (sSpace ++ t3)) ht1
  have h2 := fieldsIterator_sp1_token_sp1_tail (32 : U8) (by decide) t2 t3 ht2
  have h3 := fieldsIterator_sp1_token (32 : U8) (by decide) t3 ht3
  simp only [sSpace] at h1 h2 h3 ⊢
  simp only [h1, h2, h3, Bool.not_true, Bool.and_false]

private theorem parseFlagHashSpec_two_sp (f hv : OdinString)
    (hf : isAsciiToken f) (hhv : isAsciiToken hv) :
    parseFlagHashSpec (f ++ (sSpace ++ hv)) =
      (f == sOne, (parseU64MaybePrefixedSpec hv).1,
       (f == sZero || f == sOne) && (parseU64MaybePrefixedSpec hv).2) := by
  unfold parseFlagHashSpec
  have h1 := fieldsIterator_token_sp1_tail (32 : U8) (by decide) f hv hf
  have h2 := fieldsIterator_sp1_token (32 : U8) (by decide) hv hhv
  have h3 : odinStringFieldsIterator (#[] : OdinString) = (#[], false, #[]) := rfl
  simp only [sSpace, sZero, sOne] at h1 h2 ⊢
  simp only [h1, h2, h3, Bool.not_false, Bool.and_true]

private theorem parseFlagHashSpec_three_sp (f hv ex : OdinString)
    (hf : isAsciiToken f) (hhv : isAsciiToken hv) (hex : isAsciiToken ex) :
    parseFlagHashSpec (f ++ (sSpace ++ (hv ++ (sSpace ++ ex)))) =
      (f == sOne, (parseU64MaybePrefixedSpec hv).1, false) := by
  unfold parseFlagHashSpec
  have h1 := fieldsIterator_token_sp1_tail (32 : U8) (by decide) f (hv ++ (sSpace ++ ex)) hf
  have h2 := fieldsIterator_sp1_token_sp1_tail (32 : U8) (by decide) hv ex hhv
  have h3 := fieldsIterator_sp1_token (32 : U8) (by decide) ex hex
  simp only [sSpace, sOne] at h1 h2 h3 ⊢
  simp only [h1, h2, h3, Bool.not_true, Bool.and_false]

/-- Universal exact specification and UB-freedom of `plan_cache.odin:parse_table_hash`. -/
theorem parse_table_hash_exact (rest : OdinString) :
    parse_table_hash rest = .ok (parseTableHashSpec rest) := by
  unfold parse_table_hash parseTableHashSpec
  dsimp only
  rw [parseU64MaybePrefixed_eq_spec]
  rfl

/-- Universal exact specification and UB-freedom of `plan_cache.odin:parse_flag_hash`. -/
theorem parse_flag_hash_exact (rest : OdinString) :
    parse_flag_hash rest = .ok (parseFlagHashSpec rest) := by
  unfold parse_flag_hash parseFlagHashSpec
  dsimp only
  rw [parseU64MaybePrefixed_eq_spec]
  rfl

/-- Universal `write_plan` → `parse_table_hash` round-trip for every non-empty
    whitespace-free ASCII table name and every canonical decimal `u64` hash. -/
theorem parse_table_hash_roundtrip (t d : OdinString) (v : U64)
    (ht : isAsciiToken t) (hd : isCanonicalDecimalStr d v) :
    parse_table_hash (t ++ sSpace ++ d) = .ok (t, v, true) := by
  rw [parse_table_hash_exact, Array.append_assoc]
  have hd_tok := canonicalDecimal_isAsciiToken d v hd
  have h2 := parseTableHashSpec_two_sp1 (32 : U8) (by decide) t d ht hd_tok
  have h4 : parseU64MaybePrefixedSpec d = (v, true) := by
    have hp := parseU64MaybePrefixed_of_canonical d v hd
    rw [parseU64MaybePrefixed_eq_spec] at hp
    exact Result.ok.inj hp
  simp only [sSpace] at h2 ⊢
  rw [h2, h4]

/-- Universal `write_plan` → `parse_flag_hash` round-trip for every boolean flag
    (`"0"`/`"1"`) and every canonical decimal `u64` hash. -/
theorem parse_flag_hash_roundtrip (flag : Bool) (d : OdinString) (v : U64)
    (hd : isCanonicalDecimalStr d v) :
    parse_flag_hash ((if flag then sOne else sZero) ++ sSpace ++ d) = .ok (flag, v, true) := by
  rw [parse_flag_hash_exact, Array.append_assoc]
  have hf_tok : isAsciiToken (if flag then sOne else sZero) := by
    cases flag
    · exact isAsciiToken_of_bool sZero (by decide) (by decide)
    · exact isAsciiToken_of_bool sOne (by decide) (by decide)
  have hd_tok := canonicalDecimal_isAsciiToken d v hd
  have h2 := parseFlagHashSpec_two_sp (if flag then sOne else sZero) d hf_tok hd_tok
  have h4 : parseU64MaybePrefixedSpec d = (v, true) := by
    have hp := parseU64MaybePrefixed_of_canonical d v hd
    rw [parseU64MaybePrefixed_eq_spec] at hp
    exact Result.ok.inj hp
  rw [h2, h4]
  cases flag
  · have h0 : (sZero == sOne) = false := by decide
    simp [h0]
  · simp

/-- Universal malformed-line rejection for `parse_table_hash`:
    whitespace-only lines, single-token lines (missing hash), and lines with
    a third trailing token are all rejected (`ok = false`). -/
theorem parse_table_hash_rejects_malformed :
    (∀ s : OdinString, isAsciiWhitespace s → (parseTableHashSpec s).2.2 = false) ∧
    (∀ t : OdinString, isAsciiToken t → (parseTableHashSpec t).2.2 = false) ∧
    (∀ t1 t2 t3 : OdinString, isAsciiToken t1 → isAsciiToken t2 → isAsciiToken t3 →
      (parseTableHashSpec (t1 ++ sSpace ++ (t2 ++ sSpace ++ t3))).2.2 = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hw
    unfold parseTableHashSpec
    simp [fieldsIterator_of_ascii_whitespace s hw]
  · intro t ht
    unfold parseTableHashSpec
    have h1 := fieldsIterator_token_only t ht
    have h0 : odinStringFieldsIterator (#[] : OdinString) = (#[], false, #[]) := rfl
    have hp0 : parseU64MaybePrefixedSpec (#[] : OdinString) = (0, false) := rfl
    simp [h1, h0, hp0]
  · intro t1 t2 t3 ht1 ht2 ht3
    rw [Array.append_assoc, Array.append_assoc]
    rw [parseTableHashSpec_three_sp t1 t2 t3 ht1 ht2 ht3]

/-- Universal malformed-line rejection for `parse_flag_hash`:
    whitespace-only lines, single-token lines, invalid flag tokens (`∉ {"0", "1"}`),
    and lines with a third trailing token are all rejected (`ok = false`). -/
theorem parse_flag_hash_rejects_malformed :
    (∀ s : OdinString, isAsciiWhitespace s → (parseFlagHashSpec s).2.2 = false) ∧
    (∀ t : OdinString, isAsciiToken t → (parseFlagHashSpec t).2.2 = false) ∧
    (∀ f d : OdinString, isAsciiToken f → isAsciiToken d → f ≠ sZero → f ≠ sOne →
      (parseFlagHashSpec (f ++ sSpace ++ d)).2.2 = false) ∧
    (∀ t1 t2 t3 : OdinString, isAsciiToken t1 → isAsciiToken t2 → isAsciiToken t3 →
      (parseFlagHashSpec (t1 ++ sSpace ++ (t2 ++ sSpace ++ t3))).2.2 = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hw
    unfold parseFlagHashSpec
    simp [fieldsIterator_of_ascii_whitespace s hw]
  · intro t ht
    unfold parseFlagHashSpec
    have h1 := fieldsIterator_token_only t ht
    have h0 : odinStringFieldsIterator (#[] : OdinString) = (#[], false, #[]) := rfl
    have hp0 : parseU64MaybePrefixedSpec (#[] : OdinString) = (0, false) := rfl
    simp [h1, h0, hp0]
  · intro f d hf hd hne0 hne1
    rw [Array.append_assoc, parseFlagHashSpec_two_sp f d hf hd]
    have h0 : (f == sZero) = false := beq_false_of_ne hne0
    have h1 : (f == sOne) = false := beq_false_of_ne hne1
    simp [h0, h1]
  · intro t1 t2 t3 ht1 ht2 ht3
    rw [Array.append_assoc, Array.append_assoc]
    rw [parseFlagHashSpec_three_sp t1 t2 t3 ht1 ht2 ht3]

private theorem eval_table_two (w t hv : OdinString) (sp : U8) (hsp : odinIsAsciiSpace sp = true)
    (hw : w = t ++ (#[sp] ++ hv))
    (ht : isAsciiToken t) (hhv : isAsciiToken hv)
    (v : U64) (ok : Bool) (hp : parseU64MaybePrefixedSpec hv = (v, ok)) :
    parse_table_hash w = .ok (t, v, ok) := by
  rw [parse_table_hash_exact, hw, parseTableHashSpec_two_sp1 sp hsp t hv ht hhv, hp]

private theorem eval_table_three (w t1 t2 t3 : OdinString)
    (hw : w = t1 ++ (sSpace ++ (t2 ++ (sSpace ++ t3))))
    (ht1 : isAsciiToken t1) (ht2 : isAsciiToken t2) (ht3 : isAsciiToken t3)
    (v : U64) (hp : (parseU64MaybePrefixedSpec t2).1 = v) :
    parse_table_hash w = .ok (t1, v, false) := by
  rw [parse_table_hash_exact, hw, parseTableHashSpec_three_sp t1 t2 t3 ht1 ht2 ht3, hp]

private theorem eval_flag_two (w f hv : OdinString)
    (hw : w = f ++ (sSpace ++ hv))
    (hf : isAsciiToken f) (hhv : isAsciiToken hv)
    (fl : Bool) (v : U64) (ok : Bool)
    (hfl : (f == sOne) = fl)
    (hok : ((f == sZero || f == sOne) && (parseU64MaybePrefixedSpec hv).2) = ok)
    (hv_eq : (parseU64MaybePrefixedSpec hv).1 = v) :
    parse_flag_hash w = .ok (fl, v, ok) := by
  rw [parse_flag_hash_exact, hw, parseFlagHashSpec_two_sp f hv hf hhv, hok, hfl, hv_eq]

private theorem eval_flag_three (w f hv ex : OdinString)
    (hw : w = f ++ (sSpace ++ (hv ++ (sSpace ++ ex))))
    (hf : isAsciiToken f) (hhv : isAsciiToken hv) (hex : isAsciiToken ex)
    (fl : Bool) (v : U64)
    (hfl : (f == sOne) = fl) (hv_eq : (parseU64MaybePrefixedSpec hv).1 = v) :
    parse_flag_hash w = .ok (fl, v, false) := by
  rw [parse_flag_hash_exact, hw, parseFlagHashSpec_three_sp f hv ex hf hhv hex, hfl, hv_eq]

/-- Machine-checked proofs of REAL bugs & boundary behaviors in unmodified
    `engine/plan_cache.odin` (`parse_table_hash` and `parse_flag_hash`):
    1. 1-arg `strconv.parse_u64` (base 0) silently accepts non-decimal prefixes
       (`0x`, `0o`, `0b`, `0z`), leading `+`, and `_` separators while rejecting
       uppercase `0X`.
    2. Space-containing SQL table names (`"my table"`) serialized by `write_plan`
       as `"my table 42"` fail `parse_table_hash` (`ok = false`, permanent cache miss).
    3. Failed parses leak non-zero partial return values (`("users", 42, false)`,
       `(true, 42, false)`, `(true, 0, false)`).
    4. Arbitrary whitespace (`\t`, `\r`, UTF-8 NBSP `U+00A0`) is accepted as a
       field delimiter.
    5. `u64.max` (`18446744073709551615`) succeeds while `u64.max + 1`
       (`18446744073709551616`) is rejected (leaking partial `1844674407370955161`),
       negative `"-1"` is rejected, and flag `"2"` is rejected. -/
theorem plan_cache_boundary_and_real_bugs :
    parse_table_hash wUsersHex = .ok (sUsers, (16 : U64), true) ∧
    parse_table_hash wUsersOct = .ok (sUsers, (8 : U64), true) ∧
    parse_table_hash wUsersBin = .ok (sUsers, (10 : U64), true) ∧
    parse_table_hash wUsersDoz = .ok (sUsers, (12 : U64), true) ∧
    parse_table_hash wUsersPlus = .ok (sUsers, (42 : U64), true) ∧
    parse_table_hash wUsersUnderscore = .ok (sUsers, (1000 : U64), true) ∧
    parse_table_hash wUsersUpperHex = .ok (sUsers, (0 : U64), false) ∧
    parse_flag_hash wFlagHex = .ok (true, (16 : U64), true) ∧
    parse_flag_hash wFlagUnderscore = .ok (false, (1000 : U64), true) ∧
    parse_table_hash wSpacedTable = .ok (sMy, (0 : U64), false) ∧
    parse_table_hash wTableExtra = .ok (sUsers, (42 : U64), false) ∧
    parse_flag_hash wFlagExtra = .ok (true, (42 : U64), false) ∧
    parse_flag_hash wFlagBad = .ok (true, (0 : U64), false) ∧
    parse_flag_hash wFlagTwo = .ok (false, (42 : U64), false) ∧
    parse_table_hash wUsersTab = .ok (sUsers, (42 : U64), true) ∧
    parse_table_hash wUsersCr = .ok (sUsers, (42 : U64), true) ∧
    parse_table_hash wUsersNbsp = .ok (sUsers, (42 : U64), true) ∧
    parse_table_hash wUsersU64Max = .ok (sUsers, (18446744073709551615 : U64), true) ∧
    parse_table_hash wUsersU64Over = .ok (sUsers, (1844674407370955161 : U64), false) ∧
    parse_table_hash wUsersNeg = .ok (sUsers, (0 : U64), false) := by
  have htUsers : isAsciiToken sUsers := isAsciiToken_of_bool _ (by decide) (by decide)
  have htMy : isAsciiToken sMy := isAsciiToken_of_bool _ (by decide) (by decide)
  have htZero : isAsciiToken sZero := isAsciiToken_of_bool _ (by decide) (by decide)
  have htOne : isAsciiToken sOne := isAsciiToken_of_bool _ (by decide) (by decide)
  have ht42 : isAsciiToken #[52, 50] := isAsciiToken_of_bool _ (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eval_table_two wUsersHex sUsers #[48, 120, 49, 48] 32 (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) 16 true (by decide)
  · exact eval_table_two wUsersOct sUsers #[48, 111, 49, 48] 32 (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) 8 true (by decide)
  · exact eval_table_two wUsersBin sUsers #[48, 98, 49, 48, 49, 48] 32 (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) 10 true (by decide)
  · exact eval_table_two wUsersDoz sUsers #[48, 122, 49, 48] 32 (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) 12 true (by decide)
  · exact eval_table_two wUsersPlus sUsers #[43, 52, 50] 32 (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) 42 true (by decide)
  · exact eval_table_two wUsersUnderscore sUsers #[49, 95, 48, 48, 48] 32 (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) 1000 true (by decide)
  · exact eval_table_two wUsersUpperHex sUsers #[48, 88, 49, 48] 32 (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) 0 false (by decide)
  · exact eval_flag_two wFlagHex sOne #[48, 120, 49, 48] (by decide) htOne (isAsciiToken_of_bool _ (by decide) (by decide)) true 16 true (by decide) (by decide) (by decide)
  · exact eval_flag_two wFlagUnderscore sZero #[49, 95, 48, 48, 48] (by decide) htZero (isAsciiToken_of_bool _ (by decide) (by decide)) false 1000 true (by decide) (by decide) (by decide)
  · exact eval_table_three wSpacedTable sMy #[116, 97, 98, 108, 101] #[52, 50] (by decide) htMy (isAsciiToken_of_bool _ (by decide) (by decide)) ht42 0 (by decide)
  · exact eval_table_three wTableExtra sUsers #[52, 50] #[101, 120, 116, 114, 97] (by decide) htUsers ht42 (isAsciiToken_of_bool _ (by decide) (by decide)) 42 (by decide)
  · exact eval_flag_three wFlagExtra sOne #[52, 50] #[101, 120, 116, 114, 97] (by decide) htOne ht42 (isAsciiToken_of_bool _ (by decide) (by decide)) true 42 (by decide) (by decide)
  · exact eval_flag_two wFlagBad sOne #[98, 97, 100] (by decide) htOne (isAsciiToken_of_bool _ (by decide) (by decide)) true 0 false (by decide) (by decide) (by decide)
  · exact eval_flag_two wFlagTwo #[50] #[52, 50] (by decide) (isAsciiToken_of_bool _ (by decide) (by decide)) ht42 false 42 false (by decide) (by decide) (by decide)
  · exact eval_table_two wUsersTab sUsers #[52, 50] 9 (by decide) (by decide) htUsers ht42 42 true (by decide)
  · exact eval_table_two wUsersCr sUsers #[52, 50] 13 (by decide) (by decide) htUsers ht42 42 true (by decide)
  · rw [parse_table_hash_exact]
    have hw : wUsersNbsp = sUsers ++ (#[(194 : U8), (160 : U8)] ++ #[52, 50]) := by decide
    rw [hw]
    unfold parseTableHashSpec
    have ⟨h1, h2⟩ := fieldsIterator_token_nbsp_token sUsers #[52, 50] htUsers ht42
    have h3 : odinStringFieldsIterator (#[] : OdinString) = (#[], false, #[]) := rfl
    have h4 : parseU64MaybePrefixedSpec #[52, 50] = (42, true) := by decide
    have hne : (sUsers != (#[] : OdinString)) = true := by decide
    simp only [h1, h2, h3, h4, hne, Bool.and_self, Bool.not_false]
  · exact eval_table_two wUsersU64Max sUsers #[49, 56, 52, 52, 54, 55, 52, 52, 48, 55, 51, 55, 48, 57, 53, 53, 49, 54, 49, 53] 32 (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) 18446744073709551615 true (by decide)
  · exact eval_table_two wUsersU64Over sUsers #[49, 56, 52, 52, 54, 55, 52, 52, 48, 55, 51, 55, 48, 57, 53, 53, 49, 54, 49, 54] 32 (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) 1844674407370955161 false (by decide)
  · exact eval_table_two wUsersNeg sUsers #[45, 49] 32 (by decide) (by decide) htUsers (isAsciiToken_of_bool _ (by decide) (by decide)) 0 false (by decide)

end TinyQueryVerified.Stage24PlanCacheProof
