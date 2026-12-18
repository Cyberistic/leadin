import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage20JoinElimCaptured
import TinyQueryVerified.Stage20JoinElimSpec

namespace TinyQueryVerified.Stage20JoinElimProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage20JoinElimCaptured
open TinyQueryVerified.Stage20JoinElimSpec

/-! ## Shared `Int64` / `sliceLen` / `sliceGet` / `sliceSub` helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) :=
  Int64.toBitVec_inj.mp (by simp [Int64.toBitVec_ofInt, BitVec.ofInt_natCast])

private theorem int64_toInt_ofNat_lt {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofNat n).toInt = (n : Int) := by
  rw [int64_ofNat_eq_ofInt]
  exact int64_toInt_ofInt_nat hmax

private theorem int64_add_nat {a b : Nat} (hmax : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) + Int64.ofInt (b : Int)).toInt = ((a + b : Nat) : Int) := by
  rw [Int64.toInt_add, int64_toInt_ofInt_nat (by omega), int64_toInt_ofInt_nat (by omega)]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem int64_add_nat_eq {a b : Nat} (hmax : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    Int64.ofInt (a : Int) + Int64.ofInt (b : Int) = Int64.ofInt ((a + b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  rw [int64_add_nat hmax, int64_toInt_ofInt_nat hmax]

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

private theorem sliceGet_ok_toInt {α : Type} (s : Array α) (idx : Int64) (idxN : Nat)
    (hidx : idx.toInt = (idxN : Int)) (hlt : idxN < s.size) :
    sliceGet s idx = .ok (s[idxN]'hlt) := by
  unfold sliceGet
  rw [hidx]
  have hneg : ¬ ((idxN : Int) < 0) := by omega
  simp only [hneg, ↓reduceDIte, Int.toNat_natCast, hlt]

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

private theorem int64_gt_iff (a b : Int64) : (a > b) ↔ b.toInt < a.toInt := by
  change b < a ↔ b.toInt < a.toInt
  exact Int64.lt_iff_toInt_lt

/-! ## 1. `strings_has_prefix` (`core/strings/strings.odin:581`) -/

/-- Exact specification of `core:strings.has_prefix` (zero UB). -/
theorem strings_has_prefix_exact (s pfx : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) (hp : (pfx.size : Int) ≤ i64MaxInt) :
    strings_has_prefix s pfx = .ok (hasPrefixSpec s pfx) := by
  unfold strings_has_prefix hasPrefixSpec
  rw [sliceLen_ok s hs, sliceLen_ok pfx hp]
  simp only [result_bind_ok]
  have hge_iff : (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (pfx.size : Int)) ↔ pfx.size ≤ s.size := by
    rw [int64_ge_iff, int64_toInt_ofInt_nat hs, int64_toInt_ofInt_nat hp]; omega
  by_cases hle : pfx.size ≤ s.size
  · have hge : Int64.ofInt (s.size : Int) ≥ Int64.ofInt (pfx.size : Int) := hge_iff.mpr hle
    have hge_nat : s.size ≥ pfx.size := hle
    simp only [hge, hge_nat, ↓reduceIte]
    have hsub := sliceSub_ok_toInt s (0 : Int64) (Int64.ofInt (pfx.size : Int))
      0 pfx.size rfl (int64_toInt_ofInt_nat hp) (Nat.zero_le _) hle
    rw [hsub]
    rfl
  · have hnge : ¬ (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (pfx.size : Int)) := fun h => hle (hge_iff.mp h)
    have hnge_nat : ¬ (s.size ≥ pfx.size) := hle
    simp only [hnge, hnge_nat, ↓reduceIte, result_pure_eq]

/-! ## 2. `odinStringIndex` / `odinStringIndexByte` bridges -/

private theorem odinStringIndexAux_eq (s sub : OdinString) (i rem : Nat) :
    odinStringIndexAux s sub i rem =
      match firstSubIndexAux s sub i rem with
      | some k => Int64.ofNat k
      | none => (-1 : Int64) := by
  induction rem generalizing i with
  | zero => rfl
  | succ rem ih =>
    unfold odinStringIndexAux firstSubIndexAux
    split
    · split
      · rfl
      · exact ih (i + 1)
    · rfl

private theorem firstSubIndexAux_bounds (s sub : OdinString) (i rem idx : Nat)
    (h : firstSubIndexAux s sub i rem = some idx) :
    i ≤ idx ∧ idx + sub.size ≤ s.size ∧ odinStringMatchAt s sub idx sub.size = true := by
  induction rem generalizing i with
  | zero => simp [firstSubIndexAux] at h
  | succ rem ih =>
    unfold firstSubIndexAux at h
    split at h
    · rename_i hle
      split at h
      · rename_i hm
        have heq : i = idx := Option.some.inj h
        subst heq
        exact ⟨Nat.le_refl _, hle, hm⟩
      · obtain ⟨h1, h2, h3⟩ := ih (i + 1) h
        exact ⟨by omega, h2, h3⟩
    · nomatch h

private theorem firstSubIndex_bounds (s sub : OdinString) (idx : Nat)
    (h : firstSubIndex s sub = some idx) :
    idx + sub.size ≤ s.size ∧ odinStringMatchAt s sub idx sub.size = true := by
  unfold firstSubIndex at h
  by_cases h0 : sub.size = 0
  · have hb : (sub.size == 0) = true := beq_iff_eq.mpr h0
    simp only [hb, ↓reduceIte] at h
    have heq : 0 = idx := Option.some.inj h
    subst heq
    simp [h0, odinStringMatchAt]
  · have hb : (sub.size == 0) = false := beq_eq_false_iff_ne.mpr h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : sub.size > s.size
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      obtain ⟨_, h2, h3⟩ := firstSubIndexAux_bounds s sub 0 (s.size - sub.size + 1) idx h
      exact ⟨h2, h3⟩

private theorem odinStringIndex_eq (s sub : OdinString) (hs : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndex s sub = .ok (match firstSubIndex s sub with
      | some idx => Int64.ofNat idx
      | none => (-1 : Int64)) := by
  unfold odinStringIndex firstSubIndex
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · rw [odinStringIndexAux_eq]

private theorem odinStringMatchAt_eq (s sub : OdinString) (pos k : Nat)
    (h1 : pos + k ≤ s.size) (h2 : k ≤ sub.size)
    (hm : odinStringMatchAt s sub pos k = true) :
    ∀ j (hj : j < k), s[pos + j]'(by omega) = sub[j]'(by omega) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    unfold odinStringMatchAt at hm
    have ha : pos + k < s.size := by omega
    have hb : k < sub.size := by omega
    simp only [ha, hb, ↓reduceDIte] at hm
    by_cases heq : (s[pos + k]'ha == sub[k]'hb) = true
    · simp only [heq, ↓reduceIte] at hm
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact beq_iff_eq.mp heq
      · exact ih (by omega) (by omega) hm j (by omega)
    · simp [heq] at hm

private theorem odinStringIndexByteAux_eq (s : OdinString) (c : U8) (i : Nat) :
    odinStringIndexByteAux s c i =
      match firstByteIndexAux s c i (s.size - i) with
      | some k => Int64.ofNat k
      | none => (-1 : Int64) := by
  unfold odinStringIndexByteAux
  by_cases hlt : i < s.size
  · have hrem : s.size - i = (s.size - (i + 1)) + 1 := by omega
    rw [hrem]
    unfold firstByteIndexAux
    simp only [hlt, ↓reduceDIte]
    split
    · rfl
    · exact odinStringIndexByteAux_eq s c (i + 1)
  · have hrem : s.size - i = 0 := by omega
    rw [hrem]
    simp only [hlt, ↓reduceDIte, firstByteIndexAux]
termination_by s.size - i

private theorem firstByteIndexAux_lt (s : OdinString) (c : U8) (i rem k : Nat)
    (h : firstByteIndexAux s c i rem = some k) :
    i ≤ k ∧ ∃ hlt : k < s.size, s[k]'hlt = c := by
  induction rem generalizing i with
  | zero => simp [firstByteIndexAux] at h
  | succ rem ih =>
    unfold firstByteIndexAux at h
    split at h
    · rename_i hlt
      split at h
      · rename_i heq
        have hk : i = k := Option.some.inj h
        subst hk
        exact ⟨Nat.le_refl _, hlt, beq_iff_eq.mp heq⟩
      · obtain ⟨h1, h2, h3⟩ := ih (i + 1) h
        exact ⟨by omega, h2, h3⟩
    · nomatch h

/-! ## 3. `split_alias`, `scan_parts`, `table_name`, `table_alias` -/

/-- Exact specification of `types.split_alias` on all bounded strings (zero UB). -/
theorem split_alias_exact (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    split_alias name = .ok (splitAliasSpec name) := by
  unfold split_alias splitAliasSpec
  have hsep : (#[(32 : U8), 65, 83, 32] : OdinString) = asSep := rfl
  rw [hsep, odinStringIndex_eq name asSep hmax]
  simp only [result_bind_ok]
  cases hidx : firstSubIndex name asSep with
  | none =>
    have hnge : ¬ ((-1 : Int64) ≥ (0 : Int64)) := by decide
    simp only [hnge, ↓reduceIte, result_pure_eq]
  | some idx =>
    have ⟨hbound, _⟩ := firstSubIndex_bounds name asSep idx hidx
    have h4sz : asSep.size = 4 := rfl
    have hge : Int64.ofNat idx ≥ (0 : Int64) := by
      rw [int64_ge_iff, int64_toInt_ofNat_lt (by omega)]; change (0 : Int) ≤ (idx : Int); omega
    simp only [hge, ↓reduceIte, sliceLen_ok name hmax, result_bind_ok]
    have hsub1 := sliceSub_ok_toInt name (0 : Int64) (Int64.ofNat idx) 0 idx
      rfl (int64_toInt_ofNat_lt (by omega)) (Nat.zero_le _) (by omega)
    have hidx4 : (Int64.ofNat idx + (4 : Int64)).toInt = ((idx + 4 : Nat) : Int) := by
      rw [int64_ofNat_eq_ofInt]
      have h4 : (4 : Int64) = Int64.ofInt ((4 : Nat) : Int) := rfl
      rw [h4]
      exact int64_add_nat (by omega)
    have hsub2 := sliceSub_ok_toInt name (Int64.ofNat idx + (4 : Int64)) (Int64.ofInt (name.size : Int))
      (idx + 4) name.size hidx4 (int64_toInt_ofInt_nat hmax) (by omega) (Nat.le_refl _)
    rw [hsub1, hsub2]
    rfl

/-- Exact round-trip invariant of `split_alias`: when `" AS "` occurs, `body ++ " AS " ++ alias = name`;
when absent, `body = name ∧ alias = ""`. -/
theorem split_alias_roundtrip (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    ∃ body alias, split_alias name = .ok (body, alias) ∧
      ((firstSubIndex name asSep ≠ none ∧ body ++ asSep ++ alias = name) ∨
       (firstSubIndex name asSep = none ∧ body = name ∧ alias = #[])) := by
  have hsp := split_alias_exact name hmax
  unfold splitAliasSpec at hsp
  cases hidx : firstSubIndex name asSep with
  | none =>
    rw [hidx] at hsp
    exact ⟨name, #[], hsp, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | some idx =>
    rw [hidx] at hsp
    refine ⟨name.extract 0 idx, name.extract (idx + 4) name.size, hsp, Or.inl ⟨(fun h => nomatch h), ?_⟩⟩
    have ⟨hbound, hmatch⟩ := firstSubIndex_bounds name asSep idx hidx
    have h4sz : asSep.size = 4 := rfl
    have hbytes := odinStringMatchAt_eq name asSep idx 4 (by omega) (by omega) hmatch
    apply Array.ext
    · simp only [Array.size_append, Array.size_extract, h4sz]; omega
    · intro k h1 h2
      have hsz_b : (name.extract 0 idx).size = idx := by simp only [Array.size_extract]; omega
      have hsz_ba : (name.extract 0 idx ++ asSep).size = idx + 4 := by
        simp only [Array.size_append, hsz_b, h4sz]
      by_cases hk1 : k < idx
      · rw [Array.getElem_append_left (by omega)]
        rw [Array.getElem_append_left (by omega)]
        rw [Array.getElem_extract]; simp
      · by_cases hk2 : k < idx + 4
        · rw [Array.getElem_append_left (by omega)]
          rw [Array.getElem_append_right (by omega)]
          have hsub := hbytes (k - idx) (by omega)
          have hkpos : idx + (k - idx) = k := by omega
          have hksub : k - (name.extract 0 idx).size = k - idx := by omega
          simp only [hksub]
          rw [← hsub]
          simp only [hkpos]
        · rw [Array.getElem_append_right (by omega)]
          rw [Array.getElem_extract]
          have hpos : idx + 4 + (k - (name.extract 0 idx ++ asSep).size) = k := by omega
          simp only [hpos]

/-- Exact specification of `types.table_name` on all bounded strings (zero UB). -/
theorem table_name_exact (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    table_name name = .ok (tableNameSpec name) := by
  unfold table_name tableNameSpec
  rw [split_alias_exact name hmax]
  rfl

/-- Exact specification of `types.table_alias` on all bounded strings (zero UB). -/
theorem table_alias_exact (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    table_alias name = .ok (tableAliasSpec name) := by
  unfold table_alias tableAliasSpec
  rw [split_alias_exact name hmax]
  simp only [result_bind_ok]
  have hp2_le : (splitAliasSpec name).2.size ≤ name.size := by
    unfold splitAliasSpec
    cases firstSubIndex name asSep with
    | none => simp
    | some idx => simp only [Array.size_extract]; omega
  generalize splitAliasSpec name = p at hp2_le ⊢
  by_cases hemp : (p.2 == #[]) = true
  · simp only [hemp, ↓reduceIte, result_pure_eq]
  · have hfalse : (p.2 == #[]) = false := Bool.eq_false_iff.mpr hemp
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hp2_sz : (p.2.size : Int) ≤ i64MaxInt := by omega
    unfold odinStringIndexByte
    have hgt : ¬ ((p.2.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte, result_bind_ok]
    rw [odinStringIndexByteAux_eq]
    unfold firstByteIndex
    simp only [Nat.sub_zero]
    cases hidx : firstByteIndexAux p.2 (40 : U8) 0 p.2.size with
    | none =>
      have hnge : ¬ ((-1 : Int64) ≥ (0 : Int64)) := by decide
      simp only [hnge, ↓reduceIte, result_pure_eq]
    | some idx =>
      have ⟨_, hilt, _⟩ := firstByteIndexAux_lt p.2 (40 : U8) 0 p.2.size idx hidx
      have hge : Int64.ofNat idx ≥ (0 : Int64) := by
        rw [int64_ge_iff, int64_toInt_ofNat_lt (by omega)]; change (0 : Int) ≤ (idx : Int); omega
      simp only [hge, ↓reduceIte]
      have hsub := sliceSub_ok_toInt p.2 (0 : Int64) (Int64.ofNat idx) 0 idx
        rfl (int64_toInt_ofNat_lt (by omega)) (Nat.zero_le _) (by omega)
      rw [hsub]
      rfl

/-- Exact specification of `join_elim.scan_parts` on all bounded strings (zero UB). -/
theorem scan_parts_exact (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    scan_parts name = .ok (scanPartsSpec name) := by
  unfold scan_parts scanPartsSpec
  rw [table_name_exact name hmax, table_alias_exact name hmax]
  rfl

/-- Fix-correctness theorem: `scan_parts` now agrees universally with `(table_name, table_alias)`,
    including on table-function column lists (`"f() AS t(a)"` -> `("f()", "t")`). -/
theorem scan_parts_agrees_with_table_alias :
    (∀ name : OdinString, (name.size : Int) ≤ i64MaxInt →
      scan_parts name = .ok (tableNameSpec name, tableAliasSpec name)) ∧
    scan_parts #[(102 : U8), 40, 41, 32, 65, 83, 32, 116, 40, 97, 41] =
      .ok (#[(102 : U8), 40, 41], #[(116 : U8)]) := by
  constructor
  · intro name hmax
    exact scan_parts_exact name hmax
  · let tf : OdinString := #[(102 : U8), 40, 41, 32, 65, 83, 32, 116, 40, 97, 41]
    rw [scan_parts_exact tf (by decide)]
    unfold scanPartsSpec tableNameSpec tableAliasSpec
    have hsp : splitAliasSpec tf = (#[(102 : U8), 40, 41], #[(116 : U8), 40, 97, 41]) := rfl
    have hfb : firstByteIndex #[(116 : U8), 40, 97, 41] (40 : U8) = some 1 := rfl
    rw [hsp]
    simp only [hfb]
    have htr : odinStringTrimSpace (#[(116 : U8), 40, 97, 41].extract 0 1) = #[(116 : U8)] := by
      unfold odinStringTrimSpace odinTrimLeftSpaceAux odinTrimRightSpaceAux odinIsAsciiSpace
      rfl
    rw [htr]; rfl

private theorem int64_sub_one_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int) - (1 : I64)).toInt = (n : Int) - 1 := by
  rw [Int64.toInt_sub, int64_toInt_ofInt_nat hmax]
  have h1 : (1 : I64).toInt = 1 := rfl
  rw [h1]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem isAscii_extract {s : OdinString} (hs : isAsciiStr s) (lo hi : Nat) :
    isAsciiStr (s.extract lo hi) := by
  intro j hj
  rw [Array.getElem_extract]
  exact hs (lo + j) (by simp only [Array.size_extract] at hj; omega)

private theorem isAscii_const {s : OdinString} (h : s.toList.all (fun b => decide (b < (128 : U8))) = true) :
    isAsciiStr s := by
  intro j hj
  have hmem : s[j]'hj ∈ s.toList := List.mem_iff_getElem.mpr ⟨j, by simpa using hj, rfl⟩
  exact decide_eq_true_eq.mp (List.all_eq_true.mp h _ hmem)

private theorem odinAsciiEqualFoldAux_eq_asciiEqSliceAtAux (text alias : OdinString) (i j rem : Nat)
    (hbound : i + alias.size ≤ text.size) (hrem : j + rem = alias.size) :
    odinAsciiEqualFoldAux (text.extract i (i + alias.size)) alias j rem =
      asciiEqSliceAtAux text alias i j rem := by
  induction rem generalizing j with
  | zero => rfl
  | succ rem ih =>
    unfold odinAsciiEqualFoldAux asciiEqSliceAtAux
    have hsz : (text.extract i (i + alias.size)).size = alias.size := by
      simp only [Array.size_extract]; omega
    have h1 : i + j < text.size := by omega
    have h2 : j < alias.size := by omega
    have h12 : j < (text.extract i (i + alias.size)).size ∧ j < alias.size := ⟨by omega, h2⟩
    simp only [h12, h1, h2, and_self, ↓reduceDIte]
    rw [Array.getElem_extract]
    have hlo : ∀ b : U8, odinAsciiToLower b = asciiLowerByte b := fun _ => rfl
    rw [hlo, hlo]
    cases heq : (asciiLowerByte (text[i + j]'h1) == asciiLowerByte (alias[j]'h2))
    · have hne : (asciiLowerByte (text[i + j]'h1) != asciiLowerByte (alias[j]'h2)) = true := by simp [bne, heq]
      simp [hne]
    · have hne : (asciiLowerByte (text[i + j]'h1) != asciiLowerByte (alias[j]'h2)) = false := by simp [bne, heq]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (j + 1) (by omega)

private theorem odinStringEqualFold_extract (text alias : OdinString) (i : Nat)
    (ht : isAsciiStr text) (ha : isAsciiStr alias)
    (hbound : i + alias.size ≤ text.size) :
    odinStringEqualFold (text.extract i (i + alias.size)) alias = .ok (asciiEqSliceAt text alias i) := by
  unfold odinStringEqualFold asciiEqSliceAt
  have hno_any : ∀ (u : OdinString), isAsciiStr u → u.any (fun b => b >= (128 : UInt8)) = false := by
    intro u hu
    rw [Array.any_eq_false]
    intro j hj hge
    have hlt := hu j hj
    have h1 : u[j].toNat < 128 := UInt8.lt_iff_toNat_lt.mp hlt
    have h2 : (128 : UInt8).toNat ≤ u[j].toNat := UInt8.le_iff_toNat_le.mp (decide_eq_true_eq.mp hge)
    have h128 : (128 : UInt8).toNat = 128 := rfl
    omega
  have h1 := hno_any (text.extract i (i + alias.size)) (isAscii_extract ht i (i + alias.size))
  have h2 := hno_any alias ha
  have hsz : (text.extract i (i + alias.size)).size = alias.size := by
    simp only [Array.size_extract]; omega
  rw [h1, h2]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hsz, bne_self_eq_false]
  exact congrArg Result.ok (odinAsciiEqualFoldAux_eq_asciiEqSliceAtAux text alias i 0 alias.size hbound (Nat.zero_add _))

/-! ## 4. `has_alias_prefix` (`join_elim.odin:18`) -/

/-- Exact specification of `join_elim.has_alias_prefix` on all bounded strings (zero UB),
    guarding both empty alias and trailing dot without column name. -/
theorem has_alias_prefix_exact (name alias : OdinString)
    (hn : (name.size : Int) ≤ i64MaxInt) (ha : (alias.size : Int) ≤ i64MaxInt) :
    has_alias_prefix name alias = .ok (hasAliasPrefixSpec name alias) := by
  unfold has_alias_prefix hasAliasPrefixSpec
  rw [sliceLen_ok alias ha]
  simp only [result_bind_ok]
  have hpos_iff : (Int64.ofInt (alias.size : Int) > (0 : I64)) ↔ 0 < alias.size := by
    rw [int64_gt_iff, int64_toInt_ofInt_nat ha]; change (0 : Int) < (alias.size : Int) ↔ _; omega
  by_cases hapos : 0 < alias.size
  · have hpos64 : Int64.ofInt (alias.size : Int) > (0 : I64) := hpos_iff.mpr hapos
    simp only [hpos64, ↓reduceIte, sliceLen_ok name hn, result_bind_ok, result_pure_eq]
    have hlt_iff : (Int64.ofInt (alias.size : Int) < Int64.ofInt (name.size : Int) - (1 : I64)) ↔
        alias.size + 1 < name.size := by
      rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat ha, int64_sub_one_nat hn]; omega
    by_cases hlt1 : alias.size + 1 < name.size
    · have hlt64 : decide (Int64.ofInt (alias.size : Int) < Int64.ofInt (name.size : Int) - (1 : I64)) = true :=
        decide_eq_true (hlt_iff.mpr hlt1)
      have hboth : 0 < alias.size ∧ alias.size + 1 < name.size := ⟨hapos, hlt1⟩
      have hgt : alias.size < name.size := by omega
      simp only [hlt64, hboth, and_self, ↓reduceIte, ↓reduceDIte, result_bind_ok, result_pure_eq]
      rw [sliceGet_ok_toInt name (Int64.ofInt (alias.size : Int)) alias.size (int64_toInt_ofInt_nat ha) hgt]
      simp only [result_bind_ok, result_pure_eq]
      cases (name[alias.size]'hgt == (46 : U8)) with
      | true =>
        simp only [↓reduceIte, Bool.true_and, strings_has_prefix_exact name alias hn ha, result_bind_ok, result_pure_eq]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, result_bind_ok, result_pure_eq]
    · have hlt64 : decide (Int64.ofInt (alias.size : Int) < Int64.ofInt (name.size : Int) - (1 : I64)) = false :=
        decide_eq_false (fun h => hlt1 (hlt_iff.mp h))
      have hnotboth : ¬ (0 < alias.size ∧ alias.size + 1 < name.size) := by omega
      simp only [hlt64, hnotboth, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, result_bind_ok, result_pure_eq]
  · have hpos64 : ¬ (Int64.ofInt (alias.size : Int) > (0 : I64)) := fun h => hapos (hpos_iff.mp h)
    have hnotboth : ¬ (0 < alias.size ∧ alias.size + 1 < name.size) := by omega
    simp only [hpos64, hnotboth, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, result_bind_ok, result_pure_eq]

/-! ## 5. `has_alias_ref` (`join_elim.odin:24`, fuel-free!) -/

/-- Empty alias or `text.size ≤ alias.size + 1` always yields `.ok false` (unconditionally, even on non-ASCII, zero UB). -/
theorem has_alias_ref_empty_or_short_false (text alias : OdinString)
    (ht : (text.size : Int) ≤ i64MaxInt) (ha : (alias.size : Int) ≤ i64MaxInt)
    (h : alias.size = 0 ∨ text.size ≤ alias.size + 1) :
    has_alias_ref text alias = .ok false := by
  unfold has_alias_ref
  rw [sliceLen_ok alias ha]
  simp only [result_bind_ok]
  rcases h with h0 | hle
  · have hbeq : (Int64.ofInt (alias.size : Int) == (0 : I64)) = true := by simp [h0]
    simp only [hbeq, ↓reduceIte, result_pure_eq, result_bind_ok]
  · by_cases h0 : alias.size = 0
    · have hbeq : (Int64.ofInt (alias.size : Int) == (0 : I64)) = true := by simp [h0]
      simp only [hbeq, ↓reduceIte, result_pure_eq, result_bind_ok]
    · have hbeq : (Int64.ofInt (alias.size : Int) == (0 : I64)) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have := congrArg Int64.toInt heq
        rw [int64_toInt_ofInt_nat ha] at this
        change (alias.size : Int) = 0 at this; omega
      have hge64 : Int64.ofInt (alias.size : Int) ≥ Int64.ofInt (text.size : Int) - (1 : I64) := by
        rw [int64_ge_iff, int64_toInt_ofInt_nat ha, int64_sub_one_nat ht]; omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, sliceLen_ok text ht,
                 hge64, decide_true, result_bind_ok, result_pure_eq]

/-- Universal fix-correctness theorem for former Stage 20 empty-alias bug (`join_elim.odin:18`):
    `has_alias_prefix` now ALWAYS rejects empty aliases (`∀ name, has_alias_prefix name #[] = .ok false`),
    and rejects trailing-dot `"c."`, matching `has_alias_ref`! -/
theorem has_alias_prefix_empty_false :
    (∀ name : OdinString, (name.size : Int) ≤ i64MaxInt → has_alias_prefix name #[] = .ok false) ∧
    has_alias_prefix #[(46 : U8), 105, 100] #[] = .ok false ∧
    has_alias_prefix #[(99 : U8), 46] #[(99 : U8)] = .ok false ∧
    has_alias_ref #[(46 : U8), 105, 100] #[] = .ok false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro name hn
    rw [has_alias_prefix_exact name #[] hn (by decide)]
    unfold hasAliasPrefixSpec; simp
  · rw [has_alias_prefix_exact _ _ (by decide) (by decide)]; rfl
  · rw [has_alias_prefix_exact _ _ (by decide) (by decide)]; rfl
  · exact has_alias_ref_empty_or_short_false _ #[] (by decide) (by decide) (Or.inl rfl)

private def hasAliasRefStep (text alias : OdinString) :
    I64 → Unit → Result (LoopStep Unit OdinBool) :=
  fun (i : I64) (__bst_6 : Unit) => do
    if (← (if ((← sliceGet (text) ((i + (← sliceLen (alias))))) != (46 : U8)) then pure true else (do pure ((!((← odinStringEqualFold ((← sliceSub (text) (i) ((i + (← sliceLen (alias)))))) (alias)))))))) then do
      return LoopStep.cont ()
    if (i == (0 : I64)) then do
      return LoopStep.ret (true)
    let __init_7 : U8 := (← sliceGet (text) ((i - (1 : I64))))
    let mut prev : U8 := __init_7
    let __init_8 : OdinBool := (((((((prev >= (97 : U8)) && (prev <= (122 : U8)))) || (((prev >= (65 : U8)) && (prev <= (90 : U8))))) || (((prev >= (48 : U8)) && (prev <= (57 : U8))))) || (prev == (95 : U8))) || (prev == (46 : U8)))
    let mut is_ident : OdinBool := __init_8
    if (!(is_ident)) then do
      return LoopStep.ret (true)
    return LoopStep.cont ()

private theorem hasAliasRefStep_eq (text alias : OdinString) (i : Nat)
    (ht : (text.size : Int) ≤ i64MaxInt) (ha : (alias.size : Int) ≤ i64MaxInt)
    (htA : isAsciiStr text) (haA : isAsciiStr alias)
    (hlt_text : i + alias.size + 1 < text.size) :
    hasAliasRefStep text alias (Int64.ofInt (i : Int)) () =
      if hasAliasRefAt text alias i then .ok (.ret true) else .ok (.cont ()) := by
  unfold hasAliasRefStep hasAliasRefAt
  have hlt_dot : i + alias.size < text.size := by omega
  simp only [hlt_text, ↓reduceDIte]
  have hadd_toInt : (Int64.ofInt (i : Int) + Int64.ofInt (alias.size : Int)).toInt = ((i + alias.size : Nat) : Int) :=
    int64_add_nat (by omega)
  have hget_dot := sliceGet_ok_toInt text (Int64.ofInt (i : Int) + Int64.ofInt (alias.size : Int))
    (i + alias.size) hadd_toInt hlt_dot
  have hsub := sliceSub_ok_toInt text (Int64.ofInt (i : Int)) (Int64.ofInt (i : Int) + Int64.ofInt (alias.size : Int))
    i (i + alias.size) (int64_toInt_ofInt_nat (by omega)) hadd_toInt (by omega) (by omega)
  rw [sliceLen_ok alias ha, result_bind_ok, hget_dot, result_bind_ok]
  cases hdot : (text[i + alias.size]'hlt_dot == (46 : U8)) with
  | false =>
    have hdot_ne : (text[i + alias.size]'hlt_dot != (46 : U8)) = true := by simp [bne, hdot]
    simp only [hdot_ne, ↓reduceIte, Bool.false_and, Bool.false_eq_true, result_pure_eq, result_bind_ok]
  | true =>
    have hdot_ne : (text[i + alias.size]'hlt_dot != (46 : U8)) = false := by simp [bne, hdot]
    simp only [hdot_ne, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      sliceLen_ok alias ha, hsub, result_bind_ok,
      odinStringEqualFold_extract text alias i htA haA (by omega), result_pure_eq]
    cases hmatch : asciiEqSliceAt text alias i with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, result_pure_eq, result_bind_ok]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0; rfl
      · have hbeq0 : (Int64.ofInt (i : Int) == (0 : I64)) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have := congrArg Int64.toInt heq
          rw [int64_toInt_ofInt_nat (by omega)] at this
          change (i : Int) = 0 at this; omega
        simp only [hbeq0, hi0, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        have h1eq : (1 : Int64) = Int64.ofInt ((1 : Nat) : Int) := rfl
        have hsub1 : (Int64.ofInt (i : Int) - (1 : Int64)).toInt = ((i - 1 : Nat) : Int) := by
          rw [h1eq]; exact int64_sub_nat (by omega) (by omega)
        rw [sliceGet_ok_toInt text (Int64.ofInt (i : Int) - (1 : Int64)) (i - 1) hsub1 (by omega), result_bind_ok]
        change (if (!isAliasBoundaryIdent (text[i - 1]'(by omega))) = true then Result.ok (LoopStep.ret true) else Result.ok (LoopStep.cont ())) = _
        cases isAliasBoundaryIdent (text[i - 1]'(by omega)) <;> simp

private theorem rangeLoopNat_hasAliasRef (text alias : OdinString) (i rem : Nat)
    (ht : (text.size : Int) ≤ i64MaxInt) (ha : (alias.size : Int) ≤ i64MaxInt)
    (htA : isAsciiStr text) (haA : isAsciiStr alias)
    (hsum : i + rem = text.size - alias.size - 1)
    (hgt1 : alias.size + 1 < text.size) :
    rangeLoopNat (i : Int) rem () (hasAliasRefStep text alias) =
    if hasAliasRefFrom text alias i rem then .ok (.ret true) else .ok (.done ()) := by
  induction rem generalizing i with
  | zero => rfl
  | succ rem ih =>
    unfold rangeLoopNat hasAliasRefFrom
    rw [hasAliasRefStep_eq text alias i ht ha htA haA (by omega)]
    cases hasAliasRefAt text alias i with
    | true => simp [result_bind_ok]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
      have hstep_i : ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by omega
      rw [hstep_i]
      exact ih (i + 1) (by omega)

/-- Exact fuel-free specification of `join_elim.has_alias_ref` on all ASCII strings (zero UB). -/
theorem has_alias_ref_exact (text alias : OdinString)
    (ht : (text.size : Int) ≤ i64MaxInt) (ha : (alias.size : Int) ≤ i64MaxInt)
    (htA : isAsciiStr text) (haA : isAsciiStr alias) :
    has_alias_ref text alias = .ok (hasAliasRefSpec text alias) := by
  by_cases hshort : alias.size = 0 ∨ text.size ≤ alias.size + 1
  · rw [has_alias_ref_empty_or_short_false text alias ht ha hshort]
    unfold hasAliasRefSpec
    rcases hshort with h0 | hle
    · simp [h0]
    · simp [hle]
  · have hgt1 : alias.size + 1 < text.size := by omega
    have hrew : has_alias_ref text alias = (do
        if (← (if ((← sliceLen alias) == (0 : I64)) then pure true else (do pure (((← sliceLen alias) >= ((← sliceLen text) - (1 : I64))))))) then do
          return false
        match ← rangeLoop ((0 : I64)) ((((← sliceLen text) - (← sliceLen alias)) - (1 : I64))) () (hasAliasRefStep text alias) with
        | .ret r => return r
        | .done _ => pure ()
        return false) := rfl
    rw [hrew]
    unfold hasAliasRefSpec
    have h0f : (alias.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hlef : decide (text.size ≤ alias.size + 1) = false := decide_eq_false (by omega)
    simp only [h0f, hlef, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [sliceLen_ok alias ha, result_bind_ok]
    have hbeq0 : (Int64.ofInt (alias.size : Int) == (0 : I64)) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have := congrArg Int64.toInt heq
      rw [int64_toInt_ofInt_nat ha] at this
      change (alias.size : Int) = 0 at this; omega
    have hnge64 : ¬ (Int64.ofInt (alias.size : Int) ≥ Int64.ofInt (text.size : Int) - (1 : I64)) := by
      rw [int64_ge_iff, int64_toInt_ofInt_nat ha, int64_sub_one_nat ht]; omega
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, sliceLen_ok text ht, hnge64, decide_false,
               result_bind_ok, result_pure_eq]
    have hlim_toInt : (Int64.ofInt (text.size : Int) - Int64.ofInt (alias.size : Int) - (1 : I64)).toInt =
        ((text.size - alias.size - 1 : Nat) : Int) := by
      have hsub1 : Int64.ofInt (text.size : Int) - Int64.ofInt (alias.size : Int) =
          Int64.ofInt ((text.size - alias.size : Nat) : Int) :=
        Int64.toInt_inj.mp (by rw [int64_sub_nat (by omega) ht, int64_toInt_ofInt_nat (by omega)])
      rw [hsub1, int64_sub_one_nat (by omega)]; omega
    unfold rangeLoop
    have h0i : (0 : I64).toInt = (0 : Int) := rfl
    have hlt0 : (0 : Int) < ((text.size - alias.size - 1 : Nat) : Int) := by omega
    rw [h0i, hlim_toInt]
    simp only [hlt0, ↓reduceIte, Int.sub_zero, Int.toNat_natCast]
    have h0nat : (0 : Int) = ((0 : Nat) : Int) := rfl
    rw [h0nat, rangeLoopNat_hasAliasRef text alias 0 (text.size - alias.size - 1) ht ha htA haA (Nat.zero_add _) hgt1]
    cases hasAliasRefFrom text alias 0 (text.size - alias.size - 1) <;> rfl

private theorem hasAliasRefFrom_true_iff (text alias : OdinString) (i rem : Nat) :
    hasAliasRefFrom text alias i rem = true ↔
      ∃ k, i ≤ k ∧ k < i + rem ∧ hasAliasRefAt text alias k = true := by
  induction rem generalizing i with
  | zero =>
    constructor
    · intro h; nomatch h
    · intro ⟨k, h1, h2, _⟩; omega
  | succ rem ih =>
    unfold hasAliasRefFrom
    cases ha : hasAliasRefAt text alias i with
    | true =>
      simp only [↓reduceIte, true_iff]
      exact ⟨i, Nat.le_refl _, by omega, ha⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1)]
      constructor
      · intro ⟨k, h1, h2, h3⟩; exact ⟨k, by omega, by omega, h3⟩
      · intro ⟨k, h1, h2, h3⟩
        by_cases hki : k = i
        · subst hki; rw [ha] at h3; nomatch h3
        · exact ⟨k, by omega, by omega, h3⟩

/-- Relational characterization of `has_alias_ref`: exists an isolated `alias.` occurrence in `text`. -/
theorem has_alias_ref_iff (text alias : OdinString)
    (ht : (text.size : Int) ≤ i64MaxInt) (ha : (alias.size : Int) ≤ i64MaxInt)
    (htA : isAsciiStr text) (haA : isAsciiStr alias) :
    has_alias_ref text alias = .ok true ↔ hasAliasRefProp text alias := by
  rw [has_alias_ref_exact text alias ht ha htA haA, result_ok_inj]
  unfold hasAliasRefSpec hasAliasRefProp
  by_cases h0 : alias.size = 0
  · simp only [h0, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    constructor
    · intro h; nomatch h
    · intro ⟨hpos, _⟩; omega
  · by_cases hle : text.size ≤ alias.size + 1
    · have h1 : (alias.size == 0 || decide (text.size ≤ alias.size + 1)) = true := by simp [hle]
      simp only [h1, ↓reduceIte]
      constructor
      · intro h; nomatch h
      · intro ⟨_, i, hi⟩
        unfold hasAliasRefAt at hi
        have hnot : ¬ (i + alias.size + 1 < text.size) := by omega
        simp [hnot] at hi
    · have h1 : (alias.size == 0 || decide (text.size ≤ alias.size + 1)) = false := by
        have ha0 : (alias.size == 0) = false := beq_eq_false_iff_ne.mpr h0
        have hl0 : decide (text.size ≤ alias.size + 1) = false := decide_eq_false hle
        simp [ha0, hl0]
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      rw [hasAliasRefFrom_true_iff]
      constructor
      · intro ⟨k, _, _, hk⟩; exact ⟨by omega, k, hk⟩
      · intro ⟨_, k, hk⟩
        have hlt : k + alias.size + 1 < text.size := by
          unfold hasAliasRefAt at hk
          by_cases h : k + alias.size + 1 < text.size
          · exact h
          · simp [h] at hk
        exact ⟨k, Nat.zero_le _, by omega, hk⟩

private theorem asciiEqSliceAtAux_of_extract_eq (text alias : OdinString) (j rem : Nat)
    (hlt : alias.size ≤ text.size) (hrem : j + rem = alias.size)
    (heq : text.extract 0 alias.size = alias) :
    asciiEqSliceAtAux text alias 0 j rem = true := by
  induction rem generalizing j with
  | zero => rfl
  | succ rem ih =>
    unfold asciiEqSliceAtAux
    have h1 : 0 + j < text.size := by omega
    have h2 : j < alias.size := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hbyte : text[0 + j]'h1 = alias[j]'h2 := by
      have h3 : (text.extract 0 alias.size)[j]'(by simp [Array.size_extract]; omega) = alias[j]'h2 := by
        congr 1
      rw [Array.getElem_extract] at h3
      exact h3
    have hne : (asciiLowerByte (text[0 + j]'h1) != asciiLowerByte (alias[j]'h2)) = false := by
      rw [hbyte]; exact bne_self_eq_false _
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (j + 1) (by omega)

/-- Unconditional implication (NO `0 < alias.size` precondition needed anymore!):
    `has_alias_prefix text alias = .ok true` ALWAYS implies `has_alias_ref text alias = .ok true` on ASCII inputs. -/
theorem has_alias_prefix_implies_ref (text alias : OdinString)
    (ht : (text.size : Int) ≤ i64MaxInt) (ha : (alias.size : Int) ≤ i64MaxInt)
    (htA : isAsciiStr text) (haA : isAsciiStr alias)
    (hp : has_alias_prefix text alias = .ok true) :
    has_alias_ref text alias = .ok true := by
  rw [has_alias_prefix_exact text alias ht ha, result_ok_inj] at hp
  rw [has_alias_ref_iff text alias ht ha htA haA]
  unfold hasAliasPrefixSpec hasPrefixSpec at hp
  by_cases hboth : 0 < alias.size ∧ alias.size + 1 < text.size
  · simp only [hboth, ↓reduceDIte] at hp
    have hge : text.size ≥ alias.size := by omega
    simp only [hge, ↓reduceIte] at hp
    obtain ⟨hdot, hpref⟩ := Bool.and_eq_true_iff.mp hp
    refine ⟨hboth.1, 0, ?_⟩
    unfold hasAliasRefAt asciiEqSliceAt
    have hlt0 : 0 + alias.size + 1 < text.size := by omega
    simp only [hlt0, ↓reduceDIte]
    have hdot0 : (text[0 + alias.size]'(by omega) == (46 : U8)) = true := by simpa using hdot
    have hmatch0 := asciiEqSliceAtAux_of_extract_eq text alias 0 alias.size (by omega) (by omega) (beq_iff_eq.mp hpref)
    simp only [hdot0, hmatch0, Bool.and_self, ↓reduceIte]
  · simp [hboth] at hp

/-- Positive and negative boundary-isolation tests for `has_alias_ref`:
matches at start (`"c.id DESC"`), after non-ident (`"SUM(c.amount)"`), and wildcard (`"c.*"`),
rejects ident-prefixed (`"xc.id"`) and schema-prefixed (`"s.c.id"`). -/
theorem has_alias_ref_boundary_isolation :
    let c : OdinString := #[(99 : U8)] -- "c"
    has_alias_ref #[(99 : U8), 46, 105, 100, 32, 68, 69, 83, 67] c = .ok true ∧          -- "c.id DESC"
    has_alias_ref #[(83 : U8), 85, 77, 40, 99, 46, 97, 41] c = .ok true ∧                -- "SUM(c.a)"
    has_alias_ref #[(99 : U8), 46, 42] c = .ok true ∧                                    -- "c.*"
    has_alias_ref #[(120 : U8), 99, 46, 105, 100] c = .ok false ∧                        -- "xc.id"
    has_alias_ref #[(115 : U8), 46, 99, 46, 105, 100] c = .ok false := by                -- "s.c.id"
  intro c
  have hcA : isAsciiStr c := isAscii_const (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [has_alias_ref_exact _ c (by decide) (by decide) (isAscii_const (by decide)) hcA]; rfl
  · rw [has_alias_ref_exact _ c (by decide) (by decide) (isAscii_const (by decide)) hcA]; rfl
  · rw [has_alias_ref_exact _ c (by decide) (by decide) (isAscii_const (by decide)) hcA]; rfl
  · rw [has_alias_ref_exact _ c (by decide) (by decide) (isAscii_const (by decide)) hcA]; rfl
  · rw [has_alias_ref_exact _ c (by decide) (by decide) (isAscii_const (by decide)) hcA]; rfl

/-- Fix-correctness theorem for former Stage 20 `has_alias_ref` case-sensitivity and trailing-dot bugs:
1. Case-insensitive matching: `"C.id"` now matches alias `"c"` (`has_alias_ref = true`, preventing
   unsound SQL join elimination!).
2. Trailing-dot empty column: `"c."` is now rejected (`has_alias_ref = false`). -/
theorem has_alias_ref_case_and_trailing_dot_fix :
    let c : OdinString := #[(99 : U8)] -- "c"
    has_alias_ref #[(67 : U8), 46, 105, 100] c = .ok true ∧           -- "C.id" vs "c" (FIXED!)
    has_alias_ref #[(99 : U8), 46] c = .ok false := by                -- "c." vs "c" (FIXED!)
  intro c
  have hcA : isAsciiStr c := isAscii_const (by decide)
  refine ⟨?_, ?_⟩
  · rw [has_alias_ref_exact _ c (by decide) (by decide) (isAscii_const (by decide)) hcA]; rfl
  · rw [has_alias_ref_exact _ c (by decide) (by decide) (isAscii_const (by decide)) hcA]; rfl

/-! ## 6. `count_cols` (`join_elim.odin:38`, fuel-free!) -/

private theorem sliceLoopAux_countCols (cols : OdinSlice OdinString) (alias : OdinString)
    (idx acc : Nat)
    (hcols : (cols.size : Int) ≤ i64MaxInt)
    (ha : (alias.size : Int) ≤ i64MaxInt)
    (haA : isAsciiStr alias)
    (hall : ∀ j (hj : j < cols.size), ((cols[j]'hj).size : Int) ≤ i64MaxInt ∧ isAsciiStr (cols[j]'hj))
    (hacc : ((acc + (cols.size - idx) : Nat) : Int) ≤ i64MaxInt) :
    sliceLoopAux (ρ := I64) cols idx (Int64.ofInt (acc : Int))
      (fun (c : OdinString) (_ : I64) (bst : I64) =>
        has_alias_ref c alias >>= fun b =>
        if b = true then Result.ok (LoopStep.cont (bst + (1 : I64)))
        else Result.ok (LoopStep.cont bst)) =
    .ok (.done (Int64.ofInt (((acc + ((cols.toList.drop idx).filter (fun c => hasAliasRefSpec c alias)).length : Nat) : Int)))) := by
  unfold sliceLoopAux
  split
  · rename_i hlt
    have ⟨ht, htA⟩ := hall idx hlt
    rw [has_alias_ref_exact (cols[idx]'hlt) alias ht ha htA haA]
    simp only [result_bind_ok]
    have hdrop : cols.toList.drop idx = cols[idx] :: cols.toList.drop (idx + 1) := by
      have hlen : idx < cols.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlen]; simp
    rw [hdrop, List.filter_cons]
    cases hasAliasRefSpec (cols[idx]'hlt) alias with
    | true =>
      simp only [↓reduceIte, result_bind_ok, List.length_cons]
      have h1eq : (1 : Int64) = Int64.ofInt ((1 : Nat) : Int) := rfl
      have hstep : Int64.ofInt (acc : Int) + (1 : Int64) = Int64.ofInt ((acc + 1 : Nat) : Int) := by
        rw [h1eq]; exact int64_add_nat_eq (by omega)
      rw [hstep]
      have ih := sliceLoopAux_countCols cols alias (idx + 1) (acc + 1) hcols ha haA hall (by omega)
      rw [ih]
      have hnat : acc + 1 + (List.filter (fun c => hasAliasRefSpec c alias) (cols.toList.drop (idx + 1))).length =
                  acc + ((List.filter (fun c => hasAliasRefSpec c alias) (cols.toList.drop (idx + 1))).length + 1) := by omega
      rw [hnat]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
      exact sliceLoopAux_countCols cols alias (idx + 1) acc hcols ha haA hall (by omega)
  · rename_i hge
    have hdrop : cols.toList.drop idx = [] := by
      rw [List.drop_eq_nil_iff]
      simpa using (Nat.le_of_not_lt hge)
    simp [hdrop]
termination_by cols.size - idx

/-- Exact fuel-free specification of `join_elim.count_cols` on all bounded ASCII column slices (zero UB). -/
theorem count_cols_exact (cols : OdinSlice OdinString) (alias : OdinString)
    (hcols : (cols.size : Int) ≤ i64MaxInt)
    (ha : (alias.size : Int) ≤ i64MaxInt)
    (haA : isAsciiStr alias)
    (hall : ∀ j (hj : j < cols.size), ((cols[j]'hj).size : Int) ≤ i64MaxInt ∧ isAsciiStr (cols[j]'hj)) :
    count_cols cols alias = .ok (Int64.ofInt (countColsNat cols alias : Int)) := by
  unfold count_cols countColsNat sliceLoop
  have hgt : ¬ ((cols.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]
  have h0eq : (0 : Int64) = Int64.ofInt ((0 : Nat) : Int) := rfl
  have hloop := sliceLoopAux_countCols cols alias 0 0 hcols ha haA hall (by omega)
  simp only [Nat.zero_add, List.drop_zero] at hloop
  change (sliceLoopAux (ρ := I64) cols 0 (0 : I64)
      (fun (c : OdinString) (_ : I64) (bst : I64) =>
        has_alias_ref c alias >>= fun b =>
        if b = true then Result.ok (LoopStep.cont (bst + (1 : I64)))
        else Result.ok (LoopStep.cont bst)) >>= fun res =>
    match res with
    | .ret r => Result.ok r
    | .done n => Result.ok n) = .ok (Int64.ofInt ((List.filter (fun c => hasAliasRefSpec c alias) cols.toList).length : Int))
  rw [h0eq, hloop]
  rfl

/-- `count_cols` is bounded in `[0, cols.size]` and returns `0` for an empty alias. -/
theorem count_cols_bounds_and_empty (cols : OdinSlice OdinString) (alias : OdinString)
    (hcols : (cols.size : Int) ≤ i64MaxInt)
    (ha : (alias.size : Int) ≤ i64MaxInt)
    (haA : isAsciiStr alias)
    (hall : ∀ j (hj : j < cols.size), ((cols[j]'hj).size : Int) ≤ i64MaxInt ∧ isAsciiStr (cols[j]'hj)) :
    (∃ n, count_cols cols alias = .ok n ∧ 0 ≤ n.toInt ∧ n.toInt ≤ (cols.size : Int)) ∧
    count_cols cols #[] = .ok (0 : I64) := by
  constructor
  · refine ⟨Int64.ofInt (countColsNat cols alias : Int), count_cols_exact cols alias hcols ha haA hall, ?_, ?_⟩
    · have hle : countColsNat cols alias ≤ cols.size := by
        unfold countColsNat
        calc (cols.toList.filter _).length ≤ cols.toList.length := List.length_filter_le _ _
        _ = cols.size := Array.length_toList
      rw [int64_toInt_ofInt_nat (by omega)]; omega
    · have hle : countColsNat cols alias ≤ cols.size := by
        unfold countColsNat
        calc (cols.toList.filter _).length ≤ cols.toList.length := List.length_filter_le _ _
        _ = cols.size := Array.length_toList
      rw [int64_toInt_ofInt_nat (by omega)]; omega
  · have h0 : ((#[] : OdinString).size : Int) ≤ i64MaxInt := by decide
    have h0A : isAsciiStr #[] := isAscii_const (by decide)
    rw [count_cols_exact cols #[] hcols h0 h0A hall]
    have hzero : countColsNat cols #[] = 0 := by
      unfold countColsNat
      have hfilt : cols.toList.filter (fun c => hasAliasRefSpec c #[]) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c _
        unfold hasAliasRefSpec
        simp
      rw [hfilt]; rfl
    rw [hzero]; rfl

/-- `count_cols` is additive across slice concatenation (`a ++ b`). -/
theorem count_cols_append_additive (a b : OdinSlice OdinString) (alias : OdinString)
    (hab : ((a ++ b).size : Int) ≤ i64MaxInt)
    (ha : (alias.size : Int) ≤ i64MaxInt)
    (haA : isAsciiStr alias)
    (halla : ∀ j (hj : j < a.size), ((a[j]'hj).size : Int) ≤ i64MaxInt ∧ isAsciiStr (a[j]'hj))
    (hallb : ∀ j (hj : j < b.size), ((b[j]'hj).size : Int) ≤ i64MaxInt ∧ isAsciiStr (b[j]'hj)) :
    count_cols (a ++ b) alias =
      .ok (Int64.ofInt ((countColsNat a alias + countColsNat b alias : Nat) : Int)) := by
  have hallab : ∀ j (hj : j < (a ++ b).size), (((a ++ b)[j]'hj).size : Int) ≤ i64MaxInt ∧ isAsciiStr ((a ++ b)[j]'hj) := by
    intro j hj
    by_cases hlt : j < a.size
    · rw [Array.getElem_append_left hlt]; exact halla j hlt
    · rw [Array.getElem_append_right (by omega)]
      simp only [Array.size_append] at hj
      exact hallb (j - a.size) (by omega)
  rw [count_cols_exact (a ++ b) alias hab ha haA hallab]
  unfold countColsNat
  rw [Array.toList_append, List.filter_append, List.length_append]

/-! ## 7. `name_prefix` (`join_elim.odin:97`) -/

/-- Exact specification of `join_elim.name_prefix` on all bounded strings (zero UB). -/
theorem name_prefix_exact (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    name_prefix name = .ok (namePrefixSpec name) := by
  unfold name_prefix namePrefixSpec
  rw [odinStringIndex_eq name #[(46 : U8)] hmax]
  simp only [result_bind_ok]
  cases hidx : firstSubIndex name #[(46 : U8)] with
  | none =>
    have hnge : ¬ ((-1 : Int64) ≥ (0 : Int64)) := by decide
    simp only [hnge, ↓reduceIte, result_pure_eq]
  | some idx =>
    have ⟨hbound, _⟩ := firstSubIndex_bounds name #[(46 : U8)] idx hidx
    have h1sz : (#[(46 : U8)] : OdinString).size = 1 := rfl
    have hge : Int64.ofNat idx ≥ (0 : Int64) := by
      rw [int64_ge_iff, int64_toInt_ofNat_lt (by omega)]; change (0 : Int) ≤ (idx : Int); omega
    simp only [hge, ↓reduceIte]
    have hsub := sliceSub_ok_toInt name (0 : Int64) (Int64.ofNat idx) 0 idx
      rfl (int64_toInt_ofNat_lt (by omega)) (Nat.zero_le _) (by omega)
    rw [hsub]

private theorem firstSubIndexAux_first_dot_no_dot (s : OdinString) (i rem idx : Nat)
    (h : firstSubIndexAux s #[(46 : U8)] i rem = some idx) :
    ∀ k (hk : k < s.size), i ≤ k → k < idx → s[k]'hk ≠ (46 : U8) := by
  induction rem generalizing i with
  | zero => simp [firstSubIndexAux] at h
  | succ rem ih =>
    unfold firstSubIndexAux at h
    split at h
    · rename_i hle
      cases hm : odinStringMatchAt s #[(46 : U8)] i (#[(46 : U8)] : OdinString).size with
      | true =>
        simp only [hm, ↓reduceIte] at h
        have heq : i = idx := Option.some.inj h
        subst heq
        intro k _ h1 h2; omega
      | false =>
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        intro k hk h1 h2
        by_cases hki : k = i
        · subst hki
          intro hdot
          change odinStringMatchAt s #[(46 : U8)] k 1 = false at hm
          unfold odinStringMatchAt at hm
          have h1 : k + 0 < s.size := by omega
          have h2 : 0 < (#[(46 : U8)] : OdinString).size := by decide
          simp only [h1, h2, ↓reduceDIte] at hm
          have hdot' : (s[k + 0]'h1 == (#[(46 : U8)] : OdinString)[0]'h2) = true := by
            simp only [Nat.add_zero]
            exact beq_iff_eq.mpr hdot
          simp only [hdot', ↓reduceIte, odinStringMatchAt] at hm
          exact Bool.noConfusion hm
        · exact ih (i + 1) h k hk (by omega) h2
    · nomatch h

private theorem firstSubIndex_dot_no_dot_before (name : OdinString) (idx : Nat)
    (hidx : firstSubIndex name #[(46 : U8)] = some idx) :
    ∀ k (hk : k < name.size), 0 ≤ k → k < idx → name[k]'hk ≠ (46 : U8) := by
  have ⟨hbound, _⟩ := firstSubIndex_bounds name #[(46 : U8)] idx hidx
  have h1sz : (#[(46 : U8)] : OdinString).size = 1 := rfl
  unfold firstSubIndex at hidx
  have h0f : ((#[(46 : U8)] : OdinString).size == 0) = false := rfl
  have hngt : ¬ ((#[(46 : U8)] : OdinString).size > name.size) := by omega
  simp only [h0f, Bool.false_eq_true, hngt, ↓reduceIte] at hidx
  exact firstSubIndexAux_first_dot_no_dot name 0 (name.size - (#[(46 : U8)] : OdinString).size + 1) idx hidx

/-- The prefix returned by `name_prefix` never contains a `'.'` byte, and applying `name_prefix`
a second time always returns `""`. -/
theorem name_prefix_no_dot_and_nilpotent (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    ∃ p, name_prefix name = .ok p ∧ hasNoByte p (46 : U8) ∧ name_prefix p = .ok #[] := by
  refine ⟨namePrefixSpec name, name_prefix_exact name hmax, ?_, ?_⟩
  · unfold namePrefixSpec
    cases hidx : firstSubIndex name #[(46 : U8)] with
    | none => intro k hk; simp at hk
    | some idx =>
      have ⟨hbound, _⟩ := firstSubIndex_bounds name #[(46 : U8)] idx hidx
      have h1sz : (#[(46 : U8)] : OdinString).size = 1 := rfl
      have hnodot := firstSubIndex_dot_no_dot_before name idx hidx
      intro k hk
      simp only [Array.size_extract] at hk
      rw [Array.getElem_extract]
      exact hnodot (0 + k) (by omega) (Nat.zero_le _) (by omega)
  · have hsz_le : (namePrefixSpec name).size ≤ name.size := by
      unfold namePrefixSpec
      cases firstSubIndex name #[(46 : U8)] with
      | none => simp
      | some idx => simp only [Array.size_extract]; omega
    rw [name_prefix_exact (namePrefixSpec name) (by omega), result_ok_inj]
    unfold namePrefixSpec
    cases hidx : firstSubIndex name #[(46 : U8)] with
    | none => rfl
    | some idx =>
      have ⟨hbound, _⟩ := firstSubIndex_bounds name #[(46 : U8)] idx hidx
      have h1sz : (#[(46 : U8)] : OdinString).size = 1 := rfl
      have hnodot := firstSubIndex_dot_no_dot_before name idx hidx
      cases h2 : firstSubIndex (name.extract 0 idx) #[(46 : U8)] with
      | none => rfl
      | some j =>
        have ⟨hj_bound, hj_match⟩ := firstSubIndex_bounds (name.extract 0 idx) #[(46 : U8)] j h2
        have hbytes := odinStringMatchAt_eq (name.extract 0 idx) #[(46 : U8)] j 1 (by omega) (by omega) hj_match 0 (by omega)
        simp only [Array.size_extract] at hj_bound
        rw [Array.getElem_extract] at hbytes
        exact absurd hbytes (hnodot (0 + (j + 0)) (by omega) (Nat.zero_le _) (by omega))

/-- Golden vectors & multi-dot witness: `name_prefix` splits on the FIRST `'.'` (`"db.tbl.col"` → `"db"`),
and `count_cols` now counts uppercase `"C.id"` against alias `"c"` as `1` (case-sensitivity fixed!). -/
theorem join_elim_golden_vectors :
    scan_parts #[(111 : U8), 114, 100, 101, 114, 115, 32, 65, 83, 32, 111] =
      .ok (#[(111 : U8), 114, 100, 101, 114, 115], #[(111 : U8)]) ∧                     -- "orders AS o" -> ("orders", "o")
    scan_parts #[(111 : U8), 114, 100, 101, 114, 115] =
      .ok (#[(111 : U8), 114, 100, 101, 114, 115], #[(111 : U8), 114, 100, 101, 114, 115]) ∧ -- "orders" -> ("orders", "orders")
    name_prefix #[(100 : U8), 98, 46, 116, 46, 99] = .ok #[(100 : U8), 98] ∧            -- "db.t.c" -> "db"
    name_prefix #[(105 : U8), 100] = .ok #[] ∧                                          -- "id" -> ""
    count_cols #[#[(99 : U8), 46, 105, 100], #[(120 : U8), 46, 105, 100], #[(83 : U8), 40, 99, 46, 97, 41]] #[(99 : U8)] =
      .ok (2 : I64) ∧                                                                   -- ["c.id", "x.id", "S(c.a)"] -> 2
    count_cols #[#[(67 : U8), 46, 105, 100]] #[(99 : U8)] = .ok (1 : I64) := by         -- ["C.id"] vs "c" -> 1 (FIXED!)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scan_parts_exact _ (by decide)]; rfl
  · rw [scan_parts_exact _ (by decide)]; rfl
  · rw [name_prefix_exact _ (by decide)]; rfl
  · rw [name_prefix_exact _ (by decide)]; rfl
  · have hcols1 : ∀ j (hj : j < (#[#[(99 : U8), 46, 105, 100], #[(120 : U8), 46, 105, 100], #[(83 : U8), 40, 99, 46, 97, 41]] : OdinSlice OdinString).size),
        ((#[#[(99 : U8), 46, 105, 100], #[(120 : U8), 46, 105, 100], #[(83 : U8), 40, 99, 46, 97, 41]][j]'hj).size : Int) ≤ i64MaxInt ∧
        isAsciiStr (#[#[(99 : U8), 46, 105, 100], #[(120 : U8), 46, 105, 100], #[(83 : U8), 40, 99, 46, 97, 41]][j]'hj) := by
      intro j hj
      match j with
      | 0 => exact ⟨by decide +revert, isAscii_const (by decide +revert)⟩
      | 1 => exact ⟨by decide +revert, isAscii_const (by decide +revert)⟩
      | 2 => exact ⟨by decide +revert, isAscii_const (by decide +revert)⟩
      | _ + 3 => have : 3 = (#[#[(99 : U8), 46, 105, 100], #[(120 : U8), 46, 105, 100], #[(83 : U8), 40, 99, 46, 97, 41]] : OdinSlice OdinString).size := rfl; omega
    rw [count_cols_exact _ _ (by decide) (by decide) (isAscii_const (by decide)) hcols1]
    rfl
  · have hcols2 : ∀ j (hj : j < (#[#[(67 : U8), 46, 105, 100]] : OdinSlice OdinString).size),
        ((#[#[(67 : U8), 46, 105, 100]][j]'hj).size : Int) ≤ i64MaxInt ∧
        isAsciiStr (#[#[(67 : U8), 46, 105, 100]][j]'hj) := by
      intro j hj
      match j with
      | 0 => exact ⟨by decide +revert, isAscii_const (by decide +revert)⟩
      | _ + 1 => have : 1 = (#[#[(67 : U8), 46, 105, 100]] : OdinSlice OdinString).size := rfl; omega
    rw [count_cols_exact _ _ (by decide) (by decide) (isAscii_const (by decide)) hcols2]
    rfl

end TinyQueryVerified.Stage20JoinElimProof
