import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage28AlgebraOptCaptured
import TinyQueryVerified.Stage28AlgebraOptSpec

namespace TinyQueryVerified.Stage28AlgebraOptProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage28AlgebraOptCaptured
open TinyQueryVerified.Stage28AlgebraOptSpec

/-! ## Shared `Int64` / `sliceLen` / `sliceSub` / `OdinString` helpers -/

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

private theorem int64_sub_nat {a b : Nat} (hle : b ≤ a) (hmax : (a : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) - Int64.ofInt (b : Int)).toInt = ((a - b : Nat) : Int) := by
  rw [Int64.toInt_sub, int64_toInt_ofInt_nat hmax, int64_toInt_ofInt_nat (by omega)]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem int64_add_nat {a b : Nat} (hmax : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) + Int64.ofInt (b : Int)).toInt = ((a + b : Nat) : Int) := by
  rw [Int64.toInt_add, int64_toInt_ofInt_nat (by omega), int64_toInt_ofInt_nat (by omega)]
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

/-! ## 1. `is_safe_const_val` (`algebra_opt.odin:12-18`) -/

/-- Unconditional UB-freedom, frame preservation, and exact classification of `is_safe_const_val`. -/
theorem is_safe_const_val_exact (e : Option Expr) :
    is_safe_const_val e = .ok (isSafeConstValSpec e, e) := by
  unfold is_safe_const_val isSafeConstValSpec
  cases e with
  | none => rfl
  | some ex =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut, result_bind_ok]
    cases ex.kind <;> rfl

/-- Exhaustive variant characterization: `is_safe_const_val` accepts ONLY `CONST_INT`,
    `CONST_FLOAT`, `CONST_BOOL`, rejecting `nil`, `CONST_STR` (collation safety), `NULL`,
    `CONST_PARAM`, and `COLUMN`. -/
theorem is_safe_const_val_classification (ex : Expr) :
    is_safe_const_val none = .ok (false, none) ∧
    (isSafeConstValSpec (some ex) = true ↔
      ex.kind = .CONST_INT ∨ ex.kind = .CONST_FLOAT ∨ ex.kind = .CONST_BOOL) ∧
    is_safe_const_val (some { ex with kind := .CONST_STR }) = .ok (false, some { ex with kind := .CONST_STR }) ∧
    is_safe_const_val (some { ex with kind := .NULL }) = .ok (false, some { ex with kind := .NULL }) ∧
    is_safe_const_val (some { ex with kind := .CONST_PARAM }) = .ok (false, some { ex with kind := .CONST_PARAM }) ∧
    is_safe_const_val (some { ex with kind := .COLUMN }) = .ok (false, some { ex with kind := .COLUMN }) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold isSafeConstValSpec
    cases h : ex.kind <;> simp [h]
  · rw [is_safe_const_val_exact]; rfl
  · rw [is_safe_const_val_exact]; rfl
  · rw [is_safe_const_val_exact]; rfl
  · rw [is_safe_const_val_exact]; rfl

/-! ## 2. `strings_has_suffix` (`#no_bounds_check` at `core/strings/strings.odin:616`) -/

/-- Exact specification of `core:strings.has_suffix` (certifying `#no_bounds_check` UB-free). -/
theorem strings_has_suffix_exact (s suffix : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) (hsuf : (suffix.size : Int) ≤ i64MaxInt) :
    strings_has_suffix s suffix = .ok (hasSuffixSpec s suffix) := by
  unfold strings_has_suffix hasSuffixSpec
  rw [sliceLen_ok s hs, sliceLen_ok suffix hsuf]
  simp only [result_bind_ok]
  have hge_iff : (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) ↔ suffix.size ≤ s.size := by
    rw [int64_ge_iff, int64_toInt_ofInt_nat hs, int64_toInt_ofInt_nat hsuf]
    omega
  by_cases hle : suffix.size ≤ s.size
  · have hge : Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int) := hge_iff.mpr hle
    have hge_nat : s.size ≥ suffix.size := hle
    simp only [hge, hge_nat, ↓reduceIte]
    have hsub := sliceSub_ok_toInt s
      (Int64.ofInt (s.size : Int) - Int64.ofInt (suffix.size : Int))
      (Int64.ofInt (s.size : Int))
      (s.size - suffix.size) s.size
      (int64_sub_nat hle hs) (int64_toInt_ofInt_nat hs)
      (Nat.sub_le _ _) (Nat.le_refl _)
    rw [hsub]
    rfl
  · have hnge : ¬ (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) := by
      intro h; exact hle (hge_iff.mp h)
    have hnge_nat : ¬ (s.size ≥ suffix.size) := hle
    simp only [hnge, hnge_nat, ↓reduceIte, result_pure_eq]

/-! ## 3. `last_segment` & `col_matches_name` (`algebra_opt.odin:109-113`) -/

private theorem odinStringLastIndexByteAux_eq (s : OdinString) (c : U8) (n : Nat) :
    odinStringLastIndexByteAux s c n =
      match lastByteIndexAux s c n with
      | some i => Int64.ofNat i
      | none => (-1 : Int64) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold odinStringLastIndexByteAux lastByteIndexAux
    split
    · split
      · rfl
      · exact ih
    · exact ih

private theorem lastByteIndexAux_lt (s : OdinString) (c : U8) (n i : Nat)
    (h : lastByteIndexAux s c n = some i) :
    i < n ∧ ∃ hlt : i < s.size, s[i]'hlt = c := by
  induction n with
  | zero => simp [lastByteIndexAux] at h
  | succ n ih =>
    unfold lastByteIndexAux at h
    split at h
    · rename_i hlt
      split at h
      · rename_i heq
        injection h with hEq
        subst hEq
        exact ⟨Nat.lt_succ_self _, hlt, beq_iff_eq.mp heq⟩
      · have ⟨h1, h2⟩ := ih h
        exact ⟨Nat.lt_trans h1 (Nat.lt_succ_self _), h2⟩
    · have ⟨h1, h2⟩ := ih h
      exact ⟨Nat.lt_trans h1 (Nat.lt_succ_self _), h2⟩

private theorem lastByteIndexAux_none_iff (s : OdinString) (c : U8) (n : Nat) (hn : n ≤ s.size) :
    lastByteIndexAux s c n = none ↔ ∀ j (hj : j < n), s[j]'(Nat.lt_of_lt_of_le hj hn) ≠ c := by
  induction n with
  | zero =>
    constructor
    · intro _ j hj; omega
    · intro _; rfl
  | succ n ih =>
    unfold lastByteIndexAux
    have hlt : n < s.size := by omega
    simp only [hlt, ↓reduceDIte]
    constructor
    · intro h j hj
      by_cases heq : s[n]'hlt == c
      · simp only [heq] at h; cases h
      · simp only [heq] at h
        by_cases hjn : j = n
        · subst hjn; exact beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heq)
        · exact (ih (by omega)).mp h j (by omega)
    · intro hall
      have hne : (s[n]'hlt == c) = false :=
        beq_eq_false_iff_ne.mpr (hall n (Nat.lt_succ_self _))
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact (ih (by omega)).mpr (fun j hj => hall j (Nat.lt_trans hj (Nat.lt_succ_self _)))

private theorem lastByteIndex_append_sep (pfx col : OdinString) (c : U8) (hno : hasNoByte col c) :
    lastByteIndex (pfx ++ #[c] ++ col) c = some pfx.size := by
  unfold lastByteIndex
  have haux : ∀ k, k ≤ col.size →
      lastByteIndexAux (pfx ++ #[c] ++ col) c (pfx.size + 1 + k) = some pfx.size := by
    intro k hk
    induction k with
    | zero =>
      unfold lastByteIndexAux
      have hsz : (pfx ++ #[c] ++ col).size = pfx.size + 1 + col.size := by simp [Array.size_append]
      have hlt : pfx.size < (pfx ++ #[c] ++ col).size := by omega
      simp only [hlt, ↓reduceDIte]
      have hget : (pfx ++ #[c] ++ col)[pfx.size]'hlt = c := by
        have h1 : pfx.size < (pfx ++ #[c]).size := by simp
        rw [Array.getElem_append_left h1, Array.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self]; rfl
      simp only [hget, beq_self_eq_true, ↓reduceIte]
    | succ k ih =>
      rw [show pfx.size + 1 + (k + 1) = (pfx.size + 1 + k) + 1 by omega]
      unfold lastByteIndexAux
      have hsz : (pfx ++ #[c] ++ col).size = pfx.size + 1 + col.size := by simp [Array.size_append]
      have hlt : pfx.size + 1 + k < (pfx ++ #[c] ++ col).size := by omega
      simp only [hlt, ↓reduceDIte]
      have hget : (pfx ++ #[c] ++ col)[pfx.size + 1 + k]'hlt = col[k]'(by omega) := by
        have h1 : (pfx ++ #[c]).size ≤ pfx.size + 1 + k := by simp
        rw [Array.getElem_append_right h1]
        have hpc : (pfx ++ #[c]).size = pfx.size + 1 := by simp
        congr 1; omega
      have hne : ((pfx ++ #[c] ++ col)[pfx.size + 1 + k]'hlt == c) = false := by
        rw [hget]; exact beq_eq_false_iff_ne.mpr (hno k (by omega))
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)
  have hsz : (pfx ++ #[c] ++ col).size = pfx.size + 1 + col.size := by simp
  rw [hsz]
  exact haux col.size (Nat.le_refl _)

private theorem extract_append_sep (pfx col : OdinString) (c : U8) :
    (pfx ++ #[c] ++ col).extract (pfx.size + 1) (pfx ++ #[c] ++ col).size = col := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
    omega
  · intro i h1 h2
    rw [Array.getElem_extract]
    have hge : (pfx ++ #[c]).size ≤ pfx.size + 1 + i := by simp
    rw [Array.getElem_append_right hge]
    congr 1; simp

private theorem array_contains_iff_exists (s : OdinString) (c : U8) :
    s.contains c = true ↔ ∃ i, ∃ hi : i < s.size, s[i]'hi = c := by
  rw [Array.contains_iff_mem, Array.mem_iff_getElem]

private theorem array_contains_false_iff_hasNoByte (s : OdinString) (c : U8) :
    s.contains c = false ↔ hasNoByte s c := by
  constructor
  · intro hf i hi heq
    have ht : s.contains c = true := (array_contains_iff_exists s c).mpr ⟨i, hi, heq⟩
    rw [hf] at ht; cases ht
  · intro hno
    cases hc : s.contains c with
    | false => rfl
    | true =>
      obtain ⟨i, hi, heq⟩ := (array_contains_iff_exists s c).mp hc
      exact False.elim (hno i hi heq)

/-- Exact specification of `shape.last_segment` on all bounded strings. -/
theorem last_segment_exact (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    last_segment name = .ok (lastSegmentSpec name) := by
  unfold last_segment lastSegmentSpec odinStringLastIndexByte
  have hgt : ¬ ((name.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte, result_bind_ok]
  rw [odinStringLastIndexByteAux_eq]
  unfold lastByteIndex
  cases hlast : lastByteIndexAux name (46 : U8) name.size with
  | none =>
    have hneg : ¬ ((-1 : Int64) ≥ (0 : Int64)) := by decide
    simp only [hneg, ↓reduceIte, result_pure_eq]
  | some i =>
    have ⟨hlt, _⟩ := lastByteIndexAux_lt name (46 : U8) name.size i hlast
    have hi_max : (i : Int) ≤ i64MaxInt := by omega
    have hge : Int64.ofNat i ≥ (0 : Int64) := by
      rw [int64_ge_iff, int64_toInt_ofNat_lt hi_max]
      change (0 : Int) ≤ (i : Int); omega
    simp only [hge, ↓reduceIte, sliceLen_ok name hmax, result_bind_ok]
    have hadd : (Int64.ofNat i + (1 : Int64)).toInt = ((i + 1 : Nat) : Int) := by
      rw [int64_ofNat_eq_ofInt]
      exact int64_add_nat (a := i) (b := 1) (by omega)
    rw [sliceSub_ok_toInt name (Int64.ofNat i + (1 : Int64)) (Int64.ofInt (name.size : Int))
      (i + 1) name.size hadd (int64_toInt_ofInt_nat hmax) (by omega) (by omega)]

/-- Exact specification of `algebra_opt.col_matches_name` on all bounded strings (zero UB). -/
theorem col_matches_name_exact (specCol target : OdinString)
    (h1 : (specCol.size : Int) ≤ i64MaxInt) (h2 : (target.size : Int) ≤ i64MaxInt) :
    col_matches_name specCol target = .ok (colMatchesNameSpec specCol target) := by
  unfold col_matches_name colMatchesNameSpec
  cases heq : (specCol == target) with
  | true =>
    simp only [↓reduceIte, result_pure_eq]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [last_segment_exact specCol h1, last_segment_exact target h2]
    rfl

/-- Algebraic properties & cross-table isolation of `col_matches_name`:
    reflexive, symmetric, qualified matches bare column, AND unlike `prune.name_matches`,
    two distinct qualified names `t1.c` and `t2.c` (`t1 ≠ t2`) are strictly isolated (`false`). -/
theorem col_matches_name_algebra_and_isolation (a b t1 t2 col : OdinString)
    (ha : (a.size : Int) ≤ i64MaxInt) (hb : (b.size : Int) ≤ i64MaxInt)
    (hno : hasNoByte col (46 : U8))
    (h1 : ((t1.size + 1 + col.size : Nat) : Int) ≤ i64MaxInt)
    (h2 : ((t2.size + 1 + col.size : Nat) : Int) ≤ i64MaxInt) :
    col_matches_name a a = .ok true ∧
    col_matches_name a b = col_matches_name b a ∧
    col_matches_name (t1 ++ #[(46 : U8)] ++ col) col = .ok true ∧
    (t1 ≠ t2 →
      col_matches_name (t1 ++ #[(46 : U8)] ++ col) (t2 ++ #[(46 : U8)] ++ col) = .ok false) := by
  have hs1 : ((t1 ++ #[(46 : U8)] ++ col).size : Int) ≤ i64MaxInt := by
    simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
    omega
  have hs2 : ((t2 ++ #[(46 : U8)] ++ col).size : Int) ≤ i64MaxInt := by
    simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
    omega
  have hcsz : (col.size : Int) ≤ i64MaxInt := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [col_matches_name_exact a a ha ha]
    unfold colMatchesNameSpec; simp
  · rw [col_matches_name_exact a b ha hb, col_matches_name_exact b a hb ha]
    apply congrArg Result.ok
    unfold colMatchesNameSpec
    by_cases h : a = b
    · subst h; rfl
    · have hne1 : (a == b) = false := beq_eq_false_iff_ne.mpr h
      have hne2 : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
      rw [Bool.or_comm]
      by_cases hl : lastSegmentSpec a = lastSegmentSpec b
      · rw [hl]
      · have h1' : (lastSegmentSpec a == lastSegmentSpec b) = false := beq_eq_false_iff_ne.mpr hl
        have h2' : (lastSegmentSpec b == lastSegmentSpec a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hl)
        rw [h1', h2']
  · rw [col_matches_name_exact _ _ hs1 hcsz]
    apply congrArg Result.ok
    unfold colMatchesNameSpec
    cases heq : (t1 ++ #[(46 : U8)] ++ col == col) with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hls1 : lastSegmentSpec (t1 ++ #[(46 : U8)] ++ col) = col := by
        unfold lastSegmentSpec
        rw [lastByteIndex_append_sep t1 col (46 : U8) hno]
        exact extract_append_sep t1 col (46 : U8)
      have hls2 : lastSegmentSpec col = col := by
        unfold lastSegmentSpec lastByteIndex
        rw [(lastByteIndexAux_none_iff col (46 : U8) col.size (Nat.le_refl _)).mpr hno]
      have hnc : col.contains (46 : U8) = false :=
        (array_contains_false_iff_hasNoByte col (46 : U8)).mpr hno
      rw [hls1, hls2, hnc]
      simp
  · intro hne
    rw [col_matches_name_exact _ _ hs1 hs2]
    apply congrArg Result.ok
    unfold colMatchesNameSpec
    have hneq_arr : t1 ++ #[(46 : U8)] ++ col ≠ t2 ++ #[(46 : U8)] ++ col := by
      intro heq
      apply hne
      have hlen : t1.size = t2.size := by
        have := congrArg Array.size heq
        simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil] at this
        omega
      apply Array.ext hlen
      intro i h1i h2i
      have hlt1 : i < (t1 ++ #[(46 : U8)] ++ col).size := by
        simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]; omega
      have hlt2 : i < (t2 ++ #[(46 : U8)] ++ col).size := by
        simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]; omega
      have hget : (t1 ++ #[(46 : U8)] ++ col)[i]'hlt1 = (t2 ++ #[(46 : U8)] ++ col)[i]'hlt2 := by
        simp only [heq]
      have h1a : i < (t1 ++ #[(46 : U8)]).size := by
        simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]; omega
      have h2a : i < (t2 ++ #[(46 : U8)]).size := by
        simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]; omega
      rw [Array.getElem_append_left h1a, Array.getElem_append_left h1i,
          Array.getElem_append_left h2a, Array.getElem_append_left h2i] at hget
      exact hget
    have hbeq : (t1 ++ #[(46 : U8)] ++ col == t2 ++ #[(46 : U8)] ++ col) = false :=
      beq_eq_false_iff_ne.mpr hneq_arr
    have hc1 : (t1 ++ #[(46 : U8)] ++ col).contains (46 : U8) = true := by
      apply (array_contains_iff_exists _ _).mpr
      have hlt1 : t1.size < (t1 ++ #[(46 : U8)] ++ col).size := by
        simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]; omega
      refine ⟨t1.size, hlt1, ?_⟩
      have h1a : t1.size < (t1 ++ #[(46 : U8)]).size := by
        simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]; omega
      rw [Array.getElem_append_left h1a, Array.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self]; rfl
    have hc2 : (t2 ++ #[(46 : U8)] ++ col).contains (46 : U8) = true := by
      apply (array_contains_iff_exists _ _).mpr
      have hlt2 : t2.size < (t2 ++ #[(46 : U8)] ++ col).size := by
        simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]; omega
      refine ⟨t2.size, hlt2, ?_⟩
      have h2a : t2.size < (t2 ++ #[(46 : U8)]).size := by
        simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]; omega
      rw [Array.getElem_append_left h2a, Array.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self]; rfl
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hc1, hc2, Bool.not_true, Bool.or_self, Bool.and_false]

/-- Real live bugs & edge hazards in `algebra_opt.odin:col_matches_name`:
    1. Trailing-dot / empty-string collision (`"t." ~ ""` and `"." ~ ""` return `true`!).
    2. Leading-dot collision (`".id" ~ "id"` returns `true`).
    3. Non-transitivity (`"t1.id" ~ "id"` and `"id" ~ "t2.id"`, yet `"t1.id" ≁ "t2.id"`).
    4. Case sensitivity & untrimmed whitespace (`"ID" ≁ "id"`, `"t.ID" ≁ "id"`, `" id" ≁ "id"`). -/
theorem col_matches_name_real_bugs :
    col_matches_name wTDot wEmpty = .ok true ∧
    col_matches_name wDot wEmpty = .ok true ∧
    col_matches_name wDotId wId = .ok true ∧
    (col_matches_name wT1Id wId = .ok true ∧
     col_matches_name wId wT2Id = .ok true ∧
     col_matches_name wT1Id wT2Id = .ok false) ∧
    col_matches_name wIdUpper wId = .ok false ∧
    col_matches_name wTIdUpper wId = .ok false ∧
    col_matches_name wSpaceId wId = .ok false := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [col_matches_name_exact _ _ (by decide) (by decide)]; decide +kernel
  · rw [col_matches_name_exact _ _ (by decide) (by decide)]; decide +kernel
  · rw [col_matches_name_exact _ _ (by decide) (by decide)]; decide +kernel
  · rw [col_matches_name_exact _ _ (by decide) (by decide)]; decide +kernel
  · rw [col_matches_name_exact _ _ (by decide) (by decide)]; decide +kernel
  · rw [col_matches_name_exact _ _ (by decide) (by decide)]; decide +kernel
  · rw [col_matches_name_exact _ _ (by decide) (by decide)]; decide +kernel
  · rw [col_matches_name_exact _ _ (by decide) (by decide)]; decide +kernel
  · rw [col_matches_name_exact _ _ (by decide) (by decide)]; decide +kernel

/-! ## 4. `sort_term_col` (`algebra_opt.odin:94-106`) -/

private theorem isSpace2_of_ascii {b0 b1 : U8} (h : b0 < (128 : U8)) :
    odinIsSpace2 b0 b1 = false := by
  unfold odinIsSpace2
  have hne : (b0 == (0xC2 : U8)) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro heq; subst heq; exact absurd h (by decide)
  rw [hne]; rfl

private theorem isSpace3_of_ascii {b0 b1 b2 : U8} (h : b0 < (128 : U8)) :
    odinIsSpace3 b0 b1 b2 = false := by
  unfold odinIsSpace3
  have h1 : (b0 == (0xE1 : U8)) = false := beq_eq_false_iff_ne.mpr (fun heq => by subst heq; exact absurd h (by decide))
  have h2 : (b0 == (0xE2 : U8)) = false := beq_eq_false_iff_ne.mpr (fun heq => by subst heq; exact absurd h (by decide))
  have h3 : (b0 == (0xE3 : U8)) = false := beq_eq_false_iff_ne.mpr (fun heq => by subst heq; exact absurd h (by decide))
  simp [h1, h2, h3]

private theorem trimLeft_ascii_props (s : OdinString) (hascii : isAsciiBytes s) :
    ∀ rem i, i + rem = s.size →
      odinTrimLeftSpaceAux s i rem ≤ s.size ∧
      ∀ (hlt : odinTrimLeftSpaceAux s i rem < s.size),
        odinIsAsciiSpace (s[odinTrimLeftSpaceAux s i rem]'hlt) = false := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum
    unfold odinTrimLeftSpaceAux
    exact ⟨by omega, fun hlt => by omega⟩
  | succ rem ih =>
    intro i hsum
    unfold odinTrimLeftSpaceAux
    have h0 : i < s.size := by omega
    simp only [h0, ↓reduceDIte]
    by_cases hsp : odinIsAsciiSpace (s[i]'h0) = true
    · simp only [hsp, ↓reduceIte]
      exact ih (i + 1) (by omega)
    · have hspf : odinIsAsciiSpace (s[i]'h0) = false := Bool.eq_false_iff.mpr hsp
      simp only [hspf, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : i + 1 < s.size
      · simp only [h1, ↓reduceDIte, isSpace2_of_ascii (hascii i h0), Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : i + 2 < s.size
        · simp only [h2, ↓reduceDIte, isSpace3_of_ascii (hascii i h0), Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, fun _ => hspf⟩
        · simp only [h2, ↓reduceDIte]
          exact ⟨by omega, fun _ => hspf⟩
      · simp only [h1, ↓reduceDIte]
        exact ⟨by omega, fun _ => hspf⟩

private theorem trimRight_ascii_props (s : OdinString) (hascii : isAsciiBytes s) (lo : Nat) :
    ∀ rem hi, lo ≤ hi → hi ≤ s.size → hi - lo = rem →
      ∃ hi', odinTrimRightSpaceAux s lo hi rem = hi' ∧
        lo ≤ hi' ∧ hi' ≤ s.size ∧
        ∀ (hgt : lo < hi') (hle : hi' ≤ s.size), odinIsAsciiSpace (s[hi' - 1]'(by omega)) = false := by
  intro rem
  induction rem with
  | zero =>
    intro hi h1 h2 h3
    unfold odinTrimRightSpaceAux
    exact ⟨hi, rfl, h1, h2, fun hgt _ => by omega⟩
  | succ rem ih =>
    intro hi h1 h2 h3
    unfold odinTrimRightSpaceAux
    have h0 : lo < hi ∧ hi ≤ s.size := by omega
    simp only [h0, and_self, ↓reduceDIte]
    by_cases hsp : odinIsAsciiSpace (s[hi - 1]'(by omega)) = true
    · simp only [hsp, ↓reduceIte]
      exact ih (hi - 1) (by omega) (by omega) (by omega)
    · have hspf : odinIsAsciiSpace (s[hi - 1]'(by omega)) = false := Bool.eq_false_iff.mpr hsp
      simp only [hspf, Bool.false_eq_true, ↓reduceIte]
      by_cases h1' : lo + 2 ≤ hi
      · have hhi2 : hi - 2 < s.size := by omega
        simp only [h1', ↓reduceDIte, isSpace2_of_ascii (hascii (hi - 2) hhi2), Bool.false_eq_true, ↓reduceIte]
        by_cases h2' : lo + 3 ≤ hi
        · have hhi3 : hi - 3 < s.size := by omega
          simp only [h2', ↓reduceDIte, isSpace3_of_ascii (hascii (hi - 3) hhi3), Bool.false_eq_true, ↓reduceIte]
          exact ⟨hi, rfl, h1, h2, fun _ _ => hspf⟩
        · simp only [h2', ↓reduceDIte]
          exact ⟨hi, rfl, h1, h2, fun _ _ => hspf⟩
      · simp only [h1', ↓reduceDIte]
        exact ⟨hi, rfl, h1, h2, fun _ _ => hspf⟩

private theorem trimSpace_size_le (s : OdinString) : (odinStringTrimSpace s).size ≤ s.size := by
  unfold odinStringTrimSpace
  simp only [Array.size_extract]
  omega

private theorem isAsciiBytes_extract {s : OdinString} (h : isAsciiBytes s) (lo hi : Nat) :
    isAsciiBytes (s.extract lo hi) := by
  intro i hi'
  rw [Array.getElem_extract]
  exact h (lo + i) (by
    have hsz : (s.extract lo hi).size = min hi s.size - lo := Array.size_extract
    omega)

private theorem isAsciiBytes_trimSpace {s : OdinString} (h : isAsciiBytes s) :
    isAsciiBytes (odinStringTrimSpace s) :=
  isAsciiBytes_extract h _ _

private theorem asciiUpperSpec_size (s : OdinString) : (asciiUpperSpec s).size = s.size := by
  simp [asciiUpperSpec]

private theorem hasSuffixSpec_size_ge {s suf : OdinString}
    (h : hasSuffixSpec s suf = true) : suf.size ≤ s.size := by
  unfold hasSuffixSpec at h
  by_cases hge : s.size ≥ suf.size
  · exact hge
  · simp [hge] at h

private theorem odinStringToUpper_ok_of_ascii {s : OdinString} (hascii : isAsciiBytes s) :
    odinStringToUpper s = .ok (asciiUpperSpec s) := by
  unfold odinStringToUpper asciiUpperSpec
  have hnone : s.any (fun b => b >= (128 : UInt8)) = false := by
    cases h : s.any (fun b => b >= (128 : UInt8)) with
    | false => rfl
    | true =>
      rw [Array.any_eq_true] at h
      obtain ⟨i, hi, hge⟩ := h
      have hlt := hascii i hi
      have hbad : s[i]'hi >= (128 : UInt8) := of_decide_eq_true hge
      have h1 : (s[i]'hi).toNat < 128 := hlt
      have h2 : 128 ≤ (s[i]'hi).toNat := hbad
      omega
  simp only [hnone, Bool.false_eq_true, ↓reduceIte]
  apply congrArg Result.ok
  apply Array.ext
  · simp
  · intro i h1 h2
    simp

private theorem sortTermColStep_shrinks_and_ascii {s s' : OdinString}
    (hascii : isAsciiBytes s) (hstep : sortTermColStep s = some s') :
    s'.size + 4 ≤ s.size ∧ isAsciiBytes s' := by
  unfold sortTermColStep at hstep
  dsimp only at hstep
  cases h1 : hasSuffixSpec (asciiUpperSpec s) sufNullsFirst with
  | true =>
    simp only [h1, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    have hge : 12 ≤ s.size := by
      have := hasSuffixSpec_size_ge h1; rw [asciiUpperSpec_size] at this; exact this
    have htr := trimSpace_size_le (s.extract 0 (s.size - 12))
    have hex : (s.extract 0 (s.size - 12)).size = s.size - 12 := by simp [Array.size_extract]
    exact ⟨by omega, isAsciiBytes_trimSpace (isAsciiBytes_extract hascii _ _)⟩
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hstep
    cases h2 : hasSuffixSpec (asciiUpperSpec s) sufNullsLast with
    | true =>
      simp only [h2, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      have hge : 11 ≤ s.size := by
        have := hasSuffixSpec_size_ge h2; rw [asciiUpperSpec_size] at this; exact this
      have htr := trimSpace_size_le (s.extract 0 (s.size - 11))
      have hex : (s.extract 0 (s.size - 11)).size = s.size - 11 := by simp [Array.size_extract]
      exact ⟨by omega, isAsciiBytes_trimSpace (isAsciiBytes_extract hascii _ _)⟩
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hstep
      cases h3 : hasSuffixSpec (asciiUpperSpec s) sufDesc with
      | true =>
        simp only [h3, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        have hge : 5 ≤ s.size := by
          have := hasSuffixSpec_size_ge h3; rw [asciiUpperSpec_size] at this; exact this
        have htr := trimSpace_size_le (s.extract 0 (s.size - 5))
        have hex : (s.extract 0 (s.size - 5)).size = s.size - 5 := by simp [Array.size_extract]
        exact ⟨by omega, isAsciiBytes_trimSpace (isAsciiBytes_extract hascii _ _)⟩
      | false =>
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at hstep
        cases h4 : hasSuffixSpec (asciiUpperSpec s) sufAsc with
        | true =>
          simp only [h4, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          have hge : 4 ≤ s.size := by
            have := hasSuffixSpec_size_ge h4; rw [asciiUpperSpec_size] at this; exact this
          have htr := trimSpace_size_le (s.extract 0 (s.size - 4))
          have hex : (s.extract 0 (s.size - 4)).size = s.size - 4 := by simp [Array.size_extract]
          exact ⟨by omega, isAsciiBytes_trimSpace (isAsciiBytes_extract hascii _ _)⟩
        | false =>
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hstep

private def sortTermBodyFn : OdinString → Result (LoopStep OdinString OdinString) :=
  fun (__bst_4 : OdinString) => do
    let mut s : OdinString := __bst_4
    let __init_5 : OdinString ← odinStringToUpper s
    let mut u : OdinString := __init_5
    if (← strings_has_suffix u sufNullsFirst) then do
      let __asgn_6 : OdinString := odinStringTrimSpace (← sliceSub s (0 : I64) ((← sliceLen s) - (12 : I64)))
      s := __asgn_6
    else do
      if (← strings_has_suffix u sufNullsLast) then do
        let __asgn_7 : OdinString := odinStringTrimSpace (← sliceSub s (0 : I64) ((← sliceLen s) - (11 : I64)))
        s := __asgn_7
      else do
        if (← strings_has_suffix u sufDesc) then do
          let __asgn_8 : OdinString := odinStringTrimSpace (← sliceSub s (0 : I64) ((← sliceLen s) - (5 : I64)))
          s := __asgn_8
        else do
          if (← strings_has_suffix u sufAsc) then do
            let __asgn_9 : OdinString := odinStringTrimSpace (← sliceSub s (0 : I64) ((← sliceLen s) - (4 : I64)))
            s := __asgn_9
          else do
            return LoopStep.brk s
    return LoopStep.cont s

private theorem sort_term_col_body_exact (s : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) (hascii : isAsciiBytes s) :
    sortTermBodyFn s =
      .ok (match sortTermColStep s with | some s' => .cont s' | none => .brk s) := by
  unfold sortTermBodyFn
  dsimp only
  have hu_sz : ((asciiUpperSpec s).size : Int) ≤ i64MaxInt := by
    rw [asciiUpperSpec_size]; exact hs
  have hnf_sz : (sufNullsFirst.size : Int) ≤ i64MaxInt := by decide
  have hnl_sz : (sufNullsLast.size : Int) ≤ i64MaxInt := by decide
  have hde_sz : (sufDesc.size : Int) ≤ i64MaxInt := by decide
  have has_sz : (sufAsc.size : Int) ≤ i64MaxInt := by decide
  rw [odinStringToUpper_ok_of_ascii hascii]
  simp only [result_bind_ok]
  unfold sortTermColStep
  dsimp only
  rw [strings_has_suffix_exact (asciiUpperSpec s) sufNullsFirst hu_sz hnf_sz]
  simp only [result_bind_ok]
  cases h1 : hasSuffixSpec (asciiUpperSpec s) sufNullsFirst with
  | true =>
    simp only [↓reduceIte, sliceLen_ok s hs, result_bind_ok]
    have hge : 12 ≤ s.size := by
      have := hasSuffixSpec_size_ge h1; rw [asciiUpperSpec_size] at this; exact this
    have hc : (12 : Int64) = Int64.ofInt ((12 : Nat) : Int) := rfl
    rw [hc, sliceSub_ok_toInt s (0 : Int64) (Int64.ofInt (s.size : Int) - Int64.ofInt ((12 : Nat) : Int))
      0 (s.size - 12) rfl (int64_sub_nat hge hs) (Nat.zero_le _) (Nat.sub_le _ _)]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [strings_has_suffix_exact (asciiUpperSpec s) sufNullsLast hu_sz hnl_sz]
    simp only [result_bind_ok]
    cases h2 : hasSuffixSpec (asciiUpperSpec s) sufNullsLast with
    | true =>
      simp only [↓reduceIte, sliceLen_ok s hs, result_bind_ok]
      have hge : 11 ≤ s.size := by
        have := hasSuffixSpec_size_ge h2; rw [asciiUpperSpec_size] at this; exact this
      have hc : (11 : Int64) = Int64.ofInt ((11 : Nat) : Int) := rfl
      rw [hc, sliceSub_ok_toInt s (0 : Int64) (Int64.ofInt (s.size : Int) - Int64.ofInt ((11 : Nat) : Int))
        0 (s.size - 11) rfl (int64_sub_nat hge hs) (Nat.zero_le _) (Nat.sub_le _ _)]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [strings_has_suffix_exact (asciiUpperSpec s) sufDesc hu_sz hde_sz]
      simp only [result_bind_ok]
      cases h3 : hasSuffixSpec (asciiUpperSpec s) sufDesc with
      | true =>
        simp only [↓reduceIte, sliceLen_ok s hs, result_bind_ok]
        have hge : 5 ≤ s.size := by
          have := hasSuffixSpec_size_ge h3; rw [asciiUpperSpec_size] at this; exact this
        have hc : (5 : Int64) = Int64.ofInt ((5 : Nat) : Int) := rfl
        rw [hc, sliceSub_ok_toInt s (0 : Int64) (Int64.ofInt (s.size : Int) - Int64.ofInt ((5 : Nat) : Int))
          0 (s.size - 5) rfl (int64_sub_nat hge hs) (Nat.zero_le _) (Nat.sub_le _ _)]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [strings_has_suffix_exact (asciiUpperSpec s) sufAsc hu_sz has_sz]
        simp only [result_bind_ok]
        cases h4 : hasSuffixSpec (asciiUpperSpec s) sufAsc with
        | true =>
          simp only [↓reduceIte, sliceLen_ok s hs, result_bind_ok]
          have hge : 4 ≤ s.size := by
            have := hasSuffixSpec_size_ge h4; rw [asciiUpperSpec_size] at this; exact this
          have hc : (4 : Int64) = Int64.ofInt ((4 : Nat) : Int) := rfl
          rw [hc, sliceSub_ok_toInt s (0 : Int64) (Int64.ofInt (s.size : Int) - Int64.ofInt ((4 : Nat) : Int))
            0 (s.size - 4) rfl (int64_sub_nat hge hs) (Nat.zero_le _) (Nat.sub_le _ _)]
          rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq]

private theorem sort_term_col_while_exact (fuel : Nat) (s : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) (hascii : isAsciiBytes s) :
    (whileLoop fuel (fun _ => pure true) sortTermBodyFn s >>= fun
      | LoopOut.ret r => pure r
      | LoopOut.done d => pure d) = sortTermColLoop fuel s := by
  induction fuel generalizing s with
  | zero =>
    unfold whileLoop sortTermColLoop
    rfl
  | succ fuel ih =>
    unfold whileLoop sortTermColLoop
    simp only [result_pure_eq, result_bind_ok]
    rw [sort_term_col_body_exact s hs hascii]
    simp only [result_bind_ok]
    cases hst : sortTermColStep s with
    | none => rfl
    | some s' =>
      have ⟨hshrink, hascii'⟩ := sortTermColStep_shrinks_and_ascii hascii hst
      exact ih s' (by omega) hascii'

/-- Exact fuel-indexed specification of `algebra_opt.sort_term_col` on all bounded ASCII strings. -/
theorem sort_term_col_exact (fuel : Nat) (spec : OdinString)
    (hs : (spec.size : Int) ≤ i64MaxInt) (hascii : isAsciiBytes spec) :
    sort_term_col fuel spec = sortTermColSpec fuel spec := by
  have htr_sz : ((odinStringTrimSpace spec).size : Int) ≤ i64MaxInt := by
    have := trimSpace_size_le spec; omega
  exact sort_term_col_while_exact fuel (odinStringTrimSpace spec) htr_sz (isAsciiBytes_trimSpace hascii)

private theorem sortTermColLoop_terminates (fuel : Nat) (s : OdinString)
    (hascii : isAsciiBytes s) (hfuel : s.size / 4 + 1 ≤ fuel) :
    sortTermColLoop fuel s = .ok (sortTermColTotalAux (s.size / 4 + 1) s) ∧
    (sortTermColTotalAux (s.size / 4 + 1) s).size ≤ s.size ∧
    sortTermColStep (sortTermColTotalAux (s.size / 4 + 1) s) = none := by
  suffices hgen : ∀ n fuel s, isAsciiBytes s → s.size / 4 + 1 ≤ n → n ≤ fuel →
      sortTermColLoop fuel s = .ok (sortTermColTotalAux n s) ∧
      (sortTermColTotalAux n s).size ≤ s.size ∧
      sortTermColStep (sortTermColTotalAux n s) = none by
    exact hgen (s.size / 4 + 1) fuel s hascii (Nat.le_refl _) hfuel
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro fuel s hascii hsn hnf
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold sortTermColLoop sortTermColTotalAux
      cases hst : sortTermColStep s with
      | none => exact ⟨rfl, Nat.le_refl _, hst⟩
      | some s' =>
        have ⟨hshrink, hascii'⟩ := sortTermColStep_shrinks_and_ascii hascii hst
        have hdiv : s'.size / 4 + 1 ≤ s.size / 4 := by
          have h1 : (s'.size + 4) / 4 = s'.size / 4 + 1 := Nat.add_div_right s'.size (by decide)
          have h2 : (s'.size + 4) / 4 ≤ s.size / 4 := Nat.div_le_div_right hshrink
          omega
        have hsn' : s'.size / 4 + 1 ≤ n := by omega
        have ⟨heq, hle, hfix⟩ := ih fuel s' hascii' hsn' (by omega)
        dsimp only
        exact ⟨heq, by omega, hfix⟩

private theorem trimSpace_idempotent_ascii {s : OdinString} (hascii : isAsciiBytes s) :
    odinStringTrimSpace (odinStringTrimSpace s) = odinStringTrimSpace s := by
  have hfix : ∀ t : OdinString, isAsciiBytes t →
      (∀ (h : 0 < t.size), odinIsAsciiSpace (t[0]'h) = false) →
      (∀ (h : 0 < t.size), odinIsAsciiSpace (t[t.size - 1]'(by omega)) = false) →
      odinStringTrimSpace t = t := by
    intro t ht hl hr
    unfold odinStringTrimSpace
    dsimp only
    have hlo : odinTrimLeftSpaceAux t 0 t.size = 0 := by
      match hsz : t.size with
      | 0 => unfold odinTrimLeftSpaceAux; rfl
      | k + 1 =>
        unfold odinTrimLeftSpaceAux
        have h0 : 0 < t.size := by omega
        simp only [h0, ↓reduceDIte, hl h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : 1 < t.size
        · simp only [h1, ↓reduceDIte, isSpace2_of_ascii (ht 0 h0), Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : 2 < t.size
          · simp only [h2, ↓reduceDIte, isSpace3_of_ascii (ht 0 h0), Bool.false_eq_true, ↓reduceIte]
          · simp only [h2, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]
    rw [hlo, Nat.sub_zero]
    have hhi : odinTrimRightSpaceAux t 0 t.size t.size = t.size := by
      match hsz : t.size with
      | 0 => unfold odinTrimRightSpaceAux; rfl
      | k + 1 =>
        unfold odinTrimRightSpaceAux
        have h0 : 0 < k + 1 ∧ k + 1 ≤ t.size := ⟨Nat.succ_pos _, by omega⟩
        have h0' : 0 < t.size := by omega
        have hhr : odinIsAsciiSpace (t[k + 1 - 1]'(by omega)) = false := by
          have : t[k + 1 - 1]'(by omega) = t[t.size - 1]'(by omega) := by congr 1; omega
          rw [this]; exact hr h0'
        simp only [h0, and_self, ↓reduceDIte, hhr, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : 2 ≤ k + 1
        · have hsp2 : odinIsSpace2 (t[k + 1 - 2]'(by omega)) (t[k + 1 - 1]'(by omega)) = false :=
            isSpace2_of_ascii (ht (k + 1 - 2) (by omega))
          simp only [Nat.zero_add, h1, ↓reduceDIte, hsp2, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : 3 ≤ k + 1
          · have hsp3 : odinIsSpace3 (t[k + 1 - 3]'(by omega)) (t[k + 1 - 2]'(by omega)) (t[k + 1 - 1]'(by omega)) = false :=
              isSpace3_of_ascii (ht (k + 1 - 3) (by omega))
            simp only [h2, ↓reduceDIte, hsp3, Bool.false_eq_true, ↓reduceIte]
          · simp only [h2, ↓reduceDIte]
        · simp only [Nat.zero_add, h1, ↓reduceDIte]
    rw [hhi]
    exact Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
  have ⟨hlo_le, hlo_ns⟩ := trimLeft_ascii_props s hascii s.size 0 (Nat.zero_add _)
  obtain ⟨hi', hhi_eq, hlo_hi, hhi_le, hhi_ns⟩ := trimRight_ascii_props s hascii
    (odinTrimLeftSpaceAux s 0 s.size) (s.size - odinTrimLeftSpaceAux s 0 s.size) s.size
    hlo_le (Nat.le_refl _) rfl
  apply hfix (odinStringTrimSpace s) (isAsciiBytes_trimSpace hascii)
  · intro hpos
    unfold odinStringTrimSpace at hpos ⊢
    dsimp only at hpos ⊢
    rw [Array.getElem_extract]
    simp only [Nat.add_zero]
    have hlt : odinTrimLeftSpaceAux s 0 s.size < s.size := by
      simp only [Array.size_extract] at hpos; omega
    exact hlo_ns hlt
  · intro hpos
    unfold odinStringTrimSpace at hpos ⊢
    dsimp only at hpos ⊢
    rw [Array.getElem_extract]
    have hsz : (s.extract (odinTrimLeftSpaceAux s 0 s.size)
        (odinTrimRightSpaceAux s (odinTrimLeftSpaceAux s 0 s.size) s.size
          (s.size - odinTrimLeftSpaceAux s 0 s.size))).size =
        hi' - odinTrimLeftSpaceAux s 0 s.size := by
      rw [hhi_eq, Array.size_extract]; omega
    have hgt : odinTrimLeftSpaceAux s 0 s.size < hi' := by omega
    have hidx : odinTrimLeftSpaceAux s 0 s.size +
        ((s.extract (odinTrimLeftSpaceAux s 0 s.size)
          (odinTrimRightSpaceAux s (odinTrimLeftSpaceAux s 0 s.size) s.size
            (s.size - odinTrimLeftSpaceAux s 0 s.size))).size - 1) = hi' - 1 := by omega
    have hget : s[odinTrimLeftSpaceAux s 0 s.size +
        ((s.extract (odinTrimLeftSpaceAux s 0 s.size)
          (odinTrimRightSpaceAux s (odinTrimLeftSpaceAux s 0 s.size) s.size
            (s.size - odinTrimLeftSpaceAux s 0 s.size))).size - 1)]'(by omega) =
        s[hi' - 1]'(by omega) := by congr 1
    rw [hget]
    exact hhi_ns hgt hhi_le

private theorem sortTermColTotalAux_trimmed (n : Nat) (s : OdinString)
    (hascii : isAsciiBytes s) (htrim : odinStringTrimSpace s = s) :
    odinStringTrimSpace (sortTermColTotalAux n s) = sortTermColTotalAux n s := by
  induction n generalizing s with
  | zero => exact htrim
  | succ n ih =>
    unfold sortTermColTotalAux
    cases hst : sortTermColStep s with
    | none => exact htrim
    | some s' =>
      have hascii' := (sortTermColStep_shrinks_and_ascii hascii hst).2
      have htr' : odinStringTrimSpace s' = s' := by
        unfold sortTermColStep at hst
        dsimp only at hst
        cases h1 : hasSuffixSpec (asciiUpperSpec s) sufNullsFirst with
        | true =>
          simp only [h1, ↓reduceIte, Option.some.injEq] at hst
          subst hst
          exact trimSpace_idempotent_ascii (isAsciiBytes_extract hascii _ _)
        | false =>
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hst
          cases h2 : hasSuffixSpec (asciiUpperSpec s) sufNullsLast with
          | true =>
            simp only [h2, ↓reduceIte, Option.some.injEq] at hst
            subst hst
            exact trimSpace_idempotent_ascii (isAsciiBytes_extract hascii _ _)
          | false =>
            simp only [h2, Bool.false_eq_true, ↓reduceIte] at hst
            cases h3 : hasSuffixSpec (asciiUpperSpec s) sufDesc with
            | true =>
              simp only [h3, ↓reduceIte, Option.some.injEq] at hst
              subst hst
              exact trimSpace_idempotent_ascii (isAsciiBytes_extract hascii _ _)
            | false =>
              simp only [h3, Bool.false_eq_true, ↓reduceIte] at hst
              cases h4 : hasSuffixSpec (asciiUpperSpec s) sufAsc with
              | true =>
                simp only [h4, ↓reduceIte, Option.some.injEq] at hst
                subst hst
                exact trimSpace_idempotent_ascii (isAsciiBytes_extract hascii _ _)
              | false =>
                simp only [h4, Bool.false_eq_true, ↓reduceIte] at hst
                cases hst
      exact ih s' hascii' htr'

private theorem sortTermColTotalAux_ascii (n : Nat) (s : OdinString) (ha : isAsciiBytes s) :
    isAsciiBytes (sortTermColTotalAux n s) := by
  induction n generalizing s with
  | zero => exact ha
  | succ n ih =>
    unfold sortTermColTotalAux
    cases hst : sortTermColStep s with
    | none => exact ha
    | some s' =>
      exact ih s' (sortTermColStep_shrinks_and_ascii ha hst).2

/-- Unconditional termination, non-increasing length, fixpoint (no trailing modifier),
    and full idempotence of `sort_term_col` (unlike `prune.order_key` which failed idempotence). -/
theorem sort_term_col_terminates_and_idempotent (spec : OdinString) (fuel f2 : Nat)
    (hs : (spec.size : Int) ≤ i64MaxInt) (hascii : isAsciiBytes spec)
    (hfuel : spec.size / 4 + 1 ≤ fuel) (hf2 : 1 ≤ f2) :
    sort_term_col fuel spec = .ok (sortTermColTotal spec) ∧
    (sortTermColTotal spec).size ≤ spec.size ∧
    sortTermColStep (sortTermColTotal spec) = none ∧
    sort_term_col f2 (sortTermColTotal spec) = .ok (sortTermColTotal spec) := by
  have htr_le := trimSpace_size_le spec
  have htr_ascii := isAsciiBytes_trimSpace hascii
  have hfuel0 : (odinStringTrimSpace spec).size / 4 + 1 ≤ fuel := by omega
  have ⟨hloop, hsz0, hfix⟩ := sortTermColLoop_terminates fuel (odinStringTrimSpace spec) htr_ascii hfuel0
  have hmain : sort_term_col fuel spec = .ok (sortTermColTotal spec) := by
    rw [sort_term_col_exact fuel spec hs hascii]
    unfold sortTermColSpec sortTermColTotal
    exact hloop
  have hlen : (sortTermColTotal spec).size ≤ spec.size := by
    unfold sortTermColTotal; dsimp only; omega
  have hfix' : sortTermColStep (sortTermColTotal spec) = none := by
    unfold sortTermColTotal; dsimp only; exact hfix
  have hout_sz : ((sortTermColTotal spec).size : Int) ≤ i64MaxInt := by omega
  have hout_ascii : isAsciiBytes (sortTermColTotal spec) :=
    sortTermColTotalAux_ascii _ _ htr_ascii
  have hout_trim : odinStringTrimSpace (sortTermColTotal spec) = sortTermColTotal spec :=
    sortTermColTotalAux_trimmed _ _ htr_ascii (trimSpace_idempotent_ascii hascii)
  have hidem : sort_term_col f2 (sortTermColTotal spec) = .ok (sortTermColTotal spec) := by
    rw [sort_term_col_exact f2 (sortTermColTotal spec) hout_sz hout_ascii]
    unfold sortTermColSpec
    rw [hout_trim]
    cases f2 with
    | zero => omega
    | succ f2' =>
      unfold sortTermColLoop
      rw [hfix']
  exact ⟨hmain, hlen, hfix', hidem⟩

private theorem isAscii_of_decide (s : OdinString) (h : s.toList.all (fun b => b < (128 : U8)) = true) :
    isAsciiBytes s := by
  intro i hi
  have hmem : s[i]'hi ∈ s.toList := Array.getElem_mem_toList hi
  exact of_decide_eq_true (List.all_eq_true.mp h _ hmem)

/-- Real live bugs & golden SQL vectors for `algebra_opt.odin:sort_term_col`:
    1. Tab-separator false negatives (`"x\tASC"`, `"x\tDESC"`, `"x\tNULLS FIRST"` NOT stripped!).
    2. Multi-space / tab inside `NULLS FIRST`/`NULLS LAST` false negatives (`"x NULLS  FIRST"`, `"x NULLS\tLAST"` NOT stripped!).
    3. Multi-pass stripping makes `"x ASC DESC"` and `"x NULLS LAST DESC"` collapse to `"x"` (idempotent, unlike `prune.order_key`), plus golden SQL vectors. -/
theorem sort_term_col_real_bugs_and_vectors :
    sort_term_col 10 wXTabAsc = .ok wXTabAsc ∧
    sort_term_col 10 wXTabDesc = .ok wXTabDesc ∧
    sort_term_col 10 wXTabNF = .ok wXTabNF ∧
    sort_term_col 10 wXTwoSpNF = .ok wXTwoSpNF ∧
    sort_term_col 10 wXTabNL = .ok wXTabNL ∧
    sort_term_col 10 wXAscDesc = .ok wX ∧
    sort_term_col 10 wXNlDesc = .ok wX ∧
    sort_term_col 10 wIdDescNlPad = .ok wId ∧
    sort_term_col 10 wTTsAscNf = .ok wTTs ∧
    sort_term_col 10 wBareDesc = .ok wBareDesc ∧
    sort_term_col 10 wEmpty = .ok wEmpty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sort_term_col_exact 10 wXTabAsc (by decide) (isAscii_of_decide _ (by decide))]; decide +kernel
  · rw [sort_term_col_exact 10 wXTabDesc (by decide) (isAscii_of_decide _ (by decide))]; decide +kernel
  · rw [sort_term_col_exact 10 wXTabNF (by decide) (isAscii_of_decide _ (by decide))]; decide +kernel
  · rw [sort_term_col_exact 10 wXTwoSpNF (by decide) (isAscii_of_decide _ (by decide))]; decide +kernel
  · rw [sort_term_col_exact 10 wXTabNL (by decide) (isAscii_of_decide _ (by decide))]; decide +kernel
  · rw [sort_term_col_exact 10 wXAscDesc (by decide) (isAscii_of_decide _ (by decide))]; decide +kernel
  · rw [sort_term_col_exact 10 wXNlDesc (by decide) (isAscii_of_decide _ (by decide))]; decide +kernel
  · rw [sort_term_col_exact 10 wIdDescNlPad (by decide) (isAscii_of_decide _ (by decide))]; decide +kernel
  · rw [sort_term_col_exact 10 wTTsAscNf (by decide) (isAscii_of_decide _ (by decide))]; decide +kernel
  · rw [sort_term_col_exact 10 wBareDesc (by decide) (isAscii_of_decide _ (by decide))]; decide +kernel
  · rw [sort_term_col_exact 10 wEmpty (by decide) (isAscii_of_decide _ (by decide))]; decide +kernel

end TinyQueryVerified.Stage28AlgebraOptProof
