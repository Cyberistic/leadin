import LeadinTrusted.Semantics
import TinyQueryVerified.Stage23SqlitePullCaptured
import TinyQueryVerified.Stage23SqlitePullSpec

open LeadinTrusted
open TinyQueryVerified.Stage23SqlitePullCaptured
open TinyQueryVerified.Stage23SqlitePullSpec

namespace TinyQueryVerified.Stage23SqlitePullProof

/-! # Formal Proofs for Stage 23 SQLite Pull-Query SQL Generation

Machine-checked proofs for all 16 captured procs from live TinyQuery:
- `dialect/dialect.odin`: `quote_char`, `is_reserved`, `is_safe_ident`, `quote_ident_always`, `quote_ident` (`RESERVED_WORDS`)
- `renderer/shared.odin`: `quote_ident`, `is_valid_func_ident`, `is_single_table_func`, `is_safe_col_defs`, `tcat`, `quote_qualified`, `quote_table`
- `uop/types.odin`: `split_alias`
- `runtime/sqlite/columns.odin`: `pull_query_where`, `pull_query`, `pull_query_range`
-/

/-! ## Core Bit/Integer/Slice/String Helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (hn : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  have h1 : (Int64.ofInt (n : Int)).toInt = (BitVec.ofInt 64 (n : Int)).toInt := rfl
  rw [h1, BitVec.toInt_ofInt]
  have hlo : -(2 ^ 63 : Int) ≤ (n : Int) := by omega
  have hhi : (n : Int) < (2 ^ 63 : Int) := by
    have : i64MaxInt = 9223372036854775807 := rfl
    omega
  exact Int.bmod_eq_of_le hlo hhi

private theorem int64_toInt_ofNat {n : Nat} (hn : (n : Int) ≤ i64MaxInt) :
    (Int64.ofNat n).toInt = (n : Int) := by
  have h : Int64.ofNat n = Int64.ofInt (n : Int) := rfl
  rw [h]
  exact int64_toInt_ofInt_nat hn

private theorem int64_add_nat {a b : Nat} (hab : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    (Int64.ofNat a + Int64.ofNat b).toInt = ((a + b : Nat) : Int) := by
  rw [Int64.toInt_add, int64_toInt_ofNat (by omega), int64_toInt_ofNat (by omega)]
  unfold i64MaxInt at hab
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem int64_ge_iff (x y : I64) : (x ≥ y) ↔ (y.toInt ≤ x.toInt) := by
  change (y ≤ x) ↔ (y.toInt ≤ x.toInt)
  exact Int64.le_iff_toInt_le

private theorem int64_lt_iff (x y : I64) : (x < y) ↔ (x.toInt < y.toInt) :=
  Int64.lt_iff_toInt_lt

private theorem int64_le_iff (x y : I64) : (x ≤ y) ↔ (x.toInt ≤ y.toInt) :=
  Int64.le_iff_toInt_le

private theorem int64_eq_of_toInt_eq {a b : I64} (h : a.toInt = b.toInt) : a = b := by
  cases a with | ofUInt64 av =>
  cases b with | ofUInt64 bv =>
  congr 1
  exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toInt_eq h)

private theorem int64_add_one_nat {n : Nat} (hn : ((n + 1 : Nat) : Int) ≤ i64MaxInt) :
    Int64.ofNat n + (1 : I64) = Int64.ofNat (n + 1) := by
  apply int64_eq_of_toInt_eq
  rw [int64_toInt_ofNat hn]
  exact int64_add_nat (a := n) (b := 1) hn

private theorem int64_sub_one_nat {n : Nat} (hpos : 1 ≤ n) (hn : (n : Int) ≤ i64MaxInt) :
    Int64.ofNat n - (1 : I64) = Int64.ofNat (n - 1) := by
  apply int64_eq_of_toInt_eq
  rw [Int64.toInt_sub, int64_toInt_ofNat hn, int64_toInt_ofNat (by omega)]
  have h1 : (1 : I64).toInt = 1 := rfl
  rw [h1]
  unfold i64MaxInt at hn
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem int64_ofNat_beq {a b : Nat}
    (ha : (a : Int) ≤ i64MaxInt) (hb : (b : Int) ≤ i64MaxInt) :
    (Int64.ofNat a == Int64.ofNat b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have h1 := congrArg Int64.toInt h
    rw [int64_toInt_ofNat ha, int64_toInt_ofNat hb] at h1
    omega
  · intro h; subst h; rfl

private theorem int64_ofNat_bne {a b : Nat}
    (ha : (a : Int) ≤ i64MaxInt) (hb : (b : Int) ≤ i64MaxInt) :
    (Int64.ofNat a != Int64.ofNat b) = (a != b) := by
  simp only [bne, int64_ofNat_beq ha hb]

private theorem int64_ofNat_lt_iff {a b : Nat}
    (ha : (a : Int) ≤ i64MaxInt) (hb : (b : Int) ≤ i64MaxInt) :
    (Int64.ofNat a < Int64.ofNat b) ↔ (a < b) := by
  rw [int64_lt_iff, int64_toInt_ofNat ha, int64_toInt_ofNat hb]
  omega

private theorem int64_ofNat_lt_zero_false {a : Nat} (ha : (a : Int) ≤ i64MaxInt) :
    ¬ (Int64.ofNat a < (0 : I64)) := by
  rw [int64_lt_iff, int64_toInt_ofNat ha]
  have h0 : (0 : I64).toInt = 0 := rfl
  omega

private theorem sliceGet_of_toInt {α : Type} {s : Array α} {idx : I64} {idxN : Nat}
    (hidx : idx.toInt = (idxN : Int)) (hlt : idxN < s.size) :
    sliceGet s idx = .ok (s[idxN]'hlt) := by
  unfold sliceGet
  have h0 : ¬ (idx.toInt < 0) := by omega
  have hnat : idx.toInt.toNat = idxN := by omega
  simp [h0, hnat, hlt]

private theorem array_toList_drop_ge_nil {α : Type} (s : Array α) (i : Nat) (h : ¬ i < s.size) :
    s.toList.drop i = [] :=
  List.drop_eq_nil_iff.mpr (by rw [Array.length_toList]; omega)

private theorem array_toList_drop_eq_cons {α : Type} (s : Array α) (i : Nat) (h : i < s.size) :
    s.toList.drop i = s[i]'h :: s.toList.drop (i + 1) := by
  have hg : s.toList[i]'(by simpa using h) = s[i]'h := rfl
  rw [← hg]
  exact List.drop_eq_getElem_cons (by simpa using h)

private theorem toArray_append_eq {α : Type} (a b : List α) :
    a.toArray ++ b.toArray = (a ++ b).toArray := by
  apply Array.ext'
  simp

private theorem toArray_push_eq {α : Type} (a : List α) (x : α) :
    a.toArray.push x = (a ++ [x]).toArray := by
  apply Array.ext'
  simp

private theorem array_push_eq_append {α : Type} (a : Array α) (x : α) :
    a.push x = a ++ #[x] := by
  apply Array.ext'
  simp

private theorem result_bind_ok {α β : Type} (v : α) (f : α → Result β) :
    (Result.ok v >>= f) = f v := rfl

private theorem result_pure {α : Type} (v : α) : (pure v : Result α) = Result.ok v := rfl

private theorem le_i64Max_of_lt {n : Nat} (h : n < 1000000) : (n : Int) ≤ i64MaxInt := by
  have : i64MaxInt = 9223372036854775807 := rfl
  omega

private theorem sliceLen_ok {α : Type} (s : Array α) (h : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp [hnot]

private theorem sliceSub_ok_toInt {α : Type} (s : Array α) (lo hi : I64) (loN hiN : Nat)
    (hlo : lo.toInt = (loN : Int)) (hhi : hi.toInt = (hiN : Int))
    (hle : loN ≤ hiN) (hbd : hiN ≤ s.size) :
    sliceSub s lo hi = .ok (s.extract loN hiN) := by
  unfold sliceSub
  have h1 : ¬ (lo.toInt < 0) := by omega
  have h2 : ¬ (hi.toInt < lo.toInt) := by omega
  have h3 : hi.toInt.toNat = hiN := by omega
  have h4 : lo.toInt.toNat = loN := by omega
  have h5 : ¬ (hi.toInt.toNat > s.size) := by omega
  simp [h1, h2, h3, h4, hbd]

private theorem isAsciiStr_of_all {s : OdinString}
    (h : s.all (fun b => b < (128 : U8)) = true) : isAsciiStr s :=
  fun i hi => of_decide_eq_true (Array.all_iff_forall.mp h i hi ⟨Nat.zero_le _, hi⟩)

private theorem isAsciiStr_extract {s : OdinString} (ha : isAsciiStr s) (lo hi : Nat) :
    isAsciiStr (s.extract lo hi) := by
  intro i hi'
  rw [Array.getElem_extract]
  exact ha (lo + i) (by simp [Array.size_extract] at hi'; omega)

private theorem isAsciiStr_trimSpace {s : OdinString} (ha : isAsciiStr s) :
    isAsciiStr (odinStringTrimSpace s) := by
  unfold odinStringTrimSpace
  exact isAsciiStr_extract ha _ _

private theorem trimSpace_size_le (s : OdinString) : (odinStringTrimSpace s).size ≤ s.size := by
  unfold odinStringTrimSpace
  simp [Array.size_extract]
  omega

private theorem odinStringToUpper_ok {s : OdinString} (ha : isAsciiStr s) :
    odinStringToUpper s = .ok (asciiToUpperStr s) := by
  unfold odinStringToUpper asciiToUpperStr
  have hfalse : s.any (fun b => b >= (128 : U8)) = false := by
    cases h : s.any (fun b => b >= (128 : U8))
    · rfl
    · exfalso
      rw [Array.any_iff_exists] at h
      obtain ⟨j, hj, _, _, hge⟩ := h
      have hlt := ha j hj
      have hge' : s[j] ≥ (128 : U8) := of_decide_eq_true hge
      have : ¬ (s[j].toNat < 128 ∧ s[j].toNat ≥ 128) := by omega
      exact this ⟨hlt, hge'⟩
  simp [hfalse]

private theorem odinStringToLower_ok {s : OdinString} (ha : isAsciiStr s) :
    odinStringToLower s = .ok (asciiToLowerStr s) := by
  unfold odinStringToLower asciiToLowerStr
  have hfalse : s.any (fun b => b >= (128 : U8)) = false := by
    cases h : s.any (fun b => b >= (128 : U8))
    · rfl
    · exfalso
      rw [Array.any_iff_exists] at h
      obtain ⟨j, hj, _, _, hge⟩ := h
      have hlt := ha j hj
      have hge' : s[j] ≥ (128 : U8) := of_decide_eq_true hge
      have : ¬ (s[j].toNat < 128 ∧ s[j].toNat ≥ 128) := by omega
      exact this ⟨hlt, hge'⟩
  simp [hfalse]

private theorem odinStringJoinLoop_empty_eq (a : OdinSlice OdinString) (i : Nat) (acc : OdinString) :
    odinStringJoinLoop a #[] i acc = acc ++ concatList (a.toList.drop i) := by
  unfold odinStringJoinLoop
  split
  · next hi =>
    have hdrop : a.toList.drop i = a[i]'hi :: a.toList.drop (i + 1) := by
      have hg : a.toList[i]'(by simpa using hi) = a[i]'hi := rfl
      rw [← hg]
      exact List.drop_eq_getElem_cons (by simpa using hi)
    rw [odinStringJoinLoop_empty_eq a (i + 1) (acc ++ #[] ++ a[i]'hi), hdrop, concatList]
    simp [Array.append_assoc]
  · next hni =>
    have hge : a.size ≤ i := Nat.le_of_not_lt hni
    have hdrop : a.toList.drop i = [] := List.drop_eq_nil_iff.mpr (by simpa using hge)
    rw [hdrop, concatList]
    simp
termination_by a.size - i

private theorem odinStringConcatenate_eq (a : OdinSlice OdinString)
    (hsz : (a.size : Int) ≤ i64MaxInt)
    (hres : ((tcatSpec a).size : Int) ≤ i64MaxInt) :
    odinStringConcatenate a = .ok (tcatSpec a) := by
  unfold odinStringConcatenate odinStringJoin tcatSpec at *
  have h1 : ¬ ((a.size : Int) > i64MaxInt) := by omega
  have h2 : ¬ (((#[] : OdinString).size : Int) > i64MaxInt) := by
    have : i64MaxInt = 9223372036854775807 := rfl; simp [this]
  simp only [h1, h2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  by_cases ha0 : a.size = 0
  · simp only [ha0, ↓reduceDIte]
    have hl : a.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using ha0)
    rw [hl, concatList]
  · simp only [ha0, ↓reduceDIte]
    have h0 : 0 < a.size := Nat.pos_of_ne_zero ha0
    have hdrop : a.toList = a[0]'h0 :: a.toList.drop 1 := by
      have hg : a.toList[0]'(by simpa using h0) = a[0]'h0 := rfl
      rw [← List.drop_zero (l := a.toList), ← hg]
      exact List.drop_eq_getElem_cons (by simpa using h0)
    have hloop : odinStringJoinLoop a #[] 1 (a[0]'h0) = concatList a.toList := by
      rw [odinStringJoinLoop_empty_eq]
      conv => rhs; rw [hdrop, concatList]
    rw [hloop]
    have h3 : ¬ (((concatList a.toList).size : Int) > i64MaxInt) := by omega
    simp [h3]

private theorem tcatSpec_three (a b c : OdinString) :
    tcatSpec #[a, b, c] = a ++ b ++ c := by
  unfold tcatSpec
  simp [concatList, Array.append_assoc]

private theorem tcatSpec_four (a b c d : OdinString) :
    tcatSpec #[a, b, c, d] = a ++ b ++ c ++ d := by
  unfold tcatSpec
  simp [concatList, Array.append_assoc]

private theorem tcatSpec_six (a b c d e f : OdinString) :
    tcatSpec #[a, b, c, d, e, f] = a ++ b ++ c ++ d ++ e ++ f := by
  unfold tcatSpec
  simp [concatList, Array.append_assoc]

/-! ## Substring & Single-Byte Index Equivalence Helpers -/

private theorem firstByteIndexAux_lt {s : OdinString} {c : U8} {i rem k : Nat}
    (h : firstByteIndexAux s c i rem = some k) : k < s.size ∧ s[k]'(by
      induction rem generalizing i with
      | zero => simp [firstByteIndexAux] at h
      | succ r ih =>
        unfold firstByteIndexAux at h
        split at h
        · next hi =>
          split at h
          · cases h; exact hi
          · exact ih h
        · cases h) = c := by
  induction rem generalizing i with
  | zero => simp [firstByteIndexAux] at h
  | succ r ih =>
    unfold firstByteIndexAux at h
    split at h
    · next hi =>
      by_cases heq : (s[i]'hi == c) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨hi, beq_iff_eq.mp heq⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        exact ih h
    · cases h

private theorem odinStringIndexByteAux_eq (s : OdinString) (c : U8) (i rem : Nat)
    (hrem : i + rem = s.size) :
    odinStringIndexByteAux s c i =
      match firstByteIndexAux s c i rem with
      | some k => Int64.ofNat k
      | none => (-1 : I64) := by
  induction rem generalizing i with
  | zero =>
    unfold odinStringIndexByteAux firstByteIndexAux
    have hnot : ¬ (i < s.size) := by omega
    simp [hnot]
  | succ r ih =>
    unfold odinStringIndexByteAux firstByteIndexAux
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte]
    by_cases heq : (s[i]'hi == c) = true
    · simp only [heq, ↓reduceIte]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)

private theorem odinStringIndexByte_eq (s : OdinString) (c : U8)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndexByte s c =
      .ok (match firstByteIndex s c with
           | some k => Int64.ofNat k
           | none => (-1 : I64)) := by
  unfold odinStringIndexByte firstByteIndex
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  exact congrArg Result.ok (odinStringIndexByteAux_eq s c 0 s.size (by omega))

private theorem lastByteIndexAux_lt {s : OdinString} {c : U8} {n k : Nat}
    (h : lastByteIndexAux s c n = some k) : k < s.size ∧ k < n := by
  induction n with
  | zero => simp [lastByteIndexAux] at h
  | succ m ih =>
    unfold lastByteIndexAux at h
    split at h
    · next hm =>
      by_cases heq : (s[m]'hm == c) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨hm, Nat.lt_succ_self _⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨h1, h2⟩ := ih h
        exact ⟨h1, Nat.lt_succ_of_lt h2⟩
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨h1, Nat.lt_succ_of_lt h2⟩

private theorem odinStringLastIndexByteAux_eq (s : OdinString) (c : U8) (n : Nat) :
    odinStringLastIndexByteAux s c n =
      match lastByteIndexAux s c n with
      | some k => Int64.ofNat k
      | none => (-1 : I64) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold odinStringLastIndexByteAux lastByteIndexAux
    split
    · next hm =>
      by_cases heq : (s[m]'hm == c) = true
      · simp [heq]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        exact ih
    · exact ih

private theorem odinStringLastIndexByte_eq (s : OdinString) (c : U8)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    odinStringLastIndexByte s c =
      .ok (match lastByteIndex s c with
           | some k => Int64.ofNat k
           | none => (-1 : I64)) := by
  unfold odinStringLastIndexByte lastByteIndex
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  exact congrArg Result.ok (odinStringLastIndexByteAux_eq s c s.size)

private theorem firstSubIndexAux_bounds {s sub : OdinString} {i rem k : Nat}
    (h : firstSubIndexAux s sub i rem = some k) :
    k + sub.size ≤ s.size ∧ odinStringMatchAt s sub k sub.size = true := by
  induction rem generalizing i with
  | zero => simp [firstSubIndexAux] at h
  | succ r ih =>
    unfold firstSubIndexAux at h
    split at h
    · next hbd =>
      by_cases hm : odinStringMatchAt s sub i sub.size = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨hbd, hm⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        exact ih h
    · cases h

private theorem firstSubIndex_bounds {s sub : OdinString} {k : Nat}
    (h : firstSubIndex s sub = some k) :
    k + sub.size ≤ s.size ∧ (sub.size > 0 → odinStringMatchAt s sub k sub.size = true) := by
  unfold firstSubIndex at h
  by_cases h0 : (sub.size == 0) = true
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hs0 : sub.size = 0 := beq_iff_eq.mp h0
    exact ⟨by omega, fun hgt => by omega⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : sub.size > s.size
    · simp only [hgt, ↓reduceIte] at h; cases h
    · simp only [hgt, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := firstSubIndexAux_bounds h
      exact ⟨h1, fun _ => h2⟩

private theorem odinStringIndexAux_eq (s sub : OdinString) (i rem : Nat) :
    odinStringIndexAux s sub i rem =
      match firstSubIndexAux s sub i rem with
      | some k => Int64.ofNat k
      | none => (-1 : I64) := by
  induction rem generalizing i with
  | zero => rfl
  | succ r ih =>
    unfold odinStringIndexAux firstSubIndexAux
    split
    · by_cases hm : odinStringMatchAt s sub i sub.size = true
      · simp [hm]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1)
    · rfl

private theorem odinStringIndex_eq (s sub : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndex s sub =
      .ok (match firstSubIndex s sub with
           | some k => Int64.ofNat k
           | none => (-1 : I64)) := by
  unfold odinStringIndex firstSubIndex
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  by_cases h0 : (sub.size == 0) = true
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : sub.size > s.size
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      rw [odinStringIndexAux_eq]

private theorem odinStringContains_eq (s sub : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    odinStringContains s sub = .ok (firstSubIndex s sub).isSome := by
  unfold odinStringContains
  rw [odinStringIndex_eq s sub hmax]
  cases h : firstSubIndex s sub with
  | none =>
    simp only [bind, pure, Option.isSome]
    have hlt : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
    simp [hlt]
  | some k =>
    obtain ⟨hbd, _⟩ := firstSubIndex_bounds h
    have hk_int : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat (by omega)
    have hge : (Int64.ofNat k ≥ (0 : I64)) := by
      rw [int64_ge_iff, hk_int]; change (0 : Int) ≤ (k : Int); omega
    simp [bind, pure, hge]

private theorem odinStringMatchAt_getElem {s sub : OdinString} {pos m : Nat}
    (hpos : pos + m ≤ s.size) (hsub : m ≤ sub.size)
    (hm : odinStringMatchAt s sub pos m = true) :
    ∀ j (hj : j < m), s[pos + j]'(by omega) = sub[j]'(by omega) := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    unfold odinStringMatchAt at hm
    have h1 : pos + m < s.size := by omega
    have h2 : m < sub.size := by omega
    simp only [h1, h2, ↓reduceDIte] at hm
    by_cases heq : (s[pos + m]'h1 == sub[m]'h2) = true
    · simp only [heq, ↓reduceIte] at hm
      intro j hj
      by_cases hjm : j = m
      · subst hjm; exact beq_iff_eq.mp heq
      · exact ih (by omega) (by omega) hm j (by omega)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hm

private theorem array_extract_split (s : OdinString) (k : Nat) (hk : k ≤ s.size) :
    s.extract 0 k ++ s.extract k s.size = s := by
  apply Array.ext
  · simp [Array.size_extract]; omega
  · intro i hi1 hi2
    rw [Array.getElem_append]
    have hsz0 : (s.extract 0 k).size = k := by simp [Array.size_extract]; omega
    by_cases hilt : i < (s.extract 0 k).size
    · simp only [hilt, ↓reduceDIte, Array.getElem_extract, Nat.zero_add]
    · simp only [hilt, ↓reduceDIte, Array.getElem_extract]
      congr 1; omega

/-! ## Lexicographic Order & Binary Search Correctness -/

private theorem odinStringCompareAux_eq (a b : OdinString) (i : Nat)
    (hi : i ≤ a.size ∧ i ≤ b.size) :
    odinStringCompareAux a b i = orderingToI64 (listLexCmp (a.toList.drop i) (b.toList.drop i)) := by
  unfold odinStringCompareAux
  split
  · next h =>
    have ha : a.toList.drop i = a[i]'h.1 :: a.toList.drop (i + 1) := by
      have hg : a.toList[i]'(by simpa using h.1) = a[i]'h.1 := rfl
      rw [← hg]; exact List.drop_eq_getElem_cons (by simpa using h.1)
    have hb : b.toList.drop i = b[i]'h.2 :: b.toList.drop (i + 1) := by
      have hg : b.toList[i]'(by simpa using h.2) = b[i]'h.2 := rfl
      rw [← hg]; exact List.drop_eq_getElem_cons (by simpa using h.2)
    rw [ha, hb, listLexCmp]
    by_cases hlt : a[i]'h.1 < b[i]'h.2
    · simp [hlt, orderingToI64]
    · by_cases hgt : a[i]'h.1 > b[i]'h.2
      · simp [hlt, hgt, orderingToI64]
      · simp only [hlt, hgt, ↓reduceIte]
        exact odinStringCompareAux_eq a b (i + 1) ⟨by omega, by omega⟩
  · next hnot =>
    by_cases hlt : a.size < b.size
    · have ha : a.toList.drop i = [] := List.drop_eq_nil_iff.mpr (by
        have : a.size ≤ i := by omega
        simpa using this)
      have hbi : i < b.size := by omega
      have hb : b.toList.drop i = b[i]'hbi :: b.toList.drop (i + 1) := by
        have hg : b.toList[i]'(by simpa using hbi) = b[i]'hbi := rfl
        rw [← hg]; exact List.drop_eq_getElem_cons (by simpa using hbi)
      rw [ha, hb, listLexCmp]; simp [hlt, orderingToI64]
    · by_cases hgt : a.size > b.size
      · have hb : b.toList.drop i = [] := List.drop_eq_nil_iff.mpr (by
          have : b.size ≤ i := by omega
          simpa using this)
        have hai : i < a.size := by omega
        have ha : a.toList.drop i = a[i]'hai :: a.toList.drop (i + 1) := by
          have hg : a.toList[i]'(by simpa using hai) = a[i]'hai := rfl
          rw [← hg]; exact List.drop_eq_getElem_cons (by simpa using hai)
        rw [ha, hb, listLexCmp]; simp [hlt, hgt, orderingToI64]
      · have heq : a.size = b.size := by omega
        have hai : a.size ≤ i := by omega
        have hbi : b.size ≤ i := by omega
        have ha : a.toList.drop i = [] := List.drop_eq_nil_iff.mpr (by simpa using hai)
        have hb : b.toList.drop i = [] := List.drop_eq_nil_iff.mpr (by simpa using hbi)
        rw [ha, hb, listLexCmp]; simp [hlt, hgt, orderingToI64]
termination_by min a.size b.size - i

private theorem odinStringCompare_eq_lex (a b : OdinString) :
    odinStringCompare a b = orderingToI64 (listLexCmp a.toList b.toList) := by
  unfold odinStringCompare
  simpa using odinStringCompareAux_eq a b 0 ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem u8_eq_of_not_lt {a b : U8} (h1 : ¬ (a < b)) (h2 : ¬ (b < a)) : a = b := by
  have h1' : ¬ (a.toBitVec.toNat < b.toBitVec.toNat) := h1
  have h2' : ¬ (b.toBitVec.toNat < a.toBitVec.toNat) := h2
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by omega))

private theorem listLexCmp_eq_iff (x y : List U8) : listLexCmp x y = .eq ↔ x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [listLexCmp]
    | cons _ _ => simp [listLexCmp]
  | cons a as ih =>
    cases y with
    | nil => simp [listLexCmp]
    | cons b bs =>
      unfold listLexCmp
      by_cases h1 : a < b
      · have hne : a ≠ b := fun h => by subst h; exact Nat.lt_irrefl a.toNat h1
        simp [h1, hne]
      · by_cases h2 : b < a
        · have hne : a ≠ b := fun h => by subst h; exact Nat.lt_irrefl a.toNat h2
          simp [h1, h2, hne]
        · have hab : a = b := u8_eq_of_not_lt h1 h2
          subst hab
          simp [h1, ih bs]

private theorem listLexCmp_lt_trans {x y z : List U8}
    (hxy : listLexCmp x y = .lt) (hyz : listLexCmp y z = .lt) :
    listLexCmp x z = .lt := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => simp [listLexCmp] at hxy
    | cons _ _ =>
      cases z with
      | nil => simp [listLexCmp] at hyz
      | cons _ _ => rfl
  | cons a as ih =>
    cases y with
    | nil => simp [listLexCmp] at hxy
    | cons b bs =>
      cases z with
      | nil => simp [listLexCmp] at hyz
      | cons c cs =>
        unfold listLexCmp at hxy hyz ⊢
        by_cases hab : a < b
        · by_cases hbc : b < c
          · have hac : a < c := Nat.lt_trans hab hbc
            simp [hac]
          · by_cases hcb : c < b
            · simp [hbc, hcb] at hyz
            · have hbc_eq : b = c := u8_eq_of_not_lt hbc hcb
              subst hbc_eq; simp [hab]
        · by_cases hba : b < a
          · simp [hab, hba] at hxy
          · have hab_eq : a = b := u8_eq_of_not_lt hab hba
            subst hab_eq
            simp only [hab, ↓reduceIte] at hxy
            by_cases hbc : a < c
            · simp [hbc]
            · by_cases hcb : c < a
              · simp [hbc, hcb] at hyz
              · simp only [hbc, hcb, ↓reduceIte] at hyz ⊢
                exact ih hxy hyz

private theorem odinStringCompare_eq_zero_iff (a b : OdinString) :
    (odinStringCompare a b == (0 : I64)) = true ↔ a = b := by
  rw [odinStringCompare_eq_lex]
  cases h : listLexCmp a.toList b.toList with
  | lt =>
    have hne : a ≠ b := fun heq => by
      subst heq
      have := (listLexCmp_eq_iff a.toList a.toList).mpr rfl
      rw [h] at this; cases this
    simp [orderingToI64, hne]
  | eq =>
    have heq : a = b := Array.toList_inj.mp ((listLexCmp_eq_iff a.toList b.toList).mp h)
    simp [orderingToI64, heq]
  | gt =>
    have hne : a ≠ b := fun heq => by
      subst heq
      have := (listLexCmp_eq_iff a.toList a.toList).mpr rfl
      rw [h] at this; cases this
    simp [orderingToI64, hne]

private theorem odinStringCompare_lt_zero_iff (a b : OdinString) :
    odinStringCompare a b < (0 : I64) ↔ listLexCmp a.toList b.toList = .lt := by
  rw [odinStringCompare_eq_lex]
  cases listLexCmp a.toList b.toList with
  | lt => simp [orderingToI64]
  | eq => simp [orderingToI64]
  | gt => simp [orderingToI64]

private theorem odinStringCompare_lt_trans {a b c : OdinString}
    (hab : odinStringCompare a b < (0 : I64))
    (hbc : odinStringCompare b c < (0 : I64)) :
    odinStringCompare a c < (0 : I64) := by
  rw [odinStringCompare_lt_zero_iff] at hab hbc ⊢
  exact listLexCmp_lt_trans hab hbc

private theorem odinStringCompare_lt_ne {a b : OdinString}
    (hab : odinStringCompare a b < (0 : I64)) : a ≠ b := by
  intro heq; subst heq
  rw [odinStringCompare_lt_zero_iff] at hab
  have := (listLexCmp_eq_iff a.toList a.toList).mpr rfl
  rw [hab] at this; cases this

private theorem odinStringCompare_not_lt_trans {a b c : OdinString}
    (hnab : ¬ (odinStringCompare a b < (0 : I64)))
    (hac : odinStringCompare a c < (0 : I64)) :
    ¬ (odinStringCompare c b < (0 : I64)) ∧ c ≠ b := by
  rw [odinStringCompare_lt_zero_iff] at hnab hac
  have hnot : ¬ (listLexCmp c.toList b.toList = .lt) := by
    intro hcb
    exact hnab (listLexCmp_lt_trans hac hcb)
  have hne : c ≠ b := by
    intro heq; subst heq
    exact hnab hac
  exact ⟨by rwa [odinStringCompare_lt_zero_iff], hne⟩

private theorem isStrictlySorted_of_adj (arr : OdinSlice OdinString)
    (hadj : ∀ i (hi : i + 1 < arr.size), odinStringCompare (arr[i]'(by omega)) (arr[i + 1]'hi) < (0 : I64)) :
    isStrictlySorted arr := by
  intro i j hi hj hij
  obtain ⟨d, hd⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  subst hd
  induction d with
  | zero => exact hadj i hj
  | succ d ih =>
    exact odinStringCompare_lt_trans (ih (by omega) (by omega)) (hadj (i + d + 1) hj)

private theorem odinBinarySearchStringLoop_spec (arr : OdinSlice OdinString) (key : OdinString)
    (hsort : isStrictlySorted arr)
    (left right fuel : Nat)
    (hbounds : left ≤ right ∧ right ≤ arr.size)
    (hfuel : right - left ≤ fuel)
    (hleft : ∀ j (hj : j < arr.size), j < left → odinStringCompare (arr[j]'hj) key < (0 : I64))
    (hright : ∀ j (hj : j < arr.size), right ≤ j → ¬ (odinStringCompare (arr[j]'hj) key < (0 : I64))) :
    (odinBinarySearchStringLoop arr key left right fuel).2 = arr.contains key := by
  induction fuel generalizing left right with
  | zero =>
    have hlr : left = right := by omega
    subst hlr
    unfold odinBinarySearchStringLoop
    dsimp only
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hfound
      split at hfound
      · next hlt =>
        have heq : arr[left]'hlt = key := (odinStringCompare_eq_zero_iff _ _).mp hfound
        unfold Array.contains
        rw [Array.any_iff_exists]
        exact ⟨left, hlt, by omega, by omega, beq_iff_eq.mpr heq.symm⟩
      · cases hfound
    · intro hcont
      unfold Array.contains at hcont
      rw [Array.any_iff_exists] at hcont
      obtain ⟨j, hj, _, _, heq⟩ := hcont
      have hjk : arr[j]'hj = key := (beq_iff_eq.mp heq).symm
      have hj_eq : j = left := by
        by_cases hjl : j < left
        · exact absurd hjk (odinStringCompare_lt_ne (hleft j hj hjl))
        · by_cases hlj : left < j
          · have hll : left < arr.size := by omega
            have hnotlt := hright left hll (Nat.le_refl _)
            have hsorted := hsort left j hll hj hlj
            exact absurd hjk (odinStringCompare_not_lt_trans hnotlt hsorted).2
          · omega
      subst hj_eq
      simp only [hj, ↓reduceDIte]
      exact (odinStringCompare_eq_zero_iff _ _).mpr hjk
  | succ f ih =>
    unfold odinBinarySearchStringLoop
    by_cases hlt : left < right
    · simp only [hlt, ↓reduceIte]
      let mid := (left + right) / 2
      have hmid_lo : left ≤ mid := by omega
      have hmid_hi : mid < right := by omega
      have hmid_sz : mid < arr.size := by omega
      have hmid_def : (left + right) / 2 = mid := rfl
      rw [hmid_def]
      simp only [hmid_sz, ↓reduceDIte]
      by_cases hcmp : odinStringCompare (arr[mid]'hmid_sz) key < (0 : I64)
      · simp only [hcmp, ↓reduceIte]
        apply ih (mid + 1) right ⟨by omega, hbounds.2⟩ (by omega)
        · intro j hj hjm
          by_cases hje : j = mid
          · subst hje; exact hcmp
          · exact odinStringCompare_lt_trans (hsort j mid hj hmid_sz (by omega)) hcmp
        · exact hright
      · simp only [hcmp, ↓reduceIte]
        apply ih left mid ⟨hmid_lo, by omega⟩ (by omega) hleft
        · intro j hj hmj
          by_cases hje : j = mid
          · subst hje; exact hcmp
          · exact (odinStringCompare_not_lt_trans hcmp (hsort mid j hmid_sz hj (by omega))).1
    · simp only [hlt, ↓reduceIte]
      have hlr : left = right := by omega
      subst hlr
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hfound
        split at hfound
        · next hls =>
          have heq : arr[left]'hls = key := (odinStringCompare_eq_zero_iff _ _).mp hfound
          unfold Array.contains
          rw [Array.any_iff_exists]
          exact ⟨left, hls, by omega, by omega, beq_iff_eq.mpr heq.symm⟩
        · cases hfound
      · intro hcont
        unfold Array.contains at hcont
        rw [Array.any_iff_exists] at hcont
        obtain ⟨j, hj, _, _, heq⟩ := hcont
        have hjk : arr[j]'hj = key := (beq_iff_eq.mp heq).symm
        have hj_eq : j = left := by
          by_cases hjl : j < left
          · exact absurd hjk (odinStringCompare_lt_ne (hleft j hj hjl))
          · by_cases hlj : left < j
            · have hll : left < arr.size := by omega
              have hnotlt := hright left hll (Nat.le_refl _)
              have hsorted := hsort left j hll hj hlj
              exact absurd hjk (odinStringCompare_not_lt_trans hnotlt hsorted).2
            · omega
        subst hj_eq
        simp only [hj, ↓reduceDIte]
        exact (odinStringCompare_eq_zero_iff _ _).mpr hjk

private def reservedWordsAdjCheck (i : Nat) : Bool :=
  if h : i + 1 < dialect_RESERVED_WORDS.size then
    decide (odinStringCompare (dialect_RESERVED_WORDS[i]'(by omega)) (dialect_RESERVED_WORDS[i + 1]'h) < (0 : I64))
  else true

private def reservedWordsAllAdj : Bool :=
  (List.range 58).all reservedWordsAdjCheck

private theorem reservedWordsAllAdj_true : reservedWordsAllAdj = true := by
  decide +kernel

private theorem dialect_RESERVED_WORDS_sorted : isStrictlySorted dialect_RESERVED_WORDS := by
  apply isStrictlySorted_of_adj
  intro i hi
  have hsz : dialect_RESERVED_WORDS.size = 59 := rfl
  have hmem : i ∈ List.range 58 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp reservedWordsAllAdj_true i hmem
  unfold reservedWordsAdjCheck at hall
  simp only [hi, ↓reduceDIte] at hall
  exact of_decide_eq_true hall

/-! ## 1. `dialect/dialect.odin`: `quote_char`, `RESERVED_WORDS`, `is_reserved`, `quote_ident` -/

/-- Exact specification & UB-freedom of `dialect.quote_char` across all 5 dialects. -/
theorem dialect_quote_char_exact :
    (∀ d : dialect_Dialect, dialect_quote_char d = .ok (quoteCharSpec d)) ∧
    dialect_quote_char .SQLITE = .ok sDQuote ∧
    dialect_quote_char .DUCKDB = .ok sDQuote ∧
    dialect_quote_char .POSTGRES = .ok sDQuote ∧
    dialect_quote_char .MYSQL = .ok sBacktick ∧
    dialect_quote_char .CLICKHOUSE = .ok sDQuote := by
  refine ⟨fun d => by cases d <;> rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `dialect_RESERVED_WORDS` (59 SQL keywords) is strictly sorted under `odinStringCompare`,
    and `odinSliceBinarySearchString` on any strictly sorted slice matches exact membership. -/
theorem dialect_reserved_words_sorted_and_binary_search_exact :
    dialect_RESERVED_WORDS.size = 59 ∧
    isStrictlySorted dialect_RESERVED_WORDS ∧
    (∀ (arr : OdinSlice OdinString) (key : OdinString),
      isStrictlySorted arr →
      (arr.size : Int) ≤ i64MaxInt →
      ∃ idx, odinSliceBinarySearchString arr key = .ok (idx, arr.contains key)) := by
  refine ⟨rfl, dialect_RESERVED_WORDS_sorted, ?_⟩
  intro arr key hsort hmax
  unfold odinSliceBinarySearchString
  have hnot : ¬ ((arr.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  refine ⟨(odinBinarySearchStringLoop arr key 0 arr.size arr.size).1, ?_⟩
  have h2 := odinBinarySearchStringLoop_spec arr key hsort 0 arr.size arr.size
    ⟨Nat.zero_le _, Nat.le_refl _⟩ (by omega)
    (fun j _ hj => by omega)
    (fun j hj hge => by omega)
  cases hp : odinBinarySearchStringLoop arr key 0 arr.size arr.size with
  | mk idx found =>
    rw [hp] at h2
    dsimp only at h2 ⊢
    rw [h2]

private theorem u8_sub32_toNat {b : U8} (hge : b.toNat ≥ 32) :
    (b - (32 : U8)).toNat = b.toNat - 32 := by
  have h1 : (b - (32 : U8)).toNat = (b.toNat + 256 - 32) % 256 := by
    rw [UInt8.toNat_sub]; change (256 - 32 + b.toNat) % 256 = (b.toNat + 256 - 32) % 256; omega
  have hlt : b.toNat < 256 := b.toNat_lt
  omega

private theorem odinAsciiToUpper_idem (b : U8) :
    odinAsciiToUpper (odinAsciiToUpper b) = odinAsciiToUpper b := by
  unfold odinAsciiToUpper
  have hlt : b.toNat < 256 := b.toNat_lt
  by_cases h : (b >= (97 : U8) && b <= (122 : U8)) = true
  · simp only [h, ↓reduceIte]
    have h1 : b.toNat ≥ 97 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have h2 : b.toNat ≤ 122 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    have hsub := u8_sub32_toNat (b := b) (by omega)
    have hnot : ¬ (((b - (32 : U8)) >= (97 : U8) && (b - (32 : U8)) <= (122 : U8)) = true) := by
      intro ht
      have hge : (b - (32 : U8)).toNat ≥ 97 := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
      omega
    simp [hnot]
  · simp [h]

private theorem odinAsciiToUpper_of_toLower (b : U8) :
    odinAsciiToUpper (odinAsciiToLower b) = odinAsciiToUpper b := by
  unfold odinAsciiToUpper odinAsciiToLower
  have hlt : b.toNat < 256 := b.toNat_lt
  by_cases hup : (b >= (65 : U8) && b <= (90 : U8)) = true
  · simp only [hup, ↓reduceIte]
    have h1 : b.toNat ≥ 65 := of_decide_eq_true (Bool.and_eq_true_iff.mp hup).1
    have h2 : b.toNat ≤ 90 := of_decide_eq_true (Bool.and_eq_true_iff.mp hup).2
    have hadd : (b + (32 : U8)).toNat = b.toNat + 32 := by
      rw [UInt8.toNat_add]; change (b.toNat + 32) % 256 = b.toNat + 32; omega
    have hlo : ((b + (32 : U8)) >= (97 : U8) && (b + (32 : U8)) <= (122 : U8)) = true := by
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true (show (97 : Nat) ≤ (b + (32 : U8)).toNat by omega),
             decide_eq_true (show (b + (32 : U8)).toNat ≤ 122 by omega)⟩
    have hnotlo : ¬ ((b >= (97 : U8) && b <= (122 : U8)) = true) := by
      intro ht
      have hge : b.toNat ≥ 97 := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
      omega
    simp only [hlo, hnotlo, ↓reduceIte]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (b + (32 : U8) - (32 : U8)).toNat = b.toNat
    have hsub := u8_sub32_toNat (b := b + (32 : U8)) (by omega)
    omega
  · simp [hup]

private theorem isAsciiStr_toUpper {s : OdinString} (ha : isAsciiStr s) :
    isAsciiStr (asciiToUpperStr s) := by
  intro i hi
  simp only [asciiToUpperStr, Array.size_map] at hi
  simp only [asciiToUpperStr, Array.getElem_map]
  have hbi : (s[i]'hi).toNat < 128 := ha i hi
  unfold odinAsciiToUpper
  by_cases h : (s[i]'hi >= (97 : U8) && s[i]'hi <= (122 : U8)) = true
  · simp only [h, ↓reduceIte]
    have h1 : (s[i]'hi).toNat ≥ 97 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have hsub := u8_sub32_toNat (b := s[i]'hi) (by omega)
    change (s[i]'hi - (32 : U8)).toNat < 128
    omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact ha i hi

private theorem isAsciiStr_toLower {s : OdinString} (ha : isAsciiStr s) :
    isAsciiStr (asciiToLowerStr s) := by
  intro i hi
  simp only [asciiToLowerStr, Array.size_map] at hi
  simp only [asciiToLowerStr, Array.getElem_map]
  have hbi := ha i hi
  unfold odinAsciiToLower
  by_cases h : (s[i]'hi >= (65 : U8) && s[i]'hi <= (90 : U8)) = true
  · simp only [h, ↓reduceIte]
    have h2 : (s[i]'hi).toNat ≤ 90 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    have hadd : (s[i]'hi + (32 : U8)).toNat = (s[i]'hi).toNat + 32 := by
      rw [UInt8.toNat_add]; change ((s[i]'hi).toNat + 32) % 256 = (s[i]'hi).toNat + 32; omega
    change (s[i]'hi + (32 : U8)).toNat < 128
    omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact hbi

private def reservedWordAllUpperAscii (w : OdinString) : Bool :=
  w.all (fun b => decide (b < (128 : U8)) && (odinAsciiToUpper b == b))

private theorem reservedWords_all_upper_ascii :
    dialect_RESERVED_WORDS.all reservedWordAllUpperAscii = true := by
  decide +kernel

private theorem dialect_is_reserved_exact_aux (s : OdinString) (ha : isAsciiStr s) :
    dialect_is_reserved s = .ok (isReservedSpec s) := by
  unfold dialect_is_reserved isReservedSpec
  rw [odinStringToUpper_ok ha]
  have hmax : (dialect_RESERVED_WORDS.size : Int) ≤ i64MaxInt := le_i64Max_of_lt (by decide)
  obtain ⟨idx, hbs⟩ := dialect_reserved_words_sorted_and_binary_search_exact.2.2
    dialect_RESERVED_WORDS (asciiToUpperStr s) dialect_RESERVED_WORDS_sorted hmax
  simp only [bind, pure, hbs]

/-- Universal exactness, UB-freedom, ASCII case-insensitivity, and completeness across all 59
    reserved words for `dialect.is_reserved`. -/
theorem dialect_is_reserved_exact_and_case_insensitive :
    (∀ s : OdinString, isAsciiStr s → dialect_is_reserved s = .ok (isReservedSpec s)) ∧
    (∀ s : OdinString, isAsciiStr s →
      dialect_is_reserved (asciiToUpperStr s) = dialect_is_reserved s ∧
      dialect_is_reserved (asciiToLowerStr s) = dialect_is_reserved s) ∧
    (∀ i (hi : i < dialect_RESERVED_WORDS.size),
      dialect_is_reserved (dialect_RESERVED_WORDS[i]'hi) = .ok true) := by
  refine ⟨dialect_is_reserved_exact_aux, ?_, ?_⟩
  · intro s ha
    rw [dialect_is_reserved_exact_aux (asciiToUpperStr s) (isAsciiStr_toUpper ha),
        dialect_is_reserved_exact_aux (asciiToLowerStr s) (isAsciiStr_toLower ha),
        dialect_is_reserved_exact_aux s ha]
    have hup : asciiToUpperStr (asciiToUpperStr s) = asciiToUpperStr s := by
      unfold asciiToUpperStr
      apply Array.ext
      · simp
      · intro j hj1 hj2; simp [odinAsciiToUpper_idem]
    have hlo : asciiToUpperStr (asciiToLowerStr s) = asciiToUpperStr s := by
      unfold asciiToUpperStr asciiToLowerStr
      apply Array.ext
      · simp
      · intro j hj1 hj2; simp [odinAsciiToUpper_of_toLower]
    simp [isReservedSpec, hup, hlo]
  · intro i hi
    have hw_ok : reservedWordAllUpperAscii (dialect_RESERVED_WORDS[i]'hi) = true :=
      Array.all_iff_forall.mp reservedWords_all_upper_ascii i hi ⟨Nat.zero_le _, hi⟩
    have hw_ascii : isAsciiStr (dialect_RESERVED_WORDS[i]'hi) := by
      intro j hj
      have h := Array.all_iff_forall.mp hw_ok j hj ⟨Nat.zero_le _, hj⟩
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have hw_up : asciiToUpperStr (dialect_RESERVED_WORDS[i]'hi) = dialect_RESERVED_WORDS[i]'hi := by
      unfold asciiToUpperStr
      apply Array.ext
      · simp
      · intro j hj1 hj2
        simp only [Array.getElem_map]
        have h := Array.all_iff_forall.mp hw_ok j hj2 ⟨Nat.zero_le _, hj2⟩
        exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
    rw [dialect_is_reserved_exact_aux _ hw_ascii]
    unfold isReservedSpec
    rw [hw_up]
    have hcont : dialect_RESERVED_WORDS.contains (dialect_RESERVED_WORDS[i]'hi) = true := by
      unfold Array.contains
      rw [Array.any_iff_exists]
      exact ⟨i, hi, by omega, by omega, by simp⟩
    rw [hcont]

private theorem quoteCharSpec_eq_byte (d : dialect_Dialect) : quoteCharSpec d = #[quoteCharByte d] := by
  cases d <;> rfl

private theorem quoteCharSpec_size (d : dialect_Dialect) : (quoteCharSpec d).size = 1 := by
  cases d <;> rfl

private theorem escapeQuoteBytes_length_le (q : U8) (bs : List U8) :
    (escapeQuoteBytes q bs).length ≤ 2 * bs.length := by
  induction bs with
  | nil => simp [escapeQuoteBytes]
  | cons c cs ih =>
    unfold escapeQuoteBytes
    split <;> simp <;> omega

private theorem escapeQuoteBytes_length_ge (q : U8) (bs : List U8) :
    bs.length ≤ (escapeQuoteBytes q bs).length := by
  induction bs with
  | nil => simp [escapeQuoteBytes]
  | cons c cs ih =>
    unfold escapeQuoteBytes
    split <;> simp <;> omega

private theorem quoteIdentSpec_size_le (s : OdinString) (d : dialect_Dialect) :
    (quoteIdentSpec s d).size ≤ 2 * s.size + 2 := by
  unfold quoteIdentSpec
  split
  · omega
  · unfold quoteIdentAlwaysSpec
    have hlen := escapeQuoteBytes_length_le (quoteCharByte d) s.toList
    simp only [List.size_toArray, List.length_append, List.length_cons, List.length_nil,
      Array.length_toList] at hlen ⊢
    omega

private theorem quoteIdentSpec_size_ge (s : OdinString) (d : dialect_Dialect) :
    s.size ≤ (quoteIdentSpec s d).size := by
  unfold quoteIdentSpec
  split
  · exact Nat.le_refl _
  · unfold quoteIdentAlwaysSpec
    have hlen := escapeQuoteBytes_length_ge (quoteCharByte d) s.toList
    simp only [List.size_toArray, List.length_append, List.length_cons, List.length_nil,
      Array.length_toList] at hlen ⊢
    omega

private theorem rangeLoopNat_is_safe_ident (s : OdinString) (c0 : U8)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    ∀ (k cur : Nat),
      cur + k = s.size →
      rangeLoopNat (ρ := OdinBool) (cur : Int) k c0
        (fun (i : I64) (__bst_9 : U8) => do
          let mut c0 : U8 := __bst_9
          let __init_10 : U8 := (← sliceGet (s) (i))
          let mut c : U8 := __init_10
          if (!((((((((c >= (97 : U8)) && (c <= (122 : U8)))) || (((c >= (65 : U8)) && (c <= (90 : U8))))) ||
              (((c >= (48 : U8)) && (c <= (57 : U8))))) || (c == (95 : U8)))))) then do
            return LoopStep.ret (false)
          return LoopStep.cont c0)
      = if isSafeIdentTail (s.toList.drop cur) then Result.ok (.done c0) else Result.ok (.ret false) := by
  intro k
  induction k with
  | zero =>
    intro cur hcur
    have hge : ¬ cur < s.size := by omega
    rw [array_toList_drop_ge_nil s cur hge]
    rfl
  | succ k' ih =>
    intro cur hcur
    have hlt : cur < s.size := by omega
    have hget : sliceGet s (Int64.ofInt (cur : Int)) = Result.ok (s[cur]'hlt) :=
      sliceGet_of_toInt (int64_toInt_ofInt_nat (by omega)) hlt
    have hcond :
        ((((((s[cur]'hlt >= (97 : U8) && s[cur]'hlt <= (122 : U8)) ||
            (s[cur]'hlt >= (65 : U8) && s[cur]'hlt <= (90 : U8))) ||
            (s[cur]'hlt >= (48 : U8) && s[cur]'hlt <= (57 : U8))) ||
            s[cur]'hlt == (95 : U8))))
        = isIdentContByte (s[cur]'hlt) := by
      unfold isIdentContByte isIdentStartByte
      cases (s[cur]'hlt >= (97 : U8) && s[cur]'hlt <= (122 : U8)) <;>
      cases (s[cur]'hlt >= (65 : U8) && s[cur]'hlt <= (90 : U8)) <;>
      cases (s[cur]'hlt == (95 : U8)) <;>
      cases (s[cur]'hlt >= (48 : U8) && s[cur]'hlt <= (57 : U8)) <;> rfl
    rw [rangeLoopNat]
    dsimp only
    rw [hget, result_bind_ok]
    rw [hcond, array_toList_drop_eq_cons s cur hlt]
    unfold isSafeIdentTail
    cases hc : isIdentContByte (s[cur]'hlt)
    · simp [result_bind_ok, result_pure]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, result_bind_ok, result_pure]
      have hinc : (cur : Int) + 1 = ((cur + 1 : Nat) : Int) := by omega
      rw [hinc]
      exact ih (cur + 1) (by omega)

private theorem dialect_is_safe_ident_exact_aux (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    dialect_is_safe_ident s = Result.ok (isSafeIdentSpec s) := by
  unfold dialect_is_safe_ident isSafeIdentSpec
  rw [sliceLen_ok s hmax, result_bind_ok]
  dsimp only
  cases hlist : s.toList with
  | nil =>
    have hsz : s.size = 0 := by rw [← Array.length_toList, hlist]; rfl
    simp [hsz, result_pure]
  | cons c0 cs =>
    have hsz : s.size = cs.length + 1 := by rw [← Array.length_toList, hlist]; rfl
    have hne0 : (Int64.ofInt (s.size : Int) == (0 : I64)) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have h1 := congrArg Int64.toInt heq
      rw [int64_toInt_ofInt_nat hmax] at h1
      have h0 : (0 : I64).toInt = 0 := rfl
      omega
    have hget0 : sliceGet s (0 : I64) = Result.ok c0 := by
      have hlt : 0 < s.size := by omega
      have hg := sliceGet_of_toInt (s := s) (idx := (0 : I64)) (idxN := 0) rfl hlt
      have heq0 : s[0]'hlt = c0 := by
        have htl : s.toList[0]'(by rw [hlist]; simp) = c0 := by simp [hlist]
        simpa [Array.getElem_toList] using htl
      rw [heq0] at hg
      exact hg
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    rw [hget0, result_bind_ok]
    have hstart :
        ((((c0 >= (97 : U8) && c0 <= (122 : U8)) ||
          (c0 >= (65 : U8) && c0 <= (90 : U8))) || c0 == (95 : U8))) = isIdentStartByte c0 := rfl
    rw [hstart]
    cases hc0 : isIdentStartByte c0
    · simp [result_pure]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      rw [result_bind_ok]
      unfold rangeLoop
      have h1to : (1 : I64).toInt = 1 := rfl
      rw [h1to, int64_toInt_ofInt_nat hmax]
      by_cases h1lt : (1 : Int) < (s.size : Int)
      · simp only [h1lt, ↓reduceIte]
        have hrem : ((s.size : Int) - 1).toNat = cs.length := by omega
        rw [hrem]
        have hloop := rangeLoopNat_is_safe_ident s c0 hmax cs.length 1 (by omega)
        have hdrop1 : s.toList.drop 1 = cs := by rw [hlist]; rfl
        rw [hdrop1] at hloop
        have h1eq : (1 : Int) = ((1 : Nat) : Int) := rfl
        rw [h1eq, hloop]
        cases isSafeIdentTail cs <;> simp [result_bind_ok, result_pure]
      · have hcs : cs = [] := by
          cases cs with
          | nil => rfl
          | cons _ _ => simp at hsz; omega
        simp [h1lt, hcs, isSafeIdentTail, result_bind_ok, result_pure]

private theorem rangeLoopNat_quote_always (s : OdinString) (q : U8)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    ∀ (k cur : Nat) (acc : List U8),
      cur + k = s.size →
      rangeLoopNat (ρ := OdinString) (cur : Int) k (acc.toArray, #[q])
        (fun (i : I64) (__bst_16 : (OdinString × OdinString)) => do
          let (__bst_16_b, __bst_16_ch) := __bst_16
          let mut b : OdinString := __bst_16_b
          let mut ch : OdinString := __bst_16_ch
          let __init_17 : U8 := (← sliceGet (s) (i))
          let mut c : U8 := __init_17
          if (c == (← sliceGet (ch) ((0 : I64)))) then do
            b := b ++ (ch)
          b := b.push (c)
          return LoopStep.cont (b, ch))
      = Result.ok (.done ((acc ++ escapeQuoteBytes q (s.toList.drop cur)).toArray, #[q])) := by
  intro k
  induction k with
  | zero =>
    intro cur acc hcur
    have hge : ¬ cur < s.size := by omega
    rw [array_toList_drop_ge_nil s cur hge]
    simp [rangeLoopNat, escapeQuoteBytes]
  | succ k' ih =>
    intro cur acc hcur
    have hlt : cur < s.size := by omega
    have hget : sliceGet s (Int64.ofInt (cur : Int)) = Result.ok (s[cur]'hlt) :=
      sliceGet_of_toInt (int64_toInt_ofInt_nat (by omega)) hlt
    have hqget : sliceGet #[q] (0 : I64) = Result.ok q :=
      sliceGet_of_toInt (s := #[q]) (idx := (0 : I64)) (idxN := 0) rfl (by simp)
    rw [rangeLoopNat]
    dsimp only
    rw [hget, result_bind_ok]
    rw [hqget, result_bind_ok]
    rw [array_toList_drop_eq_cons s cur hlt]
    unfold escapeQuoteBytes
    have hinc : (cur : Int) + 1 = ((cur + 1 : Nat) : Int) := by omega
    rw [hinc]
    cases (s[cur]'hlt == q)
    · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
      rw [toArray_push_eq]
      have hih := ih (cur + 1) (acc ++ [s[cur]'hlt]) (by omega)
      dsimp only at hih
      simp only [result_pure] at hih
      rw [hih]
      simp [List.append_assoc]
    · simp only [↓reduceIte, result_bind_ok, result_pure]
      have happ : (acc.toArray ++ #[q]).push (s[cur]'hlt) = (acc ++ [q, s[cur]'hlt]).toArray := by
        have h1 : acc.toArray ++ #[q] = (acc ++ [q]).toArray := toArray_append_eq acc [q]
        rw [h1, toArray_push_eq]
        simp [List.append_assoc]
      rw [happ]
      have hih := ih (cur + 1) (acc ++ [q, s[cur]'hlt]) (by omega)
      dsimp only at hih
      simp only [result_pure] at hih
      rw [hih]
      simp [List.append_assoc]

private theorem dialect_quote_ident_always_exact_aux (s : OdinString) (d : dialect_Dialect)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    dialect_quote_ident_always s d = Result.ok (quoteIdentAlwaysSpec s d) := by
  unfold dialect_quote_ident_always quoteIdentAlwaysSpec
  rw [dialect_quote_char_exact.1 d, quoteCharSpec_eq_byte d, result_bind_ok]
  dsimp only
  rw [sliceLen_ok s hmax, result_bind_ok]
  simp only [Array.empty_append]
  unfold rangeLoop
  have h0 : (0 : I64).toInt = 0 := rfl
  rw [h0, int64_toInt_ofInt_nat hmax]
  by_cases hpos : (0 : Int) < (s.size : Int)
  · simp only [hpos, ↓reduceIte]
    have hsub0 : ((s.size : Int) - 0).toNat = s.size := by omega
    rw [hsub0]
    have h0n : (0 : Int) = ((0 : Nat) : Int) := rfl
    rw [h0n]
    have hloop := rangeLoopNat_quote_always s (quoteCharByte d) hmax s.size 0 [quoteCharByte d] (by omega)
    rw [hloop]
    simp only [result_bind_ok, result_pure, List.drop_zero]
    congr 1
    have hqarr : #[quoteCharByte d] = [quoteCharByte d].toArray := rfl
    rw [hqarr, toArray_append_eq]
    simp [List.cons_append]
  · have hsz0 : s.size = 0 := by omega
    have hnil : s.toList = [] := by
      cases h : s.toList with
      | nil => rfl
      | cons _ _ => have := Array.length_toList (xs := s); rw [h] at this; simp at this; omega
    simp only [hpos, ↓reduceIte, hnil, escapeQuoteBytes, result_bind_ok, result_pure]
    congr 1

private theorem dialect_quote_ident_exact_aux (s : OdinString) (d : dialect_Dialect)
    (ha : isAsciiStr s) (hmax : (s.size : Int) ≤ i64MaxInt) :
    dialect_quote_ident s d = .ok (quoteIdentSpec s d) := by
  unfold dialect_quote_ident quoteIdentSpec
  rw [dialect_is_safe_ident_exact_aux s hmax]
  simp only [result_bind_ok, result_pure]
  cases hsafe : isSafeIdentSpec s
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact dialect_quote_ident_always_exact_aux s d hmax
  · simp only [↓reduceIte, Bool.true_and]
    rw [dialect_is_reserved_exact_aux s ha]
    simp only [result_bind_ok]
    cases hres : isReservedSpec s
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact dialect_quote_ident_always_exact_aux s d hmax

private theorem renderer_quote_ident_exact_aux (s : OdinString) (d : dialect_Dialect)
    (ha : isAsciiStr s) (hmax : (s.size : Int) ≤ i64MaxInt) :
    renderer_quote_ident s d = .ok (quoteIdentSpec s d) := by
  unfold renderer_quote_ident
  rw [dialect_quote_ident_exact_aux s d ha hmax]

/-- Universal exactness & UB-freedom of `dialect.is_safe_ident`, `dialect.quote_ident_always`,
    `dialect.quote_ident`, and `renderer.quote_ident` across all dialects and ASCII strings. -/
theorem dialect_and_renderer_quote_ident_exact :
    (∀ (s : OdinString) (d : dialect_Dialect),
      isAsciiStr s →
      (s.size : Int) ≤ i64MaxInt →
      dialect_quote_ident s d = .ok (quoteIdentSpec s d)) ∧
    (∀ (s : OdinString) (d : dialect_Dialect),
      isAsciiStr s →
      (s.size : Int) ≤ i64MaxInt →
      renderer_quote_ident s d = .ok (quoteIdentSpec s d)) ∧
    (∀ s : OdinString, (s.size : Int) ≤ i64MaxInt →
      dialect_is_safe_ident s = .ok (isSafeIdentSpec s)) ∧
    (∀ (s : OdinString) (d : dialect_Dialect), (s.size : Int) ≤ i64MaxInt →
      dialect_quote_ident_always s d = .ok (quoteIdentAlwaysSpec s d)) ∧
    dialect_quote_ident wSelect .SQLITE = .ok wSelectQuotedSqlite ∧
    dialect_quote_ident wSelect .MYSQL = .ok wSelectQuotedMysql ∧
    dialect_quote_ident wId .SQLITE = .ok wId := by
  refine ⟨dialect_quote_ident_exact_aux, renderer_quote_ident_exact_aux,
          dialect_is_safe_ident_exact_aux, dialect_quote_ident_always_exact_aux, ?_, ?_, ?_⟩
  · rw [dialect_quote_ident_exact_aux _ _ (isAsciiStr_of_all (by decide +kernel)) (le_i64Max_of_lt (by decide))]; decide +kernel
  · rw [dialect_quote_ident_exact_aux _ _ (isAsciiStr_of_all (by decide +kernel)) (le_i64Max_of_lt (by decide))]; decide +kernel
  · rw [dialect_quote_ident_exact_aux _ _ (isAsciiStr_of_all (by decide +kernel)) (le_i64Max_of_lt (by decide))]; decide +kernel

/-! ## 2. `uop/types.odin:split_alias` & `renderer/shared.odin`: `tcat`, `quote_table` -/

private theorem uop_split_alias_exact_aux (name : OdinString)
    (hmax : (name.size : Int) ≤ i64MaxInt) :
    uop_split_alias name = .ok (splitAliasSpec name) := by
  unfold uop_split_alias splitAliasSpec
  have hlit : (#[(32 : U8), (65 : U8), (83 : U8), (32 : U8)] : OdinString) = sSpaceAsSpace := rfl
  rw [hlit, odinStringIndex_eq name sSpaceAsSpace hmax]
  cases h : firstSubIndex name sSpaceAsSpace with
  | none =>
    simp only [bind, pure]
    have hnot : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
    simp [hnot]
  | some idx =>
    obtain ⟨hbd, _⟩ := firstSubIndex_bounds h
    have hsz4 : sSpaceAsSpace.size = 4 := rfl
    have hidx_int : (Int64.ofNat idx).toInt = (idx : Int) := int64_toInt_ofNat (by omega)
    have hge : (Int64.ofNat idx ≥ (0 : I64)) := by
      rw [int64_ge_iff, hidx_int]; change (0 : Int) ≤ (idx : Int); omega
    simp only [bind, pure, hge, ↓reduceIte]
    have hsub1 : sliceSub name (0 : I64) (Int64.ofNat idx) = .ok (name.extract 0 idx) :=
      sliceSub_ok_toInt name _ _ 0 idx rfl hidx_int (Nat.zero_le _) (by omega)
    have hidx4 : (Int64.ofNat idx + (4 : I64)).toInt = ((idx + 4 : Nat) : Int) :=
      int64_add_nat (a := idx) (b := 4) (by omega)
    rw [sliceLen_ok name hmax]
    have hsub2 : sliceSub name (Int64.ofNat idx + (4 : I64)) (Int64.ofInt (name.size : Int)) =
        .ok (name.extract (idx + 4) name.size) :=
      sliceSub_ok_toInt name _ _ (idx + 4) name.size hidx4 (int64_toInt_ofInt_nat hmax) (by omega) (Nat.le_refl _)
    rw [hsub1]
    dsimp only
    rw [hsub2]

/-- Universal exactness, UB-freedom, and exact reconstruction law of `uop.split_alias`
    (plus lowercase `" as "` non-splitting witness). -/
theorem uop_split_alias_exact_and_laws :
    (∀ name : OdinString, (name.size : Int) ≤ i64MaxInt →
      uop_split_alias name = .ok (splitAliasSpec name)) ∧
    (∀ name body alias : OdinString,
      (name.size : Int) ≤ i64MaxInt →
      uop_split_alias name = .ok (body, alias) →
      (firstSubIndex name sSpaceAsSpace = none → body = name ∧ alias = #[]) ∧
      (∀ idx, firstSubIndex name sSpaceAsSpace = some idx →
        body ++ sSpaceAsSpace ++ alias = name)) ∧
    uop_split_alias wUsersAsU = .ok (#[(117 : U8), (115 : U8), (101 : U8), (114 : U8), (115 : U8)], wU) ∧
    uop_split_alias wLowerAs = .ok (wLowerAs, #[]) := by
  refine ⟨uop_split_alias_exact_aux, ?_, ?_, ?_⟩
  · intro name body alias hmax heq
    rw [uop_split_alias_exact_aux name hmax] at heq
    injection heq with hsp
    unfold splitAliasSpec at hsp
    constructor
    · intro hnone
      rw [hnone] at hsp
      injection hsp with hb ha
      exact ⟨hb.symm, ha.symm⟩
    · intro idx hsome
      rw [hsome] at hsp
      injection hsp with hb ha
      rw [← hb, ← ha]
      obtain ⟨hbd, hm⟩ := firstSubIndex_bounds hsome
      have hsz4 : sSpaceAsSpace.size = 4 := rfl
      have hmatch := odinStringMatchAt_getElem (by omega) (by omega) (hm (by omega))
      have hmid : name.extract idx (idx + 4) = sSpaceAsSpace := by
        apply Array.ext
        · simp [Array.size_extract, hsz4]; omega
        · intro j hj1 hj2
          rw [Array.getElem_extract]
          exact hmatch j (by omega)
      rw [← hmid]
      have h1 : name.extract 0 idx ++ name.extract idx (idx + 4) = name.extract 0 (idx + 4) := by
        apply Array.ext
        · simp [Array.size_extract]
        · intro i hi1 hi2
          rw [Array.getElem_append]
          have hsz : (name.extract 0 idx).size = idx := by simp [Array.size_extract]; omega
          by_cases hilt : i < (name.extract 0 idx).size
          · simp only [hilt, ↓reduceDIte, Array.getElem_extract, Nat.zero_add]
          · simp only [hilt, ↓reduceDIte, Array.getElem_extract]
            congr 1; omega
      rw [h1]
      exact array_extract_split name (idx + 4) (by omega)
  · rw [uop_split_alias_exact_aux _ (le_i64Max_of_lt (by decide))]; decide +kernel
  · rw [uop_split_alias_exact_aux _ (le_i64Max_of_lt (by decide))]; decide +kernel

private theorem splitAliasSpec_props (s : OdinString) :
    (splitAliasSpec s).1.size ≤ s.size ∧
    (splitAliasSpec s).2.size ≤ s.size ∧
    ((splitAliasSpec s).2 = #[] ∨ (splitAliasSpec s).1.size + 4 + (splitAliasSpec s).2.size = s.size) ∧
    (isAsciiStr s → isAsciiStr (splitAliasSpec s).1 ∧ isAsciiStr (splitAliasSpec s).2) := by
  unfold splitAliasSpec
  cases h : firstSubIndex s sSpaceAsSpace with
  | none =>
    refine ⟨Nat.le_refl _, by simp, Or.inl rfl, fun ha => ⟨ha, fun i hi => by simp at hi⟩⟩
  | some idx =>
    obtain ⟨hbd, _⟩ := firstSubIndex_bounds h
    have hsz4 : sSpaceAsSpace.size = 4 := rfl
    refine ⟨?_, ?_, Or.inr ?_, fun ha => ⟨isAsciiStr_extract ha _ _, isAsciiStr_extract ha _ _⟩⟩
    · simp [Array.size_extract]; omega
    · simp [Array.size_extract]
    · simp [Array.size_extract]; omega

private theorem renderer_is_valid_func_ident_exact_aux (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    renderer_is_valid_func_ident s = Result.ok (isSafeIdentSpec s) := by
  unfold renderer_is_valid_func_ident isSafeIdentSpec
  rw [sliceLen_ok s hmax, result_bind_ok]
  dsimp only
  cases hlist : s.toList with
  | nil =>
    have hsz : s.size = 0 := by rw [← Array.length_toList, hlist]; rfl
    simp [hsz, result_pure]
  | cons c0 cs =>
    have hsz : s.size = cs.length + 1 := by rw [← Array.length_toList, hlist]; rfl
    have hne0 : (Int64.ofInt (s.size : Int) == (0 : I64)) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have h1 := congrArg Int64.toInt heq
      rw [int64_toInt_ofInt_nat hmax] at h1
      have h0 : (0 : I64).toInt = 0 := rfl
      omega
    have hget0 : sliceGet s (0 : I64) = Result.ok c0 := by
      have hlt : 0 < s.size := by omega
      have hg := sliceGet_of_toInt (s := s) (idx := (0 : I64)) (idxN := 0) rfl hlt
      have heq0 : s[0]'hlt = c0 := by
        have htl : s.toList[0]'(by rw [hlist]; simp) = c0 := by simp [hlist]
        simpa [Array.getElem_toList] using htl
      rw [heq0] at hg
      exact hg
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    rw [hget0, result_bind_ok]
    have hstart :
        ((((c0 >= (97 : U8) && c0 <= (122 : U8)) ||
          (c0 >= (65 : U8) && c0 <= (90 : U8))) || c0 == (95 : U8))) = isIdentStartByte c0 := rfl
    rw [hstart]
    cases hc0 : isIdentStartByte c0
    · simp [result_pure]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      rw [result_bind_ok]
      unfold rangeLoop
      have h1to : (1 : I64).toInt = 1 := rfl
      rw [h1to, int64_toInt_ofInt_nat hmax]
      by_cases h1lt : (1 : Int) < (s.size : Int)
      · simp only [h1lt, ↓reduceIte]
        have hrem : ((s.size : Int) - 1).toNat = cs.length := by omega
        rw [hrem]
        have hloop := rangeLoopNat_is_safe_ident s c0 hmax cs.length 1 (by omega)
        have hdrop1 : s.toList.drop 1 = cs := by rw [hlist]; rfl
        rw [hdrop1] at hloop
        have h1eq : (1 : Int) = ((1 : Nat) : Int) := rfl
        rw [h1eq, hloop]
        cases isSafeIdentTail cs <;> simp [result_bind_ok, result_pure]
      · have hcs : cs = [] := by
          cases cs with
          | nil => rfl
          | cons _ _ => simp at hsz; omega
        simp [h1lt, hcs, isSafeIdentTail, result_bind_ok, result_pure]

private def tableFuncCond : (I64 × OdinString × I64 × OdinBool × I64 × OdinString) → Result Bool :=
  fun (__cst_39 : (I64 × OdinString × I64 × OdinBool × I64 × OdinString)) => do
    let (_, _, i, _, _, trimmed) := __cst_39
    pure ((i < (← sliceLen (trimmed))))

private def tableFuncBody :
    (I64 × OdinString × I64 × OdinBool × I64 × OdinString) →
      Result (LoopStep (I64 × OdinString × I64 × OdinBool × I64 × OdinString) OdinBool) :=
  fun (__bst_40 : (I64 × OdinString × I64 × OdinBool × I64 × OdinString)) => do
    let (__bst_40_depth, __bst_40_head, __bst_40_i, __bst_40_in_str, __bst_40_lp, __bst_40_trimmed) := __bst_40
    let mut depth : I64 := __bst_40_depth
    let mut head : OdinString := __bst_40_head
    let mut i : I64 := __bst_40_i
    let mut in_str : OdinBool := __bst_40_in_str
    let mut lp : I64 := __bst_40_lp
    let mut trimmed : OdinString := __bst_40_trimmed
    let __init_41 : U8 := (← sliceGet (trimmed) (i))
    let mut c : U8 := __init_41
    if in_str then do
      if (c == (39 : U8)) then do
        if (← (if ((i + (1 : I64)) < (← sliceLen (trimmed))) then (do pure (((← sliceGet (trimmed) ((i + (1 : I64)))) == (39 : U8)))) else pure false)) then do
          let __asgn_42 : I64 := (1 : I64)
          let __upd_43 : I64 := (i + __asgn_42)
          i := __upd_43
          let __asgn_44 : I64 := (1 : I64)
          let __upd_45 : I64 := (i + __asgn_44)
          i := __upd_45
          return LoopStep.cont (depth, head, i, in_str, lp, trimmed)
        let __asgn_46 : OdinBool := false
        in_str := __asgn_46
      let __asgn_47 : I64 := (1 : I64)
      let __upd_48 : I64 := (i + __asgn_47)
      i := __upd_48
      return LoopStep.cont (depth, head, i, in_str, lp, trimmed)
    if (c == (39 : U8)) then do
      let __asgn_49 : OdinBool := true
      in_str := __asgn_49
      let __asgn_50 : I64 := (1 : I64)
      let __upd_51 : I64 := (i + __asgn_50)
      i := __upd_51
      return LoopStep.cont (depth, head, i, in_str, lp, trimmed)
    if (c == (59 : U8)) then do
      return LoopStep.ret (false)
    if (← (if (← (if (c == (45 : U8)) then (do pure (decide (((i + (1 : I64)) < (← sliceLen (trimmed)))))) else pure false)) then (do pure (((← sliceGet (trimmed) ((i + (1 : I64)))) == (45 : U8)))) else pure false)) then do
      return LoopStep.ret (false)
    if (← (if (← (if (c == (47 : U8)) then (do pure (decide (((i + (1 : I64)) < (← sliceLen (trimmed)))))) else pure false)) then (do pure (((← sliceGet (trimmed) ((i + (1 : I64)))) == (42 : U8)))) else pure false)) then do
      return LoopStep.ret (false)
    if (c == (40 : U8)) then do
      let __asgn_52 : I64 := (1 : I64)
      let __upd_53 : I64 := (depth + __asgn_52)
      depth := __upd_53
    else do
      if (c == (41 : U8)) then do
        let __asgn_54 : I64 := (1 : I64)
        let __upd_55 : I64 := (depth - __asgn_54)
        depth := __upd_55
        if (← (if (depth < (0 : I64)) then pure true else (do pure (((← (if (depth == (0 : I64)) then (do pure ((i != ((← sliceLen (trimmed)) - (1 : I64))))) else pure false))))))) then do
          return LoopStep.ret (false)
    let __asgn_56 : I64 := (1 : I64)
    let __upd_57 : I64 := (i + __asgn_56)
    i := __upd_57
    return LoopStep.cont (depth, head, i, in_str, lp, trimmed)

private theorem lookahead2_cond_ok (s : OdinString) (i : Nat) (c b1 : U8)
    (hmax : (s.size : Int) ≤ i64MaxInt) (hilt : i < s.size) :
    (if (c == b1) then (do pure (decide ((Int64.ofNat i + (1 : I64) < (← sliceLen s))))) else pure false)
    = .ok ((c == b1) && decide (i + 1 < s.size)) := by
  by_cases hc : (c == b1) = true
  · have hlen : sliceLen s = .ok (Int64.ofNat s.size) := sliceLen_ok s hmax
    have hi1 : Int64.ofNat i + (1 : I64) = Int64.ofNat (i + 1) := int64_add_one_nat (by omega)
    simp only [hc, ↓reduceIte, Bool.true_and, hlen, hi1, result_bind_ok, result_pure]
    congr 1
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact int64_ofNat_lt_iff (by omega) hmax)
  · simp [hc, result_pure]

private theorem lookahead2_byte_ok (s : OdinString) (i : Nat) (c b1 b2 : U8)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    (if ((c == b1) && decide (i + 1 < s.size)) then
       (do pure ((← sliceGet s (Int64.ofNat i + (1 : I64))) == b2))
     else pure false)
    = .ok ((c == b1) && (if h2 : i + 1 < s.size then s[i + 1] == b2 else false)) := by
  by_cases hc : (c == b1) = true
  · by_cases hilt2 : i + 1 < s.size
    · have hi1 : Int64.ofNat i + (1 : I64) = Int64.ofNat (i + 1) := int64_add_one_nat (by omega)
      have hget2 : sliceGet s (Int64.ofNat (i + 1)) = .ok (s[i + 1]'hilt2) :=
        sliceGet_of_toInt (int64_toInt_ofNat (by omega)) hilt2
      simp only [hc, hilt2, decide_true, Bool.true_and, ↓reduceIte, ↓reduceDIte, hi1, hget2, result_bind_ok, result_pure]
    · simp only [hc, hilt2, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, result_pure]
  · simp only [hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, result_pure]

private theorem whileLoop_tableFunc_exact
    (trimmed head : OdinString) (lp : I64)
    (hmax : (trimmed.size : Int) ≤ i64MaxInt) (hpos : 0 < trimmed.size) :
    ∀ (fuel i depth : Nat) (inStr : Bool),
      i ≤ trimmed.size →
      depth ≤ i →
      trimmed.size - i + 1 ≤ fuel →
      (do
        match ← whileLoop fuel tableFuncCond tableFuncBody
            (Int64.ofNat depth, head, Int64.ofNat i, inStr, lp, trimmed) with
        | .ret __lret_58 => return __lret_58
        | .done __ldone_59 => do
          let (__ldone_59_depth, __ldone_59_head, __ldone_59_i, __ldone_59_in_str, __ldone_59_lp, __ldone_59_trimmed) := __ldone_59
          let depth : I64 := __ldone_59_depth
          let in_str : OdinBool := __ldone_59_in_str
          return ((!(in_str)) && (depth == (0 : I64))))
      = .ok (scanTableFuncArgs trimmed i depth inStr) := by
  intro fuel
  induction fuel with
  | zero => intro i depth inStr hi hd hfuel; omega
  | succ f ih =>
    intro i depth inStr hi hd hfuel
    have hlen : sliceLen trimmed = .ok (Int64.ofNat trimmed.size) := sliceLen_ok trimmed hmax
    have hcond : tableFuncCond (Int64.ofNat depth, head, Int64.ofNat i, inStr, lp, trimmed) =
        .ok (decide (i < trimmed.size)) := by
      simp only [tableFuncCond]
      rw [hlen, result_bind_ok]
      congr 1
      exact Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]
        exact int64_ofNat_lt_iff (by omega) hmax)
    unfold whileLoop
    rw [hcond, result_bind_ok]
    by_cases hilt : i < trimmed.size
    · simp only [decide_eq_true hilt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hget : sliceGet trimmed (Int64.ofNat i) = .ok (trimmed[i]'hilt) :=
        sliceGet_of_toInt (int64_toInt_ofNat (by omega)) hilt
      have hi1 : Int64.ofNat i + (1 : I64) = Int64.ofNat (i + 1) := int64_add_one_nat (by omega)
      conv => rhs; unfold scanTableFuncArgs
      simp only [hilt, ↓reduceDIte]
      unfold tableFuncBody
      dsimp only
      rw [hget, result_bind_ok]
      cases inStr with
      | true =>
        simp only [↓reduceIte]
        by_cases hq : (trimmed[i]'hilt == (39 : U8)) = true
        · simp only [hq, ↓reduceIte, hi1, hlen, result_bind_ok]
          by_cases hilt2 : i + 1 < trimmed.size
          · have hlt2 : Int64.ofNat (i + 1) < Int64.ofNat trimmed.size :=
              (int64_ofNat_lt_iff (by omega) hmax).mpr hilt2
            have hget2 : sliceGet trimmed (Int64.ofNat (i + 1)) = .ok (trimmed[i + 1]'hilt2) :=
              sliceGet_of_toInt (int64_toInt_ofNat (by omega)) hilt2
            simp only [hilt2, hlt2, ↓reduceDIte, ↓reduceIte, hget2, result_bind_ok, result_pure]
            by_cases hq2 : (trimmed[i + 1]'hilt2 == (39 : U8)) = true
            · have hi2 : Int64.ofNat (i + 1) + (1 : I64) = Int64.ofNat (i + 2) := int64_add_one_nat (by omega)
              simp only [hq2, ↓reduceIte, hi2, result_bind_ok]
              exact ih (i + 2) depth true (by omega) (by omega) (by omega)
            · simp only [hq2, Bool.false_eq_true, ↓reduceIte, result_bind_ok]
              exact ih (i + 1) depth false (by omega) (by omega) (by omega)
          · have hnlt2 : ¬ (Int64.ofNat (i + 1) < Int64.ofNat trimmed.size) :=
              fun h => hilt2 ((int64_ofNat_lt_iff (by omega) hmax).mp h)
            simp only [hilt2, hnlt2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, result_bind_ok, result_pure]
            exact ih (i + 1) depth false (by omega) (by omega) (by omega)
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, hi1, result_bind_ok, result_pure]
          exact ih (i + 1) depth true (by omega) (by omega) (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hq : (trimmed[i]'hilt == (39 : U8)) = true
        · simp only [hq, ↓reduceIte, hi1, result_bind_ok, result_pure]
          exact ih (i + 1) depth true (by omega) (by omega) (by omega)
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
          by_cases hsc : (trimmed[i]'hilt == (59 : U8)) = true
          · simp [hsc, result_bind_ok, result_pure]
          · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
            rw [lookahead2_cond_ok trimmed i (trimmed[i]'hilt) (45 : U8) hmax hilt, result_bind_ok]
            rw [lookahead2_byte_ok trimmed i (trimmed[i]'hilt) (45 : U8) (45 : U8) hmax, result_bind_ok]
            by_cases hdm : ((trimmed[i]'hilt == (45 : U8)) && (if h2 : i + 1 < trimmed.size then trimmed[i + 1] == (45 : U8) else false)) = true
            · simp [hdm, result_bind_ok, result_pure]
            · simp only [hdm, Bool.false_eq_true, ↓reduceIte]
              rw [lookahead2_cond_ok trimmed i (trimmed[i]'hilt) (47 : U8) hmax hilt, result_bind_ok]
              rw [lookahead2_byte_ok trimmed i (trimmed[i]'hilt) (47 : U8) (42 : U8) hmax, result_bind_ok]
              by_cases hsm : ((trimmed[i]'hilt == (47 : U8)) && (if h2 : i + 1 < trimmed.size then trimmed[i + 1] == (42 : U8) else false)) = true
              · simp [hsm, result_bind_ok, result_pure]
              · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
                by_cases hlp' : (trimmed[i]'hilt == (40 : U8)) = true
                · have hd1 : Int64.ofNat depth + (1 : I64) = Int64.ofNat (depth + 1) := int64_add_one_nat (by omega)
                  simp only [hlp', ↓reduceIte, hd1, hi1, result_bind_ok, result_pure]
                  exact ih (i + 1) (depth + 1) false (by omega) (by omega) (by omega)
                · simp only [hlp', Bool.false_eq_true, ↓reduceIte]
                  by_cases hrp : (trimmed[i]'hilt == (41 : U8)) = true
                  · simp only [hrp, ↓reduceIte]
                    cases depth with
                    | zero =>
                      simp [result_bind_ok, result_pure]
                    | succ d' =>
                      have hsub : Int64.ofNat (d' + 1) - (1 : I64) = Int64.ofNat d' :=
                        int64_sub_one_nat (by omega) (by omega)
                      have hnneg : ¬ (Int64.ofNat d' < (0 : I64)) := int64_ofNat_lt_zero_false (by omega)
                      have hdeq : (Int64.ofNat d' == (0 : I64)) = (d' == 0) :=
                        int64_ofNat_beq (by omega) (by decide)
                      have hlen1 : Int64.ofNat trimmed.size - (1 : I64) = Int64.ofNat (trimmed.size - 1) :=
                        int64_sub_one_nat hpos hmax
                      have hbne : (Int64.ofNat i != Int64.ofNat (trimmed.size - 1)) = (i != trimmed.size - 1) :=
                        int64_ofNat_bne (by omega) (by omega)
                      simp only [hsub, hnneg, ↓reduceIte, hdeq, hlen, hlen1, hbne, result_bind_ok, result_pure,
                        Nat.succ_sub_one, show (Nat.succ d' == 0) = false from rfl, Bool.false_eq_true]
                      by_cases hd0 : (d' == 0) = true
                      · simp only [hd0, ↓reduceIte, Bool.true_and]
                        by_cases hne : (i != trimmed.size - 1) = true
                        · simp [hne, result_bind_ok]
                        · simp only [hne, Bool.false_eq_true, ↓reduceIte, hi1, result_bind_ok]
                          exact ih (i + 1) d' false (by omega) (by omega) (by omega)
                      · simp only [hd0, Bool.false_eq_true, ↓reduceIte, Bool.false_and, hi1, result_bind_ok]
                        exact ih (i + 1) d' false (by omega) (by omega) (by omega)
                  · simp only [hrp, Bool.false_eq_true, ↓reduceIte, hi1, result_bind_ok, result_pure]
                    exact ih (i + 1) depth false (by omega) (by omega) (by omega)
    · simp only [decide_eq_false hilt, Bool.not_false, ↓reduceIte, result_bind_ok, result_pure]
      conv => rhs; unfold scanTableFuncArgs
      simp only [hilt, ↓reduceDIte]
      have hdeq : (Int64.ofNat depth == (0 : I64)) = (depth == 0) :=
        int64_ofNat_beq (by omega) (by decide)
      rw [hdeq]

private theorem renderer_is_single_table_func_exact_aux (fuel : Nat) (s : OdinString)
    (ha : isAsciiStr s) (hmax : (s.size : Int) ≤ i64MaxInt) (hfuel : s.size ≤ fuel) :
    renderer_is_single_table_func fuel s = .ok (isSingleTableFuncSpec s) := by
  unfold renderer_is_single_table_func isSingleTableFuncSpec
  dsimp only
  have htr_sz : (odinStringTrimSpace s).size ≤ s.size := trimSpace_size_le s
  have htr_asc : isAsciiStr (odinStringTrimSpace s) := isAsciiStr_trimSpace ha
  generalize odinStringTrimSpace s = trimmed at htr_sz htr_asc ⊢
  have htr_max : (trimmed.size : Int) ≤ i64MaxInt := by omega
  rw [odinStringIndexByte_eq trimmed (40 : U8) htr_max, result_bind_ok]
  cases hlp : firstByteIndex trimmed (40 : U8) with
  | none =>
    have hle : (-1 : I64) ≤ (0 : I64) := by decide
    simp [hle, result_bind_ok, result_pure]
  | some lp =>
    have hlp_lt : lp < trimmed.size := (firstByteIndexAux_lt hlp).1
    have hpos : 0 < trimmed.size := by omega
    have hlast_lt : trimmed.size - 1 < trimmed.size := by omega
    by_cases hlp0 : lp = 0
    · subst hlp0
      simp [result_bind_ok, result_pure]
    · have hlp_gt : ¬ (Int64.ofNat lp ≤ (0 : I64)) := by
        rw [int64_le_iff, int64_toInt_ofNat (by omega)]
        have h0 : (0 : I64).toInt = 0 := rfl; omega
      have hlen : sliceLen trimmed = .ok (Int64.ofNat trimmed.size) := sliceLen_ok trimmed htr_max
      have hlen1 : Int64.ofNat trimmed.size - (1 : I64) = Int64.ofNat (trimmed.size - 1) :=
        int64_sub_one_nat hpos htr_max
      have hget_last : sliceGet trimmed (Int64.ofNat (trimmed.size - 1)) = .ok (trimmed[trimmed.size - 1]'hlast_lt) :=
        sliceGet_of_toInt (int64_toInt_ofNat (by omega)) hlast_lt
      simp only [hlp_gt, ↓reduceIte, hlen, hlen1, hget_last, result_bind_ok, result_pure,
        beq_false_of_ne hlp0, Bool.false_eq_true, hlast_lt, ↓reduceDIte]
      by_cases hrp : (trimmed[trimmed.size - 1]'hlast_lt != (41 : U8)) = true
      · simp [hrp]
      · simp only [hrp, Bool.false_eq_true, ↓reduceIte]
        have hsub_head : sliceSub trimmed (0 : I64) (Int64.ofNat lp) = .ok (trimmed.extract 0 lp) :=
          sliceSub_ok_toInt trimmed _ _ 0 lp rfl (int64_toInt_ofNat (by omega)) (Nat.zero_le _) (by omega)
        rw [hsub_head, result_bind_ok]
        have hhead_asc : isAsciiStr (trimmed.extract 0 lp) := isAsciiStr_extract htr_asc 0 lp
        rw [odinStringToLower_ok hhead_asc, result_bind_ok]
        have hhead0_sz : (asciiToLowerStr (trimmed.extract 0 lp)).size ≤ s.size := by
          simp only [asciiToLowerStr, Array.size_map, Array.size_extract]; omega
        generalize asciiToLowerStr (trimmed.extract 0 lp) = head0 at hhead0_sz ⊢
        have hhead0_max : (head0.size : Int) ≤ i64MaxInt := by omega
        rw [odinStringLastIndexByte_eq head0 (46 : U8) hhead0_max, result_bind_ok]
        have hfinish : ∀ (head : OdinString),
            (do
              if isAllowedTableFuncHead head then pure () else return false
              match ← whileLoop fuel tableFuncCond tableFuncBody
                  ((0 : I64), head, Int64.ofNat lp, false, Int64.ofNat lp, trimmed) with
              | .ret __lret_58 => return __lret_58
              | .done __ldone_59 => do
                let (__ldone_59_depth, __ldone_59_head, __ldone_59_i, __ldone_59_in_str, __ldone_59_lp, __ldone_59_trimmed) := __ldone_59
                let depth : I64 := __ldone_59_depth
                let in_str : OdinBool := __ldone_59_in_str
                return ((!(in_str)) && (depth == (0 : I64))))
            = .ok (if !isAllowedTableFuncHead head then false else scanTableFuncArgs trimmed lp 0 false) := by
          intro head
          by_cases hall : isAllowedTableFuncHead head = true
          · simp only [hall, ↓reduceIte, Bool.not_true, Bool.false_eq_true, result_bind_ok, result_pure]
            exact whileLoop_tableFunc_exact trimmed head (Int64.ofNat lp) htr_max hpos
              fuel lp 0 false (by omega) (by omega) (by omega)
          · simp [hall, result_pure]
        cases hdot : lastByteIndex head0 (46 : U8) with
        | none =>
          have hnotge : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
          simp only [hnotge, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
          exact hfinish head0
        | some dot =>
          have hdot_lt : dot < head0.size := (lastByteIndexAux_lt hdot).1
          have hdot_int : (Int64.ofNat dot).toInt = (dot : Int) := int64_toInt_ofNat (by omega)
          have hge : Int64.ofNat dot ≥ (0 : I64) := by
            rw [int64_ge_iff, hdot_int]; change (0 : Int) ≤ (dot : Int); omega
          have hsub_pre : sliceSub head0 (0 : I64) (Int64.ofNat dot) = .ok (head0.extract 0 dot) :=
            sliceSub_ok_toInt head0 _ _ 0 dot rfl hdot_int (Nat.zero_le _) (by omega)
          have hpre_sz : ((head0.extract 0 dot).size : Int) ≤ i64MaxInt := by
            simp only [Array.size_extract]; omega
          simp only [hge, ↓reduceIte]
          rw [hsub_pre, result_bind_ok, renderer_is_valid_func_ident_exact_aux _ hpre_sz, result_bind_ok]
          cases hval : isSafeIdentSpec (head0.extract 0 dot) with
          | false => simp
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [sliceLen_ok head0 hhead0_max, result_bind_ok]
            have hdot1 : Int64.ofNat dot + (1 : I64) = Int64.ofNat (dot + 1) := int64_add_one_nat (by omega)
            have hsub_post : sliceSub head0 (Int64.ofNat dot + (1 : I64)) (Int64.ofInt (head0.size : Int)) =
                .ok (head0.extract (dot + 1) head0.size) := by
              rw [hdot1]
              exact sliceSub_ok_toInt head0 _ _ (dot + 1) head0.size
                (int64_toInt_ofNat (by omega)) (int64_toInt_ofInt_nat hhead0_max) (by omega) (Nat.le_refl _)
            rw [hsub_post, result_bind_ok]
            exact hfinish (head0.extract (dot + 1) head0.size)

private def safeColDefsBody (s : OdinString) : I64 → I64 → Result (LoopStep I64 OdinBool) :=
  fun (i : I64) (__bst_64 : I64) => do
    let mut depth : I64 := __bst_64
    let __init_65 : U8 := (← sliceGet (s) (i))
    let mut c : U8 := __init_65
    if ((((c == (0 : U8)) || (c == (59 : U8))) || (c == (39 : U8))) || (c == (34 : U8))) then do
      return LoopStep.ret (false)
    if (← (if (← (if (c == (45 : U8)) then (do pure (decide (((i + (1 : I64)) < (← sliceLen (s)))))) else pure false)) then (do pure (((← sliceGet (s) ((i + (1 : I64)))) == (45 : U8)))) else pure false)) then do
      return LoopStep.ret (false)
    if (← (if (← (if (c == (47 : U8)) then (do pure (decide (((i + (1 : I64)) < (← sliceLen (s)))))) else pure false)) then (do pure (((← sliceGet (s) ((i + (1 : I64)))) == (42 : U8)))) else pure false)) then do
      return LoopStep.ret (false)
    if (c == (40 : U8)) then do
      let __asgn_66 : I64 := (1 : I64)
      let __upd_67 : I64 := (depth + __asgn_66)
      depth := __upd_67
    else do
      if (c == (41 : U8)) then do
        let __asgn_68 : I64 := (1 : I64)
        let __upd_69 : I64 := (depth - __asgn_68)
        depth := __upd_69
        if (← (if (depth < (0 : I64)) then pure true else (do pure (((← (if (depth == (0 : I64)) then (do pure ((i != ((← sliceLen (s)) - (1 : I64))))) else pure false))))))) then do
          return LoopStep.ret (false)
    return LoopStep.cont depth

private theorem rangeLoopNat_safeColDefs_exact (s : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt) (hpos : 0 < s.size) :
    ∀ (rem i depth : Nat),
      i + rem = s.size →
      depth ≤ i →
      (do
        match ← rangeLoopNat (ρ := OdinBool) (i : Int) rem (Int64.ofNat depth) (safeColDefsBody s) with
        | .ret __lret_70 => return __lret_70
        | .done __ldone_71 => return (__ldone_71 == (0 : I64)))
      = .ok (scanSafeColDefs s i depth) := by
  intro rem
  induction rem with
  | zero =>
    intro i depth hsum hd
    have hge : ¬ i < s.size := by omega
    unfold rangeLoopNat
    conv => rhs; unfold scanSafeColDefs
    simp only [hge, ↓reduceDIte, result_bind_ok, result_pure]
    congr 1
    exact int64_ofNat_beq (by omega) (by decide)
  | succ k ih =>
    intro i depth hsum hd
    have hilt : i < s.size := by omega
    have hlen : sliceLen s = .ok (Int64.ofNat s.size) := sliceLen_ok s hmax
    have hget : sliceGet s (Int64.ofNat i) = .ok (s[i]'hilt) :=
      sliceGet_of_toInt (int64_toInt_ofNat (by omega)) hilt
    have hi1 : Int64.ofNat i + (1 : I64) = Int64.ofNat (i + 1) := int64_add_one_nat (by omega)
    have hinc : (i : Int) + 1 = ((i + 1 : Nat) : Int) := by omega
    have hof : Int64.ofInt (i : Int) = Int64.ofNat i := rfl
    unfold rangeLoopNat
    conv => rhs; unfold scanSafeColDefs
    simp only [hilt, ↓reduceDIte]
    rw [hof]
    have hstep : safeColDefsBody s (Int64.ofNat i) (Int64.ofNat depth) =
        (let c := s[i]'hilt
         if c == (0 : U8) || c == (59 : U8) || c == (39 : U8) || c == (34 : U8) then .ok (.ret false)
         else if c == (45 : U8) && (if h2 : i + 1 < s.size then s[i + 1] == (45 : U8) else false) then .ok (.ret false)
         else if c == (47 : U8) && (if h2 : i + 1 < s.size then s[i + 1] == (42 : U8) else false) then .ok (.ret false)
         else if c == (40 : U8) then .ok (.cont (Int64.ofNat (depth + 1)))
         else if c == (41 : U8) then
           if depth == 0 then .ok (.ret false)
           else
             let depth' := depth - 1
             if depth' == 0 && i != s.size - 1 then .ok (.ret false)
             else .ok (.cont (Int64.ofNat depth'))
         else .ok (.cont (Int64.ofNat depth))) := by
      unfold safeColDefsBody
      dsimp only
      rw [hget, result_bind_ok]
      by_cases hbad : (((s[i]'hilt == (0 : U8) || s[i]'hilt == (59 : U8)) || s[i]'hilt == (39 : U8)) || s[i]'hilt == (34 : U8)) = true
      · simp [hbad, result_pure]
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        rw [lookahead2_cond_ok s i (s[i]'hilt) (45 : U8) hmax hilt, result_bind_ok]
        rw [lookahead2_byte_ok s i (s[i]'hilt) (45 : U8) (45 : U8) hmax, result_bind_ok]
        by_cases hdm : ((s[i]'hilt == (45 : U8)) && (if h2 : i + 1 < s.size then s[i + 1] == (45 : U8) else false)) = true
        · simp [hdm, result_pure]
        · simp only [hdm, Bool.false_eq_true, ↓reduceIte]
          rw [lookahead2_cond_ok s i (s[i]'hilt) (47 : U8) hmax hilt, result_bind_ok]
          rw [lookahead2_byte_ok s i (s[i]'hilt) (47 : U8) (42 : U8) hmax, result_bind_ok]
          by_cases hsm : ((s[i]'hilt == (47 : U8)) && (if h2 : i + 1 < s.size then s[i + 1] == (42 : U8) else false)) = true
          · simp [hsm, result_pure]
          · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
            by_cases hlp' : (s[i]'hilt == (40 : U8)) = true
            · have hd1 : Int64.ofNat depth + (1 : I64) = Int64.ofNat (depth + 1) := int64_add_one_nat (by omega)
              simp only [hlp', ↓reduceIte, hd1, result_pure]
            · simp only [hlp', Bool.false_eq_true, ↓reduceIte]
              by_cases hrp : (s[i]'hilt == (41 : U8)) = true
              · simp only [hrp, ↓reduceIte]
                cases depth with
                | zero =>
                  simp [result_bind_ok, result_pure]
                | succ d' =>
                  have hsub : Int64.ofNat (d' + 1) - (1 : I64) = Int64.ofNat d' :=
                    int64_sub_one_nat (by omega) (by omega)
                  have hnneg : ¬ (Int64.ofNat d' < (0 : I64)) := int64_ofNat_lt_zero_false (by omega)
                  have hdeq : (Int64.ofNat d' == (0 : I64)) = (d' == 0) :=
                    int64_ofNat_beq (by omega) (by decide)
                  have hlen1 : Int64.ofNat s.size - (1 : I64) = Int64.ofNat (s.size - 1) :=
                    int64_sub_one_nat hpos hmax
                  have hbne : (Int64.ofNat i != Int64.ofNat (s.size - 1)) = (i != s.size - 1) :=
                    int64_ofNat_bne (by omega) (by omega)
                  simp only [hsub, hnneg, ↓reduceIte, hdeq, hlen, hlen1, hbne, result_bind_ok, result_pure,
                    Nat.succ_sub_one, show (Nat.succ d' == 0) = false from rfl, Bool.false_eq_true]
                  by_cases hd0 : (d' == 0) = true
                  · simp only [hd0, ↓reduceIte, Bool.true_and]
                    by_cases hne : (i != s.size - 1) = true
                    · simp [hne, result_bind_ok]
                    · simp [hne, result_bind_ok]
                  · simp [hd0, result_bind_ok]
              · simp [hrp, result_pure]
    rw [hstep]
    dsimp only
    by_cases hbad : (((s[i]'hilt == (0 : U8) || s[i]'hilt == (59 : U8)) || s[i]'hilt == (39 : U8)) || s[i]'hilt == (34 : U8)) = true
    · simp [hbad, result_bind_ok, result_pure]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      by_cases hdm : ((s[i]'hilt == (45 : U8)) && (if h2 : i + 1 < s.size then s[i + 1] == (45 : U8) else false)) = true
      · simp [hdm, result_bind_ok, result_pure]
      · simp only [hdm, Bool.false_eq_true, ↓reduceIte]
        by_cases hsm : ((s[i]'hilt == (47 : U8)) && (if h2 : i + 1 < s.size then s[i + 1] == (42 : U8) else false)) = true
        · simp [hsm, result_bind_ok, result_pure]
        · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
          by_cases hlp' : (s[i]'hilt == (40 : U8)) = true
          · simp only [hlp', ↓reduceIte, result_bind_ok, hinc]
            exact ih (i + 1) (depth + 1) (by omega) (by omega)
          · simp only [hlp', Bool.false_eq_true, ↓reduceIte]
            by_cases hrp : (s[i]'hilt == (41 : U8)) = true
            · simp only [hrp, ↓reduceIte]
              by_cases hd0 : (depth == 0) = true
              · simp [hd0, result_bind_ok, result_pure]
              · simp only [hd0, Bool.false_eq_true, ↓reduceIte]
                by_cases hne : ((depth - 1 == 0) && (i != s.size - 1)) = true
                · simp [hne, result_bind_ok, result_pure]
                · simp only [hne, Bool.false_eq_true, ↓reduceIte, result_bind_ok, hinc]
                  exact ih (i + 1) (depth - 1) (by omega) (by omega)
            · simp only [hrp, Bool.false_eq_true, ↓reduceIte, result_bind_ok, hinc]
              exact ih (i + 1) depth (by omega) (by omega)

private theorem renderer_is_safe_col_defs_exact_aux (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    renderer_is_safe_col_defs s = .ok (isSafeColDefsSpec s) := by
  unfold renderer_is_safe_col_defs isSafeColDefsSpec
  change (do
    if (← (if (← (if ((← sliceLen (s)) < (2 : I64)) then pure true else (do pure (((← sliceGet (s) ((0 : I64))) != (40 : U8)))))) then pure true else (do pure (((← sliceGet (s) (((← sliceLen (s)) - (1 : I64)))) != (41 : U8)))))) then do
      return false
    match ← rangeLoop ((0 : I64)) ((← sliceLen (s))) (0 : I64) (safeColDefsBody s) with
    | .ret __lret_70 => return __lret_70
    | .done __ldone_71 => return (__ldone_71 == (0 : I64))) = _
  have hlen : sliceLen s = .ok (Int64.ofNat s.size) := sliceLen_ok s hmax
  have h2eq : (2 : I64) = Int64.ofNat 2 := rfl
  have h2max : ((2 : Nat) : Int) ≤ i64MaxInt := by decide
  rw [hlen, result_bind_ok]
  by_cases h2 : 2 ≤ s.size
  · have hnlt : ¬ (Int64.ofNat s.size < (2 : I64)) := by
      rw [h2eq]
      intro h
      have := (int64_ofNat_lt_iff hmax h2max).mp h
      omega
    have hget0 : sliceGet s (0 : I64) = .ok (s[0]'(by omega)) :=
      sliceGet_of_toInt (s := s) (idx := (0 : I64)) (idxN := 0) rfl (by omega)
    have hlen1 : Int64.ofNat s.size - (1 : I64) = Int64.ofNat (s.size - 1) :=
      int64_sub_one_nat (by omega) hmax
    have hget_last : sliceGet s (Int64.ofNat (s.size - 1)) = .ok (s[s.size - 1]'(by omega)) :=
      sliceGet_of_toInt (int64_toInt_ofNat (by omega)) (by omega)
    simp only [h2, ↓reduceDIte, hnlt, ↓reduceIte, hget0, result_bind_ok, result_pure]
    by_cases hc0 : (s[0]'(by omega) != (40 : U8)) = true
    · simp [hc0, result_bind_ok]
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      rw [hlen1, hget_last, result_bind_ok]
      by_cases hcl : (s[s.size - 1]'(by omega) != (41 : U8)) = true
      · simp [hcl, result_bind_ok]
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte]
        unfold rangeLoop
        have h0 : (0 : I64).toInt = 0 := rfl
        have hpos : (0 : Int) < (s.size : Int) := by omega
        rw [h0, int64_toInt_ofNat hmax]
        simp only [hpos, ↓reduceIte]
        have hsub0 : ((s.size : Int) - 0).toNat = s.size := by omega
        rw [hsub0]
        have h0n : (0 : Int) = ((0 : Nat) : Int) := rfl
        rw [h0n]
        exact rangeLoopNat_safeColDefs_exact s hmax (by omega) s.size 0 0 (by omega) (by omega)
  · have hlt : Int64.ofNat s.size < (2 : I64) := by
      rw [h2eq]
      exact (int64_ofNat_lt_iff hmax h2max).mpr (by omega)
    simp [h2, hlt, result_bind_ok, result_pure]

private def partsWeight (ps : List OdinString) : Nat :=
  ps.foldl (fun n p => n + (2 * p.size + 3)) 0

private theorem partsWeight_append (a b : List OdinString) :
    partsWeight (a ++ b) = partsWeight a + partsWeight b := by
  unfold partsWeight
  rw [List.foldl_append]
  have hgen : ∀ (xs : List OdinString) (init : Nat),
      xs.foldl (fun n p => n + (2 * p.size + 3)) init = init + xs.foldl (fun n p => n + (2 * p.size + 3)) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x rest ih =>
      intro init
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + (2 * x.size + 3)), ih (2 * x.size + 3)]
      omega
  exact hgen b _

private theorem partsWeight_push (acc : OdinSlice OdinString) (p : OdinString) :
    partsWeight (acc.push p).toList = partsWeight acc.toList + (2 * p.size + 3) := by
  rw [Array.toList_push, partsWeight_append]
  simp [partsWeight]

private theorem joinQuotedPartsList_size_le (d : dialect_Dialect) :
    ∀ (ps : List OdinString), ps ≠ [] →
      (joinQuotedPartsList d ps).size + 1 ≤ partsWeight ps := by
  intro ps
  induction ps with
  | nil => intro h; exact absurd rfl h
  | cons p rest ih =>
    intro _
    have hp : (quoteQualifiedPartSpec p d).size ≤ 2 * p.size + 2 := by
      unfold quoteQualifiedPartSpec
      split
      · have h1 : sStar.size = 1 := rfl; omega
      · exact quoteIdentSpec_size_le p d
    cases rest with
    | nil =>
      unfold joinQuotedPartsList partsWeight
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
      omega
    | cons q qs =>
      rw [joinQuotedPartsList]
      have hrest := ih (by simp)
      have hpw : partsWeight (p :: q :: qs) = (2 * p.size + 3) + partsWeight (q :: qs) := by
        have := partsWeight_append [p] (q :: qs)
        simpa [partsWeight] using this
      have hdot : sDot.size = 1 := rfl
      simp only [Array.size_append, hdot]
      omega

private theorem odinStringSplitLoop_dot_props (s : OdinString) :
    ∀ (fuel start cur : Nat) (acc : OdinSlice OdinString),
      start ≤ cur → cur ≤ s.size →
      (∀ j (hj : j < acc.size), (acc[j]'hj).size ≤ s.size ∧ (isAsciiStr s → isAsciiStr (acc[j]'hj))) →
      let res := odinStringSplitLoop s sDot start cur acc fuel
      0 < res.size ∧
      res.size ≤ acc.size + 1 + (s.size - cur) ∧
      partsWeight res.toList ≤ partsWeight acc.toList + 3 * (s.size - start) + 3 ∧
      (∀ j (hj : j < res.size), (res[j]'hj).size ≤ s.size ∧ (isAsciiStr s → isAsciiStr (res[j]'hj))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro start cur acc hsc hcs hacc
    unfold odinStringSplitLoop
    refine ⟨by simp, by simp, ?_, ?_⟩
    · rw [partsWeight_push]
      have hex : (s.extract start s.size).size = s.size - start := by simp [Array.size_extract]
      omega
    · intro j hj
      by_cases hlt : j < acc.size
      · rw [Array.getElem_push_lt hlt]; exact hacc j hlt
      · have heq : j = acc.size := by simp at hj; omega
        subst heq
        rw [Array.getElem_push_eq]
        exact ⟨by simp [Array.size_extract], fun ha => isAsciiStr_extract ha _ _⟩
  | succ f ih =>
    intro start cur acc hsc hcs hacc
    unfold odinStringSplitLoop
    have hdot : sDot.size = 1 := rfl
    by_cases hgt : cur + sDot.size > s.size
    · simp only [hgt, ↓reduceIte]
      refine ⟨by simp, by simp, ?_, ?_⟩
      · rw [partsWeight_push]
        have hex : (s.extract start s.size).size = s.size - start := by simp [Array.size_extract]
        omega
      · intro j hj
        by_cases hlt : j < acc.size
        · rw [Array.getElem_push_lt hlt]; exact hacc j hlt
        · have heq : j = acc.size := by simp at hj; omega
          subst heq
          rw [Array.getElem_push_eq]
          exact ⟨by simp [Array.size_extract], fun ha => isAsciiStr_extract ha _ _⟩
    · simp only [hgt, ↓reduceIte]
      by_cases hm : odinStringMatchAt s sDot cur sDot.size = true
      · simp only [hm, ↓reduceIte]
        have hacc' : ∀ j (hj : j < (acc.push (s.extract start cur)).size),
            ((acc.push (s.extract start cur))[j]'hj).size ≤ s.size ∧
            (isAsciiStr s → isAsciiStr ((acc.push (s.extract start cur))[j]'hj)) := by
          intro j hj
          by_cases hlt : j < acc.size
          · rw [Array.getElem_push_lt hlt]; exact hacc j hlt
          · have heq : j = acc.size := by simp at hj; omega
            subst heq
            rw [Array.getElem_push_eq]
            exact ⟨by simp [Array.size_extract]; omega, fun ha => isAsciiStr_extract ha _ _⟩
        obtain ⟨h1, h2, h3, h4⟩ := ih (cur + sDot.size) (cur + sDot.size) (acc.push (s.extract start cur))
          (Nat.le_refl _) (by omega) hacc'
        rw [partsWeight_push] at h3
        have hex : (s.extract start cur).size = cur - start := by simp [Array.size_extract]; omega
        simp only [Array.size_push, hdot] at h1 h2 h3 h4 ⊢
        exact ⟨h1, by omega, by omega, h4⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih start (cur + 1) acc (by omega) (by omega) hacc
        exact ⟨h1, by omega, h3, h4⟩

private theorem quoteQualifiedSpec_size_le (s : OdinString) (d : dialect_Dialect) :
    (quoteQualifiedSpec s d).size ≤ 3 * s.size + 2 := by
  unfold quoteQualifiedSpec
  by_cases hst : (s == sStar) = true
  · simp only [hst, ↓reduceIte]; have h1 : sStar.size = 1 := rfl; omega
  · simp only [hst, Bool.false_eq_true, ↓reduceIte]
    by_cases hd : (!(firstSubIndex s sDot).isSome) = true
    · simp only [hd, ↓reduceIte]
      have hq := quoteIdentSpec_size_le s d
      omega
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hpos, _, hpw, _⟩ := odinStringSplitLoop_dot_props s (s.size + 1) 0 0 #[]
        (Nat.zero_le _) (Nat.zero_le _) (fun j hj => by simp at hj)
      have hne : (odinStringSplitLoop s sDot 0 0 #[] (s.size + 1)).toList ≠ [] := by
        intro hnil
        have hlen0 := congrArg List.length hnil
        rw [Array.length_toList] at hlen0
        simp only [List.length_nil] at hlen0
        omega
      have hj := joinQuotedPartsList_size_le d _ hne
      have hpw0 : partsWeight (#[] : OdinSlice OdinString).toList = 0 := rfl
      rw [hpw0, Nat.sub_zero, Nat.zero_add] at hpw
      omega

private def quoteQualifiedLoopBody (d : dialect_Dialect)
    (p : OdinString) (i : I64) (__bst_78 : (OdinString × OdinSlice OdinString)) :
    Result (LoopStep (OdinString × OdinSlice OdinString) OdinString) := do
  let (__bst_78_b, __bst_78_parts) := __bst_78
  let mut b : OdinString := __bst_78_b
  let mut parts : OdinSlice OdinString := __bst_78_parts
  if (i > (0 : I64)) then do
    b := b.push ((46 : U8))
  b := b ++ ((← (if (p == (#[(42 : U8)] : OdinString)) then (do pure ((#[(42 : U8)] : OdinString))) else (do pure ((← renderer_quote_ident (p) (d)))))))
  return LoopStep.cont (b, parts)

private theorem quoteQualifiedLoop_aux (d : dialect_Dialect) (parts : OdinSlice OdinString)
    (idx : Nat) (acc : OdinString)
    (hsz : (parts.size : Int) ≤ i64MaxInt)
    (hascii : ∀ j (hj : j < parts.size), isAsciiStr (parts[j]'hj))
    (hlen : ∀ j (hj : j < parts.size), ((parts[j]'hj).size : Int) ≤ i64MaxInt) :
    sliceLoopAux parts idx (acc, parts) (quoteQualifiedLoopBody d) =
      .ok (.done (
        match parts.toList.drop idx with
        | [] => (acc, parts)
        | x :: rest =>
          (if idx > 0 then acc ++ sDot ++ joinQuotedPartsList d (x :: rest)
           else acc ++ joinQuotedPartsList d (x :: rest), parts))) := by
  unfold sliceLoopAux
  split
  · next hi =>
    have hdrop : parts.toList.drop idx = parts[idx]'hi :: parts.toList.drop (idx + 1) :=
      array_toList_drop_eq_cons parts idx hi
    have hidx_int : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
    have hgt_iff : (Int64.ofInt (idx : Int) > (0 : I64)) ↔ idx > 0 := by
      change ((0 : I64) < Int64.ofInt (idx : Int)) ↔ idx > 0
      rw [int64_lt_iff, hidx_int]; change (0 : Int) < (idx : Int) ↔ idx > 0; omega
    have hpart : (if (parts[idx]'hi == (#[(42 : U8)] : OdinString)) then pure (#[(42 : U8)] : OdinString)
                  else renderer_quote_ident (parts[idx]'hi) d)
                 = .ok (quoteQualifiedPartSpec (parts[idx]'hi) d) := by
      unfold quoteQualifiedPartSpec
      have hst_eq : (#[(42 : U8)] : OdinString) = sStar := rfl
      rw [hst_eq]
      by_cases hst : (parts[idx]'hi == sStar) = true
      · simp [hst, result_pure]
      · simp only [hst, Bool.false_eq_true, ↓reduceIte]
        exact renderer_quote_ident_exact_aux (parts[idx]'hi) d (hascii idx hi) (hlen idx hi)
    have hstep : quoteQualifiedLoopBody d (parts[idx]'hi) (Int64.ofInt (idx : Int)) (acc, parts) =
        .ok (.cont ((if idx > 0 then acc ++ sDot else acc) ++ quoteQualifiedPartSpec (parts[idx]'hi) d, parts)) := by
      unfold quoteQualifiedLoopBody
      dsimp only
      by_cases hpos : idx > 0
      · have hgt : Int64.ofInt (idx : Int) > (0 : I64) := hgt_iff.mpr hpos
        simp only [hpos, hgt, ↓reduceIte]
        change (do let x ← (if (parts[idx]'hi == (#[(42 : U8)] : OdinString)) then pure (#[(42 : U8)] : OdinString)
                            else renderer_quote_ident (parts[idx]'hi) d)
                   pure (LoopStep.cont (acc.push (46 : U8) ++ x, parts))) = _
        rw [hpart, result_bind_ok, result_pure, array_push_eq_append]
        rfl
      · have hngt : ¬ (Int64.ofInt (idx : Int) > (0 : I64)) := fun h => hpos (hgt_iff.mp h)
        simp only [hpos, hngt, ↓reduceIte]
        change (do let x ← (if (parts[idx]'hi == (#[(42 : U8)] : OdinString)) then pure (#[(42 : U8)] : OdinString)
                            else renderer_quote_ident (parts[idx]'hi) d)
                   pure (LoopStep.cont (acc ++ x, parts))) = _
        rw [hpart, result_bind_ok, result_pure]
    rw [hstep, result_bind_ok]
    dsimp only
    rw [quoteQualifiedLoop_aux d parts (idx + 1) _ hsz hascii hlen, hdrop]
    cases hrest : parts.toList.drop (idx + 1) with
    | nil =>
      dsimp only
      rw [joinQuotedPartsList]
      by_cases hpos : idx > 0 <;> simp [hpos, Array.append_assoc]
    | cons y ys =>
      have hpos1 : idx + 1 > 0 := Nat.succ_pos idx
      dsimp only
      simp only [hpos1, ↓reduceIte]
      conv => rhs; rw [joinQuotedPartsList]
      by_cases hpos : idx > 0 <;> simp [hpos, Array.append_assoc]
  · next hni =>
    have hdrop : parts.toList.drop idx = [] := array_toList_drop_ge_nil parts idx hni
    rw [hdrop]
termination_by parts.size - idx

private theorem renderer_quote_qualified_exact_aux (s : OdinString) (d : dialect_Dialect)
    (ha : isAsciiStr s) (hmax : ((s.size + 1 : Nat) : Int) ≤ i64MaxInt) :
    renderer_quote_qualified s d = .ok (quoteQualifiedSpec s d) := by
  unfold renderer_quote_qualified quoteQualifiedSpec
  have hstar : (#[(42 : U8)] : OdinString) = sStar := rfl
  have hdot : (#[(46 : U8)] : OdinString) = sDot := rfl
  by_cases hst : (s == sStar) = true
  · simp [hstar, hst, result_pure]
  · simp only [hstar, hst, Bool.false_eq_true, ↓reduceIte]
    rw [hdot, odinStringContains_eq s sDot (by omega), result_bind_ok]
    by_cases hnd : (!(firstSubIndex s sDot).isSome) = true
    · simp only [hnd, ↓reduceIte]
      exact renderer_quote_ident_exact_aux s d ha (by omega)
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      have hsplit : odinStringSplit s sDot = .ok (odinStringSplitLoop s sDot 0 0 #[] (s.size + 1)) := by
        unfold odinStringSplit
        have hs1 : (sDot.size == 0) = false := rfl
        simp [hs1]
      rw [hsplit, result_bind_ok]
      obtain ⟨hpos, hpsz, _, hpel⟩ := odinStringSplitLoop_dot_props s (s.size + 1) 0 0 #[]
        (Nat.zero_le _) (Nat.zero_le _) (fun j hj => by simp at hj)
      generalize odinStringSplitLoop s sDot 0 0 #[] (s.size + 1) = parts at hpos hpsz hpel ⊢
      simp only [Array.size_empty, Nat.zero_add, Nat.sub_zero] at hpsz
      have hparts_max : (parts.size : Int) ≤ i64MaxInt := by omega
      have hparts_asc : ∀ j (hj : j < parts.size), isAsciiStr (parts[j]'hj) :=
        fun j hj => (hpel j hj).2 ha
      have hparts_len : ∀ j (hj : j < parts.size), ((parts[j]'hj).size : Int) ≤ i64MaxInt :=
        fun j hj => by have := (hpel j hj).1; omega
      have hloop : sliceLoop parts (#[], parts) (quoteQualifiedLoopBody d) =
          .ok (.done (joinQuotedPartsList d parts.toList, parts)) := by
        unfold sliceLoop
        have hnot : ¬ ((parts.size : Int) > i64MaxInt) := by omega
        simp only [hnot, ↓reduceIte]
        rw [quoteQualifiedLoop_aux d parts 0 #[] hparts_max hparts_asc hparts_len, List.drop_zero]
        cases hlist : parts.toList with
        | nil =>
          have hlen0 := congrArg List.length hlist
          rw [Array.length_toList] at hlen0
          simp only [List.length_nil] at hlen0
          omega
        | cons x rest => simp
      change (do
        match ← sliceLoop parts (#[], parts) (quoteQualifiedLoopBody d) with
        | .ret __lret_79 => return __lret_79
        | .done __ldone_80 => return __ldone_80.1) = _
      rw [hloop, result_bind_ok]
      rfl

private theorem quoteTableSpec_size_le (s : OdinString) (d : dialect_Dialect) :
    (quoteTableSpec s d).size ≤ 3 * s.size + 2 := by
  obtain ⟨hb_sz, ha_sz, hsum, _⟩ := splitAliasSpec_props s
  unfold quoteTableSpec
  cases hsp : splitAliasSpec s with
  | mk body alias =>
    rw [hsp] at hb_sz ha_sz hsum
    dsimp only at hb_sz ha_sz hsum ⊢
    by_cases htf : isSingleTableFuncSpec body = true
    · simp only [htf, ↓reduceIte]
      by_cases ha0 : (alias == #[]) = true
      · simp only [ha0, ↓reduceIte]; omega
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
        have hne : alias ≠ #[] := fun h => by rw [h] at ha0; simp at ha0
        have hsum' : body.size + 4 + alias.size = s.size := hsum.resolve_left hne
        cases hi : firstByteIndex alias (40 : U8) with
        | none =>
          have hq := quoteIdentSpec_size_le alias d
          have hsz4 : sSpaceAsSpace.size = 4 := rfl
          simp only [Array.size_append, hsz4]; omega
        | some i =>
          have hilt : i < alias.size := (firstByteIndexAux_lt hi).1
          by_cases hcd : isSafeColDefsSpec (alias.extract i alias.size) = true
          · simp only [hcd, ↓reduceIte]
            have htr := trimSpace_size_le (alias.extract 0 i)
            have hq := quoteIdentSpec_size_le (odinStringTrimSpace (alias.extract 0 i)) d
            have hsz4 : sSpaceAsSpace.size = 4 := rfl
            simp only [Array.size_append, Array.size_extract, hsz4] at htr ⊢
            omega
          · simp only [hcd, Bool.false_eq_true, ↓reduceIte]
            have hq := quoteIdentSpec_size_le alias d
            have hsz4 : sSpaceAsSpace.size = 4 := rfl
            simp only [Array.size_append, hsz4]; omega
    · simp only [htf, Bool.false_eq_true, ↓reduceIte]
      by_cases ha0 : (alias == #[]) = true
      · simp only [ha0, ↓reduceIte]
        have hq := quoteQualifiedSpec_size_le body d
        omega
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
        have hne : alias ≠ #[] := fun h => by rw [h] at ha0; simp at ha0
        have hsum' : body.size + 4 + alias.size = s.size := hsum.resolve_left hne
        have hqb := quoteQualifiedSpec_size_le body d
        have hqa := quoteIdentSpec_size_le alias d
        have hsz4 : sSpaceAsSpace.size = 4 := rfl
        simp only [Array.size_append, hsz4]; omega

private theorem renderer_quote_table_exact_aux (fuel : Nat) (s : OdinString) (d : dialect_Dialect)
    (ha : isAsciiStr s) (hmax : ((3 * s.size + 2 : Nat) : Int) ≤ i64MaxInt) (hfuel : s.size ≤ fuel) :
    renderer_quote_table fuel s d = .ok (quoteTableSpec s d) := by
  unfold renderer_quote_table quoteTableSpec
  rw [uop_split_alias_exact_aux s (by omega)]
  obtain ⟨hb_sz, ha_sz, hsum, hascii⟩ := splitAliasSpec_props s
  obtain ⟨hb_asc, ha_asc⟩ := hascii ha
  cases hsp : splitAliasSpec s with
  | mk body alias =>
    rw [hsp] at hb_sz ha_sz hsum hb_asc ha_asc
    dsimp only at hb_sz ha_sz hsum hb_asc ha_asc ⊢
    simp only [bind, pure]
    have hlit_as : (#[(32 : U8), (65 : U8), (83 : U8), (32 : U8)] : OdinString) = sSpaceAsSpace := rfl
    rw [hlit_as, renderer_is_single_table_func_exact_aux fuel body hb_asc (by omega) (by omega)]
    dsimp only
    by_cases htf : isSingleTableFuncSpec body = true
    · simp only [htf, ↓reduceIte]
      by_cases ha0 : (alias == #[]) = true
      · simp [ha0]
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
        have hne : alias ≠ #[] := fun h => by rw [h] at ha0; simp at ha0
        have hsum' : body.size + 4 + alias.size = s.size := hsum.resolve_left hne
        rw [odinStringIndexByte_eq alias (40 : U8) (by omega)]
        dsimp only
        cases hi : firstByteIndex alias (40 : U8) with
        | none =>
          have hnot : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
          simp only [hnot, ↓reduceIte, Bool.false_eq_true]
          rw [renderer_quote_ident_exact_aux alias d ha_asc (by omega)]
          dsimp only
          unfold renderer_tcat
          have hcat_sz : ((tcatSpec #[body, sSpaceAsSpace, quoteIdentSpec alias d, #[]]).size : Int) ≤ i64MaxInt := by
            rw [tcatSpec_four]
            have hq := quoteIdentSpec_size_le alias d
            have hsz4 : sSpaceAsSpace.size = 4 := rfl
            simp only [Array.size_append, Array.size_empty, hsz4]; omega
          rw [odinStringConcatenate_eq _ (le_i64Max_of_lt (by simp)) hcat_sz, tcatSpec_four]
          simp
        | some i =>
          have hilt : i < alias.size := (firstByteIndexAux_lt hi).1
          have hi_int : (Int64.ofNat i).toInt = (i : Int) := int64_toInt_ofNat (by omega)
          have hge : (Int64.ofNat i ≥ (0 : I64)) := by
            rw [int64_ge_iff, hi_int]; change (0 : Int) ≤ (i : Int); omega
          have hlen_a : sliceLen alias = .ok (Int64.ofInt (alias.size : Int)) := sliceLen_ok alias (by omega)
          have hsub1 : sliceSub alias (Int64.ofNat i) (Int64.ofInt (alias.size : Int)) =
              .ok (alias.extract i alias.size) :=
            sliceSub_ok_toInt alias _ _ i alias.size hi_int (int64_toInt_ofInt_nat (by omega)) (by omega) (Nat.le_refl _)
          have htail_max : ((alias.extract i alias.size).size : Int) ≤ i64MaxInt := by
            simp only [Array.size_extract]; omega
          simp only [hge, ↓reduceIte, hlen_a, hsub1]
          rw [renderer_is_safe_col_defs_exact_aux _ htail_max]
          dsimp only
          by_cases hcd : isSafeColDefsSpec (alias.extract i alias.size) = true
          · simp only [hcd, ↓reduceIte]
            have hsub2 : sliceSub alias (0 : I64) (Int64.ofNat i) = .ok (alias.extract 0 i) :=
              sliceSub_ok_toInt alias _ _ 0 i rfl hi_int (Nat.zero_le _) (by omega)
            rw [hsub2]
            dsimp only
            have halias'_asc : isAsciiStr (odinStringTrimSpace (alias.extract 0 i)) :=
              isAsciiStr_trimSpace (isAsciiStr_extract ha_asc 0 i)
            have halias'_sz : (odinStringTrimSpace (alias.extract 0 i)).size ≤ i := by
              have h1 := trimSpace_size_le (alias.extract 0 i)
              simp [Array.size_extract] at h1; omega
            rw [renderer_quote_ident_exact_aux _ d halias'_asc (by omega)]
            dsimp only
            unfold renderer_tcat
            have hcat_sz : ((tcatSpec #[body, sSpaceAsSpace,
                quoteIdentSpec (odinStringTrimSpace (alias.extract 0 i)) d,
                alias.extract i alias.size]).size : Int) ≤ i64MaxInt := by
              rw [tcatSpec_four]
              have hq := quoteIdentSpec_size_le (odinStringTrimSpace (alias.extract 0 i)) d
              have hsz4 : sSpaceAsSpace.size = 4 := rfl
              simp only [Array.size_append, Array.size_extract, hsz4]; omega
            rw [odinStringConcatenate_eq _ (le_i64Max_of_lt (by simp)) hcat_sz, tcatSpec_four]
          · simp only [hcd, Bool.false_eq_true, ↓reduceIte]
            rw [renderer_quote_ident_exact_aux alias d ha_asc (by omega)]
            dsimp only
            unfold renderer_tcat
            have hcat_sz : ((tcatSpec #[body, sSpaceAsSpace, quoteIdentSpec alias d, #[]]).size : Int) ≤ i64MaxInt := by
              rw [tcatSpec_four]
              have hq := quoteIdentSpec_size_le alias d
              have hsz4 : sSpaceAsSpace.size = 4 := rfl
              simp only [Array.size_append, Array.size_empty, hsz4]; omega
            rw [odinStringConcatenate_eq _ (le_i64Max_of_lt (by simp)) hcat_sz, tcatSpec_four]
            simp
    · simp only [htf, Bool.false_eq_true, ↓reduceIte]
      by_cases ha0 : (alias == #[]) = true
      · simp only [ha0, ↓reduceIte]
        rw [renderer_quote_qualified_exact_aux body d hb_asc (by omega)]
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
        have hne : alias ≠ #[] := fun h => by rw [h] at ha0; simp at ha0
        have hsum' : body.size + 4 + alias.size = s.size := hsum.resolve_left hne
        rw [renderer_quote_qualified_exact_aux body d hb_asc (by omega),
            renderer_quote_ident_exact_aux alias d ha_asc (by omega)]
        dsimp only
        unfold renderer_tcat
        have hcat_sz : ((tcatSpec #[quoteQualifiedSpec body d, sSpaceAsSpace, quoteIdentSpec alias d]).size : Int) ≤ i64MaxInt := by
          rw [tcatSpec_three]
          have hqb := quoteQualifiedSpec_size_le body d
          have hqa := quoteIdentSpec_size_le alias d
          have hsz4 : sSpaceAsSpace.size = 4 := rfl
          simp only [Array.size_append, hsz4]; omega
        rw [odinStringConcatenate_eq _ (le_i64Max_of_lt (by simp)) hcat_sz, tcatSpec_three]

/-- Universal exactness & UB-freedom of `renderer.tcat`, `renderer.is_valid_func_ident`,
    `renderer.is_single_table_func`, `renderer.is_safe_col_defs`, `renderer.quote_qualified`,
    and `renderer.quote_table` across all table-quoting paths. -/
theorem renderer_tcat_and_quote_table_exact :
    (∀ parts : OdinSlice OdinString,
      (parts.size : Int) ≤ i64MaxInt →
      ((tcatSpec parts).size : Int) ≤ i64MaxInt →
      renderer_tcat parts = .ok (tcatSpec parts)) ∧
    (∀ (fuel : Nat) (s : OdinString) (d : dialect_Dialect),
      isAsciiStr s →
      ((3 * s.size + 2 : Nat) : Int) ≤ i64MaxInt →
      s.size ≤ fuel →
      renderer_quote_table fuel s d = .ok (quoteTableSpec s d)) ∧
    (∀ s : OdinString, (s.size : Int) ≤ i64MaxInt →
      renderer_is_valid_func_ident s = .ok (isSafeIdentSpec s)) ∧
    (∀ (fuel : Nat) (s : OdinString),
      isAsciiStr s → (s.size : Int) ≤ i64MaxInt → s.size ≤ fuel →
      renderer_is_single_table_func fuel s = .ok (isSingleTableFuncSpec s)) ∧
    (∀ s : OdinString, (s.size : Int) ≤ i64MaxInt →
      renderer_is_safe_col_defs s = .ok (isSafeColDefsSpec s)) ∧
    (∀ (s : OdinString) (d : dialect_Dialect),
      isAsciiStr s → ((s.size + 1 : Nat) : Int) ≤ i64MaxInt →
      renderer_quote_qualified s d = .ok (quoteQualifiedSpec s d)) ∧
    (∀ fuel, wTableFuncAlias.size ≤ fuel →
      renderer_quote_table fuel wTableFuncAlias .SQLITE = .ok wTableFuncAliasOut) := by
  refine ⟨fun parts h1 h2 => odinStringConcatenate_eq parts h1 h2,
          renderer_quote_table_exact_aux,
          renderer_is_valid_func_ident_exact_aux,
          renderer_is_single_table_func_exact_aux,
          renderer_is_safe_col_defs_exact_aux,
          renderer_quote_qualified_exact_aux, ?_⟩
  intro fuel hfuel
  rw [renderer_quote_table_exact_aux fuel _ _ (isAsciiStr_of_all (by decide +kernel)) (le_i64Max_of_lt (by decide)) hfuel]
  decide +kernel

/-! ## 3. `runtime/sqlite/columns.odin`: `pull_query_where`, `pull_query`, `pull_query_range` -/

private def pullColsLoopBody (name : OdinString) (i : I64) (acc : OdinString) :
    Result (LoopStep OdinString OdinString) := do
  let mut cols : OdinString := acc
  if (i > (0 : I64)) then do
    cols := cols ++ sCommaSpace
  cols := cols ++ (← renderer_quote_ident name .SQLITE)
  return LoopStep.cont cols

private theorem joinQuotedColsList_size_elem {xs : List OdinString} {x : OdinString}
    (hmem : x ∈ xs) : x.size ≤ (joinQuotedColsList xs).size := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hmem
      subst hmem
      exact quoteIdentSpec_size_ge x .SQLITE
    | cons b rest' =>
      rw [joinQuotedColsList]
      simp only [Array.size_append]
      cases List.mem_cons.mp hmem with
      | inl heq =>
        subst heq
        have hq := quoteIdentSpec_size_ge x .SQLITE
        omega
      | inr htail =>
        have h := ih htail
        omega

private theorem pullColsLoop_aux (pulled : OdinSlice OdinString) (idx : Nat) (acc : OdinString)
    (hsz : (pulled.size : Int) ≤ i64MaxInt)
    (hascii : ∀ j (hj : j < pulled.size), isAsciiStr (pulled[j]'hj))
    (hlen : ∀ j (hj : j < pulled.size), ((pulled[j]'hj).size : Int) ≤ i64MaxInt) :
    sliceLoopAux pulled idx acc pullColsLoopBody =
      .ok (.done (
        match pulled.toList.drop idx with
        | [] => acc
        | x :: rest =>
          if idx > 0 then acc ++ sCommaSpace ++ joinQuotedColsList (x :: rest)
          else acc ++ joinQuotedColsList (x :: rest))) := by
  unfold sliceLoopAux
  split
  · next hi =>
    have hdrop : pulled.toList.drop idx = pulled[idx]'hi :: pulled.toList.drop (idx + 1) := by
      have hg : pulled.toList[idx]'(by simpa using hi) = pulled[idx]'hi := rfl
      rw [← hg]; exact List.drop_eq_getElem_cons (by simpa using hi)
    have hidx_int : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
    have hgt_iff : (Int64.ofInt (idx : Int) > (0 : I64)) ↔ idx > 0 := by
      change ((0 : I64) < Int64.ofInt (idx : Int)) ↔ idx > 0
      rw [int64_lt_iff, hidx_int]; change (0 : Int) < (idx : Int) ↔ idx > 0; omega
    have hq := renderer_quote_ident_exact_aux (pulled[idx]'hi) .SQLITE (hascii idx hi) (hlen idx hi)
    have hstep : pullColsLoopBody (pulled[idx]'hi) (Int64.ofInt (idx : Int)) acc =
        .ok (.cont ((if idx > 0 then acc ++ sCommaSpace else acc) ++ quoteIdentSpec (pulled[idx]'hi) .SQLITE)) := by
      unfold pullColsLoopBody
      by_cases hpos : idx > 0
      · have hgt : Int64.ofInt (idx : Int) > (0 : I64) := hgt_iff.mpr hpos
        simp [bind, pure, hpos, hgt, hq, Array.append_assoc]
      · have hngt : ¬ (Int64.ofInt (idx : Int) > (0 : I64)) := fun h => hpos (hgt_iff.mp h)
        simp [bind, pure, hpos, hngt, hq]
    rw [hstep]
    simp only [bind]
    rw [pullColsLoop_aux pulled (idx + 1) _ hsz hascii hlen, hdrop]
    cases hrest : pulled.toList.drop (idx + 1) with
    | nil =>
      dsimp only
      rw [joinQuotedColsList]
      by_cases hpos : idx > 0 <;> simp [hpos, Array.append_assoc]
    | cons y ys =>
      have hpos1 : idx + 1 > 0 := Nat.succ_pos idx
      dsimp only
      simp only [hpos1, ↓reduceIte]
      conv => rhs; rw [joinQuotedColsList]
      by_cases hpos : idx > 0 <;> simp [hpos, Array.append_assoc]
  · next hni =>
    have hge : pulled.size ≤ idx := Nat.le_of_not_lt hni
    have hdrop : pulled.toList.drop idx = [] := List.drop_eq_nil_iff.mpr (by simpa using hge)
    rw [hdrop]
termination_by pulled.size - idx

private theorem pullFromSpec_size_le (table alias : OdinString) :
    (pullFromSpec table alias).size ≤ 3 * table.size + 2 * alias.size + 8 := by
  unfold pullFromSpec
  have hqt := quoteTableSpec_size_le table .SQLITE
  have hatr := trimSpace_size_le alias
  dsimp only
  split
  · have hqa := quoteIdentSpec_size_le (odinStringTrimSpace alias) .SQLITE
    have hsz4 : sSpaceAsSpace.size = 4 := rfl
    simp only [Array.size_append, hsz4]; omega
  · omega

private theorem pull_query_where_exact_aux (fuel : Nat) (pulled : OdinSlice OdinString)
    (table alias predicate : OdinString)
    (hpulled_sz : (pulled.size : Int) ≤ i64MaxInt)
    (hpulled_ascii : ∀ j (hj : j < pulled.size), isAsciiStr (pulled[j]'hj))
    (htable_ascii : isAsciiStr table)
    (halias_ascii : isAsciiStr alias)
    (hbudget : (pullWhereSizeBudget pulled table alias predicate : Int) ≤ i64MaxInt)
    (hfuel : table.size ≤ fuel) :
    pull_query_where fuel pulled table alias predicate =
      .ok (pullQueryWhereSpec pulled table alias predicate) := by
  have hbud : (pullWhereSizeBudget pulled table alias predicate : Int) =
      ((pullColsSpec pulled).size + 3 * table.size + 2 * alias.size + predicate.size + 64 : Nat) := rfl
  have hpulled_len : ∀ j (hj : j < pulled.size), ((pulled[j]'hj).size : Int) ≤ i64MaxInt := by
    intro j hj
    have hne : pulled.size ≠ 0 := by omega
    have hmem : pulled[j]'hj ∈ pulled.toList := by
      have : pulled.toList[j]'(by simpa using hj) = pulled[j]'hj := rfl
      rw [← this]; exact List.getElem_mem _
    have hle := joinQuotedColsList_size_elem hmem
    have hcols : (pullColsSpec pulled).size = (joinQuotedColsList pulled.toList).size := by
      unfold pullColsSpec; simp [beq_false_of_ne hne]
    omega
  unfold pull_query_where pullQueryWhereSpec
  have hloop : sliceLoop pulled #[] pullColsLoopBody =
      .ok (.done (if pulled.size == 0 then #[] else joinQuotedColsList pulled.toList)) := by
    unfold sliceLoop
    have hnot : ¬ ((pulled.size : Int) > i64MaxInt) := by omega
    simp only [hnot, ↓reduceIte]
    rw [pullColsLoop_aux pulled 0 #[] hpulled_sz hpulled_ascii hpulled_len]
    rw [List.drop_zero]
    cases hlist : pulled.toList with
    | nil =>
      have h0 : pulled.size = 0 := by
        have := congrArg List.length hlist; simpa using this
      simp [h0]
    | cons x rest =>
      have hne : pulled.size ≠ 0 := by
        have := congrArg List.length hlist; simp at this; omega
      simp [beq_false_of_ne hne]
  change (do
    match ← sliceLoop pulled #[] pullColsLoopBody with
    | .ret __lret_20 => return __lret_20
    | .done __ldone_21 => do
      let mut cols : OdinString := __ldone_21
      if ((← sliceLen pulled) == (0 : I64)) then
        cols := cols ++ sStar
      let mut from_ : OdinString ← renderer_quote_table fuel table .SQLITE
      let __tup_82 ← uop_split_alias table
      let table_alias := __tup_82.2
      let a := odinStringTrimSpace alias
      if (((a != #[]) && (a != table)) && (table_alias == #[])) then
        from_ ← odinStringConcatenate #[from_, sSpaceAsSpace, ← renderer_quote_ident a .SQLITE]
      let pred := odinStringTrimSpace predicate
      if ((← sliceLen pred) == (0 : I64)) then
        return (← odinStringConcatenate #[sSelectSpace, cols, sSpaceFromSpace, from_])
      return (← odinStringConcatenate #[sSelectSpace, cols, sSpaceFromSpace, from_, sSpaceWhereSpace, pred])) = _
  rw [hloop]
  simp only [bind]
  rw [sliceLen_ok pulled hpulled_sz]
  dsimp only
  have hcols_eq :
      (if (Int64.ofInt (pulled.size : Int) == (0 : I64)) = true then
        (if (pulled.size == 0) = true then #[] else joinQuotedColsList pulled.toList) ++ sStar
      else
        if (pulled.size == 0) = true then #[] else joinQuotedColsList pulled.toList) =
      pullColsSpec pulled := by
    unfold pullColsSpec
    by_cases h0 : pulled.size = 0
    · simp [h0]
    · have hne0 : ¬ ((Int64.ofInt (pulled.size : Int) == (0 : I64)) = true) := by
        intro heq
        have h1 : Int64.ofInt (pulled.size : Int) = (0 : I64) := beq_iff_eq.mp heq
        have h2 := congrArg Int64.toInt h1
        rw [int64_toInt_ofInt_nat hpulled_sz] at h2
        change (pulled.size : Int) = 0 at h2
        omega
      simp [beq_false_of_ne h0, hne0]
  have hpred_tr_sz : (odinStringTrimSpace predicate).size ≤ predicate.size := trimSpace_size_le predicate
  have hpred_max : ((odinStringTrimSpace predicate).size : Int) ≤ i64MaxInt := by omega
  have ha_tr_sz : (odinStringTrimSpace alias).size ≤ alias.size := trimSpace_size_le alias
  have ha_tr_ascii : isAsciiStr (odinStringTrimSpace alias) := isAsciiStr_trimSpace halias_ascii
  have hfrom_sz := pullFromSpec_size_le table alias
  have hfin : ∀ (cols from_ : OdinString), cols = pullColsSpec pulled → from_ = pullFromSpec table alias →
      (do
        let pred := odinStringTrimSpace predicate
        if ((← sliceLen pred) == (0 : I64)) then
          return (← odinStringConcatenate #[sSelectSpace, cols, sSpaceFromSpace, from_])
        return (← odinStringConcatenate #[sSelectSpace, cols, sSpaceFromSpace, from_, sSpaceWhereSpace, pred])) =
      .ok (let pred := odinStringTrimSpace predicate
        if (pred.size == 0) = true then
          sSelectSpace ++ pullColsSpec pulled ++ sSpaceFromSpace ++ pullFromSpec table alias
        else
          sSelectSpace ++ pullColsSpec pulled ++ sSpaceFromSpace ++ pullFromSpec table alias ++ sSpaceWhereSpace ++ pred) := by
    intro cols from_ hc hf; subst hc; subst hf
    dsimp only
    rw [sliceLen_ok (odinStringTrimSpace predicate) hpred_max]
    simp only [bind]
    by_cases hp0 : (odinStringTrimSpace predicate).size = 0
    · have h0i : (Int64.ofInt ((0 : Nat) : Int) == (0 : I64)) = true := rfl
      simp only [hp0, beq_self_eq_true, h0i, ↓reduceIte]
      have hcat_sz : ((tcatSpec #[sSelectSpace, pullColsSpec pulled, sSpaceFromSpace, pullFromSpec table alias]).size : Int) ≤ i64MaxInt := by
        rw [tcatSpec_four]
        have h1 : sSelectSpace.size = 7 := rfl
        have h2 : sSpaceFromSpace.size = 6 := rfl
        simp only [Array.size_append, h1, h2]; omega
      rw [odinStringConcatenate_eq _ (le_i64Max_of_lt (by simp)) hcat_sz, tcatSpec_four]
    · have hne0 : ¬ ((Int64.ofInt ((odinStringTrimSpace predicate).size : Int) == (0 : I64)) = true) := by
        intro heq
        have h1 : Int64.ofInt ((odinStringTrimSpace predicate).size : Int) = (0 : I64) := beq_iff_eq.mp heq
        have h2 := congrArg Int64.toInt h1
        rw [int64_toInt_ofInt_nat hpred_max] at h2
        change ((odinStringTrimSpace predicate).size : Int) = 0 at h2
        omega
      simp only [beq_false_of_ne hp0, hne0, Bool.false_eq_true, ↓reduceIte]
      have hcat_sz : ((tcatSpec #[sSelectSpace, pullColsSpec pulled, sSpaceFromSpace,
          pullFromSpec table alias, sSpaceWhereSpace, odinStringTrimSpace predicate]).size : Int) ≤ i64MaxInt := by
        rw [tcatSpec_six]
        have h1 : sSelectSpace.size = 7 := rfl
        have h2 : sSpaceFromSpace.size = 6 := rfl
        have h3 : sSpaceWhereSpace.size = 7 := rfl
        simp only [Array.size_append, h1, h2, h3]; omega
      rw [odinStringConcatenate_eq _ (le_i64Max_of_lt (by simp)) hcat_sz, tcatSpec_six]
  have hstep_from : ∀ (cols : OdinString), cols = pullColsSpec pulled →
      (do
        let mut from_ : OdinString ← renderer_quote_table fuel table .SQLITE
        let __tup_82 ← uop_split_alias table
        let table_alias := __tup_82.2
        let a := odinStringTrimSpace alias
        if (((a != #[]) && (a != table)) && (table_alias == #[])) then
          from_ ← odinStringConcatenate #[from_, sSpaceAsSpace, ← renderer_quote_ident a .SQLITE]
        let pred := odinStringTrimSpace predicate
        if ((← sliceLen pred) == (0 : I64)) then
          return (← odinStringConcatenate #[sSelectSpace, cols, sSpaceFromSpace, from_])
        return (← odinStringConcatenate #[sSelectSpace, cols, sSpaceFromSpace, from_, sSpaceWhereSpace, pred])) =
      .ok (let pred := odinStringTrimSpace predicate
        if (pred.size == 0) = true then
          sSelectSpace ++ pullColsSpec pulled ++ sSpaceFromSpace ++ pullFromSpec table alias
        else
          sSelectSpace ++ pullColsSpec pulled ++ sSpaceFromSpace ++ pullFromSpec table alias ++ sSpaceWhereSpace ++ pred) := by
    intro cols hc; subst hc
    rw [renderer_quote_table_exact_aux fuel table .SQLITE htable_ascii (by omega) hfuel]
    simp only [bind]
    rw [uop_split_alias_exact_aux table (by omega)]
    dsimp only
    by_cases hal : (((odinStringTrimSpace alias != #[]) && (odinStringTrimSpace alias != table)) && ((splitAliasSpec table).2 == #[])) = true
    · simp only [hal, ↓reduceIte]
      rw [renderer_quote_ident_exact_aux (odinStringTrimSpace alias) .SQLITE ha_tr_ascii (by omega)]
      dsimp only
      have hqt := quoteTableSpec_size_le table .SQLITE
      have hqa := quoteIdentSpec_size_le (odinStringTrimSpace alias) .SQLITE
      have hcat_sz : ((tcatSpec #[quoteTableSpec table .SQLITE, sSpaceAsSpace, quoteIdentSpec (odinStringTrimSpace alias) .SQLITE]).size : Int) ≤ i64MaxInt := by
        rw [tcatSpec_three]
        have hsz4 : sSpaceAsSpace.size = 4 := rfl
        simp only [Array.size_append, hsz4]; omega
      rw [odinStringConcatenate_eq _ (le_i64Max_of_lt (by simp)) hcat_sz, tcatSpec_three]
      dsimp only
      exact hfin _ _ rfl (by unfold pullFromSpec; dsimp only; simp only [hal, ↓reduceIte])
    · simp only [hal, Bool.false_eq_true, ↓reduceIte]
      exact hfin _ _ rfl (by unfold pullFromSpec; dsimp only; simp only [hal, Bool.false_eq_true, ↓reduceIte])
  by_cases h0 : (Int64.ofInt (pulled.size : Int) == (0 : I64)) = true
  · simp only [h0, ↓reduceIte]
    exact hstep_from _ (by simpa [h0] using hcols_eq)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    exact hstep_from _ (by simpa [h0] using hcols_eq)

/-- Universal exactness & UB-freedom of `columns.pull_query_where` and `columns.pull_query`,
    plus universal extensional equality `pull_query = pull_query_where`. -/
theorem pull_query_where_and_pull_query_exact :
    (∀ fuel pulled table alias predicate,
      (pulled.size : Int) ≤ i64MaxInt →
      (∀ j (hj : j < pulled.size), isAsciiStr (pulled[j]'hj)) →
      isAsciiStr table →
      isAsciiStr alias →
      (pullWhereSizeBudget pulled table alias predicate : Int) ≤ i64MaxInt →
      table.size ≤ fuel →
      pull_query_where fuel pulled table alias predicate =
        .ok (pullQueryWhereSpec pulled table alias predicate)) ∧
    (∀ fuel pulled table alias narrow,
      pull_query fuel pulled table alias narrow = pull_query_where fuel pulled table alias narrow) := by
  refine ⟨pull_query_where_exact_aux, ?_⟩
  intro fuel pulled table alias narrow
  unfold pull_query
  cases pull_query_where fuel pulled table alias narrow <;> rfl

/-- Universal exactness & UB-freedom of patched `columns.pull_query_range` (parenthesizes `narrow`
    around `AND rowid BETWEEN ?1 AND ?2` and trims whitespace). -/
theorem pull_query_range_exact (fuel : Nat) (pulled : OdinSlice OdinString)
    (table alias narrow : OdinString)
    (hpulled_sz : (pulled.size : Int) ≤ i64MaxInt)
    (hpulled_ascii : ∀ j (hj : j < pulled.size), isAsciiStr (pulled[j]'hj))
    (htable_ascii : isAsciiStr table)
    (halias_ascii : isAsciiStr alias)
    (hbudget : ((pullWhereSizeBudget pulled table alias narrow + 30 : Nat) : Int) ≤ i64MaxInt)
    (hfuel : table.size ≤ fuel) :
    pull_query_range fuel pulled table alias narrow =
      .ok (pullQueryRangeSpec pulled table alias narrow) := by
  have hbud : (pullWhereSizeBudget pulled table alias narrow : Int) =
      ((pullColsSpec pulled).size + 3 * table.size + 2 * alias.size + narrow.size + 64 : Nat) := rfl
  have hn_tr_sz : (odinStringTrimSpace narrow).size ≤ narrow.size := trimSpace_size_le narrow
  have hnarrow_max : ((odinStringTrimSpace narrow).size : Int) ≤ i64MaxInt := by omega
  unfold pull_query_range pullQueryRangeSpec
  have hlit_r : (#[(114 : U8), (111 : U8), (119 : U8), (105 : U8), (100 : U8), (32 : U8), (66 : U8), (69 : U8), (84 : U8), (87 : U8), (69 : U8), (69 : U8), (78 : U8), (32 : U8), (63 : U8), (49 : U8), (32 : U8), (65 : U8), (78 : U8), (68 : U8), (32 : U8), (63 : U8), (50 : U8)] : OdinString) = sRowidBetween := rfl
  have hlit_lp : (#[(40 : U8)] : OdinString) = sLParen := rfl
  have hlit_rp : (#[(41 : U8), (32 : U8), (65 : U8), (78 : U8), (68 : U8), (32 : U8)] : OdinString) = sRParenAndSpace := rfl
  rw [hlit_r, hlit_lp, hlit_rp]
  dsimp only
  rw [sliceLen_ok (odinStringTrimSpace narrow) hnarrow_max]
  simp only [bind, pure]
  by_cases hn0 : (odinStringTrimSpace narrow).size = 0
  · simp only [hn0, beq_self_eq_true, ↓reduceIte]
    have hbud_r : (pullWhereSizeBudget pulled table alias sRowidBetween : Int) ≤ i64MaxInt := by
      unfold pullWhereSizeBudget
      have hr : sRowidBetween.size = 23 := rfl
      omega
    exact pull_query_where_exact_aux fuel pulled table alias sRowidBetween
      hpulled_sz hpulled_ascii htable_ascii halias_ascii hbud_r hfuel
  · have hne0 : ¬ ((Int64.ofInt ((odinStringTrimSpace narrow).size : Int) == (0 : I64)) = true) := by
      intro heq
      have h1 : Int64.ofInt ((odinStringTrimSpace narrow).size : Int) = (0 : I64) := beq_iff_eq.mp heq
      have h2 := congrArg Int64.toInt h1
      rw [int64_toInt_ofInt_nat hnarrow_max] at h2
      change ((odinStringTrimSpace narrow).size : Int) = 0 at h2
      omega
    simp only [beq_false_of_ne hn0, hne0, Bool.false_eq_true, ↓reduceIte]
    have hcat_sz : ((tcatSpec #[sLParen, odinStringTrimSpace narrow, sRParenAndSpace, sRowidBetween]).size : Int) ≤ i64MaxInt := by
      rw [tcatSpec_four]
      have h0 : sLParen.size = 1 := rfl
      have h1 : sRParenAndSpace.size = 6 := rfl
      have h2 : sRowidBetween.size = 23 := rfl
      simp only [Array.size_append, h0, h1, h2]; omega
    rw [odinStringConcatenate_eq _ (le_i64Max_of_lt (by simp)) hcat_sz, tcatSpec_four]
    dsimp only
    have hbud_r : (pullWhereSizeBudget pulled table alias (sLParen ++ odinStringTrimSpace narrow ++ sRParenAndSpace ++ sRowidBetween) : Int) ≤ i64MaxInt := by
      unfold pullWhereSizeBudget
      have h0 : sLParen.size = 1 := rfl
      have h1 : sRParenAndSpace.size = 6 := rfl
      have h2 : sRowidBetween.size = 23 := rfl
      simp only [Array.size_append, h0, h1, h2]; omega
    exact pull_query_where_exact_aux fuel pulled table alias (sLParen ++ odinStringTrimSpace narrow ++ sRParenAndSpace ++ sRowidBetween)
      hpulled_sz hpulled_ascii htable_ascii halias_ascii hbud_r hfuel

/-! ## 4. Structural SQL Framing Laws & Golden Witnesses -/

private theorem hasPrefix_append (p rest : OdinString) :
    odinStringHasPrefix (p ++ rest) p = true := by
  unfold odinStringHasPrefix
  rw [Bool.and_eq_true]
  constructor
  · exact decide_eq_true (by simp)
  · apply beq_iff_eq.mpr
    apply Array.ext
    · simp
    · intro i hi1 hi2
      rw [Array.getElem_extract, Array.getElem_append]
      simp [hi2]

private theorem trimSpace_sRowidBetween : odinStringTrimSpace sRowidBetween = sRowidBetween := by
  decide +kernel

private theorem trimSpace_of_paren_digit_ends (s : OdinString) (hpos : 0 < s.size)
    (h0 : s[0]'hpos = (40 : U8)) (hlast : s[s.size - 1]'(by omega) = (50 : U8)) :
    odinStringTrimSpace s = s := by
  have hlo : odinTrimLeftSpaceAux s 0 s.size = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.size ≠ 0)
    rw [hm]
    unfold odinTrimLeftSpaceAux
    simp only [hpos, ↓reduceDIte, h0, show odinIsAsciiSpace (40 : U8) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    split
    · have h2 : ∀ b1, odinIsSpace2 (40 : U8) b1 = false := fun b1 => by
        unfold odinIsSpace2
        simp only [show ((40 : U8) == (0xC2 : U8)) = false by decide, Bool.false_and]
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      split
      · have h3 : ∀ b1 b2, odinIsSpace3 (40 : U8) b1 b2 = false := fun b1 b2 => by
          unfold odinIsSpace3
          simp only [show ((40 : U8) == (0xE1 : U8)) = false by decide,
            show ((40 : U8) == (0xE2 : U8)) = false by decide,
            show ((40 : U8) == (0xE3 : U8)) = false by decide,
            Bool.false_and, Bool.or_false]
        simp only [h3, Bool.false_eq_true, ↓reduceIte]
      · rfl
    · rfl
  have hhi : odinTrimRightSpaceAux s 0 s.size s.size = s.size := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.size ≠ 0)
    conv => lhs; arg 4; rw [hm]
    unfold odinTrimRightSpaceAux
    have h0' : 0 < s.size ∧ s.size ≤ s.size := ⟨hpos, Nat.le_refl _⟩
    simp only [h0'.1, h0'.2, and_self, ↓reduceDIte, hlast,
      show odinIsAsciiSpace (50 : U8) = false by decide, Bool.false_eq_true, ↓reduceIte]
    split
    · have h2 : ∀ b0, odinIsSpace2 b0 (50 : U8) = false := fun b0 => by
        unfold odinIsSpace2
        simp only [show ((50 : U8) == (0x85 : U8)) = false by decide,
          show ((50 : U8) == (0xA0 : U8)) = false by decide, Bool.or_false, Bool.and_false]
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      split
      · have h3 : ∀ b0 b1, odinIsSpace3 b0 b1 (50 : U8) = false := fun b0 b1 => by
          unfold odinIsSpace3
          simp only [show ((50 : U8) == (0x80 : U8)) = false by decide,
            show ((50 : U8) == (0xA8 : U8)) = false by decide,
            show ((50 : U8) == (0xA9 : U8)) = false by decide,
            show ((50 : U8) == (0xAF : U8)) = false by decide,
            show ((50 : U8) == (0x9F : U8)) = false by decide,
            show decide ((50 : U8) >= (0x80 : U8)) = false by decide,
            Bool.false_and, Bool.and_false, Bool.or_false]
        simp only [h3, Bool.false_eq_true, ↓reduceIte]
      · rfl
    · rfl
  dsimp only [odinStringTrimSpace]
  rw [hlo, Nat.sub_zero, hhi]
  exact Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)

private theorem trimSpace_paren_rowid (n : OdinString) :
    odinStringTrimSpace (sLParen ++ n ++ sRParenAndSpace ++ sRowidBetween) =
      sLParen ++ n ++ sRParenAndSpace ++ sRowidBetween := by
  have h1s : sLParen.size = 1 := rfl
  have h2s : sRParenAndSpace.size = 6 := rfl
  have h3s : sRowidBetween.size = 23 := rfl
  have hsz : (sLParen ++ n ++ sRParenAndSpace ++ sRowidBetween).size = 1 + n.size + 6 + 23 := by
    simp only [Array.size_append, h1s, h2s, h3s]
  have hpos : 0 < (sLParen ++ n ++ sRParenAndSpace ++ sRowidBetween).size := by omega
  apply trimSpace_of_paren_digit_ends _ hpos
  · have ha : 0 < (sLParen ++ n ++ sRParenAndSpace).size := by simp only [Array.size_append, h1s, h2s]; omega
    have hb : 0 < (sLParen ++ n).size := by simp only [Array.size_append, h1s]; omega
    have hc : 0 < sLParen.size := by rw [h1s]; omega
    rw [Array.getElem_append_left ha, Array.getElem_append_left hb, Array.getElem_append_left hc]
    rfl
  · have hpre_sz : (sLParen ++ n ++ sRParenAndSpace).size = 1 + n.size + 6 := by
      simp only [Array.size_append, h1s, h2s]
    have hge : (sLParen ++ n ++ sRParenAndSpace).size ≤ (sLParen ++ n ++ sRParenAndSpace ++ sRowidBetween).size - 1 := by omega
    rw [Array.getElem_append_right hge]
    have hidx : (sLParen ++ n ++ sRParenAndSpace ++ sRowidBetween).size - 1 - (sLParen ++ n ++ sRParenAndSpace).size = 22 := by omega
    simp only [hidx]; rfl

/-- Universal SQL framing invariants and golden witnesses for patched `pull_query_where` and `pull_query_range`:
    1. Every generated SQL query begins with `"SELECT "`.
    2. Empty `pulled` ALWAYS generates `"SELECT * FROM ..."`.
    3. Empty/blank `alias`, `alias = table`, OR a `table` that ALREADY has an `AS` alias omits the extra `" AS <alias>"` clause!
    4. Empty/blank `predicate` omits `" WHERE "`; non-blank `predicate` appends `" WHERE " ++ trim(predicate)`.
    5. `pull_query_range` ALWAYS parenthesizes any non-blank `narrow` as `(<narrow>) AND rowid BETWEEN ?1 AND ?2` and ends with `rowid BETWEEN ?1 AND ?2`!
    6. Golden witnesses for reserved-word quoting, star projection, and empty-narrow range query. -/
theorem pull_query_structural_laws :
    (∀ fuel pulled table alias predicate sql,
      (pulled.size : Int) ≤ i64MaxInt →
      (∀ j (hj : j < pulled.size), isAsciiStr (pulled[j]'hj)) →
      isAsciiStr table → isAsciiStr alias →
      (pullWhereSizeBudget pulled table alias predicate : Int) ≤ i64MaxInt →
      table.size ≤ fuel →
      pull_query_where fuel pulled table alias predicate = .ok sql →
      odinStringHasPrefix sql sSelectSpace = true ∧
      (pulled = #[] → odinStringHasPrefix sql sSelectStarFromSpace = true) ∧
      ((odinStringTrimSpace alias = #[] ∨ odinStringTrimSpace alias = table ∨ (splitAliasSpec table).2 ≠ #[]) →
        pullFromSpec table alias = quoteTableSpec table .SQLITE) ∧
      (odinStringTrimSpace predicate = #[] → sql = sSelectSpace ++ pullColsSpec pulled ++ sSpaceFromSpace ++ pullFromSpec table alias) ∧
      (odinStringTrimSpace predicate ≠ #[] → sql = sSelectSpace ++ pullColsSpec pulled ++ sSpaceFromSpace ++ pullFromSpec table alias ++ sSpaceWhereSpace ++ odinStringTrimSpace predicate)) ∧
    (∀ fuel pulled table alias narrow sql,
      (pulled.size : Int) ≤ i64MaxInt →
      (∀ j (hj : j < pulled.size), isAsciiStr (pulled[j]'hj)) →
      isAsciiStr table → isAsciiStr alias →
      ((pullWhereSizeBudget pulled table alias narrow + 30 : Nat) : Int) ≤ i64MaxInt →
      table.size ≤ fuel →
      pull_query_range fuel pulled table alias narrow = .ok sql →
      (odinStringTrimSpace narrow = #[] →
        sql = sSelectSpace ++ pullColsSpec pulled ++ sSpaceFromSpace ++ pullFromSpec table alias ++ sSpaceWhereSpace ++ sRowidBetween) ∧
      (odinStringTrimSpace narrow ≠ #[] →
        sql = sSelectSpace ++ pullColsSpec pulled ++ sSpaceFromSpace ++ pullFromSpec table alias ++ sSpaceWhereSpace ++
              sLParen ++ odinStringTrimSpace narrow ++ sRParenAndSpace ++ sRowidBetween)) ∧
    (∀ fuel, wFrom.size ≤ fuel → pull_query_where fuel #[wId, wSelect, wOrder] wFrom wF wPredGt10 = .ok wGoldenWhere) ∧
    (∀ fuel, wT.size ≤ fuel → pull_query_where fuel #[] wT wT #[] = .ok wGoldenStar) ∧
    (∀ fuel, wT.size ≤ fuel → pull_query_range fuel #[wId] wT #[] #[] = .ok wGoldenRangeEmpty) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro fuel pulled table alias predicate sql h1 h2 h3 h4 h5 hfuel hok
    rw [pull_query_where_exact_aux fuel pulled table alias predicate h1 h2 h3 h4 h5 hfuel] at hok
    injection hok with hsql
    subst hsql
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold pullQueryWhereSpec
      dsimp only
      split
      · simpa [Array.append_assoc] using hasPrefix_append sSelectSpace
          (pullColsSpec pulled ++ sSpaceFromSpace ++ pullFromSpec table alias)
      · simpa [Array.append_assoc] using hasPrefix_append sSelectSpace
          (pullColsSpec pulled ++ sSpaceFromSpace ++ pullFromSpec table alias ++ sSpaceWhereSpace ++ odinStringTrimSpace predicate)
    · intro hp0; subst hp0
      unfold pullQueryWhereSpec pullColsSpec sSelectStarFromSpace
      simp only [Array.size_empty, beq_self_eq_true, ↓reduceIte]
      split
      · simpa [Array.append_assoc] using hasPrefix_append (sSelectSpace ++ sStar ++ sSpaceFromSpace)
          (pullFromSpec table alias)
      · simpa [Array.append_assoc] using hasPrefix_append (sSelectSpace ++ sStar ++ sSpaceFromSpace)
          (pullFromSpec table alias ++ sSpaceWhereSpace ++ odinStringTrimSpace predicate)
    · intro hor
      unfold pullFromSpec
      rcases hor with h0 | heq | hta
      · rw [h0]; simp
      · rw [heq]; simp
      · simp [beq_false_of_ne hta]
    · intro hp0
      unfold pullQueryWhereSpec; simp [hp0]
    · intro hpne
      have hsz : (odinStringTrimSpace predicate).size ≠ 0 := fun h => hpne (Array.eq_empty_of_size_eq_zero h)
      unfold pullQueryWhereSpec
      simp [beq_false_of_ne hsz]
  · intro fuel pulled table alias narrow sql h1 h2 h3 h4 h5 hfuel hok
    rw [pull_query_range_exact fuel pulled table alias narrow h1 h2 h3 h4 h5 hfuel] at hok
    injection hok with hsql
    subst hsql
    constructor
    · intro hn0
      unfold pullQueryRangeSpec pullQueryWhereSpec
      simp only [hn0, Array.size_empty, beq_self_eq_true, ↓reduceIte, trimSpace_sRowidBetween]
      have hne : (sRowidBetween.size == 0) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
    · intro hnne
      have hsz : (odinStringTrimSpace narrow).size ≠ 0 := fun h => hnne (Array.eq_empty_of_size_eq_zero h)
      unfold pullQueryRangeSpec pullQueryWhereSpec
      simp only [beq_false_of_ne hsz, Bool.false_eq_true, ↓reduceIte, trimSpace_paren_rowid]
      have hsz2 : (sLParen ++ odinStringTrimSpace narrow ++ sRParenAndSpace ++ sRowidBetween).size ≠ 0 := by
        have hr : sRowidBetween.size = 23 := rfl
        simp only [Array.size_append, hr]; omega
      simp only [beq_false_of_ne hsz2, Bool.false_eq_true, ↓reduceIte]
      simp [Array.append_assoc]
  · intro fuel hfuel
    rw [pull_query_where_exact_aux fuel _ _ _ _ (le_i64Max_of_lt (by decide))
      (fun j hj => by
        have : j = 0 ∨ j = 1 ∨ j = 2 := by simp at hj; omega
        rcases this with rfl | rfl | rfl <;> exact isAsciiStr_of_all (by simp; decide +kernel))
      (isAsciiStr_of_all (by decide +kernel)) (isAsciiStr_of_all (by decide +kernel))
      (le_i64Max_of_lt (by decide +kernel)) hfuel]
    decide +kernel
  · intro fuel hfuel
    rw [pull_query_where_exact_aux fuel _ _ _ _ (le_i64Max_of_lt (by decide))
      (fun j hj => by simp at hj)
      (isAsciiStr_of_all (by decide +kernel)) (isAsciiStr_of_all (by decide +kernel))
      (le_i64Max_of_lt (by decide +kernel)) hfuel]
    decide +kernel
  · intro fuel hfuel
    rw [pull_query_range_exact fuel _ _ _ _ (le_i64Max_of_lt (by decide))
      (fun j hj => by
        have h0 : j = 0 := by simp at hj; exact hj
        subst h0; exact isAsciiStr_of_all (by simp; decide +kernel))
      (isAsciiStr_of_all (by decide +kernel)) (isAsciiStr_of_all (by decide +kernel))
      (le_i64Max_of_lt (by decide +kernel)) hfuel]
    decide +kernel

/-! ## 5. Machine-Checked Fix-Correctness Proofs for Live TinyQuery (`columns.odin`, `dialect.odin`, `shared.odin`) -/

/-- Machine-checked fix-correctness proofs verifying all Stage 23 SQLite pull-query bugs are
    eliminated in live TinyQuery:
    1. **CRITICAL OR/AND precedence bug FIXED**: `pull_query_range` parenthesizes `narrow`.
    2. **Double `AS` clause bug FIXED**: `table = "users AS u", alias = "u"` emits `SELECT * FROM users AS u`.
    3. **Whitespace-only `alias` and `predicate` FIXED**: `"   "` is trimmed cleanly.
    4. **Unsafe / SQLi / embedded-quote identifiers FIXED**: `dialect.quote_ident` quotes unsafe identifiers and doubles embedded quotes.
    5. **Parenthesis / table-function bypass FIXED**: `renderer.quote_table` quotes `select(1)` and `t; DROP TABLE x(--` instead of passing them through raw. -/
theorem sqlite_pull_bugfixes :
    -- Fix 1: OR/AND precedence parenthesized cleanly in pull_query_range
    (∀ fuel, wT.size ≤ fuel → pull_query_range fuel #[wId] wT #[] wOrNarrow = .ok wOrRangeFixed) ∧
    -- Fix 2: No double AS clause in pull_query_where when table already carries an alias
    (∀ fuel, wUsersAsU.size ≤ fuel → pull_query_where fuel #[] wUsersAsU wU #[] = .ok wNoDoubleAsFixed) ∧
    -- Fix 3: Whitespace-only alias and predicate trimmed cleanly
    (∀ fuel, wT.size ≤ fuel → pull_query_where fuel #[] wT wThreeSpaces #[] = .ok wGoldenStar) ∧
    (∀ fuel, wT.size ≤ fuel → pull_query_where fuel #[] wT #[] wThreeSpaces = .ok wGoldenStar) ∧
    (∀ fuel, wT.size ≤ fuel → pull_query_range fuel #[wId] wT #[] wThreeSpaces = .ok wGoldenRangeEmpty) ∧
    -- Fix 4: Unsafe identifiers and embedded quotes escaped in dialect.quote_ident
    dialect_quote_ident wSpaceCol .SQLITE = .ok wSpaceColQuoted ∧
    dialect_quote_ident wQuoteCol .SQLITE = .ok wQuoteColQuoted ∧
    dialect_quote_ident wSqliCol .SQLITE = .ok wSqliColQuoted ∧
    -- Fix 5: Fake table-function / SQLi bypass blocked in renderer.quote_table
    (∀ fuel, wParenTable.size ≤ fuel → renderer_quote_table fuel wParenTable .SQLITE = .ok wParenTableQuoted) ∧
    (∀ fuel, wParenSqliTable.size ≤ fuel → renderer_quote_table fuel wParenSqliTable .SQLITE = .ok wParenSqliTableQuoted) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fuel hfuel
    rw [pull_query_range_exact fuel _ _ _ _ (le_i64Max_of_lt (by decide))
      (fun j hj => by have h0 : j = 0 := by simp at hj; exact hj
                      subst h0; exact isAsciiStr_of_all (by simp; decide +kernel))
      (isAsciiStr_of_all (by decide +kernel)) (isAsciiStr_of_all (by decide +kernel))
      (le_i64Max_of_lt (by decide +kernel)) hfuel]
    decide +kernel
  · intro fuel hfuel
    rw [pull_query_where_exact_aux fuel _ _ _ _ (le_i64Max_of_lt (by decide))
      (fun j hj => by simp at hj)
      (isAsciiStr_of_all (by decide +kernel)) (isAsciiStr_of_all (by decide +kernel))
      (le_i64Max_of_lt (by decide +kernel)) hfuel]
    decide +kernel
  · intro fuel hfuel
    rw [pull_query_where_exact_aux fuel _ _ _ _ (le_i64Max_of_lt (by decide))
      (fun j hj => by simp at hj)
      (isAsciiStr_of_all (by decide +kernel)) (isAsciiStr_of_all (by decide +kernel))
      (le_i64Max_of_lt (by decide +kernel)) hfuel]
    decide +kernel
  · intro fuel hfuel
    rw [pull_query_where_exact_aux fuel _ _ _ _ (le_i64Max_of_lt (by decide))
      (fun j hj => by simp at hj)
      (isAsciiStr_of_all (by decide +kernel)) (isAsciiStr_of_all (by decide +kernel))
      (le_i64Max_of_lt (by decide +kernel)) hfuel]
    decide +kernel
  · intro fuel hfuel
    rw [pull_query_range_exact fuel _ _ _ _ (le_i64Max_of_lt (by decide))
      (fun j hj => by have h0 : j = 0 := by simp at hj; exact hj
                      subst h0; exact isAsciiStr_of_all (by simp; decide +kernel))
      (isAsciiStr_of_all (by decide +kernel)) (isAsciiStr_of_all (by decide +kernel))
      (le_i64Max_of_lt (by decide +kernel)) hfuel]
    decide +kernel
  · rw [dialect_quote_ident_exact_aux _ _ (isAsciiStr_of_all (by decide +kernel)) (le_i64Max_of_lt (by decide))]; decide +kernel
  · rw [dialect_quote_ident_exact_aux _ _ (isAsciiStr_of_all (by decide +kernel)) (le_i64Max_of_lt (by decide))]; decide +kernel
  · rw [dialect_quote_ident_exact_aux _ _ (isAsciiStr_of_all (by decide +kernel)) (le_i64Max_of_lt (by decide))]; decide +kernel
  · intro fuel hfuel
    rw [renderer_quote_table_exact_aux fuel _ _ (isAsciiStr_of_all (by decide +kernel)) (le_i64Max_of_lt (by decide)) hfuel]
    decide +kernel
  · intro fuel hfuel
    rw [renderer_quote_table_exact_aux fuel _ _ (isAsciiStr_of_all (by decide +kernel)) (le_i64Max_of_lt (by decide)) hfuel]
    decide +kernel

end TinyQueryVerified.Stage23SqlitePullProof
