import LeadinTrusted.Semantics
import TinyQueryVerified.Stage30MissFuseCaptured
import TinyQueryVerified.Stage30MissFuseSpec

open LeadinTrusted
open TinyQueryVerified.Stage30MissFuseCaptured
open TinyQueryVerified.Stage30MissFuseSpec

namespace TinyQueryVerified.Stage30MissFuseProof

/-! ## Shared `Int64`, Slice, ASCII, and Concatenation Lemmas -/

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_bind_ub {α β : Type} (m : String) (f : α → Result β) :
    ((Result.ub m : Result α) >>= f) = Result.ub m := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem derefMut_some {α : Type} (x : α) :
    derefMut (some x) = Result.ok x := rfl

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at hmax
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) :=
  Int64.toBitVec_inj.mp (by simp [Int64.toBitVec_ofInt, BitVec.ofInt_natCast])

private theorem sliceLen_ok {α : Type} (s : Array α) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]

private theorem sliceGet_of_toInt {α : Type} {s : Array α} {idx : Int64} {idxN : Nat}
    (hidx : idx.toInt = (idxN : Int)) (hlt : idxN < s.size) :
    sliceGet s idx = Result.ok (s[idxN]'hlt) := by
  unfold sliceGet
  have hnn : ¬ (idx.toInt < 0) := by omega
  have hnat : idx.toInt.toNat = idxN := by omega
  simp only [hnn, ↓reduceDIte, hnat, hlt]

private theorem sliceSub_full {α : Type} (s : Array α) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceSub s (0 : I64) (Int64.ofInt (s.size : Int)) = Result.ok s := by
  unfold sliceSub
  have h0 : (0 : I64).toInt = 0 := rfl
  rw [h0, int64_toInt_ofInt_nat hmax]
  have h1 : ¬ ((0 : Int) < 0) := by omega
  have h2 : ¬ ((0 : Int) > (s.size : Int)) := by omega
  have h3 : ¬ (s.size > s.size) := by omega
  simp only [h1, h2, Int.toNat_natCast, h3, ↓reduceIte]
  have h0n : (0 : Int).toNat = 0 := rfl
  rw [h0n]
  congr 1
  exact Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)

private theorem sliceSub_full_toArray {α : Type} {n : Nat} (v : Vector α n)
    (hn : (n : Int) ≤ i64MaxInt) :
    sliceSub v.toArray (0 : I64) (Int64.ofNat n) = Result.ok v.toArray := by
  rw [int64_ofNat_eq_ofInt]
  have hsz : v.toArray.size = n := v.size_toArray
  have h := sliceSub_full v.toArray (by rw [hsz]; exact hn)
  simpa [hsz] using h

private theorem array_toList_drop_eq_cons {α : Type} (a : Array α) (i : Nat) (hi : i < a.size) :
    a.toList.drop i = a[i] :: a.toList.drop (i + 1) := by
  have hi' : i < a.toList.length := by simpa using hi
  rw [List.drop_eq_getElem_cons hi']
  rfl

private theorem array_toList_drop_ge_nil {α : Type} (a : Array α) (i : Nat) (hi : ¬ i < a.size) :
    a.toList.drop i = [] := by
  apply List.drop_eq_nil_of_le
  have : a.size ≤ i := Nat.le_of_not_lt hi
  simpa using this

private theorem toArray_push_eq {α : Type} (l : List α) (x : α) :
    l.toArray.push x = (l ++ [x]).toArray := by
  apply Array.toList_inj.mp
  simp

private theorem toArray_append_eq {α : Type} (l1 l2 : List α) :
    l1.toArray ++ l2.toArray = (l1 ++ l2).toArray := by
  apply Array.toList_inj.mp
  simp

private theorem array_contains_toArray_u64 (l : List U64) (x : U64) :
    l.toArray.contains x = l.contains x := by
  unfold Array.contains
  rw [← Array.any_toList, List.toList_toArray]
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.any_cons, List.contains_cons, ih]

private theorem any_ge128_false_of_ascii {s : OdinString} (h : isAsciiStr s) :
    s.any (fun b => b >= (128 : U8)) = false := by
  rw [← Array.any_toList]
  cases ha : s.toList.any (fun b => b >= (128 : U8))
  · rfl
  · rw [List.any_eq_true] at ha
    obtain ⟨b, hmem, hge⟩ := ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have hj' : j < s.size := by simpa [Array.length_toList] using hj
    have hlt : (s[j]'hj').toNat < 128 := UInt8.lt_iff_toNat_lt.mp (h j hj')
    have hge' : 128 ≤ (s[j]'hj').toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hge)
    omega

private theorem odinStringToUpper_ascii {s : OdinString} (hs : isAsciiStr s) :
    odinStringToUpper s = Result.ok (asciiToUpperStr s) := by
  unfold odinStringToUpper asciiToUpperStr
  rw [any_ge128_false_of_ascii hs]
  rfl

private theorem odinStringJoinLoop_empty_sep (a : OdinSlice OdinString) :
    ∀ (k i : Nat) (acc : OdinString),
      a.size - i = k →
      odinStringJoinLoop a #[] i acc = (a.toList.drop i).foldl (· ++ ·) acc := by
  intro k
  induction k with
  | zero =>
    intro i acc hk
    have hnot : ¬ i < a.size := by omega
    rw [odinStringJoinLoop]
    simp only [hnot, ↓reduceDIte, array_toList_drop_ge_nil a i hnot, List.foldl_nil]
  | succ k' ih =>
    intro i acc hk
    have hlt : i < a.size := by omega
    rw [odinStringJoinLoop]
    simp only [hlt, ↓reduceDIte, Array.append_empty]
    rw [ih (i + 1) (acc ++ a[i]) (by omega), array_toList_drop_eq_cons a i hlt]
    rfl

private theorem odinStringConcatenate_exact (a : OdinSlice OdinString)
    (hne : 0 < a.size) (ha : (a.size : Int) ≤ i64MaxInt)
    (hres : (((a.toList.foldl (· ++ ·) #[]).size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate a = Result.ok (a.toList.foldl (· ++ ·) #[]) := by
  unfold odinStringConcatenate odinStringJoin
  have ha' : decide ((a.size : Int) > i64MaxInt) = false := decide_eq_false (by omega)
  have he' : decide (((#[] : OdinString).size : Int) > i64MaxInt) = false := by decide
  have h1 : (decide ((a.size : Int) > i64MaxInt) || decide (((#[] : OdinString).size : Int) > i64MaxInt)) = false := by
    rw [ha', he']; rfl
  have h2 : a.size ≠ 0 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, ↓reduceDIte]
  have hloop := odinStringJoinLoop_empty_sep a (a.size - 1) 1 (a[0]'hne) rfl
  have hdrop : a.toList = a[0]'hne :: a.toList.drop 1 := by
    simpa [List.drop_zero] using array_toList_drop_eq_cons a 0 hne
  have hfold : (a.toList.drop 1).foldl (· ++ ·) (a[0]'hne) = a.toList.foldl (· ++ ·) #[] := by
    conv => rhs; rw [hdrop]
    simp only [List.foldl_cons, Array.empty_append]
  rw [hloop, hfold]
  have hgt : ¬ (((a.toList.foldl (· ++ ·) #[]).size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]

/-! ## Part 1: `dialect.quote_ident` Exact Spec & Quoting Properties -/

private theorem rangeLoopNat_is_safe_ident (s : OdinString) (c0 : U8)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    ∀ (k cur : Nat),
      cur + k = s.size →
      rangeLoopNat (ρ := OdinBool) (cur : Int) k c0
        (fun (i : I64) (__bst_31 : U8) => do
          let mut c0 : U8 := __bst_31
          let __init_32 : U8 := (← sliceGet (s) (i))
          let mut c : U8 := __init_32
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

private theorem dialect_is_safe_ident_exact (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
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

private theorem dialect_is_reserved_exact (s : OdinString) (hs : isAsciiStr s) :
    dialect_is_reserved s = Result.ok (isReservedSpec s) := by
  unfold dialect_is_reserved isReservedSpec
  rw [odinStringToUpper_ascii hs]
  simp only [result_bind_ok, result_pure]
  unfold odinSliceBinarySearchString
  have hsz : ¬ ((dialect_RESERVED_WORDS.size : Int) > i64MaxInt) := by decide
  simp only [hsz, ↓reduceIte, result_bind_ok]

private theorem dialect_quote_char_exact (d : dialect_Dialect) :
    dialect_quote_char d = Result.ok (quoteCharSpec d) := by
  unfold dialect_quote_char quoteCharSpec quoteCharByte
  cases d <;> rfl

private theorem rangeLoopNat_quote_always (s : OdinString) (q : U8)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    ∀ (k cur : Nat) (acc : List U8),
      cur + k = s.size →
      rangeLoopNat (ρ := OdinString) (cur : Int) k (acc.toArray, #[q])
        (fun (i : I64) (__bst_38 : (OdinString × OdinString)) => do
          let (__bst_38_b, __bst_38_ch) := __bst_38
          let mut b : OdinString := __bst_38_b
          let mut ch : OdinString := __bst_38_ch
          let __init_39 : U8 := (← sliceGet (s) (i))
          let mut c : U8 := __init_39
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

private theorem dialect_quote_ident_always_exact (s : OdinString) (d : dialect_Dialect)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    dialect_quote_ident_always s d = Result.ok (quoteIdentAlwaysSpec s d) := by
  unfold dialect_quote_ident_always quoteIdentAlwaysSpec
  rw [dialect_quote_char_exact d, result_bind_ok]
  dsimp only
  rw [sliceLen_ok s hmax, result_bind_ok]
  simp only [quoteCharSpec, Array.empty_append]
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

/-- Exact specification for `dialect.quote_ident` on all ASCII strings. -/
theorem dialect_quote_ident_exact (s : OdinString) (d : dialect_Dialect)
    (hs : isAsciiStr s) (hmax : (s.size : Int) ≤ i64MaxInt) :
    dialect_quote_ident s d = Result.ok (quoteIdentSpec s d) := by
  unfold dialect_quote_ident quoteIdentSpec
  rw [dialect_is_safe_ident_exact s hmax]
  simp only [result_bind_ok, result_pure]
  cases hsafe : isSafeIdentSpec s
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact dialect_quote_ident_always_exact s d hmax
  · simp only [↓reduceIte, Bool.true_and]
    rw [dialect_is_reserved_exact s hs]
    simp only [result_bind_ok]
    cases hres : isReservedSpec s
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact dialect_quote_ident_always_exact s d hmax

private theorem escapeQuoteBytes_length_le (q : U8) (bs : List U8) :
    (escapeQuoteBytes q bs).length ≤ 2 * bs.length := by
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

/-- Quoting invariants for `dialect.quote_ident`: unquoted safe non-reserved identifiers,
    delimiter-wrapped & doubled-quote escaping for unsafe/reserved identifiers, and empty-string quoting. -/
theorem dialect_quote_ident_properties :
    (∀ (s : OdinString) (d : dialect_Dialect),
      isSafeIdentSpec s = true → isReservedSpec s = false → quoteIdentSpec s d = s) ∧
    (∀ (s : OdinString) (d : dialect_Dialect),
      (isSafeIdentSpec s = false ∨ isReservedSpec s = true) →
      ∃ inner : List U8, quoteIdentSpec s d = (quoteCharByte d :: inner ++ [quoteCharByte d]).toArray) ∧
    (dialect_quote_ident #[] .POSTGRES = .ok #[34, 34] ∧
     dialect_quote_ident #[] .SQLITE = .ok #[34, 34] ∧
     dialect_quote_ident #[] .MYSQL = .ok #[96, 96]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s d hs hr; simp [quoteIdentSpec, hs, hr]
  · intro s d h
    refine ⟨escapeQuoteBytes (quoteCharByte d) s.toList, ?_⟩
    unfold quoteIdentSpec quoteIdentAlwaysSpec
    rcases h with hs | hr
    · simp [hs]
    · simp [hr]
  · rw [dialect_quote_ident_exact #[] .POSTGRES (by intro j hj; simp at hj) (by decide)]; decide
  · rw [dialect_quote_ident_exact #[] .SQLITE (by intro j hj; simp at hj) (by decide)]; decide
  · rw [dialect_quote_ident_exact #[] .MYSQL (by intro j hj; simp at hj) (by decide)]; decide

/-! ## Part 2: `cut_jit_key` Exact Spec, Set Invariance, Golden Vectors, & Bugs -/

private theorem sliceLoopAux_fnv_exact (data : Array U8) :
    ∀ (k idx : Nat) (h : U64),
      data.size - idx = k →
      sliceLoopAux (ρ := U64) data idx h
        (fun (b : U8) (__idx_11 : I64) (__bst_12 : U64) => do
          let mut h : U64 := __bst_12
          let __asgn_13 : U64 := (((h ^^^ (u8ToU64 (b)))) * (1099511628211 : U64))
          h := __asgn_13
          return LoopStep.cont h)
      = .ok (.done (fnv1aList h (data.toList.drop idx))) := by
  intro k
  induction k with
  | zero =>
    intro idx h hk
    have hnot : ¬ idx < data.size := by omega
    unfold sliceLoopAux
    simp only [hnot, ↓reduceDIte]
    rw [array_toList_drop_ge_nil data idx hnot]
    rfl
  | succ k' ih =>
    intro idx h hk
    have hlt : idx < data.size := by omega
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte]
    rw [result_pure, result_bind_ok]
    dsimp only
    have hih := ih (idx + 1) (fnv1aStep h data[idx]) (by omega)
    dsimp only [fnv1aStep, fnvPrime] at hih
    rw [hih, array_toList_drop_eq_cons data idx hlt]
    rfl

private theorem hash_fnv64a_exact (data : OdinSlice U8) (seed : U64)
    (hsize : (data.size : Int) ≤ i64MaxInt) :
    hash_fnv64a data seed = .ok (fnv1aBytes seed data) := by
  unfold hash_fnv64a sliceLoop
  have hnot : ¬ ((data.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  rw [sliceLoopAux_fnv_exact data data.size 0 seed (Nat.sub_zero data.size)]
  simp only [result_bind_ok, result_pure, List.drop_zero]
  rfl

private theorem uop_hash_str_exact (h : U64) (s : OdinString)
    (hsize : (s.size : Int) ≤ i64MaxInt) :
    uop_hash_str h s = .ok (expectedHashStr h s) := by
  unfold uop_hash_str
  have hsub : sliceSub (#v[(255 : U8)]).toArray (0 : I64) (1 : I64) = .ok #[255] :=
    sliceSub_full_toArray #v[(255 : U8)] (by decide)
  rw [hash_fnv64a_exact s h hsize]
  simp only [result_bind_ok, hsub]
  rw [hash_fnv64a_exact #[255] (fnv1aBytes h s) (by decide)]
  rfl

private theorem uop_hash_u64_exact (h v : U64) :
    uop_hash_u64 h v = .ok (expectedHashU64 h v) := by
  unfold uop_hash_u64
  have hsub : sliceSub (u64ToLEBytes v).toArray (0 : I64) (8 : I64) = .ok (u64ToLEBytes v).toArray :=
    sliceSub_full_toArray (u64ToLEBytes v) (by decide)
  simp only [result_bind_ok, hsub]
  rw [hash_fnv64a_exact (u64ToLEBytes v).toArray h (by
    rw [Vector.size_toArray]; decide)]
  rfl

private theorem collectUniqueFpsStep_length_le (atoms : OdinSlice uop_Atom_Info) (acc : List U64) (x : I64) :
    (collectUniqueFpsStep atoms acc x).length ≤ acc.length + 1 := by
  unfold collectUniqueFpsStep
  split
  · dsimp only; split <;> simp
  · omega

private theorem collectUniqueFps_length_le (atoms : OdinSlice uop_Atom_Info) :
    ∀ (xs : List I64) (acc : List U64),
      (xs.foldl (collectUniqueFpsStep atoms) acc).length ≤ acc.length + xs.length := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons]
    have hstep := collectUniqueFpsStep_length_le atoms acc x
    have := ih (collectUniqueFpsStep atoms acc x)
    simp only [List.length_cons]
    omega

private theorem sliceLoopAux_collect_fps (analysis : uop_Batch_Analysis)
    (miss_indices : OdinSlice I64)
    (hatoms : (analysis.atoms.size : Int) ≤ i64MaxInt)
    (hmiss : (miss_indices.size : Int) ≤ i64MaxInt) :
    ∀ (k i : Nat) (acc : List U64),
      miss_indices.size - i = k →
      acc.length ≤ i →
      sliceLoopAux (ρ := U64 × Option uop_Batch_Analysis) miss_indices i (some analysis, acc.toArray)
        (fun (idx : I64) (__idx_3 : I64) (__bst_4 : ((Option uop_Batch_Analysis) × (OdinSlice U64))) => do
          let (__bst_4_analysis, __bst_4_fps) := __bst_4
          let mut analysis : (Option uop_Batch_Analysis) := __bst_4_analysis
          let mut fps : (OdinSlice U64) := __bst_4_fps
          if (← (if (idx >= (0 : I64)) then (do pure (decide ((idx < (← sliceLen (((← derefMut (analysis))).atoms)))))) else pure false)) then do
            let __init_5 : U64 := ((← sliceGet (((← derefMut (analysis))).atoms) (idx))).atom_fp
            let mut fp : U64 := __init_5
            if (!((((← sliceSub (fps) ((0 : I64)) ((← sliceLen (fps))))).contains (fp)))) then do
              fps := (fps).push (fp)
          return LoopStep.cont (analysis, fps))
      = .ok (.done (some analysis, ((miss_indices.toList.drop i).foldl (collectUniqueFpsStep analysis.atoms) acc).toArray)) := by
  intro k
  induction k with
  | zero =>
    intro i acc hk _
    have hnot : ¬ i < miss_indices.size := by omega
    unfold sliceLoopAux
    simp only [hnot, ↓reduceDIte, array_toList_drop_ge_nil miss_indices i hnot, List.foldl_nil]
  | succ k' ih =>
    intro i acc hk hacc
    have hlt : i < miss_indices.size := by omega
    let idx := miss_indices[i]'hlt
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte]
    rw [array_toList_drop_eq_cons miss_indices i hlt, List.foldl_cons]
    have hstep_len : (collectUniqueFpsStep analysis.atoms acc idx).length ≤ i + 1 := by
      have := collectUniqueFpsStep_length_le analysis.atoms acc idx; omega
    have h0to : (0 : I64).toInt = 0 := rfl
    by_cases hge0 : 0 ≤ idx.toInt
    · have hge_p : idx >= (0 : I64) := Int64.le_iff_toInt_le.mpr (by rw [h0to]; exact hge0)
      simp only [idx, hge_p, ↓reduceIte]
      rw [show derefMut (some analysis) = Result.ok analysis from rfl, result_bind_ok]
      rw [sliceLen_ok analysis.atoms hatoms, result_bind_ok]
      rw [result_pure, result_bind_ok]
      by_cases hltA : idx.toInt < (analysis.atoms.size : Int)
      · have hlt_p : idx < Int64.ofInt (analysis.atoms.size : Int) :=
          Int64.lt_iff_toInt_lt.mpr (by rw [int64_toInt_ofInt_nat hatoms]; exact hltA)
        have hgetA : sliceGet analysis.atoms idx = Result.ok (analysis.atoms[idx.toInt.toNat]'(by omega)) :=
          sliceGet_of_toInt (by omega) (by omega)
        have hfps_max : (acc.toArray.size : Int) ≤ i64MaxInt := by
          simp only [List.size_toArray]; omega
        have hsub : sliceSub acc.toArray (0 : I64) (Int64.ofInt (acc.toArray.size : Int)) = Result.ok acc.toArray :=
          sliceSub_full acc.toArray hfps_max
        simp only [idx, hlt_p, decide_true, ↓reduceIte]
        rw [result_bind_ok]
        dsimp only [idx] at hgetA
        rw [hgetA, result_bind_ok]
        rw [sliceLen_ok acc.toArray hfps_max, result_bind_ok]
        rw [hsub, result_bind_ok]
        rw [array_contains_toArray_u64]
        have hstep_eq : collectUniqueFpsStep analysis.atoms acc idx =
            if acc.contains (analysis.atoms[idx.toInt.toNat]'(by omega)).atom_fp then acc
            else acc ++ [(analysis.atoms[idx.toInt.toNat]'(by omega)).atom_fp] := by
          unfold collectUniqueFpsStep
          split
          · rfl
          · omega
        rw [hstep_eq]
        cases (acc.contains (analysis.atoms[idx.toInt.toNat]'(by omega)).atom_fp)
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          rw [result_pure, result_bind_ok]
          dsimp only
          rw [toArray_push_eq]
          have hih := ih (i + 1) (acc ++ [(analysis.atoms[idx.toInt.toNat]'(by omega)).atom_fp]) (by omega) (by simp; omega)
          dsimp only at hih
          exact hih
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [result_pure, result_bind_ok]
          dsimp only
          have hih := ih (i + 1) acc (by omega) (by omega)
          dsimp only at hih
          exact hih
      · have hlt_np : ¬ (idx < Int64.ofInt (analysis.atoms.size : Int)) := by
          rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hatoms]; exact hltA
        simp only [idx, hlt_np, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [result_pure, result_bind_ok]
        dsimp only
        have hstep_eq : collectUniqueFpsStep analysis.atoms acc idx = acc := by
          unfold collectUniqueFpsStep
          split
          · omega
          · rfl
        rw [hstep_eq]
        have hih := ih (i + 1) acc (by omega) (by omega)
        dsimp only at hih
        exact hih
    · have hge_np : ¬ (idx >= (0 : I64)) := by
        intro h
        exact hge0 (by simpa [h0to] using Int64.le_iff_toInt_le.mp h)
      simp only [idx, hge_np, ↓reduceIte]
      rw [result_pure, result_bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [result_pure, result_bind_ok]
      dsimp only
      have hstep_eq : collectUniqueFpsStep analysis.atoms acc idx = acc := by
        unfold collectUniqueFpsStep
        split
        · omega
        · rfl
      rw [hstep_eq]
      have hih := ih (i + 1) acc (by omega) (by omega)
      dsimp only at hih
      exact hih

private theorem sliceLoopAux_hash_fps (an : Option uop_Batch_Analysis) (fps0 : OdinSlice U64) :
    ∀ (k i : Nat) (h : U64),
      fps0.size - i = k →
      sliceLoopAux (ρ := U64 × Option uop_Batch_Analysis) fps0 i (an, fps0, h)
        (fun (fp : U64) (__idx_21 : I64) (__bst_22 : ((Option uop_Batch_Analysis) × (OdinSlice U64) × U64)) => do
          let (__bst_22_analysis, __bst_22_fps, __bst_22_h) := __bst_22
          let mut analysis : (Option uop_Batch_Analysis) := __bst_22_analysis
          let mut fps : (OdinSlice U64) := __bst_22_fps
          let mut h : U64 := __bst_22_h
          let __asgn_23 : U64 := (← uop_hash_u64 (h) (fp))
          h := __asgn_23
          return LoopStep.cont (analysis, fps, h))
      = .ok (.done (an, fps0, (fps0.toList.drop i).foldl expectedHashU64 h)) := by
  intro k
  induction k with
  | zero =>
    intro i h hk
    have hnot : ¬ i < fps0.size := by omega
    unfold sliceLoopAux
    simp only [hnot, ↓reduceDIte, array_toList_drop_ge_nil fps0 i hnot, List.foldl_nil]
  | succ k' ih =>
    intro i h hk
    have hlt : i < fps0.size := by omega
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte]
    rw [uop_hash_u64_exact, result_bind_ok]
    rw [result_pure, result_bind_ok]
    dsimp only
    have hih := ih (i + 1) (expectedHashU64 h (fps0[i]'hlt)) (by omega)
    dsimp only at hih
    rw [hih, array_toList_drop_eq_cons fps0 i hlt]
    rfl

private theorem odinInsertSorted_length {α : Type} (lt : α → α → Bool) (x : α) (xs : List α) :
    (odinInsertSorted lt x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold odinInsertSorted
    split <;> simp [ih]

private theorem odinSortList_length {α : Type} (lt : α → α → Bool) (xs : List α) :
    (odinSortList lt xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold odinSortList
    rw [odinInsertSorted_length, ih]
    rfl

private theorem dial_match_eq_ordinal (dial : dialect_Dialect) :
    i64ToU64 (match dial with
      | .SQLITE => (0 : I64)
      | .DUCKDB => (1 : I64)
      | .POSTGRES => (2 : I64)
      | .MYSQL => (3 : I64)
      | .CLICKHOUSE => (4 : I64)) = dialectOrdinal dial := by
  cases dial <;> rfl

/-- Exact specification for `miss_fuse.odin:cut_jit_key` on any non-nil `analysis`.
    Also proves `analysis` is returned unmodified. -/
theorem cut_jit_key_exact (analysis : uop_Batch_Analysis) (miss_indices : OdinSlice I64)
    (dial : dialect_Dialect) (rtt_bucket_ms : I64)
    (hatoms : (analysis.atoms.size : Int) ≤ i64MaxInt)
    (hmiss : (miss_indices.size : Int) ≤ i64MaxInt) :
    cut_jit_key (some analysis) miss_indices dial rtt_bucket_ms =
      Result.ok (cutJitKeySpec analysis miss_indices dial rtt_bucket_ms, some analysis) := by
  unfold cut_jit_key
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  rw [sliceLen_ok miss_indices hmiss, result_bind_ok]
  have hmk : odinMakeDynSlice (0 : I64) (Int64.ofInt (miss_indices.size : Int)) (0 : U64) =
      Result.ok (#[] : OdinSlice U64) := by
    unfold odinMakeDynSlice
    have h0 : (0 : I64).toInt = 0 := rfl
    have hlt1 : ¬ ((0 : I64) < (0 : I64)) := by decide
    have hlt2 : ¬ (Int64.ofInt (miss_indices.size : Int) < (0 : I64)) := by
      rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmiss, h0]; omega
    simp [hlt1, hlt2]
  rw [hmk, result_bind_ok]
  unfold sliceLoop
  have hnot_m : ¬ ((miss_indices.size : Int) > i64MaxInt) := by omega
  simp only [hnot_m, ↓reduceIte]
  have hcol := sliceLoopAux_collect_fps analysis miss_indices hatoms hmiss miss_indices.size 0 [] (Nat.sub_zero _) (Nat.le_refl 0)
  simp only [List.drop_zero] at hcol
  rw [show (#[] : OdinSlice U64) = ([] : List U64).toArray from rfl, hcol, result_bind_ok]
  dsimp only
  have hfnv_off : (-3750763034362895579 : U64) = fnvOffsetBasis := by decide
  have htag := uop_hash_str_exact fnvOffsetBasis cutJitDomainTag (by decide)
  dsimp only [cutJitDomainTag] at htag
  rw [hfnv_off, htag, result_bind_ok]
  rw [uop_hash_u64_exact, result_bind_ok]
  rw [uop_hash_u64_exact, result_bind_ok]
  let sorted := sortedUniqueFps analysis miss_indices
  have hfps_eq : odinSliceSort (fun a b => decide (a < b)) (collectUniqueFps analysis.atoms miss_indices.toList).toArray = sorted.toArray := by
    unfold odinSliceSort sorted sortedUniqueFps
    simp
  unfold collectUniqueFps at hfps_eq
  rw [hfps_eq]
  have hsorted_max : (sorted.toArray.size : Int) ≤ i64MaxInt := by
    have hlen1 := odinSortList_length (fun a b : U64 => decide (a < b)) (collectUniqueFps analysis.atoms miss_indices.toList)
    have hlen2 := collectUniqueFps_length_le analysis.atoms miss_indices.toList []
    simp only [List.size_toArray, List.length_nil, Nat.zero_add] at hlen2 ⊢
    unfold sorted sortedUniqueFps
    unfold collectUniqueFps at hlen1 ⊢
    rw [hlen1]
    have hmlen : miss_indices.toList.length = miss_indices.size := Array.length_toList
    omega
  have hnot_s : ¬ ((sorted.toArray.size : Int) > i64MaxInt) := by omega
  simp only [hnot_s, ↓reduceIte]
  rw [sliceLoopAux_hash_fps (some analysis) sorted.toArray sorted.toArray.size 0 _ (Nat.sub_zero _)]
  simp only [result_bind_ok, result_pure, List.drop_zero]
  unfold cutJitKeySpec cutJitKeyBaseSpec cutJitDomainTag sorted
  cases dial <;> rfl

/-! ### Algebraic Properties of `odinSortList` & Set Invariance of `cut_jit_key` -/

private theorem mem_odinInsertSorted {α : Type} (lt : α → α → Bool) (x z : α) (xs : List α) :
    z ∈ odinInsertSorted lt x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [odinInsertSorted]
  | cons y ys ih =>
    unfold odinInsertSorted
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | hz)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hz)
      · rintro (rfl | rfl | hz)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hz)

private theorem mem_odinSortList {α : Type} (lt : α → α → Bool) (z : α) (xs : List α) :
    z ∈ odinSortList lt xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [odinSortList]
  | cons x xs ih =>
    unfold odinSortList
    rw [mem_odinInsertSorted, ih, List.mem_cons]

private theorem pairwise_lt_odinInsertSorted_u64 (x : U64) (xs : List U64)
    (hnd : x ∉ xs) (hp : xs.Pairwise (· < ·)) :
    (odinInsertSorted (fun a b : U64 => decide (a < b)) x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [odinInsertSorted]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hp
    obtain ⟨hylt, hpys⟩ := hp
    have hxne : x ≠ y := fun heq => hnd (by simp [heq])
    have hxny : x ∉ ys := fun hm => hnd (List.mem_cons_of_mem y hm)
    unfold odinInsertSorted
    by_cases hxy : x < y
    · have hb : decide (x < y) = true := decide_eq_true hxy
      simp only [hb, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, hylt, hpys⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hxy
      · exact UInt64.lt_trans hxy (hylt z hz')
    · have hb : decide (x < y) = false := decide_eq_false hxy
      have hyx : y < x := by
        have hle : y.toNat ≤ x.toNat := by
          have : ¬ x.toNat < y.toNat := fun h => hxy (UInt64.lt_iff_toNat_lt.mpr h)
          omega
        have hne : y.toNat ≠ x.toNat := fun h => hxne (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm))
        exact UInt64.lt_iff_toNat_lt.mpr (by omega)
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, ih hxny hpys⟩
      intro z hz
      rw [mem_odinInsertSorted] at hz
      rcases hz with rfl | hz'
      · exact hyx
      · exact hylt z hz'

private theorem pairwise_lt_odinSortList_u64 (xs : List U64) (hnd : xs.Nodup) :
    (odinSortList (fun a b : U64 => decide (a < b)) xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [odinSortList]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hxn, hnd'⟩ := hnd
    unfold odinSortList
    apply pairwise_lt_odinInsertSorted_u64
    · rw [mem_odinSortList]; exact hxn
    · exact ih hnd'

private theorem eq_of_pairwise_lt_u64_same_mem :
    ∀ (l1 l2 : List U64),
      l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
      (∀ x, x ∈ l1 ↔ x ∈ l2) →
      l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ hmem
    cases l2 with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List U64) := (hmem y).mpr (List.mem_cons_self)
      simp at this
  | cons x xs ih =>
    intro l2 hp1 hp2 hmem
    cases l2 with
    | nil =>
      have : x ∈ ([] : List U64) := (hmem x).mp (List.mem_cons_self)
      simp at this
    | cons y ys =>
      rw [List.pairwise_cons] at hp1 hp2
      obtain ⟨hxlt, hpxs⟩ := hp1
      obtain ⟨hylt, hpys⟩ := hp2
      have hxy : x = y := by
        have hx_in : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
        have hy_in : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
        simp only [List.mem_cons] at hx_in hy_in
        rcases hx_in with rfl | hx_ys
        · rfl
        · rcases hy_in with rfl | hy_xs
          · rfl
          · exfalso
            have h1 := hxlt y hy_xs
            have h2 := hylt x hx_ys
            have h3 := UInt64.lt_trans h1 h2
            exact Nat.lt_irrefl x.toNat (UInt64.lt_iff_toNat_lt.mp h3)
      subst hxy
      congr 1
      apply ih ys hpxs hpys
      intro z
      have hz := hmem z
      simp only [List.mem_cons] at hz
      constructor
      · intro hzx
        have hne : z ≠ x := fun heq => by subst heq; exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp (hxlt _ hzx))
        rcases hz.mp (Or.inr hzx) with rfl | hzy
        · exact absurd rfl hne
        · exact hzy
      · intro hzy
        have hne : z ≠ x := fun heq => by subst heq; exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp (hylt _ hzy))
        rcases hz.mpr (Or.inr hzy) with rfl | hzx
        · exact absurd rfl hne
        · exact hzx

private theorem collectUniqueFps_nodup_and_mem (atoms : OdinSlice uop_Atom_Info) :
    ∀ (xs : List I64) (acc : List U64),
      acc.Nodup →
      (xs.foldl (collectUniqueFpsStep atoms) acc).Nodup ∧
      ∀ fp, fp ∈ xs.foldl (collectUniqueFpsStep atoms) acc ↔
        fp ∈ acc ∨ ∃ idx ∈ xs, ∃ (h : 0 ≤ idx.toInt ∧ idx.toInt < (atoms.size : Int)),
          (atoms[idx.toInt.toNat]'(by omega)).atom_fp = fp := by
  intro xs
  induction xs with
  | nil =>
    intro acc hnd
    simp [hnd]
  | cons x xs ih =>
    intro acc hnd
    simp only [List.foldl_cons]
    have hstep_nd : (collectUniqueFpsStep atoms acc x).Nodup := by
      unfold collectUniqueFpsStep
      split
      · dsimp only
        split
        · exact hnd
        · rename_i hx hc
          rw [List.nodup_append]
          refine ⟨hnd, by simp [List.Nodup], ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb
          subst hb
          intro heq
          subst heq
          exact hc (List.elem_eq_true_of_mem ha)
      · exact hnd
    obtain ⟨hnd_res, hmem_res⟩ := ih (collectUniqueFpsStep atoms acc x) hstep_nd
    refine ⟨hnd_res, ?_⟩
    intro fp
    rw [hmem_res fp]
    have hstep_mem : fp ∈ collectUniqueFpsStep atoms acc x ↔
        fp ∈ acc ∨ ∃ (h : 0 ≤ x.toInt ∧ x.toInt < (atoms.size : Int)),
          (atoms[x.toInt.toNat]'(by omega)).atom_fp = fp := by
      unfold collectUniqueFpsStep
      split
      · rename_i hx
        dsimp only
        split
        · rename_i hc
          have hmem_x : (atoms[x.toInt.toNat]'(by omega)).atom_fp ∈ acc :=
            List.mem_of_elem_eq_true hc
          constructor
          · intro h; exact Or.inl h
          · rintro (h | ⟨_, heq⟩)
            · exact h
            · rw [← heq]; exact hmem_x
        · simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro (h | rfl)
            · exact Or.inl h
            · exact Or.inr ⟨hx, rfl⟩
          · rintro (h | ⟨_, rfl⟩)
            · exact Or.inl h
            · exact Or.inr rfl
      · rename_i hnx
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨hbad, _⟩)
          · exact h
          · exact absurd hbad hnx
    rw [hstep_mem]
    constructor
    · rintro ((ha | ⟨hx, heq⟩) | ⟨idx, hidx, hb, heq⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨x, List.mem_cons_self, hx, heq⟩
      · exact Or.inr ⟨idx, List.mem_cons_of_mem x hidx, hb, heq⟩
    · rintro (ha | ⟨idx, hidx, hb, heq⟩)
      · exact Or.inl (Or.inl ha)
      · simp only [List.mem_cons] at hidx
        rcases hidx with rfl | hidx'
        · exact Or.inl (Or.inr ⟨hb, heq⟩)
        · exact Or.inr ⟨idx, hidx', hb, heq⟩

/-- Set-invariance theorem for `cut_jit_key`: any two `miss_indices` slices with the same set of
    in-bounds `atom_fp`s (arbitrary permutations, duplicates, or extra OOB indices) produce the
    EXACT same cache key! -/
theorem cut_jit_key_set_invariance (analysis : uop_Batch_Analysis)
    (miss1 miss2 : OdinSlice I64) (dial : dialect_Dialect) (rtt_bucket_ms : I64)
    (hatoms : (analysis.atoms.size : Int) ≤ i64MaxInt)
    (hm1 : (miss1.size : Int) ≤ i64MaxInt) (hm2 : (miss2.size : Int) ≤ i64MaxInt)
    (hsame : ∀ fp : U64, inValidAtomFps analysis miss1 fp ↔ inValidAtomFps analysis miss2 fp) :
    cut_jit_key (some analysis) miss1 dial rtt_bucket_ms =
      cut_jit_key (some analysis) miss2 dial rtt_bucket_ms := by
  rw [cut_jit_key_exact analysis miss1 dial rtt_bucket_ms hatoms hm1,
      cut_jit_key_exact analysis miss2 dial rtt_bucket_ms hatoms hm2]
  congr 2
  unfold cutJitKeySpec
  have heq : sortedUniqueFps analysis miss1 = sortedUniqueFps analysis miss2 := by
    obtain ⟨hnd1, hmem1⟩ := collectUniqueFps_nodup_and_mem analysis.atoms miss1.toList [] List.nodup_nil
    obtain ⟨hnd2, hmem2⟩ := collectUniqueFps_nodup_and_mem analysis.atoms miss2.toList [] List.nodup_nil
    apply eq_of_pairwise_lt_u64_same_mem
    · exact pairwise_lt_odinSortList_u64 _ hnd1
    · exact pairwise_lt_odinSortList_u64 _ hnd2
    · intro fp
      unfold sortedUniqueFps collectUniqueFps
      rw [mem_odinSortList, mem_odinSortList, hmem1, hmem2]
      simp only [List.not_mem_nil, false_or]
      exact hsame fp
  rw [heq]

private theorem cutJitDomainHash_eq :
    expectedHashStr fnvOffsetBasis cutJitDomainTag = (8472549878015216849 : U64) := by
  decide

private theorem cutJitKeyBaseSpec_unfold (dial : dialect_Dialect) (rtt : I64) :
    cutJitKeyBaseSpec dial rtt =
      expectedHashU64 (expectedHashU64 (8472549878015216849 : U64) (dialectOrdinal dial)) (i64ToU64 rtt) := by
  unfold cutJitKeyBaseSpec
  rw [cutJitDomainHash_eq]

/-- Live-Odin-verified golden vectors for `cut_jit_key` across all 5 SQL dialects (proving pairwise
    dialect separation on empty misses) plus permutation/duplicate collapse on `sampleAnalysis`. -/
theorem cut_jit_key_golden_vectors :
    cut_jit_key (some sampleAnalysis) #[] .SQLITE 0 = .ok (5955950788031027473, some sampleAnalysis) ∧
    cut_jit_key (some sampleAnalysis) #[] .DUCKDB 0 = .ok (263939859930349776, some sampleAnalysis) ∧
    cut_jit_key (some sampleAnalysis) #[] .POSTGRES 0 = .ok (17339972644232382867, some sampleAnalysis) ∧
    cut_jit_key (some sampleAnalysis) #[] .MYSQL 0 = .ok (11647961716131705170, some sampleAnalysis) ∧
    cut_jit_key (some sampleAnalysis) #[] .CLICKHOUSE 0 = .ok (10277250426724186645, some sampleAnalysis) ∧
    cut_jit_key (some sampleAnalysis) #[1, 0, 1] .POSTGRES 5 = .ok (17300056754468734486, some sampleAnalysis) ∧
    cut_jit_key (some sampleAnalysis) #[0, 1] .POSTGRES 5 = .ok (17300056754468734486, some sampleAnalysis) := by
  have hsorted1 : sortedUniqueFps sampleAnalysis #[1, 0, 1] = [10, 42] := by decide
  have hsorted2 : sortedUniqueFps sampleAnalysis #[0, 1] = [10, 42] := by decide
  have hsorted0 : sortedUniqueFps sampleAnalysis #[] = [] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cut_jit_key_exact _ _ _ _ (by decide) (by decide)]; unfold cutJitKeySpec; rw [hsorted0, cutJitKeyBaseSpec_unfold]; decide
  · rw [cut_jit_key_exact _ _ _ _ (by decide) (by decide)]; unfold cutJitKeySpec; rw [hsorted0, cutJitKeyBaseSpec_unfold]; decide
  · rw [cut_jit_key_exact _ _ _ _ (by decide) (by decide)]; unfold cutJitKeySpec; rw [hsorted0, cutJitKeyBaseSpec_unfold]; decide
  · rw [cut_jit_key_exact _ _ _ _ (by decide) (by decide)]; unfold cutJitKeySpec; rw [hsorted0, cutJitKeyBaseSpec_unfold]; decide
  · rw [cut_jit_key_exact _ _ _ _ (by decide) (by decide)]; unfold cutJitKeySpec; rw [hsorted0, cutJitKeyBaseSpec_unfold]; decide
  · rw [cut_jit_key_exact _ _ _ _ (by decide) (by decide)]; unfold cutJitKeySpec; rw [hsorted1, cutJitKeyBaseSpec_unfold]; decide
  · rw [cut_jit_key_exact _ _ _ _ (by decide) (by decide)]; unfold cutJitKeySpec; rw [hsorted2, cutJitKeyBaseSpec_unfold]; decide

/-- Post-fix M1/M2/M3 soundness for `miss_fuse.odin:cut_jit_key`:
    1. **Total nil-safety (M1 & M3 fixed)**: `cut_jit_key(nil, miss_indices, dial, rtt)` NEVER
       dereferences `nil` and ALWAYS returns `.ok (0, none)` for EVERY `miss_indices` (including
       non-negative indices, negative indices like `[-1]`, and empty slices) — uniformly distinct
       from valid non-nil base keys.
    2. **Clean OOB filtering**: any out-of-bounds index on a valid `analysis` is safely ignored
       without UB, collapsing identically with the empty miss set `#[]`. -/
theorem cut_jit_key_nil_safe_and_oob_filtered :
    (∀ (miss_indices : OdinSlice I64) (dial : dialect_Dialect) (rtt : I64),
       cut_jit_key none miss_indices dial rtt = Result.ok (0, none)) ∧
    (∀ (analysis : uop_Batch_Analysis) (badIdx : I64) (dial : dialect_Dialect) (rtt : I64),
       (analysis.atoms.size : Int) ≤ i64MaxInt →
       (badIdx.toInt < 0 ∨ (analysis.atoms.size : Int) ≤ badIdx.toInt) →
       cut_jit_key (some analysis) #[badIdx] dial rtt = cut_jit_key (some analysis) #[] dial rtt) := by
  refine ⟨?_, ?_⟩
  · intro miss_indices dial rtt
    unfold cut_jit_key
    rfl
  · intro analysis badIdx dial rtt hatoms hoob
    apply cut_jit_key_set_invariance analysis #[badIdx] #[] dial rtt hatoms (by simp [i64MaxInt]) (by decide)
    intro fp
    unfold inValidAtomFps
    constructor
    · rintro ⟨idx, hmem, hbounds, _⟩
      simp only [List.mem_singleton] at hmem
      subst hmem
      omega
    · rintro ⟨idx, hmem, _⟩
      simp at hmem

/-! ## Part 3: `write_sql_str_lit` & `emit_cte_hash_rel_sql` Exact Spec & Post-Fix SQLi-Freedom -/

private theorem escapeQuoteBytes_allQuotesDoubled (q : U8) :
    ∀ bs : List U8, AllQuotesDoubled q (escapeQuoteBytes q bs)
  | [] => AllQuotesDoubled.nil
  | c :: cs => by
    unfold escapeQuoteBytes
    by_cases h : c = q
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]
      exact AllQuotesDoubled.pair (escapeQuoteBytes_allQuotesDoubled c cs)
    · have hb : (c == q) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact AllQuotesDoubled.other h (escapeQuoteBytes_allQuotesDoubled q cs)

private theorem rangeLoopNat_write_sql_str_lit (s : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    ∀ (steps idx : Nat) (acc : List U8),
      idx + steps = s.size →
      rangeLoopNat (ρ := Option OdinString) (idx : Int) steps (some acc.toArray)
        (fun (i : I64) (__bst_56 : Option OdinString) => do
          let mut b : Option OdinString := __bst_56
          if (← sliceGet s i) == (39 : U8) then do
            let __sb_57 : OdinString := (← derefMut b)
            b := some (__sb_57.push (39 : U8))
          let __sb_58 : OdinString := (← derefMut b)
          b := some (__sb_58.push (← sliceGet s i))
          return LoopStep.cont b)
      = .ok (.done (some (acc ++ escapeQuoteBytes (39 : U8) (s.toList.drop idx)).toArray)) := by
  intro steps
  induction steps with
  | zero =>
    intro idx acc hsum
    have hnot : ¬ idx < s.size := by omega
    rw [array_toList_drop_ge_nil s idx hnot]
    simp [rangeLoopNat, escapeQuoteBytes]
  | succ k ih =>
    intro idx acc hsum
    have hlt : idx < s.size := by omega
    have hget : sliceGet s (Int64.ofInt (idx : Int)) = Result.ok (s[idx]'hlt) :=
      sliceGet_of_toInt (int64_toInt_ofInt_nat (by omega)) hlt
    rw [rangeLoopNat]
    dsimp only
    rw [hget, result_bind_ok]
    have hnext : ((idx : Int) + 1) = ((idx + 1 : Nat) : Int) := by omega
    rw [array_toList_drop_eq_cons s idx hlt]
    by_cases hq : (s[idx]'hlt == (39 : U8)) = true
    · simp only [hq, ↓reduceIte]
      rw [derefMut_some, result_bind_ok, derefMut_some, result_bind_ok, result_bind_ok,
          result_pure, result_bind_ok]
      dsimp only
      rw [toArray_push_eq, toArray_push_eq, hnext]
      have hih := ih (idx + 1) ((acc ++ [39]) ++ [s[idx]'hlt]) (by omega)
      rw [hih]
      have hesc : escapeQuoteBytes (39 : U8) (s[idx]'hlt :: s.toList.drop (idx + 1)) =
          (39 : U8) :: s[idx]'hlt :: escapeQuoteBytes (39 : U8) (s.toList.drop (idx + 1)) := by
        simp [escapeQuoteBytes, hq]
      rw [hesc]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · have hqf : (s[idx]'hlt == (39 : U8)) = false := Bool.eq_false_iff.mpr hq
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      rw [derefMut_some, result_bind_ok, result_bind_ok, result_pure, result_bind_ok]
      dsimp only
      rw [toArray_push_eq, hnext]
      have hih := ih (idx + 1) (acc ++ [s[idx]'hlt]) (by omega)
      rw [hih]
      have hesc : escapeQuoteBytes (39 : U8) (s[idx]'hlt :: s.toList.drop (idx + 1)) =
          s[idx]'hlt :: escapeQuoteBytes (39 : U8) (s.toList.drop (idx + 1)) := by
        simp [escapeQuoteBytes, hqf]
      rw [hesc]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem write_sql_str_lit_exact (b s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    write_sql_str_lit (some b) s = .ok (some (b ++ sqlStrLitSpec s)) := by
  unfold write_sql_str_lit sqlStrLitSpec
  dsimp +zetaHave only
  rw [derefMut_some, result_bind_ok]
  rw [sliceLen_ok s hmax, result_bind_ok]
  unfold rangeLoop
  have h0 : (0 : I64).toInt = 0 := rfl
  rw [h0, int64_toInt_ofInt_nat hmax]
  by_cases hpos : (0 : Int) < (s.size : Int)
  · simp only [hpos, ↓reduceIte]
    have hsub0 : ((s.size : Int) - 0).toNat = s.size := by omega
    rw [hsub0, show (0 : Int) = ((0 : Nat) : Int) from rfl]
    rw [show b.push (39 : U8) = (b.toList ++ [39]).toArray from by apply Array.toList_inj.mp; simp]
    rw [rangeLoopNat_write_sql_str_lit s hmax s.size 0 (b.toList ++ [39]) (Nat.zero_add _)]
    rw [result_bind_ok]
    dsimp +zetaHave only
    rw [derefMut_some, result_bind_ok, result_pure, List.drop_zero, toArray_push_eq]
    congr 2
    apply Array.toList_inj.mp
    simp only [Array.toList_append, List.append_assoc, List.cons_append, List.nil_append]
  · have hsz0 : s.size = 0 := by omega
    have hnil : s.toList = [] := by
      cases h : s.toList with
      | nil => rfl
      | cons _ _ => have := Array.length_toList (xs := s); rw [h] at this; simp at this; omega
    simp only [hpos, ↓reduceIte, hnil, escapeQuoteBytes]
    rw [result_bind_ok]
    dsimp +zetaHave only
    rw [derefMut_some, result_bind_ok, result_pure]
    rfl

private theorem sliceLoopAux_no_empty {ρ α : Type} (xs : OdinSlice OdinString) (st : α) (retVal : ρ)
    (body : OdinString → I64 → α → Result (LoopStep α ρ))
    (hbody : ∀ s i bst, body s i bst = if s == #[] then .ok (.ret retVal) else .ok (.cont bst)) :
    ∀ (k idx : Nat),
      xs.size - idx = k →
      (∀ (j : Nat) (hj : j < xs.size), idx ≤ j → xs[j]'hj ≠ #[]) →
      sliceLoopAux (ρ := ρ) xs idx st body = .ok (.done st) := by
  intro k
  induction k with
  | zero =>
    intro idx hk _
    have hnot : ¬ idx < xs.size := by omega
    unfold sliceLoopAux; simp [hnot]
  | succ k' ih =>
    intro idx hk hne
    have hlt : idx < xs.size := by omega
    have hne_i : (xs[idx]'hlt == #[]) = false := beq_false_of_ne (hne idx hlt (Nat.le_refl _))
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte, hbody, hne_i, Bool.false_eq_true, ↓reduceIte, result_bind_ok]
    exact ih (idx + 1) (by omega) (fun j hj hge => hne j hj (by omega))

private theorem sliceLoopAux_has_empty {ρ α : Type} (xs : OdinSlice OdinString) (st : α) (retVal : ρ)
    (body : OdinString → I64 → α → Result (LoopStep α ρ))
    (hbody : ∀ s i bst, body s i bst = if s == #[] then .ok (.ret retVal) else .ok (.cont bst)) :
    ∀ (k idx : Nat),
      xs.size - idx = k →
      (∃ (j : Nat) (hj : j < xs.size), idx ≤ j ∧ xs[j]'hj = #[]) →
      sliceLoopAux (ρ := ρ) xs idx st body = .ok (.ret retVal) := by
  intro k
  induction k with
  | zero =>
    intro idx hk ⟨j, hj, hge, _⟩
    omega
  | succ k' ih =>
    intro idx hk ⟨j, hj, hge, heq⟩
    have hlt : idx < xs.size := by omega
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte, hbody]
    by_cases hhere : xs[idx]'hlt = #[]
    · simp [hhere, result_bind_ok]
    · have hne_i : (xs[idx]'hlt == #[]) = false := beq_false_of_ne hhere
      simp only [hne_i, Bool.false_eq_true, ↓reduceIte, result_bind_ok]
      have hjgt : idx + 1 ≤ j := by
        have hjne : idx ≠ j := fun h => hhere (h ▸ heq)
        omega
      exact ih (idx + 1) (by omega) ⟨j, hj, hjgt, heq⟩

/-- Unsupported dialects (`DUCKDB`, `MYSQL`, `CLICKHOUSE`), empty `child_cols`, any empty required
    metadata (`parent_sql`, `parent_col`, `rel_alias`, `child_table`, `child_fk`), and any empty
    entry inside `child_cols` are all rejected cleanly with `.ok (#[], false)`. -/
theorem emit_cte_hash_rel_sql_rejects_unsupported_and_empty (spec : Cte_Hash_Rel_Spec) :
    emit_cte_hash_rel_sql spec .DUCKDB = .ok (#[], false) ∧
    emit_cte_hash_rel_sql spec .MYSQL = .ok (#[], false) ∧
    emit_cte_hash_rel_sql spec .CLICKHOUSE = .ok (#[], false) ∧
    (spec.child_cols = #[] → ∀ d : dialect_Dialect, emit_cte_hash_rel_sql spec d = .ok (#[], false)) ∧
    ((spec.child_cols.size : Int) ≤ i64MaxInt →
      (spec.parent_sql = #[] ∨ spec.parent_col = #[] ∨ spec.rel_alias = #[] ∨
       spec.child_table = #[] ∨ spec.child_fk = #[] ∨
       ∃ (j : Nat) (hj : j < spec.child_cols.size), spec.child_cols[j]'hj = #[]) →
      ∀ d : dialect_Dialect, emit_cte_hash_rel_sql spec d = .ok (#[], false)) := by
  have h0ok : sliceLen (#[] : OdinSlice OdinString) = .ok (0 : I64) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold emit_cte_hash_rel_sql; rfl
  · unfold emit_cte_hash_rel_sql; rfl
  · unfold emit_cte_hash_rel_sql; rfl
  · intro hempty d
    unfold emit_cte_hash_rel_sql
    cases d <;> simp [hempty, h0ok, result_bind_ok, result_pure]
  · intro hcl hbad d
    have hrun : (d = .POSTGRES ∨ d = .SQLITE) → emit_cte_hash_rel_sql spec d = .ok (#[], false) := by
      intro hd
      unfold emit_cte_hash_rel_sql
      have hdf : ((d != dialect_Dialect.POSTGRES) && (d != dialect_Dialect.SQLITE)) = false := by
        rcases hd with rfl | rfl <;> rfl
      rw [hdf]
      simp only [Bool.false_eq_true, ↓reduceIte, sliceLen_ok spec.child_cols hcl, result_bind_ok, result_pure]
      rcases hbad with h1 | h2 | h3 | h4 | h5 | ⟨j, hj, h6⟩
      · simp [h1]
      · simp [h2]
      · simp [h3]
      · simp [h4]
      · simp [h5]
      · cases hguard : (((((Int64.ofInt (spec.child_cols.size : Int) == (0 : I64)) || (spec.parent_sql == #[])) ||
            (spec.parent_col == #[])) || (spec.rel_alias == #[])) || (spec.child_table == #[])) || (spec.child_fk == #[])
        · simp only [Bool.false_eq_true, ↓reduceIte]
          unfold sliceLoop
          have hnot : ¬ ((spec.child_cols.size : Int) > i64MaxInt) := by omega
          simp only [hnot, ↓reduceIte]
          rw [sliceLoopAux_has_empty spec.child_cols (false, (#[] : OdinString)) ((#[] : OdinString), false) _
            (fun s _ bst => by cases hs : (s == #[]) <;> simp)
            spec.child_cols.size 0 (Nat.sub_zero _) ⟨j, hj, Nat.zero_le _, h6⟩]
          rfl
        · simp
    cases d with
    | SQLITE => exact hrun (Or.inr rfl)
    | POSTGRES => exact hrun (Or.inl rfl)
    | DUCKDB => unfold emit_cte_hash_rel_sql; rfl
    | MYSQL => unfold emit_cte_hash_rel_sql; rfl
    | CLICKHOUSE => unfold emit_cte_hash_rel_sql; rfl

private theorem sliceLoopAux_cte_pg (cols : OdinSlice OdinString)
    (ok_v : OdinBool) (q_alias q_child q_fk q_pk sql_str : OdinString)
    (hcols_len : (cols.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < cols.size),
      isAsciiStr (cols[j]'hj) ∧ (3 * (cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    ∀ (k idx : Nat) (b : OdinString),
      cols.size - idx = k →
      sliceLoopAux (ρ := OdinString × OdinBool) cols idx (b, ok_v, q_alias, q_child, q_fk, q_pk, sql_str)
        (fun (col : OdinString) (i : I64) (__bst_53 : (OdinString × OdinBool × OdinString × OdinString × OdinString × OdinString × OdinString)) => do
          let (__bst_53_b, __bst_53_ok, __bst_53_q_alias, __bst_53_q_child, __bst_53_q_fk, __bst_53_q_pk, __bst_53_sql_str) := __bst_53
          let mut b : OdinString := __bst_53_b
          let mut ok : OdinBool := __bst_53_ok
          let mut q_alias : OdinString := __bst_53_q_alias
          let mut q_child : OdinString := __bst_53_q_child
          let mut q_fk : OdinString := __bst_53_q_fk
          let mut q_pk : OdinString := __bst_53_q_pk
          let mut sql_str : OdinString := __bst_53_sql_str
          if (i > (0 : I64)) then do
            b := b ++ ((#[(44 : U8), (32 : U8)] : OdinString))
          let __mupd_62 := (← write_sql_str_lit (some b) col)
          b := (← derefMut __mupd_62)
          b := b ++ ((#[(44 : U8), (32 : U8)] : OdinString))
          b := b ++ ((← dialect_quote_ident col dialect_Dialect.POSTGRES))
          return LoopStep.cont (b, ok, q_alias, q_child, q_fk, q_pk, sql_str))
      = .ok (.done (
          (if idx = 0 then
            b ++ joinSep sCommaSpace ((cols.toList.drop 0).map (fun c => pgJsonPairSpec c .POSTGRES))
          else
            ((cols.toList.drop idx).map (fun c => pgJsonPairSpec c .POSTGRES)).foldl
              (fun acc p => acc ++ sCommaSpace ++ p) b),
          ok_v, q_alias, q_child, q_fk, q_pk, sql_str)) := by
  intro k
  induction k with
  | zero =>
    intro idx b hk
    have hnot : ¬ idx < cols.size := by omega
    unfold sliceLoopAux
    simp only [hnot, ↓reduceDIte]
    cases idx with
    | zero =>
      have h0 : cols.toList = [] := by
        simpa [List.drop_zero] using array_toList_drop_ge_nil cols 0 hnot
      simp [h0, joinSep]
    | succ m =>
      rw [array_toList_drop_ge_nil cols (m + 1) hnot]; simp
  | succ k' ih =>
    intro idx b hk
    have hlt : idx < cols.size := by omega
    obtain ⟨hascii, hsz⟩ := hcols_ok idx hlt
    have hq := dialect_quote_ident_exact (cols[idx]'hlt) .POSTGRES hascii (by omega)
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte]
    let p0 := pgJsonPairSpec (cols[idx]'hlt) .POSTGRES
    cases idx with
    | zero =>
      have hng : ¬ (Int64.ofInt ((0 : Nat) : Int) > (0 : I64)) := by decide
      simp only [hng, ↓reduceIte]
      rw [write_sql_str_lit_exact b (cols[0]'hlt) (by omega), result_bind_ok, derefMut_some, result_bind_ok]
      rw [hq, result_bind_ok, result_pure, result_bind_ok]
      dsimp only
      have happ : ((b ++ sqlStrLitSpec (cols[0]'hlt)) ++ (#[(44 : U8), (32 : U8)] : OdinString)) ++ quoteIdentSpec (cols[0]'hlt) .POSTGRES = b ++ p0 := by
        unfold p0 pgJsonPairSpec sCommaSpace; simp only [Array.append_assoc]
      rw [happ]
      have hih := ih 1 (b ++ p0) (by omega)
      dsimp only at hih
      rw [hih]
      simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [array_toList_drop_eq_cons cols 0 hlt, List.map_cons, joinSep]
      have hshift :
          ((cols.toList.drop 1).map (fun c => pgJsonPairSpec c .POSTGRES)).foldl
            (fun acc p => acc ++ sCommaSpace ++ p) (b ++ p0) =
          b ++ ((cols.toList.drop 1).map (fun c => pgJsonPairSpec c .POSTGRES)).foldl
            (fun acc p => acc ++ sCommaSpace ++ p) p0 := by
        have hgen : ∀ (init : OdinString) (rest : List OdinString),
            rest.foldl (fun acc p => acc ++ sCommaSpace ++ p) (b ++ init) =
            b ++ rest.foldl (fun acc p => acc ++ sCommaSpace ++ p) init := by
          intro init rest
          induction rest generalizing init with
          | nil => simp
          | cons r rs ihr =>
            simp only [List.foldl_cons]
            rw [Array.append_assoc, Array.append_assoc]
            have h1 := ihr (init ++ sCommaSpace ++ r)
            simpa only [Array.append_assoc] using h1
        exact hgen p0 _
      rw [hshift]
    | succ m =>
      have hgt : Int64.ofInt ((m + 1 : Nat) : Int) > (0 : I64) :=
        Int64.lt_iff_toInt_lt.mpr (by rw [int64_toInt_ofInt_nat (by omega)]; change (0 : Int) < _; omega)
      simp only [hgt, ↓reduceIte]
      rw [write_sql_str_lit_exact (b ++ (#[(44 : U8), (32 : U8)] : OdinString)) (cols[m + 1]'hlt) (by omega), result_bind_ok, derefMut_some, result_bind_ok]
      rw [hq, result_bind_ok, result_pure, result_bind_ok]
      dsimp only
      have happ : (((b ++ (#[(44 : U8), (32 : U8)] : OdinString)) ++ sqlStrLitSpec (cols[m + 1]'hlt)) ++ (#[(44 : U8), (32 : U8)] : OdinString)) ++ quoteIdentSpec (cols[m + 1]'hlt) .POSTGRES = (b ++ sCommaSpace) ++ p0 := by
        unfold p0 pgJsonPairSpec sCommaSpace; simp only [Array.append_assoc]
      rw [happ]
      have hih := ih (m + 2) (b ++ sCommaSpace ++ p0) (by omega)
      dsimp only at hih
      rw [hih]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [array_toList_drop_eq_cons cols (m + 1) hlt, List.map_cons, List.foldl_cons]

private theorem sliceLoopAux_cte_sq (cols : OdinSlice OdinString)
    (ok_v : OdinBool) (q_alias q_child q_fk q_pk sql_str : OdinString)
    (hcols_len : (cols.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < cols.size),
      isAsciiStr (cols[j]'hj) ∧ (3 * (cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    ∀ (k idx : Nat) (b : OdinString),
      cols.size - idx = k →
      sliceLoopAux (ρ := OdinString × OdinBool) cols idx (b, ok_v, q_alias, q_child, q_fk, q_pk, sql_str)
        (fun (col : OdinString) (i : I64) (__bst_69 : (OdinString × OdinBool × OdinString × OdinString × OdinString × OdinString × OdinString)) => do
          let (__bst_69_b, __bst_69_ok, __bst_69_q_alias, __bst_69_q_child, __bst_69_q_fk, __bst_69_q_pk, __bst_69_sql_str) := __bst_69
          let mut b : OdinString := __bst_69_b
          let mut ok : OdinBool := __bst_69_ok
          let mut q_alias : OdinString := __bst_69_q_alias
          let mut q_child : OdinString := __bst_69_q_child
          let mut q_fk : OdinString := __bst_69_q_fk
          let mut q_pk : OdinString := __bst_69_q_pk
          let mut sql_str : OdinString := __bst_69_sql_str
          if (i > (0 : I64)) then do
            b := b ++ ((#[(44 : U8), (32 : U8)] : OdinString))
          let __mupd_70 := (← write_sql_str_lit (some b) col)
          b := (← derefMut __mupd_70)
          b := b ++ ((#[(44 : U8), (32 : U8), (95 : U8), (99 : U8), (46 : U8)] : OdinString))
          b := b ++ ((← dialect_quote_ident col dialect_Dialect.SQLITE))
          return LoopStep.cont (b, ok, q_alias, q_child, q_fk, q_pk, sql_str))
      = .ok (.done (
          (if idx = 0 then
            b ++ joinSep sCommaSpace ((cols.toList.drop 0).map (fun c => sqJsonPairSpec c .SQLITE))
          else
            ((cols.toList.drop idx).map (fun c => sqJsonPairSpec c .SQLITE)).foldl
              (fun acc p => acc ++ sCommaSpace ++ p) b),
          ok_v, q_alias, q_child, q_fk, q_pk, sql_str)) := by
  intro k
  induction k with
  | zero =>
    intro idx b hk
    have hnot : ¬ idx < cols.size := by omega
    unfold sliceLoopAux
    simp only [hnot, ↓reduceDIte]
    cases idx with
    | zero =>
      have h0 : cols.toList = [] := by
        simpa [List.drop_zero] using array_toList_drop_ge_nil cols 0 hnot
      simp [h0, joinSep]
    | succ m =>
      rw [array_toList_drop_ge_nil cols (m + 1) hnot]; simp
  | succ k' ih =>
    intro idx b hk
    have hlt : idx < cols.size := by omega
    obtain ⟨hascii, hsz⟩ := hcols_ok idx hlt
    have hq := dialect_quote_ident_exact (cols[idx]'hlt) .SQLITE hascii (by omega)
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte]
    let p0 := sqJsonPairSpec (cols[idx]'hlt) .SQLITE
    cases idx with
    | zero =>
      have hng : ¬ (Int64.ofInt ((0 : Nat) : Int) > (0 : I64)) := by decide
      simp only [hng, ↓reduceIte]
      rw [write_sql_str_lit_exact b (cols[0]'hlt) (by omega), result_bind_ok, derefMut_some, result_bind_ok]
      rw [hq, result_bind_ok, result_pure, result_bind_ok]
      dsimp only
      have happ : ((b ++ sqlStrLitSpec (cols[0]'hlt)) ++ (#[(44 : U8), (32 : U8), (95 : U8), (99 : U8), (46 : U8)] : OdinString)) ++ quoteIdentSpec (cols[0]'hlt) .SQLITE = b ++ p0 := by
        unfold p0 sqJsonPairSpec sCommaSpaceC; simp only [Array.append_assoc]
      rw [happ]
      have hih := ih 1 (b ++ p0) (by omega)
      dsimp only at hih
      rw [hih]
      simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [array_toList_drop_eq_cons cols 0 hlt, List.map_cons, joinSep]
      have hshift :
          ((cols.toList.drop 1).map (fun c => sqJsonPairSpec c .SQLITE)).foldl
            (fun acc p => acc ++ sCommaSpace ++ p) (b ++ p0) =
          b ++ ((cols.toList.drop 1).map (fun c => sqJsonPairSpec c .SQLITE)).foldl
            (fun acc p => acc ++ sCommaSpace ++ p) p0 := by
        have hgen : ∀ (init : OdinString) (rest : List OdinString),
            rest.foldl (fun acc p => acc ++ sCommaSpace ++ p) (b ++ init) =
            b ++ rest.foldl (fun acc p => acc ++ sCommaSpace ++ p) init := by
          intro init rest
          induction rest generalizing init with
          | nil => simp
          | cons r rs ihr =>
            simp only [List.foldl_cons]
            rw [Array.append_assoc, Array.append_assoc]
            have h1 := ihr (init ++ sCommaSpace ++ r)
            simpa only [Array.append_assoc] using h1
        exact hgen p0 _
      rw [hshift]
    | succ m =>
      have hgt : Int64.ofInt ((m + 1 : Nat) : Int) > (0 : I64) :=
        Int64.lt_iff_toInt_lt.mpr (by rw [int64_toInt_ofInt_nat (by omega)]; change (0 : Int) < _; omega)
      simp only [hgt, ↓reduceIte]
      rw [write_sql_str_lit_exact (b ++ (#[(44 : U8), (32 : U8)] : OdinString)) (cols[m + 1]'hlt) (by omega), result_bind_ok, derefMut_some, result_bind_ok]
      rw [hq, result_bind_ok, result_pure, result_bind_ok]
      dsimp only
      have happ : (((b ++ (#[(44 : U8), (32 : U8)] : OdinString)) ++ sqlStrLitSpec (cols[m + 1]'hlt)) ++ (#[(44 : U8), (32 : U8), (95 : U8), (99 : U8), (46 : U8)] : OdinString)) ++ quoteIdentSpec (cols[m + 1]'hlt) .SQLITE = (b ++ sCommaSpace) ++ p0 := by
        unfold p0 sqJsonPairSpec sCommaSpace sCommaSpaceC; simp only [Array.append_assoc]
      rw [happ]
      have hih := ih (m + 2) (b ++ sCommaSpace ++ p0) (by omega)
      dsimp only at hih
      rw [hih]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [array_toList_drop_eq_cons cols (m + 1) hlt, List.map_cons, List.foldl_cons]

private theorem cte_pg_tail_false (b0 a1 tbl a2 fk a3 pk a4 a5 a6 al a7 : OdinString) :
    ((((b0.push 41 ++ a1) ++ tbl) ++
        ((((((a2 ++ fk) ++ a3) ++ pk) ++ a4) ++ fk) ++ a5)) ++
        (((a6 ++ al) ++ a7) ++ pk)) =
      ((((((((((((((b0 ++ #[41]) ++ #[]) ++ a1) ++ tbl) ++ a2) ++ fk) ++
        a3) ++ pk) ++ a4) ++ fk) ++ a5) ++ a6) ++ al) ++
        a7) ++ pk := by
  have hpush_app : b0.push (41 : U8) = b0 ++ #[41] := by apply Array.toList_inj.mp; simp
  simp only [hpush_app, Array.append_assoc, Array.empty_append]

private theorem cte_pg_tail_true (b0 a0 ord a1 tbl a2 fk a3 pk a4 a5 a6 al a7 : OdinString) :
    ((((((b0.push 41 ++ a0) ++ ord) ++ a1) ++ tbl) ++
        ((((((a2 ++ fk) ++ a3) ++ pk) ++ a4) ++ fk) ++ a5)) ++
        (((a6 ++ al) ++ a7) ++ pk)) =
      ((((((((((((((b0 ++ #[41]) ++ (a0 ++ ord)) ++ a1) ++ tbl) ++ a2) ++ fk) ++
        a3) ++ pk) ++ a4) ++ fk) ++ a5) ++ a6) ++ al) ++
        a7) ++ pk := by
  have hpush_app : b0.push (41 : U8) = b0 ++ #[41] := by apply Array.toList_inj.mp; simp
  simp only [hpush_app, Array.append_assoc]

private theorem cte_sq_tail_false (b0 a1 tbl a2 fk a3 pk a4 a5 a6 a7 al a8 : OdinString) :
    (((((b0 ++ a1) ++ tbl) ++
        ((((a2 ++ fk) ++ a3) ++ pk) ++ a4)) ++
        ((a5 ++ fk) ++ a6)) ++
        (((a7 ++ al) ++ a8) ++ pk)) =
      ((((((((((((((b0 ++ a1) ++ tbl) ++ a2) ++ fk) ++
        a3) ++ pk) ++ a4) ++ #[]) ++ a5) ++ fk) ++ a6) ++
        a7) ++ al) ++ a8) ++ pk := by
  simp only [Array.append_assoc, Array.empty_append]

private theorem cte_sq_tail_true (b0 a1 tbl a2 fk a3 pk a4 a0 ord a5 a6 a7 al a8 : OdinString) :
    (((((((b0 ++ a1) ++ tbl) ++
        ((((a2 ++ fk) ++ a3) ++ pk) ++ a4)) ++
        a0) ++ ord) ++
        ((a5 ++ fk) ++ a6)) ++
        (((a7 ++ al) ++ a8) ++ pk)) =
      ((((((((((((((b0 ++ a1) ++ tbl) ++ a2) ++ fk) ++
        a3) ++ pk) ++ a4) ++ (a0 ++ ord)) ++ a5) ++ fk) ++ a6) ++
        a7) ++ al) ++ a8) ++ pk := by
  simp only [Array.append_assoc]

private theorem odinStringConcatenate_2 (a b : OdinString)
    (hsz : (a.size + b.size : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b] = .ok (a ++ b) := by
  have h := odinStringConcatenate_exact #[a, b]
    (by simp) (by simp [i64MaxInt]) (by
      simp only [List.foldl_cons, List.foldl_nil, Array.empty_append, Array.size_append]
      omega)
  simpa only [List.toList_toArray, List.foldl_cons, List.foldl_nil, Array.empty_append] using h

private theorem odinStringConcatenate_3 (a b c : OdinString)
    (hsz : (a.size + b.size + c.size : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b, c] = .ok ((a ++ b) ++ c) := by
  have h := odinStringConcatenate_exact #[a, b, c]
    (by simp) (by simp [i64MaxInt]) (by
      simp only [List.foldl_cons, List.foldl_nil, Array.empty_append, Array.size_append]
      omega)
  simpa only [List.toList_toArray, List.foldl_cons, List.foldl_nil, Array.empty_append] using h

private theorem odinStringConcatenate_4 (a b c d : OdinString)
    (hsz : (a.size + b.size + c.size + d.size : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b, c, d] = .ok (((a ++ b) ++ c) ++ d) := by
  have h := odinStringConcatenate_exact #[a, b, c, d]
    (by simp) (by simp [i64MaxInt]) (by
      simp only [List.foldl_cons, List.foldl_nil, Array.empty_append, Array.size_append]
      omega)
  simpa only [List.toList_toArray, List.foldl_cons, List.foldl_nil, Array.empty_append] using h

private theorem odinStringConcatenate_5 (a b c d e : OdinString)
    (hsz : (a.size + b.size + c.size + d.size + e.size : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b, c, d, e] = .ok ((((a ++ b) ++ c) ++ d) ++ e) := by
  have h := odinStringConcatenate_exact #[a, b, c, d, e]
    (by simp) (by simp [i64MaxInt]) (by
      simp only [List.foldl_cons, List.foldl_nil, Array.empty_append, Array.size_append]
      omega)
  simpa only [List.toList_toArray, List.foldl_cons, List.foldl_nil, Array.empty_append] using h

private theorem odinStringConcatenate_7 (a b c d e f g : OdinString)
    (hsz : (a.size + b.size + c.size + d.size + e.size + f.size + g.size : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b, c, d, e, f, g] = .ok ((((((a ++ b) ++ c) ++ d) ++ e) ++ f) ++ g) := by
  have h := odinStringConcatenate_exact #[a, b, c, d, e, f, g]
    (by simp) (by simp [i64MaxInt]) (by
      simp only [List.foldl_cons, List.foldl_nil, Array.empty_append, Array.size_append]
      omega)
  simpa only [List.toList_toArray, List.foldl_cons, List.foldl_nil, Array.empty_append] using h

private theorem emit_cte_hash_rel_sql_exact_pg (spec : Cte_Hash_Rel_Spec)
    (hne : 0 < spec.child_cols.size)
    (hcols_len : (spec.child_cols.size : Int) ≤ i64MaxInt)
    (hne_meta : spec.parent_sql ≠ #[] ∧ spec.parent_col ≠ #[] ∧ spec.rel_alias ≠ #[] ∧
      spec.child_table ≠ #[] ∧ spec.child_fk ≠ #[])
    (h_child : isAsciiStr spec.child_table ∧ (spec.child_table.size : Int) ≤ i64MaxInt)
    (h_fk : isAsciiStr spec.child_fk ∧ (4 * spec.child_fk.size + 2 * spec.parent_col.size + 128 : Int) ≤ i64MaxInt)
    (h_pk : isAsciiStr spec.parent_col ∧ (2 * spec.parent_col.size + 2 * spec.rel_alias.size + 128 : Int) ≤ i64MaxInt)
    (h_alias : isAsciiStr spec.rel_alias ∧ (spec.rel_alias.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < spec.child_cols.size),
      spec.child_cols[j]'hj ≠ #[] ∧
      isAsciiStr (spec.child_cols[j]'hj) ∧ (3 * (spec.child_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    emit_cte_hash_rel_sql spec .POSTGRES = Result.ok (emitCteHashRelSqlSpec spec .POSTGRES, true) := by
  unfold emit_cte_hash_rel_sql emitCteHashRelSqlSpec
  have hlen0 : sliceLen spec.child_cols = .ok (Int64.ofInt (spec.child_cols.size : Int)) :=
    sliceLen_ok spec.child_cols hcols_len
  have hne0 : (Int64.ofInt (spec.child_cols.size : Int) == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg Int64.toInt heq
    rw [int64_toInt_ofInt_nat hcols_len] at h1
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  have hm1 : (spec.parent_sql == #[]) = false := beq_false_of_ne hne_meta.1
  have hm2 : (spec.parent_col == #[]) = false := beq_false_of_ne hne_meta.2.1
  have hm3 : (spec.rel_alias == #[]) = false := beq_false_of_ne hne_meta.2.2.1
  have hm4 : (spec.child_table == #[]) = false := beq_false_of_ne hne_meta.2.2.2.1
  have hm5 : (spec.child_fk == #[]) = false := beq_false_of_ne hne_meta.2.2.2.2
  have hqc := dialect_quote_ident_exact spec.child_table .POSTGRES h_child.1 h_child.2
  have hqfk := dialect_quote_ident_exact spec.child_fk .POSTGRES h_fk.1 (by omega)
  have hqpk := dialect_quote_ident_exact spec.parent_col .POSTGRES h_pk.1 (by omega)
  have hqa := dialect_quote_ident_exact spec.rel_alias .POSTGRES h_alias.1 h_alias.2
  have hqfk_sz := quoteIdentSpec_size_le spec.child_fk .POSTGRES
  have hqpk_sz := quoteIdentSpec_size_le spec.parent_col .POSTGRES
  have hqa_sz := quoteIdentSpec_size_le spec.rel_alias .POSTGRES
  have hnot_c : ¬ ((spec.child_cols.size : Int) > i64MaxInt) := by omega
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlen0, hne0,
    hm1, hm2, hm3, hm4, hm5, result_bind_ok]
  have hp_false : (pure false : Result Bool) = Result.ok false := rfl
  simp only [hp_false, result_bind_ok, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold sliceLoop
  simp only [hnot_c, ↓reduceIte]
  rw [sliceLoopAux_no_empty spec.child_cols (false, (#[] : OdinString)) ((#[] : OdinString), false) _
    (fun s _ bst => by cases hs : (s == #[]) <;> simp [result_pure])
    spec.child_cols.size 0 (Nat.sub_zero _) (fun j hj _ => (hcols_ok j hj).1), result_bind_ok]
  dsimp only
  simp only [hqc, hqfk, hqpk, hqa, result_bind_ok, beq_self_eq_true, Array.empty_append, ↓reduceIte]
  have hloop := sliceLoopAux_cte_pg spec.child_cols false
    (quoteIdentSpec spec.rel_alias .POSTGRES) (quoteIdentSpec spec.child_table .POSTGRES)
    (quoteIdentSpec spec.child_fk .POSTGRES) (quoteIdentSpec spec.parent_col .POSTGRES) #[]
    hcols_len (fun j hj => (hcols_ok j hj).2) spec.child_cols.size 0
    (((((sWithP ++ spec.parent_sql) ++ sAggSelect) ++ quoteIdentSpec spec.child_fk .POSTGRES) ++ sAsFkComma) ++ sPgJsonbAggOpen)
    (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop
  dsimp only [sWithP, sAggSelect, sAsFkComma, sPgJsonbAggOpen] at hloop
  rw [hloop, result_bind_ok]
  dsimp only
  have hcat1 := odinStringConcatenate_7 sSpaceWhereSpace (quoteIdentSpec spec.child_fk .POSTGRES)
    sInSelect (quoteIdentSpec spec.parent_col .POSTGRES) sFromPGroupBy
    (quoteIdentSpec spec.child_fk .POSTGRES) sCloseParenSpace (by
      have hs1 : sSpaceWhereSpace.size = 7 := rfl
      have hs2 : sInSelect.size = 12 := rfl
      have hs3 : sFromPGroupBy.size = 19 := rfl
      have hs4 : sCloseParenSpace.size = 2 := rfl
      omega)
  have hcat2 := odinStringConcatenate_4 sPgOuterSelect (quoteIdentSpec spec.rel_alias .POSTGRES)
    sOuterFromLeftJoin (quoteIdentSpec spec.parent_col .POSTGRES) (by
      have hs1 : sPgOuterSelect.size = 51 := rfl
      have hs2 : sOuterFromLeftJoin.size = 41 := rfl
      omega)
  dsimp only [sSpaceWhereSpace, sInSelect, sFromPGroupBy, sCloseParenSpace] at hcat1
  dsimp only [sPgOuterSelect, sOuterFromLeftJoin] at hcat2
  cases hord : (spec.order_sql != #[])
  · simp only [Bool.false_eq_true, ↓reduceIte, hcat1, hcat2, result_bind_ok, result_pure]
    dsimp only [sWithP, sAggSelect, sAsFkComma, sPgJsonbAggOpen, sPgAsItemsFrom,
      sSpaceWhereSpace, sInSelect, sFromPGroupBy, sCloseParenSpace, sPgOuterSelect, sOuterFromLeftJoin]
    exact congrArg (fun x => Result.ok (x, true)) (cte_pg_tail_false _ _ _ _ _ _ _ _ _ _ _ _)
  · simp only [↓reduceIte, hcat1, hcat2, result_bind_ok, result_pure]
    dsimp only [sWithP, sAggSelect, sAsFkComma, sPgJsonbAggOpen, sSpaceOrderBySpace, sPgAsItemsFrom,
      sSpaceWhereSpace, sInSelect, sFromPGroupBy, sCloseParenSpace, sPgOuterSelect, sOuterFromLeftJoin]
    exact congrArg (fun x => Result.ok (x, true)) (cte_pg_tail_true _ _ _ _ _ _ _ _ _ _ _ _ _ _)

private theorem emit_cte_hash_rel_sql_exact_sq (spec : Cte_Hash_Rel_Spec)
    (hne : 0 < spec.child_cols.size)
    (hcols_len : (spec.child_cols.size : Int) ≤ i64MaxInt)
    (hne_meta : spec.parent_sql ≠ #[] ∧ spec.parent_col ≠ #[] ∧ spec.rel_alias ≠ #[] ∧
      spec.child_table ≠ #[] ∧ spec.child_fk ≠ #[])
    (h_child : isAsciiStr spec.child_table ∧ (spec.child_table.size : Int) ≤ i64MaxInt)
    (h_fk : isAsciiStr spec.child_fk ∧ (4 * spec.child_fk.size + 2 * spec.parent_col.size + 128 : Int) ≤ i64MaxInt)
    (h_pk : isAsciiStr spec.parent_col ∧ (2 * spec.parent_col.size + 2 * spec.rel_alias.size + 128 : Int) ≤ i64MaxInt)
    (h_alias : isAsciiStr spec.rel_alias ∧ (spec.rel_alias.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < spec.child_cols.size),
      spec.child_cols[j]'hj ≠ #[] ∧
      isAsciiStr (spec.child_cols[j]'hj) ∧ (3 * (spec.child_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    emit_cte_hash_rel_sql spec .SQLITE = Result.ok (emitCteHashRelSqlSpec spec .SQLITE, true) := by
  unfold emit_cte_hash_rel_sql emitCteHashRelSqlSpec
  have hlen0 : sliceLen spec.child_cols = .ok (Int64.ofInt (spec.child_cols.size : Int)) :=
    sliceLen_ok spec.child_cols hcols_len
  have hne0 : (Int64.ofInt (spec.child_cols.size : Int) == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg Int64.toInt heq
    rw [int64_toInt_ofInt_nat hcols_len] at h1
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  have hm1 : (spec.parent_sql == #[]) = false := beq_false_of_ne hne_meta.1
  have hm2 : (spec.parent_col == #[]) = false := beq_false_of_ne hne_meta.2.1
  have hm3 : (spec.rel_alias == #[]) = false := beq_false_of_ne hne_meta.2.2.1
  have hm4 : (spec.child_table == #[]) = false := beq_false_of_ne hne_meta.2.2.2.1
  have hm5 : (spec.child_fk == #[]) = false := beq_false_of_ne hne_meta.2.2.2.2
  have hqc := dialect_quote_ident_exact spec.child_table .SQLITE h_child.1 h_child.2
  have hqfk := dialect_quote_ident_exact spec.child_fk .SQLITE h_fk.1 (by omega)
  have hqpk := dialect_quote_ident_exact spec.parent_col .SQLITE h_pk.1 (by omega)
  have hqa := dialect_quote_ident_exact spec.rel_alias .SQLITE h_alias.1 h_alias.2
  have hqfk_sz := quoteIdentSpec_size_le spec.child_fk .SQLITE
  have hqpk_sz := quoteIdentSpec_size_le spec.parent_col .SQLITE
  have hqa_sz := quoteIdentSpec_size_le spec.rel_alias .SQLITE
  have hnot_c : ¬ ((spec.child_cols.size : Int) > i64MaxInt) := by omega
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hlen0, hne0,
    hm1, hm2, hm3, hm4, hm5, result_bind_ok]
  have hp_false : (pure false : Result Bool) = Result.ok false := rfl
  simp only [hp_false, result_bind_ok, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold sliceLoop
  simp only [hnot_c, ↓reduceIte]
  rw [sliceLoopAux_no_empty spec.child_cols (false, (#[] : OdinString)) ((#[] : OdinString), false) _
    (fun s _ bst => by cases hs : (s == #[]) <;> simp [result_pure])
    spec.child_cols.size 0 (Nat.sub_zero _) (fun j hj _ => (hcols_ok j hj).1), result_bind_ok]
  dsimp only
  simp only [hqc, hqfk, hqpk, hqa, result_bind_ok, Array.empty_append]
  have hnotpg : (dialect_Dialect.SQLITE == dialect_Dialect.POSTGRES) = false := rfl
  simp only [hnotpg, Bool.false_eq_true, ↓reduceIte]
  have hloop := sliceLoopAux_cte_sq spec.child_cols false
    (quoteIdentSpec spec.rel_alias .SQLITE) (quoteIdentSpec spec.child_table .SQLITE)
    (quoteIdentSpec spec.child_fk .SQLITE) (quoteIdentSpec spec.parent_col .SQLITE) #[]
    hcols_len (fun j hj => (hcols_ok j hj).2) spec.child_cols.size 0
    (((((sWithP ++ spec.parent_sql) ++ sAggSelect) ++ quoteIdentSpec spec.child_fk .SQLITE) ++ sAsFkComma) ++ sSqJsonGroupOpen)
    (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop
  dsimp only [sWithP, sAggSelect, sAsFkComma, sSqJsonGroupOpen] at hloop
  rw [hloop, result_bind_ok]
  dsimp only
  have hcat1 := odinStringConcatenate_5 sSpaceWhereSpace (quoteIdentSpec spec.child_fk .SQLITE)
    sInSelect (quoteIdentSpec spec.parent_col .SQLITE) sFromPClose (by
      have hs1 : sSpaceWhereSpace.size = 7 := rfl
      have hs2 : sInSelect.size = 12 := rfl
      have hs3 : sFromPClose.size = 9 := rfl
      omega)
  have hcat2 := odinStringConcatenate_3 sSqCloseGroupBy (quoteIdentSpec spec.child_fk .SQLITE) sCloseParenSpace (by
      have hs1 : sSqCloseGroupBy.size = 17 := rfl
      have hs2 : sCloseParenSpace.size = 2 := rfl
      omega)
  have hcat3 := odinStringConcatenate_4 sSqOuterSelect (quoteIdentSpec spec.rel_alias .SQLITE)
    sOuterFromLeftJoin (quoteIdentSpec spec.parent_col .SQLITE) (by
      have hs1 : sSqOuterSelect.size = 44 := rfl
      have hs2 : sOuterFromLeftJoin.size = 41 := rfl
      omega)
  dsimp only [sSpaceWhereSpace, sInSelect, sFromPClose] at hcat1
  dsimp only [sSqCloseGroupBy, sCloseParenSpace] at hcat2
  dsimp only [sSqOuterSelect, sOuterFromLeftJoin] at hcat3
  rw [hcat1, result_bind_ok]
  cases hord : (spec.order_sql != #[])
  · simp only [Bool.false_eq_true, ↓reduceIte, hcat2, hcat3, result_bind_ok, result_pure]
    dsimp only [sWithP, sAggSelect, sAsFkComma, sSqJsonGroupOpen, sSqAsItemsFromSub,
      sSpaceWhereSpace, sInSelect, sFromPClose, sSqCloseGroupBy, sCloseParenSpace,
      sSqOuterSelect, sOuterFromLeftJoin]
    exact congrArg (fun x => Result.ok (x, true)) (cte_sq_tail_false _ _ _ _ _ _ _ _ _ _ _ _ _)
  · simp only [↓reduceIte, hcat2, hcat3, result_bind_ok, result_pure]
    dsimp only [sWithP, sAggSelect, sAsFkComma, sSqJsonGroupOpen, sSqAsItemsFromSub,
      sSpaceWhereSpace, sInSelect, sFromPClose, sSpaceOrderBySpace, sSqCloseGroupBy, sCloseParenSpace,
      sSqOuterSelect, sOuterFromLeftJoin]
    exact congrArg (fun x => Result.ok (x, true)) (cte_sq_tail_true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- Exact specification for patched `miss_fuse.odin:emit_cte_hash_rel_sql` on PostgreSQL and SQLite
    with single-quote escaping (`write_sql_str_lit`) and non-empty metadata validation. -/
theorem emit_cte_hash_rel_sql_exact (spec : Cte_Hash_Rel_Spec) (dial : dialect_Dialect)
    (hdial : dial = .POSTGRES ∨ dial = .SQLITE)
    (hne : 0 < spec.child_cols.size)
    (hcols_len : (spec.child_cols.size : Int) ≤ i64MaxInt)
    (hne_meta : spec.parent_sql ≠ #[] ∧ spec.parent_col ≠ #[] ∧ spec.rel_alias ≠ #[] ∧
      spec.child_table ≠ #[] ∧ spec.child_fk ≠ #[])
    (h_child : isAsciiStr spec.child_table ∧ (spec.child_table.size : Int) ≤ i64MaxInt)
    (h_fk : isAsciiStr spec.child_fk ∧ (4 * spec.child_fk.size + 2 * spec.parent_col.size + 128 : Int) ≤ i64MaxInt)
    (h_pk : isAsciiStr spec.parent_col ∧ (2 * spec.parent_col.size + 2 * spec.rel_alias.size + 128 : Int) ≤ i64MaxInt)
    (h_alias : isAsciiStr spec.rel_alias ∧ (spec.rel_alias.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < spec.child_cols.size),
      spec.child_cols[j]'hj ≠ #[] ∧
      isAsciiStr (spec.child_cols[j]'hj) ∧ (3 * (spec.child_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    emit_cte_hash_rel_sql spec dial = Result.ok (emitCteHashRelSqlSpec spec dial, true) := by
  rcases hdial with rfl | rfl
  · exact emit_cte_hash_rel_sql_exact_pg spec hne hcols_len hne_meta h_child h_fk h_pk h_alias hcols_ok
  · exact emit_cte_hash_rel_sql_exact_sq spec hne hcols_len hne_meta h_child h_fk h_pk h_alias hcols_ok

private theorem isAscii_of_all (s : OdinString)
    (h : s.toList.all (fun b => b < (128 : U8)) = true) : isAsciiStr s := by
  intro j hj
  exact of_decide_eq_true ((List.all_eq_true.mp h) (s[j]'hj) (Array.getElem_mem_toList hj))

private theorem hasSubstringAt_append_middle (pre mid suf : OdinString) :
    hasSubstringAt (pre ++ mid ++ suf) mid pre.size := by
  unfold hasSubstringAt
  constructor
  · simp only [Array.size_append]; omega
  · apply Array.ext
    · simp only [Array.size_extract, Array.size_append]; omega
    · intro i hi1 hi2
      rw [Array.getElem_extract, Array.getElem_append_left (by simp only [Array.size_append]; omega),
          Array.getElem_append_right (by omega)]
      simp

private theorem hasSubstringAt_append_prefix (mid suf : OdinString) :
    hasSubstringAt (mid ++ suf) mid 0 := by
  have h := hasSubstringAt_append_middle #[] mid suf
  simpa using h

private theorem isAsciiStr_append {a b : OdinString} (ha : isAsciiStr a) (hb : isAsciiStr b) :
    isAsciiStr (a ++ b) := by
  intro j hj
  by_cases hlt : j < a.size
  · rw [Array.getElem_append_left hlt]; exact ha j hlt
  · rw [Array.getElem_append_right (Nat.le_of_not_lt hlt)]
    exact hb (j - a.size) (by simp only [Array.size_append] at hj; omega)

private theorem cte_wSqliCol_ok : ∀ (j : Nat) (hj : j < wCteSqliSpec.child_cols.size),
    wCteSqliSpec.child_cols[j]'hj ≠ #[] ∧
    isAsciiStr (wCteSqliSpec.child_cols[j]'hj) ∧ (3 * (wCteSqliSpec.child_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt := by
  intro j hj
  have hj0 : j = 0 := by simp [wCteSqliSpec] at hj; omega
  subst hj0
  change wSqliCol ≠ #[] ∧ isAsciiStr wSqliCol ∧ (3 * wSqliCol.size + 16 : Int) ≤ i64MaxInt
  exact ⟨by decide, isAscii_of_all wSqliCol (by decide), by decide⟩

private theorem pgJsonPairSpec_sqli_pg : pgJsonPairSpec wSqliCol .POSTGRES = wCteEscapedPgSub := by
  have hq : quoteIdentSpec wSqliCol .POSTGRES =
      #[34, 97, 39, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34] := by decide
  unfold pgJsonPairSpec
  rw [hq]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pgJsonPairSpec_sqli_sq : pgJsonPairSpec wSqliCol .SQLITE = wCteEscapedPgSub := by
  have hq : quoteIdentSpec wSqliCol .SQLITE =
      #[34, 97, 39, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34] := by decide
  unfold pgJsonPairSpec
  rw [hq]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem sqJsonPairSpec_sqli_sq : sqJsonPairSpec wSqliCol .SQLITE = wCteEscapedSqSub := by
  have hq : quoteIdentSpec wSqliCol .SQLITE =
      #[34, 97, 39, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34] := by decide
  unfold sqJsonPairSpec
  rw [hq]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem cte_fix_m4_pg :
    ∃ sql_pg : OdinString,
      emit_cte_hash_rel_sql wCteSqliSpec .POSTGRES = .ok (sql_pg, true) ∧
      ∃ off, hasSubstringAt sql_pg wCteEscapedPgSub off := by
  have hpg := emit_cte_hash_rel_sql_exact_pg wCteSqliSpec (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide, by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩ cte_wSqliCol_ok
  refine ⟨_, hpg, ?_⟩
  unfold emitCteHashRelSqlSpec
  simp only [beq_self_eq_true, ↓reduceIte, wCteSqliSpec, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, pgJsonPairSpec_sqli_pg]
  refine ⟨(sWithP ++ sParentSql ++ sAggSelect ++ quoteIdentSpec sPostId .POSTGRES ++ sAsFkComma ++ sPgJsonbAggOpen).size, ?_⟩
  have hsub := hasSubstringAt_append_middle
    (sWithP ++ sParentSql ++ sAggSelect ++ quoteIdentSpec sPostId .POSTGRES ++ sAsFkComma ++ sPgJsonbAggOpen)
    wCteEscapedPgSub
    (#[41] ++ (if (#[] : OdinString) != #[] then sSpaceOrderBySpace ++ #[] else #[]) ++ sPgAsItemsFrom ++ quoteIdentSpec sComments .POSTGRES ++
      sSpaceWhereSpace ++ quoteIdentSpec sPostId .POSTGRES ++ sInSelect ++
      quoteIdentSpec sId .POSTGRES ++ sFromPGroupBy ++ quoteIdentSpec sPostId .POSTGRES ++
      sCloseParenSpace ++ sPgOuterSelect ++ quoteIdentSpec sComments .POSTGRES ++
      sOuterFromLeftJoin ++ quoteIdentSpec sId .POSTGRES)
  simp only [Array.append_assoc] at hsub ⊢
  exact hsub

private theorem cte_fix_m4_sq :
    ∃ sql_sq : OdinString,
      emit_cte_hash_rel_sql wCteSqliSpec .SQLITE = .ok (sql_sq, true) ∧
      ∃ off, hasSubstringAt sql_sq wCteEscapedSqSub off := by
  have hsq := emit_cte_hash_rel_sql_exact_sq wCteSqliSpec (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide, by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩ cte_wSqliCol_ok
  refine ⟨_, hsq, ?_⟩
  unfold emitCteHashRelSqlSpec
  have hnp : (dialect_Dialect.SQLITE == dialect_Dialect.POSTGRES) = false := rfl
  simp only [hnp, Bool.false_eq_true, ↓reduceIte, wCteSqliSpec, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, sqJsonPairSpec_sqli_sq]
  refine ⟨(sWithP ++ sParentSql ++ sAggSelect ++ quoteIdentSpec sPostId .SQLITE ++ sAsFkComma ++ sSqJsonGroupOpen).size, ?_⟩
  have hsub := hasSubstringAt_append_middle
    (sWithP ++ sParentSql ++ sAggSelect ++ quoteIdentSpec sPostId .SQLITE ++ sAsFkComma ++ sSqJsonGroupOpen)
    wCteEscapedSqSub
    (sSqAsItemsFromSub ++ quoteIdentSpec sComments .SQLITE ++
      sSpaceWhereSpace ++ quoteIdentSpec sPostId .SQLITE ++ sInSelect ++
      quoteIdentSpec sId .SQLITE ++ sFromPClose ++ (if (#[] : OdinString) != #[] then sSpaceOrderBySpace ++ #[] else #[]) ++
      sSqCloseGroupBy ++ quoteIdentSpec sPostId .SQLITE ++ sCloseParenSpace ++
      sSqOuterSelect ++ quoteIdentSpec sComments .SQLITE ++
      sOuterFromLeftJoin ++ quoteIdentSpec sId .SQLITE)
  simp only [Array.append_assoc] at hsub ⊢
  exact hsub

/-- Post-fix M4 & M5 soundness for `emit_cte_hash_rel_sql`:
    1. **Universal SQLi-freedom (`write_sql_str_lit`)**: for EVERY byte string `col`,
       `write_sql_str_lit (some b) col = .ok (some (b ++ sqlStrLitSpec col))` where
       `sqlStrLitSpec col` is enclosed in `'...'` and EVERY interior `'` is strictly doubled
       (`AllQuotesDoubled 39 (escapeQuoteBytes 39 col.toList)`).
    2. **Adversarial SQLi witness neutralized (Postgres & SQLite)**: `col = "a'); DROP TABLE users; --"`
       emits escaped `'a''); DROP TABLE users; --'` in both dialects.
    3. **Empty metadata rejected (Postgres & SQLite)**: `wCteEmptyMetaSpec` returns `.ok (#[], false)`. -/
theorem emit_cte_hash_rel_sql_sqli_safe_and_metadata_guarded :
    (∀ (b col : OdinString), (col.size : Int) ≤ i64MaxInt →
      write_sql_str_lit (some b) col = .ok (some (b ++ sqlStrLitSpec col)) ∧
      AllQuotesDoubled (39 : U8) (escapeQuoteBytes (39 : U8) col.toList)) ∧
    (∃ sql_pg : OdinString,
      emit_cte_hash_rel_sql wCteSqliSpec .POSTGRES = .ok (sql_pg, true) ∧
      ∃ off, hasSubstringAt sql_pg wCteEscapedPgSub off) ∧
    (∃ sql_sq : OdinString,
      emit_cte_hash_rel_sql wCteSqliSpec .SQLITE = .ok (sql_sq, true) ∧
      ∃ off, hasSubstringAt sql_sq wCteEscapedSqSub off) ∧
    (emit_cte_hash_rel_sql wCteEmptyMetaSpec .POSTGRES = .ok (#[], false)) ∧
    (emit_cte_hash_rel_sql wCteEmptyMetaSpec .SQLITE = .ok (#[], false)) := by
  refine ⟨fun b col hmax => ⟨write_sql_str_lit_exact b col hmax, escapeQuoteBytes_allQuotesDoubled 39 col.toList⟩,
    cte_fix_m4_pg, cte_fix_m4_sq, ?_, ?_⟩
  · exact (emit_cte_hash_rel_sql_rejects_unsupported_and_empty wCteEmptyMetaSpec).2.2.2.2 (by decide) (Or.inl rfl) .POSTGRES
  · exact (emit_cte_hash_rel_sql_rejects_unsupported_and_empty wCteEmptyMetaSpec).2.2.2.2 (by decide) (Or.inl rfl) .SQLITE

/-! ## Part 4: `emit_factorized_pool_cte` Exact Spec & Post-Fix Soundness -/

/-- Unsupported dialects (`DUCKDB`, `MYSQL`, `CLICKHOUSE`), empty `entity_cols`, empty `id_unions`,
    empty `entity_table`, empty `entity_pk`, any empty col in `entity_cols`, and any empty query
    in `id_unions` are all rejected cleanly with `.ok (#[], #[], false)`. -/
theorem emit_factorized_pool_cte_rejects_unsupported_and_empty (spec : Factorized_Pool_Spec) :
    emit_factorized_pool_cte spec .DUCKDB = .ok (#[], #[], false) ∧
    emit_factorized_pool_cte spec .MYSQL = .ok (#[], #[], false) ∧
    emit_factorized_pool_cte spec .CLICKHOUSE = .ok (#[], #[], false) ∧
    (spec.entity_cols = #[] → ∀ d : dialect_Dialect, emit_factorized_pool_cte spec d = .ok (#[], #[], false)) ∧
    (spec.id_unions = #[] → (spec.entity_cols.size : Int) ≤ i64MaxInt →
      ∀ d : dialect_Dialect, emit_factorized_pool_cte spec d = .ok (#[], #[], false)) ∧
    ((spec.entity_cols.size : Int) ≤ i64MaxInt → (spec.id_unions.size : Int) ≤ i64MaxInt →
      (spec.entity_table = #[] ∨ spec.entity_pk = #[] ∨
       (∃ (j : Nat) (hj : j < spec.entity_cols.size), spec.entity_cols[j]'hj = #[]) ∨
       (∃ (j : Nat) (hj : j < spec.id_unions.size), spec.id_unions[j]'hj = #[])) →
      ∀ d : dialect_Dialect, emit_factorized_pool_cte spec d = .ok (#[], #[], false)) := by
  have h0ok : sliceLen (#[] : OdinSlice OdinString) = .ok (0 : I64) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold emit_factorized_pool_cte; rfl
  · unfold emit_factorized_pool_cte; rfl
  · unfold emit_factorized_pool_cte; rfl
  · intro he d
    unfold emit_factorized_pool_cte
    cases d
    · simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        he, h0ok, beq_self_eq_true, Bool.true_or, result_bind_ok, result_pure]
    · rfl
    · simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        he, h0ok, beq_self_eq_true, Bool.true_or, result_bind_ok, result_pure]
    · rfl
    · rfl
  · intro hu hcl d
    unfold emit_factorized_pool_cte
    cases d
    · simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        sliceLen_ok spec.entity_cols hcl, hu, h0ok, result_bind_ok, result_pure]
      cases (Int64.ofInt (spec.entity_cols.size : Int) == (0 : I64))
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, result_bind_ok, Bool.true_or]
      · simp only [↓reduceIte, Bool.true_or, result_bind_ok]
    · rfl
    · simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        sliceLen_ok spec.entity_cols hcl, hu, h0ok, result_bind_ok, result_pure]
      cases (Int64.ofInt (spec.entity_cols.size : Int) == (0 : I64))
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, result_bind_ok, Bool.true_or]
      · simp only [↓reduceIte, Bool.true_or, result_bind_ok]
    · rfl
    · rfl
  · intro hcl hul hbad d
    have hrun : ∀ (hd : d = .POSTGRES ∨ d = .SQLITE),
        emit_factorized_pool_cte spec d = .ok (#[], #[], false) := by
      intro hd
      unfold emit_factorized_pool_cte
      have hd_f : ((d != dialect_Dialect.POSTGRES) && (d != dialect_Dialect.SQLITE)) = false := by
        rcases hd with rfl | rfl <;> rfl
      simp only [hd_f, Bool.false_eq_true, ↓reduceIte, sliceLen_ok spec.entity_cols hcl,
        sliceLen_ok spec.id_unions hul, result_bind_ok, result_pure]
      cases hc0 : (Int64.ofInt (spec.entity_cols.size : Int) == (0 : I64))
      · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
        cases hu0 : (Int64.ofInt (spec.id_unions.size : Int) == (0 : I64))
        · simp only [Bool.false_or]
          rcases hbad with ht | hp | ⟨j, hj, hce⟩ | ⟨j, hj, hue⟩
          · simp [ht]
          · simp [hp]
          · cases ht : (spec.entity_table == #[]) <;> cases hp : (spec.entity_pk == #[])
            · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              unfold sliceLoop
              have hnotc : ¬ ((spec.entity_cols.size : Int) > i64MaxInt) := by omega
              simp only [hnotc, ↓reduceIte]
              rw [sliceLoopAux_has_empty spec.entity_cols ((#[] : OdinString), false, (#[] : OdinString))
                ((#[] : OdinString), (#[] : OdinString), false) _
                (fun s _ bst => by cases hs : (s == #[]) <;> simp)
                spec.entity_cols.size 0 (Nat.sub_zero _) ⟨j, hj, Nat.zero_le _, hce⟩]
              rfl
            · simp
            · simp
            · simp
          · cases ht : (spec.entity_table == #[]) <;> cases hp : (spec.entity_pk == #[])
            · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              unfold sliceLoop
              have hnotc : ¬ ((spec.entity_cols.size : Int) > i64MaxInt) := by omega
              have hnotu : ¬ ((spec.id_unions.size : Int) > i64MaxInt) := by omega
              simp only [hnotc, hnotu, ↓reduceIte]
              by_cases hce : ∃ (k : Nat) (hk : k < spec.entity_cols.size), spec.entity_cols[k]'hk = #[]
              · rcases hce with ⟨k, hk, hke⟩
                rw [sliceLoopAux_has_empty spec.entity_cols ((#[] : OdinString), false, (#[] : OdinString))
                  ((#[] : OdinString), (#[] : OdinString), false) _
                  (fun s _ bst => by cases hs : (s == #[]) <;> simp)
                  spec.entity_cols.size 0 (Nat.sub_zero _) ⟨k, hk, Nat.zero_le _, hke⟩]
                rfl
              · have hnoce : ∀ (k : Nat) (hk : k < spec.entity_cols.size), 0 ≤ k → spec.entity_cols[k]'hk ≠ #[] :=
                  fun k hk _ he => hce ⟨k, hk, he⟩
                rw [sliceLoopAux_no_empty spec.entity_cols ((#[] : OdinString), false, (#[] : OdinString))
                  ((#[] : OdinString), (#[] : OdinString), false) _
                  (fun s _ bst => by cases hs : (s == #[]) <;> simp)
                  spec.entity_cols.size 0 (Nat.sub_zero _) hnoce, result_bind_ok]
                dsimp only
                rw [sliceLoopAux_has_empty spec.id_unions ((#[] : OdinString), false, (#[] : OdinString))
                  ((#[] : OdinString), (#[] : OdinString), false) _
                  (fun s _ bst => by cases hs : (s == #[]) <;> simp)
                  spec.id_unions.size 0 (Nat.sub_zero _) ⟨j, hj, Nat.zero_le _, hue⟩]
                rfl
            · simp
            · simp
            · simp
        · simp only [↓reduceIte, Bool.true_or]
      · simp only [↓reduceIte, Bool.true_or, result_bind_ok]
    cases d with
    | SQLITE => exact hrun (Or.inr rfl)
    | POSTGRES => exact hrun (Or.inl rfl)
    | DUCKDB => unfold emit_factorized_pool_cte; rfl
    | MYSQL => unfold emit_factorized_pool_cte; rfl
    | CLICKHOUSE => unfold emit_factorized_pool_cte; rfl

private theorem sliceLoopAux_pool_cols (cols : OdinSlice OdinString) (dial : dialect_Dialect)
    (cte_sql : OdinString) (ok_v : OdinBool) (q_out q_pk q_pool q_tbl select_expr : OdinString)
    (hcols_len : (cols.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < cols.size),
      isAsciiStr (cols[j]'hj) ∧ (3 * (cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    ∀ (k idx : Nat) (cb : OdinString),
      cols.size - idx = k →
      sliceLoopAux (ρ := OdinString × OdinString × OdinBool) cols idx (cb, cte_sql, ok_v, q_out, q_pk, q_pool, q_tbl, select_expr)
        (fun (col : OdinString) (i : I64) (__bst_94 : (OdinString × OdinString × OdinBool × OdinString × OdinString × OdinString × OdinString × OdinString)) => do
          let (__bst_94_cb, __bst_94_cte_sql, __bst_94_ok, __bst_94_q_out, __bst_94_q_pk, __bst_94_q_pool, __bst_94_q_tbl, __bst_94_select_expr) := __bst_94
          let mut cb : OdinString := __bst_94_cb
          let mut cte_sql : OdinString := __bst_94_cte_sql
          let mut ok : OdinBool := __bst_94_ok
          let mut q_out : OdinString := __bst_94_q_out
          let mut q_pk : OdinString := __bst_94_q_pk
          let mut q_pool : OdinString := __bst_94_q_pool
          let mut q_tbl : OdinString := __bst_94_q_tbl
          let mut select_expr : OdinString := __bst_94_select_expr
          if (i > (0 : I64)) then do
            cb := cb ++ ((#[(44 : U8), (32 : U8)] : OdinString))
          cb := cb ++ ((← dialect_quote_ident (col) (dial)))
          return LoopStep.cont (cb, cte_sql, ok, q_out, q_pk, q_pool, q_tbl, select_expr))
      = .ok (.done (
          (if idx = 0 then
            cb ++ joinSep sCommaSpace ((cols.toList.drop 0).map (fun c => quoteIdentSpec c dial))
          else
            ((cols.toList.drop idx).map (fun c => quoteIdentSpec c dial)).foldl
              (fun acc q => acc ++ sCommaSpace ++ q) cb),
          cte_sql, ok_v, q_out, q_pk, q_pool, q_tbl, select_expr)) := by
  intro k
  induction k with
  | zero =>
    intro idx cb hk
    have hnot : ¬ idx < cols.size := by omega
    unfold sliceLoopAux
    simp only [hnot, ↓reduceDIte]
    cases idx with
    | zero =>
      have h0 : cols.toList = [] := by simpa [List.drop_zero] using array_toList_drop_ge_nil cols 0 hnot
      simp [h0, joinSep]
    | succ m =>
      rw [array_toList_drop_ge_nil cols (m + 1) hnot]; simp
  | succ k' ih =>
    intro idx cb hk
    have hlt : idx < cols.size := by omega
    obtain ⟨hascii, hsz⟩ := hcols_ok idx hlt
    have hq := dialect_quote_ident_exact (cols[idx]'hlt) dial hascii (by omega)
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte]
    let q0 := quoteIdentSpec (cols[idx]'hlt) dial
    cases idx with
    | zero =>
      have hng : ¬ (Int64.ofInt ((0 : Nat) : Int) > (0 : I64)) := by decide
      simp only [hng, ↓reduceIte]
      rw [hq, result_bind_ok]
      rw [result_pure, result_bind_ok]
      dsimp only
      have hih := ih 1 (cb ++ q0) (by omega)
      dsimp only at hih
      rw [hih]
      simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [array_toList_drop_eq_cons cols 0 hlt, List.map_cons, joinSep]
      have hshift :
          ((cols.toList.drop 1).map (fun c => quoteIdentSpec c dial)).foldl
            (fun acc q => acc ++ sCommaSpace ++ q) (cb ++ q0) =
          cb ++ ((cols.toList.drop 1).map (fun c => quoteIdentSpec c dial)).foldl
            (fun acc q => acc ++ sCommaSpace ++ q) q0 := by
        have hgen : ∀ (init : OdinString) (rest : List OdinString),
            rest.foldl (fun acc q => acc ++ sCommaSpace ++ q) (cb ++ init) =
            cb ++ rest.foldl (fun acc q => acc ++ sCommaSpace ++ q) init := by
          intro init rest
          induction rest generalizing init with
          | nil => simp
          | cons r rs ihr =>
            simp only [List.foldl_cons]
            rw [Array.append_assoc, Array.append_assoc]
            have h1 := ihr (init ++ sCommaSpace ++ r)
            simpa only [Array.append_assoc] using h1
        exact hgen q0 _
      rw [hshift]
    | succ m =>
      have hgt : Int64.ofInt ((m + 1 : Nat) : Int) > (0 : I64) :=
        Int64.lt_iff_toInt_lt.mpr (by rw [int64_toInt_ofInt_nat (by omega)]; change (0 : Int) < _; omega)
      simp only [hgt, ↓reduceIte]
      rw [hq, result_bind_ok]
      rw [result_pure, result_bind_ok]
      dsimp only
      have hih := ih (m + 2) (cb ++ sCommaSpace ++ q0) (by omega)
      dsimp only [sCommaSpace] at hih
      rw [hih]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [array_toList_drop_eq_cons cols (m + 1) hlt, List.map_cons, List.foldl_cons]
      rfl

private theorem sliceLoopAux_pool_unions (unions : OdinSlice OdinString)
    (cte_sql : OdinString) (ok_v : OdinBool) (q_out q_pk q_pool q_tbl select_expr : OdinString)
    (hunions_len : (unions.size : Int) ≤ i64MaxInt) :
    ∀ (k idx : Nat) (cb : OdinString),
      unions.size - idx = k →
      sliceLoopAux (ρ := OdinString × OdinString × OdinBool) unions idx (cb, cte_sql, ok_v, q_out, q_pk, q_pool, q_tbl, select_expr)
        (fun (u : OdinString) (i : I64) (__bst_100 : (OdinString × OdinString × OdinBool × OdinString × OdinString × OdinString × OdinString × OdinString)) => do
          let (__bst_100_cb, __bst_100_cte_sql, __bst_100_ok, __bst_100_q_out, __bst_100_q_pk, __bst_100_q_pool, __bst_100_q_tbl, __bst_100_select_expr) := __bst_100
          let mut cb : OdinString := __bst_100_cb
          let mut cte_sql : OdinString := __bst_100_cte_sql
          let mut ok : OdinBool := __bst_100_ok
          let mut q_out : OdinString := __bst_100_q_out
          let mut q_pk : OdinString := __bst_100_q_pk
          let mut q_pool : OdinString := __bst_100_q_pool
          let mut q_tbl : OdinString := __bst_100_q_tbl
          let mut select_expr : OdinString := __bst_100_select_expr
          if (i > (0 : I64)) then do
            cb := cb ++ ((#[(32 : U8), (85 : U8), (78 : U8), (73 : U8), (79 : U8), (78 : U8), (32 : U8)] : OdinString))
          cb := cb ++ (u)
          return LoopStep.cont (cb, cte_sql, ok, q_out, q_pk, q_pool, q_tbl, select_expr))
      = .ok (.done (
          (if idx = 0 then
            cb ++ joinSep sSpaceUnionSpace (unions.toList.drop 0)
          else
            (unions.toList.drop idx).foldl (fun acc u => acc ++ sSpaceUnionSpace ++ u) cb),
          cte_sql, ok_v, q_out, q_pk, q_pool, q_tbl, select_expr)) := by
  intro k
  induction k with
  | zero =>
    intro idx cb hk
    have hnot : ¬ idx < unions.size := by omega
    unfold sliceLoopAux
    simp only [hnot, ↓reduceDIte]
    cases idx with
    | zero =>
      have h0 : unions.toList = [] := by simpa [List.drop_zero] using array_toList_drop_ge_nil unions 0 hnot
      simp [h0, joinSep]
    | succ m =>
      rw [array_toList_drop_ge_nil unions (m + 1) hnot]; simp
  | succ k' ih =>
    intro idx cb hk
    have hlt : idx < unions.size := by omega
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte]
    let u0 := unions[idx]'hlt
    cases idx with
    | zero =>
      have hng : ¬ (Int64.ofInt ((0 : Nat) : Int) > (0 : I64)) := by decide
      simp only [hng, ↓reduceIte]
      rw [result_pure, result_bind_ok]
      dsimp only
      have hih := ih 1 (cb ++ u0) (by omega)
      dsimp only at hih
      rw [hih]
      simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [array_toList_drop_eq_cons unions 0 hlt, joinSep]
      have hshift :
          (unions.toList.drop 1).foldl (fun acc u => acc ++ sSpaceUnionSpace ++ u) (cb ++ u0) =
          cb ++ (unions.toList.drop 1).foldl (fun acc u => acc ++ sSpaceUnionSpace ++ u) u0 := by
        have hgen : ∀ (init : OdinString) (rest : List OdinString),
            rest.foldl (fun acc u => acc ++ sSpaceUnionSpace ++ u) (cb ++ init) =
            cb ++ rest.foldl (fun acc u => acc ++ sSpaceUnionSpace ++ u) init := by
          intro init rest
          induction rest generalizing init with
          | nil => simp
          | cons r rs ihr =>
            simp only [List.foldl_cons]
            rw [Array.append_assoc, Array.append_assoc]
            have h1 := ihr (init ++ sSpaceUnionSpace ++ r)
            simpa only [Array.append_assoc] using h1
        exact hgen u0 _
      rw [hshift]
    | succ m =>
      have hgt : Int64.ofInt ((m + 1 : Nat) : Int) > (0 : I64) :=
        Int64.lt_iff_toInt_lt.mpr (by rw [int64_toInt_ofInt_nat (by omega)]; change (0 : Int) < _; omega)
      simp only [hgt, ↓reduceIte]
      rw [result_pure, result_bind_ok]
      dsimp only
      have hih := ih (m + 2) (cb ++ sSpaceUnionSpace ++ u0) (by omega)
      dsimp only [sSpaceUnionSpace] at hih
      rw [hih]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [array_toList_drop_eq_cons unions (m + 1) hlt, List.foldl_cons]
      rfl

private theorem sliceLoopAux_pool_pairs (cols : OdinSlice OdinString) (dial : dialect_Dialect)
    (cb cte_sql : OdinString) (ok_v : OdinBool) (q_out q_pk q_pool q_tbl select_expr : OdinString)
    (hcols_len : (cols.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < cols.size),
      isAsciiStr (cols[j]'hj) ∧ (3 * (cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    ∀ (k idx : Nat) (sb : OdinString),
      cols.size - idx = k →
      sliceLoopAux (ρ := OdinString × OdinString × OdinBool) cols idx (cb, cte_sql, ok_v, q_out, q_pk, q_pool, q_tbl, sb, select_expr)
        (fun (col : OdinString) (i : I64) (__bst_107 : (OdinString × OdinString × OdinBool × OdinString × OdinString × OdinString × OdinString × OdinString × OdinString)) => do
          let (__bst_107_cb, __bst_107_cte_sql, __bst_107_ok, __bst_107_q_out, __bst_107_q_pk, __bst_107_q_pool, __bst_107_q_tbl, __bst_107_sb, __bst_107_select_expr) := __bst_107
          let mut cb : OdinString := __bst_107_cb
          let mut cte_sql : OdinString := __bst_107_cte_sql
          let mut ok : OdinBool := __bst_107_ok
          let mut q_out : OdinString := __bst_107_q_out
          let mut q_pk : OdinString := __bst_107_q_pk
          let mut q_pool : OdinString := __bst_107_q_pool
          let mut q_tbl : OdinString := __bst_107_q_tbl
          let mut sb : OdinString := __bst_107_sb
          let mut select_expr : OdinString := __bst_107_select_expr
          if (i > (0 : I64)) then do
            sb := sb ++ ((#[(44 : U8), (32 : U8)] : OdinString))
          let __mupd_108 := (← write_sql_str_lit (some sb) col)
          sb := (← derefMut __mupd_108)
          sb := sb ++ ((#[(44 : U8), (32 : U8)] : OdinString))
          sb := sb ++ ((← dialect_quote_ident col dial))
          return LoopStep.cont (cb, cte_sql, ok, q_out, q_pk, q_pool, q_tbl, sb, select_expr))
      = .ok (.done (cb, cte_sql, ok_v, q_out, q_pk, q_pool, q_tbl,
          (if idx = 0 then
            sb ++ joinSep sCommaSpace ((cols.toList.drop 0).map (fun c => pgJsonPairSpec c dial))
          else
            ((cols.toList.drop idx).map (fun c => pgJsonPairSpec c dial)).foldl
              (fun acc p => acc ++ sCommaSpace ++ p) sb),
          select_expr)) := by
  intro k
  induction k with
  | zero =>
    intro idx sb hk
    have hnot : ¬ idx < cols.size := by omega
    unfold sliceLoopAux
    simp only [hnot, ↓reduceDIte]
    cases idx with
    | zero =>
      have h0 : cols.toList = [] := by simpa [List.drop_zero] using array_toList_drop_ge_nil cols 0 hnot
      simp [h0, joinSep]
    | succ m =>
      rw [array_toList_drop_ge_nil cols (m + 1) hnot]; simp
  | succ k' ih =>
    intro idx sb hk
    have hlt : idx < cols.size := by omega
    obtain ⟨hascii, hsz⟩ := hcols_ok idx hlt
    have hq := dialect_quote_ident_exact (cols[idx]'hlt) dial hascii (by omega)
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte]
    let p0 := pgJsonPairSpec (cols[idx]'hlt) dial
    cases idx with
    | zero =>
      have hng : ¬ (Int64.ofInt ((0 : Nat) : Int) > (0 : I64)) := by decide
      simp only [hng, ↓reduceIte]
      rw [write_sql_str_lit_exact sb (cols[0]'hlt) (by omega), result_bind_ok, derefMut_some, result_bind_ok]
      rw [hq, result_bind_ok, result_pure, result_bind_ok]
      dsimp only
      have happ : ((sb ++ sqlStrLitSpec (cols[0]'hlt)) ++ (#[(44 : U8), (32 : U8)] : OdinString)) ++ quoteIdentSpec (cols[0]'hlt) dial = sb ++ p0 := by
        unfold p0 pgJsonPairSpec sCommaSpace; simp only [Array.append_assoc]
      rw [happ]
      have hih := ih 1 (sb ++ p0) (by omega)
      dsimp only at hih
      rw [hih]
      simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [array_toList_drop_eq_cons cols 0 hlt, List.map_cons, joinSep]
      have hshift :
          ((cols.toList.drop 1).map (fun c => pgJsonPairSpec c dial)).foldl
            (fun acc p => acc ++ sCommaSpace ++ p) (sb ++ p0) =
          sb ++ ((cols.toList.drop 1).map (fun c => pgJsonPairSpec c dial)).foldl
            (fun acc p => acc ++ sCommaSpace ++ p) p0 := by
        have hgen : ∀ (init : OdinString) (rest : List OdinString),
            rest.foldl (fun acc p => acc ++ sCommaSpace ++ p) (sb ++ init) =
            sb ++ rest.foldl (fun acc p => acc ++ sCommaSpace ++ p) init := by
          intro init rest
          induction rest generalizing init with
          | nil => simp
          | cons r rs ihr =>
            simp only [List.foldl_cons]
            rw [Array.append_assoc, Array.append_assoc]
            have h1 := ihr (init ++ sCommaSpace ++ r)
            simpa only [Array.append_assoc] using h1
        exact hgen p0 _
      rw [hshift]
    | succ m =>
      have hgt : Int64.ofInt ((m + 1 : Nat) : Int) > (0 : I64) :=
        Int64.lt_iff_toInt_lt.mpr (by rw [int64_toInt_ofInt_nat (by omega)]; change (0 : Int) < _; omega)
      simp only [hgt, ↓reduceIte]
      rw [write_sql_str_lit_exact (sb ++ (#[(44 : U8), (32 : U8)] : OdinString)) (cols[m + 1]'hlt) (by omega), result_bind_ok, derefMut_some, result_bind_ok]
      rw [hq, result_bind_ok, result_pure, result_bind_ok]
      dsimp only
      have happ : (((sb ++ (#[(44 : U8), (32 : U8)] : OdinString)) ++ sqlStrLitSpec (cols[m + 1]'hlt)) ++ (#[(44 : U8), (32 : U8)] : OdinString)) ++ quoteIdentSpec (cols[m + 1]'hlt) dial = (sb ++ sCommaSpace) ++ p0 := by
        unfold p0 pgJsonPairSpec sCommaSpace; simp only [Array.append_assoc]
      rw [happ]
      have hih := ih (m + 2) (sb ++ sCommaSpace ++ p0) (by omega)
      dsimp only at hih
      rw [hih]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [array_toList_drop_eq_cons cols (m + 1) hlt, List.map_cons, List.foldl_cons]

private theorem pool_pair_eq (qpool a2 pkPre cols a3 qtbl a4 qpk a5 unions a6 b1 b2 pairs b3 b4 qout : OdinString) :
    (((((qpool ++ a2 ++ pkPre) ++ cols) ++ ((((a3 ++ qtbl) ++ a4) ++ qpk) ++ a5)) ++ unions) ++ a6,
      (((b1 ++ qpk) ++ b2) ++ pairs) ++ (((b3 ++ qpool) ++ b4) ++ qout), true) =
    ((((((((((qpool ++ a2) ++ pkPre) ++ cols) ++ a3) ++ qtbl) ++ a4) ++ qpk) ++ a5) ++ unions) ++ a6,
      ((((((b1 ++ qpk) ++ b2) ++ pairs) ++ b3) ++ qpool) ++ b4) ++ qout, true) := by
  simp only [Array.append_assoc]

private theorem emit_factorized_pool_cte_exact_pg (spec : Factorized_Pool_Spec)
    (hne_cols : 0 < spec.entity_cols.size)
    (hne_unions : 0 < spec.id_unions.size)
    (hcols_len : (spec.entity_cols.size : Int) ≤ i64MaxInt)
    (hunions_len : (spec.id_unions.size : Int) ≤ i64MaxInt)
    (hne_meta : spec.entity_table ≠ #[] ∧ spec.entity_pk ≠ #[])
    (h_tbl : isAsciiStr spec.entity_table ∧ (4 * spec.entity_table.size + 2 * spec.entity_pk.size + 128 : Int) ≤ i64MaxInt)
    (h_pk : isAsciiStr spec.entity_pk ∧ (2 * spec.entity_pk.size + 128 : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < spec.entity_cols.size),
      spec.entity_cols[j]'hj ≠ #[] ∧
      isAsciiStr (spec.entity_cols[j]'hj) ∧ (3 * (spec.entity_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt)
    (hunions_ok : ∀ (j : Nat) (hj : j < spec.id_unions.size), spec.id_unions[j]'hj ≠ #[]) :
    emit_factorized_pool_cte spec .POSTGRES =
      Result.ok (emitPoolCteSqlSpec spec .POSTGRES, emitPoolSelectExprSpec spec .POSTGRES, true) := by
  unfold emit_factorized_pool_cte emitPoolCteSqlSpec emitPoolSelectExprSpec
  have hcl := sliceLen_ok spec.entity_cols hcols_len
  have hul := sliceLen_ok spec.id_unions hunions_len
  have hne_c0 : (Int64.ofInt (spec.entity_cols.size : Int) == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg Int64.toInt heq
    rw [int64_toInt_ofInt_nat hcols_len] at h1
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  have hne_u0 : (Int64.ofInt (spec.id_unions.size : Int) == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg Int64.toInt heq
    rw [int64_toInt_ofInt_nat hunions_len] at h1
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  have hmt : (spec.entity_table == #[]) = false := beq_false_of_ne hne_meta.1
  have hmp : (spec.entity_pk == #[]) = false := beq_false_of_ne hne_meta.2
  have hpool_ascii : isAsciiStr (sPoolPrefix ++ spec.entity_table) :=
    isAsciiStr_append (isAscii_of_all sPoolPrefix (by decide)) h_tbl.1
  have hout_ascii : isAsciiStr (sOutPoolPrefix ++ spec.entity_table) :=
    isAsciiStr_append (isAscii_of_all sOutPoolPrefix (by decide)) h_tbl.1
  have hcat_pool_nm := odinStringConcatenate_2 sPoolPrefix spec.entity_table (by
    have hs1 : sPoolPrefix.size = 6 := rfl; omega)
  have hcat_out_nm := odinStringConcatenate_2 sOutPoolPrefix spec.entity_table (by
    have hs1 : sOutPoolPrefix.size = 7 := rfl; omega)
  have hqt := dialect_quote_ident_exact spec.entity_table .POSTGRES h_tbl.1 (by omega)
  have hqp := dialect_quote_ident_exact spec.entity_pk .POSTGRES h_pk.1 (by omega)
  have hqpool := dialect_quote_ident_exact (sPoolPrefix ++ spec.entity_table) .POSTGRES hpool_ascii (by
    simp only [Array.size_append]; have hs1 : sPoolPrefix.size = 6 := rfl; omega)
  have hqout := dialect_quote_ident_exact (sOutPoolPrefix ++ spec.entity_table) .POSTGRES hout_ascii (by
    simp only [Array.size_append]; have hs1 : sOutPoolPrefix.size = 7 := rfl; omega)
  have hqt_sz := quoteIdentSpec_size_le spec.entity_table .POSTGRES
  have hqp_sz := quoteIdentSpec_size_le spec.entity_pk .POSTGRES
  have hqpool_sz := quoteIdentSpec_size_le (sPoolPrefix ++ spec.entity_table) .POSTGRES
  have hqout_sz := quoteIdentSpec_size_le (sOutPoolPrefix ++ spec.entity_table) .POSTGRES
  simp only [Array.size_append] at hqpool_sz hqout_sz
  have hcat_hdr := odinStringConcatenate_2 (quoteIdentSpec (sPoolPrefix ++ spec.entity_table) .POSTGRES) sAsSelect (by
    have hs1 : sPoolPrefix.size = 6 := rfl; have hs2 : sAsSelect.size = 12 := rfl; omega)
  have hcat_from := odinStringConcatenate_5 sSpaceFromSpace (quoteIdentSpec spec.entity_table .POSTGRES)
    sSpaceWhereSpace (quoteIdentSpec spec.entity_pk .POSTGRES) sSpaceInOpen (by
      have hs1 : sSpaceFromSpace.size = 6 := rfl
      have hs2 : sSpaceWhereSpace.size = 7 := rfl
      have hs3 : sSpaceInOpen.size = 5 := rfl
      omega)
  have hnot_c : ¬ ((spec.entity_cols.size : Int) > i64MaxInt) := by omega
  have hnot_u : ¬ ((spec.id_unions.size : Int) > i64MaxInt) := by omega
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcl, hne_c0,
    hul, hne_u0, hmt, hmp, result_bind_ok]
  have hp_false : (pure false : Result Bool) = Result.ok false := rfl
  simp only [hp_false, result_bind_ok, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold sliceLoop
  simp only [hnot_c, hnot_u, ↓reduceIte]
  rw [sliceLoopAux_no_empty spec.entity_cols ((#[] : OdinString), false, (#[] : OdinString))
    ((#[] : OdinString), (#[] : OdinString), false) _
    (fun s _ bst => by cases hs : (s == #[]) <;> simp [result_pure])
    spec.entity_cols.size 0 (Nat.sub_zero _) (fun j hj _ => (hcols_ok j hj).1), result_bind_ok]
  dsimp only
  rw [sliceLoopAux_no_empty spec.id_unions ((#[] : OdinString), false, (#[] : OdinString))
    ((#[] : OdinString), (#[] : OdinString), false) _
    (fun s _ bst => by cases hs : (s == #[]) <;> simp [result_pure])
    spec.id_unions.size 0 (Nat.sub_zero _) (fun j hj _ => hunions_ok j hj), result_bind_ok]
  dsimp only
  dsimp only [sPoolPrefix, sOutPoolPrefix, sAsSelect] at hcat_pool_nm hcat_out_nm hqpool hqout hcat_hdr
  rw [hqt, result_bind_ok, hqp, result_bind_ok, hcat_pool_nm, result_bind_ok, hqpool, result_bind_ok,
      hcat_out_nm, result_bind_ok, hqout, result_bind_ok, hcat_hdr, result_bind_ok]
  simp only [Array.empty_append]
  let q_pool := quoteIdentSpec (sPoolPrefix ++ spec.entity_table) .POSTGRES
  let q_out := quoteIdentSpec (sOutPoolPrefix ++ spec.entity_table) .POSTGRES
  let q_pk := quoteIdentSpec spec.entity_pk .POSTGRES
  let q_tbl := quoteIdentSpec spec.entity_table .POSTGRES
  let pkPre := if spec.entity_cols.contains spec.entity_pk then #[] else q_pk ++ sCommaSpace
  have hloop_c := sliceLoopAux_pool_cols spec.entity_cols .POSTGRES #[] false
    q_out q_pk q_pool q_tbl #[] hcols_len (fun j hj => (hcols_ok j hj).2)
    spec.entity_cols.size 0 ((q_pool ++ sAsSelect) ++ pkPre) (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop_c
  let cb1 := ((q_pool ++ sAsSelect) ++ pkPre) ++
    joinSep sCommaSpace (spec.entity_cols.toList.map (fun c => quoteIdentSpec c .POSTGRES)) ++
    ((((sSpaceFromSpace ++ q_tbl) ++ sSpaceWhereSpace) ++ q_pk) ++ sSpaceInOpen)
  have hloop_u := sliceLoopAux_pool_unions spec.id_unions #[] false
    q_out q_pk q_pool q_tbl #[] hunions_len spec.id_unions.size 0 cb1 (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop_u
  have hcat_open := odinStringConcatenate_3 sPgPoolOpen q_pk sPgTextBuildObj (by
    dsimp only [q_pk]
    have hs1 : sPgPoolOpen.size = 34 := rfl
    have hs2 : sPgTextBuildObj.size = 27 := rfl
    omega)
  have hcat_close := odinStringConcatenate_4 sCloseFrom q_pool sPgPoolCloseAs q_out (by
    dsimp only [q_pool, q_out]
    have hs1 : sCloseFrom.size = 8 := rfl
    have hs2 : sPgPoolCloseAs.size = 19 := rfl
    have hs3 : sPoolPrefix.size = 6 := rfl
    have hs4 : sOutPoolPrefix.size = 7 := rfl
    omega)
  have hloop_p := sliceLoopAux_pool_pairs spec.entity_cols .POSTGRES
    ((cb1 ++ joinSep sSpaceUnionSpace spec.id_unions.toList) ++ sCloseClose) #[] false
    q_out q_pk q_pool q_tbl #[] hcols_len (fun j hj => (hcols_ok j hj).2) spec.entity_cols.size 0
    ((sPgPoolOpen ++ q_pk) ++ sPgTextBuildObj) (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop_p
  dsimp only [cb1] at hloop_u hloop_p
  cases hhas : spec.entity_cols.contains spec.entity_pk
  · simp only [Bool.not_false, ↓reduceIte]
    simp only [q_pool, q_out, q_pk, q_tbl, pkPre, hhas, Bool.false_eq_true, ↓reduceIte,
      sPoolPrefix, sOutPoolPrefix, sAsSelect, sCommaSpace] at hloop_c hloop_u hloop_p hcat_from hcat_open hcat_close ⊢
    rw [show (((quoteIdentSpec (#[95, 112, 111, 111, 108, 95] ++ spec.entity_table) .POSTGRES ++
          #[32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32]) ++ quoteIdentSpec spec.entity_pk .POSTGRES) ++
          #[44, 32]) =
        ((quoteIdentSpec (#[95, 112, 111, 111, 108, 95] ++ spec.entity_table) .POSTGRES ++
          #[32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32]) ++ (quoteIdentSpec spec.entity_pk .POSTGRES ++ #[44, 32]))
        from by simp only [Array.append_assoc]]
    rw [hloop_c, result_bind_ok]
    dsimp only
    dsimp only [sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen] at hcat_from hloop_u hloop_p
    rw [hcat_from, result_bind_ok, hloop_u, result_bind_ok]
    dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    dsimp only [sPgPoolOpen, sPgTextBuildObj, sCloseClose, sCloseFrom, sPgPoolCloseAs] at hcat_open hcat_close hloop_p
    rw [hcat_open, result_bind_ok, hloop_p, result_bind_ok]
    dsimp only
    rw [hcat_close, result_bind_ok, result_pure]
    exact congrArg Result.ok (pool_pair_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [q_pool, q_out, q_pk, q_tbl, pkPre, hhas, ↓reduceIte, Array.append_empty,
      sPoolPrefix, sOutPoolPrefix, sAsSelect, sCommaSpace] at hloop_c hloop_u hloop_p hcat_from hcat_open hcat_close ⊢
    rw [hloop_c, result_bind_ok]
    dsimp only
    dsimp only [sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen] at hcat_from hloop_u hloop_p
    rw [hcat_from, result_bind_ok, hloop_u, result_bind_ok]
    dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    dsimp only [sPgPoolOpen, sPgTextBuildObj, sCloseClose, sCloseFrom, sPgPoolCloseAs] at hcat_open hcat_close hloop_p
    rw [hcat_open, result_bind_ok, hloop_p, result_bind_ok]
    dsimp only
    rw [hcat_close, result_bind_ok, result_pure]
    dsimp only [sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen, sCloseClose,
      sPgPoolOpen, sPgTextBuildObj, sCloseFrom, sPgPoolCloseAs]
    simp only [Array.append_assoc]

private theorem emit_factorized_pool_cte_exact_sq (spec : Factorized_Pool_Spec)
    (hne_cols : 0 < spec.entity_cols.size)
    (hne_unions : 0 < spec.id_unions.size)
    (hcols_len : (spec.entity_cols.size : Int) ≤ i64MaxInt)
    (hunions_len : (spec.id_unions.size : Int) ≤ i64MaxInt)
    (hne_meta : spec.entity_table ≠ #[] ∧ spec.entity_pk ≠ #[])
    (h_tbl : isAsciiStr spec.entity_table ∧ (4 * spec.entity_table.size + 2 * spec.entity_pk.size + 128 : Int) ≤ i64MaxInt)
    (h_pk : isAsciiStr spec.entity_pk ∧ (2 * spec.entity_pk.size + 128 : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < spec.entity_cols.size),
      spec.entity_cols[j]'hj ≠ #[] ∧
      isAsciiStr (spec.entity_cols[j]'hj) ∧ (3 * (spec.entity_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt)
    (hunions_ok : ∀ (j : Nat) (hj : j < spec.id_unions.size), spec.id_unions[j]'hj ≠ #[]) :
    emit_factorized_pool_cte spec .SQLITE =
      Result.ok (emitPoolCteSqlSpec spec .SQLITE, emitPoolSelectExprSpec spec .SQLITE, true) := by
  unfold emit_factorized_pool_cte emitPoolCteSqlSpec emitPoolSelectExprSpec
  have hcl := sliceLen_ok spec.entity_cols hcols_len
  have hul := sliceLen_ok spec.id_unions hunions_len
  have hne_c0 : (Int64.ofInt (spec.entity_cols.size : Int) == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg Int64.toInt heq
    rw [int64_toInt_ofInt_nat hcols_len] at h1
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  have hne_u0 : (Int64.ofInt (spec.id_unions.size : Int) == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg Int64.toInt heq
    rw [int64_toInt_ofInt_nat hunions_len] at h1
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  have hmt : (spec.entity_table == #[]) = false := beq_false_of_ne hne_meta.1
  have hmp : (spec.entity_pk == #[]) = false := beq_false_of_ne hne_meta.2
  have hpool_ascii : isAsciiStr (sPoolPrefix ++ spec.entity_table) :=
    isAsciiStr_append (isAscii_of_all sPoolPrefix (by decide)) h_tbl.1
  have hout_ascii : isAsciiStr (sOutPoolPrefix ++ spec.entity_table) :=
    isAsciiStr_append (isAscii_of_all sOutPoolPrefix (by decide)) h_tbl.1
  have hcat_pool_nm := odinStringConcatenate_2 sPoolPrefix spec.entity_table (by
    have hs1 : sPoolPrefix.size = 6 := rfl; omega)
  have hcat_out_nm := odinStringConcatenate_2 sOutPoolPrefix spec.entity_table (by
    have hs1 : sOutPoolPrefix.size = 7 := rfl; omega)
  have hqt := dialect_quote_ident_exact spec.entity_table .SQLITE h_tbl.1 (by omega)
  have hqp := dialect_quote_ident_exact spec.entity_pk .SQLITE h_pk.1 (by omega)
  have hqpool := dialect_quote_ident_exact (sPoolPrefix ++ spec.entity_table) .SQLITE hpool_ascii (by
    simp only [Array.size_append]; have hs1 : sPoolPrefix.size = 6 := rfl; omega)
  have hqout := dialect_quote_ident_exact (sOutPoolPrefix ++ spec.entity_table) .SQLITE hout_ascii (by
    simp only [Array.size_append]; have hs1 : sOutPoolPrefix.size = 7 := rfl; omega)
  have hqt_sz := quoteIdentSpec_size_le spec.entity_table .SQLITE
  have hqp_sz := quoteIdentSpec_size_le spec.entity_pk .SQLITE
  have hqpool_sz := quoteIdentSpec_size_le (sPoolPrefix ++ spec.entity_table) .SQLITE
  have hqout_sz := quoteIdentSpec_size_le (sOutPoolPrefix ++ spec.entity_table) .SQLITE
  simp only [Array.size_append] at hqpool_sz hqout_sz
  have hcat_hdr := odinStringConcatenate_2 (quoteIdentSpec (sPoolPrefix ++ spec.entity_table) .SQLITE) sAsSelect (by
    have hs1 : sPoolPrefix.size = 6 := rfl; have hs2 : sAsSelect.size = 12 := rfl; omega)
  have hcat_from := odinStringConcatenate_5 sSpaceFromSpace (quoteIdentSpec spec.entity_table .SQLITE)
    sSpaceWhereSpace (quoteIdentSpec spec.entity_pk .SQLITE) sSpaceInOpen (by
      have hs1 : sSpaceFromSpace.size = 6 := rfl
      have hs2 : sSpaceWhereSpace.size = 7 := rfl
      have hs3 : sSpaceInOpen.size = 5 := rfl
      omega)
  have hnot_c : ¬ ((spec.entity_cols.size : Int) > i64MaxInt) := by omega
  have hnot_u : ¬ ((spec.id_unions.size : Int) > i64MaxInt) := by omega
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcl, hne_c0,
    hul, hne_u0, hmt, hmp, result_bind_ok]
  have hp_false : (pure false : Result Bool) = Result.ok false := rfl
  simp only [hp_false, result_bind_ok, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold sliceLoop
  simp only [hnot_c, hnot_u, ↓reduceIte]
  rw [sliceLoopAux_no_empty spec.entity_cols ((#[] : OdinString), false, (#[] : OdinString))
    ((#[] : OdinString), (#[] : OdinString), false) _
    (fun s _ bst => by cases hs : (s == #[]) <;> simp [result_pure])
    spec.entity_cols.size 0 (Nat.sub_zero _) (fun j hj _ => (hcols_ok j hj).1), result_bind_ok]
  dsimp only
  rw [sliceLoopAux_no_empty spec.id_unions ((#[] : OdinString), false, (#[] : OdinString))
    ((#[] : OdinString), (#[] : OdinString), false) _
    (fun s _ bst => by cases hs : (s == #[]) <;> simp [result_pure])
    spec.id_unions.size 0 (Nat.sub_zero _) (fun j hj _ => hunions_ok j hj), result_bind_ok]
  dsimp only
  dsimp only [sPoolPrefix, sOutPoolPrefix, sAsSelect] at hcat_pool_nm hcat_out_nm hqpool hqout hcat_hdr
  rw [hqt, result_bind_ok, hqp, result_bind_ok, hcat_pool_nm, result_bind_ok, hqpool, result_bind_ok,
      hcat_out_nm, result_bind_ok, hqout, result_bind_ok, hcat_hdr, result_bind_ok]
  simp only [Array.empty_append]
  let q_pool := quoteIdentSpec (sPoolPrefix ++ spec.entity_table) .SQLITE
  let q_out := quoteIdentSpec (sOutPoolPrefix ++ spec.entity_table) .SQLITE
  let q_pk := quoteIdentSpec spec.entity_pk .SQLITE
  let q_tbl := quoteIdentSpec spec.entity_table .SQLITE
  let pkPre := if spec.entity_cols.contains spec.entity_pk then #[] else q_pk ++ sCommaSpace
  have hloop_c := sliceLoopAux_pool_cols spec.entity_cols .SQLITE #[] false
    q_out q_pk q_pool q_tbl #[] hcols_len (fun j hj => (hcols_ok j hj).2)
    spec.entity_cols.size 0 ((q_pool ++ sAsSelect) ++ pkPre) (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop_c
  let cb1 := ((q_pool ++ sAsSelect) ++ pkPre) ++
    joinSep sCommaSpace (spec.entity_cols.toList.map (fun c => quoteIdentSpec c .SQLITE)) ++
    ((((sSpaceFromSpace ++ q_tbl) ++ sSpaceWhereSpace) ++ q_pk) ++ sSpaceInOpen)
  have hloop_u := sliceLoopAux_pool_unions spec.id_unions #[] false
    q_out q_pk q_pool q_tbl #[] hunions_len spec.id_unions.size 0 cb1 (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop_u
  have hcat_open := odinStringConcatenate_3 sSqPoolOpen q_pk sSqAsTextJsonObj (by
    dsimp only [q_pk]
    have hs1 : sSqPoolOpen.size = 40 := rfl
    have hs2 : sSqAsTextJsonObj.size = 23 := rfl
    omega)
  have hcat_close := odinStringConcatenate_4 sCloseFrom q_pool sSqPoolCloseAs q_out (by
    dsimp only [q_pool, q_out]
    have hs1 : sCloseFrom.size = 8 := rfl
    have hs2 : sSqPoolCloseAs.size = 12 := rfl
    have hs3 : sPoolPrefix.size = 6 := rfl
    have hs4 : sOutPoolPrefix.size = 7 := rfl
    omega)
  have hloop_p := sliceLoopAux_pool_pairs spec.entity_cols .SQLITE
    ((cb1 ++ joinSep sSpaceUnionSpace spec.id_unions.toList) ++ sCloseClose) #[] false
    q_out q_pk q_pool q_tbl #[] hcols_len (fun j hj => (hcols_ok j hj).2) spec.entity_cols.size 0
    ((sSqPoolOpen ++ q_pk) ++ sSqAsTextJsonObj) (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop_p
  have hnotpg : (dialect_Dialect.SQLITE == dialect_Dialect.POSTGRES) = false := rfl
  dsimp only [cb1] at hloop_u hloop_p
  cases hhas : spec.entity_cols.contains spec.entity_pk
  · simp only [Bool.not_false, ↓reduceIte]
    simp only [q_pool, q_out, q_pk, q_tbl, pkPre, hhas, Bool.false_eq_true, ↓reduceIte,
      sPoolPrefix, sOutPoolPrefix, sAsSelect, sCommaSpace] at hloop_c hloop_u hloop_p hcat_from hcat_open hcat_close ⊢
    rw [show (((quoteIdentSpec (#[95, 112, 111, 111, 108, 95] ++ spec.entity_table) .SQLITE ++
          #[32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32]) ++ quoteIdentSpec spec.entity_pk .SQLITE) ++
          #[44, 32]) =
        ((quoteIdentSpec (#[95, 112, 111, 111, 108, 95] ++ spec.entity_table) .SQLITE ++
          #[32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32]) ++ (quoteIdentSpec spec.entity_pk .SQLITE ++ #[44, 32]))
        from by simp only [Array.append_assoc]]
    rw [hloop_c, result_bind_ok]
    dsimp only
    dsimp only [sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen] at hcat_from hloop_u hloop_p
    rw [hcat_from, result_bind_ok, hloop_u, result_bind_ok]
    dsimp only
    simp only [hnotpg, Bool.false_eq_true, ↓reduceIte]
    dsimp only [sSqPoolOpen, sSqAsTextJsonObj, sCloseClose, sCloseFrom, sSqPoolCloseAs] at hcat_open hcat_close hloop_p
    rw [hcat_open, result_bind_ok, hloop_p, result_bind_ok]
    dsimp only
    rw [hcat_close, result_bind_ok, result_pure]
    exact congrArg Result.ok (pool_pair_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [q_pool, q_out, q_pk, q_tbl, pkPre, hhas, ↓reduceIte, Array.append_empty,
      sPoolPrefix, sOutPoolPrefix, sAsSelect, sCommaSpace] at hloop_c hloop_u hloop_p hcat_from hcat_open hcat_close ⊢
    rw [hloop_c, result_bind_ok]
    dsimp only
    dsimp only [sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen] at hcat_from hloop_u hloop_p
    rw [hcat_from, result_bind_ok, hloop_u, result_bind_ok]
    dsimp only
    simp only [hnotpg, Bool.false_eq_true, ↓reduceIte]
    dsimp only [sSqPoolOpen, sSqAsTextJsonObj, sCloseClose, sCloseFrom, sSqPoolCloseAs] at hcat_open hcat_close hloop_p
    rw [hcat_open, result_bind_ok, hloop_p, result_bind_ok]
    dsimp only
    rw [hcat_close, result_bind_ok, result_pure]
    dsimp only [sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen, sCloseClose,
      sSqPoolOpen, sSqAsTextJsonObj, sCloseFrom, sSqPoolCloseAs]
    simp only [Array.append_assoc]

/-- Exact specification for patched `miss_fuse.odin:emit_factorized_pool_cte` on PostgreSQL and SQLite
    with quoted pool CTE/output aliases, automatic `entity_pk` CTE projection, escaped JSON keys,
    and non-empty metadata validation. -/
theorem emit_factorized_pool_cte_exact (spec : Factorized_Pool_Spec) (dial : dialect_Dialect)
    (hdial : dial = .POSTGRES ∨ dial = .SQLITE)
    (hne_cols : 0 < spec.entity_cols.size)
    (hne_unions : 0 < spec.id_unions.size)
    (hcols_len : (spec.entity_cols.size : Int) ≤ i64MaxInt)
    (hunions_len : (spec.id_unions.size : Int) ≤ i64MaxInt)
    (hne_meta : spec.entity_table ≠ #[] ∧ spec.entity_pk ≠ #[])
    (h_tbl : isAsciiStr spec.entity_table ∧ (4 * spec.entity_table.size + 2 * spec.entity_pk.size + 128 : Int) ≤ i64MaxInt)
    (h_pk : isAsciiStr spec.entity_pk ∧ (2 * spec.entity_pk.size + 128 : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < spec.entity_cols.size),
      spec.entity_cols[j]'hj ≠ #[] ∧
      isAsciiStr (spec.entity_cols[j]'hj) ∧ (3 * (spec.entity_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt)
    (hunions_ok : ∀ (j : Nat) (hj : j < spec.id_unions.size), spec.id_unions[j]'hj ≠ #[]) :
    emit_factorized_pool_cte spec dial =
      Result.ok (emitPoolCteSqlSpec spec dial, emitPoolSelectExprSpec spec dial, true) := by
  rcases hdial with rfl | rfl
  · exact emit_factorized_pool_cte_exact_pg spec hne_cols hne_unions hcols_len hunions_len hne_meta h_tbl h_pk hcols_ok hunions_ok
  · exact emit_factorized_pool_cte_exact_sq spec hne_cols hne_unions hcols_len hunions_len hne_meta h_tbl h_pk hcols_ok hunions_ok

private theorem pool_mk_ok1 (spec : Factorized_Pool_Spec) (c : OdinString)
    (hcol : spec.entity_cols = #[c])
    (hne : c ≠ #[]) (ha : isAsciiStr c) (hsz : (3 * c.size + 16 : Int) ≤ i64MaxInt) :
    ∀ (j : Nat) (hj : j < spec.entity_cols.size),
      spec.entity_cols[j]'hj ≠ #[] ∧
      isAsciiStr (spec.entity_cols[j]'hj) ∧ (3 * (spec.entity_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt := by
  intro j hj
  have hj0 : j = 0 := by rw [hcol] at hj; simp at hj; omega
  subst hj0
  simp only [hcol]
  exact ⟨hne, ha, hsz⟩

private theorem pool_mk_unions1 (spec : Factorized_Pool_Spec) (u : OdinString)
    (hu : spec.id_unions = #[u]) (hne : u ≠ #[]) :
    ∀ (j : Nat) (hj : j < spec.id_unions.size), spec.id_unions[j]'hj ≠ #[] := by
  intro j hj
  have hj0 : j = 0 := by rw [hu] at hj; simp at hj; omega
  subst hj0
  simp only [hu]; exact hne

private theorem quoteIdent_id_pg : quoteIdentSpec sId .POSTGRES = sId := by decide +kernel
private theorem quoteIdent_id_sq : quoteIdentSpec sId .SQLITE = sId := by decide +kernel
private theorem quoteIdent_name_pg : quoteIdentSpec sName .POSTGRES = sName := by decide +kernel
private theorem quoteIdent_name_sq : quoteIdentSpec sName .SQLITE = sName := by decide +kernel
private theorem quoteIdent_users_pg : quoteIdentSpec sUsers .POSTGRES = sUsers := by decide +kernel
private theorem quoteIdent_users_sq : quoteIdentSpec sUsers .SQLITE = sUsers := by decide +kernel
private theorem quoteIdent_pool_users_pg : quoteIdentSpec (sPoolPrefix ++ sUsers) .POSTGRES = sPoolPrefix ++ sUsers := by decide +kernel
private theorem quoteIdent_pool_users_sq : quoteIdentSpec (sPoolPrefix ++ sUsers) .SQLITE = sPoolPrefix ++ sUsers := by decide +kernel
private theorem quoteIdent_out_users_pg : quoteIdentSpec (sOutPoolPrefix ++ sUsers) .POSTGRES = sOutPoolPrefix ++ sUsers := by decide +kernel
private theorem quoteIdent_out_users_sq : quoteIdentSpec (sOutPoolPrefix ++ sUsers) .SQLITE = sOutPoolPrefix ++ sUsers := by decide +kernel
private theorem quoteIdent_myusers_pg : quoteIdentSpec sMyUsers .POSTGRES = sQuotedMyUsers := by decide
private theorem quoteIdent_pool_myusers_pg :
    quoteIdentSpec (sPoolPrefix ++ sMyUsers) .POSTGRES = #[34] ++ sPoolPrefix ++ sMyUsers ++ #[34] := by decide
private theorem quoteIdent_out_myusers_pg :
    quoteIdentSpec (sOutPoolPrefix ++ sMyUsers) .POSTGRES = #[34] ++ sOutPoolPrefix ++ sMyUsers ++ #[34] := by decide
private theorem quoteIdent_pool_sqli_pg :
    quoteIdentSpec (sPoolPrefix ++ sPoolTableSqli) .POSTGRES = #[34] ++ sPoolPrefix ++ sPoolTableSqli ++ #[34] := by decide
private theorem quoteIdent_out_sqli_pg :
    quoteIdentSpec (sOutPoolPrefix ++ sPoolTableSqli) .POSTGRES = #[34] ++ sOutPoolPrefix ++ sPoolTableSqli ++ #[34] := by decide
private theorem quoteIdent_pool_sqli_sq :
    quoteIdentSpec (sPoolPrefix ++ sPoolTableSqli) .SQLITE = #[34] ++ sPoolPrefix ++ sPoolTableSqli ++ #[34] := by decide
private theorem quoteIdent_out_sqli_sq :
    quoteIdentSpec (sOutPoolPrefix ++ sPoolTableSqli) .SQLITE = #[34] ++ sOutPoolPrefix ++ sPoolTableSqli ++ #[34] := by decide

private theorem pool_table_quoted_pre :
    (#[34] ++ sPoolPrefix ++ sPoolTableSqli ++ #[34]) ++ sAsSelect ++ sId = wPoolTableQuotedCtePre := by
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_table_quoted_suf_pg :
    sCloseFrom ++ (#[34] ++ sPoolPrefix ++ sPoolTableSqli ++ #[34]) ++ sPgPoolCloseAs ++
      (#[34] ++ sOutPoolPrefix ++ sPoolTableSqli ++ #[34]) =
    #[41, 41, 32] ++ wPoolTableQuotedSelPgSub := by
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_table_quoted_suf_sq :
    sCloseFrom ++ (#[34] ++ sPoolPrefix ++ sPoolTableSqli ++ #[34]) ++ sSqPoolCloseAs ++
      (#[34] ++ sOutPoolPrefix ++ sPoolTableSqli ++ #[34]) =
    #[41, 41, 32] ++ wPoolTableQuotedSelSqSub := by
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_fix_m6a :
    ∃ cte sel, emit_factorized_pool_cte wPoolHyphenSpec .POSTGRES = .ok (cte, sel, true) ∧
      cte = wPoolHyphenCteFixed ∧ sel = wPoolHyphenSelPgFixed := by
  have h := emit_factorized_pool_cte_exact_pg wPoolHyphenSpec (by decide) (by decide)
    (by decide) (by decide) ⟨by decide, by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolHyphenSpec sId rfl (by decide) (isAscii_of_all _ (by decide)) (by decide))
    (pool_mk_unions1 wPoolHyphenSpec sSelectAuthorPosts rfl (by decide))
  refine ⟨_, _, h, ?_, ?_⟩
  · unfold emitPoolCteSqlSpec
    have hcont : (#[sId] : OdinSlice OdinString).contains sId = true := by simp
    simp only [wPoolHyphenSpec, hcont, ↓reduceIte, List.toList_toArray, List.map_cons, List.map_nil,
      joinSep, List.foldl_nil, quoteIdent_myusers_pg, quoteIdent_id_pg, quoteIdent_pool_myusers_pg]
    apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl
  · unfold emitPoolSelectExprSpec
    simp only [wPoolHyphenSpec, beq_self_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
      List.map_nil, joinSep, List.foldl_nil, pgJsonPairSpec, quoteIdent_id_pg,
      quoteIdent_pool_myusers_pg, quoteIdent_out_myusers_pg]
    apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_fix_m6b_pg :
    ∃ cte sel, emit_factorized_pool_cte wPoolTableSqliSpec .POSTGRES = .ok (cte, sel, true) ∧
      hasSubstringAt cte wPoolTableQuotedCtePre 0 ∧
      ∃ off, hasSubstringAt sel wPoolTableQuotedSelPgSub off := by
  have h := emit_factorized_pool_cte_exact_pg wPoolTableSqliSpec (by decide) (by decide)
    (by decide) (by decide) ⟨by decide, by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolTableSqliSpec sId rfl (by decide) (isAscii_of_all _ (by decide)) (by decide))
    (pool_mk_unions1 wPoolTableSqliSpec sSelect1 rfl (by decide))
  refine ⟨_, _, h, ?_, ?_⟩
  · unfold emitPoolCteSqlSpec
    have hcont : (#[sId] : OdinSlice OdinString).contains sId = true := by simp
    simp only [wPoolTableSqliSpec, hcont, ↓reduceIte, List.toList_toArray, List.map_cons, List.map_nil,
      joinSep, List.foldl_nil, quoteIdent_id_pg, quoteIdent_pool_sqli_pg, Array.append_empty]
    rw [pool_table_quoted_pre]
    have hsub := hasSubstringAt_append_prefix wPoolTableQuotedCtePre
      (sSpaceFromSpace ++ quoteIdentSpec sPoolTableSqli .POSTGRES ++
        sSpaceWhereSpace ++ sId ++ sSpaceInOpen ++ sSelect1 ++ sCloseClose)
    simp only [Array.append_assoc] at hsub ⊢
    exact hsub
  · unfold emitPoolSelectExprSpec
    simp only [wPoolTableSqliSpec, beq_self_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
      List.map_nil, joinSep, List.foldl_nil, quoteIdent_id_pg, quoteIdent_pool_sqli_pg, quoteIdent_out_sqli_pg]
    refine ⟨(sPgPoolOpen ++ sId ++ sPgTextBuildObj ++ pgJsonPairSpec sId .POSTGRES ++ #[41, 41, 32]).size, ?_⟩
    have hsub := hasSubstringAt_append_middle
      (sPgPoolOpen ++ sId ++ sPgTextBuildObj ++ pgJsonPairSpec sId .POSTGRES ++ #[41, 41, 32])
      wPoolTableQuotedSelPgSub #[]
    simp only [Array.append_empty, Array.append_assoc] at hsub ⊢
    rw [show sCloseFrom ++ (#[34] ++ (sPoolPrefix ++ (sPoolTableSqli ++ (#[34] ++
        (sPgPoolCloseAs ++ (#[34] ++ (sOutPoolPrefix ++ (sPoolTableSqli ++ #[34])))))))) =
        #[41, 41, 32] ++ wPoolTableQuotedSelPgSub from by simpa only [Array.append_assoc] using pool_table_quoted_suf_pg]
    exact hsub

private theorem pool_fix_m6b_sq :
    ∃ cte sel, emit_factorized_pool_cte wPoolTableSqliSpec .SQLITE = .ok (cte, sel, true) ∧
      hasSubstringAt cte wPoolTableQuotedCtePre 0 ∧
      ∃ off, hasSubstringAt sel wPoolTableQuotedSelSqSub off := by
  have h := emit_factorized_pool_cte_exact_sq wPoolTableSqliSpec (by decide) (by decide)
    (by decide) (by decide) ⟨by decide, by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolTableSqliSpec sId rfl (by decide) (isAscii_of_all _ (by decide)) (by decide))
    (pool_mk_unions1 wPoolTableSqliSpec sSelect1 rfl (by decide))
  refine ⟨_, _, h, ?_, ?_⟩
  · unfold emitPoolCteSqlSpec
    have hcont : (#[sId] : OdinSlice OdinString).contains sId = true := by simp
    simp only [wPoolTableSqliSpec, hcont, ↓reduceIte, List.toList_toArray, List.map_cons, List.map_nil,
      joinSep, List.foldl_nil, quoteIdent_id_sq, quoteIdent_pool_sqli_sq, Array.append_empty]
    rw [pool_table_quoted_pre]
    have hsub := hasSubstringAt_append_prefix wPoolTableQuotedCtePre
      (sSpaceFromSpace ++ quoteIdentSpec sPoolTableSqli .SQLITE ++
        sSpaceWhereSpace ++ sId ++ sSpaceInOpen ++ sSelect1 ++ sCloseClose)
    simp only [Array.append_assoc] at hsub ⊢
    exact hsub
  · unfold emitPoolSelectExprSpec
    have hnp : (dialect_Dialect.SQLITE == dialect_Dialect.POSTGRES) = false := rfl
    simp only [wPoolTableSqliSpec, hnp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
      List.map_nil, joinSep, List.foldl_nil, quoteIdent_id_sq, quoteIdent_pool_sqli_sq, quoteIdent_out_sqli_sq]
    refine ⟨(sSqPoolOpen ++ sId ++ sSqAsTextJsonObj ++ pgJsonPairSpec sId .SQLITE ++ #[41, 41, 32]).size, ?_⟩
    have hsub := hasSubstringAt_append_middle
      (sSqPoolOpen ++ sId ++ sSqAsTextJsonObj ++ pgJsonPairSpec sId .SQLITE ++ #[41, 41, 32])
      wPoolTableQuotedSelSqSub #[]
    simp only [Array.append_empty, Array.append_assoc] at hsub ⊢
    rw [show sCloseFrom ++ (#[34] ++ (sPoolPrefix ++ (sPoolTableSqli ++ (#[34] ++
        (sSqPoolCloseAs ++ (#[34] ++ (sOutPoolPrefix ++ (sPoolTableSqli ++ #[34])))))))) =
        #[41, 41, 32] ++ wPoolTableQuotedSelSqSub from by simpa only [Array.append_assoc] using pool_table_quoted_suf_sq]
    exact hsub

private theorem pool_fix_m7_pg :
    ∃ cte sel, emit_factorized_pool_cte wPoolColSqliSpec .POSTGRES = .ok (cte, sel, true) ∧
      ∃ off, hasSubstringAt sel wCteEscapedPgSub off := by
  have h := emit_factorized_pool_cte_exact_pg wPoolColSqliSpec (by decide) (by decide)
    (by decide) (by decide) ⟨by decide, by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolColSqliSpec wSqliCol rfl (by decide) (isAscii_of_all _ (by decide)) (by decide))
    (pool_mk_unions1 wPoolColSqliSpec sSelect1 rfl (by decide))
  refine ⟨_, _, h, ?_⟩
  unfold emitPoolSelectExprSpec
  simp only [wPoolColSqliSpec, beq_self_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, quoteIdent_id_pg, quoteIdent_pool_users_pg,
    quoteIdent_out_users_pg, pgJsonPairSpec_sqli_pg]
  refine ⟨(sPgPoolOpen ++ sId ++ sPgTextBuildObj).size, ?_⟩
  have hsub := hasSubstringAt_append_middle
    (sPgPoolOpen ++ sId ++ sPgTextBuildObj)
    wCteEscapedPgSub
    (sCloseFrom ++ (sPoolPrefix ++ sUsers) ++ sPgPoolCloseAs ++ (sOutPoolPrefix ++ sUsers))
  simp only [Array.append_assoc] at hsub ⊢
  exact hsub

private theorem pool_fix_m7_sq :
    ∃ cte sel, emit_factorized_pool_cte wPoolColSqliSpec .SQLITE = .ok (cte, sel, true) ∧
      ∃ off, hasSubstringAt sel wCteEscapedPgSub off := by
  have h := emit_factorized_pool_cte_exact_sq wPoolColSqliSpec (by decide) (by decide)
    (by decide) (by decide) ⟨by decide, by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolColSqliSpec wSqliCol rfl (by decide) (isAscii_of_all _ (by decide)) (by decide))
    (pool_mk_unions1 wPoolColSqliSpec sSelect1 rfl (by decide))
  refine ⟨_, _, h, ?_⟩
  unfold emitPoolSelectExprSpec
  have hnp : (dialect_Dialect.SQLITE == dialect_Dialect.POSTGRES) = false := rfl
  simp only [wPoolColSqliSpec, hnp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, quoteIdent_id_sq, quoteIdent_pool_users_sq,
    quoteIdent_out_users_sq, pgJsonPairSpec_sqli_sq]
  refine ⟨(sSqPoolOpen ++ sId ++ sSqAsTextJsonObj).size, ?_⟩
  have hsub := hasSubstringAt_append_middle
    (sSqPoolOpen ++ sId ++ sSqAsTextJsonObj)
    wCteEscapedPgSub
    (sCloseFrom ++ (sPoolPrefix ++ sUsers) ++ sSqPoolCloseAs ++ (sOutPoolPrefix ++ sUsers))
  simp only [Array.append_assoc] at hsub ⊢
  exact hsub

private theorem pool_fix_m8_pg_cte : emitPoolCteSqlSpec wPoolMissingPkSpec .POSTGRES = wPoolPkProjectedCte := by
  unfold emitPoolCteSqlSpec
  have hnc : (#[sName] : OdinSlice OdinString).contains sId = false := by
    have hne : sId ≠ sName := by decide
    simp [hne]
  simp only [wPoolMissingPkSpec, hnc, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, quoteIdent_users_pg, quoteIdent_id_pg, quoteIdent_name_pg,
    quoteIdent_pool_users_pg]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_fix_m8_pg_sel : emitPoolSelectExprSpec wPoolMissingPkSpec .POSTGRES = wPoolMissingPkSelPg := by
  unfold emitPoolSelectExprSpec
  simp only [wPoolMissingPkSpec, beq_self_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, pgJsonPairSpec, quoteIdent_id_pg, quoteIdent_name_pg,
    quoteIdent_pool_users_pg, quoteIdent_out_users_pg]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_fix_m8_pg :
    ∃ cte sel, emit_factorized_pool_cte wPoolMissingPkSpec .POSTGRES = .ok (cte, sel, true) ∧
      cte = wPoolPkProjectedCte ∧ sel = wPoolMissingPkSelPg := by
  have h := emit_factorized_pool_cte_exact_pg wPoolMissingPkSpec (by decide) (by decide)
    (by decide) (by decide) ⟨by decide, by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolMissingPkSpec sName rfl (by decide) (isAscii_of_all _ (by decide)) (by decide))
    (pool_mk_unions1 wPoolMissingPkSpec sSelectAuthorPosts rfl (by decide))
  exact ⟨_, _, h, pool_fix_m8_pg_cte, pool_fix_m8_pg_sel⟩

private theorem pool_fix_m8_sq_cte : emitPoolCteSqlSpec wPoolMissingPkSpec .SQLITE = wPoolPkProjectedCte := by
  unfold emitPoolCteSqlSpec
  have hnc : (#[sName] : OdinSlice OdinString).contains sId = false := by
    have hne : sId ≠ sName := by decide
    simp [hne]
  simp only [wPoolMissingPkSpec, hnc, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, quoteIdent_users_sq, quoteIdent_id_sq, quoteIdent_name_sq,
    quoteIdent_pool_users_sq]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_fix_m8_sq_sel : emitPoolSelectExprSpec wPoolMissingPkSpec .SQLITE = wPoolMissingPkSelSq := by
  unfold emitPoolSelectExprSpec
  have hnp : (dialect_Dialect.SQLITE == dialect_Dialect.POSTGRES) = false := rfl
  simp only [wPoolMissingPkSpec, hnp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, pgJsonPairSpec, quoteIdent_id_sq, quoteIdent_name_sq,
    quoteIdent_pool_users_sq, quoteIdent_out_users_sq]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_fix_m8_sq :
    ∃ cte sel, emit_factorized_pool_cte wPoolMissingPkSpec .SQLITE = .ok (cte, sel, true) ∧
      cte = wPoolPkProjectedCte ∧ sel = wPoolMissingPkSelSq := by
  have h := emit_factorized_pool_cte_exact_sq wPoolMissingPkSpec (by decide) (by decide)
    (by decide) (by decide) ⟨by decide, by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolMissingPkSpec sName rfl (by decide) (isAscii_of_all _ (by decide)) (by decide))
    (pool_mk_unions1 wPoolMissingPkSpec sSelectAuthorPosts rfl (by decide))
  exact ⟨_, _, h, pool_fix_m8_sq_cte, pool_fix_m8_sq_sel⟩

/-- Post-fix M6, M7, M8 & M9 soundness for `emit_factorized_pool_cte`:
    - **M6a fixed**: hyphenated `entity_table = "my-users"` emits double-quoted `"_pool_my-users"`
      and `"__pool_my-users"` cleanly!
    - **M6b fixed**: adversarial `entity_table` is double-quoted via `dialect_quote_ident` in
      BOTH `cte_sql` and `select_expr` on BOTH Postgres and SQLite!
    - **M7 fixed**: single quote in `entity_cols` JSON key is doubled (`'` -> `''`) on BOTH Postgres
      and SQLite!
    - **M8 fixed**: when `entity_pk = "id"` is omitted from `entity_cols = ["name"]`, the CTE
      automatically projects `SELECT id, name FROM users ...` so the outer `SELECT` resolves `id`!
    - **M9 fixed**: empty `entity_table`, empty `entity_pk`, or empty `id_unions` entry is rejected
      cleanly (`("", "", false)`) on BOTH Postgres and SQLite! -/
theorem emit_factorized_pool_cte_sqli_safe_pk_projected_and_guarded :
    (∃ cte sel, emit_factorized_pool_cte wPoolHyphenSpec .POSTGRES = .ok (cte, sel, true) ∧
      cte = wPoolHyphenCteFixed ∧ sel = wPoolHyphenSelPgFixed) ∧
    (∃ cte sel, emit_factorized_pool_cte wPoolTableSqliSpec .POSTGRES = .ok (cte, sel, true) ∧
      hasSubstringAt cte wPoolTableQuotedCtePre 0 ∧
      ∃ off, hasSubstringAt sel wPoolTableQuotedSelPgSub off) ∧
    (∃ cte sel, emit_factorized_pool_cte wPoolTableSqliSpec .SQLITE = .ok (cte, sel, true) ∧
      hasSubstringAt cte wPoolTableQuotedCtePre 0 ∧
      ∃ off, hasSubstringAt sel wPoolTableQuotedSelSqSub off) ∧
    (∃ cte sel, emit_factorized_pool_cte wPoolColSqliSpec .POSTGRES = .ok (cte, sel, true) ∧
      ∃ off, hasSubstringAt sel wCteEscapedPgSub off) ∧
    (∃ cte sel, emit_factorized_pool_cte wPoolColSqliSpec .SQLITE = .ok (cte, sel, true) ∧
      ∃ off, hasSubstringAt sel wCteEscapedPgSub off) ∧
    (∃ cte sel, emit_factorized_pool_cte wPoolMissingPkSpec .POSTGRES = .ok (cte, sel, true) ∧
      cte = wPoolPkProjectedCte ∧ sel = wPoolMissingPkSelPg) ∧
    (∃ cte sel, emit_factorized_pool_cte wPoolMissingPkSpec .SQLITE = .ok (cte, sel, true) ∧
      cte = wPoolPkProjectedCte ∧ sel = wPoolMissingPkSelSq) ∧
    (emit_factorized_pool_cte wPoolEmptyMetaSpec .POSTGRES = .ok (#[], #[], false)) ∧
    (emit_factorized_pool_cte wPoolEmptyMetaSpec .SQLITE = .ok (#[], #[], false)) := by
  refine ⟨pool_fix_m6a, pool_fix_m6b_pg, pool_fix_m6b_sq, pool_fix_m7_pg, pool_fix_m7_sq,
    pool_fix_m8_pg, pool_fix_m8_sq, ?_, ?_⟩
  · exact (emit_factorized_pool_cte_rejects_unsupported_and_empty wPoolEmptyMetaSpec).2.2.2.2.2
      (by decide) (by decide) (Or.inl rfl) .POSTGRES
  · exact (emit_factorized_pool_cte_rejects_unsupported_and_empty wPoolEmptyMetaSpec).2.2.2.2.2
      (by decide) (by decide) (Or.inl rfl) .SQLITE

end TinyQueryVerified.Stage30MissFuseProof
