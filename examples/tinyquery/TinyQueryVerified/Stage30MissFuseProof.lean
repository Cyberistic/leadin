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
  rw [sliceLen_ok miss_indices hmiss, result_bind_ok]
  dsimp only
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

/-- Machine-proven real TinyQuery bugs in `cut_jit_key` (`miss_fuse.odin:242-261`):
    - **Bug M1 (Nil-pointer deref crash)**: calling `cut_jit_key(nil, miss_indices, ...)` with any
      non-negative first index (`miss_indices[0] >= 0`) crashes with `.ub "nil pointer dereference"`,
      whereas `miss_indices = #[]` succeeds.
    - **Bug M2 (Silent OOB-index key collision)**: any out-of-bounds index (`badIdx < 0` or
      `badIdx >= len(analysis.atoms)`) is silently ignored, colliding with the empty miss set `#[]`.
    - **Bug M3 (Nil analysis + negative index collision)**: `cut_jit_key(nil, [-1], ...)` skips the
      nil dereference via short-circuit `&&` and silently collides with `cut_jit_key(some a, [], ...)`. -/
theorem cut_jit_key_real_bugs :
    (∀ (miss_indices : OdinSlice I64) (dial : dialect_Dialect) (rtt : I64)
       (hne : 0 < miss_indices.size),
       (miss_indices.size : Int) ≤ i64MaxInt →
       0 ≤ (miss_indices[0]'hne).toInt →
       cut_jit_key none miss_indices dial rtt = Result.ub "nil pointer dereference") ∧
    (∀ (analysis : uop_Batch_Analysis) (badIdx : I64) (dial : dialect_Dialect) (rtt : I64),
       (analysis.atoms.size : Int) ≤ i64MaxInt →
       (badIdx.toInt < 0 ∨ (analysis.atoms.size : Int) ≤ badIdx.toInt) →
       cut_jit_key (some analysis) #[badIdx] dial rtt = cut_jit_key (some analysis) #[] dial rtt) ∧
    (∀ (dial : dialect_Dialect) (rtt : I64),
       cut_jit_key none #[-1] dial rtt = Result.ok (cutJitKeyBaseSpec dial rtt, none)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Bug M1: nil pointer dereference on `miss_indices[0] >= 0`
    intro miss_indices dial rtt hne hmax hnn
    unfold cut_jit_key
    rw [sliceLen_ok miss_indices hmax, result_bind_ok]
    dsimp only
    have hmk : odinMakeDynSlice (0 : I64) (Int64.ofInt (miss_indices.size : Int)) (0 : U64) =
        Result.ok (#[] : OdinSlice U64) := by
      unfold odinMakeDynSlice
      have h0 : (0 : I64).toInt = 0 := rfl
      have hlt1 : ¬ ((0 : I64) < (0 : I64)) := by decide
      have hlt2 : ¬ (Int64.ofInt (miss_indices.size : Int) < (0 : I64)) := by
        rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax, h0]; omega
      simp [hlt1, hlt2]
    rw [hmk, result_bind_ok]
    unfold sliceLoop
    have hnot_m : ¬ ((miss_indices.size : Int) > i64MaxInt) := by omega
    simp only [hnot_m, ↓reduceIte]
    rw [sliceLoopAux]
    simp only [hne, ↓reduceDIte]
    have hge_p : miss_indices[0]'hne >= (0 : I64) := Int64.le_iff_toInt_le.mpr hnn
    simp only [hge_p, ↓reduceIte]
    have hd : derefMut (none : Option uop_Batch_Analysis) = Result.ub "nil pointer dereference" := rfl
    rw [hd, result_bind_ub, result_bind_ub, result_bind_ub, result_bind_ub]
  · -- Bug M2: silent OOB collision with `#[]`
    intro analysis badIdx dial rtt hatoms hoob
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
  · -- Bug M3: nil analysis + `[-1]` succeeds silently with empty-set hash
    intro dial rtt
    unfold cut_jit_key
    have hsz1 : sliceLen (#[-1] : OdinSlice I64) = .ok (1 : I64) := by decide
    have hmk : odinMakeDynSlice (0 : I64) (1 : I64) (0 : U64) = .ok (#[] : OdinSlice U64) := by decide
    rw [hsz1, result_bind_ok]
    dsimp only
    rw [hmk, result_bind_ok]
    unfold sliceLoop
    have hnot1 : ¬ (((#[-1] : OdinSlice I64).size : Int) > i64MaxInt) := by decide
    simp only [hnot1, ↓reduceIte]
    rw [sliceLoopAux]
    have h0lt : (0 : Nat) < (#[-1] : OdinSlice I64).size := by decide
    simp only [h0lt, ↓reduceDIte]
    have hneg : ¬ ((-1 : I64) >= (0 : I64)) := by decide
    have helem0 : (#[-1] : OdinSlice I64)[0]'h0lt = (-1 : I64) := rfl
    rw [helem0]
    simp only [hneg, ↓reduceIte, result_bind_ok, result_pure, Bool.false_eq_true]
    rw [sliceLoopAux]
    have h1not : ¬ ((1 : Nat) < (#[-1] : OdinSlice I64).size) := by decide
    simp only [h1not, ↓reduceDIte, result_bind_ok]
    have hfnv_off : (-3750763034362895579 : U64) = fnvOffsetBasis := by decide
    have htag := uop_hash_str_exact fnvOffsetBasis cutJitDomainTag (by decide)
    dsimp only [cutJitDomainTag] at htag
    rw [hfnv_off, htag, result_bind_ok]
    rw [uop_hash_u64_exact, result_bind_ok]
    rw [uop_hash_u64_exact, result_bind_ok]
    have hsort0 : odinSliceSort (fun a b : U64 => decide (a < b)) (#[] : OdinSlice U64) = #[] := rfl
    rw [hsort0]
    have h0n : ¬ (((#[] : OdinSlice U64).size : Int) > i64MaxInt) := by decide
    simp only [h0n, ↓reduceIte]
    rw [sliceLoopAux]
    have h0lt' : ¬ (0 < (#[] : OdinSlice U64).size) := by decide
    simp only [h0lt', ↓reduceDIte, result_bind_ok]
    unfold cutJitKeyBaseSpec cutJitDomainTag
    cases dial <;> rfl

/-! ## Part 3: `emit_cte_hash_rel_sql` Exact Spec & Machine-Proven Bugs -/

/-- Unsupported dialects (`DUCKDB`, `MYSQL`, `CLICKHOUSE`) and empty `child_cols` are always rejected cleanly. -/
theorem emit_cte_hash_rel_sql_rejects_unsupported_and_empty (spec : Cte_Hash_Rel_Spec) :
    emit_cte_hash_rel_sql spec .DUCKDB = .ok (#[], false) ∧
    emit_cte_hash_rel_sql spec .MYSQL = .ok (#[], false) ∧
    emit_cte_hash_rel_sql spec .CLICKHOUSE = .ok (#[], false) ∧
    (spec.child_cols = #[] → ∀ d : dialect_Dialect, emit_cte_hash_rel_sql spec d = .ok (#[], false)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold emit_cte_hash_rel_sql; rfl
  · unfold emit_cte_hash_rel_sql; rfl
  · unfold emit_cte_hash_rel_sql; rfl
  · intro hempty d
    unfold emit_cte_hash_rel_sql
    have h0ok : sliceLen (#[] : OdinSlice OdinString) = .ok (0 : I64) := by decide
    cases d <;> simp [hempty, h0ok, result_bind_ok, result_pure]

private theorem sliceLoopAux_cte_pg (cols : OdinSlice OdinString)
    (ok_v : OdinBool) (q_alias q_child q_fk q_pk sql_str : OdinString)
    (hcols_len : (cols.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < cols.size),
      isAsciiStr (cols[j]'hj) ∧ (3 * (cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    ∀ (k idx : Nat) (b : OdinString),
      cols.size - idx = k →
      sliceLoopAux (ρ := OdinString × OdinBool) cols idx (b, ok_v, q_alias, q_child, q_fk, q_pk, sql_str)
        (fun (col : OdinString) (i : I64) (__bst_48 : (OdinString × OdinBool × OdinString × OdinString × OdinString × OdinString × OdinString)) => do
          let (__bst_48_b, __bst_48_ok, __bst_48_q_alias, __bst_48_q_child, __bst_48_q_fk, __bst_48_q_pk, __bst_48_sql_str) := __bst_48
          let mut b : OdinString := __bst_48_b
          let mut ok : OdinBool := __bst_48_ok
          let mut q_alias : OdinString := __bst_48_q_alias
          let mut q_child : OdinString := __bst_48_q_child
          let mut q_fk : OdinString := __bst_48_q_fk
          let mut q_pk : OdinString := __bst_48_q_pk
          let mut sql_str : OdinString := __bst_48_sql_str
          if (i > (0 : I64)) then do
            b := b ++ ((#[(44 : U8), (32 : U8)] : OdinString))
          let __sbf_49 : OdinString := (← odinStringConcatenate (#[(#[(39 : U8)] : OdinString), col, (#[(39 : U8), (44 : U8), (32 : U8)] : OdinString), (← dialect_quote_ident (col) (dialect_Dialect.POSTGRES))] : (OdinSlice OdinString)))
          b := b ++ __sbf_49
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
    have hqsz := quoteIdentSpec_size_le (cols[idx]'hlt) .POSTGRES
    have hcat : odinStringConcatenate #[sSingleQuote, cols[idx]'hlt, sQuoteCommaSpace, quoteIdentSpec (cols[idx]'hlt) .POSTGRES] =
        .ok (pgJsonPairSpec (cols[idx]'hlt) .POSTGRES) := by
      have h := odinStringConcatenate_exact #[sSingleQuote, cols[idx]'hlt, sQuoteCommaSpace, quoteIdentSpec (cols[idx]'hlt) .POSTGRES]
        (by simp) (by simp [i64MaxInt]) (by
          simp only [List.foldl_cons, List.foldl_nil, Array.empty_append, Array.size_append]
          have h1 : sSingleQuote.size = 1 := rfl
          have h2 : sQuoteCommaSpace.size = 3 := rfl
          omega)
      rw [h]; simp [pgJsonPairSpec]
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte]
    let p0 := pgJsonPairSpec (cols[idx]'hlt) .POSTGRES
    cases idx with
    | zero =>
      have hng : ¬ (Int64.ofInt ((0 : Nat) : Int) > (0 : I64)) := by decide
      simp only [hng, ↓reduceIte]
      rw [hq, result_bind_ok]
      rw [show odinStringConcatenate #[#[39], cols[0]'hlt, #[39, 44, 32], quoteIdentSpec (cols[0]'hlt) .POSTGRES] =
        Result.ok p0 from hcat, result_bind_ok]
      rw [result_pure, result_bind_ok]
      dsimp only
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
      rw [hq, result_bind_ok]
      rw [show odinStringConcatenate #[#[39], cols[m + 1]'hlt, #[39, 44, 32], quoteIdentSpec (cols[m + 1]'hlt) .POSTGRES] =
        Result.ok p0 from hcat, result_bind_ok]
      rw [result_pure, result_bind_ok]
      dsimp only
      have hih := ih (m + 2) (b ++ sCommaSpace ++ p0) (by omega)
      dsimp only [sCommaSpace] at hih
      rw [hih]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [array_toList_drop_eq_cons cols (m + 1) hlt, List.map_cons, List.foldl_cons]
      rfl

private theorem sliceLoopAux_cte_sq (cols : OdinSlice OdinString)
    (ok_v : OdinBool) (q_alias q_child q_fk q_pk sql_str : OdinString)
    (hcols_len : (cols.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < cols.size),
      isAsciiStr (cols[j]'hj) ∧ (3 * (cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    ∀ (k idx : Nat) (b : OdinString),
      cols.size - idx = k →
      sliceLoopAux (ρ := OdinString × OdinBool) cols idx (b, ok_v, q_alias, q_child, q_fk, q_pk, sql_str)
        (fun (col : OdinString) (i : I64) (__bst_56 : (OdinString × OdinBool × OdinString × OdinString × OdinString × OdinString × OdinString)) => do
          let (__bst_56_b, __bst_56_ok, __bst_56_q_alias, __bst_56_q_child, __bst_56_q_fk, __bst_56_q_pk, __bst_56_sql_str) := __bst_56
          let mut b : OdinString := __bst_56_b
          let mut ok : OdinBool := __bst_56_ok
          let mut q_alias : OdinString := __bst_56_q_alias
          let mut q_child : OdinString := __bst_56_q_child
          let mut q_fk : OdinString := __bst_56_q_fk
          let mut q_pk : OdinString := __bst_56_q_pk
          let mut sql_str : OdinString := __bst_56_sql_str
          if (i > (0 : I64)) then do
            b := b ++ ((#[(44 : U8), (32 : U8)] : OdinString))
          let __sbf_57 : OdinString := (← odinStringConcatenate (#[(#[(39 : U8)] : OdinString), col, (#[(39 : U8), (44 : U8), (32 : U8), (95 : U8), (99 : U8), (46 : U8)] : OdinString), (← dialect_quote_ident (col) (dialect_Dialect.SQLITE))] : (OdinSlice OdinString)))
          b := b ++ __sbf_57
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
    have hqsz := quoteIdentSpec_size_le (cols[idx]'hlt) .SQLITE
    have hcat : odinStringConcatenate #[sSingleQuote, cols[idx]'hlt, sQuoteCommaSpaceC, quoteIdentSpec (cols[idx]'hlt) .SQLITE] =
        .ok (sqJsonPairSpec (cols[idx]'hlt) .SQLITE) := by
      have h := odinStringConcatenate_exact #[sSingleQuote, cols[idx]'hlt, sQuoteCommaSpaceC, quoteIdentSpec (cols[idx]'hlt) .SQLITE]
        (by simp) (by simp [i64MaxInt]) (by
          simp only [List.foldl_cons, List.foldl_nil, Array.empty_append, Array.size_append]
          have h1 : sSingleQuote.size = 1 := rfl
          have h2 : sQuoteCommaSpaceC.size = 6 := rfl
          omega)
      rw [h]; simp [sqJsonPairSpec]
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte]
    let p0 := sqJsonPairSpec (cols[idx]'hlt) .SQLITE
    cases idx with
    | zero =>
      have hng : ¬ (Int64.ofInt ((0 : Nat) : Int) > (0 : I64)) := by decide
      simp only [hng, ↓reduceIte]
      rw [hq, result_bind_ok]
      rw [show odinStringConcatenate #[#[39], cols[0]'hlt, #[39, 44, 32, 95, 99, 46], quoteIdentSpec (cols[0]'hlt) .SQLITE] =
        Result.ok p0 from hcat, result_bind_ok]
      rw [result_pure, result_bind_ok]
      dsimp only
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
      rw [hq, result_bind_ok]
      rw [show odinStringConcatenate #[#[39], cols[m + 1]'hlt, #[39, 44, 32, 95, 99, 46], quoteIdentSpec (cols[m + 1]'hlt) .SQLITE] =
        Result.ok p0 from hcat, result_bind_ok]
      rw [result_pure, result_bind_ok]
      dsimp only
      have hih := ih (m + 2) (b ++ sCommaSpace ++ p0) (by omega)
      dsimp only [sCommaSpace] at hih
      rw [hih]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [array_toList_drop_eq_cons cols (m + 1) hlt, List.map_cons, List.foldl_cons]
      rfl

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
    (h_child : isAsciiStr spec.child_table ∧ (spec.child_table.size : Int) ≤ i64MaxInt)
    (h_fk : isAsciiStr spec.child_fk ∧ (4 * spec.child_fk.size + 2 * spec.parent_col.size + 128 : Int) ≤ i64MaxInt)
    (h_pk : isAsciiStr spec.parent_col ∧ (2 * spec.parent_col.size + 2 * spec.rel_alias.size + 128 : Int) ≤ i64MaxInt)
    (h_alias : isAsciiStr spec.rel_alias ∧ (spec.rel_alias.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < spec.child_cols.size),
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
  have hqc := dialect_quote_ident_exact spec.child_table .POSTGRES h_child.1 h_child.2
  have hqfk := dialect_quote_ident_exact spec.child_fk .POSTGRES h_fk.1 (by omega)
  have hqpk := dialect_quote_ident_exact spec.parent_col .POSTGRES h_pk.1 (by omega)
  have hqa := dialect_quote_ident_exact spec.rel_alias .POSTGRES h_alias.1 h_alias.2
  have hqfk_sz := quoteIdentSpec_size_le spec.child_fk .POSTGRES
  have hqpk_sz := quoteIdentSpec_size_le spec.parent_col .POSTGRES
  have hqa_sz := quoteIdentSpec_size_le spec.rel_alias .POSTGRES
  have hnot_c : ¬ ((spec.child_cols.size : Int) > i64MaxInt) := by omega
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlen0, hne0,
    hqc, hqfk, hqpk, hqa, result_bind_ok, beq_self_eq_true, Array.empty_append]
  unfold sliceLoop
  simp only [hnot_c, ↓reduceIte]
  have hloop := sliceLoopAux_cte_pg spec.child_cols false
    (quoteIdentSpec spec.rel_alias .POSTGRES) (quoteIdentSpec spec.child_table .POSTGRES)
    (quoteIdentSpec spec.child_fk .POSTGRES) (quoteIdentSpec spec.parent_col .POSTGRES) #[]
    hcols_len hcols_ok spec.child_cols.size 0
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
  · simp only [Bool.false_eq_true, ↓reduceIte, hcat1, hcat2, result_bind_ok, result_pure]
    dsimp only [sWithP, sAggSelect, sAsFkComma, sPgJsonbAggOpen, sSpaceOrderBySpace, sPgAsItemsFrom,
      sSpaceWhereSpace, sInSelect, sFromPGroupBy, sCloseParenSpace, sPgOuterSelect, sOuterFromLeftJoin]
    exact congrArg (fun x => Result.ok (x, true)) (cte_pg_tail_true _ _ _ _ _ _ _ _ _ _ _ _ _ _)

private theorem emit_cte_hash_rel_sql_exact_sq (spec : Cte_Hash_Rel_Spec)
    (hne : 0 < spec.child_cols.size)
    (hcols_len : (spec.child_cols.size : Int) ≤ i64MaxInt)
    (h_child : isAsciiStr spec.child_table ∧ (spec.child_table.size : Int) ≤ i64MaxInt)
    (h_fk : isAsciiStr spec.child_fk ∧ (4 * spec.child_fk.size + 2 * spec.parent_col.size + 128 : Int) ≤ i64MaxInt)
    (h_pk : isAsciiStr spec.parent_col ∧ (2 * spec.parent_col.size + 2 * spec.rel_alias.size + 128 : Int) ≤ i64MaxInt)
    (h_alias : isAsciiStr spec.rel_alias ∧ (spec.rel_alias.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < spec.child_cols.size),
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
  have hqc := dialect_quote_ident_exact spec.child_table .SQLITE h_child.1 h_child.2
  have hqfk := dialect_quote_ident_exact spec.child_fk .SQLITE h_fk.1 (by omega)
  have hqpk := dialect_quote_ident_exact spec.parent_col .SQLITE h_pk.1 (by omega)
  have hqa := dialect_quote_ident_exact spec.rel_alias .SQLITE h_alias.1 h_alias.2
  have hqfk_sz := quoteIdentSpec_size_le spec.child_fk .SQLITE
  have hqpk_sz := quoteIdentSpec_size_le spec.parent_col .SQLITE
  have hqa_sz := quoteIdentSpec_size_le spec.rel_alias .SQLITE
  have hnot_c : ¬ ((spec.child_cols.size : Int) > i64MaxInt) := by omega
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hlen0, hne0,
    hqc, hqfk, hqpk, hqa, result_bind_ok, Array.empty_append]
  have hnotpg : (dialect_Dialect.SQLITE == dialect_Dialect.POSTGRES) = false := rfl
  simp only [hnotpg, Bool.false_eq_true, ↓reduceIte]
  unfold sliceLoop
  simp only [hnot_c, ↓reduceIte]
  have hloop := sliceLoopAux_cte_sq spec.child_cols false
    (quoteIdentSpec spec.rel_alias .SQLITE) (quoteIdentSpec spec.child_table .SQLITE)
    (quoteIdentSpec spec.child_fk .SQLITE) (quoteIdentSpec spec.parent_col .SQLITE) #[]
    hcols_len hcols_ok spec.child_cols.size 0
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
  · simp only [Bool.false_eq_true, ↓reduceIte, hcat2, hcat3, result_bind_ok, result_pure]
    dsimp only [sWithP, sAggSelect, sAsFkComma, sSqJsonGroupOpen, sSqAsItemsFromSub,
      sSpaceWhereSpace, sInSelect, sFromPClose, sSpaceOrderBySpace, sSqCloseGroupBy, sCloseParenSpace,
      sSqOuterSelect, sOuterFromLeftJoin]
    exact congrArg (fun x => Result.ok (x, true)) (cte_sq_tail_true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- Exact specification for `miss_fuse.odin:emit_cte_hash_rel_sql` on PostgreSQL and SQLite. -/
theorem emit_cte_hash_rel_sql_exact (spec : Cte_Hash_Rel_Spec) (dial : dialect_Dialect)
    (hdial : dial = .POSTGRES ∨ dial = .SQLITE)
    (hne : 0 < spec.child_cols.size)
    (hcols_len : (spec.child_cols.size : Int) ≤ i64MaxInt)
    (h_child : isAsciiStr spec.child_table ∧ (spec.child_table.size : Int) ≤ i64MaxInt)
    (h_fk : isAsciiStr spec.child_fk ∧ (4 * spec.child_fk.size + 2 * spec.parent_col.size + 128 : Int) ≤ i64MaxInt)
    (h_pk : isAsciiStr spec.parent_col ∧ (2 * spec.parent_col.size + 2 * spec.rel_alias.size + 128 : Int) ≤ i64MaxInt)
    (h_alias : isAsciiStr spec.rel_alias ∧ (spec.rel_alias.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < spec.child_cols.size),
      isAsciiStr (spec.child_cols[j]'hj) ∧ (3 * (spec.child_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    emit_cte_hash_rel_sql spec dial = Result.ok (emitCteHashRelSqlSpec spec dial, true) := by
  rcases hdial with rfl | rfl
  · exact emit_cte_hash_rel_sql_exact_pg spec hne hcols_len h_child h_fk h_pk h_alias hcols_ok
  · exact emit_cte_hash_rel_sql_exact_sq spec hne hcols_len h_child h_fk h_pk h_alias hcols_ok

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

private theorem cte_wSqliCol_ok : ∀ (j : Nat) (hj : j < wCteSqliSpec.child_cols.size),
    isAsciiStr (wCteSqliSpec.child_cols[j]'hj) ∧ (3 * (wCteSqliSpec.child_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt := by
  intro j hj
  have hj0 : j = 0 := by simp [wCteSqliSpec] at hj; omega
  subst hj0
  change isAsciiStr wSqliCol ∧ (3 * wSqliCol.size + 16 : Int) ≤ i64MaxInt
  exact ⟨isAscii_of_all wSqliCol (by decide), by decide⟩

private theorem cte_wEmpty_ok : ∀ (j : Nat) (hj : j < wCteEmptyMetaSpec.child_cols.size),
    isAsciiStr (wCteEmptyMetaSpec.child_cols[j]'hj) ∧ (3 * (wCteEmptyMetaSpec.child_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt := by
  intro j hj
  have hj0 : j = 0 := by simp [wCteEmptyMetaSpec] at hj; omega
  subst hj0
  change isAsciiStr sId ∧ (3 * sId.size + 16 : Int) ≤ i64MaxInt
  exact ⟨isAscii_of_all sId (by decide), by decide⟩

private theorem pgJsonPairSpec_sqli_pg : pgJsonPairSpec wSqliCol .POSTGRES = wCteSqliPgSub := by
  have hq : quoteIdentSpec wSqliCol .POSTGRES =
      #[34, 97, 39, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34] := by decide
  unfold pgJsonPairSpec
  rw [hq]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pgJsonPairSpec_sqli_sq : pgJsonPairSpec wSqliCol .SQLITE = wCteSqliPgSub := by
  have hq : quoteIdentSpec wSqliCol .SQLITE =
      #[34, 97, 39, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34] := by decide
  unfold pgJsonPairSpec
  rw [hq]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem sqJsonPairSpec_sqli_sq : sqJsonPairSpec wSqliCol .SQLITE = wCteSqliSqSub := by
  have hq : quoteIdentSpec wSqliCol .SQLITE =
      #[34, 97, 39, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34] := by decide
  unfold sqJsonPairSpec
  rw [hq]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem quoteIdent_empty_pg : quoteIdentSpec #[] .POSTGRES = sEmptyQuoted := by decide
private theorem quoteIdent_empty_sq : quoteIdentSpec #[] .SQLITE = sEmptyQuoted := by decide

private theorem cte_empty_hdr_eq : sWithP ++ #[] ++ sAggSelect ++ sEmptyQuoted ++ sAsFkComma = wCteEmptySub ++ sCommaSpace := by
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem cte_bug_m4_pg :
    ∃ sql_pg : OdinString,
      emit_cte_hash_rel_sql wCteSqliSpec .POSTGRES = .ok (sql_pg, true) ∧
      ∃ off, hasSubstringAt sql_pg wCteSqliPgSub off := by
  have hpg := emit_cte_hash_rel_sql_exact_pg wCteSqliSpec (by decide) (by decide)
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩ cte_wSqliCol_ok
  refine ⟨_, hpg, ?_⟩
  unfold emitCteHashRelSqlSpec
  simp only [beq_self_eq_true, ↓reduceIte, wCteSqliSpec, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, pgJsonPairSpec_sqli_pg]
  refine ⟨(sWithP ++ sParentSql ++ sAggSelect ++ quoteIdentSpec sPostId .POSTGRES ++ sAsFkComma ++ sPgJsonbAggOpen).size, ?_⟩
  have hsub := hasSubstringAt_append_middle
    (sWithP ++ sParentSql ++ sAggSelect ++ quoteIdentSpec sPostId .POSTGRES ++ sAsFkComma ++ sPgJsonbAggOpen)
    wCteSqliPgSub
    (#[41] ++ (if (#[] : OdinString) != #[] then sSpaceOrderBySpace ++ #[] else #[]) ++ sPgAsItemsFrom ++ quoteIdentSpec sComments .POSTGRES ++
      sSpaceWhereSpace ++ quoteIdentSpec sPostId .POSTGRES ++ sInSelect ++
      quoteIdentSpec sId .POSTGRES ++ sFromPGroupBy ++ quoteIdentSpec sPostId .POSTGRES ++
      sCloseParenSpace ++ sPgOuterSelect ++ quoteIdentSpec sComments .POSTGRES ++
      sOuterFromLeftJoin ++ quoteIdentSpec sId .POSTGRES)
  simp only [Array.append_assoc] at hsub ⊢
  exact hsub

private theorem cte_bug_m4_sq :
    ∃ sql_sq : OdinString,
      emit_cte_hash_rel_sql wCteSqliSpec .SQLITE = .ok (sql_sq, true) ∧
      ∃ off, hasSubstringAt sql_sq wCteSqliSqSub off := by
  have hsq := emit_cte_hash_rel_sql_exact_sq wCteSqliSpec (by decide) (by decide)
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
    wCteSqliSqSub
    (sSqAsItemsFromSub ++ quoteIdentSpec sComments .SQLITE ++
      sSpaceWhereSpace ++ quoteIdentSpec sPostId .SQLITE ++ sInSelect ++
      quoteIdentSpec sId .SQLITE ++ sFromPClose ++ (if (#[] : OdinString) != #[] then sSpaceOrderBySpace ++ #[] else #[]) ++
      sSqCloseGroupBy ++ quoteIdentSpec sPostId .SQLITE ++ sCloseParenSpace ++
      sSqOuterSelect ++ quoteIdentSpec sComments .SQLITE ++
      sOuterFromLeftJoin ++ quoteIdentSpec sId .SQLITE)
  simp only [Array.append_assoc] at hsub ⊢
  exact hsub

private theorem cte_bug_m5_pg :
    ∃ sql_pg : OdinString,
      emit_cte_hash_rel_sql wCteEmptyMetaSpec .POSTGRES = .ok (sql_pg, true) ∧
      ∃ off, hasSubstringAt sql_pg wCteEmptySub off := by
  have hpg := emit_cte_hash_rel_sql_exact_pg wCteEmptyMetaSpec (by decide) (by decide)
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩ cte_wEmpty_ok
  refine ⟨_, hpg, 0, ?_⟩
  unfold emitCteHashRelSqlSpec
  simp only [beq_self_eq_true, ↓reduceIte, wCteEmptyMetaSpec, quoteIdent_empty_pg]
  rw [cte_empty_hdr_eq]
  have hsub := hasSubstringAt_append_prefix wCteEmptySub
    (sCommaSpace ++ sPgJsonbAggOpen ++ joinSep sCommaSpace ((#[sId]).toList.map (fun c => pgJsonPairSpec c .POSTGRES)) ++
      #[41] ++ (if (#[] : OdinString) != #[] then sSpaceOrderBySpace ++ #[] else #[]) ++ sPgAsItemsFrom ++ sEmptyQuoted ++
      sSpaceWhereSpace ++ sEmptyQuoted ++ sInSelect ++ sEmptyQuoted ++ sFromPGroupBy ++ sEmptyQuoted ++
      sCloseParenSpace ++ sPgOuterSelect ++ sEmptyQuoted ++ sOuterFromLeftJoin ++ sEmptyQuoted)
  simp only [Array.append_assoc] at hsub ⊢
  exact hsub

private theorem cte_bug_m5_sq :
    ∃ sql_sq : OdinString,
      emit_cte_hash_rel_sql wCteEmptyMetaSpec .SQLITE = .ok (sql_sq, true) ∧
      ∃ off, hasSubstringAt sql_sq wCteEmptySub off := by
  have hsq := emit_cte_hash_rel_sql_exact_sq wCteEmptyMetaSpec (by decide) (by decide)
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩ cte_wEmpty_ok
  refine ⟨_, hsq, 0, ?_⟩
  unfold emitCteHashRelSqlSpec
  have hnp : (dialect_Dialect.SQLITE == dialect_Dialect.POSTGRES) = false := rfl
  simp only [hnp, Bool.false_eq_true, ↓reduceIte, wCteEmptyMetaSpec, quoteIdent_empty_sq]
  rw [cte_empty_hdr_eq]
  have hsub := hasSubstringAt_append_prefix wCteEmptySub
    (sCommaSpace ++ sSqJsonGroupOpen ++ joinSep sCommaSpace ((#[sId]).toList.map (fun c => sqJsonPairSpec c .SQLITE)) ++
      sSqAsItemsFromSub ++ sEmptyQuoted ++ sSpaceWhereSpace ++ sEmptyQuoted ++ sInSelect ++ sEmptyQuoted ++ sFromPClose ++
      (if (#[] : OdinString) != #[] then sSpaceOrderBySpace ++ #[] else #[]) ++
      sSqCloseGroupBy ++ sEmptyQuoted ++ sCloseParenSpace ++ sSqOuterSelect ++ sEmptyQuoted ++ sOuterFromLeftJoin ++ sEmptyQuoted)
  simp only [Array.append_assoc] at hsub ⊢
  exact hsub

/-- Machine-proven real TinyQuery bugs in `emit_cte_hash_rel_sql` (`miss_fuse.odin:382-427`):
    - **Bug M4 (SQL Injection via unescaped single quote in JSON key `col`, BOTH Postgres & SQLite)**:
      `fmt.sbprintf(&b, "'{0}', {1}", col, dialect.quote_ident(col, dial))` escapes `col` as an
      identifier but interpolates RAW `col` inside the single-quoted SQL string literal `'{0}'`!
      For `col = "a'); DROP TABLE users; --"`, BOTH Postgres and SQLite emit the unescaped
      breakout payload verbatim inside `jsonb_build_object(...)` / `json_object(...)`.
    - **Bug M5 (Empty metadata accepted -> invalid SQL, BOTH Postgres & SQLite)**:
      Empty `parent_sql`, `parent_col`, `rel_alias`, `child_table`, and `child_fk` all pass the
      guard and return `ok = true` with malformed `WITH _p AS MATERIALIZED ()` and illegal empty
      delimited identifiers `""`. -/
theorem emit_cte_hash_rel_sql_real_bugs :
    (∃ sql_pg : OdinString,
      emit_cte_hash_rel_sql wCteSqliSpec .POSTGRES = .ok (sql_pg, true) ∧
      ∃ off, hasSubstringAt sql_pg wCteSqliPgSub off) ∧
    (∃ sql_sq : OdinString,
      emit_cte_hash_rel_sql wCteSqliSpec .SQLITE = .ok (sql_sq, true) ∧
      ∃ off, hasSubstringAt sql_sq wCteSqliSqSub off) ∧
    (∃ sql_pg : OdinString,
      emit_cte_hash_rel_sql wCteEmptyMetaSpec .POSTGRES = .ok (sql_pg, true) ∧
      ∃ off, hasSubstringAt sql_pg wCteEmptySub off) ∧
    (∃ sql_sq : OdinString,
      emit_cte_hash_rel_sql wCteEmptyMetaSpec .SQLITE = .ok (sql_sq, true) ∧
      ∃ off, hasSubstringAt sql_sq wCteEmptySub off) :=
  ⟨cte_bug_m4_pg, cte_bug_m4_sq, cte_bug_m5_pg, cte_bug_m5_sq⟩

/-! ## Part 4: `emit_factorized_pool_cte` Exact Spec & Machine-Proven Bugs -/

/-- Unsupported dialects (`DUCKDB`, `MYSQL`, `CLICKHOUSE`) and empty `entity_cols` or `id_unions` are rejected cleanly. -/
theorem emit_factorized_pool_cte_rejects_unsupported_and_empty (spec : Factorized_Pool_Spec) :
    emit_factorized_pool_cte spec .DUCKDB = .ok (#[], #[], false) ∧
    emit_factorized_pool_cte spec .MYSQL = .ok (#[], #[], false) ∧
    emit_factorized_pool_cte spec .CLICKHOUSE = .ok (#[], #[], false) ∧
    (spec.entity_cols = #[] → ∀ d : dialect_Dialect, emit_factorized_pool_cte spec d = .ok (#[], #[], false)) ∧
    (spec.id_unions = #[] → (spec.entity_cols.size : Int) ≤ i64MaxInt →
      ∀ d : dialect_Dialect, emit_factorized_pool_cte spec d = .ok (#[], #[], false)) := by
  have h0ok : sliceLen (#[] : OdinSlice OdinString) = .ok (0 : I64) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold emit_factorized_pool_cte; rfl
  · unfold emit_factorized_pool_cte; rfl
  · unfold emit_factorized_pool_cte; rfl
  · intro he d
    unfold emit_factorized_pool_cte
    cases d
    · simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        he, h0ok, beq_self_eq_true, result_bind_ok, result_pure]
    · rfl
    · simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        he, h0ok, beq_self_eq_true, result_bind_ok, result_pure]
    · rfl
    · rfl
  · intro hu hcl d
    unfold emit_factorized_pool_cte
    cases d
    · simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        sliceLen_ok spec.entity_cols hcl, hu, h0ok, result_bind_ok, result_pure]
      cases (Int64.ofInt (spec.entity_cols.size : Int) == (0 : I64))
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, result_bind_ok]
      · simp only [↓reduceIte, result_bind_ok]
    · rfl
    · simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        sliceLen_ok spec.entity_cols hcl, hu, h0ok, result_bind_ok, result_pure]
      cases (Int64.ofInt (spec.entity_cols.size : Int) == (0 : I64))
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, result_bind_ok]
      · simp only [↓reduceIte, result_bind_ok]
    · rfl
    · rfl

private theorem sliceLoopAux_pool_cols (cols : OdinSlice OdinString) (dial : dialect_Dialect)
    (cte_sql : OdinString) (ok_v : OdinBool) (q_pk q_tbl select_expr : OdinString)
    (hcols_len : (cols.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < cols.size),
      isAsciiStr (cols[j]'hj) ∧ (3 * (cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    ∀ (k idx : Nat) (cb : OdinString),
      cols.size - idx = k →
      sliceLoopAux (ρ := OdinString × OdinString × OdinBool) cols idx (cb, cte_sql, ok_v, q_pk, q_tbl, select_expr)
        (fun (col : OdinString) (i : I64) (__bst_69 : (OdinString × OdinString × OdinBool × OdinString × OdinString × OdinString)) => do
          let (__bst_69_cb, __bst_69_cte_sql, __bst_69_ok, __bst_69_q_pk, __bst_69_q_tbl, __bst_69_select_expr) := __bst_69
          let mut cb : OdinString := __bst_69_cb
          let mut cte_sql : OdinString := __bst_69_cte_sql
          let mut ok : OdinBool := __bst_69_ok
          let mut q_pk : OdinString := __bst_69_q_pk
          let mut q_tbl : OdinString := __bst_69_q_tbl
          let mut select_expr : OdinString := __bst_69_select_expr
          if (i > (0 : I64)) then do
            cb := cb ++ ((#[(44 : U8), (32 : U8)] : OdinString))
          cb := cb ++ ((← dialect_quote_ident (col) (dial)))
          return LoopStep.cont (cb, cte_sql, ok, q_pk, q_tbl, select_expr))
      = .ok (.done (
          (if idx = 0 then
            cb ++ joinSep sCommaSpace ((cols.toList.drop 0).map (fun c => quoteIdentSpec c dial))
          else
            ((cols.toList.drop idx).map (fun c => quoteIdentSpec c dial)).foldl
              (fun acc q => acc ++ sCommaSpace ++ q) cb),
          cte_sql, ok_v, q_pk, q_tbl, select_expr)) := by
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
    (cte_sql : OdinString) (ok_v : OdinBool) (q_pk q_tbl select_expr : OdinString)
    (hunions_len : (unions.size : Int) ≤ i64MaxInt) :
    ∀ (k idx : Nat) (cb : OdinString),
      unions.size - idx = k →
      sliceLoopAux (ρ := OdinString × OdinString × OdinBool) unions idx (cb, cte_sql, ok_v, q_pk, q_tbl, select_expr)
        (fun (u : OdinString) (i : I64) (__bst_75 : (OdinString × OdinString × OdinBool × OdinString × OdinString × OdinString)) => do
          let (__bst_75_cb, __bst_75_cte_sql, __bst_75_ok, __bst_75_q_pk, __bst_75_q_tbl, __bst_75_select_expr) := __bst_75
          let mut cb : OdinString := __bst_75_cb
          let mut cte_sql : OdinString := __bst_75_cte_sql
          let mut ok : OdinBool := __bst_75_ok
          let mut q_pk : OdinString := __bst_75_q_pk
          let mut q_tbl : OdinString := __bst_75_q_tbl
          let mut select_expr : OdinString := __bst_75_select_expr
          if (i > (0 : I64)) then do
            cb := cb ++ ((#[(32 : U8), (85 : U8), (78 : U8), (73 : U8), (79 : U8), (78 : U8), (32 : U8)] : OdinString))
          cb := cb ++ (u)
          return LoopStep.cont (cb, cte_sql, ok, q_pk, q_tbl, select_expr))
      = .ok (.done (
          (if idx = 0 then
            cb ++ joinSep sSpaceUnionSpace (unions.toList.drop 0)
          else
            (unions.toList.drop idx).foldl (fun acc u => acc ++ sSpaceUnionSpace ++ u) cb),
          cte_sql, ok_v, q_pk, q_tbl, select_expr)) := by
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
    (cb cte_sql : OdinString) (ok_v : OdinBool) (q_pk q_tbl select_expr : OdinString)
    (hcols_len : (cols.size : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < cols.size),
      isAsciiStr (cols[j]'hj) ∧ (3 * (cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    ∀ (k idx : Nat) (sb : OdinString),
      cols.size - idx = k →
      sliceLoopAux (ρ := OdinString × OdinString × OdinBool) cols idx (cb, cte_sql, ok_v, q_pk, q_tbl, sb, select_expr)
        (fun (col : OdinString) (i : I64) (__bst_82 : (OdinString × OdinString × OdinBool × OdinString × OdinString × OdinString × OdinString)) => do
          let (__bst_82_cb, __bst_82_cte_sql, __bst_82_ok, __bst_82_q_pk, __bst_82_q_tbl, __bst_82_sb, __bst_82_select_expr) := __bst_82
          let mut cb : OdinString := __bst_82_cb
          let mut cte_sql : OdinString := __bst_82_cte_sql
          let mut ok : OdinBool := __bst_82_ok
          let mut q_pk : OdinString := __bst_82_q_pk
          let mut q_tbl : OdinString := __bst_82_q_tbl
          let mut sb : OdinString := __bst_82_sb
          let mut select_expr : OdinString := __bst_82_select_expr
          if (i > (0 : I64)) then do
            sb := sb ++ ((#[(44 : U8), (32 : U8)] : OdinString))
          let __sbf_83 : OdinString := (← odinStringConcatenate (#[(#[(39 : U8)] : OdinString), col, (#[(39 : U8), (44 : U8), (32 : U8)] : OdinString), (← dialect_quote_ident (col) (dial))] : (OdinSlice OdinString)))
          sb := sb ++ __sbf_83
          return LoopStep.cont (cb, cte_sql, ok, q_pk, q_tbl, sb, select_expr))
      = .ok (.done (cb, cte_sql, ok_v, q_pk, q_tbl,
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
    have hqsz := quoteIdentSpec_size_le (cols[idx]'hlt) dial
    have hcat : odinStringConcatenate #[sSingleQuote, cols[idx]'hlt, sQuoteCommaSpace, quoteIdentSpec (cols[idx]'hlt) dial] =
        .ok (pgJsonPairSpec (cols[idx]'hlt) dial) := by
      have h := odinStringConcatenate_exact #[sSingleQuote, cols[idx]'hlt, sQuoteCommaSpace, quoteIdentSpec (cols[idx]'hlt) dial]
        (by simp) (by simp [i64MaxInt]) (by
          simp only [List.foldl_cons, List.foldl_nil, Array.empty_append, Array.size_append]
          have hs1 : sSingleQuote.size = 1 := rfl
          have hs2 : sQuoteCommaSpace.size = 3 := rfl
          omega)
      rw [h]; simp [pgJsonPairSpec]
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte]
    let p0 := pgJsonPairSpec (cols[idx]'hlt) dial
    cases idx with
    | zero =>
      have hng : ¬ (Int64.ofInt ((0 : Nat) : Int) > (0 : I64)) := by decide
      simp only [hng, ↓reduceIte]
      rw [hq, result_bind_ok]
      rw [show odinStringConcatenate #[#[39], cols[0]'hlt, #[39, 44, 32], quoteIdentSpec (cols[0]'hlt) dial] =
        Result.ok p0 from hcat, result_bind_ok]
      rw [result_pure, result_bind_ok]
      dsimp only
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
      rw [hq, result_bind_ok]
      rw [show odinStringConcatenate #[#[39], cols[m + 1]'hlt, #[39, 44, 32], quoteIdentSpec (cols[m + 1]'hlt) dial] =
        Result.ok p0 from hcat, result_bind_ok]
      rw [result_pure, result_bind_ok]
      dsimp only
      have hih := ih (m + 2) (sb ++ sCommaSpace ++ p0) (by omega)
      dsimp only [sCommaSpace] at hih
      rw [hih]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [array_toList_drop_eq_cons cols (m + 1) hlt, List.map_cons, List.foldl_cons]
      rfl

private theorem pool_pair_eq (a1 tbl a2 cols a3 qtbl a4 qpk a5 unions a6 b1 b2 pairs b3 b4 : OdinString) :
    ((((((a1 ++ tbl) ++ a2) ++ cols) ++ ((((a3 ++ qtbl) ++ a4) ++ qpk) ++ a5)) ++ unions) ++ a6,
      (((b1 ++ qpk) ++ b2) ++ pairs) ++ (((b3 ++ tbl) ++ b4) ++ tbl), true) =
    ((((((((((a1 ++ tbl) ++ a2) ++ cols) ++ a3) ++ qtbl) ++ a4) ++ qpk) ++ a5) ++ unions) ++ a6,
      ((((((b1 ++ qpk) ++ b2) ++ pairs) ++ b3) ++ tbl) ++ b4) ++ tbl, true) := by
  simp only [Array.append_assoc]

private theorem emit_factorized_pool_cte_exact_pg (spec : Factorized_Pool_Spec)
    (hne_cols : 0 < spec.entity_cols.size)
    (hne_unions : 0 < spec.id_unions.size)
    (hcols_len : (spec.entity_cols.size : Int) ≤ i64MaxInt)
    (hunions_len : (spec.id_unions.size : Int) ≤ i64MaxInt)
    (h_tbl : isAsciiStr spec.entity_table ∧ (2 * spec.entity_table.size + 2 * spec.entity_pk.size + 128 : Int) ≤ i64MaxInt)
    (h_pk : isAsciiStr spec.entity_pk ∧ (2 * spec.entity_pk.size + 128 : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < spec.entity_cols.size),
      isAsciiStr (spec.entity_cols[j]'hj) ∧ (3 * (spec.entity_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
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
  have hqt := dialect_quote_ident_exact spec.entity_table .POSTGRES h_tbl.1 (by omega)
  have hqp := dialect_quote_ident_exact spec.entity_pk .POSTGRES h_pk.1 (by omega)
  have hqt_sz := quoteIdentSpec_size_le spec.entity_table .POSTGRES
  have hqp_sz := quoteIdentSpec_size_le spec.entity_pk .POSTGRES
  have hcat_hdr := odinStringConcatenate_3 sPoolPrefix spec.entity_table sAsSelect (by
    have hs1 : sPoolPrefix.size = 6 := rfl
    have hs2 : sAsSelect.size = 12 := rfl
    omega)
  have hcat_from := odinStringConcatenate_5 sSpaceFromSpace (quoteIdentSpec spec.entity_table .POSTGRES)
    sSpaceWhereSpace (quoteIdentSpec spec.entity_pk .POSTGRES) sSpaceInOpen (by
      have hs1 : sSpaceFromSpace.size = 6 := rfl
      have hs2 : sSpaceWhereSpace.size = 7 := rfl
      have hs3 : sSpaceInOpen.size = 5 := rfl
      omega)
  have hnot_c : ¬ ((spec.entity_cols.size : Int) > i64MaxInt) := by omega
  have hnot_u : ¬ ((spec.id_unions.size : Int) > i64MaxInt) := by omega
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcl, hne_c0,
    hul, hne_u0, hqt, hqp, result_bind_ok, Array.empty_append]
  rw [result_pure, result_bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [result_pure, result_bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [sPoolPrefix, sAsSelect] at hcat_hdr
  rw [hcat_hdr, result_bind_ok]
  unfold sliceLoop
  simp only [hnot_c, hnot_u, ↓reduceIte]
  have hloop_c := sliceLoopAux_pool_cols spec.entity_cols .POSTGRES #[] false
    (quoteIdentSpec spec.entity_pk .POSTGRES) (quoteIdentSpec spec.entity_table .POSTGRES) #[]
    hcols_len hcols_ok spec.entity_cols.size 0 ((sPoolPrefix ++ spec.entity_table) ++ sAsSelect) (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop_c
  dsimp only [sPoolPrefix, sAsSelect] at hloop_c
  rw [hloop_c, result_bind_ok]
  dsimp only
  dsimp only [sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen] at hcat_from
  rw [hcat_from, result_bind_ok]
  let cb1 := ((sPoolPrefix ++ spec.entity_table) ++ sAsSelect) ++
    joinSep sCommaSpace (spec.entity_cols.toList.map (fun c => quoteIdentSpec c .POSTGRES)) ++
    ((((sSpaceFromSpace ++ quoteIdentSpec spec.entity_table .POSTGRES) ++ sSpaceWhereSpace) ++
      quoteIdentSpec spec.entity_pk .POSTGRES) ++ sSpaceInOpen)
  have hloop_u := sliceLoopAux_pool_unions spec.id_unions #[] false
    (quoteIdentSpec spec.entity_pk .POSTGRES) (quoteIdentSpec spec.entity_table .POSTGRES) #[]
    hunions_len spec.id_unions.size 0 cb1 (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop_u
  dsimp only [cb1, sPoolPrefix, sAsSelect, sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen] at hloop_u
  rw [hloop_u, result_bind_ok]
  dsimp only
  simp only [beq_self_eq_true, ↓reduceIte]
  have hcat_open := odinStringConcatenate_3 sPgPoolOpen (quoteIdentSpec spec.entity_pk .POSTGRES) sPgTextBuildObj (by
    have hs1 : sPgPoolOpen.size = 34 := rfl
    have hs2 : sPgTextBuildObj.size = 27 := rfl
    omega)
  have hcat_close := odinStringConcatenate_4 sCloseFromPool spec.entity_table sPgPoolCloseMid spec.entity_table (by
    have hs1 : sCloseFromPool.size = 14 := rfl
    have hs2 : sPgPoolCloseMid.size = 26 := rfl
    omega)
  dsimp only [sPgPoolOpen, sPgTextBuildObj] at hcat_open
  rw [hcat_open, result_bind_ok]
  have hloop_p := sliceLoopAux_pool_pairs spec.entity_cols .POSTGRES
    ((cb1 ++ joinSep sSpaceUnionSpace spec.id_unions.toList) ++ sCloseClose) #[] false
    (quoteIdentSpec spec.entity_pk .POSTGRES) (quoteIdentSpec spec.entity_table .POSTGRES) #[]
    hcols_len hcols_ok spec.entity_cols.size 0
    ((sPgPoolOpen ++ quoteIdentSpec spec.entity_pk .POSTGRES) ++ sPgTextBuildObj) (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop_p
  dsimp only [cb1, sPoolPrefix, sAsSelect, sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen, sCloseClose, sPgPoolOpen, sPgTextBuildObj] at hloop_p
  rw [hloop_p, result_bind_ok]
  dsimp only
  dsimp only [sCloseFromPool, sPgPoolCloseMid] at hcat_close
  rw [hcat_close, result_bind_ok]
  rw [result_pure]
  dsimp only [sPoolPrefix, sAsSelect, sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen, sCloseClose, sPgPoolOpen, sPgTextBuildObj, sCloseFromPool, sPgPoolCloseMid]
  exact congrArg Result.ok (pool_pair_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

private theorem emit_factorized_pool_cte_exact_sq (spec : Factorized_Pool_Spec)
    (hne_cols : 0 < spec.entity_cols.size)
    (hne_unions : 0 < spec.id_unions.size)
    (hcols_len : (spec.entity_cols.size : Int) ≤ i64MaxInt)
    (hunions_len : (spec.id_unions.size : Int) ≤ i64MaxInt)
    (h_tbl : isAsciiStr spec.entity_table ∧ (2 * spec.entity_table.size + 2 * spec.entity_pk.size + 128 : Int) ≤ i64MaxInt)
    (h_pk : isAsciiStr spec.entity_pk ∧ (2 * spec.entity_pk.size + 128 : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < spec.entity_cols.size),
      isAsciiStr (spec.entity_cols[j]'hj) ∧ (3 * (spec.entity_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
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
  have hqt := dialect_quote_ident_exact spec.entity_table .SQLITE h_tbl.1 (by omega)
  have hqp := dialect_quote_ident_exact spec.entity_pk .SQLITE h_pk.1 (by omega)
  have hqt_sz := quoteIdentSpec_size_le spec.entity_table .SQLITE
  have hqp_sz := quoteIdentSpec_size_le spec.entity_pk .SQLITE
  have hcat_hdr := odinStringConcatenate_3 sPoolPrefix spec.entity_table sAsSelect (by
    have hs1 : sPoolPrefix.size = 6 := rfl
    have hs2 : sAsSelect.size = 12 := rfl
    omega)
  have hcat_from := odinStringConcatenate_5 sSpaceFromSpace (quoteIdentSpec spec.entity_table .SQLITE)
    sSpaceWhereSpace (quoteIdentSpec spec.entity_pk .SQLITE) sSpaceInOpen (by
      have hs1 : sSpaceFromSpace.size = 6 := rfl
      have hs2 : sSpaceWhereSpace.size = 7 := rfl
      have hs3 : sSpaceInOpen.size = 5 := rfl
      omega)
  have hnot_c : ¬ ((spec.entity_cols.size : Int) > i64MaxInt) := by omega
  have hnot_u : ¬ ((spec.id_unions.size : Int) > i64MaxInt) := by omega
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcl, hne_c0,
    hul, hne_u0, hqt, hqp, result_bind_ok, Array.empty_append]
  rw [result_pure, result_bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [result_pure, result_bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [sPoolPrefix, sAsSelect] at hcat_hdr
  rw [hcat_hdr, result_bind_ok]
  unfold sliceLoop
  simp only [hnot_c, hnot_u, ↓reduceIte]
  have hloop_c := sliceLoopAux_pool_cols spec.entity_cols .SQLITE #[] false
    (quoteIdentSpec spec.entity_pk .SQLITE) (quoteIdentSpec spec.entity_table .SQLITE) #[]
    hcols_len hcols_ok spec.entity_cols.size 0 ((sPoolPrefix ++ spec.entity_table) ++ sAsSelect) (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop_c
  dsimp only [sPoolPrefix, sAsSelect] at hloop_c
  rw [hloop_c, result_bind_ok]
  dsimp only
  dsimp only [sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen] at hcat_from
  rw [hcat_from, result_bind_ok]
  let cb1 := ((sPoolPrefix ++ spec.entity_table) ++ sAsSelect) ++
    joinSep sCommaSpace (spec.entity_cols.toList.map (fun c => quoteIdentSpec c .SQLITE)) ++
    ((((sSpaceFromSpace ++ quoteIdentSpec spec.entity_table .SQLITE) ++ sSpaceWhereSpace) ++
      quoteIdentSpec spec.entity_pk .SQLITE) ++ sSpaceInOpen)
  have hloop_u := sliceLoopAux_pool_unions spec.id_unions #[] false
    (quoteIdentSpec spec.entity_pk .SQLITE) (quoteIdentSpec spec.entity_table .SQLITE) #[]
    hunions_len spec.id_unions.size 0 cb1 (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop_u
  dsimp only [cb1, sPoolPrefix, sAsSelect, sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen] at hloop_u
  rw [hloop_u, result_bind_ok]
  dsimp only
  have hnotpg : (dialect_Dialect.SQLITE == dialect_Dialect.POSTGRES) = false := rfl
  simp only [hnotpg, Bool.false_eq_true, ↓reduceIte]
  have hcat_open := odinStringConcatenate_3 sSqPoolOpen (quoteIdentSpec spec.entity_pk .SQLITE) sSqAsTextJsonObj (by
    have hs1 : sSqPoolOpen.size = 40 := rfl
    have hs2 : sSqAsTextJsonObj.size = 23 := rfl
    omega)
  have hcat_close := odinStringConcatenate_4 sCloseFromPool spec.entity_table sSqPoolCloseMid spec.entity_table (by
    have hs1 : sCloseFromPool.size = 14 := rfl
    have hs2 : sSqPoolCloseMid.size = 19 := rfl
    omega)
  dsimp only [sSqPoolOpen, sSqAsTextJsonObj] at hcat_open
  rw [hcat_open, result_bind_ok]
  have hloop_p := sliceLoopAux_pool_pairs spec.entity_cols .SQLITE
    ((cb1 ++ joinSep sSpaceUnionSpace spec.id_unions.toList) ++ sCloseClose) #[] false
    (quoteIdentSpec spec.entity_pk .SQLITE) (quoteIdentSpec spec.entity_table .SQLITE) #[]
    hcols_len hcols_ok spec.entity_cols.size 0
    ((sSqPoolOpen ++ quoteIdentSpec spec.entity_pk .SQLITE) ++ sSqAsTextJsonObj) (Nat.sub_zero _)
  simp only [↓reduceIte, List.drop_zero] at hloop_p
  dsimp only [cb1, sPoolPrefix, sAsSelect, sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen, sCloseClose, sSqPoolOpen, sSqAsTextJsonObj] at hloop_p
  rw [hloop_p, result_bind_ok]
  dsimp only
  dsimp only [sCloseFromPool, sSqPoolCloseMid] at hcat_close
  rw [hcat_close, result_bind_ok]
  rw [result_pure]
  dsimp only [sPoolPrefix, sAsSelect, sSpaceFromSpace, sSpaceWhereSpace, sSpaceInOpen, sCloseClose, sSqPoolOpen, sSqAsTextJsonObj, sCloseFromPool, sSqPoolCloseMid]
  exact congrArg Result.ok (pool_pair_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- Exact specification for `miss_fuse.odin:emit_factorized_pool_cte` on PostgreSQL and SQLite. -/
theorem emit_factorized_pool_cte_exact (spec : Factorized_Pool_Spec) (dial : dialect_Dialect)
    (hdial : dial = .POSTGRES ∨ dial = .SQLITE)
    (hne_cols : 0 < spec.entity_cols.size)
    (hne_unions : 0 < spec.id_unions.size)
    (hcols_len : (spec.entity_cols.size : Int) ≤ i64MaxInt)
    (hunions_len : (spec.id_unions.size : Int) ≤ i64MaxInt)
    (h_tbl : isAsciiStr spec.entity_table ∧ (2 * spec.entity_table.size + 2 * spec.entity_pk.size + 128 : Int) ≤ i64MaxInt)
    (h_pk : isAsciiStr spec.entity_pk ∧ (2 * spec.entity_pk.size + 128 : Int) ≤ i64MaxInt)
    (hcols_ok : ∀ (j : Nat) (hj : j < spec.entity_cols.size),
      isAsciiStr (spec.entity_cols[j]'hj) ∧ (3 * (spec.entity_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt) :
    emit_factorized_pool_cte spec dial =
      Result.ok (emitPoolCteSqlSpec spec dial, emitPoolSelectExprSpec spec dial, true) := by
  rcases hdial with rfl | rfl
  · exact emit_factorized_pool_cte_exact_pg spec hne_cols hne_unions hcols_len hunions_len h_tbl h_pk hcols_ok
  · exact emit_factorized_pool_cte_exact_sq spec hne_cols hne_unions hcols_len hunions_len h_tbl h_pk hcols_ok

private theorem pool_mk_ok1 (spec : Factorized_Pool_Spec) (c : OdinString)
    (hcol : spec.entity_cols = #[c])
    (ha : isAsciiStr c) (hsz : (3 * c.size + 16 : Int) ≤ i64MaxInt) :
    ∀ (j : Nat) (hj : j < spec.entity_cols.size),
      isAsciiStr (spec.entity_cols[j]'hj) ∧ (3 * (spec.entity_cols[j]'hj).size + 16 : Int) ≤ i64MaxInt := by
  intro j hj
  have hj0 : j = 0 := by rw [hcol] at hj; simp at hj; omega
  subst hj0
  simp only [hcol]
  exact ⟨ha, hsz⟩

private theorem quoteIdent_id_pg : quoteIdentSpec sId .POSTGRES = sId := by decide +kernel
private theorem quoteIdent_id_sq : quoteIdentSpec sId .SQLITE = sId := by decide +kernel
private theorem quoteIdent_name_pg : quoteIdentSpec sName .POSTGRES = sName := by decide +kernel
private theorem quoteIdent_name_sq : quoteIdentSpec sName .SQLITE = sName := by decide +kernel
private theorem quoteIdent_users_pg : quoteIdentSpec sUsers .POSTGRES = sUsers := by decide +kernel
private theorem quoteIdent_users_sq : quoteIdentSpec sUsers .SQLITE = sUsers := by decide +kernel
private theorem quoteIdent_myusers_pg : quoteIdentSpec sMyUsers .POSTGRES = sQuotedMyUsers := by decide

private theorem pool_table_sqli_pre : sPoolPrefix ++ sPoolTableSqli ++ sAsSelect ++ sId = wPoolTableSqliCtePre := by
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_table_sqli_suf_pg : sCloseFromPool ++ sPoolTableSqli ++ sPgPoolCloseMid ++ sPoolTableSqli =
    #[41, 41, 32] ++ wPoolTableSqliSelPgSub := by
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_table_sqli_suf_sq : sCloseFromPool ++ sPoolTableSqli ++ sSqPoolCloseMid ++ sPoolTableSqli =
    #[41, 41, 32] ++ wPoolTableSqliSelSqSub := by
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_bug_m6a :
    ∃ cte sel, emit_factorized_pool_cte wPoolHyphenSpec .POSTGRES = .ok (cte, sel, true) ∧
      cte = wPoolHyphenCte ∧ sel = wPoolHyphenSelPg := by
  have h := emit_factorized_pool_cte_exact_pg wPoolHyphenSpec (by decide) (by decide)
    (by decide) (by decide) ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolHyphenSpec sId rfl (isAscii_of_all _ (by decide)) (by decide))
  refine ⟨_, _, h, ?_, ?_⟩
  · unfold emitPoolCteSqlSpec
    simp only [wPoolHyphenSpec, List.toList_toArray, List.map_cons, List.map_nil, joinSep, List.foldl_nil, quoteIdent_myusers_pg, quoteIdent_id_pg]
    apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl
  · unfold emitPoolSelectExprSpec
    simp only [wPoolHyphenSpec, beq_self_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
      List.map_nil, joinSep, List.foldl_nil, pgJsonPairSpec, quoteIdent_id_pg]
    apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_bug_m6b_pg :
    ∃ cte sel, emit_factorized_pool_cte wPoolTableSqliSpec .POSTGRES = .ok (cte, sel, true) ∧
      hasSubstringAt cte wPoolTableSqliCtePre 0 ∧
      ∃ off, hasSubstringAt sel wPoolTableSqliSelPgSub off := by
  have h := emit_factorized_pool_cte_exact_pg wPoolTableSqliSpec (by decide) (by decide)
    (by decide) (by decide) ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolTableSqliSpec sId rfl (isAscii_of_all _ (by decide)) (by decide))
  refine ⟨_, _, h, ?_, ?_⟩
  · unfold emitPoolCteSqlSpec
    simp only [wPoolTableSqliSpec, List.toList_toArray, List.map_cons, List.map_nil, joinSep, List.foldl_nil, quoteIdent_id_pg]
    rw [pool_table_sqli_pre]
    have hsub := hasSubstringAt_append_prefix wPoolTableSqliCtePre
      (sSpaceFromSpace ++ quoteIdentSpec sPoolTableSqli .POSTGRES ++
        sSpaceWhereSpace ++ sId ++ sSpaceInOpen ++ sSelect1 ++ sCloseClose)
    simp only [Array.append_assoc] at hsub ⊢
    exact hsub
  · unfold emitPoolSelectExprSpec
    simp only [wPoolTableSqliSpec, beq_self_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
      List.map_nil, joinSep, List.foldl_nil, quoteIdent_id_pg]
    refine ⟨(sPgPoolOpen ++ sId ++ sPgTextBuildObj ++ pgJsonPairSpec sId .POSTGRES ++ #[41, 41, 32]).size, ?_⟩
    have hsub := hasSubstringAt_append_middle
      (sPgPoolOpen ++ sId ++ sPgTextBuildObj ++ pgJsonPairSpec sId .POSTGRES ++ #[41, 41, 32])
      wPoolTableSqliSelPgSub #[]
    simp only [Array.append_empty, Array.append_assoc] at hsub ⊢
    rw [show sCloseFromPool ++ (sPoolTableSqli ++ (sPgPoolCloseMid ++ sPoolTableSqli)) =
        #[41, 41, 32] ++ wPoolTableSqliSelPgSub from by simpa only [Array.append_assoc] using pool_table_sqli_suf_pg]
    exact hsub

private theorem pool_bug_m6b_sq :
    ∃ cte sel, emit_factorized_pool_cte wPoolTableSqliSpec .SQLITE = .ok (cte, sel, true) ∧
      hasSubstringAt cte wPoolTableSqliCtePre 0 ∧
      ∃ off, hasSubstringAt sel wPoolTableSqliSelSqSub off := by
  have h := emit_factorized_pool_cte_exact_sq wPoolTableSqliSpec (by decide) (by decide)
    (by decide) (by decide) ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolTableSqliSpec sId rfl (isAscii_of_all _ (by decide)) (by decide))
  refine ⟨_, _, h, ?_, ?_⟩
  · unfold emitPoolCteSqlSpec
    simp only [wPoolTableSqliSpec, List.toList_toArray, List.map_cons, List.map_nil, joinSep, List.foldl_nil, quoteIdent_id_sq]
    rw [pool_table_sqli_pre]
    have hsub := hasSubstringAt_append_prefix wPoolTableSqliCtePre
      (sSpaceFromSpace ++ quoteIdentSpec sPoolTableSqli .SQLITE ++
        sSpaceWhereSpace ++ sId ++ sSpaceInOpen ++ sSelect1 ++ sCloseClose)
    simp only [Array.append_assoc] at hsub ⊢
    exact hsub
  · unfold emitPoolSelectExprSpec
    have hnp : (dialect_Dialect.SQLITE == dialect_Dialect.POSTGRES) = false := rfl
    simp only [wPoolTableSqliSpec, hnp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
      List.map_nil, joinSep, List.foldl_nil, quoteIdent_id_sq]
    refine ⟨(sSqPoolOpen ++ sId ++ sSqAsTextJsonObj ++ pgJsonPairSpec sId .SQLITE ++ #[41, 41, 32]).size, ?_⟩
    have hsub := hasSubstringAt_append_middle
      (sSqPoolOpen ++ sId ++ sSqAsTextJsonObj ++ pgJsonPairSpec sId .SQLITE ++ #[41, 41, 32])
      wPoolTableSqliSelSqSub #[]
    simp only [Array.append_empty, Array.append_assoc] at hsub ⊢
    rw [show sCloseFromPool ++ (sPoolTableSqli ++ (sSqPoolCloseMid ++ sPoolTableSqli)) =
        #[41, 41, 32] ++ wPoolTableSqliSelSqSub from by simpa only [Array.append_assoc] using pool_table_sqli_suf_sq]
    exact hsub

private theorem pool_bug_m7_pg :
    ∃ cte sel, emit_factorized_pool_cte wPoolColSqliSpec .POSTGRES = .ok (cte, sel, true) ∧
      ∃ off, hasSubstringAt sel wCteSqliPgSub off := by
  have h := emit_factorized_pool_cte_exact_pg wPoolColSqliSpec (by decide) (by decide)
    (by decide) (by decide) ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolColSqliSpec wSqliCol rfl (isAscii_of_all _ (by decide)) (by decide))
  refine ⟨_, _, h, ?_⟩
  unfold emitPoolSelectExprSpec
  simp only [wPoolColSqliSpec, beq_self_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, quoteIdent_id_pg, pgJsonPairSpec_sqli_pg]
  refine ⟨(sPgPoolOpen ++ sId ++ sPgTextBuildObj).size, ?_⟩
  have hsub := hasSubstringAt_append_middle
    (sPgPoolOpen ++ sId ++ sPgTextBuildObj)
    wCteSqliPgSub
    (sCloseFromPool ++ sUsers ++ sPgPoolCloseMid ++ sUsers)
  simp only [Array.append_assoc] at hsub ⊢
  exact hsub

private theorem pool_bug_m7_sq :
    ∃ cte sel, emit_factorized_pool_cte wPoolColSqliSpec .SQLITE = .ok (cte, sel, true) ∧
      ∃ off, hasSubstringAt sel wCteSqliPgSub off := by
  have h := emit_factorized_pool_cte_exact_sq wPoolColSqliSpec (by decide) (by decide)
    (by decide) (by decide) ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolColSqliSpec wSqliCol rfl (isAscii_of_all _ (by decide)) (by decide))
  refine ⟨_, _, h, ?_⟩
  unfold emitPoolSelectExprSpec
  have hnp : (dialect_Dialect.SQLITE == dialect_Dialect.POSTGRES) = false := rfl
  simp only [wPoolColSqliSpec, hnp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, quoteIdent_id_sq, pgJsonPairSpec_sqli_sq]
  refine ⟨(sSqPoolOpen ++ sId ++ sSqAsTextJsonObj).size, ?_⟩
  have hsub := hasSubstringAt_append_middle
    (sSqPoolOpen ++ sId ++ sSqAsTextJsonObj)
    wCteSqliPgSub
    (sCloseFromPool ++ sUsers ++ sSqPoolCloseMid ++ sUsers)
  simp only [Array.append_assoc] at hsub ⊢
  exact hsub

private theorem pool_bug_m8_pg_cte : emitPoolCteSqlSpec wPoolMissingPkSpec .POSTGRES = wPoolMissingPkCte := by
  unfold emitPoolCteSqlSpec
  simp only [wPoolMissingPkSpec, List.toList_toArray, List.map_cons, List.map_nil, joinSep, List.foldl_nil,
    quoteIdent_users_pg, quoteIdent_id_pg, quoteIdent_name_pg]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_bug_m8_pg_sel : emitPoolSelectExprSpec wPoolMissingPkSpec .POSTGRES = wPoolMissingPkSelPg := by
  unfold emitPoolSelectExprSpec
  simp only [wPoolMissingPkSpec, beq_self_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, pgJsonPairSpec, quoteIdent_id_pg, quoteIdent_name_pg]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_bug_m8_pg :
    ∃ cte sel, emit_factorized_pool_cte wPoolMissingPkSpec .POSTGRES = .ok (cte, sel, true) ∧
      cte = wPoolMissingPkCte ∧ sel = wPoolMissingPkSelPg := by
  have h := emit_factorized_pool_cte_exact_pg wPoolMissingPkSpec (by decide) (by decide)
    (by decide) (by decide) ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolMissingPkSpec sName rfl (isAscii_of_all _ (by decide)) (by decide))
  exact ⟨_, _, h, pool_bug_m8_pg_cte, pool_bug_m8_pg_sel⟩

private theorem pool_bug_m8_sq_cte : emitPoolCteSqlSpec wPoolMissingPkSpec .SQLITE = wPoolMissingPkCte := by
  unfold emitPoolCteSqlSpec
  simp only [wPoolMissingPkSpec, List.toList_toArray, List.map_cons, List.map_nil, joinSep, List.foldl_nil,
    quoteIdent_users_sq, quoteIdent_id_sq, quoteIdent_name_sq]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_bug_m8_sq_sel : emitPoolSelectExprSpec wPoolMissingPkSpec .SQLITE = wPoolMissingPkSelSq := by
  unfold emitPoolSelectExprSpec
  have hnp : (dialect_Dialect.SQLITE == dialect_Dialect.POSTGRES) = false := rfl
  simp only [wPoolMissingPkSpec, hnp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, List.map_cons,
    List.map_nil, joinSep, List.foldl_nil, pgJsonPairSpec, quoteIdent_id_sq, quoteIdent_name_sq]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

private theorem pool_bug_m8_sq :
    ∃ cte sel, emit_factorized_pool_cte wPoolMissingPkSpec .SQLITE = .ok (cte, sel, true) ∧
      cte = wPoolMissingPkCte ∧ sel = wPoolMissingPkSelSq := by
  have h := emit_factorized_pool_cte_exact_sq wPoolMissingPkSpec (by decide) (by decide)
    (by decide) (by decide) ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolMissingPkSpec sName rfl (isAscii_of_all _ (by decide)) (by decide))
  exact ⟨_, _, h, pool_bug_m8_sq_cte, pool_bug_m8_sq_sel⟩

private theorem pool_bug_m9 :
    ∃ cte sel, emit_factorized_pool_cte wPoolEmptyMetaSpec .POSTGRES = .ok (cte, sel, true) ∧
      cte = wPoolEmptyCte := by
  have h := emit_factorized_pool_cte_exact_pg wPoolEmptyMetaSpec (by decide) (by decide)
    (by decide) (by decide) ⟨isAscii_of_all _ (by decide), by decide⟩ ⟨isAscii_of_all _ (by decide), by decide⟩
    (pool_mk_ok1 wPoolEmptyMetaSpec sName rfl (isAscii_of_all _ (by decide)) (by decide))
  refine ⟨_, _, h, ?_⟩
  unfold emitPoolCteSqlSpec
  simp only [wPoolEmptyMetaSpec, List.toList_toArray, List.map_cons, List.map_nil, joinSep, List.foldl_nil,
    quoteIdent_empty_pg, quoteIdent_name_pg]
  apply Array.toList_inj.mp; simp only [Array.toList_append]; rfl

/-- Machine-proven real TinyQuery bugs in `emit_factorized_pool_cte` (`miss_fuse.odin:438-483`):
    - **Bug M6a (Broken SQL on hyphenated/non-ident `entity_table`)**: `"my-users"` is quoted in
      `FROM "my-users"`, yet spliced UNQUOTED into `_pool_my-users` and `__pool_my-users`!
    - **Bug M6b (Direct SQL Injection #1 via unquoted `entity_table`)**: adversarial `entity_table`
      is spliced verbatim into `_pool_{0}` in `cte_sql` AND twice in `select_expr` (`FROM _pool_{0}`
      and `AS __pool_{0}`), on BOTH Postgres and SQLite!
    - **Bug M7 (Direct SQL Injection #2 via unescaped `entity_cols` JSON key)**: single quote in
      `entity_cols` breaks out of `'col'` in `select_expr` on BOTH Postgres and SQLite!
    - **Bug M8 (Broken SQL when `entity_pk ∉ entity_cols`)**: CTE projects only `SELECT name FROM users ...`
      without `id`, then `select_expr` references `id::text` / `CAST(id AS TEXT)` from `_pool_users`!
    - **Bug M9 (Empty metadata & empty `id_unions` accepted)**: empty `entity_table`, `entity_pk`, and
      `id_unions = [""]` return `ok = true` with invalid `_pool_ AS (SELECT name FROM "" WHERE "" IN ())`! -/
theorem emit_factorized_pool_cte_real_bugs :
    -- Bug M6a: hyphenated table name unquoted in CTE name & alias
    (∃ cte sel, emit_factorized_pool_cte wPoolHyphenSpec .POSTGRES = .ok (cte, sel, true) ∧
      cte = wPoolHyphenCte ∧ sel = wPoolHyphenSelPg) ∧
    -- Bug M6b: SQL injection via raw `entity_table` on Postgres & SQLite
    (∃ cte sel, emit_factorized_pool_cte wPoolTableSqliSpec .POSTGRES = .ok (cte, sel, true) ∧
      hasSubstringAt cte wPoolTableSqliCtePre 0 ∧
      ∃ off, hasSubstringAt sel wPoolTableSqliSelPgSub off) ∧
    (∃ cte sel, emit_factorized_pool_cte wPoolTableSqliSpec .SQLITE = .ok (cte, sel, true) ∧
      hasSubstringAt cte wPoolTableSqliCtePre 0 ∧
      ∃ off, hasSubstringAt sel wPoolTableSqliSelSqSub off) ∧
    -- Bug M7: SQL injection via unescaped single quote in `entity_cols` JSON key on Postgres & SQLite
    (∃ cte sel, emit_factorized_pool_cte wPoolColSqliSpec .POSTGRES = .ok (cte, sel, true) ∧
      ∃ off, hasSubstringAt sel wCteSqliPgSub off) ∧
    (∃ cte sel, emit_factorized_pool_cte wPoolColSqliSpec .SQLITE = .ok (cte, sel, true) ∧
      ∃ off, hasSubstringAt sel wCteSqliPgSub off) ∧
    -- Bug M8: `entity_pk = "id"` missing from CTE SELECT list yet referenced by outer SELECT
    (∃ cte sel, emit_factorized_pool_cte wPoolMissingPkSpec .POSTGRES = .ok (cte, sel, true) ∧
      cte = wPoolMissingPkCte ∧ sel = wPoolMissingPkSelPg) ∧
    (∃ cte sel, emit_factorized_pool_cte wPoolMissingPkSpec .SQLITE = .ok (cte, sel, true) ∧
      cte = wPoolMissingPkCte ∧ sel = wPoolMissingPkSelSq) ∧
    -- Bug M9: empty table/pk/union query accepted
    (∃ cte sel, emit_factorized_pool_cte wPoolEmptyMetaSpec .POSTGRES = .ok (cte, sel, true) ∧
      cte = wPoolEmptyCte) :=
  ⟨pool_bug_m6a, pool_bug_m6b_pg, pool_bug_m6b_sq, pool_bug_m7_pg, pool_bug_m7_sq,
   pool_bug_m8_pg, pool_bug_m8_sq, pool_bug_m9⟩

end TinyQueryVerified.Stage30MissFuseProof
