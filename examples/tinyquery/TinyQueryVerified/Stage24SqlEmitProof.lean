import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24SqlEmitCaptured
import TinyQueryVerified.Stage24SqlEmitSpec

open LeadinTrusted
open TinyQueryVerified.Stage24SqlEmitCaptured
open TinyQueryVerified.Stage24SqlEmitSpec

namespace TinyQueryVerified.Stage24SqlEmitProof

/-! ## Shared `Int64`, Slice, and ASCII Lemmas -/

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
    sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]

private theorem sliceSub_ok_toInt {α : Type} (s : Array α) (lo hi : Int64)
    (loN hiN : Nat)
    (hlo : lo.toInt = (loN : Int)) (hhi : hi.toInt = (hiN : Int))
    (hle : loN ≤ hiN) (hsz : hiN ≤ s.size) :
    sliceSub s lo hi = Result.ok (s.extract loN hiN) := by
  unfold sliceSub
  rw [hlo, hhi]
  have h1 : ¬ ((loN : Int) < 0) := by omega
  have h2 : ¬ ((loN : Int) > (hiN : Int)) := by omega
  have h3 : ¬ (hiN > s.size) := by omega
  simp only [h1, h2, Int.toNat_natCast, h3, ↓reduceIte]

private theorem sliceGet_of_toInt {α : Type} {s : Array α} {idx : Int64} {idxN : Nat}
    (hidx : idx.toInt = (idxN : Int)) (hlt : idxN < s.size) :
    sliceGet s idx = Result.ok (s[idxN]'hlt) := by
  unfold sliceGet
  have hnn : ¬ (idx.toInt < 0) := by omega
  have hnat : idx.toInt.toNat = idxN := by omega
  simp only [hnn, ↓reduceDIte, hnat, hlt]

private theorem int64_gt_iff (a b : Int64) : (a > b) ↔ b.toInt < a.toInt :=
  Int64.lt_iff_toInt_lt

private theorem int64_ge_iff (a b : Int64) : (a ≥ b) ↔ b.toInt ≤ a.toInt :=
  Int64.le_iff_toInt_le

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

private theorem isAscii_extract {s : OdinString} (h : isAsciiStr s) (lo hi : Nat) :
    isAsciiStr (s.extract lo hi) := by
  intro j hj
  rw [Array.getElem_extract]
  exact h (lo + j) (by simp only [Array.size_extract] at hj; omega)

private theorem isAscii_of_toList_all (s : OdinString)
    (h : s.toList.all (fun b => b < (128 : U8)) = true) :
    isAsciiStr s := by
  intro j hj
  exact of_decide_eq_true ((List.all_eq_true.mp h) (s[j]'hj) (Array.getElem_mem_toList hj))

private theorem isAscii_trimRightSpace {s : OdinString} (h : isAsciiStr s) :
    isAsciiStr (odinStringTrimRightSpace s) :=
  isAscii_extract h 0 _

private theorem isAscii_trimSpace {s : OdinString} (h : isAsciiStr s) :
    isAsciiStr (odinStringTrimSpace s) :=
  isAscii_extract h _ _

private theorem trimRightSpace_size_le (s : OdinString) :
    (odinStringTrimRightSpace s).size ≤ s.size := by
  unfold odinStringTrimRightSpace
  simp only [Array.size_extract]
  omega

private theorem trimSpace_size_le (s : OdinString) :
    (odinStringTrimSpace s).size ≤ s.size := by
  unfold odinStringTrimSpace
  simp only [Array.size_extract]
  omega

private theorem odinStringToUpper_ascii {s : OdinString} (hs : isAsciiStr s) :
    odinStringToUpper s = Result.ok (asciiToUpperStr s) := by
  unfold odinStringToUpper asciiToUpperStr
  rw [any_ge128_false_of_ascii hs]
  rfl

private theorem odinStringEqualFold_ascii {u v : OdinString}
    (hu : isAsciiStr u) (hv : isAsciiStr v) :
    odinStringEqualFold u v = Result.ok (asciiEqualFoldSpec u v) := by
  unfold odinStringEqualFold asciiEqualFoldSpec
  rw [any_ge128_false_of_ascii hu, any_ge128_false_of_ascii hv]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hsz : u.size = v.size
  · have h1 : (u.size != v.size) = false := by simp [bne, hsz]
    have h2 : (u.size == v.size) = true := beq_iff_eq.mpr hsz
    simp [h1, h2]
  · have h1 : (u.size != v.size) = true := by simp [bne, beq_false_of_ne hsz]
    have h2 : (u.size == v.size) = false := beq_false_of_ne hsz
    simp [h1, h2]

private theorem odinStringConcatenate_three (a b c : OdinString)
    (hmax : ((a.size + b.size + c.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b, c] = Result.ok (a ++ b ++ c) := by
  unfold odinStringConcatenate odinStringJoin
  have hsz : (#[a, b, c] : OdinSlice OdinString).size = 3 := rfl
  have h1 : (decide (((#[a, b, c] : OdinSlice OdinString).size : Int) > i64MaxInt) ||
      decide (((#[] : OdinString).size : Int) > i64MaxInt)) = false := by
    rw [hsz]; decide
  have h2 : (#[a, b, c] : OdinSlice OdinString).size ≠ 0 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, ↓reduceDIte]
  have hloop : odinStringJoinLoop #[a, b, c] #[] 1 ((#[a, b, c] : OdinSlice OdinString)[0]'(by omega)) =
      a ++ b ++ c := by
    have h0 : ((#[a, b, c] : OdinSlice OdinString)[0]'(by omega)) = a := rfl
    rw [h0]
    rw [odinStringJoinLoop]
    have hlt1 : (1 : Nat) < (#[a, b, c] : OdinSlice OdinString).size := by omega
    simp only [hlt1, ↓reduceDIte, Array.append_empty]
    have hg1 : ((#[a, b, c] : OdinSlice OdinString)[1]'hlt1) = b := rfl
    rw [hg1, odinStringJoinLoop]
    have hlt2 : (2 : Nat) < (#[a, b, c] : OdinSlice OdinString).size := by omega
    simp only [hlt2, ↓reduceDIte, Array.append_empty]
    have hg2 : ((#[a, b, c] : OdinSlice OdinString)[2]'hlt2) = c := rfl
    rw [hg2, odinStringJoinLoop]
    have hlt3 : ¬ ((3 : Nat) < (#[a, b, c] : OdinSlice OdinString).size) := by omega
    simp only [hlt3, ↓reduceDIte]
  rw [hloop]
  have hres : ¬ (((a ++ b ++ c).size : Int) > i64MaxInt) := by
    simp only [Array.size_append]; omega
  simp only [hres, ↓reduceIte]

private theorem odinStringConcatenate_five (a b c d e : OdinString)
    (hmax : ((a.size + b.size + c.size + d.size + e.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b, c, d, e] = Result.ok (a ++ b ++ c ++ d ++ e) := by
  unfold odinStringConcatenate odinStringJoin
  have hsz : (#[a, b, c, d, e] : OdinSlice OdinString).size = 5 := rfl
  have h1 : (decide (((#[a, b, c, d, e] : OdinSlice OdinString).size : Int) > i64MaxInt) ||
      decide (((#[] : OdinString).size : Int) > i64MaxInt)) = false := by
    rw [hsz]; decide
  have h2 : (#[a, b, c, d, e] : OdinSlice OdinString).size ≠ 0 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, ↓reduceDIte]
  have hloop : odinStringJoinLoop #[a, b, c, d, e] #[] 1 ((#[a, b, c, d, e] : OdinSlice OdinString)[0]'(by omega)) =
      a ++ b ++ c ++ d ++ e := by
    have h0 : ((#[a, b, c, d, e] : OdinSlice OdinString)[0]'(by omega)) = a := rfl
    rw [h0, odinStringJoinLoop]
    have hlt1 : (1 : Nat) < (#[a, b, c, d, e] : OdinSlice OdinString).size := by omega
    simp only [hlt1, ↓reduceDIte, Array.append_empty]
    have hg1 : ((#[a, b, c, d, e] : OdinSlice OdinString)[1]'hlt1) = b := rfl
    rw [hg1, odinStringJoinLoop]
    have hlt2 : (2 : Nat) < (#[a, b, c, d, e] : OdinSlice OdinString).size := by omega
    simp only [hlt2, ↓reduceDIte, Array.append_empty]
    have hg2 : ((#[a, b, c, d, e] : OdinSlice OdinString)[2]'hlt2) = c := rfl
    rw [hg2, odinStringJoinLoop]
    have hlt3 : (3 : Nat) < (#[a, b, c, d, e] : OdinSlice OdinString).size := by omega
    simp only [hlt3, ↓reduceDIte, Array.append_empty]
    have hg3 : ((#[a, b, c, d, e] : OdinSlice OdinString)[3]'hlt3) = d := rfl
    rw [hg3, odinStringJoinLoop]
    have hlt4 : (4 : Nat) < (#[a, b, c, d, e] : OdinSlice OdinString).size := by omega
    simp only [hlt4, ↓reduceDIte, Array.append_empty]
    have hg4 : ((#[a, b, c, d, e] : OdinSlice OdinString)[4]'hlt4) = e := rfl
    rw [hg4, odinStringJoinLoop]
    have hlt5 : ¬ ((5 : Nat) < (#[a, b, c, d, e] : OdinSlice OdinString).size) := by omega
    simp only [hlt5, ↓reduceDIte]
  rw [hloop]
  have hres : ¬ (((a ++ b ++ c ++ d ++ e).size : Int) > i64MaxInt) := by
    simp only [Array.size_append]; omega
  simp only [hres, ↓reduceIte]

/-! ## 1. `set_op_text`, `set_precedence`, and `join_word` -/

theorem set_op_text_and_precedence_exact :
    (∀ op, set_op_text op = Result.ok (setOpTextSpec op)) ∧
    (∀ a b, setOpTextSpec a = setOpTextSpec b → a = b) ∧
    (∀ op, (setOpTextSpec op).size > 0 ∧ isAsciiStr (setOpTextSpec op)) ∧
    (∀ op, set_precedence op = Result.ok (setPrecedenceSpec op)) ∧
    (∀ op1 op2,
      (op1 = .INTERSECT ∨ op1 = .INTERSECT_ALL) →
      (op2 = .UNION ∨ op2 = .UNION_ALL ∨ op2 = .EXCEPT ∨ op2 = .EXCEPT_ALL) →
      setPrecedenceSpec op1 > setPrecedenceSpec op2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro op; cases op <;> rfl
  · intro a b hab; cases a <;> cases b <;> first | rfl | exact absurd hab (by decide)
  · intro op
    cases op <;> exact ⟨by decide, isAscii_of_toList_all _ (by decide)⟩
  · intro op; cases op <;> rfl
  · intro op1 op2 h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> decide

theorem join_word_exact_and_injective :
    (∀ k, join_word k = Result.ok (joinWordSpec k)) ∧
    (∀ a b, joinWordSpec a = joinWordSpec b → a = b) ∧
    (∀ k, (joinWordSpec k).extract ((joinWordSpec k).size - 5) (joinWordSpec k).size = sSpaceJoin) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; cases k <;> rfl
  · intro a b hab; cases a <;> cases b <;> first | rfl | exact absurd hab (by decide)
  · intro k; cases k <;> decide

/-! ## 2. `write_ident_list` Exactness, Framing & Nil UB -/

private theorem dialect_is_reserved_exact (s : OdinString) (hs : isAsciiStr s) :
    dialect_is_reserved s = Result.ok (isReservedSpec s) := by
  unfold dialect_is_reserved isReservedSpec
  rw [odinStringToUpper_ascii hs]
  simp only [result_bind_ok, result_pure]
  unfold odinSliceBinarySearchString
  have hsz : ¬ ((dialect_RESERVED_WORDS.size : Int) > i64MaxInt) := by decide
  simp only [hsz, ↓reduceIte, result_bind_ok, result_pure]

private theorem dialect_is_safe_ident_loop_exact (s : OdinString)
    (hsz : (s.size : Int) ≤ i64MaxInt) (c0 : U8) :
    ∀ (rem i : Nat) (hbound : i + rem = s.size),
      rangeLoopNat (i : Int) rem c0
        (fun (idx : I64) (__bst_5 : U8) => do
          let mut c0 : U8 := __bst_5
          let __init_6 : U8 := (← sliceGet s idx)
          let mut c : U8 := __init_6
          if !((((((c >= (97 : U8)) && (c <= (122 : U8))) || ((c >= (65 : U8)) && (c <= (90 : U8)))) ||
                 ((c >= (48 : U8)) && (c <= (57 : U8)))) || (c == (95 : U8)))) then do
            return LoopStep.ret false
          return LoopStep.cont c0) =
      Result.ok (if isSafeIdentAux s i rem then LoopOut.done c0 else LoopOut.ret false) := by
  intro rem
  induction rem with
  | zero =>
    intro i _
    simp [rangeLoopNat, isSafeIdentAux]
  | succ rem ih =>
    intro i hbound
    have hilt : i < s.size := by omega
    have hidx_toInt : (Int64.ofInt (i : Int)).toInt = (i : Int) := int64_toInt_ofInt_nat (by omega)
    have hget : sliceGet s (Int64.ofInt (i : Int)) = Result.ok (s[i]'hilt) := by
      unfold sliceGet
      rw [hidx_toInt]
      have hneg : ¬ ((i : Int) < 0) := by omega
      have htoNat : (i : Int).toNat = i := Int.toNat_natCast i
      simp only [hneg, ↓reduceIte, htoNat, hilt, ↓reduceDIte]
    unfold rangeLoopNat
    dsimp only
    rw [hget, result_bind_ok]
    unfold isSafeIdentAux
    simp only [hilt, ↓reduceDIte]
    cases hc : isIdentContByte (s[i]'hilt)
    · have hcond : (((((s[i]'hilt >= (97 : U8)) && (s[i]'hilt <= (122 : U8))) ||
          ((s[i]'hilt >= (65 : U8)) && (s[i]'hilt <= (90 : U8)))) ||
          ((s[i]'hilt >= (48 : U8)) && (s[i]'hilt <= (57 : U8)))) || (s[i]'hilt == (95 : U8))) = false := by
        simpa [isIdentContByte] using hc
      simp only [hcond, Bool.not_false, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
    · have hcond : (((((s[i]'hilt >= (97 : U8)) && (s[i]'hilt <= (122 : U8))) ||
          ((s[i]'hilt >= (65 : U8)) && (s[i]'hilt <= (90 : U8)))) ||
          ((s[i]'hilt >= (48 : U8)) && (s[i]'hilt <= (57 : U8)))) || (s[i]'hilt == (95 : U8))) = true := by
        simpa [isIdentContByte] using hc
      simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
      have hnext := ih (i + 1) (by omega)
      have hcast : ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by omega
      rw [hcast]
      exact hnext

private theorem dialect_is_safe_ident_exact (s : OdinString) (hsz : (s.size : Int) ≤ i64MaxInt) :
    dialect_is_safe_ident s = Result.ok (isSafeIdentSpec s) := by
  unfold dialect_is_safe_ident isSafeIdentSpec
  have hlen : sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
    unfold sliceLen
    have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte]
  rw [hlen, result_bind_ok]
  have hlen_toInt : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat (by omega)
  by_cases h0 : s.size = 0
  · have heq0 : (Int64.ofInt (s.size : Int) == (0 : I64)) = true := by rw [h0]; rfl
    have hlt0 : ¬ (0 < s.size) := by omega
    simp only [heq0, ↓reduceIte, result_pure, hlt0, ↓reduceDIte]
  · have hpos : 0 < s.size := by omega
    have hne0 : (Int64.ofInt (s.size : Int) == (0 : I64)) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have := congrArg Int64.toInt heq
      rw [hlen_toInt] at this
      have hz : (0 : I64).toInt = 0 := rfl
      omega
    have hget0 : sliceGet s (0 : I64) = Result.ok (s[0]'hpos) := by
      unfold sliceGet
      have hz : (0 : I64).toInt = 0 := rfl
      have hnotlt : ¬ ((0 : Int) < 0) := by omega
      simp only [hz, hnotlt, ↓reduceDIte, Int.toNat_zero, hpos]
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hget0, result_bind_ok, hpos, ↓reduceDIte]
    cases hc0 : isIdentStartByte (s[0]'hpos)
    · have hcond : ((((s[0]'hpos >= (97 : U8)) && (s[0]'hpos <= (122 : U8))) ||
          ((s[0]'hpos >= (65 : U8)) && (s[0]'hpos <= (90 : U8)))) || (s[0]'hpos == (95 : U8))) = false := by
        simpa [isIdentStartByte] using hc0
      simp only [hcond, Bool.not_false, Bool.false_eq_true, ↓reduceIte, result_pure]
    · have hcond : ((((s[0]'hpos >= (97 : U8)) && (s[0]'hpos <= (122 : U8))) ||
          ((s[0]'hpos >= (65 : U8)) && (s[0]'hpos <= (90 : U8)))) || (s[0]'hpos == (95 : U8))) = true := by
        simpa [isIdentStartByte] using hc0
      simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlen, result_bind_ok]
      unfold rangeLoop
      have h1 : (1 : I64).toInt = 1 := rfl
      rw [h1, hlen_toInt]
      by_cases h1lt : (1 : Int) < (s.size : Int)
      · have hsub : ((s.size : Int) - 1).toNat = s.size - 1 := by omega
        simp only [h1lt, ↓reduceIte, hsub]
        have hloop := dialect_is_safe_ident_loop_exact s hsz (s[0]'hpos) (s.size - 1) 1 (by omega)
        have h1c : (1 : Int) = ((1 : Nat) : Int) := rfl
        rw [h1c, hloop, result_bind_ok]
        cases isSafeIdentAux s 1 (s.size - 1) <;> simp [result_pure]
      · have hs1 : s.size - 1 = 0 := by omega
        simp only [h1lt, ↓reduceIte, result_bind_ok, hs1, isSafeIdentAux, result_pure]

private theorem dialect_quote_ident_always_loop_exact (s : OdinString) (d : dialect_Dialect)
    (hsz : (s.size : Int) ≤ i64MaxInt) :
    ∀ (rem i : Nat) (hbound : i + rem = s.size) (acc : OdinString),
      @rangeLoopNat (OdinString × OdinString) OdinString (i : Int) rem (acc, quoteCharSpec d)
        (fun (idx : I64) (__bst_12 : OdinString × OdinString) => do
          let mut b : OdinString := __bst_12.1
          let mut ch : OdinString := __bst_12.2
          let __init_13 : U8 := (← sliceGet s idx)
          let mut c : U8 := __init_13
          if (c == (← sliceGet ch (0 : I64))) then do
            b := b ++ ch
          b := b.push c
          return LoopStep.cont (b, ch)) =
      Result.ok (LoopOut.done
        (quoteIdentAlwaysAux s (quoteCharSpec d) (if d == .MYSQL then (96 : U8) else (34 : U8)) i acc rem,
         quoteCharSpec d)) := by
  have hget_ch : sliceGet (quoteCharSpec d) (0 : I64) =
      Result.ok (if d == .MYSQL then (96 : U8) else (34 : U8)) := by
    cases d <;> decide
  intro rem
  induction rem with
  | zero =>
    intro i _ acc
    simp [rangeLoopNat, quoteIdentAlwaysAux]
  | succ rem ih =>
    intro i hbound acc
    have hilt : i < s.size := by omega
    have hidx_toInt : (Int64.ofInt (i : Int)).toInt = (i : Int) := int64_toInt_ofInt_nat (by omega)
    have hget : sliceGet s (Int64.ofInt (i : Int)) = Result.ok (s[i]'hilt) := by
      unfold sliceGet
      rw [hidx_toInt]
      have hneg : ¬ ((i : Int) < 0) := by omega
      have htoNat : (i : Int).toNat = i := Int.toNat_natCast i
      simp only [hneg, htoNat, hilt, ↓reduceDIte]
    unfold rangeLoopNat
    dsimp only
    rw [hget, result_bind_ok, hget_ch, result_bind_ok]
    unfold quoteIdentAlwaysAux
    simp only [hilt, ↓reduceDIte]
    have hcast : ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by omega
    by_cases hq : s[i]'hilt == (if d == .MYSQL then (96 : U8) else (34 : U8))
    · simp only [hq, ↓reduceIte, result_pure, result_bind_ok]
      rw [hcast]
      exact ih (i + 1) (by omega) ((acc ++ quoteCharSpec d).push (s[i]'hilt))
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
      rw [hcast]
      exact ih (i + 1) (by omega) (acc.push (s[i]'hilt))

private theorem dialect_quote_ident_always_exact (s : OdinString) (d : dialect_Dialect)
    (hsz : (s.size : Int) ≤ i64MaxInt) :
    dialect_quote_ident_always s d = Result.ok (quoteIdentAlwaysSpec s d) := by
  unfold dialect_quote_ident_always quoteIdentAlwaysSpec
  have hch : dialect_quote_char d = Result.ok (quoteCharSpec d) := by
    unfold dialect_quote_char quoteCharSpec; rfl
  have hlen : sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
    unfold sliceLen
    have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte]
  have hlen_toInt : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat (by omega)
  simp only [hch, result_bind_ok, Array.empty_append, hlen]
  unfold rangeLoop
  have hz : (0 : I64).toInt = 0 := rfl
  rw [hz, hlen_toInt]
  by_cases h0lt : (0 : Int) < (s.size : Int)
  · have hsub : ((s.size : Int) - 0).toNat = s.size := by omega
    simp only [h0lt, ↓reduceIte, hsub]
    have hloop := dialect_quote_ident_always_loop_exact s d hsz s.size 0 (by omega) (quoteCharSpec d)
    have h0c : (0 : Int) = ((0 : Nat) : Int) := rfl
    rw [h0c, hloop, result_bind_ok]
    rfl
  · have hs0 : s.size = 0 := by omega
    simp only [h0lt, ↓reduceIte, result_bind_ok]
    simp only [hs0, quoteIdentAlwaysAux]
    rfl

private theorem dialect_quote_ident_exact (s : OdinString) (d : dialect_Dialect)
    (hs : isAsciiStr s) (hmax : ((s.size + 2 : Nat) : Int) ≤ i64MaxInt) :
    quote_ident s d = Result.ok (quoteIdentSpec s d) := by
  unfold quote_ident dialect_quote_ident quoteIdentSpec
  have hsz : (s.size : Int) ≤ i64MaxInt := by omega
  rw [dialect_is_safe_ident_exact s hsz]
  simp only [result_bind_ok]
  cases hsafe : isSafeIdentSpec s
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, result_pure, result_bind_ok]
    exact dialect_quote_ident_always_exact s d hsz
  · simp only [↓reduceIte, Bool.true_and]
    rw [dialect_is_reserved_exact s hs]
    simp only [result_bind_ok, result_pure]
    cases hres : isReservedSpec s
    · simp [result_pure]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact dialect_quote_ident_always_exact s d hsz

private theorem write_ident_list_loop_exact
    (cols : OdinSlice OdinString) (dial : dialect_Dialect)
    (hascii : ∀ j (hj : j < cols.size), isAsciiStr (cols[j]'hj))
    (hlen : ∀ j (hj : j < cols.size), ((cols[j]'hj).size + 2 : Int) ≤ i64MaxInt)
    (hcsz : (cols.size : Int) ≤ i64MaxInt) :
    ∀ (k : Nat) (hk : k ≤ cols.size) (acc : OdinString),
      @sliceLoopAux OdinString (Option OdinString) (Option OdinString) cols k (Option.some acc)
        (fun (c : OdinString) (i : I64) (__bst_3 : Option OdinString) => do
          let mut b : Option OdinString := __bst_3
          if (i > (0 : I64)) then do
            let __sb_4 : OdinString := (← derefMut b)
            b := some (__sb_4 ++ (#[(44 : U8), (32 : U8)] : OdinString))
          let __sb_8 : OdinString := (← derefMut b)
          b := some (__sb_8 ++ (← quote_ident c dial))
          return LoopStep.cont b) =
      Result.ok (LoopOut.done (Option.some (
        if k = 0 then
          acc ++ identListSpec (cols.toList.drop k) dial
        else
          (cols.toList.drop k).foldl (fun a x => a ++ sCommaSpace ++ quoteIdentSpec x dial) acc))) := by
  intro k hk
  induction hrem : cols.size - k generalizing k with
  | zero =>
    intro acc
    have hkeq : k = cols.size := by omega
    subst hkeq
    rw [sliceLoopAux]
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    have hdrop : cols.toList.drop cols.size = [] := by
      rw [List.drop_eq_nil_iff, Array.length_toList]
      exact Nat.le_refl _
    rw [hdrop]
    split <;> simp [identListSpec]
  | succ rem ih =>
    intro acc
    have hklt : k < cols.size := by omega
    rw [sliceLoopAux]
    simp only [hklt, ↓reduceDIte]
    have hdrop : cols.toList.drop k = cols[k] :: cols.toList.drop (k + 1) := by
      rw [← Array.getElem_toList hklt]
      exact List.drop_eq_getElem_cons (by simpa [Array.length_toList] using hklt)
    have hqi : quote_ident cols[k] dial = Result.ok (quoteIdentSpec cols[k] dial) :=
      dialect_quote_ident_exact cols[k] dial (hascii k hklt) (by have := hlen k hklt; omega)
    have hidx : (Int64.ofInt (k : Int)).toInt = (k : Int) := int64_toInt_ofInt_nat (by omega)
    by_cases hk0 : k = 0
    · have hgt0 : ¬ ((Int64.ofInt (k : Int)) > (0 : I64)) := by
        subst hk0; decide
      have hbody : (do
          let mut b : Option OdinString := Option.some acc
          if (Int64.ofInt (k : Int) > (0 : I64)) then do
            let __sb_4 : OdinString := (← derefMut b)
            b := some (__sb_4 ++ (#[(44 : U8), (32 : U8)] : OdinString))
          let __sb_8 : OdinString := (← derefMut b)
          b := some (__sb_8 ++ (← quote_ident cols[k] dial))
          return (LoopStep.cont b : LoopStep (Option OdinString) (Option OdinString))) =
        Result.ok (LoopStep.cont (Option.some (acc ++ quoteIdentSpec cols[k] dial))) := by
        simp only [hgt0, ↓reduceIte, derefMut, result_bind_ok, result_pure, hqi]
      rw [hbody, result_bind_ok]
      dsimp only
      have hnext := ih (k + 1) (by omega) (by omega) (acc ++ quoteIdentSpec cols[k] dial)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hnext
      rw [hnext, hdrop]
      simp only [hk0, ↓reduceIte, identListSpec]
      have hfold_assoc : ∀ (xs : List OdinString) (p q : OdinString),
          xs.foldl (fun a x => a ++ sCommaSpace ++ quoteIdentSpec x dial) (p ++ q) =
          p ++ xs.foldl (fun a x => a ++ sCommaSpace ++ quoteIdentSpec x dial) q := by
        intro xs
        induction xs with
        | nil => intro p q; rfl
        | cons y ys ihy =>
          intro p q
          simp only [List.foldl_cons]
          have ha : (p ++ q) ++ sCommaSpace ++ quoteIdentSpec y dial = p ++ (q ++ sCommaSpace ++ quoteIdentSpec y dial) := by
            simp only [Array.append_assoc]
          rw [ha]
          exact ihy p (q ++ sCommaSpace ++ quoteIdentSpec y dial)
      rw [hfold_assoc]
    · have hgt0 : (Int64.ofInt (k : Int)) > (0 : I64) := by
        rw [int64_gt_iff, hidx]
        have hz : (0 : I64).toInt = 0 := rfl
        omega
      have hbody : (do
          let mut b : Option OdinString := Option.some acc
          if (Int64.ofInt (k : Int) > (0 : I64)) then do
            let __sb_4 : OdinString := (← derefMut b)
            b := some (__sb_4 ++ (#[(44 : U8), (32 : U8)] : OdinString))
          let __sb_8 : OdinString := (← derefMut b)
          b := some (__sb_8 ++ (← quote_ident cols[k] dial))
          return (LoopStep.cont b : LoopStep (Option OdinString) (Option OdinString))) =
        Result.ok (LoopStep.cont (Option.some (acc ++ sCommaSpace ++ quoteIdentSpec cols[k] dial))) := by
        simp only [hgt0, ↓reduceIte, derefMut, result_bind_ok, result_pure, hqi, sCommaSpace]
      rw [hbody, result_bind_ok]
      dsimp only
      have hnext := ih (k + 1) (by omega) (by omega) (acc ++ sCommaSpace ++ quoteIdentSpec cols[k] dial)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hnext
      rw [hnext, hdrop]
      simp only [hk0, ↓reduceIte, List.foldl_cons]

private theorem write_ident_list_ok_exact
    (init : OdinString) (cols : OdinSlice OdinString) (dial : dialect_Dialect)
    (hcsz : (cols.size : Int) ≤ i64MaxInt)
    (hascii : ∀ j (hj : j < cols.size), isAsciiStr (cols[j]'hj))
    (hlen : ∀ j (hj : j < cols.size), ((cols[j]'hj).size + 2 : Int) ≤ i64MaxInt) :
    write_ident_list (some init) cols dial =
      Result.ok (some (init ++ identListSpec cols.toList dial)) := by
  unfold write_ident_list sliceLoop
  have hgt : ¬ ((cols.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]
  have hloop := write_ident_list_loop_exact cols dial hascii hlen hcsz 0 (Nat.zero_le _) init
  simp only [↓reduceIte, List.drop_zero] at hloop
  rw [hloop]
  rfl

private theorem write_ident_list_concrete_helper
    (cols : OdinSlice OdinString) (dial : dialect_Dialect)
    (hcsz : (cols.size : Int) ≤ i64MaxInt)
    (hall : cols.toList.all (fun s => s.toList.all (fun b => b < (128 : U8))) = true)
    (hlen : cols.toList.all (fun s => decide ((s.size + 2 : Int) ≤ i64MaxInt)) = true) :
    write_ident_list (some #[]) cols dial = Result.ok (some (identListSpec cols.toList dial)) := by
  rw [write_ident_list_ok_exact #[] cols dial hcsz
    (fun j hj => isAscii_of_toList_all _ ((List.all_eq_true.mp hall) (cols[j]'hj) (Array.getElem_mem_toList hj)))
    (fun j hj => of_decide_eq_true ((List.all_eq_true.mp hlen) (cols[j]'hj) (Array.getElem_mem_toList hj)))]
  simp

theorem write_ident_list_exact_and_nil_ub :
    (∀ (init : OdinString) (cols : OdinSlice OdinString) (dial : dialect_Dialect),
      (cols.size : Int) ≤ i64MaxInt →
      (∀ j (hj : j < cols.size), isAsciiStr (cols[j]'hj)) →
      (∀ j (hj : j < cols.size), ((cols[j]'hj).size + 2 : Int) ≤ i64MaxInt) →
      write_ident_list (some init) cols dial =
        Result.ok (some (init ++ identListSpec cols.toList dial))) ∧
    (∀ dial, write_ident_list none #[] dial = Result.ok none) ∧
    (∀ (cols : OdinSlice OdinString) (dial : dialect_Dialect),
      0 < cols.size →
      (cols.size : Int) ≤ i64MaxInt →
      write_ident_list none cols dial = Result.ub "nil pointer dereference") ∧
    (write_ident_list (some #[]) #[wColId, wColSelect] .SQLITE = Result.ok (some wIdentResSql)) ∧
    (write_ident_list (some #[]) #[wColId, wColSelect] .MYSQL = Result.ok (some wIdentResMy)) := by
  refine ⟨write_ident_list_ok_exact, ?_, ?_, ?_, ?_⟩
  · intro dial
    unfold write_ident_list sliceLoop
    have hgt : ¬ (((#[] : OdinSlice OdinString).size : Int) > i64MaxInt) := by decide
    simp only [hgt, ↓reduceIte]
    rw [sliceLoopAux]
    simp [result_bind_ok, result_pure]
  · intro cols dial hpos hcsz
    unfold write_ident_list sliceLoop
    have hgt : ¬ ((cols.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte]
    rw [sliceLoopAux]
    simp only [hpos, ↓reduceDIte]
    have hgt0 : ¬ ((Int64.ofInt ((0 : Nat) : Int)) > (0 : I64)) := by decide
    simp only [hgt0, ↓reduceIte]
    have hd : derefMut (none : Option OdinString) = Result.ub "nil pointer dereference" := rfl
    rw [hd, result_bind_ub, result_bind_ub, result_bind_ub]
  · rw [write_ident_list_concrete_helper _ _ (by decide) (by decide) (by decide)]
    exact congrArg (Result.ok ∘ some) (by decide +kernel)
  · rw [write_ident_list_concrete_helper _ _ (by decide) (by decide) (by decide)]
    exact congrArg (Result.ok ∘ some) (by decide +kernel)

/-! ## 3. `write_unbounded_limit` and `offset_only_clause` -/

theorem unbounded_limit_and_offset_only_exact :
    (∀ (init : OdinString) (d : dialect_Dialect),
      write_unbounded_limit (some init) d = Result.ok (some (init ++ unboundedLimitSpec d))) ∧
    (∀ (init : OdinString) (n : I64) (d : dialect_Dialect),
      offset_only_clause (some init) n d = Result.ok (some (init ++ offsetOnlyClauseSpec n d))) ∧
    (write_unbounded_limit none .POSTGRES = Result.ok none ∧
     write_unbounded_limit none .DUCKDB = Result.ok none ∧
     write_unbounded_limit none .SQLITE = Result.ub "nil pointer dereference" ∧
     write_unbounded_limit none .MYSQL = Result.ub "nil pointer dereference" ∧
     write_unbounded_limit none .CLICKHOUSE = Result.ub "nil pointer dereference") ∧
    (∀ (n : I64) (d : dialect_Dialect),
      offset_only_clause none n d = Result.ub "nil pointer dereference") := by
  have hwl_some : ∀ (init : OdinString) (d : dialect_Dialect),
      write_unbounded_limit (some init) d = Result.ok (some (init ++ unboundedLimitSpec d)) := by
    intro init d
    cases d <;> simp [write_unbounded_limit, unboundedLimitSpec, derefMut, sLimitU64Max, sLimitNeg1, result_bind_ok, result_pure]
  have hwl_none :
      write_unbounded_limit none .POSTGRES = Result.ok none ∧
      write_unbounded_limit none .DUCKDB = Result.ok none ∧
      write_unbounded_limit none .SQLITE = Result.ub "nil pointer dereference" ∧
      write_unbounded_limit none .MYSQL = Result.ub "nil pointer dereference" ∧
      write_unbounded_limit none .CLICKHOUSE = Result.ub "nil pointer dereference" :=
    ⟨rfl, rfl, rfl, rfl, by decide⟩
  refine ⟨hwl_some, ?_, hwl_none, ?_⟩
  · intro init n d
    unfold offset_only_clause offsetOnlyClauseSpec
    change (do
      let __mupd_44 ← write_unbounded_limit (some init) d
      let __sb_45 ← derefMut __mupd_44
      let __sb_46 ← derefMut (some (__sb_45 ++ sSpaceOffsetSpace))
      pure (some (__sb_46 ++ odinFormatI64 n))) = _
    rw [hwl_some init d, result_bind_ok]
    rw [show derefMut (some (init ++ unboundedLimitSpec d)) = Result.ok (init ++ unboundedLimitSpec d) from rfl,
        result_bind_ok]
    rw [show derefMut (some (init ++ unboundedLimitSpec d ++ sSpaceOffsetSpace)) =
          Result.ok (init ++ unboundedLimitSpec d ++ sSpaceOffsetSpace) from rfl,
        result_bind_ok]
    simp only [result_pure, Array.append_assoc]
  · intro n d
    unfold offset_only_clause
    change (do
      let __mupd_44 ← write_unbounded_limit none d
      let __sb_45 ← derefMut __mupd_44
      let __sb_46 ← derefMut (some (__sb_45 ++ sSpaceOffsetSpace))
      pure (some (__sb_46 ++ odinFormatI64 n))) = _
    cases d
    · rw [hwl_none.2.2.1, result_bind_ub]
    · rw [hwl_none.2.1, result_bind_ok]
      rw [show derefMut (none : Option OdinString) = Result.ub "nil pointer dereference" from rfl,
          result_bind_ub]
    · rw [hwl_none.1, result_bind_ok]
      rw [show derefMut (none : Option OdinString) = Result.ub "nil pointer dereference" from rfl,
          result_bind_ub]
    · rw [hwl_none.2.2.2.1, result_bind_ub]
    · rw [hwl_none.2.2.2.2, result_bind_ub]

/-! ## 4. `strip_sort_qualifier` Exactness -/

private theorem trim_ci_order_exact (body tail : OdinString)
    (hba : isAsciiStr body) (hta : isAsciiStr tail)
    (hbl : (body.size : Int) ≤ i64MaxInt) (htl : (tail.size : Int) ≤ i64MaxInt) :
    split_order_parts__trim_ci body tail = Result.ok (trimCiOrderSpec body tail) := by
  unfold split_order_parts__trim_ci trimCiOrderSpec
  have hcmp : ((Int64.ofInt (body.size : Int)) > (Int64.ofInt (tail.size : Int))) ↔ body.size > tail.size := by
    rw [int64_gt_iff, int64_toInt_ofInt_nat hbl, int64_toInt_ofInt_nat htl]
    omega
  rw [sliceLen_ok body hbl, sliceLen_ok tail htl]
  simp only [result_bind_ok, result_pure]
  by_cases hgt : body.size > tail.size
  · have hgt' : (Int64.ofInt (body.size : Int)) > (Int64.ofInt (tail.size : Int)) := hcmp.mpr hgt
    simp only [hgt, hgt', ↓reduceDIte, ↓reduceIte]
    have hsub : (Int64.ofInt (body.size : Int) - Int64.ofInt (tail.size : Int)).toInt =
        ((body.size - tail.size : Nat) : Int) := int64_sub_nat (by omega) hbl
    rw [sliceSub_ok_toInt body _ _ (body.size - tail.size) body.size hsub (int64_toInt_ofInt_nat hbl) (by omega) (Nat.le_refl _)]
    simp only [result_bind_ok, result_pure]
    unfold eq_ci
    rw [odinStringEqualFold_ascii (isAscii_extract hba _ _) hta]
    simp only [result_bind_ok, result_pure]
    cases heq : asciiEqualFoldSpec (body.extract (body.size - tail.size) body.size) tail
    · simp [result_pure]
    · simp only [↓reduceIte]
      have hsub1 : ((Int64.ofInt (body.size : Int) - Int64.ofInt (tail.size : Int)) - (1 : I64)).toInt =
          ((body.size - tail.size - 1 : Nat) : Int) := by
        rw [Int64.toInt_sub, hsub]
        have h1 : (1 : I64).toInt = 1 := rfl
        rw [h1]
        unfold i64MaxInt at hbl
        rw [Int.bmod_eq_of_le (by omega) (by omega)]
        omega
      rw [sliceGet_of_toInt hsub1 (by omega)]
      simp only [result_bind_ok, result_pure]
      unfold isAsciiWsByte
      by_cases hws :
          ((body[body.size - tail.size - 1]'(by omega) == (32 : U8) ||
            body[body.size - tail.size - 1]'(by omega) == (9 : U8) ||
            body[body.size - tail.size - 1]'(by omega) == (10 : U8) ||
            body[body.size - tail.size - 1]'(by omega) == (13 : U8)) = true)
      · simp only [hws, ↓reduceIte]
        rw [sliceSub_ok_toInt body (0 : I64) _ 0 (body.size - tail.size) rfl hsub (Nat.zero_le _) (by omega)]
        simp only [result_bind_ok, result_pure]
        have hhead_sz : ((odinStringTrimSpace (odinStringTrimRightSpace (body.extract 0 (body.size - tail.size)))).size : Int) ≤ i64MaxInt := by
          have h1 := trimSpace_size_le (odinStringTrimRightSpace (body.extract 0 (body.size - tail.size)))
          have h2 := trimRightSpace_size_le (body.extract 0 (body.size - tail.size))
          simp only [Array.size_extract] at h2
          omega
        rw [sliceLen_ok _ hhead_sz]
        simp only [result_bind_ok, result_pure]
        have hpos : (Int64.ofInt ((odinStringTrimSpace (odinStringTrimRightSpace (body.extract 0 (body.size - tail.size)))).size : Int) > (0 : I64)) ↔
            (odinStringTrimSpace (odinStringTrimRightSpace (body.extract 0 (body.size - tail.size)))).size > 0 := by
          rw [int64_gt_iff, int64_toInt_ofInt_nat hhead_sz]
          have hz : (0 : I64).toInt = 0 := rfl
          omega
        by_cases hp : (odinStringTrimSpace (odinStringTrimRightSpace (body.extract 0 (body.size - tail.size)))).size > 0
        · simp [hp, hpos.mpr hp]
        · simp [hp, mt hpos.mp hp]
      · simp [hws]
  · have hgt' : ¬ ((Int64.ofInt (body.size : Int)) > (Int64.ofInt (tail.size : Int))) := mt hcmp.mp hgt
    simp [hgt, hgt', result_bind_ok, result_pure]

private theorem trimCiOrderSpec_ascii_and_size (body tail : OdinString)
    (hba : isAsciiStr body) :
    isAsciiStr (trimCiOrderSpec body tail).1 ∧ (trimCiOrderSpec body tail).1.size ≤ body.size := by
  unfold trimCiOrderSpec
  by_cases h1 : body.size > tail.size
  · simp only [h1, ↓reduceDIte]
    split
    · split
      · split
        · dsimp only
          refine ⟨isAscii_trimRightSpace (isAscii_extract hba _ _), ?_⟩
          have hr := trimRightSpace_size_le (body.extract 0 (body.size - tail.size))
          simp only [Array.size_extract] at hr
          omega
        · exact ⟨hba, Nat.le_refl _⟩
      · exact ⟨hba, Nat.le_refl _⟩
    · exact ⟨hba, Nat.le_refl _⟩
  · simp only [h1, ↓reduceDIte]
    exact ⟨hba, Nat.le_refl _⟩

private theorem split_order_parts_exact (s : OdinString)
    (hs : isAsciiStr s) (hmax : (s.size : Int) ≤ i64MaxInt) :
    split_order_parts s = Result.ok (splitOrderPartsSpec s) := by
  unfold split_order_parts splitOrderPartsSpec
  have hcol0_a : isAsciiStr (odinStringTrimRightSpace s) := isAscii_trimRightSpace hs
  have hcol0_l : ((odinStringTrimRightSpace s).size : Int) ≤ i64MaxInt := by
    have := trimRightSpace_size_le s; omega
  have hnf_a : isAsciiStr sNullsFirst := isAscii_of_toList_all _ (by decide)
  have hnl_a : isAsciiStr sNullsLast := isAscii_of_toList_all _ (by decide)
  have hd_a : isAsciiStr sDesc := isAscii_of_toList_all _ (by decide)
  have ha_a : isAsciiStr sAsc := isAscii_of_toList_all _ (by decide)
  have hnf_l : (sNullsFirst.size : Int) ≤ i64MaxInt := by decide
  have hnl_l : (sNullsLast.size : Int) ≤ i64MaxInt := by decide
  have hd_l : (sDesc.size : Int) ≤ i64MaxInt := by decide
  have ha_l : (sAsc.size : Int) ≤ i64MaxInt := by decide
  have h_nf : split_order_parts__trim_ci (odinStringTrimRightSpace s) sNullsFirst =
      Result.ok (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsFirst) :=
    trim_ci_order_exact _ _ hcol0_a hnf_a hcol0_l hnf_l
  have h_nl : split_order_parts__trim_ci (odinStringTrimRightSpace s) sNullsLast =
      Result.ok (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsLast) :=
    trim_ci_order_exact _ _ hcol0_a hnl_a hcol0_l hnl_l
  change (do
    let __tup_14 ← split_order_parts__trim_ci (odinStringTrimRightSpace s) sNullsFirst
    let col1_nu ←
      if __tup_14.2 then pure (__tup_14.1, sFirst)
      else do
        let __tup_17 ← split_order_parts__trim_ci (odinStringTrimRightSpace s) sNullsLast
        if __tup_17.2 then pure (__tup_17.1, sLast)
        else pure (odinStringTrimRightSpace s, #[])
    let __tup_20 ← split_order_parts__trim_ci col1_nu.1 sDesc
    if __tup_20.2 then pure (__tup_20.1, sDesc, col1_nu.2)
    else do
      let __tup_25 ← split_order_parts__trim_ci col1_nu.1 sAsc
      if __tup_25.2 then pure (__tup_25.1, sAsc, col1_nu.2)
      else pure (col1_nu.1, #[], col1_nu.2)) = _
  rw [h_nf]
  simp only [result_bind_ok, result_pure]
  have h1 := trimCiOrderSpec_ascii_and_size (odinStringTrimRightSpace s) sNullsFirst hcol0_a
  have h2 := trimCiOrderSpec_ascii_and_size (odinStringTrimRightSpace s) sNullsLast hcol0_a
  have htail : ∀ (c1 nu : OdinString), isAsciiStr c1 → (c1.size : Int) ≤ i64MaxInt →
      (do
        let __tup_20 ← split_order_parts__trim_ci c1 sDesc
        if __tup_20.2 then pure (__tup_20.1, sDesc, nu)
        else do
          let __tup_25 ← split_order_parts__trim_ci c1 sAsc
          if __tup_25.2 then pure (__tup_25.1, sAsc, nu)
          else pure (c1, #[], nu)) =
      Result.ok (
        let b3 := (trimCiOrderSpec c1 sDesc).1
        let ok3 := (trimCiOrderSpec c1 sDesc).2
        let col2_dir :=
          if ok3 then (b3, sDesc)
          else if (trimCiOrderSpec c1 sAsc).2 then ((trimCiOrderSpec c1 sAsc).1, sAsc)
          else (c1, #[])
        (col2_dir.1, col2_dir.2, nu)) := by
    intro c1 nu hc1a hc1l
    rw [trim_ci_order_exact c1 sDesc hc1a hd_a hc1l hd_l]
    simp only [result_bind_ok, result_pure]
    cases hd1 : (trimCiOrderSpec c1 sDesc).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [trim_ci_order_exact c1 sAsc hc1a ha_a hc1l ha_l]
      simp only [result_bind_ok, result_pure]
      cases ha1 : (trimCiOrderSpec c1 sAsc).2 <;> simp [result_pure]
    · simp [result_pure]
  cases ht1 : (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsFirst).2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h_nl]
    simp only [result_bind_ok, result_pure]
    cases ht2 : (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsLast).2
    · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
      exact htail (odinStringTrimRightSpace s) #[] hcol0_a hcol0_l
    · simp only [↓reduceIte, result_bind_ok, result_pure]
      exact htail (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsLast).1 sLast h2.1 (by omega)
  · simp only [↓reduceIte, result_bind_ok, result_pure]
    exact htail (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsFirst).1 sFirst h1.1 (by omega)

private theorem splitOrderPartsSpec_bounds (s : OdinString) :
    let r := splitOrderPartsSpec s
    r.1.size ≤ s.size ∧ r.2.1.size ≤ 4 ∧ r.2.2.size ≤ 5 := by
  unfold splitOrderPartsSpec
  have h0 : (odinStringTrimRightSpace s).size ≤ s.size := trimRightSpace_size_le s
  have h1 : ∀ (x y : OdinString), (trimCiOrderSpec x y).1.size ≤ x.size := by
    intro x y
    unfold trimCiOrderSpec
    by_cases hlt : x.size > y.size
    · simp only [hlt, ↓reduceDIte]
      split
      · split
        · split
          · dsimp only
            have hr := trimRightSpace_size_le (x.extract 0 (x.size - y.size))
            simp only [Array.size_extract] at hr; omega
          · exact Nat.le_refl _
        · exact Nat.le_refl _
      · exact Nat.le_refl _
    · simp only [hlt, ↓reduceDIte]; exact Nat.le_refl _
  have hb1 := h1 (odinStringTrimRightSpace s) sNullsFirst
  have hb2 := h1 (odinStringTrimRightSpace s) sNullsLast
  have hsd : sDesc.size ≤ 4 := by decide
  have hsa : sAsc.size ≤ 4 := by decide
  have hsf : sFirst.size ≤ 5 := by decide
  have hsl : sLast.size ≤ 5 := by decide
  have hse4 : (#[] : OdinString).size ≤ 4 := by decide
  have hse5 : (#[] : OdinString).size ≤ 5 := by decide
  dsimp only
  cases hok1 : (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsFirst).2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hok2 : (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsLast).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hd := h1 (odinStringTrimRightSpace s) sDesc
      have ha := h1 (odinStringTrimRightSpace s) sAsc
      cases hok3 : (trimCiOrderSpec (odinStringTrimRightSpace s) sDesc).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hok4 : (trimCiOrderSpec (odinStringTrimRightSpace s) sAsc).2
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨h0, hse4, hse5⟩
        · simp only [↓reduceIte]; exact ⟨by omega, hsa, hse5⟩
      · simp only [↓reduceIte]; exact ⟨by omega, hsd, hse5⟩
    · simp only [↓reduceIte]
      have hd := h1 (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsLast).1 sDesc
      have ha := h1 (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsLast).1 sAsc
      cases hok3 : (trimCiOrderSpec (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsLast).1 sDesc).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hok4 : (trimCiOrderSpec (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsLast).1 sAsc).2
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, hse4, hsl⟩
        · simp only [↓reduceIte]; exact ⟨by omega, hsa, hsl⟩
      · simp only [↓reduceIte]; exact ⟨by omega, hsd, hsl⟩
  · simp only [↓reduceIte]
    have hd := h1 (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsFirst).1 sDesc
    have ha := h1 (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsFirst).1 sAsc
    cases hok3 : (trimCiOrderSpec (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsFirst).1 sDesc).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hok4 : (trimCiOrderSpec (trimCiOrderSpec (odinStringTrimRightSpace s) sNullsFirst).1 sAsc).2
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, hse4, hsf⟩
      · simp only [↓reduceIte]; exact ⟨by omega, hsa, hsf⟩
    · simp only [↓reduceIte]; exact ⟨by omega, hsd, hsf⟩

private theorem lastIndexByteAux_bounds (s : Array U8) (c : U8) (n : Nat)
    (hn : n ≤ s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    let r := odinStringLastIndexByteAux s c n
    r = (-1 : I64) ∨ (∃ k : Nat, k < n ∧ r = Int64.ofNat k) := by
  induction n with
  | zero => left; rfl
  | succ m ih =>
    unfold odinStringLastIndexByteAux
    have hm : m < s.size := by omega
    simp only [hm, ↓reduceDIte]
    split
    · right; exact ⟨m, Nat.lt_succ_self m, rfl⟩
    · rcases ih (by omega) with h | ⟨k, hk, heq⟩
      · left; exact h
      · right; exact ⟨k, by omega, heq⟩

private theorem uop_last_segment_exact (name : OdinString)
    (hmax : (name.size : Int) ≤ i64MaxInt) :
    uop_last_segment name = Result.ok (lastSegmentSpec name) := by
  unfold uop_last_segment lastSegmentSpec odinStringLastIndexByte
  have hgt : ¬ ((name.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte, result_bind_ok, result_pure]
  rcases lastIndexByteAux_bounds name (46 : U8) name.size (Nat.le_refl _) hmax with hneg | ⟨k, hk, heq⟩
  · rw [hneg]
    have hnge : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
    simp [hnge, result_pure]
  · rw [heq]
    have hti : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat (by omega)
    have hge : (Int64.ofNat k) ≥ (0 : I64) := by
      show (0 : I64) ≤ Int64.ofNat k
      rw [Int64.le_iff_toInt_le, hti]
      have hz : (0 : I64).toInt = 0 := rfl
      omega
    simp only [hge, ↓reduceIte]
    rw [sliceLen_ok name hmax]
    simp only [result_bind_ok, result_pure]
    have hplus : (Int64.ofNat k + (1 : I64)).toInt = ((k + 1 : Nat) : Int) := by
      rw [Int64.toInt_add, hti]
      have h1 : (1 : I64).toInt = 1 := rfl
      rw [h1]
      unfold i64MaxInt at hmax
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
      omega
    rw [sliceSub_ok_toInt name _ _ (k + 1) name.size hplus (int64_toInt_ofInt_nat hmax) (by omega) (Nat.le_refl _)]
    have hnat : (Int64.ofNat k).toInt.toNat = k := by omega
    rw [hnat]

private theorem lastSegmentSpec_size_le (name : OdinString) :
    (lastSegmentSpec name).size ≤ name.size := by
  unfold lastSegmentSpec
  dsimp only
  split
  · simp only [Array.size_extract]; omega
  · exact Nat.le_refl _

private theorem strip_sort_qualifier_ok_exact (spec : OdinString)
    (hs : isAsciiStr spec) (hmax : ((spec.size + 20 : Nat) : Int) ≤ i64MaxInt) :
    strip_sort_qualifier spec = Result.ok (stripSortQualifierSpec spec) := by
  unfold strip_sort_qualifier stripSortQualifierSpec
  rw [split_order_parts_exact spec hs (by omega)]
  have hb := splitOrderPartsSpec_bounds spec
  cases hsp : splitOrderPartsSpec spec with
  | mk col rest =>
    cases rest with
    | mk dir nulls =>
      simp only [hsp] at hb
      obtain ⟨hcol, hdir, hnulls⟩ := hb
      simp only [result_bind_ok, result_pure]
      rw [uop_last_segment_exact col (by omega)]
      simp only [result_bind_ok, result_pure]
      have hbare : (lastSegmentSpec col).size ≤ col.size := lastSegmentSpec_size_le col
      by_cases hd : dir != #[]
      · by_cases hn : nulls != #[]
        · simp only [hd, hn, Bool.and_self, ↓reduceIte]
          unfold tcat
          exact odinStringConcatenate_five _ _ _ _ _ (by
            have h1 : sSpace.size = 1 := rfl
            have h2 : sSpaceNullsSpace.size = 7 := rfl
            change (((lastSegmentSpec col).size + sSpace.size + dir.size + sSpaceNullsSpace.size + nulls.size : Nat) : Int) ≤ i64MaxInt
            omega)
        · simp only [hd, hn, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          unfold tcat
          exact odinStringConcatenate_three _ _ _ (by
            have h1 : sSpace.size = 1 := rfl
            change (((lastSegmentSpec col).size + sSpace.size + dir.size : Nat) : Int) ≤ i64MaxInt
            omega)
      · by_cases hn : nulls != #[]
        · simp only [hd, hn, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          unfold tcat
          exact odinStringConcatenate_three _ _ _ (by
            have h2 : sSpaceNullsSpace.size = 7 := rfl
            change (((lastSegmentSpec col).size + sSpaceNullsSpace.size + nulls.size : Nat) : Int) ≤ i64MaxInt
            omega)
        · simp only [hd, hn, Bool.and_false, Bool.false_eq_true, ↓reduceIte, result_pure]

theorem strip_sort_qualifier_exact :
    (∀ (spec : OdinString),
      isAsciiStr spec →
      ((spec.size + 20 : Nat) : Int) ≤ i64MaxInt →
      strip_sort_qualifier spec = Result.ok (stripSortQualifierSpec spec)) ∧
    (strip_sort_qualifier wSortQual = Result.ok wSortStripped) := by
  refine ⟨strip_sort_qualifier_ok_exact, ?_⟩
  rw [strip_sort_qualifier_ok_exact wSortQual (isAscii_of_toList_all _ (by decide)) (by decide)]
  exact congrArg Result.ok (by decide +kernel)

/-! ## 5. `cols_only_star_aggs` Exactness -/

private theorem odinStringIndexAux_bounds (s sub : Array U8) (i rem : Nat)
    (hsub : sub.size > 0) (hmax : (s.size : Int) ≤ i64MaxInt) :
    let r := odinStringIndexAux s sub i rem
    r = (-1 : I64) ∨ (∃ k : Nat, k + sub.size ≤ s.size ∧ r = Int64.ofNat k) := by
  induction rem generalizing i with
  | zero => left; rfl
  | succ m ih =>
    unfold odinStringIndexAux
    split
    · split
      · right; exact ⟨i, by omega, rfl⟩
      · exact ih (i + 1)
    · left; rfl

private theorem uop_split_alias_body_exact (name : OdinString)
    (hmax : (name.size : Int) ≤ i64MaxInt) :
    ∃ alias, uop_split_alias name = Result.ok (splitAliasBodySpec name, alias) := by
  unfold uop_split_alias splitAliasBodySpec odinStringIndex
  have hgt : ¬ ((name.size : Int) > i64MaxInt) := by omega
  have hne : (sSpaceAsSpace.size == 0) = false := rfl
  simp only [hgt, ↓reduceIte]
  change ∃ alias, (do
    let idx ← (if (sSpaceAsSpace.size == 0) then Result.ok (0 : I64)
               else if sSpaceAsSpace.size > name.size then Result.ok (-1 : I64)
               else Result.ok (odinStringIndexAux name sSpaceAsSpace 0 (name.size - sSpaceAsSpace.size + 1)))
    if idx ≥ (0 : I64) then do
      return ((← sliceSub name (0 : I64) idx), (← sliceSub name (idx + (4 : I64)) (← sliceLen name)))
    return (name, #[])) = _
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hbig : sSpaceAsSpace.size > name.size
  · simp only [hbig, ↓reduceIte, result_bind_ok]
    have hnge : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
    simp only [hnge, ↓reduceIte]
    exact ⟨#[], rfl⟩
  · simp only [hbig, ↓reduceIte, result_bind_ok]
    rcases odinStringIndexAux_bounds name sSpaceAsSpace 0 (name.size - sSpaceAsSpace.size + 1)
        (by decide) hmax with hneg | ⟨k, hk, heq⟩
    · rw [hneg]
      have hnge : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
      simp only [hnge, ↓reduceIte]
      exact ⟨#[], rfl⟩
    · rw [heq]
      have hti : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat (by omega)
      have hge : (Int64.ofNat k) ≥ (0 : I64) := by
        rw [int64_ge_iff, hti]
        have hz : (0 : I64).toInt = 0 := rfl
        omega
      simp only [hge, ↓reduceIte]
      have h4sz : sSpaceAsSpace.size = 4 := rfl
      have hsub1 : sliceSub name (0 : I64) (Int64.ofNat k) = Result.ok (name.extract 0 k) :=
        sliceSub_ok_toInt name (0 : I64) (Int64.ofNat k) 0 k rfl hti (Nat.zero_le _) (by omega)
      rw [hsub1, result_bind_ok, sliceLen_ok name hmax, result_bind_ok]
      have hplus : (Int64.ofNat k + (4 : I64)).toInt = ((k + 4 : Nat) : Int) := by
        rw [Int64.toInt_add, hti]
        have h4 : (4 : I64).toInt = 4 := rfl
        rw [h4]
        unfold i64MaxInt at hmax
        rw [Int.bmod_eq_of_le (by omega) (by omega)]
        omega
      rw [sliceSub_ok_toInt name _ _ (k + 4) name.size hplus (int64_toInt_ofInt_nat hmax) (by omega) (Nat.le_refl _)]
      have hnat : (Int64.ofNat k).toInt.toNat = k := by omega
      rw [hnat]
      exact ⟨name.extract (k + 4) name.size, rfl⟩

private theorem splitAliasBodySpec_ascii (name : OdinString) (h : isAsciiStr name) :
    isAsciiStr (splitAliasBodySpec name) := by
  unfold splitAliasBodySpec
  by_cases hbig : sSpaceAsSpace.size > name.size
  · simp only [hbig, ↓reduceIte]; exact h
  · simp only [hbig, ↓reduceIte]
    by_cases hge : odinStringIndexAux name sSpaceAsSpace 0 (name.size - sSpaceAsSpace.size + 1) ≥ (0 : I64)
    · simp only [hge, ↓reduceIte]; exact isAscii_extract h _ _
    · simp only [hge, ↓reduceIte]; exact h

private theorem cols_only_star_aggs_loop_exact
    (cols : OdinSlice OdinString)
    (hascii : ∀ j (hj : j < cols.size), isAsciiStr (cols[j]'hj))
    (hlen : ∀ j (hj : j < cols.size), ((cols[j]'hj).size : Int) ≤ i64MaxInt) :
    ∀ (k : Nat) (hk : k ≤ cols.size),
      @sliceLoopAux OdinString Unit OdinBool cols k ()
        (fun (c : OdinString) (__idx_34 : I64) (__bst_35 : Unit) => do
          let __tup_37 := (← uop_split_alias (odinStringTrimSpace c))
          let mut body : OdinString := __tup_37.1
          let __init_38 : OdinString := (← odinStringToUpper (odinStringTrimSpace body))
          let mut u : OdinString := __init_38
          if ((u != (#[(67 : U8), (79 : U8), (85 : U8), (78 : U8), (84 : U8), (40 : U8), (42 : U8), (41 : U8)] : OdinString)) &&
              (u != (#[(67 : U8), (79 : U8), (85 : U8), (78 : U8), (84 : U8), (40 : U8), (49 : U8), (41 : U8)] : OdinString))) then do
            return LoopStep.ret false
          return LoopStep.cont ()) =
      if (cols.toList.drop k).all isStarAggColSpec then
        Result.ok (LoopOut.done ())
      else
        Result.ok (LoopOut.ret false) := by
  intro k hk
  induction hrem : cols.size - k generalizing k with
  | zero =>
    have hkeq : k = cols.size := by omega
    subst hkeq
    rw [sliceLoopAux]
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    have hdrop : cols.toList.drop cols.size = [] := by
      rw [List.drop_eq_nil_iff, Array.length_toList]
      exact Nat.le_refl _
    rw [hdrop]
    rfl
  | succ rem ih =>
    have hklt : k < cols.size := by omega
    rw [sliceLoopAux]
    simp only [hklt, ↓reduceDIte]
    have hdrop : cols.toList.drop k = cols[k] :: cols.toList.drop (k + 1) := by
      rw [← Array.getElem_toList hklt]
      exact List.drop_eq_getElem_cons (by simpa [Array.length_toList] using hklt)
    have htr_l : ((odinStringTrimSpace cols[k]).size : Int) ≤ i64MaxInt := by
      have h1 := trimSpace_size_le cols[k]
      have h2 := hlen k hklt
      omega
    obtain ⟨alias_, hsplit⟩ := uop_split_alias_body_exact (odinStringTrimSpace cols[k]) htr_l
    have hba : isAsciiStr (odinStringTrimSpace (splitAliasBodySpec (odinStringTrimSpace cols[k]))) :=
      isAscii_trimSpace (splitAliasBodySpec_ascii _ (isAscii_trimSpace (hascii k hklt)))
    have hup : odinStringToUpper (odinStringTrimSpace (splitAliasBodySpec (odinStringTrimSpace cols[k]))) =
        Result.ok (asciiToUpperStr (odinStringTrimSpace (splitAliasBodySpec (odinStringTrimSpace cols[k])))) :=
      odinStringToUpper_ascii hba
    rw [hdrop, List.all_cons]
    let u := asciiToUpperStr (odinStringTrimSpace (splitAliasBodySpec (odinStringTrimSpace cols[k])))
    by_cases hok : isStarAggColSpec cols[k] = true
    · have hok' : (u == sCountStar || u == sCountOne) = true := hok
      have hfail : ((u != sCountStar) && (u != sCountOne)) = false := by
        cases h1 : (u == sCountStar) <;> cases h2 : (u == sCountOne) <;> simp_all [bne]
      have hstep : (do
          let __tup_37 := (← uop_split_alias (odinStringTrimSpace cols[k]))
          let mut body : OdinString := __tup_37.1
          let __init_38 : OdinString := (← odinStringToUpper (odinStringTrimSpace body))
          let mut u0 : OdinString := __init_38
          if ((u0 != (#[(67 : U8), (79 : U8), (85 : U8), (78 : U8), (84 : U8), (40 : U8), (42 : U8), (41 : U8)] : OdinString)) &&
              (u0 != (#[(67 : U8), (79 : U8), (85 : U8), (78 : U8), (84 : U8), (40 : U8), (49 : U8), (41 : U8)] : OdinString))) then do
            return LoopStep.ret false
          return LoopStep.cont ()) = Result.ok (LoopStep.cont ()) := by
        rw [hsplit, result_bind_ok]
        dsimp only
        rw [hup, result_bind_ok]
        change (if ((u != sCountStar) && (u != sCountOne)) then Result.ok (LoopStep.ret false) else Result.ok (LoopStep.cont ())) = _
        rw [hfail]; rfl
      rw [hstep, result_bind_ok, hok, Bool.true_and]
      dsimp only
      exact ih (k + 1) (by omega) (by omega)
    · have hokf : isStarAggColSpec cols[k] = false := by
        cases h : isStarAggColSpec cols[k]
        · rfl
        · exact absurd h hok
      have hok' : (u == sCountStar || u == sCountOne) = false := hokf
      have hfail : ((u != sCountStar) && (u != sCountOne)) = true := by
        cases h1 : (u == sCountStar) <;> cases h2 : (u == sCountOne) <;> simp_all [bne]
      have hstep : (do
          let __tup_37 := (← uop_split_alias (odinStringTrimSpace cols[k]))
          let mut body : OdinString := __tup_37.1
          let __init_38 : OdinString := (← odinStringToUpper (odinStringTrimSpace body))
          let mut u0 : OdinString := __init_38
          if ((u0 != (#[(67 : U8), (79 : U8), (85 : U8), (78 : U8), (84 : U8), (40 : U8), (42 : U8), (41 : U8)] : OdinString)) &&
              (u0 != (#[(67 : U8), (79 : U8), (85 : U8), (78 : U8), (84 : U8), (40 : U8), (49 : U8), (41 : U8)] : OdinString))) then do
            return LoopStep.ret false
          return LoopStep.cont ()) = Result.ok (LoopStep.ret false) := by
        rw [hsplit, result_bind_ok]
        dsimp only
        rw [hup, result_bind_ok]
        change (if ((u != sCountStar) && (u != sCountOne)) then Result.ok (LoopStep.ret false) else Result.ok (LoopStep.cont ())) = _
        rw [hfail]; rfl
      rw [hstep, result_bind_ok, hokf, Bool.false_and]
      rfl

private theorem cols_only_star_aggs_ok_exact (cols : OdinSlice OdinString)
    (hcsz : (cols.size : Int) ≤ i64MaxInt)
    (hascii : ∀ j (hj : j < cols.size), isAsciiStr (cols[j]'hj))
    (hlen : ∀ j (hj : j < cols.size), ((cols[j]'hj).size : Int) ≤ i64MaxInt) :
    cols_only_star_aggs cols = Result.ok (colsOnlyStarAggsSpec cols) := by
  unfold cols_only_star_aggs colsOnlyStarAggsSpec
  rw [sliceLen_ok cols hcsz, result_bind_ok]
  by_cases h0 : cols.size = 0
  · simp [h0, result_pure]
  · have hne : (Int64.ofInt (cols.size : Int) == (0 : I64)) = false := by
      apply beq_false_of_ne
      intro heq
      have hti := congrArg Int64.toInt heq
      rw [int64_toInt_ofInt_nat hcsz] at hti
      have hz : (0 : I64).toInt = 0 := rfl
      omega
    have hgt : ¬ ((cols.size : Int) > i64MaxInt) := by omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    unfold sliceLoop
    simp only [hgt, ↓reduceIte]
    have hloop := cols_only_star_aggs_loop_exact cols hascii hlen 0 (Nat.zero_le _)
    rw [List.drop_zero] at hloop
    rw [hloop]
    have hpos : cols.size > 0 := by omega
    cases hall : cols.toList.all isStarAggColSpec <;> simp [hpos, result_bind_ok, result_pure]

private theorem cols_only_star_aggs_concrete_helper (cols : OdinSlice OdinString)
    (hcsz : (cols.size : Int) ≤ i64MaxInt)
    (hall : cols.toList.all (fun s => s.toList.all (fun b => b < (128 : U8))) = true)
    (hlen : cols.toList.all (fun s => decide ((s.size : Int) ≤ i64MaxInt)) = true) :
    cols_only_star_aggs cols = Result.ok (colsOnlyStarAggsSpec cols) :=
  cols_only_star_aggs_ok_exact cols hcsz
    (fun j hj => isAscii_of_toList_all _ ((List.all_eq_true.mp hall) (cols[j]'hj) (Array.getElem_mem_toList hj)))
    (fun j hj => of_decide_eq_true ((List.all_eq_true.mp hlen) (cols[j]'hj) (Array.getElem_mem_toList hj)))

theorem cols_only_star_aggs_exact :
    (∀ (cols : OdinSlice OdinString),
      (cols.size : Int) ≤ i64MaxInt →
      (∀ j (hj : j < cols.size), isAsciiStr (cols[j]'hj)) →
      (∀ j (hj : j < cols.size), ((cols[j]'hj).size : Int) ≤ i64MaxInt) →
      cols_only_star_aggs cols = Result.ok (colsOnlyStarAggsSpec cols)) ∧
    (cols_only_star_aggs #[] = Result.ok false) ∧
    (cols_only_star_aggs #[wCountStarAsN, wCount1] = Result.ok true) := by
  refine ⟨cols_only_star_aggs_ok_exact, rfl, ?_⟩
  rw [cols_only_star_aggs_concrete_helper _ (by decide) (by decide) (by decide)]
  exact congrArg Result.ok (by decide +kernel)

/-! ## 6. Machine-Checked Real Bugs in Unmodified `renderer/sql.odin` -/

theorem sql_emit_real_bugs :
    -- Fix 1a (fixed in TinyQuery): `write_ident_list` now quotes SQL injection payload
    (write_ident_list (some #[]) #[wBugSqlInj] .SQLITE = Result.ok (some (quoteIdentAlwaysSpec wBugSqlInj .SQLITE))) ∧
    -- Fix 1b (fixed in TinyQuery): `write_ident_list` now quotes space & hyphen identifiers
    (write_ident_list (some #[]) #[wBugSpaceId, wBugHyphenId] .POSTGRES =
      Result.ok (some (quoteIdentAlwaysSpec wBugSpaceId .POSTGRES ++ sCommaSpace ++ quoteIdentAlwaysSpec wBugHyphenId .POSTGRES))) ∧
    -- Bug 1c: `write_ident_list` leaves SQL set-op keywords `intersect`/`except` unquoted
    (write_ident_list (some #[]) #[wBugIntersect, wBugExcept] .SQLITE = Result.ok (some wBugSetKwOut)) ∧
    -- Fix 1d (fixed in TinyQuery): `write_ident_list` now quotes empty identifiers as `"", ""`
    (write_ident_list (some #[]) #[#[], #[]] .SQLITE =
      Result.ok (some (#[(34 : U8), (34 : U8)] ++ sCommaSpace ++ #[(34 : U8), (34 : U8)]))) ∧
    -- Bug 2a: `strip_sort_qualifier` corrupts `LOWER(t.a) DESC` to unbalanced `"a) DESC"`
    (strip_sort_qualifier wBugFuncOrder = Result.ok wBugFuncOut) ∧
    -- Bug 2b: `strip_sort_qualifier` corrupts decimal literal `"3.14 DESC"` to `"14 DESC"`
    (strip_sort_qualifier wBugDecOrder = Result.ok wBugDecOut) ∧
    -- Bug 2c: `strip_sort_qualifier` corrupts trailing-dot `"t.a. DESC"` to `" DESC"`
    (strip_sort_qualifier wBugTrailDot = Result.ok wBugTrailOut) ∧
    -- Bug 3a: `cols_only_star_aggs` rejects valid lowercase alias `"count(*) as n"`
    (cols_only_star_aggs #[wBugLowerAs] = Result.ok false) ∧
    -- Bug 3b: `cols_only_star_aggs` rejects valid spaced `"COUNT( * )"`
    (cols_only_star_aggs #[wBugSpacedArg] = Result.ok false) ∧
    -- Bug 4: `offset_only_clause` emits unchecked negative offsets
    (offset_only_clause (some #[]) (-1 : I64) .POSTGRES = Result.ok (some wBugNegOffPg)) ∧
    (offset_only_clause (some #[]) (-1 : I64) .SQLITE = Result.ok (some wBugNegOffSq)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · rw [write_ident_list_concrete_helper _ _ (by decide) (by decide) (by decide)]
    exact congrArg (Result.ok ∘ some) (by decide +kernel)
  · rw [write_ident_list_concrete_helper _ _ (by decide) (by decide) (by decide)]
    exact congrArg (Result.ok ∘ some) (by decide +kernel)
  · rw [write_ident_list_concrete_helper _ _ (by decide) (by decide) (by decide)]
    exact congrArg (Result.ok ∘ some) (by decide +kernel)
  · rw [write_ident_list_concrete_helper _ _ (by decide) (by decide) (by decide)]
    exact congrArg (Result.ok ∘ some) (by decide +kernel)
  · rw [strip_sort_qualifier_ok_exact _ (isAscii_of_toList_all _ (by decide)) (by decide)]
    exact congrArg Result.ok (by decide +kernel)
  · rw [strip_sort_qualifier_ok_exact _ (isAscii_of_toList_all _ (by decide)) (by decide)]
    exact congrArg Result.ok (by decide +kernel)
  · rw [strip_sort_qualifier_ok_exact _ (isAscii_of_toList_all _ (by decide)) (by decide)]
    exact congrArg Result.ok (by decide +kernel)
  · rw [cols_only_star_aggs_concrete_helper _ (by decide) (by decide) (by decide)]
    exact congrArg Result.ok (by decide +kernel)
  · rw [cols_only_star_aggs_concrete_helper _ (by decide) (by decide) (by decide)]
    exact congrArg Result.ok (by decide +kernel)

end TinyQueryVerified.Stage24SqlEmitProof
