import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage23CatalogCaptured
import TinyQueryVerified.Stage23CatalogSpec

namespace TinyQueryVerified.Stage23CatalogProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage23CatalogCaptured
open TinyQueryVerified.Stage23CatalogSpec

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

private theorem isAscii_any_ge128_false {s : OdinString} (h : isAsciiStr s) :
    s.any (fun b => b >= (128 : U8)) = false := by
  cases ha : s.any (fun b => b >= (128 : U8))
  · rfl
  · rw [Array.any_iff_exists] at ha
    obtain ⟨j, hj, _, _, hge⟩ := ha
    have hlt : (s[j]'hj).toNat < 128 := UInt8.lt_iff_toNat_lt.mp (h j hj)
    have hge' : 128 ≤ (s[j]'hj).toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hge)
    omega

private theorem odinStringToUpper_ascii {s : OdinString} (hs : isAsciiStr s) :
    odinStringToUpper s = .ok (asciiToUpperStr s) := by
  unfold odinStringToUpper asciiToUpperStr
  simp only [isAscii_any_ge128_false hs, Bool.false_eq_true, ↓reduceIte]

private theorem odinStringEqualFold_ascii {u v : OdinString}
    (hu : isAsciiStr u) (hv : isAsciiStr v) :
    odinStringEqualFold u v = .ok (asciiEqualFold u v) := by
  unfold odinStringEqualFold asciiEqualFold
  rw [isAscii_any_ge128_false hu, isAscii_any_ge128_false hv]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hsz : u.size = v.size
  · have h1 : (u.size != v.size) = false := by simp [bne, hsz]
    have h2 : (u.size == v.size) = true := beq_iff_eq.mpr hsz
    simp [h1, h2]
  · have h1 : (u.size != v.size) = true := by simp [bne, beq_false_of_ne hsz]
    have h2 : (u.size == v.size) = false := beq_false_of_ne hsz
    simp [h1, h2]

private theorem odinStringConcatenate_three (a b c : OdinString)
    (hsz : ((a.size + b.size + c.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate (#[a, b, c] : OdinSlice OdinString) = .ok (a ++ b ++ c) := by
  unfold odinStringConcatenate odinStringJoin
  have hsz3 : (#[a, b, c] : OdinSlice OdinString).size = 3 := rfl
  have hgt : (((#[a, b, c] : OdinSlice OdinString).size : Int) > i64MaxInt ||
                ((#[] : OdinString).size : Int) > i64MaxInt) = false := by
    rw [hsz3]; unfold i64MaxInt; decide
  have hne0 : ¬ ((#[a, b, c] : OdinSlice OdinString).size = 0) := by
    rw [hsz3]; omega
  simp only [hgt, hne0, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  have hloop : odinStringJoinLoop #[a, b, c] #[] 1 ((#[a, b, c] : OdinSlice OdinString)[0]'(by rw [hsz3]; omega)) = a ++ b ++ c := by
    have h0 : (#[a, b, c] : OdinSlice OdinString)[0]'(by rw [hsz3]; omega) = a := rfl
    have h1 : (#[a, b, c] : OdinSlice OdinString)[1]'(by rw [hsz3]; omega) = b := rfl
    have h2 : (#[a, b, c] : OdinSlice OdinString)[2]'(by rw [hsz3]; omega) = c := rfl
    rw [h0]
    unfold odinStringJoinLoop
    have hlt1 : 1 < (#[a, b, c] : OdinSlice OdinString).size := by rw [hsz3]; omega
    simp only [hlt1, ↓reduceDIte, h1]
    unfold odinStringJoinLoop
    have hlt2 : 2 < (#[a, b, c] : OdinSlice OdinString).size := by rw [hsz3]; omega
    simp only [hlt2, ↓reduceDIte, h2]
    unfold odinStringJoinLoop
    have hlt3 : ¬ (3 < (#[a, b, c] : OdinSlice OdinString).size) := by rw [hsz3]; omega
    simp only [hlt3, ↓reduceDIte, Array.append_empty]
  rw [hloop]
  have hres_sz : (a ++ b ++ c).size = a.size + b.size + c.size := by
    rw [Array.size_append, Array.size_append]
  have hngt : ¬ (((a ++ b ++ c).size : Int) > i64MaxInt) := by rw [hres_sz]; omega
  simp only [hngt, ↓reduceIte]

/-! ## Pure properties of `escSqlBytes` / `escSqlStrSpec` -/

private theorem escSqlBytes_length_le (l : List U8) :
    (escSqlBytes l).length ≤ 2 * l.length := by
  induction l with
  | nil => simp [escSqlBytes]
  | cons b bs ih =>
    unfold escSqlBytes
    split
    · simp only [List.length_cons]; omega
    · split
      · simp only [List.length_cons]; omega
      · split <;> (simp only [List.length_cons]; omega)

private theorem escSqlStrSpec_size_le (s : OdinString) :
    (escSqlStrSpec s).size ≤ 2 * s.size := by
  unfold escSqlStrSpec
  rw [List.size_toArray]
  simpa [Array.length_toList] using escSqlBytes_length_le s.toList

private theorem escSqlBytes_noNul (l : List U8) :
    (0 : U8) ∉ escSqlBytes l := by
  induction l with
  | nil => simp [escSqlBytes]
  | cons b bs ih =>
    unfold escSqlBytes
    by_cases h0 : b = (0 : U8)
    · subst h0; simpa using ih
    · have h0f : (b == (0 : U8)) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      by_cases h92 : b = (92 : U8)
      · subst h92; simp [ih]
      · have h92f : (b == (92 : U8)) = false := beq_false_of_ne h92
        simp only [h92f, Bool.false_eq_true, ↓reduceIte]
        by_cases h39 : b = (39 : U8)
        · subst h39; simp [ih]
        · have h39f : (b == (39 : U8)) = false := beq_false_of_ne h39
          simp only [h39f, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
          exact ⟨Ne.symm h0, ih⟩

private theorem escSqlBytes_noUnescapedQuote (l : List U8) :
    noUnescapedSingleQuote (escSqlBytes l) := by
  induction l with
  | nil => trivial
  | cons b bs ih =>
    unfold escSqlBytes
    by_cases h0 : b = (0 : U8)
    · subst h0; simpa using ih
    · have h0f : (b == (0 : U8)) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      by_cases h92 : b = (92 : U8)
      · subst h92
        simp only [beq_self_eq_true, ↓reduceIte]
        have hne : ((92 : U8) == (39 : U8)) = false := by decide
        cases htail : escSqlBytes bs with
        | nil => simp [noUnescapedSingleQuote, hne]
        | cons c cs =>
          rw [htail] at ih
          simp [noUnescapedSingleQuote, hne, ih]
      · have h92f : (b == (92 : U8)) = false := beq_false_of_ne h92
        simp only [h92f, Bool.false_eq_true, ↓reduceIte]
        by_cases h39 : b = (39 : U8)
        · subst h39
          simp [noUnescapedSingleQuote, ih]
        · have h39f : (b == (39 : U8)) = false := beq_false_of_ne h39
          simp only [h39f, Bool.false_eq_true, ↓reduceIte]
          cases htail : escSqlBytes bs with
          | nil => simpa [noUnescapedSingleQuote] using h39
          | cons c cs =>
            rw [htail] at ih
            simp [noUnescapedSingleQuote, h39f, ih]

private theorem escSqlBytes_noUnescapedBackslash (l : List U8) :
    noUnescapedBackslash (escSqlBytes l) := by
  induction l with
  | nil => trivial
  | cons b bs ih =>
    unfold escSqlBytes
    by_cases h0 : b = (0 : U8)
    · subst h0; simpa using ih
    · have h0f : (b == (0 : U8)) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      by_cases h92 : b = (92 : U8)
      · subst h92
        simp [noUnescapedBackslash, ih]
      · have h92f : (b == (92 : U8)) = false := beq_false_of_ne h92
        simp only [h92f, Bool.false_eq_true, ↓reduceIte]
        by_cases h39 : b = (39 : U8)
        · subst h39
          simp only [beq_self_eq_true, ↓reduceIte]
          have hne : ((39 : U8) == (92 : U8)) = false := by decide
          cases htail : escSqlBytes bs with
          | nil => simp [noUnescapedBackslash, hne]
          | cons c cs =>
            rw [htail] at ih
            simp [noUnescapedBackslash, hne, ih]
        · have h39f : (b == (39 : U8)) = false := beq_false_of_ne h39
          simp only [h39f, Bool.false_eq_true, ↓reduceIte]
          cases htail : escSqlBytes bs with
          | nil => simpa [noUnescapedBackslash] using h92
          | cons c cs =>
            rw [htail] at ih
            simp [noUnescapedBackslash, h92f, ih]

private theorem unescapeSqlBytes_escSqlBytes (l : List U8) :
    unescapeSqlBytes (escSqlBytes l) = some (l.filter (fun b => b != (0 : U8))) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    unfold escSqlBytes
    by_cases h0 : b = (0 : U8)
    · subst h0; simpa using ih
    · have h0f : (b == (0 : U8)) = false := beq_false_of_ne h0
      have h0ne : (b != (0 : U8)) = true := by simp [bne, h0f]
      simp only [h0f, Bool.false_eq_true, ↓reduceIte, List.filter_cons, h0ne]
      by_cases h92 : b = (92 : U8)
      · subst h92
        simp [unescapeSqlBytes, ih]
      · have h92f : (b == (92 : U8)) = false := beq_false_of_ne h92
        simp only [h92f, Bool.false_eq_true, ↓reduceIte]
        by_cases h39 : b = (39 : U8)
        · subst h39
          simp [unescapeSqlBytes, ih]
        · have h39f : (b == (39 : U8)) = false := beq_false_of_ne h39
          simp only [h39f, Bool.false_eq_true, ↓reduceIte]
          cases htail : escSqlBytes bs with
          | nil =>
            rw [htail] at ih
            simp only [unescapeSqlBytes, Option.some.injEq] at ih
            rw [← ih]
            simp [unescapeSqlBytes, h0f, h39f, h92f]
          | cons c cs =>
            rw [htail] at ih
            simp [unescapeSqlBytes, h0f, h39f, h92f, ih]

private theorem escSqlBytes_eq_self_of_clean (l : List U8)
    (h0 : (0 : U8) ∉ l) (h92 : (92 : U8) ∉ l) (h39 : (39 : U8) ∉ l) :
    escSqlBytes l = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    have hb0 : (b == (0 : U8)) = false := beq_false_of_ne (fun h => h0 (by simp [h]))
    have hb92 : (b == (92 : U8)) = false := beq_false_of_ne (fun h => h92 (by simp [h]))
    have hb39 : (b == (39 : U8)) = false := beq_false_of_ne (fun h => h39 (by simp [h]))
    simp [escSqlBytes, hb0, hb92, hb39,
      ih (fun hm => h0 (List.mem_cons_of_mem b hm))
         (fun hm => h92 (List.mem_cons_of_mem b hm))
         (fun hm => h39 (List.mem_cons_of_mem b hm))]

/-! ## Equivalence between captured `esc_sql_str` `rangeLoop` and `escSqlBytes` -/

private theorem esc_sql_str_loop_eq (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt)
    (cur rem : Nat) (acc : OdinString) (hsum : cur + rem = s.size) :
    rangeLoopNat (cur : Int) rem acc
      (fun (i : I64) (__bst_3 : OdinString) => do
        let mut b : OdinString := __bst_3
        let __sw_4 : U8 := (← sliceGet (s) (i))
        if ((__sw_4 == (0 : U8))) then do
          pure ()
        else if ((__sw_4 == (92 : U8))) then do
          b := b ++ ((#[(92 : U8), (92 : U8)] : OdinString))
        else if ((__sw_4 == (39 : U8))) then do
          b := b ++ ((#[(39 : U8), (39 : U8)] : OdinString))
        else do
          b := b.push ((← sliceGet (s) (i)))
        return LoopStep.cont b) =
    .ok ((LoopOut.done ((acc.toList ++ escSqlBytes (s.toList.drop cur)).toArray)) : LoopOut OdinString OdinString) := by
  induction rem generalizing cur acc with
  | zero =>
    have hge : s.toList.length ≤ cur := by simp only [Array.length_toList]; omega
    rw [List.drop_eq_nil_of_le hge]
    simp [rangeLoopNat, escSqlBytes]
  | succ k ih =>
    have hlt : cur < s.size := by omega
    have hdrop : s.toList.drop cur = (s[cur]'hlt) :: s.toList.drop (cur + 1) := by
      have hlt' : cur < s.toList.length := by simpa [Array.length_toList] using hlt
      rw [List.drop_eq_getElem_cons hlt']; simp
    unfold rangeLoopNat
    rw [sliceGet_of_nat hlt hmax, result_bind_ok, hdrop, escSqlBytes]
    have hstep : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
    by_cases h0 : s[cur]'hlt = (0 : U8)
    · have h0t : (s[cur]'hlt == (0 : U8)) = true := beq_iff_eq.mpr h0
      simp only [h0t, ↓reduceIte, result_pure_eq, result_bind_ok]
      rw [hstep]
      exact ih (cur + 1) acc (by omega)
    · have h0f : (s[cur]'hlt == (0 : U8)) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      by_cases h92 : s[cur]'hlt = (92 : U8)
      · have h92t : (s[cur]'hlt == (92 : U8)) = true := beq_iff_eq.mpr h92
        simp only [h92t, ↓reduceIte]
        rw [result_pure_eq, result_bind_ok, hstep]; dsimp only
        rw [ih (cur + 1) (acc ++ #[(92 : U8), (92 : U8)]) (by omega)]
        simp [Array.toList_append, List.append_assoc]
      · have h92f : (s[cur]'hlt == (92 : U8)) = false := beq_false_of_ne h92
        simp only [h92f, Bool.false_eq_true, ↓reduceIte]
        by_cases h39 : s[cur]'hlt = (39 : U8)
        · have h39t : (s[cur]'hlt == (39 : U8)) = true := beq_iff_eq.mpr h39
          simp only [h39t, ↓reduceIte]
          rw [result_pure_eq, result_bind_ok, hstep]; dsimp only
          rw [ih (cur + 1) (acc ++ #[(39 : U8), (39 : U8)]) (by omega)]
          simp [Array.toList_append, List.append_assoc]
        · have h39f : (s[cur]'hlt == (39 : U8)) = false := beq_false_of_ne h39
          simp only [h39f, Bool.false_eq_true, ↓reduceIte]
          rw [result_bind_ok, result_pure_eq, result_bind_ok, hstep]; dsimp only
          rw [ih (cur + 1) (acc.push (s[cur]'hlt)) (by omega)]
          simp [Array.toList_push, List.append_assoc]

/-- Theorem 1: `catalog.odin:esc_sql_str` matches `escSqlStrSpec` exactly on all bounded inputs. -/
theorem esc_sql_str_exact (s : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    esc_sql_str s = .ok (escSqlStrSpec s) := by
  unfold esc_sql_str rangeLoop escSqlStrSpec
  rw [sliceLen_ok s hmax, result_bind_ok]
  have hlo : ((0 : I64)).toInt = (0 : Int) := rfl
  have hhi : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat hmax
  rw [hlo, hhi]
  have hsub : ((s.size : Int) - 0).toNat = s.size := by omega
  by_cases h0 : s.size = 0
  · have hlt : ¬ ((0 : Int) < (s.size : Int)) := by omega
    simp only [hlt, ↓reduceIte, result_pure_eq, result_bind_ok]
    have hnil : s.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    simp [hnil, escSqlBytes]
  · have hlt : (0 : Int) < (s.size : Int) := by omega
    simp only [hlt, ↓reduceIte, hsub]
    have hloop := esc_sql_str_loop_eq s hmax 0 s.size #[] (by omega)
    have h0eq : ((0 : Nat) : Int) = (0 : Int) := rfl
    rw [h0eq] at hloop
    rw [hloop, result_bind_ok]
    simp

/-- Theorem 2: Universal dual-dialect SQL safety & bounds for `esc_sql_str`:
- linear output bound `|out| ≤ 2 * |s|`
- ZERO NUL (`0x00`) bytes in output
- ANSI SQL safety: no unescaped `'` (every `'` is paired as `''`)
- MySQL safety: no unescaped `\` (every `\` is paired as `\\`, preventing `\'` breakout!)
- exact invertibility on all NUL-free strings (and injectivity on NUL-free strings)
- identity on clean strings free of `\x00`, `\`, and `'`. -/
theorem esc_sql_str_soundness_and_bounds :
    (∀ s : OdinString,
      (escSqlStrSpec s).size ≤ 2 * s.size ∧
      (0 : U8) ∉ (escSqlStrSpec s).toList ∧
      noUnescapedSingleQuote (escSqlStrSpec s).toList ∧
      noUnescapedBackslash (escSqlStrSpec s).toList ∧
      unescapeSqlBytes (escSqlStrSpec s).toList = some (s.toList.filter (fun b => b != (0 : U8)))) ∧
    (∀ a b : OdinString, (0 : U8) ∉ a.toList → (0 : U8) ∉ b.toList →
      escSqlStrSpec a = escSqlStrSpec b → a = b) ∧
    (∀ s : OdinString,
      (0 : U8) ∉ s.toList → (92 : U8) ∉ s.toList → (39 : U8) ∉ s.toList →
      (s.size : Int) ≤ i64MaxInt →
      esc_sql_str s = .ok s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    refine ⟨escSqlStrSpec_size_le s, ?_, ?_, ?_, ?_⟩
    · simpa [escSqlStrSpec] using escSqlBytes_noNul s.toList
    · simpa [escSqlStrSpec] using escSqlBytes_noUnescapedQuote s.toList
    · simpa [escSqlStrSpec] using escSqlBytes_noUnescapedBackslash s.toList
    · simpa [escSqlStrSpec] using unescapeSqlBytes_escSqlBytes s.toList
  · intro a b ha hb hab
    have hfa : a.toList.filter (fun c => c != (0 : U8)) = a.toList :=
      List.filter_eq_self.mpr (fun c hc => by
        have hne : c ≠ (0 : U8) := fun h => ha (h ▸ hc)
        simp [bne, beq_false_of_ne hne])
    have hfb : b.toList.filter (fun c => c != (0 : U8)) = b.toList :=
      List.filter_eq_self.mpr (fun c hc => by
        have hne : c ≠ (0 : U8) := fun h => hb (h ▸ hc)
        simp [bne, beq_false_of_ne hne])
    have h1 : unescapeSqlBytes (escSqlStrSpec a).toList = some a.toList := by
      simpa [escSqlStrSpec, hfa] using unescapeSqlBytes_escSqlBytes a.toList
    have h2 : unescapeSqlBytes (escSqlStrSpec b).toList = some b.toList := by
      simpa [escSqlStrSpec, hfb] using unescapeSqlBytes_escSqlBytes b.toList
    rw [hab] at h1
    rw [h1] at h2
    exact Array.toList_inj.mp (Option.some.inj h2)
  · intro s h0 h92 h39 hmax
    have heq : escSqlStrSpec s = s := by
      apply Array.toList_inj.mp
      simpa [escSqlStrSpec] using escSqlBytes_eq_self_of_clean s.toList h0 h92 h39
    rw [esc_sql_str_exact s hmax, heq]

/-! ## Exact SQL query framing for `columns_sql` and `keys_sql` -/

private theorem array_extract_toList {α : Type} (a : Array α) (lo hi : Nat) :
    (a.extract lo hi).toList = (a.toList.drop lo).take (hi - lo) := by
  simp [Array.toList_extract, List.take_drop]

private theorem array_extract_append_middle (p m s : OdinString) :
    (p ++ m ++ s).extract p.size (p.size + m.size) = m := by
  apply Array.toList_inj.mp
  rw [array_extract_toList, Array.toList_append, Array.toList_append]
  have hp : p.toList.length = p.size := Array.length_toList
  have hm : m.toList.length = m.size := Array.length_toList
  rw [List.append_assoc, ← hp, List.drop_left, Nat.add_sub_cancel_left, ← hm, List.take_left]

private theorem array_extract_append_prefix (p m s : OdinString) :
    (p ++ m ++ s).extract 0 p.size = p := by
  apply Array.toList_inj.mp
  rw [array_extract_toList, Array.toList_append, Array.toList_append]
  have hp : p.toList.length = p.size := Array.length_toList
  rw [List.drop_zero, Nat.sub_zero, List.append_assoc, ← hp, List.take_left]

private theorem array_extract_append_suffix (p m s : OdinString) :
    (p ++ m ++ s).extract (p.size + m.size) (p ++ m ++ s).size = s := by
  apply Array.toList_inj.mp
  rw [array_extract_toList, Array.toList_append, Array.toList_append]
  have hp : p.toList.length = p.size := Array.length_toList
  have hm : m.toList.length = m.size := Array.length_toList
  have hs : s.toList.length = s.size := Array.length_toList
  have htot : (p ++ m ++ s).size = p.size + m.size + s.size := by
    rw [Array.size_append, Array.size_append]
  rw [htot, Nat.add_sub_cancel_left, ← hp, ← hm, ← List.length_append, List.drop_left, ← hs, List.take_length]

private theorem sFkPrefix_size : sFkPrefix.size = 820 := by
  decide +kernel

/-- Theorem 3: `catalog.odin:columns_sql` produces the exact ANSI `information_schema.columns`
SQL statement with exact prefix/suffix framing and dual ANSI+MySQL-escaped, NUL-free table payload. -/
theorem columns_sql_exact_and_framing (table : OdinString)
    (hmax : ((95 + 2 * table.size + 27 : Nat) : Int) ≤ i64MaxInt) :
    columns_sql table = .ok (columnsSqlSpec table) ∧
    (columnsSqlSpec table).extract 0 sColsPrefix.size = sColsPrefix ∧
    (columnsSqlSpec table).extract sColsPrefix.size (sColsPrefix.size + (escSqlStrSpec table).size) =
      escSqlStrSpec table ∧
    (columnsSqlSpec table).extract (sColsPrefix.size + (escSqlStrSpec table).size) (columnsSqlSpec table).size =
      sColsSuffix := by
  have hesc := esc_sql_str_exact table (by omega)
  have hsz := escSqlStrSpec_size_le table
  have hp : sColsPrefix.size = 95 := rfl
  have hs : sColsSuffix.size = 27 := rfl
  have hcat : odinStringConcatenate #[sColsPrefix, escSqlStrSpec table, sColsSuffix] =
      .ok (columnsSqlSpec table) := by
    unfold columnsSqlSpec
    exact odinStringConcatenate_three sColsPrefix (escSqlStrSpec table) sColsSuffix (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold columns_sql
    change (do let et ← esc_sql_str table; odinStringConcatenate #[sColsPrefix, et, sColsSuffix]) = .ok (columnsSqlSpec table)
    rw [hesc, result_bind_ok]
    exact hcat
  · exact array_extract_append_prefix sColsPrefix (escSqlStrSpec table) sColsSuffix
  · exact array_extract_append_middle sColsPrefix (escSqlStrSpec table) sColsSuffix
  · exact array_extract_append_suffix sColsPrefix (escSqlStrSpec table) sColsSuffix

set_option maxRecDepth 2048 in
/-- Theorem 4: `catalog.odin:keys_sql` produces the exact `(pk, fk)` `information_schema`
constraint queries, both embedding the identical dual-escaped, NUL-free table payload. -/
theorem keys_sql_exact_and_framing (table : OdinString)
    (hmax : ((820 + 2 * table.size + 90 : Nat) : Int) ≤ i64MaxInt) :
    keys_sql table = .ok (keysSqlSpec table) ∧
    (keysSqlSpec table).1.extract sPkPrefix.size (sPkPrefix.size + (escSqlStrSpec table).size) =
      escSqlStrSpec table ∧
    (keysSqlSpec table).2.extract sFkPrefix.size (sFkPrefix.size + (escSqlStrSpec table).size) =
      escSqlStrSpec table := by
  have hesc := esc_sql_str_exact table (by omega)
  have hsz := escSqlStrSpec_size_le table
  have hpkp : sPkPrefix.size = 355 := by decide +kernel
  have hpks : sPkSuffix.size = 103 := rfl
  have hfkp : sFkPrefix.size = 820 := sFkPrefix_size
  have hfks : sFkSuffix.size = 90 := rfl
  have hpk : odinStringConcatenate #[sPkPrefix, escSqlStrSpec table, sPkSuffix] =
      .ok (sPkPrefix ++ escSqlStrSpec table ++ sPkSuffix) :=
    odinStringConcatenate_three sPkPrefix (escSqlStrSpec table) sPkSuffix (by omega)
  have hfk : odinStringConcatenate #[sFkPrefix, escSqlStrSpec table, sFkSuffix] =
      .ok (sFkPrefix ++ escSqlStrSpec table ++ sFkSuffix) :=
    odinStringConcatenate_three sFkPrefix (escSqlStrSpec table) sFkSuffix (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold keys_sql
    change (do
      let et ← esc_sql_str table
      let pk ← odinStringConcatenate #[sPkPrefix, et, sPkSuffix]
      let fk ← odinStringConcatenate #[sFkPrefix, et, sFkSuffix]
      pure (pk, fk)) = .ok (keysSqlSpec table)
    rw [hesc, result_bind_ok, hpk, result_bind_ok, hfk, result_bind_ok, result_pure_eq]
    rfl
  · exact array_extract_append_middle sPkPrefix (escSqlStrSpec table) sPkSuffix
  · exact array_extract_append_middle sFkPrefix (escSqlStrSpec table) sFkSuffix

/-! ## Exact verification of `schema.normalize`, `information_schema_column`, `constraint_kind` -/

private theorem indexByteAux_eq_firstByteIndexAux (s : OdinString) (c : U8) (i rem : Nat)
    (hrem : s.size - i ≤ rem) :
    odinStringIndexByteAux s c i =
      match firstByteIndexAux s c i rem with
      | some idx => Int64.ofNat idx
      | none => (-1 : Int64) := by
  induction rem generalizing i with
  | zero =>
    have hge : ¬ (i < s.size) := by omega
    unfold odinStringIndexByteAux firstByteIndexAux
    simp [hge]
  | succ rem ih =>
    unfold odinStringIndexByteAux firstByteIndexAux
    split
    · rename_i hi
      split
      · rfl
      · exact ih (i + 1) (by omega)
    · rfl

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

private theorem odinStringIndexByte_eq (s : OdinString) (c : U8) (hs : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndexByte s c = .ok (match firstByteIndex s c with
      | some idx => Int64.ofNat idx
      | none => (-1 : Int64)) := by
  unfold odinStringIndexByte firstByteIndex
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]
  rw [indexByteAux_eq_firstByteIndexAux s c 0 s.size (by omega)]

private theorem if_ok_else {α : Type} (c : Bool) (a b : α) :
    (if c = true then Result.ok a else Result.ok b) = Result.ok (if c = true then a else b) := by
  cases c <;> rfl

private theorem if_same_eq {α : Type} (c : Bool) (a : α) :
    (if c = true then a else a) = a := by
  cases c <;> rfl

private theorem switch_normalize_eq (nm : OdinString) :
    (if (nm == sINT || nm == sINTEGER || nm == sSMALLINT || nm == sTINYINT ||
         nm == sINT2 || nm == sINT4 || nm == sSERIAL) = true then Result.ok schema_Type.INT
     else if (nm == sBIGINT || nm == sINT8 || nm == sBIGSERIAL || nm == sINT64) = true then Result.ok schema_Type.BIGINT
     else if (nm == sREAL || nm == sFLOAT || nm == sFLOAT4 || nm == sFLOAT8 ||
              nm == sDOUBLE || nm == sDOUBLE_PRECISION) = true then Result.ok schema_Type.FLOAT
     else if (nm == sDECIMAL || nm == sNUMERIC || nm == sNUMBER) = true then Result.ok schema_Type.DECIMAL
     else if (nm == sBOOL || nm == sBOOLEAN) = true then Result.ok schema_Type.BOOL
     else if (nm == sDATE) = true then Result.ok schema_Type.DATE
     else if (nm == sDATETIME || nm == sTIMESTAMP || nm == sTIMESTAMPTZ ||
              nm == sTIMESTAMP_TZ || nm == sTIMESTAMP_NTZ || nm == sDATETIME64) = true then Result.ok schema_Type.TIMESTAMP
     else if (nm == sUUID) = true then Result.ok schema_Type.UUID
     else if (nm == sBYTEA || nm == sBLOB || nm == sBINARY ||
              nm == sVARBINARY || nm == sBYTES) = true then Result.ok schema_Type.BYTES
     else if (nm == sJSON || nm == sJSONB) = true then Result.ok schema_Type.JSON
     else if (nm == sENUM) = true then Result.ok schema_Type.ENUM
     else if (nm == sTEXT || nm == sSTRING || nm == sCHAR || nm == sVARCHAR || nm == sTIME) = true then Result.ok schema_Type.TEXT
     else Result.ok schema_Type.TEXT) = Result.ok (classifyTypeName nm) := by
  unfold classifyTypeName
  simp only [if_same_eq, if_ok_else]

private theorem schema_normalize_exact (t : OdinString)
    (hascii : isAsciiStr t) (hmax : (t.size : Int) ≤ i64MaxInt) :
    schema_normalize t = .ok (schemaNormalizeSpec t) := by
  unfold schema_normalize schemaNormalizeSpec
  have htrim_ascii : isAsciiStr (odinStringTrimSpace t) := isAscii_trimSpace hascii
  have hup := odinStringToUpper_ascii htrim_ascii
  rw [hup, result_bind_ok]
  have hu_sz : (asciiToUpperStr (odinStringTrimSpace t)).size ≤ t.size := by
    have h1 : (asciiToUpperStr (odinStringTrimSpace t)).size = (odinStringTrimSpace t).size := Array.size_map
    have h2 : (odinStringTrimSpace t).size ≤ t.size := by
      unfold odinStringTrimSpace
      rw [Array.size_extract]
      omega
    omega
  generalize hu_def : asciiToUpperStr (odinStringTrimSpace t) = u at hu_sz ⊢
  have hu_max : (u.size : Int) ≤ i64MaxInt := by omega
  dsimp only
  rw [odinStringIndexByte_eq u (40 : U8) hu_max, result_bind_ok]
  cases hfb : firstByteIndex u (40 : U8) with
  | none =>
    have hneg : ¬ ((-1 : Int64) ≥ (0 : Int64)) := by decide
    simp only [hneg, ↓reduceIte]
    exact switch_normalize_eq u
  | some openIdx =>
    have hlt : openIdx < u.size := firstByteIndexAux_lt u (40 : U8) 0 u.size openIdx hfb
    have hopen_toInt : (Int64.ofNat openIdx).toInt = (openIdx : Int) :=
      int64_toInt_ofNat (by omega)
    have hge0 : Int64.ofNat openIdx ≥ (0 : Int64) := by
      change (0 : Int64) ≤ Int64.ofNat openIdx
      rw [Int64.le_iff_toInt_le, hopen_toInt]
      have h0 : (0 : Int64).toInt = 0 := rfl
      omega
    have hsub : sliceSub u (0 : Int64) (Int64.ofNat openIdx) = .ok (u.extract 0 openIdx) :=
      sliceSub_ok_toInt u (0 : Int64) (Int64.ofNat openIdx) 0 openIdx rfl hopen_toInt (by omega) (by omega)
    simp only [hge0, ↓reduceIte, hsub, result_bind_ok]
    exact switch_normalize_eq (odinStringTrimRightSpace (u.extract 0 openIdx))

private theorem isAscii_sYES : isAsciiStr sYES := isAscii_const (by decide)
private theorem isAscii_sPRIMARY_KEY : isAsciiStr sPRIMARY_KEY := isAscii_const (by decide)
private theorem isAscii_sUNIQUE : isAsciiStr sUNIQUE := isAscii_const (by decide)
private theorem isAscii_sFOREIGN_KEY : isAsciiStr sFOREIGN_KEY := isAscii_const (by decide)

/-- Theorem 5: `catalog.odin:information_schema_column` matches `informationSchemaColumnSpec`
for all ASCII `data_type` and `null_flag` strings, trims and folds `null_flag` case-insensitively,
and maps all 12 canonical SQL type families plus width/scale suffixes accurately. -/
theorem information_schema_column_exact_and_types :
    (∀ name data_type null_flag : OdinString,
      isAsciiStr data_type → isAsciiStr null_flag → (data_type.size : Int) ≤ i64MaxInt →
      information_schema_column name data_type null_flag =
        .ok (informationSchemaColumnSpec name data_type null_flag)) ∧
    information_schema_column wColId wInt11 sNO = .ok { name := wColId, typ := .INT, nullable := false } ∧
    information_schema_column wColId sBIGINT sYES = .ok { name := wColId, typ := .BIGINT, nullable := true } ∧
    information_schema_column wColId wDoublePrecLower sYES = .ok { name := wColId, typ := .FLOAT, nullable := true } ∧
    information_schema_column wColId wNumeric10_2 sNO = .ok { name := wColId, typ := .DECIMAL, nullable := false } ∧
    information_schema_column wColId sBOOLEAN sYES = .ok { name := wColId, typ := .BOOL, nullable := true } ∧
    information_schema_column wColId sDATE sNO = .ok { name := wColId, typ := .DATE, nullable := false } ∧
    information_schema_column wColId wTimestampTz sYES = .ok { name := wColId, typ := .TIMESTAMP, nullable := true } ∧
    information_schema_column wColId sUUID sNO = .ok { name := wColId, typ := .UUID, nullable := false } ∧
    information_schema_column wColId sBYTEA sYES = .ok { name := wColId, typ := .BYTES, nullable := true } ∧
    information_schema_column wColId sJSONB sYES = .ok { name := wColId, typ := .JSON, nullable := true } ∧
    information_schema_column wColId sENUM sNO = .ok { name := wColId, typ := .ENUM, nullable := false } ∧
    information_schema_column wColId wVarchar255 sYES = .ok { name := wColId, typ := .TEXT, nullable := true } := by
  have hmain : ∀ name data_type null_flag : OdinString,
      isAsciiStr data_type → isAsciiStr null_flag → (data_type.size : Int) ≤ i64MaxInt →
      information_schema_column name data_type null_flag =
        .ok (informationSchemaColumnSpec name data_type null_flag) := by
    intro name data_type null_flag hascii hnf hmax
    unfold information_schema_column informationSchemaColumnSpec
    have hf : odinStringEqualFold (odinStringTrimSpace null_flag) sYES =
        .ok (asciiEqualFold (odinStringTrimSpace null_flag) sYES) :=
      odinStringEqualFold_ascii (isAscii_trimSpace hnf) isAscii_sYES
    change (do
      let ty ← schema_normalize data_type
      let nl ← odinStringEqualFold (odinStringTrimSpace null_flag) sYES
      pure ({ name := name, typ := ty, nullable := nl } : schema_Column)) = _
    rw [schema_normalize_exact data_type hascii hmax, result_bind_ok, hf, result_bind_ok, result_pure_eq]
  refine ⟨hmain, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hmain _ _ _ (isAscii_const (by decide)) (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]
    decide +kernel

private theorem asciiEqualFold_pk_ne_uq (t : OdinString)
    (hp : asciiEqualFold t sPRIMARY_KEY = true) :
    asciiEqualFold t sUNIQUE = false := by
  unfold asciiEqualFold at hp ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have hsz : t.size = 11 := hp.1
  have huq : sUNIQUE.size = 6 := rfl
  have hne : (t.size == sUNIQUE.size) = false := beq_false_of_ne (by omega)
  simp [hne]

private theorem asciiEqualFold_pk_ne_fk (t : OdinString)
    (hp : asciiEqualFold t sPRIMARY_KEY = true) :
    asciiEqualFold t sFOREIGN_KEY = false := by
  unfold asciiEqualFold at hp ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have hsz : t.size = 11 := hp.1
  have h0p : odinAsciiEqualFoldAux t sPRIMARY_KEY 0 t.size = true := hp.2
  rw [hsz] at h0p ⊢
  unfold odinAsciiEqualFoldAux at h0p
  have h0t1 : 0 < t.size := by omega
  have h0t2 : 0 < sPRIMARY_KEY.size := by decide
  simp only [h0t1, h0t2, and_self, ↓reduceDIte] at h0p
  split at h0p
  · rename_i hch
    have hc : odinAsciiToLower (t[0]'h0t1) = (112 : U8) := by
      have hp0 : sPRIMARY_KEY[0]'h0t2 = (80 : U8) := rfl
      have h1 := beq_iff_eq.mp hch
      rw [hp0] at h1
      exact h1
    unfold odinAsciiEqualFoldAux
    have h0f2 : 0 < sFOREIGN_KEY.size := by decide
    simp only [h0t1, h0f2, and_self, ↓reduceDIte]
    have hf0 : sFOREIGN_KEY[0]'h0f2 = (70 : U8) := rfl
    have hneq : (odinAsciiToLower (t[0]'h0t1) == odinAsciiToLower (sFOREIGN_KEY[0]'h0f2)) = false := by
      rw [hc, hf0]; decide
    simp [hneq]
  · cases h0p

private theorem asciiEqualFold_uq_ne_fk (t : OdinString)
    (hu : asciiEqualFold t sUNIQUE = true) :
    asciiEqualFold t sFOREIGN_KEY = false := by
  unfold asciiEqualFold at hu ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hu
  have hsz : t.size = 6 := hu.1
  have hfk : sFOREIGN_KEY.size = 11 := rfl
  have hne : (t.size == sFOREIGN_KEY.size) = false := beq_false_of_ne (by omega)
  simp [hne]

/-- Theorem 6: `catalog.odin:constraint_kind` matches `constraintKindSpec` on all ASCII inputs,
trimming whitespace and matching `"PRIMARY KEY"`, `"UNIQUE"`, and `"FOREIGN KEY"` case-insensitively
to their distinct `schema_Key_Kind` constructors. -/
theorem constraint_kind_exact (s : OdinString) (hs : isAsciiStr s) :
    constraint_kind s = .ok (constraintKindSpec s) ∧
    (∀ k, constraint_kind s = .ok (k, true) ↔
      (asciiEqualFold (odinStringTrimSpace s) sPRIMARY_KEY = true ∧ k = .PRIMARY) ∨
      (asciiEqualFold (odinStringTrimSpace s) sUNIQUE = true ∧ k = .UNIQUE) ∨
      (asciiEqualFold (odinStringTrimSpace s) sFOREIGN_KEY = true ∧ k = .FOREIGN)) := by
  have htr : isAsciiStr (odinStringTrimSpace s) := isAscii_trimSpace hs
  have h1 : constraint_kind s = .ok (constraintKindSpec s) := by
    unfold constraint_kind constraintKindSpec
    change (do
      let t := odinStringTrimSpace s
      if (← odinStringEqualFold t sPRIMARY_KEY) then return (schema_Key_Kind.PRIMARY, true)
      if (← odinStringEqualFold t sUNIQUE) then return (schema_Key_Kind.UNIQUE, true)
      if (← odinStringEqualFold t sFOREIGN_KEY) then return (schema_Key_Kind.FOREIGN, true)
      return (schema_Key_Kind.PRIMARY, false)) = _
    dsimp only
    rw [odinStringEqualFold_ascii htr isAscii_sPRIMARY_KEY, result_bind_ok]
    cases asciiEqualFold (odinStringTrimSpace s) sPRIMARY_KEY
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [odinStringEqualFold_ascii htr isAscii_sUNIQUE, result_bind_ok]
      cases asciiEqualFold (odinStringTrimSpace s) sUNIQUE
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [odinStringEqualFold_ascii htr isAscii_sFOREIGN_KEY, result_bind_ok]
        cases asciiEqualFold (odinStringTrimSpace s) sFOREIGN_KEY <;> rfl
      · rfl
    · rfl
  refine ⟨h1, ?_⟩
  intro k
  rw [h1]
  unfold constraintKindSpec
  generalize odinStringTrimSpace s = t
  constructor
  · intro heq
    have hpair := Result.ok.inj heq
    cases hp : asciiEqualFold t sPRIMARY_KEY
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hpair
      cases hu : asciiEqualFold t sUNIQUE
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hpair
        cases hf : asciiEqualFold t sFOREIGN_KEY
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hpair
          exact absurd hpair.2 (by decide)
        · simp only [hf, ↓reduceIte, Prod.mk.injEq] at hpair
          exact Or.inr (Or.inr ⟨rfl, hpair.1.symm⟩)
      · simp only [hu, ↓reduceIte, Prod.mk.injEq] at hpair
        exact Or.inr (Or.inl ⟨rfl, hpair.1.symm⟩)
    · simp only [hp, ↓reduceIte, Prod.mk.injEq] at hpair
      exact Or.inl ⟨rfl, hpair.1.symm⟩
  · rintro (⟨hp, rfl⟩ | ⟨hu, rfl⟩ | ⟨hf, rfl⟩)
    · simp [hp]
    · have hnp : asciiEqualFold t sPRIMARY_KEY = false := by
        cases h : asciiEqualFold t sPRIMARY_KEY
        · rfl
        · have := asciiEqualFold_pk_ne_uq t h; rw [hu] at this; cases this
      simp [hnp, hu]
    · have hnp : asciiEqualFold t sPRIMARY_KEY = false := by
        cases h : asciiEqualFold t sPRIMARY_KEY
        · rfl
        · have := asciiEqualFold_pk_ne_fk t h; rw [hf] at this; cases this
      have hnu : asciiEqualFold t sUNIQUE = false := by
        cases h : asciiEqualFold t sUNIQUE
        · rfl
        · have := asciiEqualFold_uq_ne_fk t h; rw [hf] at this; cases this
      simp [hnp, hnu, hf]

/-! ## Machine-checked fix-correctness theorems for patched `catalog.odin` -/

/-- Theorem 7: Machine-checked fix-correctness proofs turning all Stage 23 `catalog.odin` bug
counterexamples into verified fixes:
1. **FIXED — MySQL backslash-escape SQL injection**: `esc_sql_str "\' OR 1=1 -- "` now produces
   `"\\'' OR 1=1 -- "` (`#[92, 92, 39, 39, ...]`), neutralizing both MySQL backslash escapes and
   ANSI single-quote breakouts in `columns_sql` and `keys_sql`.
2. **FIXED — NUL-byte (`0x00`) passthrough**: `esc_sql_str "users\x00'"` strips `0x00` and produces
   `"users''"` with `(0 : U8) ∉ out.toList`.
3. **FIXED — `information_schema_column` case-insensitive & trimmed `null_flag`**: `"yes"`, `"Yes"`,
   and `" YES "` all map to `nullable = true`.
4. **FIXED — `constraint_kind` case-insensitive & distinct `.FOREIGN`**: `"primary key"` returns
   `(.PRIMARY, true)` and `"FOREIGN KEY"` returns `(.FOREIGN, true)`. -/
theorem catalog_bugfixes :
    -- Fix 1: MySQL backslash-escape SQL injection neutralized (`\\''`)
    esc_sql_str wMysqlBackslashPayload = .ok wMysqlBackslashFixed ∧
    wMysqlBackslashFixed.extract 0 4 = #[(92 : U8), (92 : U8), (39 : U8), (39 : U8)] ∧
    columns_sql wMysqlBackslashPayload = .ok (sColsPrefix ++ wMysqlBackslashFixed ++ sColsSuffix) ∧
    -- Fix 2: NUL byte (`0x00`) stripped from escaped string and `columns_sql`
    esc_sql_str wNulTable = .ok wNulTableFixed ∧
    (0 : U8) ∉ wNulTableFixed.toList ∧
    columns_sql wNulTable = .ok (sColsPrefix ++ wNulTableFixed ++ sColsSuffix) ∧
    -- Fix 3: `information_schema_column` accepts `"yes"`, `"Yes"`, `" YES "` as `nullable = true`
    information_schema_column wColId sINT wYesLower = .ok { name := wColId, typ := .INT, nullable := true } ∧
    information_schema_column wColId sINT wYesMixed = .ok { name := wColId, typ := .INT, nullable := true } ∧
    information_schema_column wColId sINT wYesSpaced = .ok { name := wColId, typ := .INT, nullable := true } ∧
    -- Fix 4: `constraint_kind` case-insensitivity and distinct `.FOREIGN` on `"FOREIGN KEY"`
    constraint_kind wPrimaryKeyLower = .ok (.PRIMARY, true) ∧
    constraint_kind sFOREIGN_KEY = .ok (.FOREIGN, true) := by
  have hcol1 := (columns_sql_exact_and_framing wMysqlBackslashPayload (by unfold i64MaxInt; decide)).1
  have hesc1 : escSqlStrSpec wMysqlBackslashPayload = wMysqlBackslashFixed := by decide
  have hcol2 := (columns_sql_exact_and_framing wNulTable (by unfold i64MaxInt; decide)).1
  have hesc2 : escSqlStrSpec wNulTable = wNulTableFixed := by decide
  have hinfo := information_schema_column_exact_and_types.1
  have hck1 := (constraint_kind_exact wPrimaryKeyLower (isAscii_const (by decide))).1
  have hck2 := (constraint_kind_exact sFOREIGN_KEY (isAscii_const (by decide))).1
  refine ⟨?_, by decide +kernel, ?_, ?_, by decide, ?_,
    ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [esc_sql_str_exact wMysqlBackslashPayload (by unfold i64MaxInt; decide), hesc1]
  · simpa [columnsSqlSpec, hesc1] using hcol1
  · rw [esc_sql_str_exact wNulTable (by unfold i64MaxInt; decide), hesc2]
  · simpa [columnsSqlSpec, hesc2] using hcol2
  · rw [hinfo _ _ _ (isAscii_const (by decide)) (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hinfo _ _ _ (isAscii_const (by decide)) (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hinfo _ _ _ (isAscii_const (by decide)) (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hck1]; decide +kernel
  · rw [hck2]; decide +kernel

end TinyQueryVerified.Stage23CatalogProof
