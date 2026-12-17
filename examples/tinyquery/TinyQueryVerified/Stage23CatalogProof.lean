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

private theorem escSqlBytes_length (l : List U8) :
    (escSqlBytes l).length = l.length + countQuotes l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    unfold escSqlBytes countQuotes
    cases h : (b == (39 : U8)) <;> simp [ih] <;> omega

private theorem countQuotes_le_length (l : List U8) :
    countQuotes l ≤ l.length := by
  induction l with
  | nil => simp [countQuotes]
  | cons b bs ih =>
    unfold countQuotes
    cases h : (b == (39 : U8)) <;> simp <;> omega

private theorem escSqlBytes_noUnescaped (l : List U8) :
    noUnescapedSingleQuote (escSqlBytes l) := by
  induction l with
  | nil => trivial
  | cons b bs ih =>
    unfold escSqlBytes
    by_cases hb : b = (39 : U8)
    · subst hb
      simp [noUnescapedSingleQuote, ih]
    · have hbeq : (b == (39 : U8)) = false := beq_false_of_ne hb
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases htail : escSqlBytes bs with
      | nil => simpa [noUnescapedSingleQuote] using hb
      | cons c cs =>
        rw [htail] at ih
        simp [noUnescapedSingleQuote, hbeq, ih]

private theorem unescapeSqlBytes_escSqlBytes (l : List U8) :
    unescapeSqlBytes (escSqlBytes l) = some l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    unfold escSqlBytes
    by_cases hb : b = (39 : U8)
    · subst hb
      simp [unescapeSqlBytes, ih]
    · have hbeq : (b == (39 : U8)) = false := beq_false_of_ne hb
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases htail : escSqlBytes bs with
      | nil =>
        rw [htail] at ih
        simp [unescapeSqlBytes] at ih
        subst ih
        simp [unescapeSqlBytes, hbeq]
      | cons c cs =>
        rw [htail] at ih
        simp [unescapeSqlBytes, hbeq, ih]

private theorem escSqlBytes_eq_self_of_not_mem (l : List U8) (h : (39 : U8) ∉ l) :
    escSqlBytes l = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    have hne : b ≠ (39 : U8) := fun heq => h (by simp [heq])
    have hmem : (39 : U8) ∉ bs := fun hm => h (List.mem_cons_of_mem b hm)
    have hbeq : (b == (39 : U8)) = false := beq_false_of_ne hne
    simp [escSqlBytes, hbeq, ih hmem]

private theorem countQuotes_zero_of_not_mem (l : List U8) (h : (39 : U8) ∉ l) :
    countQuotes l = 0 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    have hne : b ≠ (39 : U8) := fun heq => h (by simp [heq])
    have hmem : (39 : U8) ∉ bs := fun hm => h (List.mem_cons_of_mem b hm)
    have hbeq : (b == (39 : U8)) = false := beq_false_of_ne hne
    simp [countQuotes, hbeq, ih hmem]

/-! ## Equivalence between `odinStringReplaceAllLoop` (for `'` → `''`) and `escSqlBytes` -/

private theorem matchAt_single_quote (s : Array UInt8) (i : Nat) (hi : i < s.size) :
    odinStringMatchAt s #[(39 : U8)] i 1 = (s[i]'hi == (39 : U8)) := by
  unfold odinStringMatchAt
  have h2 : 0 < (#[(39 : U8)] : Array UInt8).size := by decide
  simp only [Nat.add_zero, hi, h2, ↓reduceDIte]
  have hq : (#[(39 : U8)] : Array UInt8)[0]'h2 = (39 : U8) := rfl
  rw [hq]
  cases h : (s[i]'hi == (39 : U8)) <;> simp [odinStringMatchAt]

private theorem replaceAllLoop_quote_toList (s : Array UInt8) (i : Nat) (acc : Array UInt8) (ch : Bool) (rem : Nat)
    (hrem : s.size - i ≤ rem) :
    (odinStringReplaceAllLoop s #[(39 : U8)] #[(39 : U8), (39 : U8)] i acc ch rem).1.toList =
      acc.toList ++ escSqlBytes (s.toList.drop i) := by
  induction rem generalizing i acc ch with
  | zero =>
    have hge : s.size ≤ i := by omega
    have hdrop : s.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using hge)
    simp [odinStringReplaceAllLoop, hdrop, escSqlBytes]
  | succ rem ih =>
    unfold odinStringReplaceAllLoop
    split
    · rename_i hi
      have hdrop : s.toList.drop i = (s[i]'hi) :: s.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi)]
        rfl
      have hsz1 : (#[(39 : U8)] : Array UInt8).size = 1 := rfl
      have hle : i + 1 ≤ s.size := by omega
      rw [hsz1]
      simp only [hle, decide_true, Bool.true_and, matchAt_single_quote s i hi]
      rw [hdrop, escSqlBytes]
      cases hq : (s[i]'hi == (39 : U8))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (i + 1) (acc.push (s[i]'hi)) ch (by omega)]
        simp [Array.toList_push, List.append_assoc]
      · simp only [↓reduceIte]
        rw [ih (i + 1) (acc ++ #[(39 : U8), (39 : U8)]) true (by omega)]
        simp [Array.toList_append, List.append_assoc]
    · rename_i hni
      have hge : s.size ≤ i := by omega
      have hdrop : s.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using hge)
      simp [hdrop, escSqlBytes]

private theorem escSqlStrSpec_size (s : OdinString) :
    (escSqlStrSpec s).size = s.size + countQuotes s.toList := by
  unfold escSqlStrSpec
  rw [List.size_toArray, escSqlBytes_length, Array.length_toList]

/-- Theorem 1: `catalog.odin:esc_sql_str` matches `escSqlStrSpec` exactly on all inputs whose
escaped length fits in `i64MaxInt`. -/
theorem esc_sql_str_exact (s : OdinString)
    (hmax : ((s.size + countQuotes s.toList : Nat) : Int) ≤ i64MaxInt) :
    esc_sql_str s = .ok (escSqlStrSpec s) := by
  unfold esc_sql_str odinStringReplaceAll
  have h1 : ((#[(39 : U8)] : OdinString).size == 0) = false := by decide
  have ha : ¬ ((s.size : Int) > i64MaxInt) := by omega
  have hb : ¬ (((#[(39 : U8)] : OdinString).size : Int) > i64MaxInt) := by unfold i64MaxInt; decide
  have hc : ¬ (((#[(39 : U8), (39 : U8)] : OdinString).size : Int) > i64MaxInt) := by unfold i64MaxInt; decide
  have h2 : (((s.size : Int) > i64MaxInt) || (((#[(39 : U8)] : OdinString).size : Int) > i64MaxInt) ||
             (((#[(39 : U8), (39 : U8)] : OdinString).size : Int) > i64MaxInt)) = false := by
    simp only [decide_eq_false ha, decide_eq_false hb, decide_eq_false hc, Bool.or_false]
  have h3 : ((#[(39 : U8)] : OdinString) == (#[(39 : U8), (39 : U8)] : OdinString)) = false := by decide
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  have hloop_eq : (odinStringReplaceAllLoop s #[(39 : U8)] #[(39 : U8), (39 : U8)] 0 #[] false s.size).1 =
      escSqlStrSpec s := by
    apply Array.toList_inj.mp
    rw [replaceAllLoop_quote_toList s 0 #[] false s.size (by omega)]
    simp [escSqlStrSpec]
  have hsz_eq : (odinStringReplaceAllLoop s #[(39 : U8)] #[(39 : U8), (39 : U8)] 0 #[] false s.size).1.size =
      s.size + countQuotes s.toList := by
    rw [hloop_eq, escSqlStrSpec_size]
  have h4 : ¬ (((odinStringReplaceAllLoop s #[(39 : U8)] #[(39 : U8), (39 : U8)] 0 #[] false s.size).1.size : Int) > i64MaxInt) := by
    rw [hsz_eq]; omega
  simp only [h4, ↓reduceIte]
  change Result.ok (odinStringReplaceAllLoop s #[(39 : U8)] #[(39 : U8), (39 : U8)] 0 #[] false s.size).1 =
    Result.ok (escSqlStrSpec s)
  rw [hloop_eq]

/-- Theorem 2: Exact length formula, linear bounds `|s| ≤ |out| ≤ 2|s|`, ANSI single-quote safety
(no unescaped `'`), exact invertibility/injectivity, and identity on quote-free strings. -/
theorem esc_sql_str_soundness_and_bounds :
    (∀ s : OdinString,
      (escSqlStrSpec s).size = s.size + countQuotes s.toList ∧
      s.size ≤ (escSqlStrSpec s).size ∧
      (escSqlStrSpec s).size ≤ 2 * s.size ∧
      noUnescapedSingleQuote (escSqlStrSpec s).toList ∧
      unescapeSqlBytes (escSqlStrSpec s).toList = some s.toList) ∧
    (∀ a b : OdinString, escSqlStrSpec a = escSqlStrSpec b → a = b) ∧
    (∀ s : OdinString, (39 : U8) ∉ s.toList → (s.size : Int) ≤ i64MaxInt →
      esc_sql_str s = .ok s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have hsz := escSqlStrSpec_size s
    have hcnt : countQuotes s.toList ≤ s.size := by
      simpa [Array.length_toList] using countQuotes_le_length s.toList
    refine ⟨hsz, by omega, by omega, ?_, ?_⟩
    · simpa [escSqlStrSpec] using escSqlBytes_noUnescaped s.toList
    · simpa [escSqlStrSpec] using unescapeSqlBytes_escSqlBytes s.toList
  · intro a b hab
    have h1 : unescapeSqlBytes (escSqlStrSpec a).toList = some a.toList := by
      simpa [escSqlStrSpec] using unescapeSqlBytes_escSqlBytes a.toList
    have h2 : unescapeSqlBytes (escSqlStrSpec b).toList = some b.toList := by
      simpa [escSqlStrSpec] using unescapeSqlBytes_escSqlBytes b.toList
    rw [hab] at h1
    rw [h1] at h2
    exact Array.toList_inj.mp (Option.some.inj h2)
  · intro s hnot hmax
    have hcnt : countQuotes s.toList = 0 := countQuotes_zero_of_not_mem s.toList hnot
    have heq : escSqlStrSpec s = s := by
      apply Array.toList_inj.mp
      simpa [escSqlStrSpec] using escSqlBytes_eq_self_of_not_mem s.toList hnot
    rw [esc_sql_str_exact s (by rw [hcnt]; omega), heq]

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
SQL statement with exact prefix/suffix framing and ANSI-escaped table payload. -/
theorem columns_sql_exact_and_framing (table : OdinString)
    (hmax : ((95 + (table.size + countQuotes table.toList) + 27 : Nat) : Int) ≤ i64MaxInt) :
    columns_sql table = .ok (columnsSqlSpec table) ∧
    (columnsSqlSpec table).extract 0 sColsPrefix.size = sColsPrefix ∧
    (columnsSqlSpec table).extract sColsPrefix.size (sColsPrefix.size + (escSqlStrSpec table).size) =
      escSqlStrSpec table ∧
    (columnsSqlSpec table).extract (sColsPrefix.size + (escSqlStrSpec table).size) (columnsSqlSpec table).size =
      sColsSuffix := by
  have hesc := esc_sql_str_exact table (by omega)
  have hp : sColsPrefix.size = 95 := rfl
  have hs : sColsSuffix.size = 27 := rfl
  have hcat : odinStringConcatenate #[sColsPrefix, escSqlStrSpec table, sColsSuffix] =
      .ok (columnsSqlSpec table) := by
    unfold columnsSqlSpec
    exact odinStringConcatenate_three sColsPrefix (escSqlStrSpec table) sColsSuffix
      (by rw [hp, hs, escSqlStrSpec_size]; omega)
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
constraint queries, both embedding the identical ANSI-escaped table payload. -/
theorem keys_sql_exact_and_framing (table : OdinString)
    (hmax : ((820 + (table.size + countQuotes table.toList) + 90 : Nat) : Int) ≤ i64MaxInt) :
    keys_sql table = .ok (keysSqlSpec table) ∧
    (keysSqlSpec table).1.extract sPkPrefix.size (sPkPrefix.size + (escSqlStrSpec table).size) =
      escSqlStrSpec table ∧
    (keysSqlSpec table).2.extract sFkPrefix.size (sFkPrefix.size + (escSqlStrSpec table).size) =
      escSqlStrSpec table := by
  have hesc := esc_sql_str_exact table (by omega)
  have hpkp : sPkPrefix.size = 355 := by decide +kernel
  have hpks : sPkSuffix.size = 103 := rfl
  have hfkp : sFkPrefix.size = 820 := sFkPrefix_size
  have hfks : sFkSuffix.size = 90 := rfl
  have hpk : odinStringConcatenate #[sPkPrefix, escSqlStrSpec table, sPkSuffix] =
      .ok (sPkPrefix ++ escSqlStrSpec table ++ sPkSuffix) :=
    odinStringConcatenate_three sPkPrefix (escSqlStrSpec table) sPkSuffix
      (by rw [hpkp, hpks, escSqlStrSpec_size]; omega)
  have hfk : odinStringConcatenate #[sFkPrefix, escSqlStrSpec table, sFkSuffix] =
      .ok (sFkPrefix ++ escSqlStrSpec table ++ sFkSuffix) :=
    odinStringConcatenate_three sFkPrefix (escSqlStrSpec table) sFkSuffix
      (by rw [hfkp, hfks, escSqlStrSpec_size]; omega)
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

/-- Theorem 5: `catalog.odin:information_schema_column` matches `informationSchemaColumnSpec`
for all ASCII `data_type` strings, and maps all 12 canonical SQL type families plus width/scale
suffixes accurately. -/
theorem information_schema_column_exact_and_types :
    (∀ name data_type null_flag : OdinString,
      isAsciiStr data_type → (data_type.size : Int) ≤ i64MaxInt →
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
      isAsciiStr data_type → (data_type.size : Int) ≤ i64MaxInt →
      information_schema_column name data_type null_flag =
        .ok (informationSchemaColumnSpec name data_type null_flag) := by
    intro name data_type null_flag hascii hmax
    unfold information_schema_column informationSchemaColumnSpec
    rw [schema_normalize_exact data_type hascii hmax, result_bind_ok, result_pure_eq]
    rfl
  refine ⟨hmain, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hmain _ _ _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]
    decide +kernel

/-- Theorem 6: `catalog.odin:constraint_kind` matches `constraintKindSpec` unconditionally and
accepts only exact uppercase `"PRIMARY KEY"` and `"UNIQUE"`. -/
theorem constraint_kind_exact (s : OdinString) :
    constraint_kind s = .ok (constraintKindSpec s) ∧
    (∀ k, constraint_kind s = .ok (k, true) ↔
      (s = sPRIMARY_KEY ∧ k = .PRIMARY) ∨ (s = sUNIQUE ∧ k = .UNIQUE)) := by
  have h1 : constraint_kind s = .ok (constraintKindSpec s) := by
    unfold constraint_kind constraintKindSpec
    change (if (s == sPRIMARY_KEY) = true then Result.ok (schema_Key_Kind.PRIMARY, true)
            else if (s == sUNIQUE) = true then Result.ok (schema_Key_Kind.UNIQUE, true)
            else Result.ok (schema_Key_Kind.PRIMARY, false)) = _
    split
    · rfl
    · split <;> rfl
  refine ⟨h1, ?_⟩
  intro k
  rw [h1]
  unfold constraintKindSpec
  constructor
  · intro heq
    have hpair : (if s == sPRIMARY_KEY then (schema_Key_Kind.PRIMARY, true)
                  else if s == sUNIQUE then (schema_Key_Kind.UNIQUE, true)
                  else (schema_Key_Kind.PRIMARY, false)) = (k, true) := Result.ok.inj heq
    by_cases hp : s = sPRIMARY_KEY
    · subst hp
      simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at hpair
      exact Or.inl ⟨rfl, hpair.1.symm⟩
    · have hp_f : (s == sPRIMARY_KEY) = false := beq_false_of_ne hp
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte] at hpair
      by_cases hu : s = sUNIQUE
      · subst hu
        simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at hpair
        exact Or.inr ⟨rfl, hpair.1.symm⟩
      · have hu_f : (s == sUNIQUE) = false := beq_false_of_ne hu
        simp only [hu_f, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hpair
        exact absurd hpair.2 (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · decide
    · decide

/-! ## Machine-checked bug-witness theorems for unmodified `catalog.odin` -/

/-- Theorem 7: Concrete machine-checked proofs of 5 real bugs / dialect hazards in unmodified
`catalog.odin` (+ `schema.normalize`):
1. **MySQL backslash-escape SQL injection**: `esc_sql_str "\' OR 1=1 -- "` produces
   `"\'' OR 1=1 -- "` (leaving `\` unescaped before `''`), so MySQL's default `sql_mode`
   (which `mysql.odin:36` does NOT harden with `NO_BACKSLASH_ESCAPES`, while `mysql.odin:254`
   calls `catalog.columns_sql(table)`) parses `\'` as a literal quote and closes the SQL string
   at the second `'`, injecting `OR 1=1 -- ` directly into `columns_sql`.
2. **NUL-byte (`0x00`) passthrough**: `esc_sql_str` and `columns_sql` pass byte `0x00` verbatim
   into emitted SQL (truncating C-string SQL APIs).
3. **`information_schema_column` case-sensitive & untrimmed `null_flag`**: `"yes"`, `"Yes"`,
   and `" YES "` all map to `nullable = false`.
4. **`information_schema_column` / `schema.normalize` misclassifies MySQL/ANSI numeric types**:
   `"int unsigned"`, `"bigint unsigned"`, `"mediumint"`, `"int32"`, and `"uint64"` all collapse
   to `.TEXT`.
5. **`constraint_kind` case sensitivity & dummy `.PRIMARY` fallback**: `"primary key"` and
   `"FOREIGN KEY"` both return `(.PRIMARY, false)`. -/
theorem catalog_real_bugs :
    -- Bug 1: MySQL backslash-escape SQL injection in `esc_sql_str` and `columns_sql`
    esc_sql_str wMysqlBackslashPayload = .ok wMysqlBackslashEscaped ∧
    wMysqlBackslashEscaped.extract 0 3 = #[(92 : U8), (39 : U8), (39 : U8)] ∧
    columns_sql wMysqlBackslashPayload = .ok (sColsPrefix ++ wMysqlBackslashEscaped ++ sColsSuffix) ∧
    -- Bug 2: NUL byte (`0x00`) passthrough into escaped string and `columns_sql`
    esc_sql_str wNulTable = .ok wNulTableEsc ∧
    (0 : U8) ∈ wNulTableEsc.toList ∧
    columns_sql wNulTable = .ok (sColsPrefix ++ wNulTableEsc ++ sColsSuffix) ∧
    -- Bug 3: `information_schema_column` rejects `"yes"`, `"Yes"`, `" YES "` as `nullable = false`
    information_schema_column wColId sINT wYesLower = .ok { name := wColId, typ := .INT, nullable := false } ∧
    information_schema_column wColId sINT wYesMixed = .ok { name := wColId, typ := .INT, nullable := false } ∧
    information_schema_column wColId sINT wYesSpaced = .ok { name := wColId, typ := .INT, nullable := false } ∧
    -- Bug 4: `information_schema_column` misclassifies MySQL/ANSI integer types as `.TEXT`
    information_schema_column wColId wIntUnsigned sNO = .ok { name := wColId, typ := .TEXT, nullable := false } ∧
    information_schema_column wColId wBigintUnsigned sNO = .ok { name := wColId, typ := .TEXT, nullable := false } ∧
    information_schema_column wColId wMediumint sNO = .ok { name := wColId, typ := .TEXT, nullable := false } ∧
    information_schema_column wColId wInt32 sNO = .ok { name := wColId, typ := .TEXT, nullable := false } ∧
    information_schema_column wColId wUint64 sNO = .ok { name := wColId, typ := .TEXT, nullable := false } ∧
    -- Bug 5: `constraint_kind` case sensitivity and dummy `.PRIMARY` on `"FOREIGN KEY"`
    constraint_kind wPrimaryKeyLower = .ok (.PRIMARY, false) ∧
    constraint_kind sFOREIGN_KEY = .ok (.PRIMARY, false) := by
  have hcol1 := (columns_sql_exact_and_framing wMysqlBackslashPayload (by unfold i64MaxInt; decide)).1
  have hesc1 : escSqlStrSpec wMysqlBackslashPayload = wMysqlBackslashEscaped := by decide
  have hcol2 := (columns_sql_exact_and_framing wNulTable (by unfold i64MaxInt; decide)).1
  have hesc2 : escSqlStrSpec wNulTable = wNulTableEsc := by decide
  have hinfo := information_schema_column_exact_and_types.1
  refine ⟨?_, by decide +kernel, ?_, ?_, by decide, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    by decide, by decide⟩
  · rw [esc_sql_str_exact wMysqlBackslashPayload (by unfold i64MaxInt; decide), hesc1]
  · simpa [columnsSqlSpec, hesc1] using hcol1
  · rw [esc_sql_str_exact wNulTable (by unfold i64MaxInt; decide), hesc2]
  · simpa [columnsSqlSpec, hesc2] using hcol2
  all_goals
    rw [hinfo _ _ _ (isAscii_const (by decide)) (by unfold i64MaxInt; decide)]
    decide +kernel

end TinyQueryVerified.Stage23CatalogProof
