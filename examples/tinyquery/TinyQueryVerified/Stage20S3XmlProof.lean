import TinyQueryVerified.Stage20S3XmlCaptured
import TinyQueryVerified.Stage20S3XmlSpec
import LeadinTheory

namespace TinyQueryVerified.Stage20S3XmlProof

open LeadinTrusted
open TinyQueryVerified.Stage20S3XmlCaptured
open TinyQueryVerified.Stage20S3XmlSpec

/-! ## Shared Arithmetic, Slice, and Search Helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at h
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem int64_ofNat_eq_ofInt (n : Nat) :
    Int64.ofNat n = Int64.ofInt (n : Int) := rfl

private theorem int64_add_ofNat {a b : Nat} (h : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    Int64.ofInt (a : Int) + Int64.ofInt (b : Int) = Int64.ofInt ((a + b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  have ha : (Int64.ofInt (a : Int)).toInt = (a : Int) := int64_toInt_ofInt_nat (by omega)
  have hb : (Int64.ofInt (b : Int)).toInt = (b : Int) := int64_toInt_ofInt_nat (by omega)
  have hab : (Int64.ofInt ((a + b : Nat) : Int)).toInt = ((a + b : Nat) : Int) :=
    int64_toInt_ofInt_nat h
  rw [Int64.toInt_add, ha, hb, hab]
  have hcast : ((a : Int) + (b : Int)) = ((a + b : Nat) : Int) := by omega
  rw [hcast]
  have hmod := hab
  rw [Int64.toInt_ofInt] at hmod
  exact hmod

private theorem int64_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : (a : Int) ≤ i64MaxInt) :
    Int64.ofInt (a : Int) - Int64.ofInt (b : Int) = Int64.ofInt ((a - b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  have hta : (Int64.ofInt (a : Int)).toInt = (a : Int) := int64_toInt_ofInt_nat ha
  have htb : (Int64.ofInt (b : Int)).toInt = (b : Int) := int64_toInt_ofInt_nat (by omega)
  have htab : (Int64.ofInt ((a - b : Nat) : Int)).toInt = ((a - b : Nat) : Int) :=
    int64_toInt_ofInt_nat (by omega)
  rw [Int64.toInt_sub, hta, htb, htab]
  have hcast : ((a : Int) - (b : Int)) = ((a - b : Nat) : Int) := by omega
  rw [hcast]
  have hmod := htab
  rw [Int64.toInt_ofInt] at hmod
  exact hmod

private theorem sliceLen_of_size_le {α : Type} {s : Array α}
    (h : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hnot : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]

private theorem sliceGet_of_lt {α : Type} {s : Array α} {i : I64} {idx : Nat}
    (hi : i.toInt = (idx : Int)) (hlt : idx < s.size) :
    sliceGet s i = .ok (s[idx]'hlt) := by
  unfold sliceGet
  have hnn : ¬(i.toInt < 0) := by omega
  have hnat : i.toInt.toNat = idx := by omega
  simp only [hnn, ↓reduceDIte, hnat, hlt]

private theorem sliceSub_of_nat {α : Type} {s : Array α} {lo hi : Nat}
    (hle : lo ≤ hi) (hhi : hi ≤ s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceSub s (Int64.ofInt (lo : Int)) (Int64.ofInt (hi : Int)) = .ok (s.extract lo hi) := by
  unfold sliceSub
  have hlo : (Int64.ofInt (lo : Int)).toInt = (lo : Int) := int64_toInt_ofInt_nat (by omega)
  have hhi' : (Int64.ofInt (hi : Int)).toInt = (hi : Int) := int64_toInt_ofInt_nat (by omega)
  have h1 : ¬((Int64.ofInt (lo : Int)).toInt < 0) := by omega
  have h2 : ¬((Int64.ofInt (lo : Int)).toInt > (Int64.ofInt (hi : Int)).toInt) := by omega
  have h3 : ¬((Int64.ofInt (hi : Int)).toInt.toNat > s.size) := by omega
  have hn1 : (Int64.ofInt (lo : Int)).toInt.toNat = lo := by omega
  have hn2 : (Int64.ofInt (hi : Int)).toInt.toNat = hi := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, hn1, hn2]

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (Result.ok a >>= f) = f a := rfl

private theorem result_pure_eq {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem whileLoop_succ {σ ρ : Type} (k : Nat)
    (cond : σ → Result Bool) (step : σ → Result (LoopStep σ ρ)) (st : σ) :
    whileLoop (k + 1) cond step st = (do
      let c ← cond st
      if !c then
        pure (LoopOut.done st)
      else
        match ← step st with
        | LoopStep.cont st' => whileLoop k cond step st'
        | LoopStep.brk st' => pure (LoopOut.done st')
        | LoopStep.ret r => pure (LoopOut.ret r)) := rfl

private theorem indexByteAux_eq_findByteAux (s : OdinString) (b : U8) (i rem : Nat)
    (hbound : i + rem = s.size) :
    odinStringIndexByteAux s b i =
      match findByteAux s b i rem with
      | none => (-1 : I64)
      | some idx => Int64.ofInt (idx : Int) := by
  induction rem generalizing i with
  | zero =>
    rw [odinStringIndexByteAux]
    have hnot : ¬(i < s.size) := by omega
    simp only [hnot, ↓reduceDIte]
    rfl
  | succ k ih =>
    rw [odinStringIndexByteAux]
    unfold findByteAux
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte]
    cases hEq : (s[i]'hi == b)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)
    · simp only [↓reduceIte]
      exact int64_ofNat_eq_ofInt i

private theorem odinStringIndexByte_eq_findByte (s : OdinString) (b : U8)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndexByte s b =
      .ok (match findByte s b with
           | none => (-1 : I64)
           | some idx => Int64.ofInt (idx : Int)) := by
  unfold odinStringIndexByte findByte
  have hnot : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  rw [indexByteAux_eq_findByteAux s b 0 s.size (by omega)]

private theorem findByteAux_some_props (s : OdinString) (b : U8) (i rem idx : Nat)
    (hbound : i + rem ≤ s.size)
    (h : findByteAux s b i rem = some idx) :
    i ≤ idx ∧ idx < i + rem ∧ (∃ hlt : idx < s.size, s[idx]'hlt = b) := by
  induction rem generalizing i with
  | zero => unfold findByteAux at h; cases h
  | succ k ih =>
    unfold findByteAux at h
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte] at h
    cases hEq : (s[i]'hi == b)
    · rw [hEq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have ⟨h1, h2, h3⟩ := ih (i + 1) (by omega) h
      exact ⟨by omega, by omega, h3⟩
    · rw [hEq] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, by omega, ⟨hi, beq_iff_eq.mp hEq⟩⟩

private theorem odinStringMatchAt_iff (s sub : OdinString) (pos k : Nat)
    (h1 : pos + k ≤ s.size) (h2 : k ≤ sub.size) :
    odinStringMatchAt s sub pos k = true ↔
      ∀ j (hj : j < k), s[pos + j]'(by omega) = sub[j]'(by omega) := by
  induction k with
  | zero => simp [odinStringMatchAt]
  | succ k ih =>
    unfold odinStringMatchAt
    have hlt1 : pos + k < s.size := by omega
    have hlt2 : k < sub.size := by omega
    simp only [hlt1, hlt2, ↓reduceDIte]
    constructor
    · intro h j hj
      split at h
      · rename_i heq
        have heq' : s[pos + k]'hlt1 = sub[k]'hlt2 := beq_iff_eq.mp heq
        by_cases hjk : j < k
        · exact (ih (by omega) (by omega)).mp h j hjk
        · have : j = k := by omega
          subst this; exact heq'
      · cases h
    · intro hall
      have hk : (s[pos + k]'hlt1 == sub[k]'hlt2) = true := beq_iff_eq.mpr (hall k (by omega))
      simp only [hk, ↓reduceIte]
      exact (ih (by omega) (by omega)).mpr (fun j hj => hall j (by omega))

private theorem odinStringMatchAt_eq_extract_beq (s sub : OdinString) (i : Nat)
    (hle : i + sub.size ≤ s.size) :
    odinStringMatchAt s sub i sub.size = (s.extract i (i + sub.size) == sub) := by
  apply Bool.eq_iff_iff.mpr
  rw [odinStringMatchAt_iff s sub i sub.size hle (Nat.le_refl _), beq_iff_eq]
  have hsz : (s.extract i (i + sub.size)).size = sub.size := by
    rw [Array.size_extract]; omega
  constructor
  · intro hall
    apply Array.ext
    · exact hsz
    · intro j hj1 hj2
      rw [Array.getElem_extract]
      exact hall j hj2
  · intro heq j hj
    have hget := congrArg (fun a : Array UInt8 => a[j]?) heq
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hj, Array.getElem_extract] at hget
    exact Option.some.inj hget

private theorem odinStringIndexAux_eq_findSubstrAux (s sub : OdinString) (i rem : Nat)
    (hbound : i + rem + sub.size ≤ s.size + 1) :
    odinStringIndexAux s sub i rem =
      match findSubstrAux s sub i rem with
      | none => (-1 : I64)
      | some idx => Int64.ofInt (idx : Int) := by
  induction rem generalizing i with
  | zero => rfl
  | succ k ih =>
    unfold odinStringIndexAux findSubstrAux
    have hle : i + sub.size ≤ s.size := by omega
    simp only [hle, ↓reduceIte, odinStringMatchAt_eq_extract_beq s sub i hle]
    cases hEq : (s.extract i (i + sub.size) == sub)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)
    · simp only [↓reduceIte]; rfl

private theorem odinStringIndex_eq_findSubstr (s sub : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndex s sub =
      .ok (match findSubstr s sub with
           | none => (-1 : I64)
           | some idx => Int64.ofInt (idx : Int)) := by
  unfold odinStringIndex findSubstr
  have hnot : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  cases h0 : (sub.size == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : sub.size > s.size
    · simp only [hgt, ↓reduceIte]
    · simp only [hgt, ↓reduceIte]
      rw [odinStringIndexAux_eq_findSubstrAux _ _ _ _ (by omega)]
  · simp only [↓reduceIte]; rfl

private theorem findSubstrAux_some_props (s sub : OdinString) (i rem idx : Nat)
    (h : findSubstrAux s sub i rem = some idx) :
    i ≤ idx ∧ idx < i + rem ∧ s.extract idx (idx + sub.size) = sub := by
  induction rem generalizing i with
  | zero => unfold findSubstrAux at h; cases h
  | succ k ih =>
    unfold findSubstrAux at h
    cases hEq : (s.extract i (i + sub.size) == sub)
    · rw [hEq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have ⟨h1, h2, h3⟩ := ih (i + 1) h
      exact ⟨by omega, by omega, h3⟩
    · rw [hEq] at h; simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, by omega, beq_iff_eq.mp hEq⟩

private theorem findSubstr_some_bounds (s sub : OdinString) (idx : Nat)
    (h : findSubstr s sub = some idx) :
    idx + sub.size ≤ s.size ∧ s.extract idx (idx + sub.size) = sub := by
  unfold findSubstr at h
  cases h0 : (sub.size == 0)
  · rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : sub.size > s.size
    · rw [ite_eq_left hgt] at h; cases h
    · rw [ite_eq_right hgt] at h
      have ⟨_, hlt, heq⟩ := findSubstrAux_some_props s sub 0 (s.size - sub.size + 1) idx h
      exact ⟨by omega, heq⟩
  · rw [h0] at h; simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    have hsub0 : sub.size = 0 := beq_iff_eq.mp h0
    refine ⟨by omega, ?_⟩
    apply Array.ext
    · simp [hsub0]
    · intro i hi _; simp [hsub0] at hi

private theorem odinStringConcatenate_two (a b : OdinString)
    (hsz : ((a.size + b.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate (#[a, b] : OdinSlice OdinString) = .ok (a ++ b) := by
  unfold odinStringConcatenate odinStringJoin
  have hsz2 : (#[a, b] : OdinSlice OdinString).size = 2 := rfl
  have hgt : (((#[a, b] : OdinSlice OdinString).size : Int) > i64MaxInt ||
                ((#[] : OdinString).size : Int) > i64MaxInt) = false := by
    rw [hsz2]; unfold i64MaxInt; decide
  have hne0 : ¬ ((#[a, b] : OdinSlice OdinString).size = 0) := by rw [hsz2]; omega
  simp only [hgt, hne0, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  have hloop : odinStringJoinLoop #[a, b] #[] 1 ((#[a, b] : OdinSlice OdinString)[0]'(by rw [hsz2]; omega)) = a ++ b := by
    have h0 : (#[a, b] : OdinSlice OdinString)[0]'(by rw [hsz2]; omega) = a := rfl
    have h1 : (#[a, b] : OdinSlice OdinString)[1]'(by rw [hsz2]; omega) = b := rfl
    rw [h0]
    unfold odinStringJoinLoop
    have hlt1 : 1 < (#[a, b] : OdinSlice OdinString).size := by rw [hsz2]; omega
    simp only [hlt1, ↓reduceDIte, h1]
    unfold odinStringJoinLoop
    have hlt2 : ¬ (2 < (#[a, b] : OdinSlice OdinString).size) := by rw [hsz2]; omega
    simp only [hlt2, ↓reduceDIte, Array.append_empty]
  rw [hloop]
  have hres_sz : (a ++ b).size = a.size + b.size := Array.size_append
  have hngt : ¬ (((a ++ b).size : Int) > i64MaxInt) := by rw [hres_sz]; omega
  simp only [hngt, ↓reduceIte]

private theorem odinStringConcatenate_three (a b c : OdinString)
    (hsz : ((a.size + b.size + c.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate (#[a, b, c] : OdinSlice OdinString) = .ok (a ++ b ++ c) := by
  unfold odinStringConcatenate odinStringJoin
  have hsz3 : (#[a, b, c] : OdinSlice OdinString).size = 3 := rfl
  have hgt : (((#[a, b, c] : OdinSlice OdinString).size : Int) > i64MaxInt ||
                ((#[] : OdinString).size : Int) > i64MaxInt) = false := by
    rw [hsz3]; unfold i64MaxInt; decide
  have hne0 : ¬ ((#[a, b, c] : OdinSlice OdinString).size = 0) := by rw [hsz3]; omega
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
  have hres_sz : (a ++ b ++ c).size = a.size + b.size + c.size := by simp only [Array.size_append]
  have hngt : ¬ (((a ++ b ++ c).size : Int) > i64MaxInt) := by rw [hres_sz]; omega
  simp only [hngt, ↓reduceIte]

private theorem array_extract_prefix {α : Type} (p q : Array α) :
    (p ++ q).extract 0 p.size = p := by
  apply Array.ext
  · simp [Array.size_extract, Array.size_append]
  · intro i h1 h2
    rw [Array.getElem_extract, Array.getElem_append_left (by omega)]
    congr 1; exact Nat.zero_add i

private theorem array_extract_suffix {α : Type} (p q : Array α) :
    (p ++ q).extract p.size (p ++ q).size = q := by
  apply Array.ext
  · simp [Array.size_extract, Array.size_append]
  · intro i h1 h2
    rw [Array.getElem_extract, Array.getElem_append_right (by omega)]
    congr 1; omega

/-! ## 1. `xml_escape` Proofs -/

private def xmlEscapeBody (s : OdinString) : I64 → OdinString → Result (LoopStep OdinString OdinString) :=
  fun (i : I64) (__bst_3 : OdinString) => do
    let mut b : OdinString := __bst_3
    let __sw_4 : U8 := (← sliceGet s i)
    if (__sw_4 == (38 : U8)) then do
      b := b ++ (#[(38 : U8), 97, 109, 112, 59] : OdinString)
    else if (__sw_4 == (60 : U8)) then do
      b := b ++ (#[(38 : U8), 108, 116, 59] : OdinString)
    else if (__sw_4 == (62 : U8)) then do
      b := b ++ (#[(38 : U8), 103, 116, 59] : OdinString)
    else if (__sw_4 == (34 : U8)) then do
      b := b ++ (#[(38 : U8), 113, 117, 111, 116, 59] : OdinString)
    else if (__sw_4 == (39 : U8)) then do
      b := b ++ (#[(38 : U8), 97, 112, 111, 115, 59] : OdinString)
    else do
      b := b.push (← sliceGet s i)
    return LoopStep.cont b

private theorem array_push_eq_append_singleton {α : Type} (a : Array α) (x : α) :
    a.push x = a ++ #[x] := by
  apply Array.ext
  · simp [Array.size_push, Array.size_append]
  · intro i h1 h2
    by_cases hlt : i < a.size
    · rw [Array.getElem_push_lt hlt, Array.getElem_append_left hlt]
    · have heq : i = a.size := by simp [Array.size_push] at h1; omega
      subst heq
      rw [Array.getElem_push_eq, Array.getElem_append_right (Nat.le_refl _)]
      simp

private theorem rangeLoopNat_xml_escape (s : OdinString) (cur rem : Nat) (acc : OdinString)
    (hbound : cur + rem = s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    rangeLoopNat (cur : Int) rem acc (xmlEscapeBody s) =
      .ok (.done (xmlEscapeAux s cur acc rem)) := by
  induction rem generalizing cur acc with
  | zero => rfl
  | succ k ih =>
    unfold rangeLoopNat xmlEscapeAux
    have hcur_lt : cur < s.size := by omega
    have hto : (Int64.ofInt (cur : Int)).toInt = (cur : Int) := int64_toInt_ofInt_nat (by omega)
    simp only [hcur_lt, ↓reduceDIte]
    have hstep : xmlEscapeBody s (Int64.ofInt (cur : Int)) acc =
        .ok (.cont (acc ++ xmlEscapeByte (s[cur]'hcur_lt))) := by
      unfold xmlEscapeBody xmlEscapeByte
      rw [sliceGet_of_lt hto hcur_lt, result_bind_ok]
      dsimp only
      by_cases h38 : (s[cur]'hcur_lt == (38 : U8)) = true
      · rw [ite_eq_left h38, ite_eq_left h38]; rfl
      · rw [ite_eq_right h38, ite_eq_right h38]
        by_cases h60 : (s[cur]'hcur_lt == (60 : U8)) = true
        · rw [ite_eq_left h60, ite_eq_left h60]; rfl
        · rw [ite_eq_right h60, ite_eq_right h60]
          by_cases h62 : (s[cur]'hcur_lt == (62 : U8)) = true
          · rw [ite_eq_left h62, ite_eq_left h62]; rfl
          · rw [ite_eq_right h62, ite_eq_right h62]
            by_cases h34 : (s[cur]'hcur_lt == (34 : U8)) = true
            · rw [ite_eq_left h34, ite_eq_left h34]; rfl
            · rw [ite_eq_right h34, ite_eq_right h34]
              by_cases h39 : (s[cur]'hcur_lt == (39 : U8)) = true
              · rw [ite_eq_left h39, ite_eq_left h39]; rfl
              · rw [ite_eq_right h39, ite_eq_right h39]
                rw [result_bind_ok, array_push_eq_append_singleton]
                rfl
    rw [hstep, result_bind_ok]
    have hcast : (cur : Int) + 1 = ((cur + 1 : Nat) : Int) := by omega
    rw [hcast]
    exact ih (cur + 1) (acc ++ xmlEscapeByte (s[cur]'hcur_lt)) (by omega)

/-- Exact functional specification of `xml_escape`. -/
theorem xml_escape_spec (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    xml_escape s = .ok (xmlEscapeSpec s) := by
  have hrew : xml_escape s = (do
      let mut b : OdinString := #[]
      match ← rangeLoop (0 : I64) (← sliceLen s) b (xmlEscapeBody s) with
      | .ret r => return r
      | .done b' => b := b'
      return b) := rfl
  rw [hrew, sliceLen_of_size_le hmax, result_bind_ok]
  unfold rangeLoop
  have hto : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat hmax
  have h0 : (0 : I64).toInt = 0 := rfl
  by_cases hsz0 : s.size = 0
  · have hle : ¬((0 : I64).toInt < (Int64.ofInt (s.size : Int)).toInt) := by omega
    rw [h0] at hle ⊢
    simp only [hle, ↓reduceIte, result_bind_ok]
    unfold xmlEscapeSpec
    rw [hsz0]
    rfl
  · have hgt : (0 : I64).toInt < (Int64.ofInt (s.size : Int)).toInt := by omega
    rw [h0] at hgt ⊢
    simp only [hgt, ↓reduceIte]
    have hsteps : ((Int64.ofInt (s.size : Int)).toInt - 0).toNat = s.size := by omega
    rw [hsteps]
    have hloop := rangeLoopNat_xml_escape s 0 s.size #[] (by omega) hmax
    have h0' : ((0 : Nat) : Int) = 0 := rfl
    rw [h0'] at hloop
    rw [hloop, result_bind_ok]
    rfl

private theorem xmlEscapeByte_size_bounds (b : U8) :
    1 ≤ (xmlEscapeByte b).size ∧ (xmlEscapeByte b).size ≤ 6 := by
  unfold xmlEscapeByte
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · split
          · decide
          · simp

private theorem xmlEscapeAux_size_bounds (s : OdinString) (cur rem : Nat) (acc : OdinString)
    (hbound : cur + rem = s.size) :
    acc.size + rem ≤ (xmlEscapeAux s cur acc rem).size ∧
    (xmlEscapeAux s cur acc rem).size ≤ acc.size + 6 * rem := by
  induction rem generalizing cur acc with
  | zero =>
    unfold xmlEscapeAux
    omega
  | succ k ih =>
    unfold xmlEscapeAux
    have hc : cur < s.size := by omega
    simp only [hc, ↓reduceDIte]
    have ⟨hlo, hhi⟩ := xmlEscapeByte_size_bounds (s[cur]'hc)
    have ⟨ih1, ih2⟩ := ih (cur + 1) (acc ++ xmlEscapeByte (s[cur]'hc)) (by omega)
    rw [Array.size_append] at ih1 ih2
    omega

/-- Tight size bounds for `xml_escape`: `s.size ≤ out.size ≤ 6 * s.size`. -/
theorem xml_escape_size_bounds (s out : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt)
    (h : xml_escape s = .ok out) :
    s.size ≤ out.size ∧ out.size ≤ 6 * s.size := by
  rw [xml_escape_spec s hmax] at h
  have hout : out = xmlEscapeSpec s := (Result.ok.inj h).symm
  rw [hout]
  unfold xmlEscapeSpec
  have ⟨h1, h2⟩ := xmlEscapeAux_size_bounds s 0 s.size #[] (by omega)
  have h0 : (#[] : OdinString).size = 0 := rfl
  omega

private def noRawSpecialAll (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < s.size then
      let b := s[i]'h
      if b != (60 : U8) && b != (62 : U8) && b != (34 : U8) && b != (39 : U8) then
        noRawSpecialAll s (i + 1) rem
      else false
    else true

private theorem noRawSpecialAll_sound (s : OdinString) (i rem : Nat) (hbound : i + rem = s.size)
    (h : noRawSpecialAll s i rem = true) :
    ∀ j (hj : j < s.size), i ≤ j →
      s[j]'hj ≠ (60 : U8) ∧ s[j]'hj ≠ (62 : U8) ∧ s[j]'hj ≠ (34 : U8) ∧ s[j]'hj ≠ (39 : U8) := by
  induction rem generalizing i with
  | zero => intro j hj hle; omega
  | succ k ih =>
    unfold noRawSpecialAll at h
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte] at h
    cases hc : ((s[i]'hi != (60 : U8)) && (s[i]'hi != (62 : U8)) && (s[i]'hi != (34 : U8)) && (s[i]'hi != (39 : U8)))
    · rw [hc] at h; simp at h
    · rw [hc] at h; simp only [↓reduceIte] at h
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      intro j hj hle
      by_cases hji : j = i
      · subst hji; exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
      · exact ih (i + 1) (by omega) h j hj (by omega)

private theorem xmlEscapeByte_no_raw_special (b : U8) :
    ∀ i (hi : i < (xmlEscapeByte b).size),
      (xmlEscapeByte b)[i]'hi ≠ (60 : U8) ∧
      (xmlEscapeByte b)[i]'hi ≠ (62 : U8) ∧
      (xmlEscapeByte b)[i]'hi ≠ (34 : U8) ∧
      (xmlEscapeByte b)[i]'hi ≠ (39 : U8) := by
  unfold xmlEscapeByte
  by_cases h38 : (b == (38 : U8)) = true
  · rw [ite_eq_left h38]; exact fun i hi => noRawSpecialAll_sound _ 0 5 rfl rfl i hi (Nat.zero_le _)
  · rw [ite_eq_right h38]
    by_cases h60 : (b == (60 : U8)) = true
    · rw [ite_eq_left h60]; exact fun i hi => noRawSpecialAll_sound _ 0 4 rfl rfl i hi (Nat.zero_le _)
    · rw [ite_eq_right h60]
      by_cases h62 : (b == (62 : U8)) = true
      · rw [ite_eq_left h62]; exact fun i hi => noRawSpecialAll_sound _ 0 4 rfl rfl i hi (Nat.zero_le _)
      · rw [ite_eq_right h62]
        by_cases h34 : (b == (34 : U8)) = true
        · rw [ite_eq_left h34]; exact fun i hi => noRawSpecialAll_sound _ 0 6 rfl rfl i hi (Nat.zero_le _)
        · rw [ite_eq_right h34]
          by_cases h39 : (b == (39 : U8)) = true
          · rw [ite_eq_left h39]; exact fun i hi => noRawSpecialAll_sound _ 0 6 rfl rfl i hi (Nat.zero_le _)
          · rw [ite_eq_right h39]
            intro i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            have hget : (#[b] : OdinString)[0]'(by simp) = b := rfl
            rw [hget]
            exact ⟨beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h60),
                   beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h62),
                   beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h34),
                   beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h39)⟩

private theorem xmlEscapeAux_no_raw_special (s : OdinString) (cur rem : Nat) (acc : OdinString)
    (hbound : cur + rem = s.size)
    (hacc : ∀ i (hi : i < acc.size),
      acc[i]'hi ≠ (60 : U8) ∧ acc[i]'hi ≠ (62 : U8) ∧ acc[i]'hi ≠ (34 : U8) ∧ acc[i]'hi ≠ (39 : U8)) :
    ∀ i (hi : i < (xmlEscapeAux s cur acc rem).size),
      (xmlEscapeAux s cur acc rem)[i]'hi ≠ (60 : U8) ∧
      (xmlEscapeAux s cur acc rem)[i]'hi ≠ (62 : U8) ∧
      (xmlEscapeAux s cur acc rem)[i]'hi ≠ (34 : U8) ∧
      (xmlEscapeAux s cur acc rem)[i]'hi ≠ (39 : U8) := by
  induction rem generalizing cur acc with
  | zero => exact hacc
  | succ k ih =>
    unfold xmlEscapeAux
    have hc : cur < s.size := by omega
    simp only [hc, ↓reduceDIte]
    apply ih (cur + 1) (acc ++ xmlEscapeByte (s[cur]'hc)) (by omega)
    intro i hi
    by_cases hlt : i < acc.size
    · rw [Array.getElem_append_left hlt]
      exact hacc i hlt
    · rw [Array.getElem_append_right (by omega)]
      exact xmlEscapeByte_no_raw_special (s[cur]'hc) (i - acc.size) (by rw [Array.size_append] at hi; omega)

/-- Output safety of `xml_escape`: never emits raw `<`, `>`, `"`, or `'`. -/
theorem xml_escape_no_raw_special (s out : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt)
    (h : xml_escape s = .ok out) :
    ∀ i (hi : i < out.size),
      out[i]'hi ≠ (60 : U8) ∧ out[i]'hi ≠ (62 : U8) ∧ out[i]'hi ≠ (34 : U8) ∧ out[i]'hi ≠ (39 : U8) := by
  rw [xml_escape_spec s hmax] at h
  have hout : out = xmlEscapeSpec s := (Result.ok.inj h).symm
  rw [hout]
  unfold xmlEscapeSpec
  exact xmlEscapeAux_no_raw_special s 0 s.size #[] (by omega) (fun i hi => by simp at hi)

private theorem xmlEscapeAux_plain_id (s : OdinString) (cur rem : Nat) (acc : OdinString)
    (hbound : cur + rem = s.size)
    (hplain : ∀ j (hj : j < s.size), cur ≤ j → isXmlSpecialByte (s[j]'hj) = false) :
    xmlEscapeAux s cur acc rem = acc ++ s.extract cur s.size := by
  induction rem generalizing cur acc with
  | zero =>
    unfold xmlEscapeAux
    apply Array.ext
    · simp [Array.size_append, Array.size_extract]; omega
    · intro i h1 h2
      rw [Array.getElem_append_left h1]
  | succ k ih =>
    unfold xmlEscapeAux
    have hc : cur < s.size := by omega
    simp only [hc, ↓reduceDIte]
    have hsp := hplain cur hc (Nat.le_refl _)
    unfold isXmlSpecialByte at hsp
    simp only [Bool.or_eq_false_iff] at hsp
    have hbyte : xmlEscapeByte (s[cur]'hc) = #[s[cur]'hc] := by
      unfold xmlEscapeByte
      simp [hsp.1.1.1.1, hsp.1.1.1.2, hsp.1.1.2, hsp.1.2, hsp.2]
    rw [hbyte, ih (cur + 1) (acc ++ #[s[cur]'hc]) (by omega) (fun j hj hge => hplain j hj (by omega))]
    rw [Array.append_assoc]
    congr 1
    apply Array.ext
    · simp [Array.size_append, Array.size_extract]; omega
    · intro i h1 h2
      rw [Array.getElem_extract]
      by_cases hi0 : i = 0
      · subst hi0
        have hlt1 : 0 < (#[s[cur]'hc] : OdinString).size := by simp
        rw [Array.getElem_append_left hlt1]
        simp
      · rw [Array.getElem_append_right (by simp; omega)]
        have hsz1 : (#[s[cur]'hc] : OdinString).size = 1 := rfl
        simp only [hsz1]
        rw [Array.getElem_extract]
        congr 1; omega

/-- Identity of `xml_escape` on inputs containing no XML special bytes (`& < > " '`). -/
theorem xml_escape_plain_identity (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt)
    (hplain : ∀ i (hi : i < s.size), isXmlSpecialByte (s[i]'hi) = false) :
    xml_escape s = .ok s := by
  rw [xml_escape_spec s hmax]
  unfold xmlEscapeSpec
  rw [xmlEscapeAux_plain_id s 0 s.size #[] (by omega) (fun j hj _ => hplain j hj)]
  simp only [Array.empty_append]
  have hself : s.extract 0 s.size = s := Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
  rw [hself]

/-! ## 2. `scan_tag` Exactness, Termination, Self-Closing, and Open/Close Proofs -/

private abbrev ScanSt := OdinString × OdinString × OdinString
private abbrev ScanRet := OdinString × OdinBool

private def scanTagCond : ScanSt → Result Bool :=
  fun st => do
    let (_, cur, _) := st
    pure ((← sliceLen cur) > (0 : I64))

private def scanTagStep : ScanSt → Result (LoopStep ScanSt ScanRet) :=
  fun st => do
    let (close, cur, open_) := st
    let mut close := close
    let mut cur := cur
    let mut open_ := open_
    let i ← odinStringIndex cur open_
    if i < (0 : I64) then
      return LoopStep.ret (#[], false)
    cur := (← sliceSub cur (i + (← sliceLen open_)) (← sliceLen cur))
    if (← sliceLen cur) == (0 : I64) then
      return LoopStep.ret (#[], false)
    if (← (if (← (if (← sliceGet cur (0 : I64)) == (47 : U8) then (do pure (decide ((← sliceLen cur) > (1 : I64)))) else pure false)) then (do pure ((← sliceGet cur (1 : I64)) == (62 : U8))) else pure false)) then
      return LoopStep.ret (#[], true)
    if (← (if (← (if (← (if (← (if (← sliceGet cur (0 : I64)) != (62 : U8) then (do pure ((← sliceGet cur (0 : I64)) != (32 : U8))) else pure false)) then (do pure ((← sliceGet cur (0 : I64)) != (9 : U8))) else pure false)) then (do pure ((← sliceGet cur (0 : I64)) != (13 : U8))) else pure false)) then (do pure ((← sliceGet cur (0 : I64)) != (10 : U8))) else pure false)) then
      return LoopStep.cont (close, cur, open_)
    let gt ← odinStringIndexByte cur (62 : U8)
    if gt < (0 : I64) then
      return LoopStep.ret (#[], false)
    if (← (if gt > (0 : I64) then (do pure ((← sliceGet cur (gt - (1 : I64))) == (47 : U8))) else pure false)) then
      return LoopStep.ret (#[], true)
    let body ← sliceSub cur (gt + (1 : I64)) (← sliceLen cur)
    let ci ← odinStringIndex body close
    if ci >= (0 : I64) then
      return LoopStep.ret (← sliceSub body (0 : I64) ci, true)
    return LoopStep.ret (#[], false)

private theorem scanTagLoop_eq_spec (fuel : Nat) (open_ close cur : OdinString)
    (hopen_pos : 0 < open_.size)
    (hopen_max : (open_.size : Int) ≤ i64MaxInt)
    (hcur_max : (cur.size : Int) ≤ i64MaxInt)
    (hfuel : cur.size + 1 ≤ fuel) :
    (do
      let lo ← whileLoop fuel scanTagCond scanTagStep (close, cur, open_)
      match lo with
      | .ret r => pure r
      | .done _ => pure (#[], false)) =
    .ok (scanTagLoopSpec open_ close cur fuel) := by
  induction fuel generalizing cur with
  | zero => omega
  | succ k ih =>
    rw [whileLoop_succ]
    conv => rhs; unfold scanTagLoopSpec
    by_cases hc0 : cur.size = 0
    · have hnot : ¬(Int64.ofInt (cur.size : Int) > (0 : I64)) := by rw [hc0]; decide
      have hcond_f : scanTagCond (close, cur, open_) = .ok false := by
        unfold scanTagCond; dsimp only; rw [sliceLen_of_size_le hcur_max, result_bind_ok, decide_eq_false hnot]; rfl
      rw [hcond_f, result_bind_ok]
      simp only [Bool.not_false, hc0, beq_self_eq_true, result_pure_eq, result_bind_ok, ↓reduceIte]
    · have hcur_to : (Int64.ofInt (cur.size : Int)).toInt = (cur.size : Int) := int64_toInt_ofInt_nat hcur_max
      have hpos : Int64.ofInt (cur.size : Int) > (0 : I64) :=
        Int64.lt_iff_toInt_lt.mpr (by have h0 : (0 : I64).toInt = 0 := rfl; omega)
      have hcond_t : scanTagCond (close, cur, open_) = .ok true := by
        unfold scanTagCond; dsimp only; rw [sliceLen_of_size_le hcur_max, result_bind_ok, decide_eq_true hpos]; rfl
      have hne0 : (cur.size == 0) = false := beq_eq_false_iff_ne.mpr hc0
      rw [hcond_t, result_bind_ok]
      simp only [Bool.not_true, hne0, Bool.false_eq_true, ↓reduceIte]
      unfold scanTagStep
      dsimp only
      rw [odinStringIndex_eq_findSubstr cur open_ hcur_max, result_bind_ok]
      cases hfi : findSubstr cur open_ with
      | none =>
        have hlt0 : ((-1 : I64) < (0 : I64)) := by decide
        simp only [hlt0, ↓reduceIte, result_pure_eq, result_bind_ok]
      | some i =>
        have ⟨hi_bd, _⟩ := findSubstr_some_bounds cur open_ i hfi
        have hi_to : (Int64.ofInt (i : Int)).toInt = (i : Int) := int64_toInt_ofInt_nat (by omega)
        have hnot_neg : ¬(Int64.ofInt (i : Int) < (0 : I64)) := by
          intro h; have h' := Int64.lt_iff_toInt_lt.mp h; have h0 : (0 : I64).toInt = 0 := rfl; omega
        simp only [hnot_neg, ↓reduceIte]
        rw [sliceLen_of_size_le hopen_max, result_bind_ok, sliceLen_of_size_le hcur_max, result_bind_ok]
        have hi_add : Int64.ofInt (i : Int) + Int64.ofInt (open_.size : Int) = Int64.ofInt ((i + open_.size : Nat) : Int) :=
          int64_add_ofNat (by omega)
        rw [hi_add, sliceSub_of_nat (lo := i + open_.size) (hi := cur.size) (by omega) (Nat.le_refl _) hcur_max, result_bind_ok]
        generalize hcur1_def : cur.extract (i + open_.size) cur.size = cur1
        have hc1_sz : cur1.size = cur.size - (i + open_.size) := by rw [← hcur1_def, Array.size_extract]; omega
        have hc1_max : (cur1.size : Int) ≤ i64MaxInt := by omega
        have hc1_to : (Int64.ofInt (cur1.size : Int)).toInt = (cur1.size : Int) := int64_toInt_ofInt_nat hc1_max
        unfold scanTagAfterOpen
        rw [sliceLen_of_size_le hc1_max, result_bind_ok]
        by_cases h0 : 0 < cur1.size
        · have hc1_ne0 : (Int64.ofInt (cur1.size : Int) == (0 : I64)) = false := by
            apply beq_eq_false_iff_ne.mpr
            intro heq; have hto := congrArg Int64.toInt heq; have hz : (0 : I64).toInt = 0 := rfl; omega
          rw [dite_eq_left h0]
          simp only [hc1_ne0, Bool.false_eq_true, ↓reduceIte]
          rw [sliceGet_of_lt (idx := 0) (by decide) h0, result_bind_ok]
          generalize hc0_def : cur1[0]'h0 = c0
          have hself_step :
              (if (c0 == (47 : U8)) = true then do
                 let __do_lift ← Result.ok (Int64.ofInt (cur1.size : Int))
                 pure (decide (__do_lift > (1 : I64)))
               else pure false) =
              .ok (c0 == (47 : U8) && decide (1 < cur1.size)) := by
            cases h47 : (c0 == (47 : U8))
            · simp
            · simp only [Bool.true_and, ↓reduceIte, result_bind_ok, result_pure_eq]
              congr 1
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq, GT.gt, Int64.lt_iff_toInt_lt, hc1_to]
              have c1 : (1 : I64).toInt = 1 := rfl; omega
          rw [hself_step, result_bind_ok]
          have hself_step2 :
              (if (c0 == (47 : U8) && decide (1 < cur1.size)) = true then do
                 let __do_lift ← sliceGet cur1 (1 : I64)
                 pure (__do_lift == (62 : U8))
               else pure false) =
              .ok (c0 == (47 : U8) && (if h1 : 1 < cur1.size then cur1[1]'h1 == (62 : U8) else false)) := by
            by_cases h1 : 1 < cur1.size
            · simp only [h1, decide_true, Bool.and_true, ↓reduceDIte]
              cases h47 : (c0 == (47 : U8))
              · simp [result_pure_eq]
              · simp only [↓reduceIte]
                rw [sliceGet_of_lt (idx := 1) (by decide) h1, result_bind_ok]; rfl
            · simp only [h1, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]; rfl
          rw [hself_step2, result_bind_ok]
          by_cases hsc : (c0 == (47 : U8) && (if h1 : 1 < cur1.size then cur1[1]'h1 == (62 : U8) else false)) = true
          · rw [ite_eq_left hsc, ite_eq_left hsc]; rfl
          · rw [ite_eq_right hsc, ite_eq_right hsc]
            rw [result_bind_ok]
            have hd1 : (if (c0 != (62 : U8)) = true then do let x ← Result.ok c0; pure (x != (32 : U8)) else pure false) =
                .ok (c0 != (62 : U8) && c0 != (32 : U8)) := by cases (c0 != (62 : U8)) <;> rfl
            have hd2 : (if (c0 != (62 : U8) && c0 != (32 : U8)) = true then do let x ← Result.ok c0; pure (x != (9 : U8)) else pure false) =
                .ok (c0 != (62 : U8) && c0 != (32 : U8) && c0 != (9 : U8)) := by cases (c0 != (62 : U8) && c0 != (32 : U8)) <;> rfl
            have hd3 : (if (c0 != (62 : U8) && c0 != (32 : U8) && c0 != (9 : U8)) = true then do let x ← Result.ok c0; pure (x != (13 : U8)) else pure false) =
                .ok (c0 != (62 : U8) && c0 != (32 : U8) && c0 != (9 : U8) && c0 != (13 : U8)) := by cases (c0 != (62 : U8) && c0 != (32 : U8) && c0 != (9 : U8)) <;> rfl
            have hd4 : (if (c0 != (62 : U8) && c0 != (32 : U8) && c0 != (9 : U8) && c0 != (13 : U8)) = true then do let x ← Result.ok c0; pure (x != (10 : U8)) else pure false) =
                .ok (c0 != (62 : U8) && c0 != (32 : U8) && c0 != (9 : U8) && c0 != (13 : U8) && c0 != (10 : U8)) := by cases (c0 != (62 : U8) && c0 != (32 : U8) && c0 != (9 : U8) && c0 != (13 : U8)) <;> rfl
            rw [hd1, result_bind_ok, hd2, result_bind_ok, hd3, result_bind_ok, hd4, result_bind_ok]
            by_cases hbad : (c0 != (62 : U8) && c0 != (32 : U8) && c0 != (9 : U8) && c0 != (13 : U8) && c0 != (10 : U8)) = true
            · rw [ite_eq_left hbad, ite_eq_left hbad, result_pure_eq, result_bind_ok]
              exact ih cur1 hc1_max (by omega)
            · rw [ite_eq_right hbad, ite_eq_right hbad]
              rw [odinStringIndexByte_eq_findByte cur1 (62 : U8) hc1_max, result_bind_ok]
              cases hgt_fb : findByte cur1 (62 : U8) with
              | none =>
                have hlt0 : ((-1 : I64) < (0 : I64)) := by decide
                simp only [hlt0, ↓reduceIte, result_pure_eq, result_bind_ok]
              | some gt =>
                dsimp only
                have ⟨_, hgt_lt, _⟩ := findByteAux_some_props cur1 (62 : U8) 0 cur1.size gt (by omega) hgt_fb
                have hgt_to : (Int64.ofInt (gt : Int)).toInt = (gt : Int) := int64_toInt_ofInt_nat (by omega)
                have hgt_notneg : ¬(Int64.ofInt (gt : Int) < (0 : I64)) := by
                  intro h; have h' := Int64.lt_iff_toInt_lt.mp h; have hz : (0 : I64).toInt = 0 := rfl; omega
                simp only [hgt_notneg, ↓reduceIte]
                have hbody_rest :
                    (do
                      let __do_lift ← Result.ok (Int64.ofInt (cur1.size : Int))
                      let body ← sliceSub cur1 (Int64.ofInt (gt : Int) + (1 : I64)) __do_lift
                      let ci ← odinStringIndex body close
                      if ci >= (0 : I64) then do
                        let __do_lift ← sliceSub body (0 : I64) ci
                        pure (@LoopStep.ret ScanSt ScanRet (__do_lift, true))
                      else pure (@LoopStep.ret ScanSt ScanRet (#[], false))) =
                    .ok (@LoopStep.ret ScanSt ScanRet
                          (let body := cur1.extract (gt + 1) cur1.size
                           match findSubstr body close with
                           | some ci => (body.extract 0 ci, true)
                           | none => (#[], false))) := by
                  rw [result_bind_ok]
                  have hgt1 : Int64.ofInt (gt : Int) + (1 : I64) = Int64.ofInt ((gt + 1 : Nat) : Int) :=
                    int64_add_ofNat (a := gt) (b := 1) (by omega)
                  rw [hgt1, sliceSub_of_nat (lo := gt + 1) (hi := cur1.size) (by omega) (Nat.le_refl _) hc1_max, result_bind_ok]
                  generalize hbd_def : cur1.extract (gt + 1) cur1.size = body
                  have hbd_sz : body.size = cur1.size - (gt + 1) := by rw [← hbd_def, Array.size_extract]; omega
                  have hbd_max : (body.size : Int) ≤ i64MaxInt := by omega
                  rw [odinStringIndex_eq_findSubstr body close hbd_max, result_bind_ok]
                  cases hci : findSubstr body close with
                  | none =>
                    have hnge : ¬((-1 : I64) ≥ (0 : I64)) := by decide
                    simp only [hnge, hci, ↓reduceIte, result_pure_eq]
                  | some ci =>
                    have ⟨hci_bd, _⟩ := findSubstr_some_bounds body close ci hci
                    have hci_to : (Int64.ofInt (ci : Int)).toInt = (ci : Int) := int64_toInt_ofInt_nat (by omega)
                    have hci_ge : Int64.ofInt (ci : Int) ≥ (0 : I64) :=
                      Int64.le_iff_toInt_le.mpr (by have hz : (0 : I64).toInt = 0 := rfl; omega)
                    simp only [hci_ge, hci, ↓reduceIte]
                    have hsub0 : sliceSub body (0 : I64) (Int64.ofInt (ci : Int)) = .ok (body.extract 0 ci) :=
                      sliceSub_of_nat (lo := 0) (hi := ci) (Nat.zero_le _) (by omega) hbd_max
                    rw [hsub0, result_bind_ok]; rfl
                by_cases hgt0 : 0 < gt
                · have hgt_pos : Int64.ofInt (gt : Int) > (0 : I64) :=
                    Int64.lt_iff_toInt_lt.mpr (by have hz : (0 : I64).toInt = 0 := rfl; omega)
                  have hgt_cond : 0 < gt ∧ gt - 1 < cur1.size := ⟨hgt0, by omega⟩
                  rw [dite_eq_left hgt_cond, ite_eq_left hgt_pos]
                  have hsub1 : Int64.ofInt (gt : Int) - (1 : I64) = Int64.ofInt ((gt - 1 : Nat) : Int) :=
                    int64_sub_ofNat (a := gt) (b := 1) (by omega) (by omega)
                  have hsub1_to : (Int64.ofInt ((gt - 1 : Nat) : Int)).toInt = ((gt - 1 : Nat) : Int) :=
                    int64_toInt_ofInt_nat (by omega)
                  rw [hsub1, sliceGet_of_lt hsub1_to (by omega), result_bind_ok, result_pure_eq, result_bind_ok]
                  cases h47 : (cur1[gt - 1]'(by omega) == (47 : U8))
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hbody_rest]; rfl
                  · simp only [↓reduceIte, result_pure_eq, result_bind_ok]
                · have hgt_notpos : ¬(Int64.ofInt (gt : Int) > (0 : I64)) := by
                    intro h; have h' := Int64.lt_iff_toInt_lt.mp h; have hz : (0 : I64).toInt = 0 := rfl; omega
                  have hgt_ncond : ¬(0 < gt ∧ gt - 1 < cur1.size) := by omega
                  rw [dite_eq_right hgt_ncond, ite_eq_right hgt_notpos, result_pure_eq, result_bind_ok]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hbody_rest]; rfl
        · have hc1_eq0 : cur1.size = 0 := by omega
          have hc1_beq0 : (Int64.ofInt (cur1.size : Int) == (0 : I64)) = true := by rw [hc1_eq0]; rfl
          rw [dite_eq_right h0]
          simp only [hc1_beq0, ↓reduceIte, result_pure_eq, result_bind_ok]

/-- Exact functional specification of `scan_tag`. -/
theorem scan_tag_exact (fuel : Nat) (src tag : OdinString)
    (hmax : ((src.size + tag.size + 3 : Nat) : Int) ≤ i64MaxInt)
    (hfuel : src.size + 1 ≤ fuel) :
    scan_tag fuel src tag = .ok (scanTagSpec src tag fuel) := by
  have hrew : scan_tag fuel src tag = (do
      let open_ ← odinStringConcatenate (#[(#[(60 : U8)] : OdinString), tag] : OdinSlice OdinString)
      let close ← odinStringConcatenate (#[(#[(60 : U8), 47] : OdinString), tag, (#[(62 : U8)] : OdinString)] : OdinSlice OdinString)
      let lo ← whileLoop fuel scanTagCond scanTagStep (close, src, open_)
      match lo with
      | .ret r => pure r
      | .done _ => pure (#[], false)) := rfl
  rw [hrew]
  have h1 : (#[(60 : U8)] : OdinString).size = 1 := rfl
  have h2 : (#[(60 : U8), 47] : OdinString).size = 2 := rfl
  have h3 : (#[(62 : U8)] : OdinString).size = 1 := rfl
  rw [odinStringConcatenate_two _ _ (by rw [h1]; omega), result_bind_ok]
  rw [odinStringConcatenate_three _ _ _ (by rw [h2, h3]; omega), result_bind_ok]
  have hop_sz : (scanTagOpen tag).size = 1 + tag.size := by
    unfold scanTagOpen; rw [Array.size_append, h1]
  exact scanTagLoop_eq_spec fuel (scanTagOpen tag) (scanTagClose tag) src
    (by omega) (by omega) (by omega) hfuel

private theorem scanTagLoopSpec_bounds (open_ close cur : OdinString) (fuel : Nat)
    (hopen_pos : 0 < open_.size) :
    let r := scanTagLoopSpec open_ close cur fuel
    r.1.size ≤ cur.size ∧ (r.2 = false → r.1 = #[]) := by
  induction fuel generalizing cur with
  | zero => exact ⟨Nat.zero_le _, fun _ => rfl⟩
  | succ k ih =>
    unfold scanTagLoopSpec
    by_cases hc0 : cur.size = 0
    · simp [hc0]
    · have hne0 : (cur.size == 0) = false := beq_eq_false_iff_ne.mpr hc0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      cases hfi : findSubstr cur open_ with
      | none => exact ⟨Nat.zero_le _, fun _ => rfl⟩
      | some i =>
        dsimp only
        have ⟨hi_bd, _⟩ := findSubstr_some_bounds cur open_ i hfi
        generalize hcur1_def : cur.extract (i + open_.size) cur.size = cur1
        have hc1_sz : cur1.size = cur.size - (i + open_.size) := by rw [← hcur1_def, Array.size_extract]; omega
        unfold scanTagAfterOpen
        by_cases h0 : 0 < cur1.size
        · rw [dite_eq_left h0]; dsimp only
          by_cases hsc : (cur1[0]'h0 == (47 : U8) && (if h1 : 1 < cur1.size then cur1[1]'h1 == (62 : U8) else false)) = true
          · rw [ite_eq_left hsc]; exact ⟨Nat.zero_le _, fun h => by cases h⟩
          · rw [ite_eq_right hsc]
            by_cases hbad : (cur1[0]'h0 != (62 : U8) && cur1[0]'h0 != (32 : U8) && cur1[0]'h0 != (9 : U8) && cur1[0]'h0 != (13 : U8) && cur1[0]'h0 != (10 : U8)) = true
            · rw [ite_eq_left hbad]
              have ⟨hsz, hfl⟩ := ih cur1
              exact ⟨by omega, hfl⟩
            · rw [ite_eq_right hbad]
              cases hgt_fb : findByte cur1 (62 : U8) with
              | none => exact ⟨Nat.zero_le _, fun _ => rfl⟩
              | some gt =>
                dsimp only
                have hbody_bd :
                    let body := cur1.extract (gt + 1) cur1.size
                    let r := match findSubstr body close with
                      | some ci => (body.extract 0 ci, true)
                      | none => (#[], false)
                    r.1.size ≤ cur.size ∧ (r.2 = false → r.1 = #[]) := by
                  dsimp only
                  cases hci : findSubstr (cur1.extract (gt + 1) cur1.size) close with
                  | none => exact ⟨Nat.zero_le _, fun _ => rfl⟩
                  | some ci =>
                    refine ⟨?_, fun h => by cases h⟩
                    simp only [Array.size_extract]
                    omega
                by_cases hgt : 0 < gt ∧ gt - 1 < cur1.size
                · rw [dite_eq_left hgt]
                  by_cases h47 : (cur1[gt - 1]'hgt.2 == (47 : U8)) = true
                  · rw [ite_eq_left h47]; exact ⟨Nat.zero_le _, fun h => by cases h⟩
                  · rw [ite_eq_right h47]; exact hbody_bd
                · rw [dite_eq_right hgt]; exact hbody_bd
        · rw [dite_eq_right h0]; exact ⟨Nat.zero_le _, fun _ => rfl⟩

/-- Universal UB-freedom, termination, and output size bound for `scan_tag`. -/
theorem scan_tag_terminates_and_bounds (fuel : Nat) (src tag : OdinString)
    (hmax : ((src.size + tag.size + 3 : Nat) : Int) ≤ i64MaxInt)
    (hfuel : src.size + 1 ≤ fuel) :
    ∃ inner ok,
      scan_tag fuel src tag = .ok (inner, ok) ∧
      inner.size ≤ src.size ∧
      (ok = false → inner = #[]) := by
  have heq := scan_tag_exact fuel src tag hmax hfuel
  have hopen_pos : 0 < (scanTagOpen tag).size := by unfold scanTagOpen; simp [Array.size_append]; omega
  have hbd := scanTagLoopSpec_bounds (scanTagOpen tag) (scanTagClose tag) src fuel hopen_pos
  unfold scanTagSpec at heq
  cases h : scanTagLoopSpec (scanTagOpen tag) (scanTagClose tag) src fuel with
  | mk inner ok =>
    rw [h] at heq hbd
    exact ⟨inner, ok, heq, hbd.1, hbd.2⟩

/-- Exact extraction of any self-closing tag `<tag/>after`. -/
theorem scan_tag_self_closing (fuel : Nat) (tag after : OdinString)
    (hfuel : (#[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after).size + 1 ≤ fuel)
    (hmax : (((#[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after).size + tag.size + 3 : Nat) : Int) ≤ i64MaxInt) :
    scan_tag fuel (#[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after) tag = .ok (#[], true) := by
  let src := #[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after
  have hsz_open : (scanTagOpen tag).size = 1 + tag.size := by unfold scanTagOpen; simp [Array.size_append]
  have hsz_src : src.size = 1 + tag.size + 2 + after.size := by
    show (#[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after).size = _
    have h1 : (#[(60 : U8)] : OdinString).size = 1 := rfl
    have h2 : (#[(47 : U8), 62] : OdinString).size = 2 := rfl
    rw [Array.size_append, Array.size_append, Array.size_append, h1, h2]
  rw [scan_tag_exact fuel src tag hmax hfuel]
  cases hf : fuel with
  | zero => omega
  | succ k =>
    unfold scanTagSpec scanTagLoopSpec
    have hne0 : (src.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    have hsrc_split : src = scanTagOpen tag ++ (#[(47 : U8), 62] ++ after) := by
      show #[(60 : U8)] ++ tag ++ #[(47 : U8), 62] ++ after = (#[(60 : U8)] ++ tag) ++ (#[(47 : U8), 62] ++ after)
      simp only [Array.append_assoc]
    have hfi : findSubstr src (scanTagOpen tag) = some 0 := by
      unfold findSubstr
      have hne_op : ((scanTagOpen tag).size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hngt : ¬((scanTagOpen tag).size > src.size) := by omega
      simp only [hne_op, hngt, Bool.false_eq_true, ↓reduceIte]
      have hpos_rem : ∃ m, src.size - (scanTagOpen tag).size + 1 = m + 1 := ⟨src.size - (scanTagOpen tag).size, rfl⟩
      rcases hpos_rem with ⟨m, hm⟩
      rw [hm]
      unfold findSubstrAux
      have hpref : src.extract 0 (0 + (scanTagOpen tag).size) = scanTagOpen tag := by
        rw [Nat.zero_add, hsrc_split]; exact array_extract_prefix _ _
      rw [hpref]; simp
    rw [hfi]
    dsimp only
    have hcur1 : src.extract (0 + (scanTagOpen tag).size) src.size = #[(47 : U8), 62] ++ after := by
      rw [Nat.zero_add, hsrc_split]; exact array_extract_suffix _ _
    rw [hcur1]
    unfold scanTagAfterOpen
    have h0 : 0 < (#[(47 : U8), 62] ++ after).size := by simp [Array.size_append]; omega
    have h1 : 1 < (#[(47 : U8), 62] ++ after).size := by simp [Array.size_append]; omega
    have hg0 : (#[(47 : U8), 62] ++ after)[0]'h0 = (47 : U8) := by
      rw [Array.getElem_append_left (by decide)]; rfl
    have hg1 : (#[(47 : U8), 62] ++ after)[1]'h1 = (62 : U8) := by
      rw [Array.getElem_append_left (by decide)]; rfl
    rw [dite_eq_left h0]; dsimp only
    rw [hg0, dite_eq_left h1, hg1]
    rfl

/-- Exact extraction of `<tag>inner</tag>after` whenever `inner` does not contain `</tag>`. -/
theorem scan_tag_open_close_exact (fuel : Nat) (tag inner after : OdinString)
    (hno_close : findSubstr (inner ++ scanTagClose tag ++ after) (scanTagClose tag) = some inner.size)
    (hfuel : (#[(60 : U8)] ++ tag ++ #[(62 : U8)] ++ inner ++ scanTagClose tag ++ after).size + 1 ≤ fuel)
    (hmax : (((#[(60 : U8)] ++ tag ++ #[(62 : U8)] ++ inner ++ scanTagClose tag ++ after).size + tag.size + 3 : Nat) : Int) ≤ i64MaxInt) :
    scan_tag fuel (#[(60 : U8)] ++ tag ++ #[(62 : U8)] ++ inner ++ scanTagClose tag ++ after) tag = .ok (inner, true) := by
  let src := #[(60 : U8)] ++ tag ++ #[(62 : U8)] ++ inner ++ scanTagClose tag ++ after
  have hsz_open : (scanTagOpen tag).size = 1 + tag.size := by unfold scanTagOpen; simp [Array.size_append]
  have hsz_src : src.size = 1 + tag.size + 1 + inner.size + (scanTagClose tag).size + after.size := by
    show (#[(60 : U8)] ++ tag ++ #[(62 : U8)] ++ inner ++ scanTagClose tag ++ after).size = _
    have h1 : (#[(60 : U8)] : OdinString).size = 1 := rfl
    have h2 : (#[(62 : U8)] : OdinString).size = 1 := rfl
    rw [Array.size_append, Array.size_append, Array.size_append, Array.size_append, Array.size_append, h1, h2]
  rw [scan_tag_exact fuel src tag hmax hfuel]
  cases hf : fuel with
  | zero => omega
  | succ k =>
    unfold scanTagSpec scanTagLoopSpec
    have hne0 : (src.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    have hsrc_split : src = scanTagOpen tag ++ (#[(62 : U8)] ++ (inner ++ scanTagClose tag ++ after)) := by
      show #[(60 : U8)] ++ tag ++ #[(62 : U8)] ++ inner ++ scanTagClose tag ++ after =
        (#[(60 : U8)] ++ tag) ++ (#[(62 : U8)] ++ (inner ++ scanTagClose tag ++ after))
      simp only [Array.append_assoc]
    have hfi : findSubstr src (scanTagOpen tag) = some 0 := by
      unfold findSubstr
      have hne_op : ((scanTagOpen tag).size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hngt : ¬((scanTagOpen tag).size > src.size) := by omega
      simp only [hne_op, hngt, Bool.false_eq_true, ↓reduceIte]
      have hpos_rem : ∃ m, src.size - (scanTagOpen tag).size + 1 = m + 1 := ⟨src.size - (scanTagOpen tag).size, rfl⟩
      rcases hpos_rem with ⟨m, hm⟩
      rw [hm]
      unfold findSubstrAux
      have hpref : src.extract 0 (0 + (scanTagOpen tag).size) = scanTagOpen tag := by
        rw [Nat.zero_add, hsrc_split]; exact array_extract_prefix _ _
      rw [hpref]; simp
    rw [hfi]
    dsimp only
    let rest := inner ++ scanTagClose tag ++ after
    have hcur1 : src.extract (0 + (scanTagOpen tag).size) src.size = #[(62 : U8)] ++ rest := by
      rw [Nat.zero_add, hsrc_split]; exact array_extract_suffix _ _
    rw [hcur1]
    unfold scanTagAfterOpen
    have h0 : 0 < (#[(62 : U8)] ++ rest).size := by simp [Array.size_append]; omega
    have hg0 : (#[(62 : U8)] ++ rest)[0]'h0 = (62 : U8) := by
      rw [Array.getElem_append_left (by decide)]; rfl
    rw [dite_eq_left h0]; dsimp only
    rw [hg0]
    simp only [show ((62 : U8) == (47 : U8)) = false by decide,
               show ((62 : U8) != (62 : U8)) = false by decide,
               Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hfb : findByte (#[(62 : U8)] ++ rest) (62 : U8) = some 0 := by
      unfold findByte
      have hpos_rem : ∃ m, (#[(62 : U8)] ++ rest).size = m + 1 := ⟨rest.size, by simp [Array.size_append]; omega⟩
      rcases hpos_rem with ⟨m, hm⟩
      rw [hm]
      unfold findByteAux
      rw [dite_eq_left h0, hg0]
      rfl
    rw [hfb]
    dsimp only
    have hngt0 : ¬(0 < 0 ∧ 0 - 1 < (#[(62 : U8)] ++ rest).size) := by omega
    rw [dite_eq_right hngt0]
    have hbody : (#[(62 : U8)] ++ rest).extract (0 + 1) (#[(62 : U8)] ++ rest).size = rest := by
      have h1 : (#[(62 : U8)] : OdinString).size = 1 := rfl
      rw [← h1]; exact array_extract_suffix #[(62 : U8)] rest
    rw [hbody, hno_close]
    dsimp only
    have hinner : rest.extract 0 inner.size = inner := by
      show (inner ++ scanTagClose tag ++ after).extract 0 inner.size = inner
      rw [Array.append_assoc]; exact array_extract_prefix inner _
    rw [hinner]

/-- Concrete golden & edge-case vectors for `xml_escape` and `scan_tag` (kernel-checked!). -/
theorem scan_tag_vectors :
    xml_escape vecAllSpecial = .ok vecAllSpecialEsc ∧
    scan_tag 32 vecCodeBasic tagCode = .ok (vecNoSuchKey, true) ∧
    scan_tag 32 vecCodeAttr tagCode = .ok (vecDenied, true) ∧
    scan_tag 64 vecPrefixCollision tagCode = .ok (vecGood, true) ∧
    scan_tag 16 vecSelfCloseBare tagCode = .ok (#[], true) ∧
    scan_tag 24 vecSelfCloseAttr tagCode = .ok (#[], true) ∧
    scan_tag 32 vecTagBugSlash tagCode = .ok (#[], false) ∧
    scan_tag 32 vecTagBugCloseWs tagCode = .ok (#[], false) ∧
    scan_tag 16 vecOtherTag tagCode = .ok (#[], false) ∧
    scan_tag 24 vecUnclosed tagCode = .ok (#[], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [xml_escape_spec _ (by decide)]; decide
  · rw [scan_tag_exact _ _ _ (by decide) (by decide)]; decide
  · rw [scan_tag_exact _ _ _ (by decide) (by decide)]; decide
  · rw [scan_tag_exact _ _ _ (by decide) (by decide)]; decide
  · rw [scan_tag_exact _ _ _ (by decide) (by decide)]; decide
  · rw [scan_tag_exact _ _ _ (by decide) (by decide)]; decide
  · rw [scan_tag_exact _ _ _ (by decide) (by decide)]; decide
  · rw [scan_tag_exact _ _ _ (by decide) (by decide)]; decide
  · rw [scan_tag_exact _ _ _ (by decide) (by decide)]; decide
  · rw [scan_tag_exact _ _ _ (by decide) (by decide)]; decide

end TinyQueryVerified.Stage20S3XmlProof
