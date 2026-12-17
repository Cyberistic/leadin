import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage23S3DsnCaptured
import TinyQueryVerified.Stage23S3DsnSpec

namespace TinyQueryVerified.Stage23S3DsnProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage23S3DsnCaptured
open TinyQueryVerified.Stage23S3DsnSpec

/-! ## Shared `Int64` / `OdinString` helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) :=
  Int64.toBitVec_inj.mp (by simp [Int64.toBitVec_ofInt, BitVec.ofInt_natCast])

private theorem int64_toInt_ofNat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofNat n).toInt = (n : Int) := by
  rw [int64_ofNat_eq_ofInt]
  exact int64_toInt_ofInt_nat hmax

private theorem int64_add_nat {a b : Nat} (hmax : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    (Int64.ofNat a + Int64.ofNat b).toInt = ((a + b : Nat) : Int) := by
  rw [Int64.toInt_add, int64_toInt_ofNat (by omega), int64_toInt_ofNat (by omega)]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem int64_ofNat_add_const (a b : Nat) (hmax : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    Int64.ofNat a + Int64.ofNat b = Int64.ofNat (a + b) := by
  apply Int64.toInt_inj.mp
  rw [int64_add_nat hmax, int64_toInt_ofNat hmax]

private theorem int64_ge_iff (a b : Int64) : (a ≥ b) ↔ b.toInt ≤ a.toInt := by
  change b ≤ a ↔ b.toInt ≤ a.toInt
  exact Int64.le_iff_toInt_le

private theorem int64_le_iff (a b : Int64) : (a ≤ b) ↔ a.toInt ≤ b.toInt :=
  Int64.le_iff_toInt_le

private theorem int64_lt_iff (a b : Int64) : (a < b) ↔ a.toInt < b.toInt :=
  Int64.lt_iff_toInt_lt

private theorem le_i64Max_of_lt {n : Nat} (h : n ≤ 1000) : (n : Int) ≤ i64MaxInt := by
  unfold i64MaxInt; omega

private theorem le_i64Max2_of_lt {n : Nat} (h : n ≤ 1000) : (n : Int) ≤ i64MaxInt - 2 := by
  unfold i64MaxInt; omega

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

private theorem sliceGet_ok_toInt {α : Type} (s : Array α) (idx : Int64) (i : Nat)
    (hidx : idx.toInt = (i : Int)) (hi : i < s.size) :
    sliceGet s idx = .ok (s[i]'hi) := by
  unfold sliceGet
  rw [hidx]
  have hneg : ¬ ((i : Int) < 0) := by omega
  simp only [hneg, ↓reduceDIte, Int.toNat_natCast, hi]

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
  have hres_sz : (a ++ b ++ c).size = a.size + b.size + c.size := by
    rw [Array.size_append, Array.size_append]
  have hngt : ¬ (((a ++ b ++ c).size : Int) > i64MaxInt) := by rw [hres_sz]; omega
  simp only [hngt, ↓reduceIte]

private theorem odinStringConcatenate_four (a b c d : OdinString)
    (hsz : ((a.size + b.size + c.size + d.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate (#[a, b, c, d] : OdinSlice OdinString) = .ok (a ++ b ++ c ++ d) := by
  unfold odinStringConcatenate odinStringJoin
  have hsz4 : (#[a, b, c, d] : OdinSlice OdinString).size = 4 := rfl
  have hgt : (((#[a, b, c, d] : OdinSlice OdinString).size : Int) > i64MaxInt ||
                ((#[] : OdinString).size : Int) > i64MaxInt) = false := by
    rw [hsz4]; unfold i64MaxInt; decide
  have hne0 : ¬ ((#[a, b, c, d] : OdinSlice OdinString).size = 0) := by rw [hsz4]; omega
  simp only [hgt, hne0, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  have hloop : odinStringJoinLoop #[a, b, c, d] #[] 1 ((#[a, b, c, d] : OdinSlice OdinString)[0]'(by rw [hsz4]; omega)) = a ++ b ++ c ++ d := by
    have h0 : (#[a, b, c, d] : OdinSlice OdinString)[0]'(by rw [hsz4]; omega) = a := rfl
    have h1 : (#[a, b, c, d] : OdinSlice OdinString)[1]'(by rw [hsz4]; omega) = b := rfl
    have h2 : (#[a, b, c, d] : OdinSlice OdinString)[2]'(by rw [hsz4]; omega) = c := rfl
    have h3 : (#[a, b, c, d] : OdinSlice OdinString)[3]'(by rw [hsz4]; omega) = d := rfl
    rw [h0]
    unfold odinStringJoinLoop
    have hlt1 : 1 < (#[a, b, c, d] : OdinSlice OdinString).size := by rw [hsz4]; omega
    simp only [hlt1, ↓reduceDIte, h1]
    unfold odinStringJoinLoop
    have hlt2 : 2 < (#[a, b, c, d] : OdinSlice OdinString).size := by rw [hsz4]; omega
    simp only [hlt2, ↓reduceDIte, h2]
    unfold odinStringJoinLoop
    have hlt3 : 3 < (#[a, b, c, d] : OdinSlice OdinString).size := by rw [hsz4]; omega
    simp only [hlt3, ↓reduceDIte, h3]
    unfold odinStringJoinLoop
    have hlt4 : ¬ (4 < (#[a, b, c, d] : OdinSlice OdinString).size) := by rw [hsz4]; omega
    simp only [hlt4, ↓reduceDIte, Array.append_empty]
  rw [hloop]
  have hres_sz : (a ++ b ++ c ++ d).size = a.size + b.size + c.size + d.size := by
    rw [Array.size_append, Array.size_append, Array.size_append]
  have hngt : ¬ (((a ++ b ++ c ++ d).size : Int) > i64MaxInt) := by rw [hres_sz]; omega
  simp only [hngt, ↓reduceIte]

private theorem odinStringConcatenate_six (a b c d e f : OdinString)
    (hsz : ((a.size + b.size + c.size + d.size + e.size + f.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate (#[a, b, c, d, e, f] : OdinSlice OdinString) = .ok (a ++ b ++ c ++ d ++ e ++ f) := by
  unfold odinStringConcatenate odinStringJoin
  have hsz6 : (#[a, b, c, d, e, f] : OdinSlice OdinString).size = 6 := rfl
  have hgt : (((#[a, b, c, d, e, f] : OdinSlice OdinString).size : Int) > i64MaxInt ||
                ((#[] : OdinString).size : Int) > i64MaxInt) = false := by
    rw [hsz6]; unfold i64MaxInt; decide
  have hne0 : ¬ ((#[a, b, c, d, e, f] : OdinSlice OdinString).size = 0) := by rw [hsz6]; omega
  simp only [hgt, hne0, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  have hloop : odinStringJoinLoop #[a, b, c, d, e, f] #[] 1 ((#[a, b, c, d, e, f] : OdinSlice OdinString)[0]'(by rw [hsz6]; omega)) = a ++ b ++ c ++ d ++ e ++ f := by
    change odinStringJoinLoop #[a, b, c, d, e, f] #[] 1 a = _
    unfold odinStringJoinLoop; simp only [hsz6, show (1 : Nat) < 6 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz6, show (2 : Nat) < 6 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz6, show (3 : Nat) < 6 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz6, show (4 : Nat) < 6 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz6, show (5 : Nat) < 6 by omega, ↓reduceDIte]
    unfold odinStringJoinLoop; simp only [hsz6, show ¬ ((6 : Nat) < 6) by omega, ↓reduceDIte]
    apply Array.toList_inj.mp
    simp only [Array.toList_append, List.append_nil, List.append_assoc]
    rfl
  rw [hloop]
  have hres_sz : (a ++ b ++ c ++ d ++ e ++ f).size = a.size + b.size + c.size + d.size + e.size + f.size := by
    simp only [Array.size_append]
  have hngt : ¬ (((a ++ b ++ c ++ d ++ e ++ f).size : Int) > i64MaxInt) := by rw [hres_sz]; omega
  simp only [hngt, ↓reduceIte]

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

private theorem odinStringToLower_ascii {s : OdinString} (hs : isAsciiStr s) :
    odinStringToLower s = .ok (asciiToLowerStr s) := by
  unfold odinStringToLower asciiToLowerStr
  simp only [isAscii_any_ge128_false hs, Bool.false_eq_true, ↓reduceIte]

private theorem trimLeftSlashList_cons_ne {c : U8} (hne : c ≠ (47 : U8)) (rest : List U8) :
    trimLeftSlashList (c :: rest) = c :: rest := by
  unfold trimLeftSlashList
  simp [beq_false_of_ne hne]

private theorem trimLeftSlashList_head_ne {l : List U8} {c : U8} {rest : List U8}
    (h : trimLeftSlashList l = c :: rest) : c ≠ (47 : U8) := by
  induction l with
  | nil => simp [trimLeftSlashList] at h
  | cons b bs ih =>
    unfold trimLeftSlashList at h
    by_cases h47 : b = (47 : U8)
    · subst h47; simp at h; exact ih h
    · simp [beq_false_of_ne h47] at h; rw [← h.1]; exact h47

private theorem sSlash_contains_eq (b : U8) : sSlash.contains b = (b == (47 : U8)) := by
  unfold Array.contains
  cases h : (b == (47 : U8))
  · have hne : b ≠ (47 : U8) := fun heq => by rw [heq] at h; cases h
    cases hc : sSlash.any (fun x => b == x)
    · rfl
    · exfalso
      rw [Array.any_iff_exists] at hc
      obtain ⟨j, hj, _, _, heq⟩ := hc
      have hj0 : j = 0 := by simp [sSlash] at hj; omega
      subst hj0
      exact hne (beq_iff_eq.mp heq)
  · have heq : b = (47 : U8) := beq_iff_eq.mp h
    subst heq
    rw [Array.any_iff_exists]
    exact ⟨0, by decide, by decide, by decide, rfl⟩

private theorem sSlash_any_ge128_false : sSlash.any (fun b => b >= (128 : U8)) = false := by
  cases ha : sSlash.any (fun b => b >= (128 : U8))
  · rfl
  · exfalso
    rw [Array.any_iff_exists] at ha
    obtain ⟨j, hj, _, _, hge⟩ := ha
    have hj0 : j = 0 := by simp [sSlash] at hj; omega
    subst hj0
    have hs0 : sSlash[0] = (47 : U8) := rfl
    rw [hs0] at hge
    exact absurd hge (by decide)

private theorem trimLeftAux_slash_eq (s : OdinString) (i rem : Nat)
    (hrem : i + rem = s.size) :
    odinStringTrimLeftAux s sSlash i rem = (trimLeftSlashList (s.toList.drop i)).toArray := by
  induction rem generalizing i with
  | zero =>
    unfold odinStringTrimLeftAux
    have hge : s.size ≤ i := by omega
    have hdrop : s.toList.drop i = [] := List.drop_eq_nil_iff.mpr (by simpa using hge)
    rw [hdrop]
    apply Array.ext
    · simp [Array.size_extract, trimLeftSlashList]; omega
    · intro j hj1 hj2; simp [trimLeftSlashList] at hj2
  | succ r ih =>
    unfold odinStringTrimLeftAux
    have hi : i < s.size := by omega
    simp only [hi, ↓reduceDIte]
    have hdrop : s.toList.drop i = s[i]'hi :: s.toList.drop (i + 1) := by
      have hget : s.toList[i]'(by simpa using hi) = s[i]'hi := rfl
      rw [← hget]
      exact List.drop_eq_getElem_cons (by simpa using hi)
    rw [hdrop, sSlash_contains_eq]
    by_cases heq : (s[i]'hi == (47 : U8)) = true
    · have h47 : s[i]'hi = (47 : U8) := beq_iff_eq.mp heq
      simp only [h47, trimLeftSlashList]
      exact ih (i + 1) (by omega)
    · have hne : s[i]'hi ≠ (47 : U8) := fun h => heq (beq_iff_eq.mpr h)
      simp only [heq, Bool.false_eq_true, ↓reduceIte]
      rw [trimLeftSlashList_cons_ne hne, ← hdrop]
      apply Array.ext
      · simp [Array.size_extract]
      · intro j hj1 hj2
        rw [Array.getElem_extract]
        simp only [List.getElem_toArray, List.getElem_drop]
        rfl

private theorem odinStringTrimLeft_slash_ok (s : OdinString) :
    odinStringTrimLeft s sSlash = .ok (trimLeftSlash s) := by
  unfold odinStringTrimLeft trimLeftSlash
  simp only [sSlash_any_ge128_false, Bool.false_eq_true, ↓reduceIte]
  have h := trimLeftAux_slash_eq s 0 s.size (by omega)
  simpa using congrArg Result.ok h

private theorem trimLeftSlashList_len_le (l : List U8) :
    (trimLeftSlashList l).length ≤ l.length := by
  induction l with
  | nil => simp [trimLeftSlashList]
  | cons c rest ih =>
    by_cases h47 : c = (47 : U8)
    · subst h47; simp [trimLeftSlashList]; omega
    · rw [trimLeftSlashList_cons_ne h47]; exact Nat.le_refl _

private theorem trimLeftSlash_size_le (s : OdinString) :
    (trimLeftSlash s).size ≤ s.size := by
  unfold trimLeftSlash
  simpa using trimLeftSlashList_len_le s.toList

private theorem trimRightAux_size_le (s cutset : OdinString) (n : Nat) (hn : n ≤ s.size) :
    (odinStringTrimRightAux s cutset n).size ≤ s.size := by
  induction n with
  | zero => simp [odinStringTrimRightAux]
  | succ k ih =>
    unfold odinStringTrimRightAux
    have hk : k < s.size := by omega
    simp only [hk, ↓reduceDIte]
    split
    · exact ih (by omega)
    · rw [Array.size_extract]; omega

private theorem odinStringTrimRight_slash_ok (s : OdinString) :
    odinStringTrimRight s sSlash = .ok (trimRightSlash s) := by
  unfold odinStringTrimRight trimRightSlash
  simp only [sSlash_any_ge128_false, Bool.false_eq_true, ↓reduceIte]

private theorem trimRightSlash_size_le (s : OdinString) :
    (trimRightSlash s).size ≤ s.size :=
  trimRightAux_size_le s sSlash s.size (Nat.le_refl _)

private theorem trimSpace_size_le (s : OdinString) :
    (odinStringTrimSpace s).size ≤ s.size := by
  unfold odinStringTrimSpace
  simp only [Array.size_extract]
  omega

private theorem odinStringIndexByteAux_eq (s : OdinString) (c : U8) (i rem : Nat)
    (hrem : i + rem = s.size) :
    odinStringIndexByteAux s c i =
      match firstByteIndexAux s c i rem with
      | none => (-1 : I64)
      | some idx => Int64.ofNat idx := by
  induction rem generalizing i with
  | zero =>
    unfold odinStringIndexByteAux firstByteIndexAux
    have hnot : ¬ (i < s.size) := by omega
    simp [hnot]
  | succ r ih =>
    unfold odinStringIndexByteAux firstByteIndexAux
    have h : i < s.size := by omega
    simp only [h, ↓reduceDIte]
    by_cases heq : (s[i]'h == c) = true
    · simp only [heq, ↓reduceIte]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)

private theorem firstByteIndexAux_lt {s : OdinString} {c : U8} {i rem k : Nat}
    (h : firstByteIndexAux s c i rem = some k) : ∃ hlt : k < s.size, s[k]'hlt = c := by
  induction rem generalizing i with
  | zero => simp [firstByteIndexAux] at h
  | succ r ih =>
    unfold firstByteIndexAux at h
    by_cases hi : i < s.size
    · simp only [hi, ↓reduceDIte] at h
      by_cases heq : (s[i]'hi == c) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨hi, beq_iff_eq.mp heq⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        exact ih h
    · simp only [hi, ↓reduceDIte] at h
      cases h

private theorem odinStringIndexByte_eq (s : OdinString) (c : U8)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndexByte s c = .ok (match firstByteIndex s c with
      | none => (-1 : I64)
      | some idx => Int64.ofNat idx) := by
  unfold odinStringIndexByte firstByteIndex
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]
  exact congrArg Result.ok (odinStringIndexByteAux_eq s c 0 s.size (by omega))

private theorem odinStringIndexAux_eq (s sub : OdinString) (i rem : Nat) :
    odinStringIndexAux s sub i rem =
      match firstSubIndexAux s sub i rem with
      | none => (-1 : I64)
      | some idx => Int64.ofNat idx := by
  induction rem generalizing i with
  | zero => rfl
  | succ r ih =>
    unfold odinStringIndexAux firstSubIndexAux
    by_cases hle : i + sub.size ≤ s.size
    · simp only [hle, ↓reduceIte]
      by_cases hm : odinStringMatchAt s sub i sub.size = true
      · simp only [hm, ↓reduceIte]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1)
    · simp only [hle, ↓reduceIte]

private theorem firstSubIndexAux_bounds {s sub : OdinString} {i rem k : Nat}
    (h : firstSubIndexAux s sub i rem = some k) :
    k + sub.size ≤ s.size ∧ odinStringMatchAt s sub k sub.size = true := by
  induction rem generalizing i with
  | zero => simp [firstSubIndexAux] at h
  | succ r ih =>
    unfold firstSubIndexAux at h
    by_cases hle : i + sub.size ≤ s.size
    · simp only [hle, ↓reduceIte] at h
      by_cases hm : odinStringMatchAt s sub i sub.size = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨hle, hm⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        exact ih h
    · simp only [hle, ↓reduceIte] at h
      cases h

private theorem firstSubIndex_bounds {s sub : OdinString} {k : Nat}
    (h : firstSubIndex s sub = some k) :
    k + sub.size ≤ s.size ∧ (sub.size > 0 → odinStringMatchAt s sub k sub.size = true) := by
  unfold firstSubIndex at h
  by_cases h0 : (sub.size == 0) = true
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hsz0 : sub.size = 0 := beq_iff_eq.mp h0
    exact ⟨by omega, fun hp => by omega⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : sub.size > s.size
    · simp only [hgt, ↓reduceIte] at h; cases h
    · simp only [hgt, ↓reduceIte] at h
      obtain ⟨hb, hm⟩ := firstSubIndexAux_bounds h
      exact ⟨hb, fun _ => hm⟩

private theorem odinStringIndex_eq (s sub : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndex s sub = .ok (match firstSubIndex s sub with
      | none => (-1 : I64)
      | some idx => Int64.ofNat idx) := by
  unfold odinStringIndex firstSubIndex
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]
  by_cases h0 : (sub.size == 0) = true
  · simp only [h0, ↓reduceIte]; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : sub.size > s.size
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte, odinStringIndexAux_eq]

private theorem odinStringMatchAt_eq_extract {s sub : OdinString} {pos k : Nat}
    (hk : k ≤ sub.size) (hpos : pos + k ≤ s.size)
    (hm : odinStringMatchAt s sub pos k = true) :
    ∀ j (hj : j < k), s[pos + j]'(by omega) = sub[j]'(by omega) := by
  induction k with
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

/-! ## 1. `http_os.odin:split_uri_key` — Exactness, Laws & Fix-Correctness -/

private theorem split_uri_key_tail (base qpart : OdinString)
    (hascii : isAsciiStr base)
    (hmax : ((base.size + qpart.size : Nat) : Int) ≤ i64MaxInt) :
    (do
      let sep ← odinStringIndex base sColonSlashSlash
      if (sep ≤ (0 : I64)) then
        return (#[], #[], false)
      let scheme ← odinStringToLower (← sliceSub base (0 : I64) sep)
      let rest ← sliceSub base (sep + (3 : I64)) (← sliceLen base)
      if ((scheme == sS3) || (scheme == sR2)) then do
        let sl ← odinStringIndexByte rest (47 : U8)
        if (sl ≤ (0 : I64)) then
          return (#[], #[], false)
        let k ← odinStringTrimLeft (← sliceSub rest (sl + (1 : I64)) (← sliceLen rest)) sSlash
        if ((← sliceLen k) == (0 : I64)) then
          return (#[], #[], false)
        return (← odinStringConcatenate (#[scheme, sColonSlashSlash, ← sliceSub rest (0 : I64) sl, qpart] : OdinSlice OdinString), k, true)
      else if ((scheme == sHttp) || (scheme == sHttps)) then do
        let sl ← odinStringIndexByte rest (47 : U8)
        if (sl ≤ (0 : I64)) then
          return (#[], #[], false)
        let after ← odinStringTrimLeft (← sliceSub rest (sl + (1 : I64)) (← sliceLen rest)) sSlash
        let bsl ← odinStringIndexByte after (47 : U8)
        if (bsl ≤ (0 : I64)) then
          return (#[], #[], false)
        let k ← odinStringTrimLeft (← sliceSub after (bsl + (1 : I64)) (← sliceLen after)) sSlash
        if ((← sliceLen k) == (0 : I64)) then
          return (#[], #[], false)
        return (← odinStringConcatenate (#[scheme, sColonSlashSlash, ← sliceSub rest (0 : I64) sl, sSlash, ← sliceSub after (0 : I64) bsl, qpart] : OdinSlice OdinString), k, true)
      else pure ()
      return (#[], #[], false)) =
    Result.ok (match firstSubIndex base sColonSlashSlash with
      | some sep =>
        if sep = 0 then (#[], #[], false)
        else
          let scheme := asciiToLowerStr (base.extract 0 sep)
          let rest := base.extract (sep + 3) base.size
          if scheme == sS3 || scheme == sR2 then
            match firstByteIndex rest (47 : U8) with
            | some sl =>
              if sl = 0 then (#[], #[], false)
              else
                let k := trimLeftSlash (rest.extract (sl + 1) rest.size)
                if k.size == 0 then (#[], #[], false)
                else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ qpart, k, true)
            | none => (#[], #[], false)
          else if scheme == sHttp || scheme == sHttps then
            match firstByteIndex rest (47 : U8) with
            | some sl =>
              if sl = 0 then (#[], #[], false)
              else
                let after := trimLeftSlash (rest.extract (sl + 1) rest.size)
                match firstByteIndex after (47 : U8) with
                | some bsl =>
                  if bsl = 0 then (#[], #[], false)
                  else
                    let k := trimLeftSlash (after.extract (bsl + 1) after.size)
                    if k.size == 0 then (#[], #[], false)
                    else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ sSlash ++ after.extract 0 bsl ++ qpart, k, true)
                | none => (#[], #[], false)
            | none => (#[], #[], false)
          else (#[], #[], false)
      | none => (#[], #[], false)) := by
  have hbase_max : (base.size : Int) ≤ i64MaxInt := by omega
  have h0_i64 : (0 : I64) = Int64.ofInt ((0 : Nat) : Int) := rfl
  rw [odinStringIndex_eq base sColonSlashSlash hbase_max, result_bind_ok]
  cases hsep : firstSubIndex base sColonSlashSlash with
  | none =>
    have hle : ((-1 : I64) ≤ (0 : I64)) := by decide
    simp [hle]
  | some sep =>
    obtain ⟨hsep_b, _⟩ := firstSubIndex_bounds hsep
    have hsep_sz : sColonSlashSlash.size = 3 := rfl
    have hsep_int : (Int64.ofNat sep).toInt = (sep : Int) := int64_toInt_ofNat (by omega)
    by_cases hsep0 : sep = 0
    · subst hsep0; simp
    · have hnotle : ¬ (Int64.ofNat sep ≤ (0 : I64)) := by
        rw [int64_le_iff, hsep_int]; change ¬ ((sep : Int) ≤ 0); omega
      simp only [hsep0, hnotle, ↓reduceIte]
      have hsub_sch : sliceSub base (0 : I64) (Int64.ofNat sep) = .ok (base.extract 0 sep) :=
        sliceSub_ok_toInt base _ _ 0 sep rfl hsep_int (Nat.zero_le _) (by omega)
      rw [hsub_sch, result_bind_ok, odinStringToLower_ascii (isAscii_extract hascii 0 sep), result_bind_ok]
      have hsep3_int : (Int64.ofNat sep + (3 : I64)).toInt = ((sep + 3 : Nat) : Int) :=
        int64_add_nat (a := sep) (b := 3) (by omega)
      rw [sliceLen_ok base hbase_max, result_bind_ok]
      have hrest_sub : sliceSub base (Int64.ofNat sep + (3 : I64)) (Int64.ofInt (base.size : Int)) =
          .ok (base.extract (sep + 3) base.size) :=
        sliceSub_ok_toInt base _ _ (sep + 3) base.size hsep3_int (int64_toInt_ofInt_nat hbase_max) (by omega) (Nat.le_refl _)
      rw [hrest_sub, result_bind_ok]
      have hsch_sz : (asciiToLowerStr (base.extract 0 sep)).size = sep := by
        unfold asciiToLowerStr; simp [Array.size_extract]; omega
      have hrest_sz : (base.extract (sep + 3) base.size).size = base.size - (sep + 3) := by
        simp [Array.size_extract]
      generalize asciiToLowerStr (base.extract 0 sep) = scheme at hsch_sz ⊢
      generalize base.extract (sep + 3) base.size = rest at hrest_sz ⊢
      have hrest_max : (rest.size : Int) ≤ i64MaxInt := by omega
      cases hs3 : (scheme == sS3 || scheme == sR2) with
      | true =>
        simp only [↓reduceIte]
        rw [odinStringIndexByte_eq rest (47 : U8) hrest_max, result_bind_ok]
        cases hsl : firstByteIndex rest (47 : U8) with
        | none =>
          have hle1 : ((-1 : I64) ≤ (0 : I64)) := by decide
          simp [hle1]
        | some sl =>
          have hsl_lt : sl < rest.size := (firstByteIndexAux_lt hsl).1
          have hsl_int : (Int64.ofNat sl).toInt = (sl : Int) := int64_toInt_ofNat (by omega)
          by_cases hsl0 : sl = 0
          · subst hsl0; simp
          · have hnotle1 : ¬ (Int64.ofNat sl ≤ (0 : I64)) := by
              rw [int64_le_iff, hsl_int]; change ¬ ((sl : Int) ≤ 0); omega
            simp only [hsl0, hnotle1, ↓reduceIte]
            have hsl1_int : (Int64.ofNat sl + (1 : I64)).toInt = ((sl + 1 : Nat) : Int) :=
              int64_add_nat (a := sl) (b := 1) (by omega)
            rw [sliceLen_ok rest hrest_max, result_bind_ok]
            have hsub_k : sliceSub rest (Int64.ofNat sl + (1 : I64)) (Int64.ofInt (rest.size : Int)) =
                .ok (rest.extract (sl + 1) rest.size) :=
              sliceSub_ok_toInt rest _ _ (sl + 1) rest.size hsl1_int (int64_toInt_ofInt_nat hrest_max) (by omega) (Nat.le_refl _)
            rw [hsub_k, result_bind_ok, odinStringTrimLeft_slash_ok, result_bind_ok]
            have hk_sz : (trimLeftSlash (rest.extract (sl + 1) rest.size)).size ≤ rest.size :=
              Nat.le_trans (trimLeftSlash_size_le _) (by simp [Array.size_extract])
            generalize trimLeftSlash (rest.extract (sl + 1) rest.size) = k at hk_sz ⊢
            rw [sliceLen_ok k (by omega), result_bind_ok]
            by_cases hk0 : k.size = 0
            · have hk0t : (k.size == 0) = true := beq_iff_eq.mpr hk0
              have hki0 : (Int64.ofInt (k.size : Int) == (0 : I64)) = true := by rw [hk0, h0_i64]; rfl
              simp only [hk0t, hki0, ↓reduceIte, result_pure_eq]
            · have hk0f : (k.size == 0) = false := beq_false_of_ne hk0
              have hki0 : (Int64.ofInt (k.size : Int) == (0 : I64)) = false := by
                apply beq_false_of_ne; intro heq
                have hti := congrArg Int64.toInt heq
                rw [int64_toInt_ofInt_nat (by omega)] at hti
                have h0t : (0 : I64).toInt = 0 := rfl
                omega
              simp only [hk0f, hki0, Bool.false_eq_true, ↓reduceIte]
              have hsub_b : sliceSub rest (0 : I64) (Int64.ofNat sl) = .ok (rest.extract 0 sl) :=
                sliceSub_ok_toInt rest _ _ 0 sl rfl hsl_int (Nat.zero_le _) (by omega)
              rw [hsub_b, result_bind_ok]
              have hcat_sz : ((scheme.size + sColonSlashSlash.size + (rest.extract 0 sl).size + qpart.size : Nat) : Int) ≤ i64MaxInt := by
                simp only [Array.size_extract, hsep_sz]; omega
              rw [odinStringConcatenate_four scheme sColonSlashSlash (rest.extract 0 sl) qpart hcat_sz, result_bind_ok]
              rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hht : (scheme == sHttp || scheme == sHttps) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq]
        | true =>
          simp only [↓reduceIte]
          rw [odinStringIndexByte_eq rest (47 : U8) hrest_max, result_bind_ok]
          cases hsl : firstByteIndex rest (47 : U8) with
          | none =>
            have hle1 : ((-1 : I64) ≤ (0 : I64)) := by decide
            simp [hle1]
          | some sl =>
            have hsl_lt : sl < rest.size := (firstByteIndexAux_lt hsl).1
            have hsl_int : (Int64.ofNat sl).toInt = (sl : Int) := int64_toInt_ofNat (by omega)
            by_cases hsl0 : sl = 0
            · subst hsl0; simp
            · have hnotle1 : ¬ (Int64.ofNat sl ≤ (0 : I64)) := by
                rw [int64_le_iff, hsl_int]; change ¬ ((sl : Int) ≤ 0); omega
              simp only [hsl0, hnotle1, ↓reduceIte]
              have hsl1_int : (Int64.ofNat sl + (1 : I64)).toInt = ((sl + 1 : Nat) : Int) :=
                int64_add_nat (a := sl) (b := 1) (by omega)
              rw [sliceLen_ok rest hrest_max, result_bind_ok]
              have hsub_af : sliceSub rest (Int64.ofNat sl + (1 : I64)) (Int64.ofInt (rest.size : Int)) =
                  .ok (rest.extract (sl + 1) rest.size) :=
                sliceSub_ok_toInt rest _ _ (sl + 1) rest.size hsl1_int (int64_toInt_ofInt_nat hrest_max) (by omega) (Nat.le_refl _)
              rw [hsub_af, result_bind_ok, odinStringTrimLeft_slash_ok, result_bind_ok]
              have haf_sz : (trimLeftSlash (rest.extract (sl + 1) rest.size)).size ≤ rest.size - (sl + 1) :=
                Nat.le_trans (trimLeftSlash_size_le _) (by simp [Array.size_extract])
              generalize trimLeftSlash (rest.extract (sl + 1) rest.size) = after at haf_sz ⊢
              have haf_max : (after.size : Int) ≤ i64MaxInt := by omega
              rw [odinStringIndexByte_eq after (47 : U8) haf_max, result_bind_ok]
              cases hbsl : firstByteIndex after (47 : U8) with
              | none =>
                have hle2 : ((-1 : I64) ≤ (0 : I64)) := by decide
                simp [hle2]
              | some bsl =>
                have hbsl_lt : bsl < after.size := (firstByteIndexAux_lt hbsl).1
                have hbsl_int : (Int64.ofNat bsl).toInt = (bsl : Int) := int64_toInt_ofNat (by omega)
                by_cases hbsl0 : bsl = 0
                · subst hbsl0; simp
                · have hnotle2 : ¬ (Int64.ofNat bsl ≤ (0 : I64)) := by
                    rw [int64_le_iff, hbsl_int]; change ¬ ((bsl : Int) ≤ 0); omega
                  simp only [hbsl0, hnotle2, ↓reduceIte]
                  have hbsl1_int : (Int64.ofNat bsl + (1 : I64)).toInt = ((bsl + 1 : Nat) : Int) :=
                    int64_add_nat (a := bsl) (b := 1) (by omega)
                  rw [sliceLen_ok after haf_max, result_bind_ok]
                  have hsub_k : sliceSub after (Int64.ofNat bsl + (1 : I64)) (Int64.ofInt (after.size : Int)) =
                      .ok (after.extract (bsl + 1) after.size) :=
                    sliceSub_ok_toInt after _ _ (bsl + 1) after.size hbsl1_int (int64_toInt_ofInt_nat haf_max) (by omega) (Nat.le_refl _)
                  rw [hsub_k, result_bind_ok, odinStringTrimLeft_slash_ok, result_bind_ok]
                  have hk_sz : (trimLeftSlash (after.extract (bsl + 1) after.size)).size ≤ after.size :=
                    Nat.le_trans (trimLeftSlash_size_le _) (by simp [Array.size_extract])
                  generalize trimLeftSlash (after.extract (bsl + 1) after.size) = k at hk_sz ⊢
                  rw [sliceLen_ok k (by omega), result_bind_ok]
                  by_cases hk0 : k.size = 0
                  · have hk0t : (k.size == 0) = true := beq_iff_eq.mpr hk0
                    have hki0 : (Int64.ofInt (k.size : Int) == (0 : I64)) = true := by rw [hk0, h0_i64]; rfl
                    simp only [hk0t, hki0, ↓reduceIte, result_pure_eq]
                  · have hk0f : (k.size == 0) = false := beq_false_of_ne hk0
                    have hki0 : (Int64.ofInt (k.size : Int) == (0 : I64)) = false := by
                      apply beq_false_of_ne; intro heq
                      have hti := congrArg Int64.toInt heq
                      rw [int64_toInt_ofInt_nat (by omega)] at hti
                      have h0t : (0 : I64).toInt = 0 := rfl
                      omega
                    simp only [hk0f, hki0, Bool.false_eq_true, ↓reduceIte]
                    have hsub_h : sliceSub rest (0 : I64) (Int64.ofNat sl) = .ok (rest.extract 0 sl) :=
                      sliceSub_ok_toInt rest _ _ 0 sl rfl hsl_int (Nat.zero_le _) (by omega)
                    have hsub_b : sliceSub after (0 : I64) (Int64.ofNat bsl) = .ok (after.extract 0 bsl) :=
                      sliceSub_ok_toInt after _ _ 0 bsl rfl hbsl_int (Nat.zero_le _) (by omega)
                    rw [hsub_h, result_bind_ok, hsub_b, result_bind_ok]
                    have hsep_le : sep + 3 ≤ base.size := by rw [hsep_sz] at hsep_b; exact hsep_b
                    have hsl_sz : sSlash.size = 1 := rfl
                    have hcat_sz : ((scheme.size + sColonSlashSlash.size + (rest.extract 0 sl).size + sSlash.size + (after.extract 0 bsl).size + qpart.size : Nat) : Int) ≤ i64MaxInt := by
                      simp only [Array.size_extract, hsep_sz, hsl_sz]; omega
                    rw [odinStringConcatenate_six scheme sColonSlashSlash (rest.extract 0 sl) sSlash (after.extract 0 bsl) qpart hcat_sz, result_bind_ok]
                    rfl

private theorem split_uri_key_after_hash (base0 : OdinString)
    (hascii : isAsciiStr base0) (hmax : (base0.size : Int) ≤ i64MaxInt) :
    (do
      let mut base : OdinString := base0
      let mut qpart : OdinString := #[]
      let q ← odinStringIndexByte base (63 : U8)
      if (q ≥ (0 : I64)) then do
        if ((q + (1 : I64)) < (← sliceLen base)) then do
          let __asgn_6 : OdinString := (← sliceSub base q (← sliceLen base))
          qpart := __asgn_6
        let __asgn_7 : OdinString := (← sliceSub base (0 : I64) q)
        base := __asgn_7
      let sep ← odinStringIndex base sColonSlashSlash
      if (sep ≤ (0 : I64)) then
        return (#[], #[], false)
      let scheme ← odinStringToLower (← sliceSub base (0 : I64) sep)
      let rest ← sliceSub base (sep + (3 : I64)) (← sliceLen base)
      if ((scheme == sS3) || (scheme == sR2)) then do
        let sl ← odinStringIndexByte rest (47 : U8)
        if (sl ≤ (0 : I64)) then
          return (#[], #[], false)
        let k ← odinStringTrimLeft (← sliceSub rest (sl + (1 : I64)) (← sliceLen rest)) sSlash
        if ((← sliceLen k) == (0 : I64)) then
          return (#[], #[], false)
        return (← odinStringConcatenate (#[scheme, sColonSlashSlash, ← sliceSub rest (0 : I64) sl, qpart] : OdinSlice OdinString), k, true)
      else if ((scheme == sHttp) || (scheme == sHttps)) then do
        let sl ← odinStringIndexByte rest (47 : U8)
        if (sl ≤ (0 : I64)) then
          return (#[], #[], false)
        let after ← odinStringTrimLeft (← sliceSub rest (sl + (1 : I64)) (← sliceLen rest)) sSlash
        let bsl ← odinStringIndexByte after (47 : U8)
        if (bsl ≤ (0 : I64)) then
          return (#[], #[], false)
        let k ← odinStringTrimLeft (← sliceSub after (bsl + (1 : I64)) (← sliceLen after)) sSlash
        if ((← sliceLen k) == (0 : I64)) then
          return (#[], #[], false)
        return (← odinStringConcatenate (#[scheme, sColonSlashSlash, ← sliceSub rest (0 : I64) sl, sSlash, ← sliceSub after (0 : I64) bsl, qpart] : OdinSlice OdinString), k, true)
      else pure ()
      return (#[], #[], false)) =
    Result.ok (let (base, qpart) :=
        match firstByteIndex base0 (63 : U8) with
        | some q => (base0.extract 0 q, if q + 1 < base0.size then base0.extract q base0.size else #[])
        | none => (base0, #[])
      match firstSubIndex base sColonSlashSlash with
      | some sep =>
        if sep = 0 then (#[], #[], false)
        else
          let scheme := asciiToLowerStr (base.extract 0 sep)
          let rest := base.extract (sep + 3) base.size
          if scheme == sS3 || scheme == sR2 then
            match firstByteIndex rest (47 : U8) with
            | some sl =>
              if sl = 0 then (#[], #[], false)
              else
                let k := trimLeftSlash (rest.extract (sl + 1) rest.size)
                if k.size == 0 then (#[], #[], false)
                else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ qpart, k, true)
            | none => (#[], #[], false)
          else if scheme == sHttp || scheme == sHttps then
            match firstByteIndex rest (47 : U8) with
            | some sl =>
              if sl = 0 then (#[], #[], false)
              else
                let after := trimLeftSlash (rest.extract (sl + 1) rest.size)
                match firstByteIndex after (47 : U8) with
                | some bsl =>
                  if bsl = 0 then (#[], #[], false)
                  else
                    let k := trimLeftSlash (after.extract (bsl + 1) after.size)
                    if k.size == 0 then (#[], #[], false)
                    else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ sSlash ++ after.extract 0 bsl ++ qpart, k, true)
                | none => (#[], #[], false)
            | none => (#[], #[], false)
          else (#[], #[], false)
      | none => (#[], #[], false)) := by
  dsimp only
  rw [odinStringIndexByte_eq base0 (63 : U8) hmax, result_bind_ok]
  cases hq : firstByteIndex base0 (63 : U8) with
  | none =>
    have hge : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
    simp only [hge, ↓reduceIte]
    exact split_uri_key_tail base0 #[] hascii (by simp; omega)
  | some q =>
    have hq_lt : q < base0.size := (firstByteIndexAux_lt hq).1
    have hq_int : (Int64.ofNat q).toInt = (q : Int) := int64_toInt_ofNat (by omega)
    have hge_q : (Int64.ofNat q) ≥ (0 : I64) := by
      rw [int64_ge_iff, hq_int]; change (0 : Int) ≤ (q : Int); omega
    have hq1_int : (Int64.ofNat q + (1 : I64)).toInt = ((q + 1 : Nat) : Int) :=
      int64_add_nat (a := q) (b := 1) (by omega)
    simp only [hge_q, ↓reduceIte]
    rw [sliceLen_ok base0 hmax, result_bind_ok]
    have hq_sub2 : sliceSub base0 (0 : I64) (Int64.ofNat q) = .ok (base0.extract 0 q) :=
      sliceSub_ok_toInt base0 _ _ 0 q rfl hq_int (Nat.zero_le _) (by omega)
    by_cases hq1 : q + 1 < base0.size
    · have hlt_i : (Int64.ofNat q + (1 : I64)) < Int64.ofInt (base0.size : Int) := by
        rw [int64_lt_iff, hq1_int, int64_toInt_ofInt_nat hmax]; omega
      simp only [hq1, hlt_i, ↓reduceIte]
      have hq_sub1 : sliceSub base0 (Int64.ofNat q) (Int64.ofInt (base0.size : Int)) =
          .ok (base0.extract q base0.size) :=
        sliceSub_ok_toInt base0 _ _ q base0.size hq_int (int64_toInt_ofInt_nat hmax) (by omega) (Nat.le_refl _)
      rw [result_bind_ok, hq_sub1, result_bind_ok, hq_sub2, result_bind_ok]
      exact split_uri_key_tail (base0.extract 0 q) (base0.extract q base0.size)
        (isAscii_extract hascii 0 q) (by simp [Array.size_extract]; omega)
    · have hnlt_i : ¬ ((Int64.ofNat q + (1 : I64)) < Int64.ofInt (base0.size : Int)) := by
        rw [int64_lt_iff, hq1_int, int64_toInt_ofInt_nat hmax]; omega
      simp only [hq1, hnlt_i, ↓reduceIte]
      rw [hq_sub2, result_bind_ok]
      exact split_uri_key_tail (base0.extract 0 q) #[]
        (isAscii_extract hascii 0 q) (by simp [Array.size_extract]; omega)

/-- Universal exact specification and UB-freedom of patched `http_os.odin:split_uri_key` on ASCII URIs. -/
theorem split_uri_key_exact (uri : OdinString)
    (hascii : isAsciiStr uri) (hmax : (uri.size : Int) ≤ i64MaxInt) :
    split_uri_key uri = .ok (splitUriKeySpec uri) := by
  unfold split_uri_key splitUriKeySpec
  have htrim_a : isAsciiStr (odinStringTrimSpace uri) := isAscii_trimSpace hascii
  have htrim_le : (odinStringTrimSpace uri).size ≤ uri.size := trimSpace_size_le uri
  have htrim_max : ((odinStringTrimSpace uri).size : Int) ≤ i64MaxInt := by omega
  dsimp only
  rw [odinStringIndexByte_eq (odinStringTrimSpace uri) (35 : U8) htrim_max, result_bind_ok]
  cases hh : firstByteIndex (odinStringTrimSpace uri) (35 : U8) with
  | none =>
    have hge : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
    simp only [hge, ↓reduceIte]
    exact split_uri_key_after_hash (odinStringTrimSpace uri) htrim_a htrim_max
  | some h =>
    have hh_lt : h < (odinStringTrimSpace uri).size := (firstByteIndexAux_lt hh).1
    have hh_int : (Int64.ofNat h).toInt = (h : Int) := int64_toInt_ofNat (by omega)
    have hge_h : (Int64.ofNat h) ≥ (0 : I64) := by
      rw [int64_ge_iff, hh_int]; change (0 : Int) ≤ (h : Int); omega
    simp only [hge_h, ↓reduceIte]
    have hh_sub : sliceSub (odinStringTrimSpace uri) (0 : I64) (Int64.ofNat h) =
        .ok ((odinStringTrimSpace uri).extract 0 h) :=
      sliceSub_ok_toInt (odinStringTrimSpace uri) _ _ 0 h rfl hh_int (Nat.zero_le _) (by omega)
    rw [hh_sub, result_bind_ok]
    exact split_uri_key_after_hash ((odinStringTrimSpace uri).extract 0 h)
      (isAscii_extract htrim_a 0 h) (by simp [Array.size_extract]; omega)

/-- Structural invariants of patched `split_uri_key`:
    (1) accepted URIs yield non-empty keys (`key.size > 0`) that NEVER start with `'/'`,
    (2) rejected URIs always return `("", "", false)`. -/
theorem split_uri_key_structural_laws :
    (∀ uri bdsn key, isAsciiStr uri → (uri.size : Int) ≤ i64MaxInt →
      split_uri_key uri = .ok (bdsn, key, true) →
      ∃ hpos : key.size > 0, key[0]'hpos ≠ (47 : U8)) ∧
    (∀ uri bdsn key, isAsciiStr uri → (uri.size : Int) ≤ i64MaxInt →
      split_uri_key uri = .ok (bdsn, key, false) → bdsn = #[] ∧ key = #[]) := by
  have htrim_key_prop : ∀ (s : OdinString), (trimLeftSlash s).size > 0 →
      ∃ hpos : (trimLeftSlash s).size > 0, (trimLeftSlash s)[0]'hpos ≠ (47 : U8) := by
    intro s hpos
    refine ⟨hpos, ?_⟩
    have haux : ∀ (l : List U8) (h : l.toArray.size > 0), l = trimLeftSlashList s.toList →
        l.toArray[0]'h ≠ (47 : U8) := by
      intro l h hl
      cases l with
      | nil => simp at h
      | cons c rest => exact trimLeftSlashList_head_ne hl.symm
    exact haux (trimLeftSlashList s.toList) hpos rfl
  refine ⟨?_, ?_⟩
  · intro uri bdsn key hasc hmax hok
    rw [split_uri_key_exact uri hasc hmax] at hok
    have hsp := Result.ok.inj hok
    unfold splitUriKeySpec at hsp
    have hstep : ∀ base qpart : OdinString,
        (match firstSubIndex base sColonSlashSlash with
         | some sep =>
           if sep = 0 then (#[], #[], false)
           else
             let scheme := asciiToLowerStr (base.extract 0 sep)
             let rest := base.extract (sep + 3) base.size
             if scheme == sS3 || scheme == sR2 then
               match firstByteIndex rest (47 : U8) with
               | some sl =>
                 if sl = 0 then (#[], #[], false)
                 else
                   let k := trimLeftSlash (rest.extract (sl + 1) rest.size)
                   if k.size == 0 then (#[], #[], false)
                   else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ qpart, k, true)
               | none => (#[], #[], false)
             else if scheme == sHttp || scheme == sHttps then
               match firstByteIndex rest (47 : U8) with
               | some sl =>
                 if sl = 0 then (#[], #[], false)
                 else
                   let after := trimLeftSlash (rest.extract (sl + 1) rest.size)
                   match firstByteIndex after (47 : U8) with
                   | some bsl =>
                     if bsl = 0 then (#[], #[], false)
                     else
                       let k := trimLeftSlash (after.extract (bsl + 1) after.size)
                       if k.size == 0 then (#[], #[], false)
                       else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ sSlash ++ after.extract 0 bsl ++ qpart, k, true)
                   | none => (#[], #[], false)
               | none => (#[], #[], false)
             else (#[], #[], false)
         | none => (#[], #[], false)) = (bdsn, key, true) →
        ∃ hpos : key.size > 0, key[0]'hpos ≠ (47 : U8) := by
      intro base qpart h
      cases hsep : firstSubIndex base sColonSlashSlash with
      | none => simp [hsep] at h
      | some sep =>
        simp only [hsep] at h
        by_cases hsep0 : sep = 0
        · simp [hsep0] at h
        · simp only [hsep0, ↓reduceIte] at h
          cases hs3 : (asciiToLowerStr (base.extract 0 sep) == sS3 || asciiToLowerStr (base.extract 0 sep) == sR2) with
          | true =>
            simp only [hs3, ↓reduceIte] at h
            cases hsl : firstByteIndex (base.extract (sep + 3) base.size) (47 : U8) with
            | none => simp [hsl] at h
            | some sl =>
              simp only [hsl] at h
              by_cases hsl0 : sl = 0
              · simp [hsl0] at h
              · simp only [hsl0, ↓reduceIte] at h
                by_cases hk0 : (trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)).size = 0
                · have hk0t : ((trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)).size == 0) = true := beq_iff_eq.mpr hk0
                  simp only [hk0t, ↓reduceIte, Prod.mk.injEq] at h; cases h.2.2
                · have hk0f : ((trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)).size == 0) = false := beq_false_of_ne hk0
                  simp only [hk0f, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
                  rw [← h.2.1]
                  exact htrim_key_prop _ (by omega)
          | false =>
            simp only [hs3, Bool.false_eq_true, ↓reduceIte] at h
            cases hht : (asciiToLowerStr (base.extract 0 sep) == sHttp || asciiToLowerStr (base.extract 0 sep) == sHttps) with
            | false => simp [hht] at h
            | true =>
              simp only [hht, ↓reduceIte] at h
              cases hsl : firstByteIndex (base.extract (sep + 3) base.size) (47 : U8) with
              | none => simp [hsl] at h
              | some sl =>
                simp only [hsl] at h
                by_cases hsl0 : sl = 0
                · simp [hsl0] at h
                · simp only [hsl0, ↓reduceIte] at h
                  cases hbsl : firstByteIndex (trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)) (47 : U8) with
                  | none => simp only [hbsl, Prod.mk.injEq] at h; cases h.2.2
                  | some bsl =>
                    simp only [hbsl] at h
                    by_cases hbsl0 : bsl = 0
                    · simp only [hbsl0, ↓reduceIte, Prod.mk.injEq] at h; cases h.2.2
                    · simp only [hbsl0, ↓reduceIte] at h
                      by_cases hk0 : (trimLeftSlash ((trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)).extract (bsl + 1) (trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)).size)).size = 0
                      · have hk0t : ((trimLeftSlash ((trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)).extract (bsl + 1) (trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)).size)).size == 0) = true := beq_iff_eq.mpr hk0
                        simp only [hk0t, ↓reduceIte, Prod.mk.injEq] at h; cases h.2.2
                      · have hk0f : ((trimLeftSlash ((trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)).extract (bsl + 1) (trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)).size)).size == 0) = false := beq_false_of_ne hk0
                        simp only [hk0f, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
                        rw [← h.2.1]
                        exact htrim_key_prop _ (by omega)
    have hbase_step : ∀ base0 : OdinString,
        (let (base, qpart) :=
          match firstByteIndex base0 (63 : U8) with
          | some q => (base0.extract 0 q, if q + 1 < base0.size then base0.extract q base0.size else #[])
          | none => (base0, #[])
        match firstSubIndex base sColonSlashSlash with
        | some sep =>
          if sep = 0 then (#[], #[], false)
          else
            let scheme := asciiToLowerStr (base.extract 0 sep)
            let rest := base.extract (sep + 3) base.size
            if scheme == sS3 || scheme == sR2 then
              match firstByteIndex rest (47 : U8) with
              | some sl =>
                if sl = 0 then (#[], #[], false)
                else
                  let k := trimLeftSlash (rest.extract (sl + 1) rest.size)
                  if k.size == 0 then (#[], #[], false)
                  else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ qpart, k, true)
              | none => (#[], #[], false)
            else if scheme == sHttp || scheme == sHttps then
              match firstByteIndex rest (47 : U8) with
              | some sl =>
                if sl = 0 then (#[], #[], false)
                else
                  let after := trimLeftSlash (rest.extract (sl + 1) rest.size)
                  match firstByteIndex after (47 : U8) with
                  | some bsl =>
                    if bsl = 0 then (#[], #[], false)
                    else
                      let k := trimLeftSlash (after.extract (bsl + 1) after.size)
                      if k.size == 0 then (#[], #[], false)
                      else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ sSlash ++ after.extract 0 bsl ++ qpart, k, true)
                  | none => (#[], #[], false)
              | none => (#[], #[], false)
            else (#[], #[], false)
        | none => (#[], #[], false)) = (bdsn, key, true) →
        ∃ hpos : key.size > 0, key[0]'hpos ≠ (47 : U8) := by
      intro base0 h0
      cases hq : firstByteIndex base0 (63 : U8) with
      | none => simp only [hq] at h0; exact hstep _ _ h0
      | some q => simp only [hq] at h0; exact hstep _ _ h0
    cases hh : firstByteIndex (odinStringTrimSpace uri) (35 : U8) with
    | none => simp only [hh] at hsp; exact hbase_step _ hsp
    | some h => simp only [hh] at hsp; exact hbase_step _ hsp
  · intro uri bdsn key hasc hmax hok
    rw [split_uri_key_exact uri hasc hmax] at hok
    have hsp := Result.ok.inj hok
    unfold splitUriKeySpec at hsp
    have hstep : ∀ base qpart : OdinString,
        (match firstSubIndex base sColonSlashSlash with
         | some sep =>
           if sep = 0 then (#[], #[], false)
           else
             let scheme := asciiToLowerStr (base.extract 0 sep)
             let rest := base.extract (sep + 3) base.size
             if scheme == sS3 || scheme == sR2 then
               match firstByteIndex rest (47 : U8) with
               | some sl =>
                 if sl = 0 then (#[], #[], false)
                 else
                   let k := trimLeftSlash (rest.extract (sl + 1) rest.size)
                   if k.size == 0 then (#[], #[], false)
                   else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ qpart, k, true)
               | none => (#[], #[], false)
             else if scheme == sHttp || scheme == sHttps then
               match firstByteIndex rest (47 : U8) with
               | some sl =>
                 if sl = 0 then (#[], #[], false)
                 else
                   let after := trimLeftSlash (rest.extract (sl + 1) rest.size)
                   match firstByteIndex after (47 : U8) with
                   | some bsl =>
                     if bsl = 0 then (#[], #[], false)
                     else
                       let k := trimLeftSlash (after.extract (bsl + 1) after.size)
                       if k.size == 0 then (#[], #[], false)
                       else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ sSlash ++ after.extract 0 bsl ++ qpart, k, true)
                   | none => (#[], #[], false)
               | none => (#[], #[], false)
             else (#[], #[], false)
         | none => (#[], #[], false)) = (bdsn, key, false) → bdsn = #[] ∧ key = #[] := by
      intro base qpart h
      cases hsep : firstSubIndex base sColonSlashSlash with
      | none => simp only [hsep, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩
      | some sep =>
        simp only [hsep] at h
        by_cases hsep0 : sep = 0
        · simp only [hsep0, ↓reduceIte, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩
        · simp only [hsep0, ↓reduceIte] at h
          cases hs3 : (asciiToLowerStr (base.extract 0 sep) == sS3 || asciiToLowerStr (base.extract 0 sep) == sR2) with
          | true =>
            simp only [hs3, ↓reduceIte] at h
            cases hsl : firstByteIndex (base.extract (sep + 3) base.size) (47 : U8) with
            | none => simp only [hsl, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩
            | some sl =>
              simp only [hsl] at h
              by_cases hsl0 : sl = 0
              · simp only [hsl0, ↓reduceIte, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩
              · simp only [hsl0, ↓reduceIte] at h
                cases hk0 : ((trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)).size == 0) with
                | true => simp only [hk0, ↓reduceIte, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩
                | false => simp only [hk0, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h; cases h.2.2
          | false =>
            simp only [hs3, Bool.false_eq_true, ↓reduceIte] at h
            cases hht : (asciiToLowerStr (base.extract 0 sep) == sHttp || asciiToLowerStr (base.extract 0 sep) == sHttps) with
            | false => simp only [hht, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩
            | true =>
              simp only [hht, ↓reduceIte] at h
              cases hsl : firstByteIndex (base.extract (sep + 3) base.size) (47 : U8) with
              | none => simp only [hsl, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩
              | some sl =>
                simp only [hsl] at h
                by_cases hsl0 : sl = 0
                · simp only [hsl0, ↓reduceIte, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩
                · simp only [hsl0, ↓reduceIte] at h
                  cases hbsl : firstByteIndex (trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)) (47 : U8) with
                  | none => simp only [hbsl, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩
                  | some bsl =>
                    simp only [hbsl] at h
                    by_cases hbsl0 : bsl = 0
                    · simp only [hbsl0, ↓reduceIte, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩
                    · simp only [hbsl0, ↓reduceIte] at h
                      cases hk0 : ((trimLeftSlash ((trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)).extract (bsl + 1) (trimLeftSlash ((base.extract (sep + 3) base.size).extract (sl + 1) (base.extract (sep + 3) base.size).size)).size)).size == 0) with
                      | true => simp only [hk0, ↓reduceIte, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩
                      | false => simp only [hk0, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h; cases h.2.2
    have hbase_step : ∀ base0 : OdinString,
        (let (base, qpart) :=
          match firstByteIndex base0 (63 : U8) with
          | some q => (base0.extract 0 q, if q + 1 < base0.size then base0.extract q base0.size else #[])
          | none => (base0, #[])
        match firstSubIndex base sColonSlashSlash with
        | some sep =>
          if sep = 0 then (#[], #[], false)
          else
            let scheme := asciiToLowerStr (base.extract 0 sep)
            let rest := base.extract (sep + 3) base.size
            if scheme == sS3 || scheme == sR2 then
              match firstByteIndex rest (47 : U8) with
              | some sl =>
                if sl = 0 then (#[], #[], false)
                else
                  let k := trimLeftSlash (rest.extract (sl + 1) rest.size)
                  if k.size == 0 then (#[], #[], false)
                  else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ qpart, k, true)
              | none => (#[], #[], false)
            else if scheme == sHttp || scheme == sHttps then
              match firstByteIndex rest (47 : U8) with
              | some sl =>
                if sl = 0 then (#[], #[], false)
                else
                  let after := trimLeftSlash (rest.extract (sl + 1) rest.size)
                  match firstByteIndex after (47 : U8) with
                  | some bsl =>
                    if bsl = 0 then (#[], #[], false)
                    else
                      let k := trimLeftSlash (after.extract (bsl + 1) after.size)
                      if k.size == 0 then (#[], #[], false)
                      else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ sSlash ++ after.extract 0 bsl ++ qpart, k, true)
                  | none => (#[], #[], false)
              | none => (#[], #[], false)
            else (#[], #[], false)
        | none => (#[], #[], false)) = (bdsn, key, false) → bdsn = #[] ∧ key = #[] := by
      intro base0 h0
      cases hq : firstByteIndex base0 (63 : U8) with
      | none => simp only [hq] at h0; exact hstep _ _ h0
      | some q => simp only [hq] at h0; exact hstep _ _ h0
    cases hh : firstByteIndex (odinStringTrimSpace uri) (35 : U8) with
    | none => simp only [hh] at hsp; exact hbase_step _ hsp
    | some h => simp only [hh] at hsp; exact hbase_step _ hsp

/-- Golden `s3://` and `r2://` parsing and malformed URI rejection witnesses for `split_uri_key`. -/
theorem split_uri_key_golden_and_malformed :
    split_uri_key strS3Simple = .ok (strS3Bucket, strKeyDirFile, true) ∧
    split_uri_key strS3Query = .ok (strS3BucketQuery, strKeyAB, true) ∧
    split_uri_key strR2Query = .ok (strR2BucketQuery, strKeyLogs, true) ∧
    split_uri_key #[] = .ok (#[], #[], false) ∧
    split_uri_key strSpaces = .ok (#[], #[], false) ∧
    split_uri_key strNoScheme = .ok (#[], #[], false) ∧
    split_uri_key strEmptyScheme = .ok (#[], #[], false) ∧
    split_uri_key strEmptyBucket = .ok (#[], #[], false) ∧
    split_uri_key strNoKey = .ok (#[], #[], false) ∧
    split_uri_key strTrailSlash = .ok (#[], #[], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [split_uri_key_exact _ (isAscii_const (by decide)) (le_i64Max_of_lt (by decide))]; decide +kernel)

/-- Machine-checked fix-correctness proofs verifying all Stage 23 `split_uri_key` bugs are fixed:
    1. `http://localhost:9000/mybucket/dir/file.parquet` -> `bucket_dsn = "http://localhost:9000/mybucket"`,
       `key = "dir/file.parquet"` (path-style bucket preserved!).
    2. `https://s3.example.com/mybucket/key.csv` -> `bucket_dsn = "https://s3.example.com/mybucket"`,
       `key = "key.csv"`.
    3. `ftp://bucket/key` -> rejected `("", "", false)`.
    4. `s3://bucket//path/file` -> leading `'/'` stripped (`key = "path/file"`).
    5. `s3://bucket/k?` -> dangling `'?'` dropped (`bucket_dsn = "s3://bucket"`).
    6. `s3://bucket/k#frag` -> URL fragment `#frag` stripped (`key = "k"`). -/
theorem split_uri_key_bugfixes :
    split_uri_key strHttpUri = .ok (strHttpFixedBdsn, strKeyDirFile, true) ∧
    split_uri_key strHttpsUri = .ok (strHttpsFixedBdsn, strKeyCsv, true) ∧
    split_uri_key strFtpUri = .ok (#[], #[], false) ∧
    split_uri_key strDoubleSlashUri = .ok (strS3BucketPlain, strCleanPathFile, true) ∧
    split_uri_key strDanglingQUri = .ok (strS3BucketPlain, strKeyK, true) ∧
    split_uri_key strFragUri = .ok (strS3BucketPlain, strKeyK, true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [split_uri_key_exact _ (isAscii_const (by decide)) (le_i64Max_of_lt (by decide))]; decide +kernel)

/-! ## 2. `http_os.odin:full_s3_key` — Exactness, Laws & Nil-Safety / Double-Slash Fix -/

/-- Universal exact specification and UB-freedom of patched `http_os.odin:full_s3_key` on a non-nil `DB`. -/
theorem full_s3_key_exact (d : DB) (rel : OdinString)
    (hmax : ((d.cfg.prefix_.size + 1 + rel.size : Nat) : Int) ≤ i64MaxInt) :
    full_s3_key (some d) rel = .ok (fullS3KeySpec d.cfg.prefix_ rel, some d) := by
  unfold full_s3_key fullS3KeySpec
  have htl := odinStringTrimLeft_slash_ok rel
  have htr := odinStringTrimRight_slash_ok d.cfg.prefix_
  simp only [sSlash] at htl htr ⊢
  rw [htl, result_bind_ok]
  have hc_le : (trimLeftSlash rel).size ≤ rel.size := trimLeftSlash_size_le rel
  have hp_le : (trimRightSlash d.cfg.prefix_).size ≤ d.cfg.prefix_.size := trimRightSlash_size_le d.cfg.prefix_
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut, result_bind_ok]
  rw [htr, result_bind_ok]
  by_cases hp : (trimRightSlash d.cfg.prefix_ == (#[] : OdinString)) = true
  · simp [hp]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (trimLeftSlash rel == (#[] : OdinString)) = true
    · simp only [hc, ↓reduceIte]
      have hcat := odinStringConcatenate_two (trimRightSlash d.cfg.prefix_) sSlash (by simp [sSlash]; omega)
      simp only [sSlash] at hcat ⊢
      rw [hcat, result_bind_ok]; rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hcat := odinStringConcatenate_three (trimRightSlash d.cfg.prefix_) sSlash (trimLeftSlash rel) (by simp [sSlash]; omega)
      simp only [sSlash] at hcat ⊢
      rw [hcat, result_bind_ok]; rfl

/-- Universal algebraic laws of patched `full_s3_key`:
    (1) leading `'/'` invariance (`full_s3_key (some d) ("/" ++ rel) = full_s3_key (some d) rel`),
    (2) non-empty trimmed prefix always produces a key starting with `trimRightSlash prefix ++ "/"`. -/
theorem full_s3_key_laws :
    (∀ (d : DB) (rel : OdinString),
      ((d.cfg.prefix_.size + 2 + rel.size : Nat) : Int) ≤ i64MaxInt →
      full_s3_key (some d) (sSlash ++ rel) = full_s3_key (some d) rel) ∧
    (∀ (d : DB) (rel : OdinString),
      trimRightSlash d.cfg.prefix_ ≠ #[] →
      ((d.cfg.prefix_.size + 1 + rel.size : Nat) : Int) ≤ i64MaxInt →
      ∃ out, full_s3_key (some d) rel = .ok (out, some d) ∧
        odinStringHasPrefix out (trimRightSlash d.cfg.prefix_ ++ sSlash) = true) := by
  refine ⟨?_, ?_⟩
  · intro d rel hmax
    have h1 : (sSlash ++ rel).size = 1 + rel.size := by simp [sSlash]
    rw [full_s3_key_exact d (sSlash ++ rel) (by omega), full_s3_key_exact d rel (by omega)]
    congr 1; congr 1
    unfold fullS3KeySpec trimLeftSlash
    have hlist : (sSlash ++ rel).toList = (47 : U8) :: rel.toList := by simp [sSlash]
    rw [hlist]
    rfl
  · intro d rel hne hmax
    refine ⟨fullS3KeySpec d.cfg.prefix_ rel, full_s3_key_exact d rel hmax, ?_⟩
    unfold fullS3KeySpec
    have hpe : (trimRightSlash d.cfg.prefix_ == #[]) = false := beq_false_of_ne hne
    simp only [hpe, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (trimLeftSlash rel == #[]) = true
    · simp only [hc, ↓reduceIte, odinStringHasPrefix]
      have hsz : (trimRightSlash d.cfg.prefix_ ++ sSlash).size ≥ (trimRightSlash d.cfg.prefix_ ++ sSlash).size := Nat.le_refl _
      have hex : (trimRightSlash d.cfg.prefix_ ++ sSlash).extract 0 (trimRightSlash d.cfg.prefix_ ++ sSlash).size = trimRightSlash d.cfg.prefix_ ++ sSlash := by
        apply Array.ext
        · simp [Array.size_extract]
        · intro i hi1 hi2; rw [Array.getElem_extract]; simp
      simp only [decide_eq_true hsz, hex, beq_self_eq_true, Bool.and_self]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, odinStringHasPrefix]
      have hsz : (trimRightSlash d.cfg.prefix_ ++ sSlash ++ trimLeftSlash rel).size ≥ (trimRightSlash d.cfg.prefix_ ++ sSlash).size := by
        simp [Array.size_append]
      have hex : (trimRightSlash d.cfg.prefix_ ++ sSlash ++ trimLeftSlash rel).extract 0 (trimRightSlash d.cfg.prefix_ ++ sSlash).size = trimRightSlash d.cfg.prefix_ ++ sSlash := by
        apply Array.ext
        · simp [Array.size_extract, Array.size_append]
        · intro i hi1 hi2
          rw [Array.getElem_extract, Array.getElem_append_left (by omega)]
          simp
      simp only [decide_eq_true hsz, hex, beq_self_eq_true, Bool.and_self]

/-- Machine-checked fix-correctness proofs for patched `http_os.odin:full_s3_key`:
    1. Universal nil-safety: `full_s3_key none rel = .ok (trimLeftSlash rel, none)` for EVERY `rel`
       (eliminating the Stage 23 nil-pointer dereference UB!).
    2. Double-slash fix: `prefix = "data/"` + `"file.csv"` → `"data/file.csv"` (NO `"data//file.csv"`!).
    3. Golden cases preserved (`"///a/b"`, `"///"`, empty prefix). -/
theorem full_s3_key_nil_safe_and_double_slash_fix :
    (∀ rel : OdinString, full_s3_key none rel = .ok (trimLeftSlash rel, none)) ∧
    full_s3_key (some (mkDBWithPrefix strPrefixDataSlash)) strFileCsv =
      .ok (strFullDataFileCsv, some (mkDBWithPrefix strPrefixDataSlash)) ∧
    full_s3_key (some (mkDBWithPrefix strPrefixData)) strRelSlashes =
      .ok (strFullDataAB, some (mkDBWithPrefix strPrefixData)) ∧
    full_s3_key (some (mkDBWithPrefix strPrefixData)) strRelOnlySlashes =
      .ok (strPrefixDataSlash, some (mkDBWithPrefix strPrefixData)) ∧
    full_s3_key (some (mkDBWithPrefix #[])) strRelSlashes =
      .ok (strKeyAB, some (mkDBWithPrefix #[])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rel
    unfold full_s3_key
    have htl := odinStringTrimLeft_slash_ok rel
    simp only [sSlash] at htl ⊢
    rw [htl]
    rfl
  · rw [full_s3_key_exact _ _ (le_i64Max_of_lt (by decide))]
    exact congrArg (fun x => Result.ok (x, some _)) (by decide +kernel)
  · rw [full_s3_key_exact _ _ (le_i64Max_of_lt (by decide))]
    exact congrArg (fun x => Result.ok (x, some _)) (by decide +kernel)
  · rw [full_s3_key_exact _ _ (le_i64Max_of_lt (by decide))]
    exact congrArg (fun x => Result.ok (x, some _)) (by decide +kernel)
  · rw [full_s3_key_exact _ _ (le_i64Max_of_lt (by decide))]
    exact congrArg (fun x => Result.ok (x, some _)) (by decide +kernel)

/-! ## 3. `http_os.odin:is_retryable_status` — Exact Characterization -/

/-- Exact specification, iff characterization, and boundary witnesses (including HTTP 408
    Request Timeout not being retried) for `http_os.odin:is_retryable_status`. -/
theorem is_retryable_status_exact :
    (∀ status : I64, is_retryable_status status = .ok (isRetryableStatusSpec status)) ∧
    (∀ status : I64, is_retryable_status status = .ok true ↔
      status = (429 : I64) ∨ status = (500 : I64) ∨ status = (502 : I64) ∨
      status = (503 : I64) ∨ status = (504 : I64)) ∧
    is_retryable_status (200 : I64) = .ok false ∧
    is_retryable_status (404 : I64) = .ok false ∧
    is_retryable_status (408 : I64) = .ok false ∧
    is_retryable_status (412 : I64) = .ok false ∧
    is_retryable_status (429 : I64) = .ok true ∧
    is_retryable_status (500 : I64) = .ok true ∧
    is_retryable_status (501 : I64) = .ok false ∧
    is_retryable_status (502 : I64) = .ok true ∧
    is_retryable_status (503 : I64) = .ok true ∧
    is_retryable_status (504 : I64) = .ok true ∧
    is_retryable_status (-1 : I64) = .ok false := by
  refine ⟨fun _ => rfl, ?_, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro status
  unfold is_retryable_status
  simp only [pure, Result.ok.injEq, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h
    rcases h with (((h | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · intro h
    rcases h with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-! ## 4. `sigv4.odin:uri_encode` & `sigv4.odin:uri_decode` — Exactness, Universal Round-Trip & Bugs -/

private theorem hex_upper_get (n : Nat) (hn : n < 16) :
    sliceGetU64 sigv4_HEX_UPPER (UInt64.ofNat n) = .ok (hexUpperByte n) := by
  unfold sliceGetU64
  have hnat : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt64.ofNat n).toNat < sigv4_HEX_UPPER.size := by
    rw [hnat]; change n < 16; exact hn
  simp only [hlt, ↓reduceDIte]
  have hval : sigv4_HEX_UPPER[(UInt64.ofNat n).toNat]'hlt = hexUpperByte n := by
    simp only [hnat]
    match n, hn with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
    | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
    | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
    | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
    | _ + 16, h => omega
  rw [hval]

private theorem u8Shr_4_eq (c : U8) :
    u8Shr c (4 : U8) = .ok (UInt8.ofNat (c.toNat / 16)) := by
  unfold u8Shr
  have hlt : ¬ ((4 : U8).toNat ≥ 8) := by decide
  simp only [hlt, ↓reduceIte]
  apply congrArg Result.ok
  apply UInt8.toNat_inj.mp
  change (c >>> (4 : U8)).toNat = (UInt8.ofNat (c.toNat / 16)).toNat
  rw [UInt8.toNat_shiftRight, UInt8.toNat_ofNat']
  have hc : c.toNat < 256 := c.toNat_lt
  have h4 : (4 : U8).toNat % 8 = 4 := rfl
  rw [h4, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

private theorem u8_and_15_toU64 (c : U8) :
    u8ToU64 (c &&& (15 : U8)) = UInt64.ofNat (c.toNat % 16) := by
  apply UInt64.toNat_inj.mp
  unfold u8ToU64
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and, UInt64.toNat_ofNat']
  have h15 : (15 : U8).toNat = 15 := rfl
  rw [h15]
  have hand : c.toNat &&& 15 = c.toNat % 16 := by
    have h := Nat.and_two_pow_sub_one_eq_mod c.toNat 4
    simpa using h
  have hmod : c.toNat % 16 < 2 ^ 64 := by omega
  rw [hand, Nat.mod_eq_of_lt hmod]

private theorem u8_div16_toU64 (c : U8) :
    u8ToU64 (UInt8.ofNat (c.toNat / 16)) = UInt64.ofNat (c.toNat / 16) := by
  apply UInt64.toNat_inj.mp
  unfold u8ToU64
  have hc : c.toNat < 256 := c.toNat_lt
  rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private def uriEncodeBody (s : OdinString) (encode_slash : Bool) (i : I64) (acc : OdinString) :
    Result (LoopStep OdinString OdinString) := do
  let mut b : OdinString := acc
  let __init_24 : U8 := (← sliceGet s i)
  let mut c : U8 := __init_24
  let __init_25 : OdinBool := (((((((((c >= (65 : U8)) && (c <= (90 : U8)))) || (((c >= (97 : U8)) && (c <= (122 : U8))))) || (((c >= (48 : U8)) && (c <= (57 : U8))))) || (c == (45 : U8))) || (c == (95 : U8))) || (c == (46 : U8))) || (c == (126 : U8)))
  let mut unres : OdinBool := __init_25
  if (unres || (((!(encode_slash)) && (c == (47 : U8))))) then do
    b := b.push c
  else do
    b := b.push (37 : U8)
    b := b.push (← sliceGetU64 sigv4_HEX_UPPER (u8ToU64 (← u8Shr c (4 : U8))))
    b := b.push (← sliceGetU64 sigv4_HEX_UPPER (u8ToU64 (c &&& (15 : U8))))
  return LoopStep.cont b

private theorem uriEncodeBody_step (s : OdinString) (encode_slash : Bool) (cur : Nat)
    (acc : OdinString) (hi : cur < s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    uriEncodeBody s encode_slash (Int64.ofInt (cur : Int)) acc =
      .ok (.cont ((acc.toList ++ uriEncodeByte encode_slash (s[cur]'hi)).toArray)) := by
  unfold uriEncodeBody
  have hcur_int : (Int64.ofInt (cur : Int)).toInt = (cur : Int) := int64_toInt_ofInt_nat (by omega)
  have hget : sliceGet s (Int64.ofInt (cur : Int)) = .ok (s[cur]'hi) :=
    sliceGet_ok_toInt s _ cur hcur_int hi
  simp only [bind, pure, hget]
  have hcond_eq :
      (((((((((((s[cur]'hi) >= (65 : U8)) && ((s[cur]'hi) <= (90 : U8)))) || ((((s[cur]'hi) >= (97 : U8)) && ((s[cur]'hi) <= (122 : U8))))) || ((((s[cur]'hi) >= (48 : U8)) && ((s[cur]'hi) <= (57 : U8))))) || ((s[cur]'hi) == (45 : U8))) || ((s[cur]'hi) == (95 : U8))) || ((s[cur]'hi) == (46 : U8))) || ((s[cur]'hi) == (126 : U8))) || (((!(encode_slash)) && ((s[cur]'hi) == (47 : U8))))) =
      (isUriUnreserved (s[cur]'hi) || (!encode_slash && (s[cur]'hi) == (47 : U8))) := rfl
  rw [hcond_eq]
  unfold uriEncodeByte
  by_cases hc : (isUriUnreserved (s[cur]'hi) || (!encode_slash && (s[cur]'hi) == (47 : U8))) = true
  · simp only [hc, ↓reduceIte]
    congr 1; congr 1
    apply Array.toList_inj.mp; simp
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hclt : (s[cur]'hi).toNat < 256 := (s[cur]'hi).toNat_lt
    rw [u8Shr_4_eq (s[cur]'hi)]
    dsimp only
    rw [u8_div16_toU64 (s[cur]'hi), hex_upper_get ((s[cur]'hi).toNat / 16) (by omega),
        u8_and_15_toU64 (s[cur]'hi), hex_upper_get ((s[cur]'hi).toNat % 16) (by omega)]
    dsimp only
    congr 1; congr 1
    apply Array.toList_inj.mp; simp [List.append_assoc]

private theorem uri_encode_loop_eq (s : OdinString) (encode_slash : Bool)
    (cur rem : Nat) (acc : OdinString)
    (hcur : cur + rem = s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    rangeLoopNat (cur : Int) rem acc (uriEncodeBody s encode_slash) =
      .ok (.done ((acc.toList ++ uriEncodeList encode_slash (s.toList.drop cur)).toArray)) := by
  induction rem generalizing cur acc with
  | zero =>
    unfold rangeLoopNat
    have hdrop : s.toList.drop cur = [] := List.drop_eq_nil_iff.mpr (by simpa using (show s.size ≤ cur by omega))
    simp [hdrop, uriEncodeList]
  | succ r ih =>
    unfold rangeLoopNat
    have hi : cur < s.size := by omega
    have hdrop : s.toList.drop cur = s[cur]'hi :: s.toList.drop (cur + 1) := by
      have hg : s.toList[cur]'(by simpa using hi) = s[cur]'hi := rfl
      rw [← hg]; exact List.drop_eq_getElem_cons (by simpa using hi)
    rw [hdrop, uriEncodeList]
    have hstep_b := uriEncodeBody_step s encode_slash cur acc hi hmax
    simp only [bind, hstep_b]
    have hcast : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
    rw [hcast, ih (cur + 1) ((acc.toList ++ uriEncodeByte encode_slash (s[cur]'hi)).toArray) (by omega)]
    congr 1; congr 1
    apply Array.toList_inj.mp
    simp [List.append_assoc]

/-- Universal exact specification and UB-freedom of `sigv4.odin:uri_encode`. -/
theorem sigv4_uri_encode_exact (s : OdinString) (encode_slash : Bool)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    sigv4_uri_encode s encode_slash = .ok (uriEncodeSpec s encode_slash) := by
  unfold sigv4_uri_encode uriEncodeSpec
  rw [sliceLen_ok s hmax]
  unfold rangeLoop
  have h0 : (0 : I64).toInt = 0 := rfl
  have hsz : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat hmax
  change (do
    match ← (if (0 : I64).toInt < (Int64.ofInt (s.size : Int)).toInt then
      rangeLoopNat (0 : I64).toInt ((Int64.ofInt (s.size : Int)).toInt - (0 : I64).toInt).toNat #[] (uriEncodeBody s encode_slash)
    else .ok (.done #[])) with
    | .ret r => return r
    | .done d => return d) = .ok (uriEncodeList encode_slash s.toList).toArray
  rw [h0, hsz]
  by_cases hpos : (0 : Int) < (s.size : Int)
  · simp only [hpos, ↓reduceIte, Int.sub_zero, Int.toNat_natCast]
    have hloop := uri_encode_loop_eq s encode_slash 0 s.size #[] (by omega) hmax
    have h0' : ((0 : Nat) : Int) = (0 : Int) := rfl
    rw [h0', List.drop_zero] at hloop
    rw [hloop]
    simp
  · have hsz0 : s.size = 0 := by omega
    have hlist0 : s.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz0)
    simp [hsz0, hlist0, uriEncodeList]

private theorem hexUpperByte_lt128 (n : Nat) (hn : n < 16) : hexUpperByte n < (128 : U8) := by
  match n, hn with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
  | 8, _ => decide | 9, _ => decide | 10, _ => decide | 11, _ => decide
  | 12, _ => decide | 13, _ => decide | 14, _ => decide | 15, _ => decide
  | _ + 16, h => omega

private theorem uriEncodeList_len_bounds (enc : Bool) (l : List U8) :
    l.length ≤ (uriEncodeList enc l).length ∧ (uriEncodeList enc l).length ≤ 3 * l.length := by
  induction l with
  | nil => simp [uriEncodeList]
  | cons c rest ih =>
    simp only [uriEncodeList, List.length_append, List.length_cons]
    unfold uriEncodeByte
    split <;> simp <;> omega

private theorem uriEncodeList_ascii (enc : Bool) (l : List U8) :
    ∀ b ∈ uriEncodeList enc l, b < (128 : U8) := by
  induction l with
  | nil => intro b hb; simp [uriEncodeList] at hb
  | cons c rest ih =>
    intro b hb
    simp only [uriEncodeList, List.mem_append] at hb
    cases hb with
    | inl h1 =>
      unfold uriEncodeByte at h1
      by_cases hc : (isUriUnreserved c || (!enc && c == (47 : U8))) = true
      · simp only [hc, ↓reduceIte, List.mem_singleton] at h1
        subst h1
        unfold isUriUnreserved at hc
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ((((((⟨_, hhi⟩ | ⟨_, hhi⟩) | ⟨_, hhi⟩) | hEq) | hEq) | hEq) | hEq) | ⟨_, hEq⟩
        · exact UInt8.lt_iff_toNat_lt.mpr (by have := UInt8.le_iff_toNat_le.mp hhi; change b.toNat < 128; change b.toNat ≤ 90 at this; omega)
        · exact UInt8.lt_iff_toNat_lt.mpr (by have := UInt8.le_iff_toNat_le.mp hhi; change b.toNat < 128; change b.toNat ≤ 122 at this; omega)
        · exact UInt8.lt_iff_toNat_lt.mpr (by have := UInt8.le_iff_toNat_le.mp hhi; change b.toNat < 128; change b.toNat ≤ 57 at this; omega)
        · subst hEq; decide
        · subst hEq; decide
        · subst hEq; decide
        · subst hEq; decide
        · subst hEq; decide
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h1
        have hclt : c.toNat < 256 := c.toNat_lt
        rcases h1 with rfl | rfl | rfl
        · decide
        · exact hexUpperByte_lt128 (c.toNat / 16) (by omega)
        · exact hexUpperByte_lt128 (c.toNat % 16) (by omega)
    | inr h2 => exact ih b h2

/-- Universal invariants & golden vectors for `sigv4.odin:uri_encode`:
    length bounded in `[len(s), 3 * len(s)]`, strictly ASCII output, and exact slash encoding toggle. -/
theorem sigv4_uri_encode_invariants :
    (∀ s enc, (s.size : Int) ≤ i64MaxInt →
      ∃ out, sigv4_uri_encode s enc = .ok out ∧
        s.size ≤ out.size ∧ out.size ≤ 3 * s.size ∧
        (∀ j (hj : j < out.size), out[j]'hj < (128 : U8))) ∧
    sigv4_uri_encode strHelloSpace true = .ok strHelloEncSlash ∧
    sigv4_uri_encode strHelloSpace false = .ok strHelloKeepSlash := by
  refine ⟨?_, ?_, ?_⟩
  · intro s enc hmax
    refine ⟨uriEncodeSpec s enc, sigv4_uri_encode_exact s enc hmax, ?_, ?_, ?_⟩
    · have hb := (uriEncodeList_len_bounds enc s.toList).1
      simpa [uriEncodeSpec] using hb
    · have hb := (uriEncodeList_len_bounds enc s.toList).2
      simpa [uriEncodeSpec] using hb
    · intro j hj
      have hmem : (uriEncodeSpec s enc)[j]'hj ∈ uriEncodeList enc s.toList := by
        have hm := List.mem_iff_getElem.mpr ⟨j, by simpa [uriEncodeSpec] using hj, rfl⟩
        simp [uriEncodeSpec]
      exact uriEncodeList_ascii enc s.toList _ hmem
  · rw [sigv4_uri_encode_exact _ _ (le_i64Max_of_lt (by decide))]; rfl
  · rw [sigv4_uri_encode_exact _ _ (le_i64Max_of_lt (by decide))]; rfl

-- Exact specification of `sigv4_uri_decode`

private theorem uriDecodeList_cons_ne37 {c : U8} (hne : c ≠ (37 : U8)) (rest : List U8) :
    uriDecodeList (c :: rest) = c :: uriDecodeList rest := by
  cases rest with
  | nil => rfl
  | cons a r1 =>
    cases r1 with
    | nil => rfl
    | cons b r2 =>
      conv => lhs; unfold uriDecodeList
      simp [beq_false_of_ne hne]

private theorem uriDecodeList_pct_cons (h1 h2 : U8) (rest : List U8) :
    uriDecodeList ((37 : U8) :: h1 :: h2 :: rest) =
      let r := odinHexDecodeSequence #[h1, h2]
      if r.2 then r.1 :: uriDecodeList rest
      else (37 : U8) :: uriDecodeList (h1 :: h2 :: rest) := by
  conv => lhs; unfold uriDecodeList
  rfl

private theorem sliceSub_two_bytes (s : OdinString) (i : Nat) (hi : i + 2 < s.size)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceSub s (Int64.ofNat i + (1 : I64)) (Int64.ofNat i + (3 : I64)) =
      .ok #[s[i + 1]'(by omega), s[i + 2]'(by omega)] := by
  have h1 : (Int64.ofNat i + (1 : I64)).toInt = ((i + 1 : Nat) : Int) := int64_add_nat (a := i) (b := 1) (by omega)
  have h3 : (Int64.ofNat i + (3 : I64)).toInt = ((i + 3 : Nat) : Int) := int64_add_nat (a := i) (b := 3) (by omega)
  rw [sliceSub_ok_toInt s _ _ (i + 1) (i + 3) h1 h3 (by omega) (by omega)]
  apply congrArg Result.ok
  apply Array.ext
  · simp [Array.size_extract]; omega
  · intro j hj1 hj2
    rw [Array.getElem_extract]
    have hjlt : j < 2 := by simpa using hj2
    match j, hjlt with
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, h => omega

private def uriDecodeCond (s : OdinString) (st : OdinString × I64) : Result Bool := do
  let (_, i) := st
  pure (i < (← sliceLen s))

private def uriDecodeBody (s : OdinString) (st : OdinString × I64) :
    Result (LoopStep (OdinString × I64) OdinString) := do
  let (b0, i0) := st
  let mut b : OdinString := b0
  let mut i : I64 := i0
  if (← (if ((← sliceGet s i) == (37 : U8)) then (do pure (decide (((i + (2 : I64)) < (← sliceLen s))))) else pure false)) then do
    let __tup_14 := odinHexDecodeSequence (← sliceSub s (i + (1 : I64)) (i + (3 : I64)))
    let mut v : U8 := __tup_14.1
    let mut ok : OdinBool := __tup_14.2
    if ok then do
      b := b.push v
      let __asgn_15 : I64 := (3 : I64)
      let __upd_16 : I64 := i + __asgn_15
      i := __upd_16
      return LoopStep.cont (b, i)
  b := b.push (← sliceGet s i)
  let __asgn_17 : I64 := (1 : I64)
  let __upd_18 : I64 := i + __asgn_17
  i := __upd_18
  return LoopStep.cont (b, i)

private theorem uri_decode_loop_eq (s : OdinString) (i : Nat) (acc : OdinString) (fuel : Nat)
    (hi_le : i ≤ s.size) (hfuel : fuel ≥ s.size - i + 1)
    (hmax : (s.size : Int) ≤ i64MaxInt - 2) :
    whileLoop fuel (uriDecodeCond s) (uriDecodeBody s) (acc, Int64.ofNat i) =
      .ok (.done ((acc.toList ++ uriDecodeList (s.toList.drop i)).toArray, Int64.ofNat s.size)) := by
  induction fuel generalizing i acc with
  | zero => omega
  | succ f ih =>
    unfold whileLoop
    have hsmax : (s.size : Int) ≤ i64MaxInt := by omega
    have hi_int : (Int64.ofNat i).toInt = (i : Int) := int64_toInt_ofNat (by omega)
    have hsz_int : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat hsmax
    by_cases hlt : i < s.size
    · have hcond : uriDecodeCond s (acc, Int64.ofNat i) = .ok true := by
        unfold uriDecodeCond
        rw [sliceLen_ok s hsmax]
        have hp : Int64.ofNat i < Int64.ofInt (s.size : Int) :=
          (int64_lt_iff _ _).mpr (by rw [hi_int, hsz_int]; omega)
        simp [decide_eq_true hp]
      have hdrop : s.toList.drop i = s[i]'hlt :: s.toList.drop (i + 1) := by
        have hg : s.toList[i]'(by simpa using hlt) = s[i]'hlt := rfl
        rw [← hg]; exact List.drop_eq_getElem_cons (by simpa using hlt)
      have hi1 : Int64.ofNat i + (1 : I64) = Int64.ofNat (i + 1) :=
        int64_ofNat_add_const i 1 (by omega)
      have hget : sliceGet s (Int64.ofNat i) = .ok (s[i]'hlt) :=
        sliceGet_ok_toInt s _ i hi_int hlt
      by_cases hpct : (s[i]'hlt == (37 : U8)) = true
      · have h37 : s[i]'hlt = (37 : U8) := beq_iff_eq.mp hpct
        have hi2_int : (Int64.ofNat i + (2 : I64)).toInt = ((i + 2 : Nat) : Int) :=
          int64_add_nat (a := i) (b := 2) (by omega)
        by_cases hroom : i + 2 < s.size
        · have hdrop1 : s.toList.drop (i + 1) =
              s[i + 1]'(by omega) :: s[i + 2]'(by omega) :: s.toList.drop (i + 3) := by
            have h1 : s.toList.drop (i + 1) = s[i + 1]'(by omega) :: s.toList.drop (i + 2) := by
              have hg : s.toList[i + 1]'(by simpa using (show i + 1 < s.size by omega)) = s[i + 1]'(by omega) := rfl
              rw [← hg]; exact List.drop_eq_getElem_cons (by simpa using (show i + 1 < s.size by omega))
            have h2 : s.toList.drop (i + 2) = s[i + 2]'(by omega) :: s.toList.drop (i + 3) := by
              have hg : s.toList[i + 2]'(by simpa using hroom) = s[i + 2]'(by omega) := rfl
              rw [← hg]; exact List.drop_eq_getElem_cons (by simpa using hroom)
            rw [h1, h2]
          have hdrop3 : s.toList.drop i =
              (37 : U8) :: s[i + 1]'(by omega) :: s[i + 2]'(by omega) :: s.toList.drop (i + 3) := by
            rw [hdrop, h37, hdrop1]
          have hroom_b : decide (Int64.ofNat i + (2 : I64) < Int64.ofInt (s.size : Int)) = true :=
            decide_eq_true ((int64_lt_iff _ _).mpr (by rw [hi2_int, hsz_int]; omega))
          have hsub := sliceSub_two_bytes s i hroom hsmax
          by_cases hdec : (odinHexDecodeSequence #[s[i + 1]'(by omega), s[i + 2]'(by omega)]).2 = true
          · have hi3 : Int64.ofNat i + (3 : I64) = Int64.ofNat (i + 3) :=
              int64_ofNat_add_const i 3 (by omega)
            have hbody : uriDecodeBody s (acc, Int64.ofNat i) =
                .ok (.cont (acc.push (odinHexDecodeSequence #[s[i + 1]'(by omega), s[i + 2]'(by omega)]).1, Int64.ofNat (i + 3))) := by
              unfold uriDecodeBody
              simp only [bind, pure, hget, hpct, ↓reduceIte, sliceLen_ok s hsmax, hroom_b]
              rw [hsub]
              simp only [hdec, ↓reduceIte, hi3]
            simp only [bind, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbody]
            rw [ih (i + 3) _ (by omega) (by omega), hdrop3, uriDecodeList_pct_cons]
            simp only [hdec, ↓reduceIte]
            congr 1; congr 1; congr 1
            apply Array.toList_inj.mp; simp [List.append_assoc]
          · have hbody : uriDecodeBody s (acc, Int64.ofNat i) =
                .ok (.cont (acc.push (s[i]'hlt), Int64.ofNat (i + 1))) := by
              unfold uriDecodeBody
              simp only [bind, pure, hget, hpct, ↓reduceIte, sliceLen_ok s hsmax, hroom_b]
              rw [hsub]
              simp only [hdec, Bool.false_eq_true, ↓reduceIte, hi1]
            simp only [bind, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbody]
            rw [ih (i + 1) _ (by omega) (by omega), hdrop3, uriDecodeList_pct_cons]
            simp only [hdec, Bool.false_eq_true, ↓reduceIte]
            congr 1; congr 1; congr 1
            apply Array.toList_inj.mp
            rw [hdrop1, h37]; simp [List.append_assoc]
        · have hroom_b : decide (Int64.ofNat i + (2 : I64) < Int64.ofInt (s.size : Int)) = false :=
            decide_eq_false (fun h => by have := (int64_lt_iff _ _).mp h; rw [hi2_int, hsz_int] at this; omega)
          have hbody : uriDecodeBody s (acc, Int64.ofNat i) =
              .ok (.cont (acc.push (s[i]'hlt), Int64.ofNat (i + 1))) := by
            unfold uriDecodeBody
            simp only [bind, pure, hget, hpct, ↓reduceIte, sliceLen_ok s hsmax, hroom_b,
              Bool.false_eq_true, hi1]
          simp only [bind, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbody]
          rw [ih (i + 1) _ (by omega) (by omega)]
          congr 1; congr 1; congr 1
          apply Array.toList_inj.mp
          have hlen_tail : (s.toList.drop (i + 1)).length < 2 := by simp [List.length_drop]; omega
          have hdec_short : uriDecodeList (s.toList.drop i) = s[i]'hlt :: uriDecodeList (s.toList.drop (i + 1)) := by
            rw [hdrop]
            cases ht : s.toList.drop (i + 1) with
            | nil => simp [uriDecodeList]
            | cons a rest =>
              cases rest with
              | nil => simp [uriDecodeList]
              | cons b rest2 => simp [ht] at hlen_tail; omega
          rw [hdec_short]; simp [List.append_assoc]
      · have hne37 : s[i]'hlt ≠ (37 : U8) := fun h => hpct (beq_iff_eq.mpr h)
        have hbody : uriDecodeBody s (acc, Int64.ofNat i) =
            .ok (.cont (acc.push (s[i]'hlt), Int64.ofNat (i + 1))) := by
          unfold uriDecodeBody
          simp only [bind, pure, hget, hpct, Bool.false_eq_true, ↓reduceIte, hi1]
        simp only [bind, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbody]
        rw [ih (i + 1) _ (by omega) (by omega), hdrop, uriDecodeList_cons_ne37 hne37]
        congr 1; congr 1; congr 1
        apply Array.toList_inj.mp; simp [List.append_assoc]
    · have hi_eq : i = s.size := by omega
      subst hi_eq
      have hcond : uriDecodeCond s (acc, Int64.ofNat s.size) = .ok false := by
        unfold uriDecodeCond
        rw [sliceLen_ok s hsmax]
        have hf : decide (Int64.ofNat s.size < Int64.ofInt (s.size : Int)) = false :=
          decide_eq_false (fun h => by have := (int64_lt_iff _ _).mp h; rw [hi_int, hsz_int] at this; omega)
        simp [hf]
      have hdrop : s.toList.drop s.size = [] := List.drop_eq_nil_iff.mpr (by simp)
      simp [bind, hcond, hdrop, uriDecodeList]

/-- Universal exact specification and UB-freedom of `sigv4.odin:uri_decode`
    (for `len(s) ≤ i64Max - 2` and `fuel ≥ len(s) + 1`). -/
theorem sigv4_uri_decode_exact (fuel : Nat) (s : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt - 2)
    (hfuel : fuel ≥ s.size + 1) :
    sigv4_uri_decode fuel s = .ok (uriDecodeSpec s) := by
  unfold sigv4_uri_decode uriDecodeSpec
  have hloop := uri_decode_loop_eq s 0 #[] fuel (Nat.zero_le _) (by omega) hmax
  simp only [List.drop_zero, List.nil_append] at hloop
  change (do
    match ← whileLoop fuel (uriDecodeCond s) (uriDecodeBody s) (#[], Int64.ofNat 0) with
    | .ret r => return r
    | .done d => return d.1) = .ok (uriDecodeList s.toList).toArray
  rw [hloop]
  rfl

private theorem digitVal_hexUpperByte (n : Nat) (hn : n < 16) :
    odinDigitVal (hexUpperByte n) = n := by
  match n, hn with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
  | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
  | _ + 16, h => omega

private theorem hexUpperByte_ne_x (n : Nat) (hn : n < 16) :
    hexUpperByte n ≠ (120 : U8) ∧ hexUpperByte n ≠ (88 : U8) := by
  match n, hn with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
  | 8, _ => decide | 9, _ => decide | 10, _ => decide | 11, _ => decide
  | 12, _ => decide | 13, _ => decide | 14, _ => decide | 15, _ => decide
  | _ + 16, h => omega

private theorem hexDecode_pair_general (h1 h2 : U8) (hne_x : h2 ≠ (120 : U8)) (hne_X : h2 ≠ (88 : U8))
    (hv1 : odinDigitVal h1 < 16) (hv2 : odinDigitVal h2 < 16) :
    odinHexDecodeSequence #[h1, h2] = (UInt8.ofNat (odinDigitVal h1 * 16 + odinDigitVal h2), true) := by
  unfold odinHexDecodeSequence
  have hnot0x : ((h1 == (48 : U8)) && ((h2 == (120 : U8)) || (h2 == (88 : U8)))) = false := by
    simp [beq_false_of_ne hne_x, beq_false_of_ne hne_X]
  have hs' : (if h : 2 ≤ (#[h1, h2] : Array U8).size then
      if ((#[h1, h2] : Array U8)[0] == (48 : U8) && ((#[h1, h2] : Array U8)[1] == (120 : U8) || (#[h1, h2] : Array U8)[1] == (88 : U8))) = true then
        (#[h1, h2] : Array U8).extract 2 (#[h1, h2] : Array U8).size
      else #[h1, h2]
    else #[h1, h2]) = #[h1, h2] := by
    have h2le : 2 ≤ (#[h1, h2] : Array U8).size := Nat.le_refl 2
    simp only [h2le, ↓reduceDIte]
    change (if ((h1 == (48 : U8)) && ((h2 == (120 : U8)) || (h2 == (88 : U8)))) = true then _ else #[h1, h2]) = #[h1, h2]
    simp [hnot0x]
  dsimp only
  simp only [hs']
  have hsz2 : (#[h1, h2] : Array U8).size = 2 := rfl
  simp only [hsz2, ↓reduceDIte]
  change (if (odinDigitVal h1 < 16 && odinDigitVal h2 < 16) = true then
      (UInt8.ofNat (odinDigitVal h1 * 16 + odinDigitVal h2), true)
    else (0, false)) = _
  simp [hv1, hv2]

private theorem hexDecode_hexUpper_pair (c : U8) :
    odinHexDecodeSequence #[hexUpperByte (c.toNat / 16), hexUpperByte (c.toNat % 16)] = (c, true) := by
  have hc : c.toNat < 256 := c.toNat_lt
  have hhi : c.toNat / 16 < 16 := by omega
  have hlo : c.toNat % 16 < 16 := by omega
  obtain ⟨hne_x, hne_X⟩ := hexUpperByte_ne_x (c.toNat % 16) hlo
  rw [hexDecode_pair_general _ _ hne_x hne_X
    (by rw [digitVal_hexUpperByte _ hhi]; exact hhi)
    (by rw [digitVal_hexUpperByte _ hlo]; exact hlo)]
  rw [digitVal_hexUpperByte _ hhi, digitVal_hexUpperByte _ hlo]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

private theorem uriDecodeList_uriEncodeList (enc : Bool) (l : List U8) :
    uriDecodeList (uriEncodeList enc l) = l := by
  induction l with
  | nil => rfl
  | cons c rest ih =>
    simp only [uriEncodeList]
    unfold uriEncodeByte
    by_cases hc : (isUriUnreserved c || (!enc && c == (47 : U8))) = true
    · simp only [hc, ↓reduceIte, List.cons_append, List.nil_append]
      have hne37 : c ≠ (37 : U8) := by
        intro h37; subst h37
        simp [isUriUnreserved] at hc
      rw [uriDecodeList_cons_ne37 hne37, ih]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      rw [uriDecodeList_pct_cons, hexDecode_hexUpper_pair c]
      simp [ih]

/-- Universal lossless round-trip theorem: for EVERY arbitrary byte array `s` and BOTH
    `encode_slash` modes, `uri_decode (uri_encode s encode_slash) = s` with zero UB. -/
theorem sigv4_uri_decode_encode_roundtrip (fuel : Nat) (s : OdinString) (encode_slash : Bool)
    (hmax : ((3 * s.size : Nat) : Int) ≤ i64MaxInt - 2)
    (hfuel : fuel ≥ 3 * s.size + 1) :
    (sigv4_uri_encode s encode_slash >>= sigv4_uri_decode fuel) = .ok s := by
  have hsmax : (s.size : Int) ≤ i64MaxInt := by omega
  rw [sigv4_uri_encode_exact s encode_slash hsmax]
  change sigv4_uri_decode fuel (uriEncodeSpec s encode_slash) = .ok s
  have henc_sz : (uriEncodeSpec s encode_slash).size ≤ 3 * s.size := by
    simpa [uriEncodeSpec] using (uriEncodeList_len_bounds encode_slash s.toList).2
  rw [sigv4_uri_decode_exact fuel (uriEncodeSpec s encode_slash) (by omega) (by omega)]
  apply congrArg Result.ok
  unfold uriDecodeSpec uriEncodeSpec
  have htl : (uriEncodeList encode_slash s.toList).toArray.toList = uriEncodeList encode_slash s.toList := by simp
  rw [htl, uriDecodeList_uriEncodeList]

/-- Machine-checked counterexamples for real URL/query-param decoding bugs in `sigv4.odin:uri_decode`
    (called directly by `http_os.odin:parse_dsn` on every query parameter key & value):
    1. NUL-byte injection: `"%00"` decodes to raw NUL byte `#[0]` (passed into `curl` C-string argv!).
    2. CRLF header/URL injection: `"a%0d%0ab"` decodes raw `\r\n` into DSN query params.
    3. `'+'` preservation: `"a+b"` stays `"a+b"` (path semantics instead of form-query `+` -> space).
    4. Malformed/truncated percent escapes silently accepted without error:
       `"%ZZ"`, `"%2"`, `"%"`, and `"%0x"` (stripped `"0x"` prefix edge case in `hex.decode_sequence`). -/
theorem sigv4_uri_decode_bugs :
    sigv4_uri_decode 10 strPctNul = .ok #[(0 : U8)] ∧
    sigv4_uri_decode 20 strPctCrlf = .ok strCrlf ∧
    sigv4_uri_decode 10 strPlus = .ok strPlus ∧
    sigv4_uri_decode 10 strPctZZ = .ok strPctZZ ∧
    sigv4_uri_decode 10 strPct2 = .ok strPct2 ∧
    sigv4_uri_decode 10 strPct = .ok strPct ∧
    sigv4_uri_decode 10 strPct0x = .ok strPct0x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [sigv4_uri_decode_exact _ _ (le_i64Max2_of_lt (by decide)) (by decide)]; decide +kernel)

end TinyQueryVerified.Stage23S3DsnProof
