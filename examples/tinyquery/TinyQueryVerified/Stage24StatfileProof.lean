import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24StatfileCaptured
import TinyQueryVerified.Stage24StatfileSpec

open LeadinTrusted
open TinyQueryVerified.Stage24StatfileCaptured
open TinyQueryVerified.Stage24StatfileSpec

namespace TinyQueryVerified.Stage24StatfileProof

/-! ## Shared Helpers -/

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at hmax
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem sliceLen_ok {α : Type} (s : Array α) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]

private theorem sliceSub_full {α : Type} (s : Array α) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceSub s (0 : I64) (Int64.ofInt (s.size : Int)) = Result.ok s := by
  unfold sliceSub
  have h0 : (0 : I64).toInt = 0 := rfl
  have hhi : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat hmax
  rw [h0, hhi]
  have h1 : ¬ ((0 : Int) < 0) := by omega
  have h2 : ¬ ((0 : Int) > (s.size : Int)) := by omega
  have h3 : ¬ (s.size > s.size) := by omega
  simp only [h1, h2, Int.toNat_natCast, h3, ↓reduceIte]
  exact congrArg Result.ok (Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩))

private theorem odinStringConcatenate_two (a b : OdinString)
    (hmax : ((a.size + b.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b] = Result.ok (a ++ b) := by
  unfold odinStringConcatenate odinStringJoin
  have hsz : (#[a, b] : OdinSlice OdinString).size = 2 := rfl
  have h1 : (decide (((#[a, b] : OdinSlice OdinString).size : Int) > i64MaxInt) ||
      decide (((#[] : OdinString).size : Int) > i64MaxInt)) = false := by
    rw [hsz]; decide
  have h2 : (#[a, b] : OdinSlice OdinString).size ≠ 0 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, ↓reduceDIte]
  have hloop : odinStringJoinLoop #[a, b] #[] 1 ((#[a, b] : OdinSlice OdinString)[0]'(by omega)) =
      a ++ b := by
    have h0 : ((#[a, b] : OdinSlice OdinString)[0]'(by omega)) = a := rfl
    rw [h0, odinStringJoinLoop]
    have hlt1 : (1 : Nat) < (#[a, b] : OdinSlice OdinString).size := by omega
    simp only [hlt1, ↓reduceDIte, Array.append_empty]
    have hg1 : ((#[a, b] : OdinSlice OdinString)[1]'hlt1) = b := rfl
    rw [hg1, odinStringJoinLoop]
    have hlt2 : ¬ ((2 : Nat) < (#[a, b] : OdinSlice OdinString).size) := by omega
    simp only [hlt2, ↓reduceDIte]
  rw [hloop]
  have hres : ¬ (((a ++ b).size : Int) > i64MaxInt) := by
    simp only [Array.size_append]; omega
  simp only [hres, ↓reduceIte]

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
    rw [h0, odinStringJoinLoop]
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

private theorem odinStringConcatenate_four (a b c d : OdinString)
    (hmax : ((a.size + b.size + c.size + d.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b, c, d] = Result.ok (a ++ b ++ c ++ d) := by
  unfold odinStringConcatenate odinStringJoin
  have hsz : (#[a, b, c, d] : OdinSlice OdinString).size = 4 := rfl
  have h1 : (decide (((#[a, b, c, d] : OdinSlice OdinString).size : Int) > i64MaxInt) ||
      decide (((#[] : OdinString).size : Int) > i64MaxInt)) = false := by
    rw [hsz]; decide
  have h2 : (#[a, b, c, d] : OdinSlice OdinString).size ≠ 0 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, ↓reduceDIte]
  have hloop : odinStringJoinLoop #[a, b, c, d] #[] 1 ((#[a, b, c, d] : OdinSlice OdinString)[0]'(by omega)) =
      a ++ b ++ c ++ d := by
    have h0 : ((#[a, b, c, d] : OdinSlice OdinString)[0]'(by omega)) = a := rfl
    rw [h0, odinStringJoinLoop]
    have hlt1 : (1 : Nat) < (#[a, b, c, d] : OdinSlice OdinString).size := by omega
    simp only [hlt1, ↓reduceDIte, Array.append_empty]
    have hg1 : ((#[a, b, c, d] : OdinSlice OdinString)[1]'hlt1) = b := rfl
    rw [hg1, odinStringJoinLoop]
    have hlt2 : (2 : Nat) < (#[a, b, c, d] : OdinSlice OdinString).size := by omega
    simp only [hlt2, ↓reduceDIte, Array.append_empty]
    have hg2 : ((#[a, b, c, d] : OdinSlice OdinString)[2]'hlt2) = c := rfl
    rw [hg2, odinStringJoinLoop]
    have hlt3 : (3 : Nat) < (#[a, b, c, d] : OdinSlice OdinString).size := by omega
    simp only [hlt3, ↓reduceDIte, Array.append_empty]
    have hg3 : ((#[a, b, c, d] : OdinSlice OdinString)[3]'hlt3) = d := rfl
    rw [hg3, odinStringJoinLoop]
    have hlt4 : ¬ ((4 : Nat) < (#[a, b, c, d] : OdinSlice OdinString).size) := by omega
    simp only [hlt4, ↓reduceDIte]
  rw [hloop]
  have hres : ¬ (((a ++ b ++ c ++ d).size : Int) > i64MaxInt) := by
    simp only [Array.size_append]; omega
  simp only [hres, ↓reduceIte]

/-! ## 1. `hash_fnv64a` and `uop_hash_str` Exactness -/

private theorem fnv64a_loop_exact (data : OdinSlice U8) :
    ∀ (k : Nat) (_hk : k ≤ data.size) (acc : U64),
      @sliceLoopAux U8 U64 U64 data k acc
        (fun (b : U8) (__idx_4 : I64) (__bst_5 : U64) => do
          let mut h : U64 := __bst_5
          let __asgn_6 : U64 := ((h ^^^ (u8ToU64 b)) * (1099511628211 : U64))
          h := __asgn_6
          return LoopStep.cont h) =
      Result.ok (LoopOut.done (fnv1aList acc (data.toList.drop k))) := by
  intro k hk
  induction hrem : data.size - k generalizing k with
  | zero =>
    intro acc
    have hkeq : k = data.size := by omega
    subst hkeq
    rw [sliceLoopAux]
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    have hdrop : data.toList.drop data.size = [] := by
      rw [List.drop_eq_nil_iff, Array.length_toList]
      exact Nat.le_refl _
    rw [hdrop]; rfl
  | succ rem ih =>
    intro acc
    have hklt : k < data.size := by omega
    rw [sliceLoopAux]
    simp only [hklt, ↓reduceDIte]
    have hdrop : data.toList.drop k = data[k] :: data.toList.drop (k + 1) := by
      rw [← Array.getElem_toList hklt]
      exact List.drop_eq_getElem_cons (by simpa [Array.length_toList] using hklt)
    rw [hdrop]
    exact ih (k + 1) (by omega) (by omega) (fnv1aStep acc data[k])

private theorem hash_fnv64a_ok_exact (data : OdinSlice U8) (seed : U64)
    (hmax : (data.size : Int) ≤ i64MaxInt) :
    hash_fnv64a data seed = Result.ok (fnv1aBytes seed data) := by
  unfold hash_fnv64a sliceLoop fnv1aBytes
  have hgt : ¬ ((data.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]
  have hloop := fnv64a_loop_exact data 0 (Nat.zero_le _) seed
  rw [List.drop_zero] at hloop
  rw [hloop]
  rfl

private theorem uop_hash_str_ok_exact (h : U64) (s : OdinString)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    uop_hash_str h s = Result.ok (expectedHashStr h s) := by
  unfold uop_hash_str expectedHashStr
  change (do
    let __do_lift ← sliceSub (#v[(255 : U8)]).toArray (0 : I64) (1 : I64)
    let __do_lift_1 ← hash_fnv64a s h
    hash_fnv64a __do_lift __do_lift_1) = _
  have hsub : sliceSub (#v[(255 : U8)]).toArray (0 : I64) (1 : I64) = Result.ok #[(255 : U8)] := by
    decide
  rw [hsub, result_bind_ok, hash_fnv64a_ok_exact s h hmax, result_bind_ok]
  rw [hash_fnv64a_ok_exact #[(255 : U8)] (fnv1aBytes h s) (by decide)]
  rfl

theorem fnv64a_and_hash_str_exact :
    (∀ (data : OdinSlice U8) (seed : U64),
      (data.size : Int) ≤ i64MaxInt →
      hash_fnv64a data seed = Result.ok (fnv1aBytes seed data)) ∧
    (∀ (h : U64) (s : OdinString),
      (s.size : Int) ≤ i64MaxInt →
      uop_hash_str h s = Result.ok (expectedHashStr h s)) :=
  ⟨hash_fnv64a_ok_exact, uop_hash_str_ok_exact⟩

/-! ## 2. `sidecar_path` Exactness, Structural Invariants & Hex Injectivity -/

private theorem u8_toNat_ofNat_lt {k : Nat} (hk : k < 256) : (UInt8.ofNat k).toNat = k := by
  simp [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem odinHexDigitLower_valid (n : Nat) : isLowerHexByte (odinHexDigitLower n) := by
  unfold odinHexDigitLower isLowerHexByte
  have hmod : n % 16 < 16 := Nat.mod_lt n (by omega)
  by_cases h10 : n % 16 < 10
  · simp only [h10, ↓reduceIte]
    left
    constructor
    · exact UInt8.le_iff_toNat_le.mpr (by rw [u8_toNat_ofNat_lt (by omega)]; have : (48 : U8).toNat = 48 := rfl; omega)
    · exact UInt8.le_iff_toNat_le.mpr (by rw [u8_toNat_ofNat_lt (by omega)]; have : (57 : U8).toNat = 57 := rfl; omega)
  · simp only [h10, ↓reduceIte]
    right
    constructor
    · exact UInt8.le_iff_toNat_le.mpr (by rw [u8_toNat_ofNat_lt (by omega)]; have : (97 : U8).toNat = 97 := rfl; omega)
    · exact UInt8.le_iff_toNat_le.mpr (by rw [u8_toNat_ofNat_lt (by omega)]; have : (102 : U8).toNat = 102 := rfl; omega)

private theorem isLowerHexByte_ne_slash {b : U8} (hb : isLowerHexByte b) : b ≠ (47 : U8) := by
  intro heq
  subst heq
  rcases hb with ⟨hlo, _⟩ | ⟨hlo, _⟩
  · exact absurd hlo (by decide)
  · exact absurd hlo (by decide)

private theorem odinHexDigitLower_inj {a b : Nat} (ha : a < 16) (hb : b < 16)
    (heq : odinHexDigitLower a = odinHexDigitLower b) : a = b := by
  unfold odinHexDigitLower at heq
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
  have hnat := congrArg UInt8.toNat heq
  by_cases ha10 : a < 10 <;> by_cases hb10 : b < 10
  · simp only [ha10, hb10, ↓reduceIte] at hnat
    rw [u8_toNat_ofNat_lt (by omega), u8_toNat_ofNat_lt (by omega)] at hnat; omega
  · simp only [ha10, hb10, ↓reduceIte] at hnat
    rw [u8_toNat_ofNat_lt (by omega), u8_toNat_ofNat_lt (by omega)] at hnat; omega
  · simp only [ha10, hb10, ↓reduceIte] at hnat
    rw [u8_toNat_ofNat_lt (by omega), u8_toNat_ofNat_lt (by omega)] at hnat; omega
  · simp only [ha10, hb10, ↓reduceIte] at hnat
    rw [u8_toNat_ofNat_lt (by omega), u8_toNat_ofNat_lt (by omega)] at hnat; omega

private theorem nibble_eq_of_hex_eq {x y : U64} {k : Nat} (hk : k < 64)
    (heq : odinHexDigitLower (x >>> UInt64.ofNat k).toNat =
           odinHexDigitLower (y >>> UInt64.ofNat k).toNat) :
    (x.toNat / 2 ^ k) % 16 = (y.toNat / 2 ^ k) % 16 := by
  have hk64 : (UInt64.ofNat k).toNat = k := by
    simp [UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have hx : (x >>> UInt64.ofNat k).toNat % 16 = (x.toNat / 2 ^ k) % 16 := by
    rw [UInt64.toNat_shiftRight, hk64, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
  have hy : (y >>> UInt64.ofNat k).toNat % 16 = (y.toNat / 2 ^ k) % 16 := by
    rw [UInt64.toNat_shiftRight, hk64, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
  have hmod : odinHexDigitLower ((x >>> UInt64.ofNat k).toNat % 16) =
              odinHexDigitLower ((y >>> UInt64.ofNat k).toNat % 16) := by
    unfold odinHexDigitLower at heq ⊢
    simpa [Nat.mod_mod] using heq
  have hinj := odinHexDigitLower_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hmod
  omega

private theorem nat_eq_of_nibbles {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h0 : a % 16 = b % 16)
    (h1 : (a / 2 ^ 4) % 16 = (b / 2 ^ 4) % 16)
    (h2 : (a / 2 ^ 8) % 16 = (b / 2 ^ 8) % 16)
    (h3 : (a / 2 ^ 12) % 16 = (b / 2 ^ 12) % 16)
    (h4 : (a / 2 ^ 16) % 16 = (b / 2 ^ 16) % 16)
    (h5 : (a / 2 ^ 20) % 16 = (b / 2 ^ 20) % 16)
    (h6 : (a / 2 ^ 24) % 16 = (b / 2 ^ 24) % 16)
    (h7 : (a / 2 ^ 28) % 16 = (b / 2 ^ 28) % 16)
    (h8 : (a / 2 ^ 32) % 16 = (b / 2 ^ 32) % 16)
    (h9 : (a / 2 ^ 36) % 16 = (b / 2 ^ 36) % 16)
    (h10 : (a / 2 ^ 40) % 16 = (b / 2 ^ 40) % 16)
    (h11 : (a / 2 ^ 44) % 16 = (b / 2 ^ 44) % 16)
    (h12 : (a / 2 ^ 48) % 16 = (b / 2 ^ 48) % 16)
    (h13 : (a / 2 ^ 52) % 16 = (b / 2 ^ 52) % 16)
    (h14 : (a / 2 ^ 56) % 16 = (b / 2 ^ 56) % 16)
    (h15 : (a / 2 ^ 60) % 16 = (b / 2 ^ 60) % 16) : a = b := by
  have step : ∀ (k : Nat) (x y : Nat),
      x / 2 ^ (k + 4) = y / 2 ^ (k + 4) →
      (x / 2 ^ k) % 16 = (y / 2 ^ k) % 16 →
      x / 2 ^ k = y / 2 ^ k := by
    intro k x y hhi hlo
    have hx : x / 2 ^ k = 16 * (x / 2 ^ (k + 4)) + (x / 2 ^ k) % 16 := by
      have hdiv : x / 2 ^ k / 16 = x / 2 ^ (k + 4) := by
        rw [Nat.div_div_eq_div_mul, ← show 2 ^ k * 16 = 2 ^ (k + 4) by rw [Nat.pow_add]]
      have := Nat.div_add_mod (x / 2 ^ k) 16
      omega
    have hy : y / 2 ^ k = 16 * (y / 2 ^ (k + 4)) + (y / 2 ^ k) % 16 := by
      have hdiv : y / 2 ^ k / 16 = y / 2 ^ (k + 4) := by
        rw [Nat.div_div_eq_div_mul, ← show 2 ^ k * 16 = 2 ^ (k + 4) by rw [Nat.pow_add]]
      have := Nat.div_add_mod (y / 2 ^ k) 16
      omega
    omega
  have q16 : a / 2 ^ 64 = b / 2 ^ 64 := by
    rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
  have q15 := step 60 a b q16 h15
  have q14 := step 56 a b q15 h14
  have q13 := step 52 a b q14 h13
  have q12 := step 48 a b q13 h12
  have q11 := step 44 a b q12 h11
  have q10 := step 40 a b q11 h10
  have q9  := step 36 a b q10 h9
  have q8  := step 32 a b q9  h8
  have q7  := step 28 a b q8  h7
  have q6  := step 24 a b q7  h6
  have q5  := step 20 a b q6  h5
  have q4  := step 16 a b q5  h4
  have q3  := step 12 a b q4  h3
  have q2  := step 8  a b q3  h2
  have q1  := step 4  a b q2  h1
  have q0  := step 0  a b q1  (by simpa using h0)
  simpa using q0

private theorem odinU64ToHexLower16_inj {x y : U64}
    (heq : odinU64ToHexLower16 x = odinU64ToHexLower16 y) : x = y := by
  have hlist := congrArg Array.toList heq
  unfold odinU64ToHexLower16 at hlist
  simp only [List.cons.injEq, and_true] at hlist
  obtain ⟨e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0⟩ := hlist
  have n0 : x.toNat % 16 = y.toNat % 16 := by
    have hmod : odinHexDigitLower (x.toNat % 16) = odinHexDigitLower (y.toNat % 16) := by
      unfold odinHexDigitLower at e0 ⊢; simpa [Nat.mod_mod] using e0
    exact odinHexDigitLower_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hmod
  exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (nat_eq_of_nibbles x.toBitVec.isLt y.toBitVec.isLt
    n0
    (nibble_eq_of_hex_eq (k := 4)  (by omega) e1)
    (nibble_eq_of_hex_eq (k := 8)  (by omega) e2)
    (nibble_eq_of_hex_eq (k := 12) (by omega) e3)
    (nibble_eq_of_hex_eq (k := 16) (by omega) e4)
    (nibble_eq_of_hex_eq (k := 20) (by omega) e5)
    (nibble_eq_of_hex_eq (k := 24) (by omega) e6)
    (nibble_eq_of_hex_eq (k := 28) (by omega) e7)
    (nibble_eq_of_hex_eq (k := 32) (by omega) e8)
    (nibble_eq_of_hex_eq (k := 36) (by omega) e9)
    (nibble_eq_of_hex_eq (k := 40) (by omega) e10)
    (nibble_eq_of_hex_eq (k := 44) (by omega) e11)
    (nibble_eq_of_hex_eq (k := 48) (by omega) e12)
    (nibble_eq_of_hex_eq (k := 52) (by omega) e13)
    (nibble_eq_of_hex_eq (k := 56) (by omega) e14)
    (nibble_eq_of_hex_eq (k := 60) (by omega) e15)))

private theorem odinU64ToHexLower16_size (x : U64) : (odinU64ToHexLower16 x).size = 16 := rfl

private theorem odinU64ToHexLower16_all_hex (x : U64) (j : Nat) (hj : j < 16) :
    isLowerHexByte ((odinU64ToHexLower16 x)[j]'hj) := by
  have hcase :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
      j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact odinHexDigitLower_valid _

private theorem trimRightAux_size_le (s cutset : Array U8) :
    ∀ n, n ≤ s.size → (odinStringTrimRightAux s cutset n).size ≤ n := by
  intro n
  induction n with
  | zero => intro _; simp [odinStringTrimRightAux]
  | succ n ih =>
    intro hle
    unfold odinStringTrimRightAux
    have hlt : n < s.size := by omega
    simp only [hlt, ↓reduceDIte]
    split
    · have := ih (by omega); omega
    · simp only [Array.size_extract]; omega

private theorem trimRightAux_append_slash (dir : OdinString) :
    ∀ k, k ≤ dir.size →
      odinStringTrimRightAux (dir ++ sSlash) sSlash k = odinStringTrimRightAux dir sSlash k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hle
    unfold odinStringTrimRightAux
    have hk1 : k < dir.size := by omega
    have hk2 : k < (dir ++ sSlash).size := by simp only [Array.size_append, sSlash]; omega
    simp only [hk1, hk2, ↓reduceDIte]
    rw [Array.getElem_append_left hk1]
    split
    · exact ih (by omega)
    · apply Array.ext
      · simp only [Array.size_extract, Array.size_append, sSlash]; omega
      · intro i hi1 hi2
        rw [Array.getElem_extract, Array.getElem_extract]
        simp only [Nat.zero_add]
        simp only [Array.size_extract] at hi2
        exact Array.getElem_append_left (by omega)

private theorem sSlash_contains_slash : sSlash.contains (47 : U8) = true := by
  simp [sSlash]

private theorem trimRightAux_slash_last_ne (dir : OdinString) :
    ∀ k, k ≤ dir.size →
      ∀ (hpos : 0 < (odinStringTrimRightAux dir sSlash k).size),
        (odinStringTrimRightAux dir sSlash k)[(odinStringTrimRightAux dir sSlash k).size - 1]'(by omega) ≠ (47 : U8) := by
  intro k
  induction k with
  | zero =>
    intro _ hpos
    simp [odinStringTrimRightAux] at hpos
  | succ k ih =>
    intro hle
    unfold odinStringTrimRightAux
    have hk : k < dir.size := by omega
    simp only [hk, ↓reduceDIte]
    split
    · exact ih (by omega)
    · rename_i hnc
      intro hpos
      have hsz : (dir.extract 0 (k + 1)).size = k + 1 := by simp only [Array.size_extract]; omega
      have hidx : (dir.extract 0 (k + 1))[(dir.extract 0 (k + 1)).size - 1]'(by omega) = dir[k]'hk := by
        rw [Array.getElem_extract]
        congr 1; omega
      rw [hidx]
      intro heq
      rw [heq] at hnc
      exact hnc sSlash_contains_slash

private theorem trimRightAux_append_slash_full (dir : OdinString) :
    odinStringTrimRightAux (dir ++ sSlash) sSlash (dir ++ sSlash).size =
      odinStringTrimRightAux dir sSlash dir.size := by
  have hsz : (dir ++ sSlash).size = dir.size + 1 := by simp [sSlash]
  rw [hsz, odinStringTrimRightAux]
  have hlt : dir.size < (dir ++ sSlash).size := by omega
  simp only [hlt, ↓reduceDIte]
  have hlast : (dir ++ sSlash)[dir.size]'hlt = (47 : U8) := by
    rw [Array.getElem_append_right (Nat.le_refl _)]
    have : dir.size - dir.size = 0 := Nat.sub_self _
    simp only [this]; rfl
  rw [hlast, sSlash_contains_slash]
  simp only [↓reduceIte]
  exact trimRightAux_append_slash dir dir.size (Nat.le_refl _)

private theorem sidecarDirPrefix_append_slash (dir : OdinString) (hne : dir ≠ #[]) :
    sidecarDirPrefix (dir ++ sSlash) = sidecarDirPrefix dir := by
  unfold sidecarDirPrefix
  have h1 : (dir == #[]) = false := beq_false_of_ne hne
  have h2 : ((dir ++ sSlash) == #[]) = false := by
    apply beq_false_of_ne
    intro heq
    have := congrArg Array.size heq
    simp [sSlash] at this
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, trimRightAux_append_slash_full]

private theorem sidecar_path_ok_exact (dir path : OdinString)
    (hpath : (path.size : Int) ≤ i64MaxInt)
    (hdir : ((dir.size + 23 : Nat) : Int) ≤ i64MaxInt) :
    sidecar_path dir path = Result.ok (sidecarPathSpec dir path) := by
  unfold sidecar_path sidecarPathSpec sidecarDirPrefix
  have hoff : ((-3750763034362895579 : U64)) = fnvOffsetBasis := rfl
  rw [hoff, uop_hash_str_ok_exact fnvOffsetBasis path hpath, result_bind_ok]
  dsimp only
  let hex := odinU64ToHexLower16 (expectedHashStr fnvOffsetBasis path)
  have hhex : hex.size = 16 := rfl
  have hs1 : sSlash.size = 1 := rfl
  have hs6 : sDotStats.size = 6 := rfl
  cases hde : (dir == (#[] : OdinString))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have htrim : odinStringTrimRight dir sSlash =
        Result.ok (odinStringTrimRightAux dir sSlash dir.size) := by
      unfold odinStringTrimRight
      have hnon : sSlash.any (fun b => b >= (128 : U8)) = false := by simp [sSlash]
      simp [hnon]
    change (do
      let __init_10 ← odinStringTrimRight dir sSlash
      let mut d := __init_10
      if (d == #[]) = true then do
        odinStringConcatenate #[sSlash, hex, sDotStats]
      else
        odinStringConcatenate #[d, sSlash, hex, sDotStats]) = _
    rw [htrim, result_bind_ok]
    dsimp only
    let d := odinStringTrimRightAux dir sSlash dir.size
    have hdle : d.size ≤ dir.size := trimRightAux_size_le dir sSlash dir.size (Nat.le_refl _)
    cases hde2 : (d == (#[] : OdinString))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact odinStringConcatenate_four d sSlash hex sDotStats (by omega)
    · simp only [↓reduceIte]
      exact odinStringConcatenate_three sSlash hex sDotStats (by omega)
  · simp only [↓reduceIte, Array.empty_append]
    exact odinStringConcatenate_two hex sDotStats (by omega)

theorem sidecar_path_exact_and_invariants :
    (∀ (dir path : OdinString),
      (path.size : Int) ≤ i64MaxInt →
      ((dir.size + 23 : Nat) : Int) ≤ i64MaxInt →
      sidecar_path dir path = Result.ok (sidecarPathSpec dir path)) ∧
    (∀ (dir path : OdinString),
      (sidecarPathSpec dir path).size = (sidecarDirPrefix dir).size + 22) ∧
    (∀ (dir path : OdinString),
      (sidecarPathSpec dir path).extract 0 (sidecarDirPrefix dir).size = sidecarDirPrefix dir) ∧
    (∀ (dir path : OdinString),
      (sidecarPathSpec dir path).extract ((sidecarDirPrefix dir).size + 16)
        ((sidecarDirPrefix dir).size + 22) = sDotStats) ∧
    (∀ (dir path s : OdinString), s = sidecarPathSpec dir path →
      ∀ (j : Nat) (hidx : j < s.size),
      (sidecarDirPrefix dir).size ≤ j → j < (sidecarDirPrefix dir).size + 16 →
      isLowerHexByte (s[j]'hidx)) ∧
    (∀ (dir path : OdinString), dir ≠ #[] →
      sidecarPathSpec (dir ++ sSlash) path = sidecarPathSpec dir path) ∧
    (∀ (x y : U64), odinU64ToHexLower16 x = odinU64ToHexLower16 y → x = y) := by
  have hsz : ∀ (dir path : OdinString),
      (sidecarPathSpec dir path).size = (sidecarDirPrefix dir).size + 22 := by
    intro dir path
    unfold sidecarPathSpec
    simp [Array.size_append, sDotStats, odinU64ToHexLower16_size]
  refine ⟨sidecar_path_ok_exact, hsz, ?_, ?_, ?_, ?_, fun _ _ h => odinU64ToHexLower16_inj h⟩
  · intro dir path
    apply Array.ext
    · simp only [Array.size_extract, hsz]
      omega
    · intro i hi1 hi2
      rw [Array.getElem_extract]
      simp only [Nat.zero_add]
      unfold sidecarPathSpec
      simp only [Array.size_extract, hsz] at hi1
      have h1 : i < (sidecarDirPrefix dir).size := by omega
      have h2 : i < (sidecarDirPrefix dir ++ odinU64ToHexLower16 (expectedHashStr fnvOffsetBasis path)).size := by
        simp only [Array.size_append, odinU64ToHexLower16_size]; omega
      rw [Array.getElem_append_left h2, Array.getElem_append_left h1]
  · intro dir path
    have hs6 : sDotStats.size = 6 := rfl
    apply Array.ext
    · simp only [Array.size_extract, hsz, hs6]
      omega
    · intro i hi1 hi2
      rw [Array.getElem_extract]
      unfold sidecarPathSpec
      have hpre : (sidecarDirPrefix dir ++ odinU64ToHexLower16 (expectedHashStr fnvOffsetBasis path)).size =
          (sidecarDirPrefix dir).size + 16 := by
        simp [Array.size_append, odinU64ToHexLower16_size]
      rw [Array.getElem_append_right (by omega)]
      have hidx : (sidecarDirPrefix dir).size + 16 + i -
          (sidecarDirPrefix dir ++ odinU64ToHexLower16 (expectedHashStr fnvOffsetBasis path)).size = i := by
        rw [hpre]; omega
      simp only [hidx]
  · intro dir path s hs j hidx hlo hhi
    subst hs
    unfold sidecarPathSpec at hidx ⊢
    have h2 : (sidecarDirPrefix dir ++ odinU64ToHexLower16 (expectedHashStr fnvOffsetBasis path)).size =
        (sidecarDirPrefix dir).size + 16 := by
      simp [Array.size_append, odinU64ToHexLower16_size]
    rw [Array.getElem_append_left (by omega), Array.getElem_append_right (by omega)]
    exact odinU64ToHexLower16_all_hex _ (j - (sidecarDirPrefix dir).size) (by omega)
  · intro dir path hne
    unfold sidecarPathSpec
    rw [sidecarDirPrefix_append_slash dir hne]

/-! ## 3. `unique_columns` Exactness & Invariants -/

private theorem unique_columns_loop_exact (cols : OdinSlice Column) (rows : I64) :
    ∀ (k : Nat) (_hk : k ≤ cols.size) (acc : OdinSlice OdinString),
      @sliceLoopAux Column (OdinSlice OdinString) (OdinSlice OdinString) cols k acc
        (fun (c : Column) (__idx_12 : I64) (__bst_13 : OdinSlice OdinString) => do
          let mut out : OdinSlice OdinString := __bst_13
          if ((((((c).name != (#[] : OdinString)) && ((c).ndv == rows)) && ((c).nulls == (0 : I64))) &&
               ((c).max_freq >= (0 : I64))) && ((c).max_freq <= (1 : I64))) then do
            out := out.push c.name
          return LoopStep.cont out) =
      Result.ok (LoopOut.done (acc ++
        (((cols.toList.drop k).filter (isUniqueCol rows)).map (·.name)).toArray)) := by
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
    simp
  | succ rem ih =>
    intro acc
    have hklt : k < cols.size := by omega
    rw [sliceLoopAux]
    simp only [hklt, ↓reduceDIte]
    have hdrop : cols.toList.drop k = cols[k] :: cols.toList.drop (k + 1) := by
      rw [← Array.getElem_toList hklt]
      exact List.drop_eq_getElem_cons (by simpa [Array.length_toList] using hklt)
    rw [hdrop, List.filter_cons]
    cases hcond : isUniqueCol rows cols[k]
    · have hcond' : (((((cols[k].name != #[]) && (cols[k].ndv == rows)) &&
          (cols[k].nulls == (0 : I64))) && (cols[k].max_freq >= (0 : I64))) &&
          (cols[k].max_freq <= (1 : I64))) = false := hcond
      simp only [hcond', Bool.false_eq_true, ↓reduceIte]
      rw [result_pure, result_bind_ok]
      exact ih (k + 1) (by omega) (by omega) acc
    · have hcond' : (((((cols[k].name != #[]) && (cols[k].ndv == rows)) &&
          (cols[k].nulls == (0 : I64))) && (cols[k].max_freq >= (0 : I64))) &&
          (cols[k].max_freq <= (1 : I64))) = true := hcond
      simp only [hcond', ↓reduceIte, List.map_cons]
      rw [result_pure, result_bind_ok]
      dsimp only
      rw [ih (k + 1) (by omega) (by omega) (acc.push cols[k].name)]
      congr 2
      apply Array.toList_inj.mp
      simp [Array.toList_append]

private theorem unique_columns_ok_exact (f : File) (rows : I64)
    (hmax : (f.columns.size : Int) ≤ i64MaxInt) :
    unique_columns f rows = Result.ok (uniqueColumnsSpec f rows) := by
  unfold unique_columns uniqueColumnsSpec
  cases hskip : ((!f.exact) || (rows <= (0 : I64)))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold sliceLoop
    have hgt : ¬ ((f.columns.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte]
    have hloop := unique_columns_loop_exact f.columns rows 0 (Nat.zero_le _) #[]
    rw [List.drop_zero] at hloop
    rw [hloop, result_bind_ok]
    dsimp only
    simp only [Array.empty_append]
    let res := ((f.columns.toList.filter (isUniqueCol rows)).map (·.name)).toArray
    have hres_le : res.size ≤ f.columns.size := by
      have h1 : res.size = (f.columns.toList.filter (isUniqueCol rows)).length := by
        simp [res]
      have h2 := List.length_filter_le (isUniqueCol rows) f.columns.toList
      have h3 : f.columns.toList.length = f.columns.size := Array.length_toList
      omega
    rw [sliceLen_ok res (by omega), result_bind_ok]
    exact sliceSub_full res (by omega)
  · simp [result_pure]

theorem unique_columns_exact_and_invariants :
    (∀ (f : File) (rows : I64),
      (f.columns.size : Int) ≤ i64MaxInt →
      unique_columns f rows = Result.ok (uniqueColumnsSpec f rows)) ∧
    (∀ (f : File) (rows : I64),
      f.exact = false →
      unique_columns f rows = Result.ok #[]) ∧
    (∀ (f : File) (rows : I64),
      rows ≤ (0 : I64) →
      unique_columns f rows = Result.ok #[]) ∧
    (∀ (f : File) (rows : I64),
      (uniqueColumnsSpec f rows).size ≤ f.columns.size) ∧
    (∀ (f : File) (rows : I64) (nm : OdinString),
      nm ∈ (uniqueColumnsSpec f rows).toList ↔
      f.exact = true ∧ ¬(rows ≤ (0 : I64)) ∧
        ∃ c ∈ f.columns.toList, c.name = nm ∧ c.name ≠ #[] ∧
          c.ndv = rows ∧ c.nulls = (0 : I64) ∧
          (0 : I64) ≤ c.max_freq ∧ c.max_freq ≤ (1 : I64)) ∧
    (unique_columns wSampledFile 10 = Result.ok #[]) ∧
    (unique_columns wExactMixedFile 10 = Result.ok #[wColId]) := by
  refine ⟨unique_columns_ok_exact, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f rows hf
    unfold unique_columns
    simp [hf, result_pure]
  · intro f rows hle
    unfold unique_columns
    have hdec : decide (rows ≤ (0 : I64)) = true := decide_eq_true hle
    simp [hdec, result_pure]
  · intro f rows
    unfold uniqueColumnsSpec
    cases hskip : ((!f.exact) || (rows <= (0 : I64)))
    · simp only [Bool.false_eq_true, ↓reduceIte, List.size_toArray, List.length_map]
      have h := List.length_filter_le (isUniqueCol rows) f.columns.toList
      rw [Array.length_toList] at h
      exact h
    · simp
  · intro f rows nm
    unfold uniqueColumnsSpec
    cases hskip : ((!f.exact) || (rows <= (0 : I64)))
    · simp only [Bool.false_eq_true, ↓reduceIte, List.toList_toArray, List.mem_map, List.mem_filter]
      have hf : f.exact = true := by
        cases hfx : f.exact
        · simp [hfx] at hskip
        · rfl
      have hpos : ¬(rows ≤ (0 : I64)) := by
        intro hle
        have hdec : decide (rows ≤ (0 : I64)) = true := decide_eq_true hle
        simp [hdec] at hskip
      simp only [hf, hpos, not_false_eq_true, true_and]
      constructor
      · rintro ⟨c, ⟨hmem, hu⟩, hnm⟩
        unfold isUniqueCol at hu
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hu
        obtain ⟨⟨⟨⟨hne, hndv⟩, hnulls⟩, hmf0⟩, hmf1⟩ := hu
        exact ⟨c, hmem, hnm, hne, hndv, hnulls, hmf0, hmf1⟩
      · rintro ⟨c, hmem, hnm, hne, hndv, hnulls, hmf0, hmf1⟩
        refine ⟨c, ⟨hmem, ?_⟩, hnm⟩
        unfold isUniqueCol
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hne, hndv⟩, hnulls⟩, hmf0⟩, hmf1⟩
    · simp only [↓reduceIte, List.toList_toArray, List.not_mem_nil, false_iff]
      rintro ⟨hf, hpos, _⟩
      simp only [hf, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hskip
      exact hpos hskip
  · unfold unique_columns; rfl
  · rw [unique_columns_ok_exact wExactMixedFile 10 (by decide)]
    exact congrArg Result.ok (by decide +kernel)

/-! ## 4. Machine-Checked Fix-Correctness & Universal Safety Theorems for `statfile/catalog.odin` -/

theorem statfile_bugfixes :
    -- Fix 1 (Universal + Concrete): Empty `dir = ""` produces 22-byte `<16hex>.stats` with no leading `'/'`
    (∀ (path : OdinString), (path.size : Int) ≤ i64MaxInt →
      ∃ out, sidecar_path #[] path = Result.ok out ∧ out.size = 22 ∧
        ∀ (h0 : 0 < out.size), out[0]'h0 ≠ (47 : U8)) ∧
    -- Fix 2 (Universal + Concrete): Trailing `'/'` on any non-empty `dir` is normalized (no `"//"`),
    -- and root `"/"` / `"//"` normalize cleanly to 23-byte `"/<16hex>.stats"` without `"//"`
    (∀ (dir path : OdinString), dir ≠ #[] →
      (path.size : Int) ≤ i64MaxInt → ((dir.size + 24 : Nat) : Int) ≤ i64MaxInt →
      sidecar_path (dir ++ sSlash) path = sidecar_path dir path) ∧
    (sidecar_path wDirSlash wDataCsv = sidecar_path wDir wDataCsv) ∧
    (sidecar_path wRootDouble wDataCsv = sidecar_path sSlash wDataCsv ∧
      (sidecarPathSpec sSlash wDataCsv).size = 23 ∧
      (sidecarPathSpec sSlash wDataCsv).extract 0 2 ≠ wRootDouble) ∧
    -- Fix 3 (Universal): If `dir` trims to a non-empty prefix, its last byte is never `'/'` (no `"//"` join)
    (∀ (dir : OdinString),
      let d := odinStringTrimRightAux dir sSlash dir.size
      ∀ (hpos : 0 < d.size), d[d.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) ≠ (47 : U8)) ∧
    -- Fix 4 (Universal + Concrete): Non-positive `rows ≤ 0` unconditionally returns `#[]`
    (∀ (f : File) (rows : I64), rows ≤ (0 : I64) → unique_columns f rows = Result.ok #[]) ∧
    (unique_columns wBugNegRowsFile (-1 : I64) = Result.ok #[]) ∧
    -- Fix 5 (Concrete + Universal invariant in `unique_columns_exact_and_invariants`):
    -- Invalid `max_freq > 1` or `max_freq < 0` columns are rejected
    (unique_columns wBugMaxFreqFile 10 = Result.ok #[] ∧
      unique_columns wBugNegMaxFreqFile 10 = Result.ok #[]) ∧
    -- Fix 6 (Universal + Concrete): Empty column names are never emitted
    (∀ (f : File) (rows : I64), (#[] : OdinString) ∉ (uniqueColumnsSpec f rows).toList) ∧
    (unique_columns wBugEmptyDupFile 10 = Result.ok #[wColId, wColId]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro path hpath
    refine ⟨sidecarPathSpec #[] path, sidecar_path_ok_exact #[] path hpath (by decide), ?_, ?_⟩
    · have hsz := sidecar_path_exact_and_invariants.2.1 #[] path
      simpa [sidecarDirPrefix] using hsz
    · intro h0
      have hhex := sidecar_path_exact_and_invariants.2.2.2.2.1 #[] path (sidecarPathSpec #[] path) rfl 0 h0
        (by simp [sidecarDirPrefix]) (by simp [sidecarDirPrefix])
      exact isLowerHexByte_ne_slash hhex
  · intro dir path hne hpath hdir
    have hdir1 : ((dir.size + 23 : Nat) : Int) ≤ i64MaxInt := by omega
    have hdir2 : (((dir ++ sSlash).size + 23 : Nat) : Int) ≤ i64MaxInt := by
      simp only [Array.size_append, sSlash]; omega
    rw [sidecar_path_ok_exact (dir ++ sSlash) path hpath hdir2,
        sidecar_path_ok_exact dir path hpath hdir1,
        sidecar_path_exact_and_invariants.2.2.2.2.2.1 dir path hne]
  · have hEq : wDirSlash = wDir ++ sSlash := by decide
    rw [hEq]
    have hdir1 : ((wDir.size + 23 : Nat) : Int) ≤ i64MaxInt := by decide
    have hdir2 : (((wDir ++ sSlash).size + 23 : Nat) : Int) ≤ i64MaxInt := by decide
    rw [sidecar_path_ok_exact (wDir ++ sSlash) wDataCsv (by decide) hdir2,
        sidecar_path_ok_exact wDir wDataCsv (by decide) hdir1,
        sidecar_path_exact_and_invariants.2.2.2.2.2.1 wDir wDataCsv (by decide)]
  · refine ⟨?_, by decide +kernel, by decide +kernel⟩
    have hEq : wRootDouble = sSlash ++ sSlash := by decide
    rw [hEq,
        sidecar_path_ok_exact (sSlash ++ sSlash) wDataCsv (by decide) (by decide),
        sidecar_path_ok_exact sSlash wDataCsv (by decide) (by decide),
        sidecar_path_exact_and_invariants.2.2.2.2.2.1 sSlash wDataCsv (by decide)]
  · intro dir
    exact trimRightAux_slash_last_ne dir dir.size (Nat.le_refl _)
  · exact unique_columns_exact_and_invariants.2.2.1
  · exact unique_columns_exact_and_invariants.2.2.1 wBugNegRowsFile (-1 : I64) (by decide)
  · constructor
    · rw [unique_columns_ok_exact wBugMaxFreqFile 10 (by decide)]
      exact congrArg Result.ok (by decide +kernel)
    · rw [unique_columns_ok_exact wBugNegMaxFreqFile 10 (by decide)]
      exact congrArg Result.ok (by decide +kernel)
  · intro f rows hmem
    have ⟨_, _, c, _, hnm, hne, _⟩ := (unique_columns_exact_and_invariants.2.2.2.2.1 f rows #[]).mp hmem
    exact hne hnm
  · rw [unique_columns_ok_exact wBugEmptyDupFile 10 (by decide)]
    exact congrArg Result.ok (by decide +kernel)

end TinyQueryVerified.Stage24StatfileProof
