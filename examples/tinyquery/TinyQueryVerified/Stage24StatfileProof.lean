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
    ∀ (k : Nat) (hk : k ≤ data.size) (acc : U64),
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

private theorem sidecar_path_ok_exact (dir path : OdinString)
    (hpath : (path.size : Int) ≤ i64MaxInt)
    (hdir : ((dir.size + 23 : Nat) : Int) ≤ i64MaxInt) :
    sidecar_path dir path = Result.ok (sidecarPathSpec dir path) := by
  unfold sidecar_path sidecarPathSpec
  have hoff : ((-3750763034362895579 : U64)) = fnvOffsetBasis := rfl
  rw [hoff, uop_hash_str_ok_exact fnvOffsetBasis path hpath, result_bind_ok]
  exact odinStringConcatenate_four dir sSlash (odinU64ToHexLower16 (expectedHashStr fnvOffsetBasis path)) sDotStats (by
    have h1 : sSlash.size = 1 := rfl
    have h2 : (odinU64ToHexLower16 (expectedHashStr fnvOffsetBasis path)).size = 16 := rfl
    have h3 : sDotStats.size = 6 := rfl
    omega)

theorem sidecar_path_exact_and_invariants :
    (∀ (dir path : OdinString),
      (path.size : Int) ≤ i64MaxInt →
      ((dir.size + 23 : Nat) : Int) ≤ i64MaxInt →
      sidecar_path dir path = Result.ok (sidecarPathSpec dir path)) ∧
    (∀ (dir path : OdinString),
      (sidecarPathSpec dir path).size = dir.size + 23) ∧
    (∀ (dir path : OdinString),
      (sidecarPathSpec dir path).extract 0 (dir.size + 1) = dir ++ sSlash) ∧
    (∀ (dir path : OdinString),
      (sidecarPathSpec dir path).extract (dir.size + 17) (dir.size + 23) = sDotStats) ∧
    (∀ (dir path s : OdinString), s = sidecarPathSpec dir path →
      ∀ (j : Nat) (hidx : j < s.size),
      dir.size + 1 ≤ j → j < dir.size + 17 →
      isLowerHexByte (s[j]'hidx)) ∧
    (∀ (x y : U64), odinU64ToHexLower16 x = odinU64ToHexLower16 y → x = y) := by
  have hsz : ∀ (dir path : OdinString), (sidecarPathSpec dir path).size = dir.size + 23 := by
    intro dir path
    unfold sidecarPathSpec
    simp [Array.size_append, sSlash, sDotStats, odinU64ToHexLower16_size]
  refine ⟨sidecar_path_ok_exact, hsz, ?_, ?_, ?_, fun _ _ h => odinU64ToHexLower16_inj h⟩
  · intro dir path
    have hs1 : sSlash.size = 1 := rfl
    apply Array.ext
    · simp only [Array.size_extract, hsz, Array.size_append, hs1]
      omega
    · intro i hi1 hi2
      rw [Array.getElem_extract]
      simp only [Nat.zero_add]
      unfold sidecarPathSpec
      simp only [Array.size_extract, hsz] at hi1
      have h1 : i < (dir ++ sSlash).size := by
        simp only [Array.size_append, hs1]; omega
      have h2 : i < (dir ++ sSlash ++ odinU64ToHexLower16 (expectedHashStr fnvOffsetBasis path)).size := by
        simp only [Array.size_append, hs1, odinU64ToHexLower16_size]; omega
      rw [Array.getElem_append_left h2, Array.getElem_append_left h1]
  · intro dir path
    have hs6 : sDotStats.size = 6 := rfl
    apply Array.ext
    · simp only [Array.size_extract, hsz, hs6]
      omega
    · intro i hi1 hi2
      rw [Array.getElem_extract]
      unfold sidecarPathSpec
      have hpre : (dir ++ sSlash ++ odinU64ToHexLower16 (expectedHashStr fnvOffsetBasis path)).size = dir.size + 17 := by
        simp [Array.size_append, sSlash, odinU64ToHexLower16_size]
      rw [Array.getElem_append_right (by omega)]
      have hidx : dir.size + 17 + i - (dir ++ sSlash ++ odinU64ToHexLower16 (expectedHashStr fnvOffsetBasis path)).size = i := by
        rw [hpre]; omega
      simp only [hidx]
  · intro dir path s hs j hidx hlo hhi
    subst hs
    unfold sidecarPathSpec at hidx ⊢
    have h1 : (dir ++ sSlash).size = dir.size + 1 := by simp [sSlash]
    have h2 : (dir ++ sSlash ++ odinU64ToHexLower16 (expectedHashStr fnvOffsetBasis path)).size = dir.size + 17 := by
      simp [Array.size_append, sSlash, odinU64ToHexLower16_size]
    rw [Array.getElem_append_left (by omega), Array.getElem_append_right (by omega)]
    exact odinU64ToHexLower16_all_hex _ (j - (dir ++ sSlash).size) (by omega)

/-! ## 3. `unique_columns` Exactness & Invariants -/

private theorem unique_columns_loop_exact (cols : OdinSlice Column) (rows : I64) :
    ∀ (k : Nat) (hk : k ≤ cols.size) (acc : OdinSlice OdinString),
      @sliceLoopAux Column (OdinSlice OdinString) (OdinSlice OdinString) cols k acc
        (fun (c : Column) (__idx_10 : I64) (__bst_11 : OdinSlice OdinString) => do
          let mut out : OdinSlice OdinString := __bst_11
          if (c.ndv == rows && c.nulls == (0 : I64)) then do
            out := out.push c.name
          return LoopStep.cont out) =
      Result.ok (LoopOut.done (acc ++
        (((cols.toList.drop k).filter (fun c => c.ndv == rows && c.nulls == (0 : I64))).map (·.name)).toArray)) := by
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
    cases hcond : (cols[k].ndv == rows && cols[k].nulls == (0 : I64))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [result_pure, result_bind_ok]
      exact ih (k + 1) (by omega) (by omega) acc
    · simp only [↓reduceIte, List.map_cons]
      rw [result_pure, result_bind_ok]
      dsimp only
      rw [ih (k + 1) (by omega) (by omega) (acc.push cols[k].name)]
      congr 2
      apply Array.toList_inj.mp
      simp [Array.toList_append, Array.toList_push, List.append_assoc]

private theorem unique_columns_ok_exact (f : File) (rows : I64)
    (hmax : (f.columns.size : Int) ≤ i64MaxInt) :
    unique_columns f rows = Result.ok (uniqueColumnsSpec f rows) := by
  unfold unique_columns uniqueColumnsSpec
  cases hex : f.exact
  · simp [result_pure]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold sliceLoop
    have hgt : ¬ ((f.columns.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte]
    have hloop := unique_columns_loop_exact f.columns rows 0 (Nat.zero_le _) #[]
    rw [List.drop_zero] at hloop
    rw [hloop, result_bind_ok]
    dsimp only
    simp only [Array.empty_append]
    let res := ((f.columns.toList.filter (fun c => c.ndv == rows && c.nulls == (0 : I64))).map (·.name)).toArray
    have hres_le : res.size ≤ f.columns.size := by
      have h1 : res.size = (f.columns.toList.filter (fun c => c.ndv == rows && c.nulls == (0 : I64))).length := by
        simp [res]
      have h2 := List.length_filter_le (fun c : Column => c.ndv == rows && c.nulls == (0 : I64)) f.columns.toList
      have h3 : f.columns.toList.length = f.columns.size := Array.length_toList
      omega
    rw [sliceLen_ok res (by omega), result_bind_ok]
    exact sliceSub_full res (by omega)

theorem unique_columns_exact_and_invariants :
    (∀ (f : File) (rows : I64),
      (f.columns.size : Int) ≤ i64MaxInt →
      unique_columns f rows = Result.ok (uniqueColumnsSpec f rows)) ∧
    (∀ (f : File) (rows : I64),
      f.exact = false →
      unique_columns f rows = Result.ok #[]) ∧
    (∀ (f : File) (rows : I64),
      (uniqueColumnsSpec f rows).size ≤ f.columns.size) ∧
    (∀ (f : File) (rows : I64) (nm : OdinString),
      nm ∈ (uniqueColumnsSpec f rows).toList ↔
      f.exact = true ∧ ∃ c ∈ f.columns.toList, c.name = nm ∧ c.ndv = rows ∧ c.nulls = (0 : I64)) ∧
    (unique_columns wSampledFile 10 = Result.ok #[]) ∧
    (unique_columns wExactMixedFile 10 = Result.ok #[wColId]) := by
  refine ⟨unique_columns_ok_exact, ?_, ?_, ?_, ?_, ?_⟩
  · intro f rows hf
    unfold unique_columns
    simp [hf, result_pure]
  · intro f rows
    unfold uniqueColumnsSpec
    cases f.exact
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.size_toArray, List.length_map]
      have h := List.length_filter_le (fun c : Column => c.ndv == rows && c.nulls == (0 : I64)) f.columns.toList
      rw [Array.length_toList] at h
      exact h
  · intro f rows nm
    unfold uniqueColumnsSpec
    cases hf : f.exact
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.toList_toArray,
        List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, true_and]
      constructor
      · rintro ⟨c, ⟨hmem, hndv, hnulls⟩, hnm⟩
        exact ⟨c, hmem, hnm, hndv, hnulls⟩
      · rintro ⟨c, hmem, hnm, hndv, hnulls⟩
        exact ⟨c, ⟨hmem, hndv, hnulls⟩, hnm⟩
  · unfold unique_columns; rfl
  · rw [unique_columns_ok_exact wExactMixedFile 10 (by decide)]
    exact congrArg Result.ok (by decide +kernel)

/-! ## 4. Machine-Checked Real Bugs in Unmodified `statfile/catalog.odin` -/

theorem statfile_real_bugs :
    -- Bug 1: Empty `dir = ""` produces `"/<16hex>.stats"`, writing directly into filesystem root `/`!
    (∃ out, sidecar_path #[] wDataCsv = Result.ok out ∧ out.size = 23 ∧ out.extract 0 1 = sSlash) ∧
    -- Bug 2: Trailing slash in `dir = "/tmp/stats/"` produces double slash `"//"`
    (∃ out, sidecar_path wDirSlash wDataCsv = Result.ok out ∧ out.extract 10 12 = #[47, 47]) ∧
    -- Bug 3: Relative vs canonical path aliasing (`"./data.csv"` vs `"data.csv"`) produces distinct sidecar paths
    (sidecar_path wDir wDotDataCsv ≠ sidecar_path wDir wDataCsv) ∧
    -- Bug 4: `unique_columns` accepts negative `rows = -1` when a column has sentinel `ndv = -1, nulls = 0`
    (unique_columns wBugNegRowsFile (-1 : I64) = Result.ok #[wColId]) ∧
    -- Bug 5: `unique_columns` ignores `max_freq = 5 > 1` (reports non-injective column as unique)
    (unique_columns wBugMaxFreqFile 10 = Result.ok #[wColId]) ∧
    -- Bug 6: `unique_columns` emits empty column names and duplicate column names verbatim
    (unique_columns wBugEmptyDupFile 10 = Result.ok #[#[], wColId, wColId]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨sidecarPathSpec #[] wDataCsv, sidecar_path_ok_exact #[] wDataCsv (by decide) (by decide), ?_, ?_⟩
    · exact sidecar_path_exact_and_invariants.2.1 #[] wDataCsv
    · exact sidecar_path_exact_and_invariants.2.2.1 #[] wDataCsv
  · refine ⟨sidecarPathSpec wDirSlash wDataCsv, sidecar_path_ok_exact wDirSlash wDataCsv (by decide) (by decide), ?_⟩
    decide +kernel
  · rw [sidecar_path_ok_exact wDir wDotDataCsv (by decide) (by decide),
        sidecar_path_ok_exact wDir wDataCsv (by decide) (by decide)]
    intro heq
    have hsp := Result.ok.inj heq
    exact absurd hsp (by decide +kernel)
  · rw [unique_columns_ok_exact wBugNegRowsFile (-1 : I64) (by decide)]
    exact congrArg Result.ok (by decide +kernel)
  · rw [unique_columns_ok_exact wBugMaxFreqFile 10 (by decide)]
    exact congrArg Result.ok (by decide +kernel)
  · rw [unique_columns_ok_exact wBugEmptyDupFile 10 (by decide)]
    exact congrArg Result.ok (by decide +kernel)

end TinyQueryVerified.Stage24StatfileProof
