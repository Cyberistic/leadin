import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28EmbeddingsCaptured
import TinyQueryVerified.Stage28EmbeddingsSpec

open LeadinTrusted
open TinyQueryVerified.Stage28EmbeddingsCaptured
open TinyQueryVerified.Stage28EmbeddingsSpec

namespace TinyQueryVerified.Stage28EmbeddingsProof

private theorem int64_toInt_ofInt_nat (n : Nat) (hn : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 2 ^ 64 := by decide
  rw [Int.bmod_eq_of_le]
  · unfold i64MaxInt at hn; omega
  · unfold i64MaxInt at hn; omega

private theorem sliceLen_ok {α : Type} (s : Array α) (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt s.size) := by
  unfold sliceLen
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp [hnot]

private theorem sliceGet_ofInt_ok {α : Type} (s : Array α) (i : Nat)
    (hi : i < s.size) (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt (i : Int)) = .ok (s[i]'hi) := by
  unfold sliceGet
  rw [int64_toInt_ofInt_nat i (by omega)]
  have hneg : ¬ ((i : Int) < 0) := by omega
  simp [hneg, hi]

private theorem int64_ofInt_eq_zero_iff (n : Nat) (hn : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int) == (0 : I64)) = (n == 0) := by
  have hto := int64_toInt_ofInt_nat n hn
  cases n with
  | zero => decide
  | succ k =>
    have hne : Int64.ofInt ((k + 1 : Nat) : Int) ≠ (0 : I64) := by
      intro h
      have := congrArg Int64.toInt h
      rw [hto] at this
      have hz : (0 : I64).toInt = 0 := by decide
      omega
    rw [beq_false_of_ne hne]
    rfl

private theorem int64_ofInt_add (a b : Nat) (hab : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    Int64.ofInt (a : Int) + Int64.ofInt (b : Int) = Int64.ofInt ((a + b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_add, int64_toInt_ofInt_nat a (by omega), int64_toInt_ofInt_nat b (by omega),
    int64_toInt_ofInt_nat (a + b) hab]
  have hsz : (Int64.size : Int) = 2 ^ 64 := by decide
  rw [Int.bmod_eq_of_le] <;> (unfold i64MaxInt at hab; omega)

private theorem int64_ofInt_mul (a b : Nat) (hab : ((a * b : Nat) : Int) ≤ i64MaxInt)
    (ha : (a : Int) ≤ i64MaxInt) (hb : (b : Int) ≤ i64MaxInt) :
    Int64.ofInt (a : Int) * Int64.ofInt (b : Int) = Int64.ofInt ((a * b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_mul, int64_toInt_ofInt_nat a ha, int64_toInt_ofInt_nat b hb,
    int64_toInt_ofInt_nat (a * b) hab]
  have hsz : (Int64.size : Int) = 2 ^ 64 := by decide
  rw [Int.bmod_eq_of_le] <;> (unfold i64MaxInt at hab; omega)

private theorem i64Div_nat_ok (a b : Nat) (hb : 0 < b)
    (ha : (a : Int) ≤ i64MaxInt) (hbm : (b : Int) ≤ i64MaxInt) :
    i64Div (Int64.ofInt (a : Int)) (Int64.ofInt (b : Int)) = .ok (Int64.ofInt ((a / b : Nat) : Int)) := by
  unfold i64Div
  have hta := int64_toInt_ofInt_nat a ha
  have htb := int64_toInt_ofInt_nat b hbm
  have hbz : (Int64.ofInt (b : Int) == (0 : I64)) = false := by
    rw [int64_ofInt_eq_zero_iff b hbm]
    cases b with
    | zero => omega
    | succ _ => rfl
  have hmin : ((Int64.ofInt (a : Int)).toInt == i64MinInt) = false := by
    rw [hta]
    have : ¬ ((a : Int) = i64MinInt) := by unfold i64MinInt; omega
    exact beq_false_of_ne this
  simp only [hbz, Bool.false_eq_true, ↓reduceIte, hmin, Bool.false_and]
  rw [hta, htb]
  rfl

private theorem i64Rem_nat_ok (a b : Nat) (hb : 0 < b)
    (ha : (a : Int) ≤ i64MaxInt) (hbm : (b : Int) ≤ i64MaxInt) :
    i64Rem (Int64.ofInt (a : Int)) (Int64.ofInt (b : Int)) = .ok (Int64.ofInt ((a % b : Nat) : Int)) := by
  unfold i64Rem
  have hta := int64_toInt_ofInt_nat a ha
  have htb := int64_toInt_ofInt_nat b hbm
  have hbz : (Int64.ofInt (b : Int) == (0 : I64)) = false := by
    rw [int64_ofInt_eq_zero_iff b hbm]
    cases b with
    | zero => omega
    | succ _ => rfl
  have hmin : ((Int64.ofInt (a : Int)).toInt == i64MinInt) = false := by
    rw [hta]
    have : ¬ ((a : Int) = i64MinInt) := by unfold i64MinInt; omega
    exact beq_false_of_ne this
  simp only [hbz, Bool.false_eq_true, ↓reduceIte, hmin, Bool.false_and]
  rw [hta, htb]
  rfl

-- ---- Array / Slice copy & f32 reinterpret lemmas ----------------------------

private theorem sliceCopyLoop_size {α : Type} (src : Array α) :
    ∀ k (dst : Array α) d s, (sliceCopyLoop dst src d s k).size = dst.size := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    intro dst d s
    unfold sliceCopyLoop
    split
    · split
      · rw [ih]; simp
      · rfl
    · rfl

private theorem sliceCopyLoop_getElem_lt {α : Type} (src : Array α) :
    ∀ k (dst : Array α) d s i (hi : i < dst.size), i < d →
      (sliceCopyLoop dst src d s k)[i]'(by rw [sliceCopyLoop_size]; exact hi) = dst[i]'hi := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _; rfl
  | succ m ih =>
    intro dst d s i hi hilt
    unfold sliceCopyLoop
    split
    · split
      · rename_i hd hs
        have hstep := ih (dst.set d (src[s]'hs) hd) (d + 1) (s + 1) i (by simp [hi]) (by omega)
        rw [hstep]
        exact Array.getElem_set_ne hd (by omega) (by omega)
      · rfl
    · rfl

private theorem sliceCopyLoop_getElem_in {α : Type} (src : Array α) :
    ∀ k (dst : Array α) d s i (hi : i < dst.size)
      (hlo : d ≤ i) (hlt : i < d + k) (_hdst : d + k ≤ dst.size) (hsrc : s + k ≤ src.size),
      (sliceCopyLoop dst src d s k)[i]'(by rw [sliceCopyLoop_size]; exact hi) =
        src[s + (i - d)]'(by omega) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ hlt _ _; omega
  | succ m ih =>
    intro dst d s i hi hlo hlt hdst hsrc
    unfold sliceCopyLoop
    have hd : d < dst.size := by omega
    have hs : s < src.size := by omega
    simp only [hd, hs, ↓reduceDIte]
    by_cases heq : i = d
    · subst heq
      have hlt2 := sliceCopyLoop_getElem_lt src m (dst.set i (src[s]'hs) hd) (i + 1) (s + 1) i (by simp [hi]) (by omega)
      rw [hlt2]
      simp [Array.getElem_set_self]
    · have hstep := ih (dst.set d (src[s]'hs) hd) (d + 1) (s + 1) i (by simp [hi]) (by omega) (by omega) (by simp only [Array.size_set]; omega) (by omega)
      rw [hstep]
      congr 1
      omega

private theorem sliceReinterpretF32ToBytesAux_size (v : OdinSlice OdinFloat32) :
    ∀ rem i acc, i + rem = v.size →
      (sliceReinterpretF32ToBytesAux v i acc rem).size = acc.size + 4 * rem := by
  intro rem
  induction rem with
  | zero => intro i acc _; simp [sliceReinterpretF32ToBytesAux]
  | succ k ih =>
    intro i acc hsum
    have hi : i < v.size := by omega
    unfold sliceReinterpretF32ToBytesAux
    simp only [hi, ↓reduceDIte]
    rw [ih (i + 1) _ (by omega)]
    simp; omega

private theorem sliceReinterpretF32ToBytes_size (v : OdinSlice OdinFloat32) :
    (sliceReinterpretF32ToBytes v).size = 4 * v.size := by
  unfold sliceReinterpretF32ToBytes
  rw [sliceReinterpretF32ToBytesAux_size v v.size 0 #[] (by omega)]
  simp

private theorem sliceReinterpretF32ToBytesAux_getElem_prefix (v : OdinSlice OdinFloat32) :
    ∀ rem i acc j (hj : j < acc.size) (hsum : i + rem = v.size),
      (sliceReinterpretF32ToBytesAux v i acc rem)[j]'(by
        rw [sliceReinterpretF32ToBytesAux_size v rem i acc hsum]; omega) = acc[j]'hj := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; rfl
  | succ k ih =>
    intro i acc j hj hsum
    have hi : i < v.size := by omega
    unfold sliceReinterpretF32ToBytesAux
    simp only [hi, ↓reduceDIte]
    have hj4 : j < ((((acc.push ((v[i]'hi &&& 0xFF).toUInt8)).push (((v[i]'hi >>> 8) &&& 0xFF).toUInt8)).push (((v[i]'hi >>> 16) &&& 0xFF).toUInt8)).push (((v[i]'hi >>> 24) &&& 0xFF).toUInt8)).size := by
      simp only [Array.size_push]; omega
    have hstep := ih (i + 1) _ j hj4 (by omega)
    rw [hstep]
    rw [Array.getElem_push_lt (by simp only [Array.size_push]; omega),
        Array.getElem_push_lt (by simp only [Array.size_push]; omega),
        Array.getElem_push_lt (by simp only [Array.size_push]; omega),
        Array.getElem_push_lt hj]

private theorem sliceReinterpretF32ToBytesAux_getElem (v : OdinSlice OdinFloat32) :
    ∀ rem i acc q (hq : q < rem) (hsum : i + rem = v.size),
      let out := sliceReinterpretF32ToBytesAux v i acc rem
      let u := v[i + q]'(by omega)
      (out[acc.size + 4 * q]'(by rw [sliceReinterpretF32ToBytesAux_size v rem i acc hsum]; omega) = (u &&& 0xFF).toUInt8) ∧
      (out[acc.size + 4 * q + 1]'(by rw [sliceReinterpretF32ToBytesAux_size v rem i acc hsum]; omega) = ((u >>> 8) &&& 0xFF).toUInt8) ∧
      (out[acc.size + 4 * q + 2]'(by rw [sliceReinterpretF32ToBytesAux_size v rem i acc hsum]; omega) = ((u >>> 16) &&& 0xFF).toUInt8) ∧
      (out[acc.size + 4 * q + 3]'(by rw [sliceReinterpretF32ToBytesAux_size v rem i acc hsum]; omega) = ((u >>> 24) &&& 0xFF).toUInt8) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hq _; omega
  | succ k ih =>
    intro i acc q hq hsum
    have hi : i < v.size := by omega
    cases q with
    | zero =>
      dsimp only
      unfold sliceReinterpretF32ToBytesAux
      simp only [hi, ↓reduceDIte]
      have hsz4 : ((((acc.push ((v[i]'hi &&& 0xFF).toUInt8)).push (((v[i]'hi >>> 8) &&& 0xFF).toUInt8)).push (((v[i]'hi >>> 16) &&& 0xFF).toUInt8)).push (((v[i]'hi >>> 24) &&& 0xFF).toUInt8)).size = acc.size + 4 := by
        simp only [Array.size_push]
      have h0 := sliceReinterpretF32ToBytesAux_getElem_prefix v k (i + 1) _ (acc.size + 0) (by rw [hsz4]; omega) (by omega)
      have h1 := sliceReinterpretF32ToBytesAux_getElem_prefix v k (i + 1) _ (acc.size + 1) (by rw [hsz4]; omega) (by omega)
      have h2 := sliceReinterpretF32ToBytesAux_getElem_prefix v k (i + 1) _ (acc.size + 2) (by rw [hsz4]; omega) (by omega)
      have h3 := sliceReinterpretF32ToBytesAux_getElem_prefix v k (i + 1) _ (acc.size + 3) (by rw [hsz4]; omega) (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact h0.trans (by simp only [Array.getElem_push, Array.size_push]; split <;> (try omega); split <;> (try omega); split <;> (try omega); split <;> (try omega); rfl)
      · exact h1.trans (by simp only [Array.getElem_push, Array.size_push]; split <;> (try omega); split <;> (try omega); split <;> (try omega); rfl)
      · exact h2.trans (by simp only [Array.getElem_push, Array.size_push]; split <;> (try omega); split <;> (try omega); rfl)
      · exact h3.trans (by simp only [Array.getElem_push, Array.size_push]; split <;> (try omega); rfl)
    | succ q' =>
      dsimp only
      unfold sliceReinterpretF32ToBytesAux
      simp only [hi, ↓reduceDIte]
      have hrec := ih (i + 1)
        ((((acc.push ((v[i]'hi &&& 0xFF).toUInt8)).push (((v[i]'hi >>> 8) &&& 0xFF).toUInt8)).push (((v[i]'hi >>> 16) &&& 0xFF).toUInt8)).push (((v[i]'hi >>> 24) &&& 0xFF).toUInt8))
        q' (by omega) (by omega)
      have hsz4 : ((((acc.push ((v[i]'hi &&& 0xFF).toUInt8)).push (((v[i]'hi >>> 8) &&& 0xFF).toUInt8)).push (((v[i]'hi >>> 16) &&& 0xFF).toUInt8)).push (((v[i]'hi >>> 24) &&& 0xFF).toUInt8)).size = acc.size + 4 := by simp
      have hidx : i + 1 + q' = i + (q' + 1) := by omega
      have h0 : acc.size + 4 * (q' + 1) = (acc.size + 4) + 4 * q' := by omega
      have h1 : acc.size + 4 * (q' + 1) + 1 = (acc.size + 4) + 4 * q' + 1 := by omega
      have h2 : acc.size + 4 * (q' + 1) + 2 = (acc.size + 4) + 4 * q' + 2 := by omega
      have h3 : acc.size + 4 * (q' + 1) + 3 = (acc.size + 4) + 4 * q' + 3 := by omega
      rcases hrec with ⟨r0, r1, r2, r3⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [hsz4, hidx, h0] using r0
      · simpa [hsz4, hidx, h1] using r1
      · simpa [hsz4, hidx, h2] using r2
      · simpa [hsz4, hidx, h3] using r3

private theorem sliceBytesToF32Aux_size (b : OdinSlice U8) :
    ∀ rem i acc, i + rem = b.size / 4 →
      (sliceBytesToF32Aux b i acc rem).size = acc.size + rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [sliceBytesToF32Aux]
  | succ k ih =>
    intro i acc hsum
    have hlt : 4 * i + 3 < b.size := by omega
    unfold sliceBytesToF32Aux
    simp only [hlt, ↓reduceDIte]
    rw [ih (i + 1) _ (by omega)]
    simp; omega

private theorem sliceBytesToF32_size (b : OdinSlice U8) :
    (sliceBytesToF32 b).size = b.size / 4 := by
  unfold sliceBytesToF32
  rw [sliceBytesToF32Aux_size b (b.size / 4) 0 #[] (by omega)]
  simp

private theorem sliceBytesToF32Aux_getElem_prefix (b : OdinSlice U8) :
    ∀ rem i acc j (hj : j < acc.size) (hsum : i + rem = b.size / 4),
      (sliceBytesToF32Aux b i acc rem)[j]'(by
        rw [sliceBytesToF32Aux_size b rem i acc hsum]; omega) = acc[j]'hj := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; rfl
  | succ k ih =>
    intro i acc j hj hsum
    have hlt : 4 * i + 3 < b.size := by omega
    unfold sliceBytesToF32Aux
    simp only [hlt, ↓reduceDIte]
    let elem : U32 := UInt32.ofNat (
      (b[4 * i]'(by omega)).toNat +
      (b[4 * i + 1]'(by omega)).toNat * 256 +
      (b[4 * i + 2]'(by omega)).toNat * 65536 +
      (b[4 * i + 3]'(by omega)).toNat * 16777216)
    have hj1 : j < (acc.push elem).size := by simp only [Array.size_push]; omega
    have hstep := ih (i + 1) (acc.push elem) j hj1 (by omega)
    rw [hstep]
    exact Array.getElem_push_lt hj

private theorem sliceBytesToF32Aux_getElem (b : OdinSlice U8) :
    ∀ rem i acc q (hq : q < rem) (hsum : i + rem = b.size / 4),
      (sliceBytesToF32Aux b i acc rem)[acc.size + q]'(by
        rw [sliceBytesToF32Aux_size b rem i acc hsum]; omega) =
      UInt32.ofNat (
        (b[4 * (i + q)]'(by omega)).toNat +
        (b[4 * (i + q) + 1]'(by omega)).toNat * 256 +
        (b[4 * (i + q) + 2]'(by omega)).toNat * 65536 +
        (b[4 * (i + q) + 3]'(by omega)).toNat * 16777216) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hq _; omega
  | succ k ih =>
    intro i acc q hq hsum
    have hlt : 4 * i + 3 < b.size := by omega
    unfold sliceBytesToF32Aux
    simp only [hlt, ↓reduceDIte]
    let elem : U32 := UInt32.ofNat (
      (b[4 * i]'(by omega)).toNat +
      (b[4 * i + 1]'(by omega)).toNat * 256 +
      (b[4 * i + 2]'(by omega)).toNat * 65536 +
      (b[4 * i + 3]'(by omega)).toNat * 16777216)
    cases q with
    | zero =>
      have hsz1 : acc.size < (acc.push elem).size := by simp only [Array.size_push]; omega
      have hp := sliceBytesToF32Aux_getElem_prefix b k (i + 1) (acc.push elem) acc.size hsz1 (by omega)
      exact hp.trans (Array.getElem_push_eq)
    | succ q' =>
      have hrec := ih (i + 1) (acc.push elem) q' (by omega) (by omega)
      have h1 : acc.size + (q' + 1) = (acc.size + 1) + q' := by omega
      have h2 : i + 1 + q' = i + (q' + 1) := by omega
      simpa only [Array.size_push, h1, h2] using hrec

private theorem u32_byte_toNat (u : U32) (k : U32) (hk : k.toNat < 32) :
    ((u >>> k) &&& (0xFF : U32)).toUInt8.toNat = (u.toNat / 2 ^ k.toNat) % 256 := by
  rw [UInt32.toNat_toUInt8]
  have h1 : ((u >>> k) &&& (0xFF : U32)).toNat = (u >>> k).toNat % 256 := by
    have hff : (0xFF : U32).toNat = 2 ^ 8 - 1 := by decide
    rw [UInt32.toNat_and, hff, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1, Nat.mod_mod]
  rw [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

private theorem u32_le_roundtrip_nat (u : U32) :
    UInt32.ofNat (
      (u &&& 0xFF).toUInt8.toNat +
      ((u >>> 8) &&& 0xFF).toUInt8.toNat * 256 +
      ((u >>> 16) &&& 0xFF).toUInt8.toNat * 65536 +
      ((u >>> 24) &&& 0xFF).toUInt8.toNat * 16777216) = u := by
  have hb0 : (u &&& (0xFF : U32)).toUInt8.toNat = u.toNat % 256 := by
    simpa using u32_byte_toNat u 0 (by decide)
  have hb1 : ((u >>> 8) &&& (0xFF : U32)).toUInt8.toNat = (u.toNat / 256) % 256 := by
    simpa using u32_byte_toNat u 8 (by decide)
  have hb2 : ((u >>> 16) &&& (0xFF : U32)).toUInt8.toNat = (u.toNat / 65536) % 256 := by
    simpa using u32_byte_toNat u 16 (by decide)
  have hb3 : ((u >>> 24) &&& (0xFF : U32)).toUInt8.toNat = (u.toNat / 16777216) % 256 := by
    simpa using u32_byte_toNat u 24 (by decide)
  rw [hb0, hb1, hb2, hb3]
  have hlt : u.toNat < 4294967296 := u.toBitVec.isLt
  have hsum :
      u.toNat % 256 + (u.toNat / 256) % 256 * 256 +
      (u.toNat / 65536) % 256 * 65536 + (u.toNat / 16777216) % 256 * 16777216 = u.toNat := by
    omega
  rw [hsum, UInt32.ofNat_toNat]

private theorem sliceBytesToF32_reinterpret (v : OdinSlice OdinFloat32) :
    sliceBytesToF32 (sliceReinterpretF32ToBytes v) = v := by
  apply Array.ext
  · rw [sliceBytesToF32_size, sliceReinterpretF32ToBytes_size]; omega
  · intro i hi1 hi2
    have hsz : (sliceReinterpretF32ToBytes v).size / 4 = v.size := by
      rw [sliceReinterpretF32ToBytes_size]; omega
    have hq : i < (sliceReinterpretF32ToBytes v).size / 4 := by omega
    have hg := sliceBytesToF32Aux_getElem (sliceReinterpretF32ToBytes v)
      ((sliceReinterpretF32ToBytes v).size / 4) 0 #[] i hq (by omega)
    have hr := sliceReinterpretF32ToBytesAux_getElem v v.size 0 #[] i hi2 (by omega)
    rcases hr with ⟨r0, r1, r2, r3⟩
    simp only [Nat.zero_add, Array.size_empty] at hg r0 r1 r2 r3
    change (sliceBytesToF32Aux (sliceReinterpretF32ToBytes v) 0 #[] ((sliceReinterpretF32ToBytes v).size / 4))[i]'(by
      rw [sliceBytesToF32Aux_size _ _ 0 #[] (by omega)]; simp; omega) = v[i]'hi2
    rw [hg]
    unfold sliceReinterpretF32ToBytes
    rw [r0, r1, r2, r3, u32_le_roundtrip_nat]

private theorem sliceCopyIntoF32Reinterpret_exact (payload : OdinString)
    (hmod : payload.size % 4 = 0) (hsz : (payload.size : Int) ≤ i64MaxInt) :
    sliceCopyIntoF32Reinterpret (Array.replicate (payload.size / 4) (0 : OdinFloat32)) payload =
      .ok (sliceBytesToF32 payload) := by
  unfold sliceCopyIntoF32Reinterpret
  dsimp only
  have hrawSz : (sliceReinterpretF32ToBytes (Array.replicate (payload.size / 4) (0 : OdinFloat32))).size = payload.size := by
    rw [sliceReinterpretF32ToBytes_size, Array.size_replicate]; omega
  rw [sliceLen_ok _ (by rw [hrawSz]; exact hsz)]
  simp only [bind, pure]
  unfold sliceCopyInto
  have h0to : (0 : I64).toInt = 0 := by decide
  have hnto := int64_toInt_ofInt_nat (sliceReinterpretF32ToBytes (Array.replicate (payload.size / 4) (0 : OdinFloat32))).size
    (by rw [hrawSz]; exact hsz)
  rw [h0to, hnto]
  have h1 : ¬ ((0 : Int) < 0) := by omega
  have h2 : ¬ ((0 : Int) > ((sliceReinterpretF32ToBytes (Array.replicate (payload.size / 4) (0 : OdinFloat32))).size : Int)) := by omega
  have h3 : ¬ (((sliceReinterpretF32ToBytes (Array.replicate (payload.size / 4) (0 : OdinFloat32))).size : Int).toNat >
      (sliceReinterpretF32ToBytes (Array.replicate (payload.size / 4) (0 : OdinFloat32))).size) := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  apply congrArg Result.ok
  apply congrArg sliceBytesToF32
  apply Array.ext
  · rw [sliceCopyLoop_size, hrawSz]
  · intro i hi1 hi2
    have hmin : min (sliceReinterpretF32ToBytes (Array.replicate (payload.size / 4) (0 : OdinFloat32))).size payload.size = payload.size := by
      rw [hrawSz]; omega
    have hin := sliceCopyLoop_getElem_in payload payload.size
      (sliceReinterpretF32ToBytes (Array.replicate (payload.size / 4) (0 : OdinFloat32)))
      0 0 i (by rw [hrawSz]; exact hi2) (by omega) (by omega) (by rw [hrawSz]; omega) (by omega)
    simpa [hmin] using hin

/-- `embeddings.odin:pgvector_pack_f32` is UB-free whenever `4 + 4 * len(v) ≤ i64MaxInt`
and outputs the exact `"PGV4"` header followed by tightly packed little-endian binary32
bytes (or `""` on empty input). -/
theorem pgvector_pack_f32_exact (v : OdinSlice OdinFloat32)
    (hsz : ((4 + 4 * v.size : Nat) : Int) ≤ i64MaxInt) :
    pgvector_pack_f32 v = .ok (pgvectorPackSpec v) ∧
    (v.size > 0 → (pgvectorPackSpec v).size = 4 + 4 * v.size) := by
  have hpack : pgvector_pack_f32 v = .ok (pgvectorPackSpec v) := by
    unfold pgvector_pack_f32 pgvectorPackSpec
    rw [sliceLen_ok v (by omega)]
    simp only [bind, pure]
    rw [int64_ofInt_eq_zero_iff v.size (by omega)]
    by_cases h0 : v.size = 0
    · simp [h0]
    · have h0b : (v.size == 0) = false := by
        cases h : v.size with
        | zero => exact absurd h h0
        | succ _ => rfl
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, h0]
      have hmagLen : sliceLen #[(80 : U8), 71, 86, 52] = .ok (4 : I64) := by
        unfold sliceLen; simp [i64MaxInt]
      rw [hmagLen]
      simp only [bind, pure]
      have h4i : (4 : I64) = Int64.ofInt ((4 : Nat) : Int) := by decide
      have hmul : Int64.ofInt (v.size : Int) * (4 : I64) = Int64.ofInt ((v.size * 4 : Nat) : Int) := by
        rw [h4i]; exact int64_ofInt_mul v.size 4 (by omega) (by omega) (by unfold i64MaxInt; omega)
      have hadd : (4 : I64) + Int64.ofInt ((v.size * 4 : Nat) : Int) = Int64.ofInt ((4 + v.size * 4 : Nat) : Int) := by
        rw [h4i]; exact int64_ofInt_add 4 (v.size * 4) (by omega)
      rw [hmul, hadd]
      unfold odinMakeSlice
      have htot := int64_toInt_ofInt_nat (4 + v.size * 4) (by omega)
      have hneg : ¬ (Int64.ofInt ((4 + v.size * 4 : Nat) : Int) < (0 : I64)) := by
        rw [Int64.lt_iff_toInt_lt, htot]
        have hz : (0 : I64).toInt = 0 := by decide
        omega
      have htotNat : (Int64.ofInt ((4 + v.size * 4 : Nat) : Int)).toInt.toNat = 4 + v.size * 4 := by omega
      simp only [hneg, ↓reduceIte, htotNat]
      -- First copy: 4-byte magic into buf[0:4]
      have hcopy1 : sliceCopyInto (Array.replicate (4 + v.size * 4) (0 : U8)) (0 : I64) (4 : I64) #[(80 : U8), 71, 86, 52] =
          .ok (sliceCopyLoop (Array.replicate (4 + v.size * 4) (0 : U8)) pgvMagic 0 0 4) := by
        unfold sliceCopyInto pgvMagic
        have h0t : (0 : I64).toInt = 0 := by decide
        have h4t : (4 : I64).toInt = 4 := by decide
        rw [h0t, h4t]
        have h1 : ¬ ((0 : Int) < 0) := by omega
        have h2 : ¬ ((0 : Int) > 4) := by omega
        have h3 : ¬ ((4 : Int).toNat > (Array.replicate (4 + v.size * 4) (0 : U8)).size) := by simp
        simp only [h1, h2, h3, ↓reduceIte]
        have hmin : min ((4 : Int).toNat - (0 : Int).toNat) (#[(80 : U8), 71, 86, 52] : Array U8).size = 4 := by decide
        rw [hmin]; rfl
      rw [hcopy1]
      simp only [bind, pure]
      have hbuf1Sz : (sliceCopyLoop (Array.replicate (4 + v.size * 4) (0 : U8)) pgvMagic 0 0 4).size = 4 + v.size * 4 := by
        rw [sliceCopyLoop_size, Array.size_replicate]
      rw [sliceLen_ok _ (by rw [hbuf1Sz]; omega)]
      simp only [bind, pure]
      unfold sliceCopyInto
      have h4t : (4 : I64).toInt = 4 := by decide
      rw [h4t, int64_toInt_ofInt_nat _ (by rw [hbuf1Sz]; omega)]
      have hc1 : ¬ ((4 : Int) < 0) := by omega
      have hc2 : ¬ ((4 : Int) > ((sliceCopyLoop (Array.replicate (4 + v.size * 4) (0 : U8)) pgvMagic 0 0 4).size : Int)) := by
        rw [hbuf1Sz]; omega
      have hc3 : ¬ (((sliceCopyLoop (Array.replicate (4 + v.size * 4) (0 : U8)) pgvMagic 0 0 4).size : Int).toNat >
          (sliceCopyLoop (Array.replicate (4 + v.size * 4) (0 : U8)) pgvMagic 0 0 4).size) := by omega
      simp only [hc1, hc2, hc3, ↓reduceIte]
      apply congrArg Result.ok
      apply Array.ext
      · rw [sliceCopyLoop_size, hbuf1Sz, Array.size_append, sliceReinterpretF32ToBytes_size]
        unfold pgvMagic; simp; omega
      · intro i hi1 hi2
        have hmin2 : min ((sliceCopyLoop (Array.replicate (4 + v.size * 4) (0 : U8)) pgvMagic 0 0 4).size - 4)
            (sliceReinterpretF32ToBytes v).size = 4 * v.size := by
          rw [hbuf1Sz, sliceReinterpretF32ToBytes_size]; omega
        have hmagSz : pgvMagic.size = 4 := by decide
        have hi2' : i < 4 + 4 * v.size := by
          rw [Array.size_append, hmagSz, sliceReinterpretF32ToBytes_size] at hi2; exact hi2
        by_cases hlt4 : i < 4
        · have hlt := sliceCopyLoop_getElem_lt (sliceReinterpretF32ToBytes v) (4 * v.size)
            (sliceCopyLoop (Array.replicate (4 + v.size * 4) (0 : U8)) pgvMagic 0 0 4)
            4 0 i (by rw [hbuf1Sz]; omega) hlt4
          have hin := sliceCopyLoop_getElem_in pgvMagic 4
            (Array.replicate (4 + v.size * 4) (0 : U8)) 0 0 i (by simp only [Array.size_replicate]; omega)
            (by omega) hlt4 (by simp only [Array.size_replicate]; omega) (by rw [hmagSz]; omega)
          have hlhs : (sliceCopyLoop (sliceCopyLoop (Array.replicate (4 + v.size * 4) (0 : U8)) pgvMagic 0 0 4)
              (sliceReinterpretF32ToBytes v) (4 : Int).toNat 0
              (min (((sliceCopyLoop (Array.replicate (4 + v.size * 4) (0 : U8)) pgvMagic 0 0 4).size : Int).toNat - (4 : Int).toNat)
                (sliceReinterpretF32ToBytes v).size))[i]'hi1 = pgvMagic[i]'(by rw [hmagSz]; exact hlt4) := by
            simpa [hmin2, hlt] using hin
          rw [hlhs, Array.getElem_append_left (by rw [hmagSz]; exact hlt4)]
        · have hin := sliceCopyLoop_getElem_in (sliceReinterpretF32ToBytes v) (4 * v.size)
            (sliceCopyLoop (Array.replicate (4 + v.size * 4) (0 : U8)) pgvMagic 0 0 4)
            4 0 i (by rw [hbuf1Sz]; omega)
            (by omega) (by omega)
            (by rw [hbuf1Sz]; omega) (by rw [sliceReinterpretF32ToBytes_size]; omega)
          have hlhs : (sliceCopyLoop (sliceCopyLoop (Array.replicate (4 + v.size * 4) (0 : U8)) pgvMagic 0 0 4)
              (sliceReinterpretF32ToBytes v) (4 : Int).toNat 0
              (min (((sliceCopyLoop (Array.replicate (4 + v.size * 4) (0 : U8)) pgvMagic 0 0 4).size : Int).toNat - (4 : Int).toNat)
                (sliceReinterpretF32ToBytes v).size))[i]'hi1 = (sliceReinterpretF32ToBytes v)[i - 4]'(by
                  rw [sliceReinterpretF32ToBytes_size]; omega) := by
            simpa [hmin2] using hin
          rw [hlhs, Array.getElem_append_right (by rw [hmagSz]; omega)]
          simp [hmagSz]
  refine ⟨hpack, ?_⟩
  intro hpos
  unfold pgvectorPackSpec
  have hne : v.size ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Array.size_append, sliceReinterpretF32ToBytes_size]
  unfold pgvMagic; simp

private theorem u32_le_bytes_roundtrip (b0 b1 b2 b3 : U8) :
    let u : U32 := UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)
    ((u &&& 0xFF).toUInt8 = b0) ∧
    (((u >>> 8) &&& 0xFF).toUInt8 = b1) ∧
    (((u >>> 16) &&& 0xFF).toUInt8 = b2) ∧
    (((u >>> 24) &&& 0xFF).toUInt8 = b3) := by
  intro u
  have h0 : b0.toNat < 256 := b0.toNat_lt
  have h1 : b1.toNat < 256 := b1.toNat_lt
  have h2 : b2.toNat < 256 := b2.toNat_lt
  have h3 : b3.toNat < 256 := b3.toNat_lt
  have hu : u.toNat = b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 := by
    dsimp only [u]
    exact UInt32.toNat_ofNat_of_lt (by change _ < 2 ^ 32; omega)
  have hb0 : (u &&& (0xFF : U32)).toUInt8.toNat = u.toNat % 256 := by
    simpa using u32_byte_toNat u 0 (by decide)
  have hb1 : ((u >>> 8) &&& (0xFF : U32)).toUInt8.toNat = (u.toNat / 256) % 256 := by
    simpa using u32_byte_toNat u 8 (by decide)
  have hb2 : ((u >>> 16) &&& (0xFF : U32)).toUInt8.toNat = (u.toNat / 65536) % 256 := by
    simpa using u32_byte_toNat u 16 (by decide)
  have hb3 : ((u >>> 24) &&& (0xFF : U32)).toUInt8.toNat = (u.toNat / 16777216) % 256 := by
    simpa using u32_byte_toNat u 24 (by decide)
  refine ⟨UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_⟩
  · rw [hb0, hu]; omega
  · rw [hb1, hu]; omega
  · rw [hb2, hu]; omega
  · rw [hb3, hu]; omega

private theorem sliceReinterpretF32ToBytes_bytesToF32 (payload : OdinSlice U8)
    (hmod : payload.size % 4 = 0) :
    sliceReinterpretF32ToBytes (sliceBytesToF32 payload) = payload := by
  apply Array.ext
  · rw [sliceReinterpretF32ToBytes_size, sliceBytesToF32_size]; omega
  · intro i hi1 hi2
    have hq : i / 4 < (sliceBytesToF32 payload).size := by
      rw [sliceBytesToF32_size]; omega
    have hr := sliceReinterpretF32ToBytesAux_getElem (sliceBytesToF32 payload)
      (sliceBytesToF32 payload).size 0 #[] (i / 4) hq (by omega)
    have hg := sliceBytesToF32Aux_getElem payload (payload.size / 4) 0 #[] (i / 4)
      (by rw [sliceBytesToF32_size] at hq; exact hq) (by omega)
    rcases hr with ⟨r0, r1, r2, r3⟩
    simp only [Nat.zero_add, Array.size_empty] at hg r0 r1 r2 r3
    have hrt := u32_le_bytes_roundtrip
      (payload[4 * (i / 4)]'(by omega))
      (payload[4 * (i / 4) + 1]'(by omega))
      (payload[4 * (i / 4) + 2]'(by omega))
      (payload[4 * (i / 4) + 3]'(by omega))
    have hget : (sliceBytesToF32 payload)[i / 4]'hq =
        UInt32.ofNat ((payload[4 * (i / 4)]'(by omega)).toNat +
          (payload[4 * (i / 4) + 1]'(by omega)).toNat * 256 +
          (payload[4 * (i / 4) + 2]'(by omega)).toNat * 65536 +
          (payload[4 * (i / 4) + 3]'(by omega)).toNat * 16777216) := by
      simpa [sliceBytesToF32] using hg
    have hmod_cases : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hmod_cases with hm | hm | hm | hm
    · have hi_eq : i = 4 * (i / 4) := by omega
      have hidx : (sliceReinterpretF32ToBytes (sliceBytesToF32 payload))[i]'hi1 =
          (sliceReinterpretF32ToBytesAux (sliceBytesToF32 payload) 0 #[] (sliceBytesToF32 payload).size)[4 * (i / 4)]'(by
            rw [sliceReinterpretF32ToBytesAux_size _ _ 0 #[] (by omega)]; simp; omega) := by
        unfold sliceReinterpretF32ToBytes; congr 1
      have hp_eq : payload[i]'hi2 = payload[4 * (i / 4)]'(by omega) := by congr 1
      rw [hidx, hp_eq, r0, hget]; exact hrt.1
    · have hi_eq : i = 4 * (i / 4) + 1 := by omega
      have hidx : (sliceReinterpretF32ToBytes (sliceBytesToF32 payload))[i]'hi1 =
          (sliceReinterpretF32ToBytesAux (sliceBytesToF32 payload) 0 #[] (sliceBytesToF32 payload).size)[4 * (i / 4) + 1]'(by
            rw [sliceReinterpretF32ToBytesAux_size _ _ 0 #[] (by omega)]; simp; omega) := by
        unfold sliceReinterpretF32ToBytes; congr 1
      have hp_eq : payload[i]'hi2 = payload[4 * (i / 4) + 1]'(by omega) := by congr 1
      rw [hidx, hp_eq, r1, hget]; exact hrt.2.1
    · have hi_eq : i = 4 * (i / 4) + 2 := by omega
      have hidx : (sliceReinterpretF32ToBytes (sliceBytesToF32 payload))[i]'hi1 =
          (sliceReinterpretF32ToBytesAux (sliceBytesToF32 payload) 0 #[] (sliceBytesToF32 payload).size)[4 * (i / 4) + 2]'(by
            rw [sliceReinterpretF32ToBytesAux_size _ _ 0 #[] (by omega)]; simp; omega) := by
        unfold sliceReinterpretF32ToBytes; congr 1
      have hp_eq : payload[i]'hi2 = payload[4 * (i / 4) + 2]'(by omega) := by congr 1
      rw [hidx, hp_eq, r2, hget]; exact hrt.2.2.1
    · have hi_eq : i = 4 * (i / 4) + 3 := by omega
      have hidx : (sliceReinterpretF32ToBytes (sliceBytesToF32 payload))[i]'hi1 =
          (sliceReinterpretF32ToBytesAux (sliceBytesToF32 payload) 0 #[] (sliceBytesToF32 payload).size)[4 * (i / 4) + 3]'(by
            rw [sliceReinterpretF32ToBytesAux_size _ _ 0 #[] (by omega)]; simp; omega) := by
        unfold sliceReinterpretF32ToBytes; congr 1
      have hp_eq : payload[i]'hi2 = payload[4 * (i / 4) + 3]'(by omega) := by congr 1
      rw [hidx, hp_eq, r3, hget]; exact hrt.2.2.2

/-- `embeddings.odin:pgvector_unpack_f32` is UB-free for all `i64`-length strings
and matches the strict `"PGV4"` specification `pgvectorUnpackSpec`. -/
theorem pgvector_unpack_f32_exact (raw : OdinString) (hsz : (raw.size : Int) ≤ i64MaxInt) :
    pgvector_unpack_f32 raw = .ok (pgvectorUnpackSpec raw) := by
  unfold pgvector_unpack_f32 pgvectorUnpackSpec
  rw [sliceLen_ok raw hsz]
  simp only [bind, pure]
  have hmagLen : sliceLen #[(80 : U8), 71, 86, 52] = .ok (4 : I64) := by
    unfold sliceLen; simp [i64MaxInt]
  rw [hmagLen]
  simp only [bind, pure]
  have h8i : ((4 : I64) + (4 : I64)) = (8 : I64) := by decide
  rw [h8i]
  have hlt8 : (Int64.ofInt (raw.size : Int) < (8 : I64)) ↔ raw.size < 8 := by
    have h8t : (8 : I64).toInt = 8 := by decide
    simp only [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat raw.size hsz, h8t]
    omega
  by_cases h8 : raw.size < 8
  · have h8b : Int64.ofInt (raw.size : Int) < (8 : I64) := hlt8.mpr h8
    simp [h8, h8b]
  · have h8n : ¬ (Int64.ofInt (raw.size : Int) < (8 : I64)) := fun h => h8 (hlt8.mp h)
    simp only [h8n, h8, decide_false, Bool.false_or, ↓reduceIte]
    have hsub4 : sliceSub raw (0 : I64) (4 : I64) = .ok (raw.extract 0 4) := by
      unfold sliceSub
      have h0t : (0 : I64).toInt = 0 := by decide
      have h4t : (4 : I64).toInt = 4 := by decide
      rw [h0t, h4t]
      have c1 : ¬ ((0 : Int) < 0) := by omega
      have c2 : ¬ ((4 : Int) < 0) := by omega
      have c3 : ¬ ((4 : Int) > (raw.size : Int)) := by omega
      have c4 : ¬ ((4 : Int).toNat > raw.size) := by omega
      simp only [c1, c2, c3, c4, Bool.or_self, ↓reduceIte]
      rfl
    rw [hsub4]
    simp only [bind, pure]
    have hmagNe : (raw.extract 0 4 != #[(80 : U8), 71, 86, 52]) = (raw.extract 0 4 != pgvMagic) := rfl
    rw [hmagNe]
    by_cases hmag : (raw.extract 0 4 != pgvMagic) = true
    · simp [hmag]
    · simp only [hmag, ↓reduceIte]
      have hsubTail : sliceSub raw (4 : I64) (Int64.ofInt (raw.size : Int)) = .ok (raw.extract 4 raw.size) := by
        unfold sliceSub
        have h4t : (4 : I64).toInt = 4 := by decide
        rw [h4t, int64_toInt_ofInt_nat raw.size hsz]
        have c1 : ¬ ((4 : Int) < 0) := by omega
        have c2 : ¬ ((raw.size : Int) < 4) := by omega
        have c3 : ¬ ((raw.size : Int) > (raw.size : Int)) := by omega
        have c4 : ¬ (raw.size > raw.size) := by omega
        simp only [c1, c2, c3, Bool.or_self, ↓reduceIte, Int.toNat_natCast, c4]
        rfl
      rw [hsubTail]
      simp only [bind, pure]
      have hpaySz : ((raw.extract 4 raw.size).size : Int) ≤ i64MaxInt := by
        simp [Array.size_extract]; omega
      rw [sliceLen_ok (raw.extract 4 raw.size) hpaySz]
      simp only [bind, pure]
      have h4i : (4 : I64) = Int64.ofInt ((4 : Nat) : Int) := by decide
      rw [h4i, i64Rem_nat_ok (raw.extract 4 raw.size).size 4 (by omega) hpaySz (by unfold i64MaxInt; omega)]
      simp only [bind, pure]
      have hmod_le : (((raw.extract 4 raw.size).size % 4 : Nat) : Int) ≤ i64MaxInt := by
        unfold i64MaxInt; omega
      have hmod_eq : (Int64.ofInt (((raw.extract 4 raw.size).size % 4 : Nat) : Int) != (0 : I64)) =
          ((raw.extract 4 raw.size).size % 4 != 0) := by
        simp only [bne]
        rw [int64_ofInt_eq_zero_iff ((raw.extract 4 raw.size).size % 4) hmod_le]
      rw [hmod_eq]
      by_cases hmod : (raw.extract 4 raw.size).size % 4 = 0
      · simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [i64Div_nat_ok (raw.extract 4 raw.size).size 4 (by omega) hpaySz (by unfold i64MaxInt; omega)]
        simp only [bind, pure]
        unfold odinMakeSlice
        have hdiv_to := int64_toInt_ofInt_nat ((raw.extract 4 raw.size).size / 4) (by omega)
        have hneg : ¬ (Int64.ofInt (((raw.extract 4 raw.size).size / 4 : Nat) : Int) < (0 : I64)) := by
          rw [Int64.lt_iff_toInt_lt, hdiv_to]
          have hz : (0 : I64).toInt = 0 := by decide
          omega
        have hdiv_nat : (Int64.ofInt (((raw.extract 4 raw.size).size / 4 : Nat) : Int)).toInt.toNat =
            (raw.extract 4 raw.size).size / 4 := by omega
        simp only [hneg, ↓reduceIte, hdiv_nat]
        rw [sliceCopyIntoF32Reinterpret_exact (raw.extract 4 raw.size) hmod hpaySz]
      · have hmod_t : ((raw.extract 4 raw.size).size % 4 != 0) = true := by
          simp only [bne_iff_ne]; exact hmod
        simp only [hmod_t, ↓reduceIte]; rfl

/-- End-to-end binary pgvector round-trip: packing any non-empty `[]f32` vector
with `pgvector_pack_f32` and feeding it into `pgvector_unpack_f32` recovers the
exact bit-identical `[]f32` vector; empty vectors pack to `""` and are rejected
by `pgvector_unpack_f32`. -/
theorem pgvector_pack_unpack_roundtrip (v : OdinSlice OdinFloat32)
    (hsz : ((4 + 4 * v.size : Nat) : Int) ≤ i64MaxInt) :
    (v.size > 0 → (pgvector_pack_f32 v >>= pgvector_unpack_f32) = .ok (v, true)) ∧
    ((pgvector_pack_f32 #[] >>= pgvector_unpack_f32) = .ok (#[], false)) := by
  refine ⟨?_, ?_⟩
  · intro hpos
    rw [(pgvector_pack_f32_exact v hsz).1]
    simp only [bind]
    have hne : v.size ≠ 0 := by omega
    have hpSz : (pgvectorPackSpec v).size = 4 + 4 * v.size := (pgvector_pack_f32_exact v hsz).2 hpos
    rw [pgvector_unpack_f32_exact (pgvectorPackSpec v) (by rw [hpSz]; exact hsz)]
    congr 1
    unfold pgvectorUnpackSpec pgvectorPackSpec
    simp only [hne, ↓reduceIte]
    have hszP : (pgvMagic ++ sliceReinterpretF32ToBytes v).size = 4 + 4 * v.size := by
      rw [Array.size_append, sliceReinterpretF32ToBytes_size]; unfold pgvMagic; simp
    have hnlt8 : ¬ ((pgvMagic ++ sliceReinterpretF32ToBytes v).size < 8) := by omega
    have hpre : (pgvMagic ++ sliceReinterpretF32ToBytes v).extract 0 4 = pgvMagic := by
      apply Array.ext
      · simp only [Array.size_extract, hszP]; unfold pgvMagic; simp
      · intro i hi1 hi2
        rw [Array.getElem_extract]
        have hlt4 : 0 + i < pgvMagic.size := by unfold pgvMagic at hi2 ⊢; simp at hi2 ⊢; omega
        rw [Array.getElem_append_left hlt4]
        simp
    have htail : (pgvMagic ++ sliceReinterpretF32ToBytes v).extract 4 (pgvMagic ++ sliceReinterpretF32ToBytes v).size =
        sliceReinterpretF32ToBytes v := by
      apply Array.ext
      · simp only [Array.size_extract, hszP, sliceReinterpretF32ToBytes_size]; omega
      · intro i hi1 hi2
        rw [Array.getElem_extract]
        have hmag4 : pgvMagic.size = 4 := by decide
        rw [Array.getElem_append_right (by omega)]
        simp [hmag4]
    simp only [hnlt8, decide_false, hpre, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, htail]
    have hts : (sliceReinterpretF32ToBytes v).size = 4 * v.size := sliceReinterpretF32ToBytes_size v
    have htmod : (sliceReinterpretF32ToBytes v).size % 4 = 0 := by omega
    simp only [htmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [sliceBytesToF32_reinterpret]
  · have h0 : ((4 + 4 * (#[] : OdinSlice OdinFloat32).size : Nat) : Int) ≤ i64MaxInt := by
      simp [i64MaxInt]
    rw [(pgvector_pack_f32_exact #[] h0).1]
    simp only [bind, pgvectorPackSpec, Array.size_empty, ↓reduceIte]
    rw [pgvector_unpack_f32_exact #[] (by simp [i64MaxInt])]
    rfl

/-- Post-fix strict validation & exact inverse characterization of `embeddings.odin:pgvector_unpack_f32`:
1. Bare `"PGV4"` header (4 bytes) is rejected (`ok = false`) — no fallthrough to raw `[]f32`.
2. Non-`"PGV4"` ASCII inputs (`"null"`, `" [1,2]"`) are rejected (`ok = false`).
3. Any short input (`len < 8`), any non-`"PGV4"` prefix, and any `"PGV4"` payload with trailing
   non-multiple-of-4 bytes (`"PGV4" ++ #[b0, b1, b2]`, `"PGV4" ++ #[b0, b1, b2, 0, b0]`, or any
   `payload` with `payload.size % 4 ≠ 0`) is rejected (`ok = false`).
4. Exact image: `pgvector_unpack_f32 raw = .ok (v, true)` implies `v.size > 0` and
   `raw = pgvectorPackSpec v` (bijection with non-empty `pgvector_pack_f32` outputs). -/
theorem pgvector_unpack_f32_strict_validation (b0 b1 b2 : U8) :
    (pgvector_unpack_f32 pgvMagic = .ok (#[], false)) ∧
    (pgvector_unpack_f32 wNullStr = .ok (#[], false)) ∧
    (pgvector_unpack_f32 wBracketStr = .ok (#[], false)) ∧
    (∀ raw : OdinString, raw.size < 8 → pgvector_unpack_f32 raw = .ok (#[], false)) ∧
    (∀ raw : OdinString, (raw.size : Int) ≤ i64MaxInt → raw.extract 0 4 ≠ pgvMagic →
      pgvector_unpack_f32 raw = .ok (#[], false)) ∧
    (pgvector_unpack_f32 (pgvMagic ++ #[b0, b1, b2]) = .ok (#[], false)) ∧
    (pgvector_unpack_f32 (pgvMagic ++ #[b0, b1, b2, (0 : U8), b0]) = .ok (#[], false)) ∧
    (∀ raw : OdinString, ∀ v : OdinSlice OdinFloat32, (raw.size : Int) ≤ i64MaxInt →
      pgvector_unpack_f32 raw = .ok (v, true) → v.size > 0 ∧ raw = pgvectorPackSpec v) := by
  have hshort : ∀ raw : OdinString, raw.size < 8 → pgvector_unpack_f32 raw = .ok (#[], false) := by
    intro raw hlt
    rw [pgvector_unpack_f32_exact raw (by unfold i64MaxInt; omega)]
    unfold pgvectorUnpackSpec
    simp [hlt]
  refine ⟨hshort pgvMagic (by decide), hshort wNullStr (by decide), hshort wBracketStr (by decide), hshort, ?_, ?_, ?_, ?_⟩
  · intro raw hsz hne
    rw [pgvector_unpack_f32_exact raw hsz]
    unfold pgvectorUnpackSpec
    have hneb : (raw.extract 0 4 != pgvMagic) = true := bne_iff_ne.mpr hne
    simp [hneb]
  · exact hshort (pgvMagic ++ #[b0, b1, b2]) (by simp [pgvMagic])
  · have hsz : ((pgvMagic ++ #[b0, b1, b2, (0 : U8), b0]).size : Int) ≤ i64MaxInt := by
      simp [pgvMagic, i64MaxInt]
    rw [pgvector_unpack_f32_exact _ hsz]
    apply congrArg Result.ok
    unfold pgvectorUnpackSpec
    have h9 : (pgvMagic ++ #[b0, b1, b2, (0 : U8), b0]).size = 9 := by simp [pgvMagic]
    have hnlt8 : ¬ ((pgvMagic ++ #[b0, b1, b2, (0 : U8), b0]).size < 8) := by omega
    have hpre : (pgvMagic ++ #[b0, b1, b2, (0 : U8), b0]).extract 0 4 = pgvMagic := by
      apply Array.ext
      · simp only [Array.size_extract, h9]; unfold pgvMagic; simp
      · intro i hi1 hi2
        rw [Array.getElem_extract]
        have hlt4 : 0 + i < pgvMagic.size := by simp [pgvMagic] at hi2 ⊢; omega
        rw [Array.getElem_append_left hlt4]; simp
    have htSz : ((pgvMagic ++ #[b0, b1, b2, (0 : U8), b0]).extract 4 (pgvMagic ++ #[b0, b1, b2, (0 : U8), b0]).size).size = 5 := by
      simp only [Array.size_extract, h9]; omega
    simp only [hnlt8, decide_false, hpre, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, htSz]
    rfl
  · intro raw v hsz huk
    rw [pgvector_unpack_f32_exact raw hsz] at huk
    have hspec := Result.ok.inj huk
    unfold pgvectorUnpackSpec at hspec
    by_cases hbad : (raw.size < 8 || raw.extract 0 4 != pgvMagic) = true
    · simp only [hbad, ↓reduceIte] at hspec
      exact absurd (Prod.mk.inj hspec).2 (by decide)
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hspec
      have hge8 : 8 ≤ raw.size := by
        apply Classical.byContradiction; intro hlt
        have : raw.size < 8 := by omega
        simp [this] at hbad
      have hpre : raw.extract 0 4 = pgvMagic := by
        apply Classical.byContradiction; intro hne
        have : (raw.extract 0 4 != pgvMagic) = true := bne_iff_ne.mpr hne
        simp [this] at hbad
      by_cases hmod : ((raw.extract 4 raw.size).size % 4 != 0) = true
      · simp only [hmod, ↓reduceIte] at hspec
        exact absurd (Prod.mk.inj hspec).2 (by decide)
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hspec
        have hmod0 : (raw.extract 4 raw.size).size % 4 = 0 := by
          apply Classical.byContradiction; intro hne
          have : ((raw.extract 4 raw.size).size % 4 != 0) = true := bne_iff_ne.mpr hne
          exact hmod this
        have hv_eq : sliceBytesToF32 (raw.extract 4 raw.size) = v := (Prod.mk.inj hspec).1
        have hv_pos : v.size > 0 := by
          rw [← hv_eq, sliceBytesToF32_size, Array.size_extract]; omega
        refine ⟨hv_pos, ?_⟩
        unfold pgvectorPackSpec
        have hv_ne0 : v.size ≠ 0 := by omega
        simp only [hv_ne0, ↓reduceIte]
        rw [← hv_eq, sliceReinterpretF32ToBytes_bytesToF32 (raw.extract 4 raw.size) hmod0]
        apply Array.ext
        · rw [Array.size_append, Array.size_extract]; unfold pgvMagic; simp; omega
        · intro i hi1 hi2
          have hmag4 : pgvMagic.size = 4 := by decide
          by_cases hi4 : i < 4
          · rw [Array.getElem_append_left (by omega)]
            have h0i : i < (raw.extract 0 4).size := by rw [Array.size_extract]; omega
            have hget := Array.getElem_extract (xs := raw) (start := 0) (stop := 4) (i := i) h0i
            simp only [Nat.zero_add] at hget
            rw [← hget]
            simp [hpre]
          · rw [Array.getElem_append_right (by omega)]
            have hsub : i - pgvMagic.size < (raw.extract 4 raw.size).size := by
              rw [Array.size_extract]; omega
            rw [Array.getElem_extract]
            congr 1; omega

-- ---- quantize_bits_f64 (#no_bounds_check bounds safety & bit-level spec) ----

private theorem quantizeBitsLoop_size (v : OdinSlice OdinFloat64) :
    ∀ rem idx buf, (quantizeBitsLoop v idx buf rem).size = buf.size := by
  intro rem
  induction rem with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro idx buf
    unfold quantizeBitsLoop
    split
    · rw [ih]
      split
      · split
        · simp
        · rfl
      · rfl
    · rfl

private theorem i64_shr_3_nat (i : Nat) (hi : (i : Int) ≤ i64MaxInt) :
    i64Shr (Int64.ofInt (i : Int)) (3 : I64) = .ok (Int64.ofInt ((i / 8 : Nat) : Int)) := by
  unfold i64Shr
  have hcond : (decide ((3 : I64).toInt < 0) || decide ((3 : I64).toInt ≥ 64)) = false := by decide
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply congrArg Result.ok
  apply Int64.toInt_inj.mp
  have h3o : Int64.ofInt (3 : I64).toInt = (3 : I64) := by decide
  rw [h3o]
  have h3smod : ((3 : I64).toBitVec.smod (64 : BitVec 64)) = (3 : BitVec 64) := by decide
  have hsh : ((Int64.ofInt (i : Int) >>> (3 : I64)).toBitVec) = (Int64.ofInt (i : Int)).toBitVec.sshiftRight 3 := by
    rw [Int64.toBitVec_shiftRight, h3smod]
    rfl
  change (Int64.ofInt (i : Int) >>> (3 : I64)).toBitVec.toInt = (Int64.ofInt ((i / 8 : Nat) : Int)).toInt
  rw [hsh, BitVec.toInt_sshiftRight]
  have htoi : (Int64.ofInt (i : Int)).toBitVec.toInt = (i : Int) := int64_toInt_ofInt_nat i hi
  rw [htoi, int64_toInt_ofInt_nat (i / 8) (by omega)]
  change Int.ofNat (i >>> 3) = Int.ofNat (i / 8)
  rw [Nat.shiftRight_eq_div_pow]

private theorem u8_shl_and7_nat (i : Nat) (hi : (i : Int) ≤ i64MaxInt) :
    u8Shl (1 : U8) (i64ToU8 (Int64.ofInt (i : Int) &&& (7 : I64))) = .ok ((1 : U8) <<< UInt8.ofNat (i % 8)) := by
  have hand : i64ToU8 (Int64.ofInt (i : Int) &&& (7 : I64)) = UInt8.ofNat (i % 8) := by
    apply UInt8.toNat_inj.mp
    unfold i64ToU8
    rw [UInt64.toNat_toUInt8, UInt8.toNat_ofNat']
    have h7 : (7 : I64).toUInt64.toNat = 2 ^ 3 - 1 := by decide
    have hiu : (Int64.ofInt (i : Int)).toUInt64.toNat = i := by
      have hlt : i < 2 ^ 64 := by unfold i64MaxInt at hi; omega
      have hbv : (Int64.ofInt (i : Int)).toUInt64 = UInt64.ofNat i := by
        apply UInt64.toBitVec_inj.mp
        rfl
      rw [hbv, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    have hand64 : ((Int64.ofInt (i : Int) &&& (7 : I64)).toUInt64).toNat =
        (Int64.ofInt (i : Int)).toUInt64.toNat &&& (7 : I64).toUInt64.toNat := by
      simp [Int64.toUInt64_and]
    rw [hand64, hiu, h7, Nat.and_two_pow_sub_one_eq_mod]
  rw [hand]
  unfold u8Shl
  have hge : ¬ ((UInt8.ofNat (i % 8)).toNat ≥ 8) := by
    rw [UInt8.toNat_ofNat']; omega
  simp only [hge, ↓reduceIte]

private theorem quantizeBits_loop_eq (v : OdinSlice OdinFloat64)
    (body : OdinFloat64 → I64 → OdinSlice U8 → Result (LoopStep (OdinSlice U8) OdinString))
    (hstep : ∀ (idx : Nat) (hi : idx < v.size) (buf : OdinSlice U8),
      buf.size = (v.size + 7) / 8 →
      body (v[idx]'hi) (Int64.ofInt (idx : Int)) buf =
        .ok (.cont (
          if v[idx]'hi > (0.0 : OdinFloat64) then
            if hb : idx / 8 < buf.size then
              buf.set (idx / 8) ((buf[idx / 8]'hb) ||| ((1 : U8) <<< UInt8.ofNat (idx % 8))) hb
            else buf
          else buf))) :
    ∀ rem idx (buf : OdinSlice U8),
      idx + rem = v.size → buf.size = (v.size + 7) / 8 →
      sliceLoopAux v idx buf body = .ok (.done (quantizeBitsLoop v idx buf rem)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx buf hsum _
    rw [sliceLoopAux]
    have hge : ¬ (idx < v.size) := by omega
    simp only [hge, ↓reduceDIte, quantizeBitsLoop]
  | succ k ih =>
    intro idx buf hsum hbufSz
    have hi : idx < v.size := by omega
    rw [sliceLoopAux]
    simp only [hi, ↓reduceDIte]
    rw [hstep idx hi buf hbufSz]
    simp only [bind]
    unfold quantizeBitsLoop
    simp only [hi, ↓reduceDIte]
    apply ih (idx + 1) _ (by omega)
    split
    · split
      · simp [hbufSz]
      · exact hbufSz
    · exact hbufSz

private theorem quantizeBitsLoop_bit_invariant (v : OdinSlice OdinFloat64) :
    ∀ rem idx (buf : OdinSlice U8),
      idx + rem = v.size → buf.size = (v.size + 7) / 8 →
      (∀ k (hk : k < buf.size) (b : Nat), b < 8 →
        ((((buf[k]'hk).toNat / 2 ^ b) % 2 = 1) ↔
        (8 * k + b < idx ∧ ∃ (h : 8 * k + b < v.size), v[8 * k + b]'h > (0.0 : OdinFloat64)))) →
      ∀ k (hk : k < (quantizeBitsLoop v idx buf rem).size) (b : Nat), b < 8 →
        (((((quantizeBitsLoop v idx buf rem)[k]'hk).toNat / 2 ^ b) % 2 = 1) ↔
        (8 * k + b < v.size ∧ ∃ (h : 8 * k + b < v.size), v[8 * k + b]'h > (0.0 : OdinFloat64))) := by
  intro rem
  induction rem with
  | zero =>
    intro idx buf hsum _ hinv k hk b hb
    unfold quantizeBitsLoop at hk ⊢
    have hidx : idx = v.size := by omega
    simpa [hidx] using hinv k hk b hb
  | succ m ih =>
    intro idx buf hsum hbufSz hinv
    have hi : idx < v.size := by omega
    have hbi : idx / 8 < buf.size := by omega
    unfold quantizeBitsLoop
    simp only [hi, ↓reduceDIte]
    by_cases hgt : v[idx]'hi > (0.0 : OdinFloat64)
    · simp only [hgt, ↓reduceIte, hbi, ↓reduceDIte]
      apply ih (idx + 1) _ (by omega) (by simp [hbufSz])
      intro k hk b hb
      have hk' : k < buf.size := by simpa using hk
      by_cases hkeq : k = idx / 8
      · subst hkeq
        rw [Array.getElem_set_self]
        have hmask_nat : ((1 : U8) <<< UInt8.ofNat (idx % 8)).toNat = 2 ^ (idx % 8) := by
          rw [UInt8.toNat_shiftLeft, UInt8.toNat_ofNat']
          have h1 : (1 : U8).toNat = 1 := by decide
          have hm8 : idx % 8 % 2 ^ 8 % 8 = idx % 8 := by omega
          rw [h1, hm8, Nat.one_shiftLeft]
          have hlt256 : 2 ^ (idx % 8) < 2 ^ 8 := by
            have : idx % 8 ≤ 7 := by omega
            have hpow : 2 ^ (idx % 8) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) this
            omega
          exact Nat.mod_eq_of_lt hlt256
        have hbit : (((buf[idx / 8]'hbi ||| ((1 : U8) <<< UInt8.ofNat (idx % 8))).toNat / 2 ^ b) % 2 = 1) ↔
            (((buf[idx / 8]'hbi).toNat / 2 ^ b) % 2 = 1 ∨ b = idx % 8) := by
          rw [UInt8.toNat_or, hmask_nat]
          have hdiv : ∀ x y : Nat, ((x ||| y) / 2 ^ b) % 2 = 1 ↔ ((x / 2 ^ b) % 2 = 1 ∨ (y / 2 ^ b) % 2 = 1) := by
            intro x y
            have ht : ((x ||| y).testBit b) = (x.testBit b || y.testBit b) := Nat.testBit_or x y b
            simp only [Nat.testBit_eq_decide_div_mod_eq] at ht
            cases hxb : (x / 2 ^ b) % 2 == 1 <;> cases hyb : (y / 2 ^ b) % 2 == 1 <;> simp_all
          rw [hdiv]
          have hpowBit : (2 ^ (idx % 8) / 2 ^ b) % 2 = 1 ↔ b = idx % 8 := by
            have ht : (2 ^ (idx % 8)).testBit b = decide (idx % 8 = b) := Nat.testBit_two_pow
            simp only [Nat.testBit_eq_decide_div_mod_eq] at ht
            by_cases hbeq : idx % 8 = b
            · subst hbeq; simp at ht; simp [ht]
            · have hne : b ≠ idx % 8 := fun h => hbeq h.symm
              simp [hbeq] at ht
              simp [ht, hne]
          rw [hpowBit]
        rw [hbit, hinv (idx / 8) hbi b hb]
        constructor
        · rintro (⟨hlt, hltv, hv⟩ | hbeq)
          · exact ⟨by omega, hltv, hv⟩
          · subst hbeq
            have heqIdx : 8 * (idx / 8) + idx % 8 = idx := by omega
            refine ⟨by omega, by omega, ?_⟩
            simpa [heqIdx] using hgt
        · rintro ⟨hlt, hltv, hv⟩
          by_cases hbeq : b = idx % 8
          · exact Or.inr hbeq
          · exact Or.inl ⟨by omega, hltv, hv⟩
      · rw [Array.getElem_set_ne hbi (by omega) (by omega)]
        rw [hinv k hk' b hb]
        constructor
        · rintro ⟨hlt, hltv, hv⟩; exact ⟨by omega, hltv, hv⟩
        · rintro ⟨hlt, hltv, hv⟩; exact ⟨by omega, hltv, hv⟩
    · simp only [hgt, ↓reduceIte]
      apply ih (idx + 1) buf (by omega) hbufSz
      intro k hk b hb
      rw [hinv k hk b hb]
      constructor
      · rintro ⟨hlt, hltv, hv⟩; exact ⟨by omega, hltv, hv⟩
      · rintro ⟨hlt, hltv, hv⟩
        by_cases heq : 8 * k + b = idx
        · exfalso; apply hgt; simpa [heq] using hv
        · exact ⟨by omega, hltv, hv⟩

/-- `#no_bounds_check` soundness & bit-exact specification of `embeddings.odin:quantize_bits_f64`:
1. Despite `#no_bounds_check` at line 371, every byte access `buf[i >> 3]` and shift
   `u8(1) << u8(i & 7)` is provably UB-free whenever `len(v) + 7 ≤ i64MaxInt`.
2. Returns `""` on empty input, else `(len(v) + 7) / 8` bytes matching `quantizeBitsSpec v`.
3. Bit `b` of output byte `k` is `1` iff `8 * k + b < len(v)` and `v[8 * k + b] > 0.0`
   (in particular, all trailing padding bits `8 * k + b ≥ len(v)` are `0`). -/
theorem quantize_bits_f64_exact_and_bounds_safe (v : OdinSlice OdinFloat64)
    (hsz : ((v.size + 7 : Nat) : Int) ≤ i64MaxInt) :
    quantize_bits_f64 v = .ok (quantizeBitsSpec v) ∧
    (quantizeBitsSpec v).size = (if v.size = 0 then 0 else (v.size + 7) / 8) ∧
    (∀ k (hk : k < (quantizeBitsSpec v).size) (b : Nat), b < 8 →
      (((((quantizeBitsSpec v)[k]'hk).toNat / 2 ^ b) % 2 = 1) ↔
      (8 * k + b < v.size ∧ ∃ (h : 8 * k + b < v.size), v[8 * k + b]'h > (0.0 : OdinFloat64)))) := by
  have hExact : quantize_bits_f64 v = .ok (quantizeBitsSpec v) := by
    unfold quantize_bits_f64 quantizeBitsSpec
    rw [sliceLen_ok v (by omega)]
    simp only [bind, pure]
    rw [int64_ofInt_eq_zero_iff v.size (by omega)]
    by_cases h0 : v.size = 0
    · simp [h0]
    · have h0b : (v.size == 0) = false := by
        cases h : v.size with
        | zero => exact absurd h h0
        | succ _ => rfl
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, h0]
      have h7i : (7 : I64) = Int64.ofInt ((7 : Nat) : Int) := by decide
      have h8i : (8 : I64) = Int64.ofInt ((8 : Nat) : Int) := by decide
      rw [h7i, int64_ofInt_add v.size 7 hsz, h8i,
        i64Div_nat_ok (v.size + 7) 8 (by omega) hsz (by unfold i64MaxInt; omega)]
      simp only [bind, pure]
      unfold odinMakeSlice
      have hdt := int64_toInt_ofInt_nat ((v.size + 7) / 8) (by omega)
      have hneg : ¬ (Int64.ofInt (((v.size + 7) / 8 : Nat) : Int) < (0 : I64)) := by
        rw [Int64.lt_iff_toInt_lt, hdt]
        have hz : (0 : I64).toInt = 0 := by decide
        omega
      have hdn : (Int64.ofInt (((v.size + 7) / 8 : Nat) : Int)).toInt.toNat = (v.size + 7) / 8 := by omega
      simp only [hneg, ↓reduceIte, hdn]
      unfold sliceLoop
      have hnot : ¬ ((v.size : Int) > i64MaxInt) := by omega
      simp only [hnot, ↓reduceIte]
      rw [quantizeBits_loop_eq v _ _ v.size 0 (Array.replicate ((v.size + 7) / 8) (0 : U8)) (by omega) (by simp)]
      · intro idx hi buf hbufSz
        have hb : idx / 8 < buf.size := by omega
        by_cases hgt : v[idx]'hi > (0.0 : OdinFloat64)
        · simp only [hgt, ↓reduceIte, hb, ↓reduceDIte]
          rw [← h7i, u8_shl_and7_nat idx (by omega), i64_shr_3_nat idx (by omega)]
          simp only [bind, pure]
          rw [sliceGet_ofInt_ok buf (idx / 8) hb (by omega)]
          simp only [bind, pure]
          have hset : sliceSet buf (Int64.ofInt ((idx / 8 : Nat) : Int))
              (buf[idx / 8]'hb ||| ((1 : U8) <<< UInt8.ofNat (idx % 8))) =
              .ok (buf.set (idx / 8) (buf[idx / 8]'hb ||| ((1 : U8) <<< UInt8.ofNat (idx % 8))) hb) := by
            unfold sliceSet
            rw [int64_toInt_ofInt_nat (idx / 8) (by omega)]
            have hneg2 : ¬ (((idx / 8 : Nat) : Int) < 0) := by omega
            simp only [hneg2, ↓reduceIte, Int.toNat_natCast, hb, ↓reduceDIte]
          rw [hset]
        · simp only [hgt, ↓reduceIte]
  refine ⟨hExact, ?_, ?_⟩
  · unfold quantizeBitsSpec
    by_cases h0 : v.size = 0
    · simp [h0]
    · simp [h0, quantizeBitsLoop_size]
  · intro k hk b hb
    unfold quantizeBitsSpec at hk ⊢
    by_cases h0 : v.size = 0
    · simp [h0] at hk
    · simp only [h0, ↓reduceIte] at hk ⊢
      apply quantizeBitsLoop_bit_invariant v v.size 0 (Array.replicate ((v.size + 7) / 8) (0 : U8))
        (by omega) (by simp) _ k hk b hb
      intro k0 hk0 b0 _
      simp [Array.getElem_replicate]

-- ---- is_finite, knn_worse, parse_metric, is_ident_char ----------------------

/-- Exact specifications & ordering properties for `is_finite` and `knn_worse`. -/
theorem is_finite_and_knn_worse_exact (v : OdinFloat64) (a b : Knn_Hit) (r1 r2 : I64) (d : OdinFloat64) :
    (is_finite v = .ok (isFiniteSpec v)) ∧
    (knn_worse a b = .ok (knnWorseSpec a b)) ∧
    ((¬ (a.dist > a.dist)) → knn_worse a a = .ok false) ∧
    ((¬ (d > d)) → (d == d) = true → knn_worse ⟨r1, d⟩ ⟨r2, d⟩ = .ok (decide (r1 > r2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold is_finite isFiniteSpec odinFloatIsNaN odinFloatIsInf
    have h0gt : ¬ ((0 : I64) > (0 : I64)) := by decide
    have h0lt : ¬ ((0 : I64) < (0 : I64)) := by decide
    simp [h0gt, h0lt, pure]
  · unfold knn_worse knnWorseSpec
    rfl
  · intro hna
    unfold knn_worse
    have hnr : ¬ (a.row > a.row) := by
      rw [gt_iff_lt, Int64.lt_iff_toInt_lt]; omega
    simp [hna, hnr, pure]
  · intro hnd hdeq
    unfold knn_worse
    simp [hnd, hdeq, pure]

private theorem equalFold_ascii_ok (u v : OdinString) (hu : isAsciiStr u) (hv : isAsciiStr v) :
    odinStringEqualFold u v = .ok (equalFoldBool u v) := by
  unfold odinStringEqualFold equalFoldBool isAsciiStr at *
  simp only [hu, hv, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hsz : u.size = v.size <;> simp [hsz]

private theorem isAscii_of_list (bs : List U8) (h : bs.any (fun b => decide (b ≥ (128 : U8))) = false) :
    isAsciiStr (strOfBytes bs) := by
  unfold isAsciiStr strOfBytes
  simpa [Array.any_toList] using h

/-- Exact ASCII case-insensitive classification for `parse_metric` and exact
`[A-Za-z0-9_]` predicate for `is_ident_char`. -/
theorem parse_metric_and_is_ident_char_exact (s : OdinString) (hs : isAsciiStr s) (b : U8) :
    (parse_metric s = .ok (parseMetricSpec s)) ∧
    (parse_metric (strOfBytes [67, 79, 83, 73, 78, 69]) = .ok (.COSINE, true)) ∧
    (parse_metric mCos = .ok (.COSINE, true)) ∧
    (parse_metric (strOfBytes [76, 50]) = .ok (.L2, true)) ∧
    (parse_metric mEuclidean = .ok (.L2, true)) ∧
    (parse_metric mIp = .ok (.IP, true)) ∧
    (parse_metric mInnerProduct = .ok (.IP, true)) ∧
    (parse_metric mDot = .ok (.IP, true)) ∧
    (parse_metric mL1 = .ok (.L1, true)) ∧
    (parse_metric mManhattan = .ok (.L1, true)) ∧
    (parse_metric (strOfBytes [108, 51]) = .ok (.COSINE, false)) ∧
    (is_ident_char b = .ok (isIdentCharSpec b)) := by
  have hPM : ∀ t : OdinString, isAsciiStr t → parse_metric t = .ok (parseMetricSpec t) := by
    intro t ht
    unfold parse_metric parseMetricSpec
    have h1 := equalFold_ascii_ok t mCosine ht (isAscii_of_list _ (by decide))
    have h2 := equalFold_ascii_ok t mCos ht (isAscii_of_list _ (by decide))
    have h3 := equalFold_ascii_ok t mL2 ht (isAscii_of_list _ (by decide))
    have h4 := equalFold_ascii_ok t mEuclidean ht (isAscii_of_list _ (by decide))
    have h5 := equalFold_ascii_ok t mIp ht (isAscii_of_list _ (by decide))
    have h6 := equalFold_ascii_ok t mInnerProduct ht (isAscii_of_list _ (by decide))
    have h7 := equalFold_ascii_ok t mDot ht (isAscii_of_list _ (by decide))
    have h8 := equalFold_ascii_ok t mL1 ht (isAscii_of_list _ (by decide))
    have h9 := equalFold_ascii_ok t mManhattan ht (isAscii_of_list _ (by decide))
    unfold mCosine mCos mL2 mEuclidean mIp mInnerProduct mDot mL1 mManhattan strOfBytes at *
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    cases equalFoldBool t #[(99 : U8), 111, 115, 105, 110, 101] <;>
    cases equalFoldBool t #[(99 : U8), 111, 115] <;>
    cases equalFoldBool t #[(108 : U8), 50] <;>
    cases equalFoldBool t #[(101 : U8), 117, 99, 108, 105, 100, 101, 97, 110] <;>
    cases equalFoldBool t #[(105 : U8), 112] <;>
    cases equalFoldBool t #[(105 : U8), 110, 110, 101, 114, 95, 112, 114, 111, 100, 117, 99, 116] <;>
    cases equalFoldBool t #[(100 : U8), 111, 116] <;>
    cases equalFoldBool t #[(108 : U8), 49] <;>
    cases equalFoldBool t #[(109 : U8), 97, 110, 104, 97, 116, 116, 97, 110] <;>
    rfl
  refine ⟨hPM s hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPM _ (isAscii_of_list _ (by decide))]; decide
  · rw [hPM mCos (by unfold mCos; exact isAscii_of_list _ (by decide))]; decide
  · rw [hPM _ (isAscii_of_list _ (by decide))]; decide
  · rw [hPM mEuclidean (by unfold mEuclidean; exact isAscii_of_list _ (by decide))]; decide
  · rw [hPM mIp (by unfold mIp; exact isAscii_of_list _ (by decide))]; decide
  · rw [hPM mInnerProduct (by unfold mInnerProduct; exact isAscii_of_list _ (by decide))]; decide
  · rw [hPM mDot (by unfold mDot; exact isAscii_of_list _ (by decide))]; decide
  · rw [hPM mL1 (by unfold mL1; exact isAscii_of_list _ (by decide))]; decide
  · rw [hPM mManhattan (by unfold mManhattan; exact isAscii_of_list _ (by decide))]; decide
  · rw [hPM _ (isAscii_of_list _ (by decide))]; decide
  · unfold is_ident_char isIdentCharSpec; rfl

-- ---- skip_sql_quoted progress and bounds safety -----------------------------

private theorem skipSqlQuoted_while_progress (sql : OdinString) (quote : U8)
    (cond : I64 × U8 → Result Bool)
    (body : I64 × U8 → Result (LoopStep (I64 × U8) I64))
    (hsz : ((sql.size + 1 : Nat) : Int) ≤ i64MaxInt)
    (hcond : ∀ i, i ≤ sql.size → cond (Int64.ofInt (i : Int), quote) = .ok (decide (i < sql.size)))
    (hbody : ∀ i (hi : i < sql.size),
      body (Int64.ofInt (i : Int), quote) =
        if (sql[i]'hi == quote) then
          if h2 : i + 1 < sql.size then
            if (sql[i + 1]'h2 == quote) then .ok (.cont (Int64.ofInt ((i + 2 : Nat) : Int), quote))
            else .ok (.ret (Int64.ofInt ((i + 1 : Nat) : Int)))
          else .ok (.ret (Int64.ofInt ((i + 1 : Nat) : Int)))
        else .ok (.cont (Int64.ofInt ((i + 1 : Nat) : Int), quote))) :
    ∀ fuel i, sql.size - i < fuel → i ≤ sql.size →
      ∃ out : LoopOut (I64 × U8) I64,
        whileLoop fuel cond body (Int64.ofInt (i : Int), quote) = .ok out ∧
        (match out with
         | .ret r => (i : Int) < r.toInt ∧ r.toInt ≤ (sql.size : Int)
         | .done _ => True) := by
  intro fuel
  induction fuel with
  | zero => intro i hlt _; omega
  | succ f ih =>
    intro i hlt hle
    unfold whileLoop
    rw [hcond i hle]
    simp only [bind, pure]
    by_cases hi : i < sql.size
    · simp only [hi, decide_true, ↓reduceIte]
      rw [hbody i hi]
      by_cases hq : (sql[i]'hi == quote) = true
      · simp only [hq, ↓reduceIte]
        by_cases hi1 : i + 1 < sql.size
        · simp only [hi1, ↓reduceDIte]
          by_cases hq2 : (sql[i + 1]'hi1 == quote) = true
          · simp only [hq2, ↓reduceIte, bind, pure]
            rcases ih (i + 2) (by omega) (by omega) with ⟨out, hout, hprop⟩
            refine ⟨out, hout, ?_⟩
            cases out with
            | done _ => trivial
            | ret r => exact ⟨by omega, hprop.2⟩
          · simp only [hq2, Bool.false_eq_true, ↓reduceIte, bind]
            refine ⟨.ret (Int64.ofInt ((i + 1 : Nat) : Int)), rfl, ?_⟩
            dsimp only
            rw [int64_toInt_ofInt_nat (i + 1) (by omega)]
            omega
        · simp only [hi1, ↓reduceDIte, bind]
          refine ⟨.ret (Int64.ofInt ((i + 1 : Nat) : Int)), rfl, ?_⟩
          dsimp only
          rw [int64_toInt_ofInt_nat (i + 1) (by omega)]
          omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, bind]
        rcases ih (i + 1) (by omega) (by omega) with ⟨out, hout, hprop⟩
        refine ⟨out, hout, ?_⟩
        cases out with
        | done _ => trivial
        | ret r => exact ⟨by omega, hprop.2⟩
    · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨.done (Int64.ofInt (i : Int), quote), rfl, trivial⟩

private theorem skipSqlQuoted_while_progress_post (sql : OdinString) (quote : U8)
    (cond : I64 × U8 → Result Bool)
    (body : I64 × U8 → Result (LoopStep (I64 × U8) I64))
    (hsz : ((sql.size + 1 : Nat) : Int) ≤ i64MaxInt)
    (fuel pos : Nat) (hpos : pos < sql.size) (hfuel : sql.size - pos ≤ fuel)
    (hcond : ∀ i, i ≤ sql.size → cond (Int64.ofInt (i : Int), quote) = .ok (decide (i < sql.size)))
    (hbody : ∀ i (hi : i < sql.size),
      body (Int64.ofInt (i : Int), quote) =
        if (sql[i]'hi == quote) then
          if h2 : i + 1 < sql.size then
            if (sql[i + 1]'h2 == quote) then .ok (.cont (Int64.ofInt ((i + 2 : Nat) : Int), quote))
            else .ok (.ret (Int64.ofInt ((i + 1 : Nat) : Int)))
          else .ok (.ret (Int64.ofInt ((i + 1 : Nat) : Int)))
        else .ok (.cont (Int64.ofInt ((i + 1 : Nat) : Int), quote))) :
    ∃ r : I64,
      (do
        match ← whileLoop fuel cond body (Int64.ofInt ((pos + 1 : Nat) : Int), quote) with
        | .ret __lret_30 => return __lret_30
        | .done __ldone_31 =>
          let _ := __ldone_31
          return (← sliceLen sql)) = .ok r ∧
      (pos : Int) < r.toInt ∧ r.toInt ≤ (sql.size : Int) := by
  rcases skipSqlQuoted_while_progress sql quote cond body hsz hcond hbody fuel (pos + 1) (by omega) (by omega)
    with ⟨out, hout, hprop⟩
  rw [hout]
  cases out with
  | ret r =>
    refine ⟨r, rfl, by omega, hprop.2⟩
  | done _ =>
    simp only [bind, pure]
    rw [sliceLen_ok sql (by omega)]
    refine ⟨Int64.ofInt (sql.size : Int), rfl, ?_, ?_⟩
    · rw [int64_toInt_ofInt_nat sql.size (by omega)]; omega
    · rw [int64_toInt_ofInt_nat sql.size (by omega)]; omega

/-- Strict progress & bounds safety for `embeddings.odin:skip_sql_quoted`:
for any valid starting quote index `0 ≤ pos < sql.size` with sufficient fuel
(`sql.size - pos ≤ fuel`), `skip_sql_quoted` is UB-free and strictly advances
into `(pos, sql.size]`. Out-of-bounds `pos < 0` or `pos ≥ sql.size` yields UB. -/
theorem skip_sql_quoted_progress_and_bounds (fuel : Nat) (sql : OdinString) (pos : Nat)
    (hsz : ((sql.size + 1 : Nat) : Int) ≤ i64MaxInt) :
    (pos < sql.size → sql.size - pos ≤ fuel →
      ∃ r : I64, skip_sql_quoted fuel sql (Int64.ofInt (pos : Int)) = .ok r ∧
        (pos : Int) < r.toInt ∧ r.toInt ≤ (sql.size : Int)) ∧
    (skip_sql_quoted fuel sql (-1 : I64) = .ub "slice index negative") := by
  refine ⟨?_, ?_⟩
  · intro hpos hfuel
    unfold skip_sql_quoted
    rw [sliceGet_ofInt_ok sql pos hpos (by omega)]
    simp only [bind, pure]
    have h1i : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := by decide
    have hadd1 : Int64.ofInt (pos : Int) + (1 : I64) = Int64.ofInt ((pos + 1 : Nat) : Int) := by
      rw [h1i]; exact int64_ofInt_add pos 1 (by omega)
    rw [hadd1]
    apply skipSqlQuoted_while_progress_post sql (sql[pos]'hpos) _ _ hsz fuel pos hpos hfuel
    · intro i hle
      dsimp only
      rw [sliceLen_ok sql (by omega)]
      simp only [bind, pure]
      apply congrArg Result.ok
      have hcmp : (Int64.ofInt (i : Int) < Int64.ofInt (sql.size : Int)) ↔ i < sql.size := by
        rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat i (by omega), int64_toInt_ofInt_nat sql.size (by omega)]
        omega
      by_cases hi : i < sql.size
      · simp [hi, hcmp.mpr hi]
      · have hin : ¬ (Int64.ofInt (i : Int) < Int64.ofInt (sql.size : Int)) := fun h => hi (hcmp.mp h)
        simp [hi, hin]
    · intro i hi
      dsimp only
      rw [sliceGet_ofInt_ok sql i hi (by omega)]
      simp only [bind, pure]
      have hadd1' : Int64.ofInt (i : Int) + (1 : I64) = Int64.ofInt ((i + 1 : Nat) : Int) := by
        rw [h1i]; exact int64_ofInt_add i 1 (by omega)
      rw [hadd1']
      by_cases hq : (sql[i]'hi == sql[pos]'hpos) = true
      · simp only [hq, ↓reduceIte]
        rw [sliceLen_ok sql (by omega)]
        simp only [bind, pure]
        have hcmp1 : (Int64.ofInt ((i + 1 : Nat) : Int) < Int64.ofInt (sql.size : Int)) ↔ i + 1 < sql.size := by
          rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat (i + 1) (by omega), int64_toInt_ofInt_nat sql.size (by omega)]
          omega
        by_cases hi1 : i + 1 < sql.size
        · have hi1c : Int64.ofInt ((i + 1 : Nat) : Int) < Int64.ofInt (sql.size : Int) := hcmp1.mpr hi1
          simp only [hi1, hi1c, ↓reduceIte, ↓reduceDIte]
          rw [sliceGet_ofInt_ok sql (i + 1) hi1 (by omega)]
          simp only [bind, pure]
          by_cases hq2 : (sql[i + 1]'hi1 == sql[pos]'hpos) = true
          · simp only [hq2, ↓reduceIte]
            have hadd2 : Int64.ofInt ((i + 1 : Nat) : Int) + (1 : I64) = Int64.ofInt ((i + 2 : Nat) : Int) := by
              rw [h1i]; exact int64_ofInt_add (i + 1) 1 (by omega)
            rw [hadd2]
          · simp [hq2]
        · have hi1n : ¬ (Int64.ofInt ((i + 1 : Nat) : Int) < Int64.ofInt (sql.size : Int)) := fun h => hi1 (hcmp1.mp h)
          simp only [hi1, hi1n, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
      · simp [hq]
  · unfold skip_sql_quoted sliceGet
    simp [bind]

end TinyQueryVerified.Stage28EmbeddingsProof
