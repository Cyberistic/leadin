import TinyQueryVerified.Stage19ZstdCaptured
import TinyQueryVerified.Stage19ZstdSpec
import LeadinTheory

namespace TinyQueryVerified.Stage19ZstdProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage19ZstdCaptured
open TinyQueryVerified.Stage19ZstdSpec

-- ============================================================
-- Private arithmetic & bit-level helpers
-- ============================================================

private theorem i64_ofInt_toInt_of_bounds {x : Int} (h0 : 0 ≤ x) (h1 : x ≤ i64MaxInt) :
    (Int64.ofInt x).toInt = x := by
  apply int64_toInt_ofInt_of_range
  · omega
  · unfold i64MaxInt at h1; omega

private theorem i64_add_toInt {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hmod : (Int64.ofInt (a.toInt + b.toInt)).toInt = a.toInt + b.toInt :=
    int64_toInt_ofInt_of_range hlo hhi
  have hadd : a + b = Int64.ofInt (a.toInt + b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_add]
    simpa [Int64.toInt_ofInt] using hmod.symm
  rw [hadd]; exact hmod

private theorem i64_sub_toInt {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  have hmod : (Int64.ofInt (a.toInt - b.toInt)).toInt = a.toInt - b.toInt :=
    int64_toInt_ofInt_of_range hlo hhi
  have hsub : a - b = Int64.ofInt (a.toInt - b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_sub]
    simpa [Int64.toInt_ofInt] using hmod.symm
  rw [hsub]; exact hmod

private theorem i64_mul_toInt {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt * b.toInt) (hhi : a.toInt * b.toInt < 2 ^ 63) :
    (a * b).toInt = a.toInt * b.toInt := by
  have hmod : (Int64.ofInt (a.toInt * b.toInt)).toInt = a.toInt * b.toInt :=
    int64_toInt_ofInt_of_range hlo hhi
  have hmul : a * b = Int64.ofInt (a.toInt * b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_mul]
    simpa [Int64.toInt_ofInt] using hmod.symm
  rw [hmul]; exact hmod

private theorem i64ToU64_toNat_of_nonneg {x : I64} (hx0 : 0 ≤ x.toInt) :
    (i64ToU64 x).toNat = x.toInt.toNat := by
  have hbv : x.toUInt64.toBitVec = x.toBitVec := rfl
  have h1 : x.toUInt64.toNat = x.toBitVec.toNat := by rw [← UInt64.toNat_toBitVec, hbv]
  have h2 : x.toInt = x.toBitVec.toInt := rfl
  show x.toUInt64.toNat = x.toInt.toNat
  rw [h1, h2, BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * x.toBitVec.toNat < 2 ^ 64 := by
    by_cases h : 2 * x.toBitVec.toNat < 2 ^ 64
    · exact h
    · exfalso
      have hge : x.toBitVec.toInt < 0 := by
        rw [BitVec.toInt_eq_toNat_cond]; simp only [h, ↓reduceIte]
        have := x.toBitVec.isLt; omega
      rw [← h2] at hge; omega
  simp [hlt]

private theorem u32ToI64_toInt (x : U32) : (u32ToI64 x).toInt = ↑x.toNat := by
  have hx : x.toNat < 2 ^ 32 := x.toFin.isLt
  have hnat : (u32ToI64 x).toBitVec.toNat = x.toNat := by
    show x.toNat % 2 ^ 64 = x.toNat
    exact Nat.mod_eq_of_lt (by omega)
  change (u32ToI64 x).toBitVec.toInt = ↑x.toNat
  rw [BitVec.toInt_eq_toNat_cond, hnat]
  simp only [show 2 * x.toNat < 2 ^ 64 by omega, ↓reduceIte]

private theorem u8ToU64_toNat (x : U8) : (u8ToU64 x).toNat = x.toNat :=
  UInt8.toNat_toUInt64 x

private theorem u64ToU32_toNat (x : U64) : (u64ToU32 x).toNat = x.toNat % 2 ^ 32 := rfl

private theorem u8ToI64_toInt (x : U8) : (u8ToI64 x).toInt = ↑x.toNat := by
  have hx : x.toNat < 256 := x.toFin.isLt
  have hnat : (u8ToI64 x).toBitVec.toNat = x.toNat := by
    show x.toNat % 2 ^ 64 = x.toNat
    exact Nat.mod_eq_of_lt (by omega)
  change (u8ToI64 x).toBitVec.toInt = ↑x.toNat
  rw [BitVec.toInt_eq_toNat_cond, hnat]
  simp only [show 2 * x.toNat < 2 ^ 64 by omega, ↓reduceIte]

private theorem i64_shr3_toInt (a : I64) : (a >>> (3 : I64)).toInt = a.toInt / 8 := by
  have h2 : (a >>> (3 : I64)).toInt =
      (a.toBitVec.sshiftRight' ((3 : I64).toBitVec.smod 64)).toInt := rfl
  rw [h2, BitVec.toInt_sshiftRight']
  have h3 : (((3 : I64).toBitVec.smod 64).toNat) = 3 := by decide
  rw [h3, Int.shiftRight_eq_div_pow]
  have h8 : (((2 ^ 3 : Nat) : Int)) = (8 : Int) := by decide
  rw [h8]; rfl

private theorem i64_shl3_toInt {a : I64} (ha0 : 0 ≤ a.toInt) (ha1 : a.toInt * 8 < 2 ^ 63) :
    (a <<< (3 : I64)).toInt = a.toInt * 8 := by
  have hbv : (a <<< (3 : I64)).toBitVec = a.toBitVec <<< (3 : Nat) := by
    change a.toBitVec.shiftLeft ((3 : I64).toBitVec.toNat % 64) = a.toBitVec <<< 3
    have h3 : (3 : I64).toBitVec.toNat % 64 = 3 := by decide
    rw [h3]; rfl
  have ha_nat : a.toBitVec.toNat = a.toInt.toNat := by
    have h1 : a.toUInt64.toNat = a.toBitVec.toNat := by rw [← UInt64.toNat_toBitVec]; rfl
    rw [← h1]; exact i64ToU64_toNat_of_nonneg ha0
  have hnat : (a <<< (3 : I64)).toBitVec.toNat = a.toInt.toNat * 8 := by
    rw [hbv, BitVec.toNat_shiftLeft, ha_nat, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt : 2 * (a <<< (3 : I64)).toBitVec.toNat < 2 ^ 64 := by omega
  change (a <<< (3 : I64)).toBitVec.toInt = a.toInt * 8
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [hlt, ↓reduceIte, hnat]
  omega

private theorem i64_and7_toInt {a : I64} (ha : 0 ≤ a.toInt) :
    (a &&& (7 : I64)).toInt = a.toInt % 8 := by
  have ha_nat : a.toBitVec.toNat = a.toInt.toNat := by
    have h1 : a.toUInt64.toNat = a.toBitVec.toNat := by rw [← UInt64.toNat_toBitVec]; rfl
    rw [← h1]; exact i64ToU64_toNat_of_nonneg ha
  have hnat : (a &&& (7 : I64)).toBitVec.toNat = a.toInt.toNat % 8 := by
    rw [Int64.toBitVec_and, BitVec.toNat_and]
    have h7 : ((7 : I64).toBitVec).toNat = 7 := by decide
    rw [h7, ha_nat]
    exact Nat.and_two_pow_sub_one_eq_mod a.toInt.toNat 3
  have hlt : 2 * (a &&& (7 : I64)).toBitVec.toNat < 2 ^ 64 := by omega
  change (a &&& (7 : I64)).toBitVec.toInt = a.toInt % 8
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [hlt, ↓reduceIte, hnat]
  omega

private theorem i64Shr_3 (a : I64) : i64Shr a (3 : I64) = .ok (a >>> (3 : I64)) := by
  unfold i64Shr
  have h1 : (3 : I64).toInt = 3 := rfl
  have h2 : Int64.ofInt (3 : I64).toInt = (3 : I64) := rfl
  simp [h1, h2]

private theorem i64Shl_3 (a : I64) : i64Shl a (3 : I64) = .ok (a <<< (3 : I64)) := by
  unfold i64Shl
  have h1 : (3 : I64).toInt = 3 := rfl
  have h2 : Int64.ofInt (3 : I64).toInt = (3 : I64) := rfl
  simp [h1, h2]

private theorem u64Shl_of_lt {x s : U64} (hs : s.toNat < 64) :
    u64Shl x s = .ok (x <<< s) := by
  unfold u64Shl
  have hcond : ¬ (s.toNat ≥ 64) := by omega
  simp [hcond]

private theorem u64Shr_of_lt {x s : U64} (hs : s.toNat < 64) :
    u64Shr x s = .ok (x >>> s) := by
  unfold u64Shr
  have hcond : ¬ (s.toNat ≥ 64) := by omega
  simp [hcond]

private theorem u64_shl_toNat {x s : U64} (hs : s.toNat < 64) :
    (x <<< s).toNat = (x.toNat <<< s.toNat) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hs]

private theorem u64_shr_toNat {x s : U64} (hs : s.toNat < 64) :
    (x >>> s).toNat = x.toNat >>> s.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs]

private theorem testBit_u64_shl {x s : U64} (hs : s.toNat < 64) {j : Nat} (hj : j < 64) :
    Nat.testBit (x <<< s).toNat j = (decide (s.toNat ≤ j) && Nat.testBit x.toNat (j - s.toNat)) := by
  rw [u64_shl_toNat hs, Nat.testBit_mod_two_pow, show decide (j < 64) = true by simp [hj],
      Bool.true_and, Nat.testBit_shiftLeft]

private theorem testBit_u64_shr {x s : U64} (hs : s.toNat < 64) (j : Nat) :
    Nat.testBit (x >>> s).toNat j = Nat.testBit x.toNat (s.toNat + j) := by
  rw [u64_shr_toNat hs, Nat.testBit_shiftRight]

-- ============================================================
-- Group A: natClzAux, highest_bit_u32, zstd_u16le, load_u64_le
-- ============================================================

private theorem natClzAux_spec (val : Nat) :
    ∀ k acc,
      val < 2 ^ k →
      (val = 0 → natClzAux val k acc = acc + k) ∧
      (val ≠ 0 →
        let r := natClzAux val k acc
        acc ≤ r ∧ r < acc + k ∧
        2 ^ (acc + k - 1 - r) ≤ val ∧ val < 2 ^ (acc + k - r))
  | 0, acc, hlt => by
    constructor
    · intro _; simp [natClzAux]
    · intro hne; omega
  | k + 1, acc, hlt => by
    constructor
    · intro h0
      subst h0
      simp only [natClzAux, Nat.zero_shiftRight, Nat.zero_mod, beq_iff_eq,
                 show (0 : Nat) ≠ 1 by omega, ↓reduceIte]
      have ih := (natClzAux_spec 0 k (acc + 1) (Nat.pow_pos (by omega))).1 rfl
      omega
    · intro hne
      unfold natClzAux
      by_cases hbit : (val >>> k) % 2 = 1
      · simp only [hbit, beq_self_eq_true, ↓reduceIte]
        have hlt2 : val / 2 ^ k < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
          rw [Nat.pow_succ, Nat.mul_comm] at hlt; exact hlt
        have hbit' : (val / 2 ^ k) % 2 = 1 := by
          simpa [Nat.shiftRight_eq_div_pow] using hbit
        have hdiv : val / 2 ^ k = 1 := by
          generalize hq : val / 2 ^ k = q at hlt2 hbit'
          omega
        have hge : 2 ^ k ≤ val := by
          have := Nat.div_mul_le_self val (2 ^ k)
          rw [hdiv] at this; omega
        refine ⟨Nat.le_refl _, by omega, ?_, ?_⟩
        · have : acc + (k + 1) - 1 - acc = k := by omega
          rw [this]; exact hge
        · have : acc + (k + 1) - acc = k + 1 := by omega
          rw [this]; exact hlt
      · simp only [beq_iff_eq, hbit, ↓reduceIte]
        have hlt2 : val / 2 ^ k < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
          rw [Nat.pow_succ, Nat.mul_comm] at hlt; exact hlt
        have hbit' : (val / 2 ^ k) % 2 ≠ 1 := by
          simpa [Nat.shiftRight_eq_div_pow] using hbit
        have hdiv0 : val / 2 ^ k = 0 := by
          generalize hq : val / 2 ^ k = q at hlt2 hbit'
          omega
        have hlt_k : val < 2 ^ k := by
          by_cases hlt' : val < 2 ^ k
          · exact hlt'
          · exfalso
            have h1 : 1 ≤ val / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by omega)
            omega
        have ih := (natClzAux_spec val k (acc + 1) hlt_k).2 hne
        have hle_ih : acc + 1 ≤ natClzAux val k (acc + 1) := ih.1
        have hlt_ih : natClzAux val k (acc + 1) < acc + 1 + k := ih.2.1
        have heq1 : acc + 1 + k - 1 - natClzAux val k (acc + 1) =
                    acc + (k + 1) - 1 - natClzAux val k (acc + 1) := by omega
        have heq2 : acc + 1 + k - natClzAux val k (acc + 1) =
                    acc + (k + 1) - natClzAux val k (acc + 1) := by omega
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [← heq1]; exact ih.2.2.1
        · rw [← heq2]; exact ih.2.2.2

/-- For every nonzero `v : U32`, `highest_bit_u32 v` succeeds with `r = floor(log2(v)) ∈ [0, 31]`. -/
theorem highest_bit_u32_spec (v : U32) (hv : v ≠ (0 : U32)) :
    ∃ r : I64,
      highest_bit_u32 v = .ok r ∧
      0 ≤ r.toInt ∧ r.toInt ≤ 31 ∧
      2 ^ r.toInt.toNat ≤ v.toNat ∧
      v.toNat < 2 ^ (r.toInt.toNat + 1) := by
  have hvne : v.toNat ≠ 0 := by
    intro h; apply hv; exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h))
  have hvlt : v.toNat < 2 ^ 32 := v.toFin.isLt
  have hclz := (natClzAux_spec v.toNat 32 0 hvlt).2 hvne
  have hclz_lt : natClzAux v.toNat 32 0 < 32 := by omega
  have hu32clz : (u32Clz v).toNat = natClzAux v.toNat 32 0 := by
    unfold u32Clz; exact Nat.mod_eq_of_lt (by omega)
  have hu32log : (u32Log2 v).toNat = 31 - natClzAux v.toNat 32 0 := by
    unfold u32Log2
    have hle : u32Clz v ≤ (31 : U32) := by
      rw [UInt32.le_iff_toNat_le, hu32clz]
      have h31 : (31 : U32).toNat = 31 := rfl
      omega
    rw [UInt32.toNat_sub_of_le _ _ hle, hu32clz]; rfl
  refine ⟨u32ToI64 (u32Log2 v), rfl, ?_, ?_, ?_, ?_⟩
  · rw [u32ToI64_toInt]; omega
  · rw [u32ToI64_toInt, hu32log]; omega
  · rw [u32ToI64_toInt, Int.toNat_natCast, hu32log]
    have h1 : 0 + 32 - 1 - natClzAux v.toNat 32 0 = 31 - natClzAux v.toNat 32 0 := by omega
    rw [← h1]; exact hclz.2.2.1
  · rw [u32ToI64_toInt, Int.toNat_natCast, hu32log]
    have h2 : 0 + 32 - natClzAux v.toNat 32 0 = 31 - natClzAux v.toNat 32 0 + 1 := by omega
    rw [← h2]; exact hclz.2.2.2

/-- Exact wrapping behavior of Odin's `bits.log2(u32(0))`: returns `4294967295` (`0xFFFFFFFF`). -/
theorem highest_bit_u32_zero_wraps :
    highest_bit_u32 (0 : U32) = .ok (4294967295 : I64) := by
  decide

/-- `zstd_u16le` decodes exact little-endian `u16` with zero UB whenever `0 ≤ pos ∧ pos + 2 ≤ len(b)`. -/
theorem zstd_u16le_exact (b : OdinSlice U8) (pos : I64)
    (hsize : (b.size : Int) ≤ i64MaxInt)
    (hpos0 : 0 ≤ pos.toInt) (hpos2 : pos.toInt + 2 ≤ (b.size : Int)) :
    zstd_u16le b pos = .ok (u16leSpec b pos.toInt.toNat) := by
  unfold zstd_u16le sliceLen sliceSub sliceLoadU16LE u16leSpec byteOrZero
  have hlen_ok : ¬ ((b.size : Int) > i64MaxInt) := by omega
  have hlen_toInt : (Int64.ofInt (b.size : Int)).toInt = (b.size : Int) :=
    i64_ofInt_toInt_of_bounds (by omega) hsize
  simp only [hlen_ok, ↓reduceIte, result_bind_ok]
  have hc1 : ¬ (pos.toInt < 0) := by omega
  have hc2 : ¬ (pos.toInt > (Int64.ofInt (b.size : Int)).toInt) := by omega
  have hc3 : ¬ ((Int64.ofInt (b.size : Int)).toInt.toNat > b.size) := by omega
  simp only [hc1, hc2, hc3, ↓reduceIte, result_bind_ok, result_pure_eq]
  have hsub_size : (b.extract pos.toInt.toNat (Int64.ofInt (b.size : Int)).toInt.toNat).size =
      b.size - pos.toInt.toNat := by
    rw [Array.size_extract, hlen_toInt, Int.toNat_natCast, Nat.min_eq_left (Nat.le_refl _)]
  have h0_toInt : (0 : I64).toInt = 0 := rfl
  have hge2 : (0 : I64).toInt.toNat + 2 ≤
      (b.extract pos.toInt.toNat (Int64.ofInt (b.size : Int)).toInt.toNat).size := by
    rw [hsub_size, h0_toInt]; omega
  have h0_nn : ¬ ((0 : I64).toInt < 0) := by omega
  simp only [h0_nn, ↓reduceIte, hge2, ↓reduceDIte]
  have hp0 : pos.toInt.toNat < b.size := by omega
  have hp1 : pos.toInt.toNat + 1 < b.size := by omega
  have hb0 : (b.extract pos.toInt.toNat (Int64.ofInt (b.size : Int)).toInt.toNat)[(0 : I64).toInt.toNat]'(by omega) =
      b[pos.toInt.toNat]'hp0 := by
    simp [Array.getElem_extract, show (0 : I64).toInt.toNat = 0 by decide]
  have hb1 : (b.extract pos.toInt.toNat (Int64.ofInt (b.size : Int)).toInt.toNat)[(0 : I64).toInt.toNat + 1]'(by omega) =
      b[pos.toInt.toNat + 1]'hp1 := by
    simp [Array.getElem_extract, show (0 : I64).toInt.toNat = 0 by decide]
  simp only [hp0, hp1, ↓reduceDIte, hb0, hb1]

/-- `load_u64_le` decodes exact little-endian `u64` with zero UB whenever `0 ≤ off ∧ off + 8 ≤ len(data)`. -/
theorem load_u64_le_exact (data : OdinSlice U8) (off : I64)
    (hoff0 : 0 ≤ off.toInt) (hoff8 : off.toInt + 8 ≤ (data.size : Int)) :
    load_u64_le data off = .ok (u64leSpec data off.toInt.toNat) := by
  unfold load_u64_le sliceLoadU64LE u64leSpec byteOrZero
  have hnn : ¬ (off.toInt < 0) := by omega
  have hge8 : off.toInt.toNat + 8 ≤ data.size := by omega
  simp only [hnn, ↓reduceIte, hge8, ↓reduceDIte, result_bind_ok, result_pure_eq]
  have h0 : off.toInt.toNat < data.size := by omega
  have h1 : off.toInt.toNat + 1 < data.size := by omega
  have h2 : off.toInt.toNat + 2 < data.size := by omega
  have h3 : off.toInt.toNat + 3 < data.size := by omega
  have h4 : off.toInt.toNat + 4 < data.size := by omega
  have h5 : off.toInt.toNat + 5 < data.size := by omega
  have h6 : off.toInt.toNat + 6 < data.size := by omega
  have h7 : off.toInt.toNat + 7 < data.size := by omega
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceDIte]

-- ============================================================
-- Group B: Forward bit-reader (`fwd_peek`)
-- ============================================================

/-- `fwd_peek` with `n = 0` immediately returns `(0, f)` without dereferencing `f`. -/
theorem fwd_peek_zero (fuel : Nat) (f : Option Fwd_Bits) :
    fwd_peek fuel f (0 : I64) = .ok ((0 : U32), f) := by
  unfold fwd_peek
  simp [result_pure_eq]

private theorem testBit_add_mul256 (lo hi : Nat) (hlo : lo < 256) (j : Nat) :
    Nat.testBit (lo + hi * 256) j = if j < 8 then Nat.testBit lo j else Nat.testBit hi (j - 8) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hj : j < 8
  · simp only [hj, ↓reduceIte]
    have hpow : 256 = 2 ^ j * 2 ^ (8 - j) := by
      have h8 : 2 ^ 8 = 256 := rfl
      rw [← h8, ← Nat.pow_add, show j + (8 - j) = 8 by omega]
    have h2 : 2 ∣ 2 ^ (8 - j) := by
      obtain ⟨k, hk⟩ : ∃ k, 8 - j = k + 1 := ⟨8 - j - 1, by omega⟩
      rw [hk, Nat.pow_succ]; exact ⟨2 ^ k, by omega⟩
    rcases h2 with ⟨m, hm⟩
    have hrew : lo + hi * 256 = lo + 2 ^ j * (2 * (hi * m)) := by
      rw [hpow, hm, ← Nat.mul_assoc, Nat.mul_comm hi (2 ^ j), Nat.mul_assoc]
      congr 1; congr 1; rw [Nat.mul_left_comm]
    rw [hrew, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
    have : (lo / 2 ^ j + 2 * (hi * m)) % 2 = (lo / 2 ^ j) % 2 := by omega
    rw [this]
  · simp only [hj, ↓reduceIte]
    have hpow : 2 ^ j = 256 * 2 ^ (j - 8) := by
      rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hlo, Nat.zero_add]

private theorem testBit_u64leSpec (data : OdinSlice U8) (base : Nat) {j : Nat} (hj : j < 64) :
    Nat.testBit (u64leSpec data base).toNat j = sliceBitAt data (base * 8 + j) := by
  unfold u64leSpec sliceBitAt
  let b0 := (byteOrZero data base).toNat
  let b1 := (byteOrZero data (base + 1)).toNat
  let b2 := (byteOrZero data (base + 2)).toNat
  let b3 := (byteOrZero data (base + 3)).toNat
  let b4 := (byteOrZero data (base + 4)).toNat
  let b5 := (byteOrZero data (base + 5)).toNat
  let b6 := (byteOrZero data (base + 6)).toNat
  let b7 := (byteOrZero data (base + 7)).toNat
  have hb0 : b0 < 256 := (byteOrZero data base).toFin.isLt
  have hb1 : b1 < 256 := (byteOrZero data (base + 1)).toFin.isLt
  have hb2 : b2 < 256 := (byteOrZero data (base + 2)).toFin.isLt
  have hb3 : b3 < 256 := (byteOrZero data (base + 3)).toFin.isLt
  have hb4 : b4 < 256 := (byteOrZero data (base + 4)).toFin.isLt
  have hb5 : b5 < 256 := (byteOrZero data (base + 5)).toFin.isLt
  have hb6 : b6 < 256 := (byteOrZero data (base + 6)).toFin.isLt
  have hb7 : b7 < 256 := (byteOrZero data (base + 7)).toFin.isLt
  have hnest :
      b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 +
      b4 * 4294967296 + b5 * 1099511627776 + b6 * 281474976710656 +
      b7 * 72057594037927936 =
      b0 + (b1 + (b2 + (b3 + (b4 + (b5 + (b6 + b7 * 256) * 256) * 256) * 256) * 256) * 256) * 256 := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hbound : ∀ (a x m : Nat), a < 256 → x < m → a + x * 256 < m * 256 := fun a x m ha hx => by
    have h1 : (x + 1) * 256 ≤ m * 256 := Nat.mul_le_mul_right 256 hx
    have h2 : a + x * 256 < (x + 1) * 256 := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h2 h1
  have hsum_lt :
      b0 + (b1 + (b2 + (b3 + (b4 + (b5 + (b6 + b7 * 256) * 256) * 256) * 256) * 256) * 256) * 256 < 2 ^ 64 := by
    have h67 : b6 + b7 * 256 < 256 * 256 := hbound b6 b7 256 hb6 hb7
    have h57 : b5 + (b6 + b7 * 256) * 256 < 256 * 256 * 256 := hbound b5 _ _ hb5 h67
    have h47 : b4 + (b5 + (b6 + b7 * 256) * 256) * 256 < 256 * 256 * 256 * 256 := hbound b4 _ _ hb4 h57
    have h37 : b3 + (b4 + (b5 + (b6 + b7 * 256) * 256) * 256) * 256 < 256 * 256 * 256 * 256 * 256 := hbound b3 _ _ hb3 h47
    have h27 : b2 + (b3 + (b4 + (b5 + (b6 + b7 * 256) * 256) * 256) * 256) * 256 < 256 * 256 * 256 * 256 * 256 * 256 := hbound b2 _ _ hb2 h37
    have h17 : b1 + (b2 + (b3 + (b4 + (b5 + (b6 + b7 * 256) * 256) * 256) * 256) * 256) * 256 < 256 * 256 * 256 * 256 * 256 * 256 * 256 := hbound b1 _ _ hb1 h27
    exact hbound b0 _ _ hb0 h17
  have hmod :
      (UInt64.ofNat (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 +
        b4 * 4294967296 + b5 * 1099511627776 + b6 * 281474976710656 +
        b7 * 72057594037927936)).toNat =
      b0 + (b1 + (b2 + (b3 + (b4 + (b5 + (b6 + b7 * 256) * 256) * 256) * 256) * 256) * 256) * 256 := by
    rw [hnest]; exact Nat.mod_eq_of_lt hsum_lt
  rw [hmod]
  rw [testBit_add_mul256 b0 _ hb0]
  by_cases h0 : j < 8
  · simp only [h0, ↓reduceIte, show (base * 8 + j) / 8 = base by omega, show (base * 8 + j) % 8 = j by omega]; rfl
  simp only [h0, ↓reduceIte, testBit_add_mul256 b1 _ hb1]
  by_cases h1 : j - 8 < 8
  · simp only [h1, ↓reduceIte, show (base * 8 + j) / 8 = base + 1 by omega, show (base * 8 + j) % 8 = j - 8 by omega]; rfl
  simp only [h1, ↓reduceIte, testBit_add_mul256 b2 _ hb2]
  by_cases h2 : j - 8 - 8 < 8
  · simp only [h2, ↓reduceIte, show (base * 8 + j) / 8 = base + 2 by omega, show (base * 8 + j) % 8 = j - 8 - 8 by omega]; rfl
  simp only [h2, ↓reduceIte, testBit_add_mul256 b3 _ hb3]
  by_cases h3 : j - 8 - 8 - 8 < 8
  · simp only [h3, ↓reduceIte, show (base * 8 + j) / 8 = base + 3 by omega, show (base * 8 + j) % 8 = j - 8 - 8 - 8 by omega]; rfl
  simp only [h3, ↓reduceIte, testBit_add_mul256 b4 _ hb4]
  by_cases h4 : j - 8 - 8 - 8 - 8 < 8
  · simp only [h4, ↓reduceIte, show (base * 8 + j) / 8 = base + 4 by omega, show (base * 8 + j) % 8 = j - 8 - 8 - 8 - 8 by omega]; rfl
  simp only [h4, ↓reduceIte, testBit_add_mul256 b5 _ hb5]
  by_cases h5 : j - 8 - 8 - 8 - 8 - 8 < 8
  · simp only [h5, ↓reduceIte, show (base * 8 + j) / 8 = base + 5 by omega, show (base * 8 + j) % 8 = j - 8 - 8 - 8 - 8 - 8 by omega]; rfl
  simp only [h5, ↓reduceIte, testBit_add_mul256 b6 _ hb6]
  by_cases h6 : j - 8 - 8 - 8 - 8 - 8 - 8 < 8
  · simp only [h6, ↓reduceIte, show (base * 8 + j) / 8 = base + 6 by omega, show (base * 8 + j) % 8 = j - 8 - 8 - 8 - 8 - 8 - 8 by omega]; rfl
  simp only [h6, ↓reduceIte, show (base * 8 + j) / 8 = base + 7 by omega, show (base * 8 + j) % 8 = j - 8 - 8 - 8 - 8 - 8 - 8 - 8 by omega]; rfl

private theorem u64_eq_of_testBit {a b : U64}
    (h : ∀ j : Nat, j < 64 → Nat.testBit a.toNat j = Nat.testBit b.toNat j) : a = b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change a.toNat = b.toNat
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · exact h j hj
  · have ha : Nat.testBit a.toNat j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toFin.isLt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 64 ≤ j)))
    have hb : Nat.testBit b.toNat j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toFin.isLt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 64 ≤ j)))
    rw [ha, hb]

private theorem fwd_peek_tail_loop
    {ρ : Type}
    (data : OdinSlice U8) (bi : I64) (fb : Fwd_Bits) (sh : U64)
    (cond : (I64 × Option Fwd_Bits × I64 × U64 × U64) → Result Bool)
    (body : (I64 × Option Fwd_Bits × I64 × U64 × U64) → Result (LoopStep (I64 × Option Fwd_Bits × I64 × U64 × U64) ρ))
    (hfb_data : fb.data = data)
    (hsize : (data.size : Int) ≤ i64MaxInt)
    (hbi0 : 0 ≤ bi.toInt) (hbi8 : bi.toInt + 8 ≤ i64MaxInt)
    (hcond : ∀ k w, cond (bi, some fb, k, sh, w) =
      if k < (8 : I64) then do
        let d ← derefMut (some fb)
        let len ← sliceLen d.data
        pure (decide (bi + k < len))
      else pure false)
    (hbody : ∀ k w, body (bi, some fb, k, sh, w) = do
      let d ← derefMut (some fb)
      let b ← sliceGet d.data (bi + k)
      let s ← u64Shl (u8ToU64 b) (i64ToU64 (k * (8 : I64)))
      pure (LoopStep.cont (bi, some fb, k + (1 : I64), sh, w ||| s)))
    (steps : Nat) (fuel : Nat) (k : I64) (w : U64)
    (hk0 : 0 ≤ k.toInt)
    (hkeq : k.toInt + ↑steps = 8)
    (hfuel : steps + 1 ≤ fuel)
    (hw : ∀ j : Nat, j < 64 →
      Nat.testBit w.toNat j =
        (decide (j < k.toInt.toNat * 8) && sliceBitAt data (bi.toInt.toNat * 8 + j))) :
    whileLoop fuel cond body (bi, some fb, k, sh, w) =
      .ok (LoopOut.done (bi, some fb,
        Int64.ofInt (max k.toInt (min 8 ((data.size : Int) - bi.toInt))),
        sh, u64leSpec data bi.toInt.toNat)) := by
  induction steps generalizing fuel k w with
  | zero =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    unfold whileLoop
    rw [hcond]
    have hk8 : ¬ (k < (8 : I64)) := by
      rw [Int64.lt_iff_toInt_lt]
      have h8 : (8 : I64).toInt = 8 := rfl
      omega
    simp only [hk8, ↓reduceIte, result_pure_eq, result_bind_ok, Bool.not_false]
    have hk_eq : k = Int64.ofInt (max k.toInt (min 8 ((data.size : Int) - bi.toInt))) := by
      apply Int64.toInt_inj.mp
      rw [i64_ofInt_toInt_of_bounds (by omega) (by unfold i64MaxInt; omega)]
      omega
    have hw_eq : w = u64leSpec data bi.toInt.toNat := by
      apply u64_eq_of_testBit
      intro j hj
      rw [hw j hj, testBit_u64leSpec data bi.toInt.toNat hj]
      have hlt64 : j < k.toInt.toNat * 8 := by omega
      simp only [hlt64, decide_true, Bool.true_and]
    rw [← hk_eq, ← hw_eq]
  | succ steps ih =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    unfold whileLoop
    rw [hcond]
    have hk_lt8 : k < (8 : I64) := by
      rw [Int64.lt_iff_toInt_lt]
      have h8 : (8 : I64).toInt = 8 := rfl
      omega
    have hlen_ok : ¬ ((data.size : Int) > i64MaxInt) := by omega
    have hlen_toInt : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
      i64_ofInt_toInt_of_bounds (by omega) hsize
    have hadd_toInt : (bi + k).toInt = bi.toInt + k.toInt :=
      i64_add_toInt (by omega) (by unfold i64MaxInt at hbi8; omega)
    simp only [hk_lt8, ↓reduceIte, derefMut, hfb_data, sliceLen, hlen_ok, result_bind_ok, result_pure_eq]
    by_cases hlt_len : (bi + k) < Int64.ofInt (data.size : Int)
    · simp only [hlt_len, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hbody]
      have hlt_i : (bi + k).toInt < (Int64.ofInt (data.size : Int)).toInt :=
        Int64.lt_iff_toInt_lt.mp hlt_len
      have hidx_nn : ¬ ((bi + k).toInt < 0) := by omega
      have hidx_lt : (bi + k).toInt.toNat < data.size := by omega
      have hmul_toInt : (k * (8 : I64)).toInt = k.toInt * 8 := by
        have h8 : (8 : I64).toInt = 8 := rfl
        rw [i64_mul_toInt (by rw [h8]; omega) (by rw [h8]; omega), h8]
      have hsh_nat : (i64ToU64 (k * (8 : I64))).toNat = k.toInt.toNat * 8 := by
        rw [i64ToU64_toNat_of_nonneg (by omega), hmul_toInt]; omega
      have hsh_lt64 : (i64ToU64 (k * (8 : I64))).toNat < 64 := by omega
      have hget : sliceGet data (bi + k) = .ok (data[(bi + k).toInt.toNat]'hidx_lt) := by
        unfold sliceGet; simp only [hidx_nn, ↓reduceIte, hidx_lt, ↓reduceDIte]
      simp only [derefMut, hfb_data, hget, u64Shl_of_lt hsh_lt64, result_bind_ok, result_pure_eq]
      have hk1_toInt : (k + (1 : I64)).toInt = k.toInt + 1 := by
        have h1 : (1 : I64).toInt = 1 := rfl
        rw [i64_add_toInt (by rw [h1]; omega) (by rw [h1]; omega), h1]
      have hw' : ∀ j : Nat, j < 64 →
          Nat.testBit (w ||| ((u8ToU64 (data[(bi + k).toInt.toNat]'hidx_lt)) <<< (i64ToU64 (k * (8 : I64))))).toNat j =
            (decide (j < (k + (1 : I64)).toInt.toNat * 8) && sliceBitAt data (bi.toInt.toNat * 8 + j)) := by
        intro j hj
        rw [UInt64.toNat_or, Nat.testBit_or, hw j hj, testBit_u64_shl hsh_lt64 hj, hsh_nat]
        by_cases hj1 : j < k.toInt.toNat * 8
        · have hj2 : ¬ (k.toInt.toNat * 8 ≤ j) := by omega
          have hj3 : j < (k + (1 : I64)).toInt.toNat * 8 := by omega
          simp only [hj1, hj2, hj3, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]
        · by_cases hj3 : j < (k + (1 : I64)).toInt.toNat * 8
          · have hj2 : k.toInt.toNat * 8 ≤ j := by omega
            simp only [hj1, decide_false, Bool.false_and, Bool.false_or, hj2, decide_true, Bool.true_and, hj3]
            have hbyte_eq : (bi.toInt.toNat * 8 + j) / 8 = (bi + k).toInt.toNat := by omega
            have hbit_eq : (bi.toInt.toNat * 8 + j) % 8 = j - k.toInt.toNat * 8 := by omega
            unfold sliceBitAt byteOrZero
            rw [hbyte_eq, hbit_eq, u8ToU64_toNat]
            simp only [hidx_lt, ↓reduceDIte]
          · have hj2 : k.toInt.toNat * 8 ≤ j := by omega
            have hhi : 8 ≤ j - k.toInt.toNat * 8 := by omega
            have hu8lt : (u8ToU64 (data[(bi + k).toInt.toNat]'hidx_lt)).toNat < 2 ^ (j - k.toInt.toNat * 8) := by
              rw [u8ToU64_toNat]
              have h256 : (data[(bi + k).toInt.toNat]'hidx_lt).toNat < 256 :=
                (data[(bi + k).toInt.toNat]'hidx_lt).toFin.isLt
              have hpow : 256 ≤ 2 ^ (j - k.toInt.toNat * 8) := by
                rw [show (256 : Nat) = 2 ^ 8 by rfl]
                exact Nat.pow_le_pow_right (by omega) hhi
              omega
            simp only [hj1, hj3, decide_false, Bool.false_and, Bool.false_or, hj2, decide_true, Bool.true_and]
            exact Nat.testBit_lt_two_pow hu8lt
      rw [ih f' (k + (1 : I64)) _ (by omega) (by omega) (by omega) hw']
      rw [hlen_toInt] at hlt_i
      have hmax : max (k + (1 : I64)).toInt (min 8 ((data.size : Int) - bi.toInt)) =
          max k.toInt (min 8 ((data.size : Int) - bi.toInt)) := by omega
      rw [hmax]
    · simp only [hlt_len, decide_false, Bool.not_false, ↓reduceIte]
      have hge_i : ¬ ((bi + k).toInt < (Int64.ofInt (data.size : Int)).toInt) := fun h =>
        hlt_len (Int64.lt_iff_toInt_lt.mpr h)
      have hk_eq : k = Int64.ofInt (max k.toInt (min 8 ((data.size : Int) - bi.toInt))) := by
        apply Int64.toInt_inj.mp
        rw [i64_ofInt_toInt_of_bounds (by omega) (by unfold i64MaxInt; omega)]
        omega
      have hw_eq : w = u64leSpec data bi.toInt.toNat := by
        apply u64_eq_of_testBit
        intro j hj
        rw [hw j hj, testBit_u64leSpec data bi.toInt.toNat hj]
        by_cases hjk : j < k.toInt.toNat * 8
        · simp only [hjk, decide_true, Bool.true_and]
        · simp only [hjk, decide_false, Bool.false_and]
          unfold sliceBitAt byteOrZero
          have hnotlt : ¬ ((bi.toInt.toNat * 8 + j) / 8 < data.size) := by omega
          simp only [hnotlt, ↓reduceDIte]
          symm; exact Nat.zero_testBit _
      rw [← hk_eq, ← hw_eq]

/-- `fwd_peek` is bit-exact against RFC 8878 LSB-first bit extraction on both the fast `load_u64_le`
    path and the padded tail byte-loop path, and leaves `Fwd_Bits` completely unchanged. -/
theorem fwd_peek_exact (fb : Fwd_Bits) (n : I64) (fuel : Nat)
    (hsize : (fb.data.size : Int) ≤ i64MaxInt)
    (hbp0 : 0 ≤ fb.bit_pos.toInt)
    (hbi8 : fb.bit_pos.toInt / 8 + 8 ≤ i64MaxInt)
    (hn0 : 0 ≤ n.toInt) (hn32 : n.toInt ≤ 32)
    (hfuel : 9 ≤ fuel) :
    ∃ v : U32,
      fwd_peek fuel (some fb) n = .ok (v, some fb) ∧
      (∀ j : Nat, j < 32 →
        Nat.testBit v.toNat j =
          (decide (j < n.toInt.toNat) && sliceBitAt fb.data (fb.bit_pos.toInt.toNat + j))) := by
  unfold fwd_peek
  by_cases hn_zero : n == (0 : I64)
  · simp only [hn_zero, ↓reduceIte, result_pure_eq]
    have hnz : n.toInt = 0 := by
      have : n = (0 : I64) := eq_of_beq hn_zero
      subst this; rfl
    refine ⟨(0 : U32), rfl, ?_⟩
    intro j _; simp [hnz]
  · simp only [hn_zero, Bool.false_eq_true, ↓reduceIte, derefMut, i64Shr_3, result_bind_ok]
    have hn_pos : 1 ≤ n.toInt := by
      have hne : n ≠ (0 : I64) := fun h => hn_zero (by simp [h])
      have : n.toInt ≠ 0 := fun h => hne (Int64.toInt_inj.mp h)
      omega
    let bi : I64 := fb.bit_pos >>> (3 : I64)
    let sh : U64 := i64ToU64 (fb.bit_pos &&& (7 : I64))
    have hbi_toInt : bi.toInt = fb.bit_pos.toInt / 8 := i64_shr3_toInt fb.bit_pos
    have hbi0 : 0 ≤ bi.toInt := by omega
    have hand_toInt : (fb.bit_pos &&& (7 : I64)).toInt = fb.bit_pos.toInt % 8 := i64_and7_toInt hbp0
    have hsh_nat : sh.toNat = fb.bit_pos.toInt.toNat % 8 := by
      show (i64ToU64 (fb.bit_pos &&& (7 : I64))).toNat = _
      rw [i64ToU64_toNat_of_nonneg (by omega), hand_toInt]; omega
    have hsh_lt64 : sh.toNat < 64 := by omega
    have hlen_ok : ¬ ((fb.data.size : Int) > i64MaxInt) := by omega
    have hlen_toInt : (Int64.ofInt (fb.data.size : Int)).toInt = (fb.data.size : Int) :=
      i64_ofInt_toInt_of_bounds (by omega) hsize
    have hbi_add8 : (bi + (8 : I64)).toInt = bi.toInt + 8 := by
      have h8 : (8 : I64).toInt = 8 := rfl
      rw [i64_add_toInt (by rw [h8]; omega) (by unfold i64MaxInt at hbi8; rw [h8]; omega), h8]
    have hn_u64 : (i64ToU64 n).toNat = n.toInt.toNat := i64ToU64_toNat_of_nonneg hn0
    have hn_lt64 : (i64ToU64 n).toNat < 64 := by omega
    have hmask_nat : (((1 : U64) <<< i64ToU64 n) - (1 : U64)).toNat = 2 ^ n.toInt.toNat - 1 := by
      have hsh1 : ((1 : U64) <<< i64ToU64 n).toNat = 2 ^ n.toInt.toNat := by
        rw [u64_shl_toNat hn_lt64, hn_u64]
        have h1 : (1 : U64).toNat = 1 := rfl
        rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      have hle1 : (1 : U64) ≤ ((1 : U64) <<< i64ToU64 n) := by
        rw [UInt64.le_iff_toNat_le, hsh1]; exact Nat.one_le_two_pow
      rw [UInt64.toNat_sub_of_le _ _ hle1, hsh1]; rfl
    simp only [sliceLen, hlen_ok, ↓reduceIte, result_bind_ok]
    by_cases hfast : (fb.bit_pos >>> (3 : I64)) + (8 : I64) ≤ Int64.ofInt (fb.data.size : Int)
    · rw [if_pos hfast]
      have hfast' : bi + (8 : I64) ≤ Int64.ofInt (fb.data.size : Int) := hfast
      have hbi_le : bi.toInt + 8 ≤ (fb.data.size : Int) := by
        have := Int64.le_iff_toInt_le.mp hfast'; omega
      rw [load_u64_le_exact fb.data bi hbi0 hbi_le]
      rw [result_bind_ok, u64Shr_of_lt hsh_lt64, result_bind_ok, u64Shl_of_lt hn_lt64, result_bind_ok, result_pure_eq]
      refine ⟨u64ToU32 (((u64leSpec fb.data bi.toInt.toNat) >>> sh) &&& (((1 : U64) <<< i64ToU64 n) - (1 : U64))), rfl, ?_⟩
      intro j hj
      rw [u64ToU32_toNat, Nat.testBit_mod_two_pow, show decide (j < 32) = true by simp [hj], Bool.true_and,
          UInt64.toNat_and, Nat.testBit_and, hmask_nat, Nat.testBit_two_pow_sub_one,
          testBit_u64_shr hsh_lt64, Bool.and_comm]
      by_cases hjn : j < n.toInt.toNat
      · simp only [hjn, decide_true, Bool.true_and]
        rw [testBit_u64leSpec fb.data bi.toInt.toNat (by omega)]
        exact congrArg (sliceBitAt fb.data) (by omega)
      · simp only [hjn, decide_false, Bool.false_and]
    · rw [if_neg hfast]
      rw [fwd_peek_tail_loop fb.data bi fb sh _ _ rfl hsize hbi0 (by omega) _ _
        8 fuel (0 : I64) (0 : U64) (by decide) (by decide) hfuel (by intro j _; simp)]
      · rw [result_bind_ok]
        dsimp only
        rw [u64Shr_of_lt hsh_lt64, result_bind_ok, u64Shl_of_lt hn_lt64, result_bind_ok, result_pure_eq]
        refine ⟨u64ToU32 (((u64leSpec fb.data bi.toInt.toNat) >>> sh) &&& (((1 : U64) <<< i64ToU64 n) - (1 : U64))), rfl, ?_⟩
        intro j hj
        rw [u64ToU32_toNat, Nat.testBit_mod_two_pow, show decide (j < 32) = true by simp [hj], Bool.true_and,
            UInt64.toNat_and, Nat.testBit_and, hmask_nat, Nat.testBit_two_pow_sub_one,
            testBit_u64_shr hsh_lt64, Bool.and_comm]
        by_cases hjn : j < n.toInt.toNat
        · simp only [hjn, decide_true, Bool.true_and]
          rw [testBit_u64leSpec fb.data bi.toInt.toNat (by omega)]
          exact congrArg (sliceBitAt fb.data) (by omega)
        · simp only [hjn, decide_false, Bool.false_and]
      · intro k w
        by_cases hk : k < (8 : I64)
        · simp only [hk, ↓reduceIte, derefMut, sliceLen, hlen_ok, result_bind_ok, result_pure_eq]
        · simp only [hk, ↓reduceIte, result_pure_eq]
      · intro k w
        simp only [derefMut, result_bind_ok, result_pure_eq]

-- ============================================================
-- Group C: Reverse bit-reader (`rev_refill` [#no_bounds_check], `rev_read_fast`, `rev_read`, `rev_init`)
-- ============================================================

private def revTailWord (data : OdinSlice U8) (byteEnd : Nat) : U64 :=
  u64leSpec data 0 &&& UInt64.ofNat (2 ^ (byteEnd * 8) - 1)

private theorem testBit_revTailWord (data : OdinSlice U8) {byteEnd : Nat} (hbe8 : byteEnd ≤ 8) {j : Nat} (hj : j < 64) :
    Nat.testBit (revTailWord data byteEnd).toNat j =
      (decide (j < byteEnd * 8) && sliceBitAt data j) := by
  unfold revTailWord
  rw [UInt64.toNat_and, Nat.testBit_and, testBit_u64leSpec data 0 hj]
  have h0 : 0 * 8 + j = j := by omega
  rw [h0]
  have hlt : 2 ^ (byteEnd * 8) - 1 < 2 ^ 64 := by
    have hpow : 2 ^ (byteEnd * 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 0 < 2 ^ (byteEnd * 8) := Nat.pow_pos (by omega)
    omega
  have hmask : (UInt64.ofNat (2 ^ (byteEnd * 8) - 1)).toNat = 2 ^ (byteEnd * 8) - 1 := by
    change (2 ^ (byteEnd * 8) - 1) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt hlt
  rw [hmask, Nat.testBit_two_pow_sub_one, Bool.and_comm]

private theorem rev_refill_tail_loop
    {ρ : Type}
    (r : Rev_Bits) (byte_end : I64)
    (cond : (I64 × I64 × Option Rev_Bits × U64) → Result Bool)
    (body : (I64 × I64 × Option Rev_Bits × U64) → Result (LoopStep (I64 × I64 × Option Rev_Bits × U64) ρ))
    (hbe1 : 1 ≤ byte_end.toInt) (hbe8 : byte_end.toInt ≤ 8)
    (hbe_le : byte_end.toInt ≤ (r.data.size : Int))
    (hcond : ∀ i w, cond (byte_end, i, some r, w) = .ok (decide (i ≥ (0 : I64))))
    (hbody : ∀ i w, body (byte_end, i, some r, w) = do
      let sh ← u64Shl w (8 : U64)
      let d ← derefMut (some r)
      let b ← sliceGet d.data i
      pure (LoopStep.cont (byte_end, i - (1 : I64), some r, sh ||| u8ToU64 b)))
    (steps : Nat) (fuel : Nat) (i : I64) (w : U64)
    (hi_eq : i.toInt + 1 = ↑steps)
    (hsteps_le : steps ≤ byte_end.toInt.toNat)
    (hfuel : steps + 1 ≤ fuel)
    (hw : ∀ j : Nat, j < 64 →
      Nat.testBit w.toNat j =
        (decide (j < (byte_end.toInt.toNat - steps) * 8) &&
          sliceBitAt r.data (steps * 8 + j))) :
    whileLoop fuel cond body (byte_end, i, some r, w)
      = .ok (LoopOut.done (byte_end, (-1 : I64), some r, revTailWord r.data byte_end.toInt.toNat)) := by
  induction steps generalizing fuel i w with
  | zero =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    unfold whileLoop
    rw [hcond]
    have hi_neg : ¬ (i ≥ (0 : I64)) := by
      rw [ge_iff_le, Int64.le_iff_toInt_le]
      have h0 : (0 : I64).toInt = 0 := rfl
      omega
    have hi_m1 : i = (-1 : I64) := Int64.toInt_inj.mp (by change i.toInt = -1; omega)
    rw [result_bind_ok]
    simp only [hi_neg, decide_false, Bool.not_false, ↓reduceIte]
    have hw_eq : w = revTailWord r.data byte_end.toInt.toNat := by
      apply u64_eq_of_testBit
      intro j hj
      rw [hw j hj, testBit_revTailWord r.data (by omega) hj]
      simp only [Nat.sub_zero, Nat.zero_mul, Nat.zero_add]
    rw [hi_m1, hw_eq]
  | succ steps ih =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    unfold whileLoop
    rw [hcond]
    have hi_nn : i ≥ (0 : I64) := by
      rw [ge_iff_le, Int64.le_iff_toInt_le]
      have h0 : (0 : I64).toInt = 0 := rfl
      omega
    have hi_nneg : ¬ (i.toInt < 0) := by omega
    have hi_lt : i.toInt.toNat < r.data.size := by omega
    have hget : sliceGet r.data i = .ok (r.data[i.toInt.toNat]'hi_lt) := by
      unfold sliceGet; simp only [hi_nneg, ↓reduceIte, hi_lt, ↓reduceDIte]
    have hsh8 : u64Shl w (8 : U64) = .ok (w <<< (8 : U64)) := u64Shl_of_lt (by decide)
    simp only [hi_nn, decide_true, result_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hbody]
    simp only [hsh8, derefMut, hget, result_bind_ok, result_pure_eq]
    have hi_sub : (i - (1 : I64)).toInt = i.toInt - 1 := by
      have h1 : (1 : I64).toInt = 1 := rfl
      rw [i64_sub_toInt (by rw [h1]; omega) (by rw [h1]; omega), h1]
    have h8_nat : (8 : U64).toNat = 8 := rfl
    have hw' : ∀ j : Nat, j < 64 →
        Nat.testBit ((w <<< (8 : U64)) ||| u8ToU64 (r.data[i.toInt.toNat]'hi_lt)).toNat j =
          (decide (j < (byte_end.toInt.toNat - steps) * 8) && sliceBitAt r.data (steps * 8 + j)) := by
      intro j hj
      rw [UInt64.toNat_or, Nat.testBit_or, testBit_u64_shl (by decide) hj, h8_nat]
      by_cases hj8 : j < 8
      · have hge8 : ¬ (8 ≤ j) := by omega
        have hlt_len : j < (byte_end.toInt.toNat - steps) * 8 := by omega
        simp only [hge8, decide_false, Bool.false_and, Bool.false_or, hlt_len, decide_true, Bool.true_and]
        unfold sliceBitAt byteOrZero
        have hdiv : (steps * 8 + j) / 8 = i.toInt.toNat := by omega
        have hmod : (steps * 8 + j) % 8 = j := by omega
        rw [hdiv, hmod, u8ToU64_toNat]
        simp only [hi_lt, ↓reduceDIte]
      · have hge8 : 8 ≤ j := by omega
        have hu8_zero : Nat.testBit (u8ToU64 (r.data[i.toInt.toNat]'hi_lt)).toNat j = false := by
          apply Nat.testBit_lt_two_pow
          rw [u8ToU64_toNat]
          have h256 : (r.data[i.toInt.toNat]'hi_lt).toNat < 256 := (r.data[i.toInt.toNat]'hi_lt).toFin.isLt
          have hpow : 256 ≤ 2 ^ j := by
            rw [show (256 : Nat) = 2 ^ 8 by rfl]
            exact Nat.pow_le_pow_right (by omega) hge8
          omega
        simp only [hge8, decide_true, Bool.true_and, hu8_zero, Bool.or_false]
        rw [hw (j - 8) (by omega)]
        by_cases hlt_prev : j - 8 < (byte_end.toInt.toNat - (steps + 1)) * 8
        · have hlt_cur : j < (byte_end.toInt.toNat - steps) * 8 := by omega
          simp only [hlt_prev, hlt_cur, decide_true, Bool.true_and]
          exact congrArg (sliceBitAt r.data) (by omega)
        · have hlt_cur : ¬ (j < (byte_end.toInt.toNat - steps) * 8) := by omega
          simp only [hlt_prev, hlt_cur, decide_false, Bool.false_and]
    exact ih f' (i - (1 : I64)) _ (by omega) (by omega) (by omega) hw'

/-- `#no_bounds_check` safety (`zstd.odin:155`) and exact RFC 8878 bit-buffer invariant of `rev_refill`. -/
theorem rev_refill_no_ub_and_valid (r : Rev_Bits) (fuel : Nat)
    (hbp_max : r.bit_pos.toInt + 7 ≤ i64MaxInt)
    (hbp_bound : (r.bit_pos.toInt + 7) / 8 ≤ (r.data.size : Int))
    (hfuel : 9 ≤ fuel) :
    ∃ r' : Rev_Bits,
      rev_refill fuel (some r) = .ok (some r') ∧
      r'.data = r.data ∧
      r'.bit_pos = r.bit_pos ∧
      (r.bit_pos.toInt ≥ 64 → 57 ≤ r'.avail.toInt ∧ r'.avail.toInt ≤ 64) ∧
      (0 < r.bit_pos.toInt → r.bit_pos.toInt < 64 → r'.avail = r.bit_pos) ∧
      (r.bit_pos.toInt ≤ 0 → r'.buf = (0 : U64) ∧ r'.avail = (0 : I64)) ∧
      (0 ≤ r.bit_pos.toInt → revBufValid r') := by
  unfold rev_refill
  simp only [derefMut, result_bind_ok]
  by_cases hge64 : r.bit_pos ≥ (64 : I64)
  · have hbp64 : 64 ≤ r.bit_pos.toInt := Int64.le_iff_toInt_le.mp hge64
    rw [if_pos hge64]
    simp only [i64Shr_3, result_bind_ok]
    have hadd7 : (r.bit_pos + (7 : I64)).toInt = r.bit_pos.toInt + 7 := by
      have h7 : (7 : I64).toInt = 7 := rfl
      rw [i64_add_toInt (by rw [h7]; omega) (by unfold i64MaxInt at hbp_max; rw [h7]; omega), h7]
    let be : I64 := (r.bit_pos + (7 : I64)) >>> (3 : I64)
    have hbe_toInt : be.toInt = (r.bit_pos.toInt + 7) / 8 := by
      rw [i64_shr3_toInt, hadd7]
    have hbe_ge8 : 8 ≤ be.toInt := by omega
    have hbe_sub8 : (be - (8 : I64)).toInt = be.toInt - 8 := by
      have h8 : (8 : I64).toInt = 8 := rfl
      rw [i64_sub_toInt (by rw [h8]; omega) (by unfold i64MaxInt at hbp_max; rw [h8]; omega), h8]
    have hload := load_u64_le_exact r.data (be - (8 : I64)) (by omega) (by omega)
    rw [hload]
    have hbe_shl3_bound : be.toInt * 8 < 2 ^ 63 := by unfold i64MaxInt at hbp_max; omega
    have hshl3_toInt : (be <<< (3 : I64)).toInt = be.toInt * 8 :=
      i64_shl3_toInt (by omega) hbe_shl3_bound
    let pad : I64 := (be <<< (3 : I64)) - r.bit_pos
    have hpad_toInt : pad.toInt = be.toInt * 8 - r.bit_pos.toInt := by
      have hsub := i64_sub_toInt (a := be <<< (3 : I64)) (b := r.bit_pos)
        (by rw [hshl3_toInt]; omega) (by rw [hshl3_toInt]; omega)
      rw [hshl3_toInt] at hsub
      exact hsub
    have hpad0 : 0 ≤ pad.toInt := by omega
    have hpad7 : pad.toInt ≤ 7 := by omega
    have hpad_u64 : (i64ToU64 pad).toNat = pad.toInt.toNat := i64ToU64_toNat_of_nonneg hpad0
    have hpad_lt64 : (i64ToU64 pad).toNat < 64 := by omega
    rw [result_bind_ok, i64Shl_3, result_bind_ok, u64Shl_of_lt hpad_lt64, result_bind_ok, result_pure_eq]
    have havail_toInt : ((64 : I64) - pad).toInt = 64 - pad.toInt := by
      have h64 : (64 : I64).toInt = 64 := rfl
      rw [i64_sub_toInt (by rw [h64]; omega) (by rw [h64]; omega), h64]
    refine ⟨{ r with buf := u64leSpec r.data (be - (8 : I64)).toInt.toNat <<< i64ToU64 pad,
                     avail := (64 : I64) - pad }, rfl, rfl, rfl,
      fun _ => by change 57 ≤ ((64 : I64) - pad).toInt ∧ ((64 : I64) - pad).toInt ≤ 64; omega,
      fun _ h => by omega, fun h => by omega, ?_⟩
    intro _
    simp only [revBufValid]
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro j hj
      rw [testBit_u64_shl hpad_lt64 (by omega), hpad_u64]
      have hge : pad.toInt.toNat ≤ 63 - j := by omega
      simp only [hge, decide_true, Bool.true_and]
      rw [testBit_u64leSpec r.data (be - (8 : I64)).toInt.toNat (by omega)]
      exact congrArg (sliceBitAt r.data) (by omega)
    · intro j hj1 hj2
      rw [testBit_u64_shl hpad_lt64 (by omega), hpad_u64]
      have hlt : ¬ (pad.toInt.toNat ≤ 63 - j) := by omega
      simp only [hlt, decide_false, Bool.false_and]
  · have hbp_lt64 : r.bit_pos.toInt < 64 := by
      have : ¬ ((64 : I64).toInt ≤ r.bit_pos.toInt) := fun h => hge64 (Int64.le_iff_toInt_le.mpr h)
      have h64 : (64 : I64).toInt = 64 := rfl
      omega
    rw [if_neg hge64]
    by_cases hle0 : r.bit_pos ≤ (0 : I64)
    · have hbp_le0 : r.bit_pos.toInt ≤ 0 := Int64.le_iff_toInt_le.mp hle0
      rw [if_pos hle0]
      simp only [derefMut, result_bind_ok, result_pure_eq]
      refine ⟨{ r with buf := (0 : U64), avail := (0 : I64) }, rfl, rfl, rfl,
        fun h => by omega, fun h _ => by omega, fun _ => ⟨rfl, rfl⟩, ?_⟩
      intro h0
      simp only [revBufValid]
      have h0i : (0 : I64).toInt = 0 := rfl
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · intro j hj; exfalso; rw [h0i] at hj; omega
      · intro j _ _; simp
    · have hbp_pos : 1 ≤ r.bit_pos.toInt := by
        have : ¬ (r.bit_pos.toInt ≤ (0 : I64).toInt) := fun h => hle0 (Int64.le_iff_toInt_le.mpr h)
        have h0 : (0 : I64).toInt = 0 := rfl
        omega
      rw [if_neg hle0]
      simp only [i64Shr_3, result_bind_ok]
      have hadd7 : (r.bit_pos + (7 : I64)).toInt = r.bit_pos.toInt + 7 := by
        have h7 : (7 : I64).toInt = 7 := rfl
        rw [i64_add_toInt (by rw [h7]; omega) (by rw [h7]; omega), h7]
      let be : I64 := (r.bit_pos + (7 : I64)) >>> (3 : I64)
      have hbe_toInt : be.toInt = (r.bit_pos.toInt + 7) / 8 := by
        rw [i64_shr3_toInt, hadd7]
      have hbe1 : 1 ≤ be.toInt := by omega
      have hbe8 : be.toInt ≤ 8 := by omega
      have hbe_sub1 : (be - (1 : I64)).toInt = be.toInt - 1 := by
        have h1 : (1 : I64).toInt = 1 := rfl
        rw [i64_sub_toInt (by rw [h1]; omega) (by rw [h1]; omega), h1]
      rw [rev_refill_tail_loop r be _ _ hbe1 hbe8 (by omega) _ _
        be.toInt.toNat fuel (be - (1 : I64)) (0 : U64) (by omega) (Nat.le_refl _) (by omega)
        (by intro j _; simp)]
      · have hsh_toInt : ((64 : I64) - r.bit_pos).toInt = 64 - r.bit_pos.toInt := by
          have h64 : (64 : I64).toInt = 64 := rfl
          rw [i64_sub_toInt (by rw [h64]; omega) (by rw [h64]; omega), h64]
        have hsh_nat : (i64ToU64 ((64 : I64) - r.bit_pos)).toNat = 64 - r.bit_pos.toInt.toNat := by
          rw [i64ToU64_toNat_of_nonneg (by omega), hsh_toInt]; omega
        have hsh_lt64 : (i64ToU64 ((64 : I64) - r.bit_pos)).toNat < 64 := by omega
        rw [result_bind_ok]
        dsimp only
        rw [result_bind_ok, u64Shl_of_lt hsh_lt64, result_bind_ok, result_bind_ok, result_pure_eq]
        refine ⟨{ r with buf := revTailWord r.data be.toInt.toNat <<< i64ToU64 ((64 : I64) - r.bit_pos), avail := r.bit_pos },
          rfl, rfl, rfl, fun h => by omega, fun _ _ => rfl, fun h => by omega, ?_⟩
        intro _
        simp only [revBufValid]
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · intro j hj
          rw [testBit_u64_shl hsh_lt64 (by omega), hsh_nat]
          have hge : 64 - r.bit_pos.toInt.toNat ≤ 63 - j := by omega
          simp only [hge, decide_true, Bool.true_and]
          rw [testBit_revTailWord r.data (by omega) (by omega)]
          have hlt_be : 63 - j - (64 - r.bit_pos.toInt.toNat) < be.toInt.toNat * 8 := by omega
          simp only [hlt_be, decide_true, Bool.true_and]
          exact congrArg (sliceBitAt r.data) (by omega)
        · intro j hj1 hj2
          rw [testBit_u64_shl hsh_lt64 (by omega), hsh_nat]
          have hlt : ¬ (64 - r.bit_pos.toInt.toNat ≤ 63 - j) := by omega
          simp only [hlt, decide_false, Bool.false_and]
      · intro i w; rfl
      · intro i w
        simp only [derefMut, result_bind_ok, result_pure_eq]

private theorem revBitsVal_testBit (data : OdinSlice U8) (bitPos : Nat) :
    ∀ n j, n ≤ bitPos →
      Nat.testBit (revBitsVal data bitPos n) j =
        (decide (j < n) && sliceBitAt data (bitPos - n + j))
  | 0, j, _ => by simp [revBitsVal]
  | n + 1, j, hle => by
    unfold revBitsVal
    cases j with
    | zero =>
      simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one,
                 show (0 : Nat) < n + 1 by omega, decide_true, Bool.true_and]
      have hidx : bitPos - (n + 1) + 0 = bitPos - 1 - n := by omega
      rw [hidx]
      cases sliceBitAt data (bitPos - 1 - n) <;> simp <;> omega
    | succ j' =>
      have hdiv2 : (revBitsVal data bitPos n * 2 + (if sliceBitAt data (bitPos - 1 - n) then 1 else 0)) / 2 =
          revBitsVal data bitPos n := by
        cases sliceBitAt data (bitPos - 1 - n) <;> simp <;> omega
      have htb : Nat.testBit (revBitsVal data bitPos n * 2 + (if sliceBitAt data (bitPos - 1 - n) then 1 else 0)) (j' + 1) =
          Nat.testBit (revBitsVal data bitPos n) j' := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul, hdiv2]
      rw [htb, revBitsVal_testBit data bitPos n j' (by omega)]
      by_cases h : j' < n
      · have h' : j' + 1 < n + 1 := by omega
        simp only [h, h', decide_true, Bool.true_and]
        congr 1; omega
      · have h' : ¬ (j' + 1 < n + 1) := by omega
        simp [h, h']

private theorem revBitsVal_lt (data : OdinSlice U8) (bitPos : Nat) :
    ∀ n, revBitsVal data bitPos n < 2 ^ n
  | 0 => by simp [revBitsVal]
  | n + 1 => by
    unfold revBitsVal
    have ih := revBitsVal_lt data bitPos n
    cases sliceBitAt data (bitPos - 1 - n) <;> simp [Nat.pow_succ] <;> omega

/-- `rev_read_fast` extracts the exact MSB-first `n`-bit value and preserves `revBufValid`. -/
theorem rev_read_fast_exact (r : Rev_Bits) (n : I64)
    (hvalid : revBufValid r)
    (hn0 : 0 ≤ n.toInt) (hn32 : n.toInt ≤ 32)
    (havail : n.toInt ≤ r.avail.toInt) :
    ∃ v r',
      rev_read_fast (some r) n = .ok (v, some r') ∧
      r'.data = r.data ∧
      r'.avail = r.avail - n ∧
      r'.bit_pos = r.bit_pos - n ∧
      v.toNat = revBitsVal r.data r.bit_pos.toInt.toNat n.toInt.toNat ∧
      v.toNat < 2 ^ n.toInt.toNat ∧
      revBufValid r' := by
  rcases hvalid with ⟨hav0, hav64, hav_bp, hbits_hi, hbits_lo⟩
  unfold rev_read_fast
  have h63sub : ((63 : I64) - n).toInt = 63 - n.toInt := by
    have h63 : (63 : I64).toInt = 63 := rfl
    rw [i64_sub_toInt (by rw [h63]; omega) (by rw [h63]; omega), h63]
  have hsh_r_nat : (i64ToU64 ((63 : I64) - n)).toNat = 63 - n.toInt.toNat := by
    rw [i64ToU64_toNat_of_nonneg (by omega), h63sub]; omega
  have hsh_r_lt : (i64ToU64 ((63 : I64) - n)).toNat < 64 := by omega
  have hsh_l_nat : (i64ToU64 n).toNat = n.toInt.toNat := i64ToU64_toNat_of_nonneg hn0
  have hsh_l_lt : (i64ToU64 n).toNat < 64 := by omega
  have hshr1 : u64Shr r.buf (1 : U64) = .ok (r.buf >>> (1 : U64)) := u64Shr_of_lt (by decide)
  simp only [derefMut, hshr1, u64Shr_of_lt hsh_r_lt, u64Shl_of_lt hsh_l_lt,
             result_bind_ok, result_pure_eq]
  let v : U32 := u64ToU32 ((r.buf >>> (1 : U64)) >>> i64ToU64 ((63 : I64) - n))
  let r' : Rev_Bits := { r with buf := r.buf <<< i64ToU64 n, avail := r.avail - n, bit_pos := r.bit_pos - n }
  have hbp_lt : r.bit_pos.toInt < 2 ^ 63 := Int64.toInt_lt r.bit_pos
  have hav'_toInt : (r.avail - n).toInt = r.avail.toInt - n.toInt := i64_sub_toInt (by omega) (by omega)
  have hbp'_toInt : (r.bit_pos - n).toInt = r.bit_pos.toInt - n.toInt :=
    i64_sub_toInt (by omega) (by omega)
  have hv_eq : v.toNat = revBitsVal r.data r.bit_pos.toInt.toNat n.toInt.toNat := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [revBitsVal_testBit _ _ _ _ (by omega)]
    by_cases hj32 : j < 32
    · rw [show v = u64ToU32 ((r.buf >>> (1 : U64)) >>> i64ToU64 ((63 : I64) - n)) from rfl,
          u64ToU32_toNat, Nat.testBit_mod_two_pow, show decide (j < 32) = true by simp [hj32], Bool.true_and,
          testBit_u64_shr hsh_r_lt, testBit_u64_shr (by decide), hsh_r_nat]
      have h1 : (1 : U64).toNat = 1 := rfl
      rw [h1]
      by_cases hjn : j < n.toInt.toNat
      · simp only [hjn, decide_true, Bool.true_and]
        have hidx : 1 + (63 - n.toInt.toNat + j) = 63 - (n.toInt.toNat - 1 - j) := by omega
        rw [hidx, hbits_hi (n.toInt.toNat - 1 - j) (by omega)]
        exact congrArg (sliceBitAt r.data) (by omega)
      · simp only [hjn, decide_false, Bool.false_and]
        apply Nat.testBit_lt_two_pow
        have hlt64 : r.buf.toNat < 2 ^ 64 := r.buf.toFin.isLt
        have hge64 : 64 ≤ 1 + (63 - n.toInt.toNat + j) := by omega
        exact Nat.lt_of_lt_of_le hlt64 (Nat.pow_le_pow_right (by omega) hge64)
    · have hjn : ¬ (j < n.toInt.toNat) := by omega
      simp only [hjn, decide_false, Bool.false_and]
      apply Nat.testBit_lt_two_pow
      have hv32 : v.toNat < 2 ^ 32 := v.toFin.isLt
      exact Nat.lt_of_lt_of_le hv32 (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨v, r', rfl, rfl, rfl, rfl, hv_eq, ?_, ?_⟩
  · rw [hv_eq]; exact revBitsVal_lt r.data r.bit_pos.toInt.toNat n.toInt.toNat
  · simp only [revBufValid, r']
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro j hj
      rw [testBit_u64_shl hsh_l_lt (by omega), hsh_l_nat]
      have hge : n.toInt.toNat ≤ 63 - j := by omega
      simp only [hge, decide_true, Bool.true_and]
      have hsub : 63 - j - n.toInt.toNat = 63 - (j + n.toInt.toNat) := by omega
      rw [hsub, hbits_hi (j + n.toInt.toNat) (by omega)]
      exact congrArg (sliceBitAt r.data) (by omega)
    · intro j hj1 hj2
      rw [testBit_u64_shl hsh_l_lt (by omega), hsh_l_nat]
      by_cases hge : n.toInt.toNat ≤ 63 - j
      · simp only [hge, decide_true, Bool.true_and]
        have hsub : 63 - j - n.toInt.toNat = 63 - (j + n.toInt.toNat) := by omega
        rw [hsub]
        exact hbits_lo (j + n.toInt.toNat) (by omega) (by omega)
      · simp only [hge, decide_false, Bool.false_and]

/-- `rev_read` composes `rev_refill` and `rev_read_fast` to read `n ∈ [0, 32]` MSB-first bits
    with zero UB and preserves `revBufValid`. -/
theorem rev_read_exact (r : Rev_Bits) (n : I64) (fuel : Nat)
    (hvalid : revBufValid r)
    (hbp_max : r.bit_pos.toInt + 7 ≤ i64MaxInt)
    (hbp_bound : (r.bit_pos.toInt + 7) / 8 ≤ (r.data.size : Int))
    (hn0 : 0 ≤ n.toInt) (hn32 : n.toInt ≤ 32)
    (hn_bp : n.toInt ≤ r.bit_pos.toInt)
    (hfuel : 9 ≤ fuel) :
    ∃ v r',
      rev_read fuel (some r) n = .ok (v, some r') ∧
      r'.data = r.data ∧
      r'.bit_pos = r.bit_pos - n ∧
      v.toNat = revBitsVal r.data r.bit_pos.toInt.toNat n.toInt.toNat ∧
      v.toNat < 2 ^ n.toInt.toNat ∧
      revBufValid r' := by
  unfold rev_read
  by_cases hn_zero : n == (0 : I64)
  · simp only [hn_zero, ↓reduceIte, result_pure_eq]
    have hnz : n = (0 : I64) := eq_of_beq hn_zero
    subst hnz
    refine ⟨(0 : U32), r, rfl, rfl, by simp, by simp [revBitsVal], by decide, hvalid⟩
  · simp only [hn_zero, ↓reduceIte, derefMut, result_bind_ok, result_pure_eq]
    by_cases href : r.avail < n
    · simp only [href, ↓reduceIte]
      have hrefill := rev_refill_no_ub_and_valid r fuel hbp_max hbp_bound hfuel
      rcases hrefill with ⟨r1, href_eq, hd1, hbp1, hge64, hmid, _, hval1⟩
      rw [href_eq]
      simp only [result_bind_ok]
      have hav1 : n.toInt ≤ r1.avail.toInt := by
        by_cases h64 : r.bit_pos.toInt ≥ 64
        · have := hge64 h64; omega
        · have := hmid (by
            have hne : n ≠ (0 : I64) := fun h => hn_zero (by simp [h])
            have : n.toInt ≠ 0 := fun h => hne (Int64.toInt_inj.mp h)
            omega) (by omega)
          rw [this]; omega
      have hfast := rev_read_fast_exact r1 n (hval1 (by omega)) hn0 hn32 hav1
      rcases hfast with ⟨v, r2, hfast_eq, hd2, _, hbp2, hv2, hvlt2, hval2⟩
      rw [hfast_eq]
      simp only [result_bind_ok, result_pure_eq]
      refine ⟨v, r2, rfl, by rw [hd2, hd1], by rw [hbp2, hbp1], by rw [hv2, hd1, hbp1], hvlt2, hval2⟩
    · simp only [href, ↓reduceIte]
      have hav : n.toInt ≤ r.avail.toInt := by
        have : ¬ (r.avail.toInt < n.toInt) := fun h => href (Int64.lt_iff_toInt_lt.mpr h)
        omega
      have hfast := rev_read_fast_exact r n hvalid hn0 hn32 hav
      rcases hfast with ⟨v, r2, hfast_eq, hd2, _, hbp2, hv2, hvlt2, hval2⟩
      rw [hfast_eq]
      simp only [result_bind_ok, result_pure_eq]
      exact ⟨v, r2, rfl, hd2, hbp2, hv2, hvlt2, hval2⟩

/-- `rev_init` rejects an empty byte slice cleanly without UB. -/
theorem rev_init_rejects_empty (fuel : Nat) :
    rev_init fuel (#[] : OdinSlice U8) = .ok (({} : Rev_Bits), false) := by
  unfold rev_init sliceLen
  have h : ¬ (((#[] : OdinSlice U8).size : Int) > i64MaxInt) := by decide
  simp only [h, ↓reduceIte, result_bind_ok, result_pure_eq]
  have h0 : (Int64.ofInt ((#[] : OdinSlice U8).size : Int) == (0 : I64)) = true := by decide
  simp [h0]

/-- `rev_init` rejects any non-empty slice whose trailing byte is `0` (missing RFC 8878 sentinel). -/
theorem rev_init_rejects_zero_sentinel (fuel : Nat) (src : OdinSlice U8)
    (hsize : (src.size : Int) ≤ i64MaxInt) (hne : 0 < src.size)
    (hlast : byteOrZero src (src.size - 1) = (0 : U8)) :
    rev_init fuel src = .ok (({} : Rev_Bits), false) := by
  have hlast' : src[src.size - 1]'(by omega) = (0 : U8) := by
    unfold byteOrZero at hlast
    have hlt' : src.size - 1 < src.size := by omega
    simp only [hlt', ↓reduceDIte] at hlast
    exact hlast
  unfold rev_init sliceLen sliceGet
  have hlen_ok : ¬ ((src.size : Int) > i64MaxInt) := by omega
  have hlen_toInt : (Int64.ofInt (src.size : Int)).toInt = (src.size : Int) :=
    i64_ofInt_toInt_of_bounds (by omega) hsize
  have hlen_ne0 : ¬ (Int64.ofInt (src.size : Int) == (0 : I64)) := by
    intro h
    have h0 : (0 : I64).toInt = 0 := rfl
    have h1 := congrArg Int64.toInt (eq_of_beq h)
    rw [hlen_toInt, h0] at h1; omega
  have hsub_toInt : (Int64.ofInt (src.size : Int) - (1 : I64)).toInt = (src.size : Int) - 1 := by
    have h1 : (1 : I64).toInt = 1 := rfl
    rw [i64_sub_toInt (by rw [hlen_toInt, h1]; omega) (by unfold i64MaxInt at hsize; rw [hlen_toInt, h1]; omega), hlen_toInt, h1]
  have hnn : ¬ ((Int64.ofInt (src.size : Int) - (1 : I64)).toInt < 0) := by omega
  have hlt : (Int64.ofInt (src.size : Int) - (1 : I64)).toInt.toNat < src.size := by omega
  have hidx_eq : (Int64.ofInt (src.size : Int) - (1 : I64)).toInt.toNat = src.size - 1 := by omega
  simp only [hlen_ok, ↓reduceIte, result_bind_ok, hlen_ne0, hnn, hlt, ↓reduceDIte]
  have hget : (src[(Int64.ofInt (src.size : Int) - (1 : I64)).toInt.toNat]'hlt == (0 : U8)) = true := by
    simp only [hidx_eq, hlast', beq_self_eq_true]
  simp only [hget, ↓reduceIte, result_pure_eq, Bool.false_eq_true]

/-- `rev_init` strips the RFC 8878 sentinel bit from the last byte and establishes `revBufValid`. -/
theorem rev_init_valid (fuel : Nat) (src : OdinSlice U8)
    (hsize : (src.size : Int) * 8 + 7 ≤ i64MaxInt) (hne : 0 < src.size)
    (hlast : byteOrZero src (src.size - 1) ≠ (0 : U8))
    (hfuel : 9 ≤ fuel) :
    ∃ r : Rev_Bits,
      rev_init fuel src = .ok (r, true) ∧
      r.data = src ∧
      r.bit_pos.toInt = ((src.size : Int) - 1) * 8 + ↑(highestBit8 (byteOrZero src (src.size - 1))) ∧
      sliceBitAt src r.bit_pos.toInt.toNat = true ∧
      revBufValid r := by
  have hbz_eq : byteOrZero src (src.size - 1) = src[src.size - 1]'(by omega) := by
    unfold byteOrZero
    have hlt' : src.size - 1 < src.size := by omega
    simp only [hlt', ↓reduceDIte]
  have hlast' : src[src.size - 1]'(by omega) ≠ (0 : U8) := by rwa [← hbz_eq]
  unfold rev_init sliceLen sliceGet
  have hsize_le : (src.size : Int) ≤ i64MaxInt := by unfold i64MaxInt at hsize ⊢; omega
  have hlen_ok : ¬ ((src.size : Int) > i64MaxInt) := by omega
  have hlen_toInt : (Int64.ofInt (src.size : Int)).toInt = (src.size : Int) :=
    i64_ofInt_toInt_of_bounds (by omega) hsize_le
  have hlen_ne0 : ¬ (Int64.ofInt (src.size : Int) == (0 : I64)) := by
    intro h
    have h0 : (0 : I64).toInt = 0 := rfl
    have h1 := congrArg Int64.toInt (eq_of_beq h)
    rw [hlen_toInt, h0] at h1; omega
  have hsub_toInt : (Int64.ofInt (src.size : Int) - (1 : I64)).toInt = (src.size : Int) - 1 := by
    have h1 : (1 : I64).toInt = 1 := rfl
    rw [i64_sub_toInt (by rw [hlen_toInt, h1]; omega) (by unfold i64MaxInt at hsize_le; rw [hlen_toInt, h1]; omega), hlen_toInt, h1]
  have hnn : ¬ ((Int64.ofInt (src.size : Int) - (1 : I64)).toInt < 0) := by omega
  have hlt : (Int64.ofInt (src.size : Int) - (1 : I64)).toInt.toNat < src.size := by omega
  have hidx_eq : (Int64.ofInt (src.size : Int) - (1 : I64)).toInt.toNat = src.size - 1 := by omega
  simp only [hlen_ok, ↓reduceIte, result_bind_ok, hlen_ne0, hnn, hlt, ↓reduceDIte, Bool.false_eq_true]
  let last : U8 := src[(Int64.ofInt (src.size : Int) - (1 : I64)).toInt.toNat]'hlt
  have hlast_eq : last = src[src.size - 1]'(by omega) := by simp only [last, hidx_eq]
  have hlast_ne0 : (src[(Int64.ofInt (src.size : Int) - (1 : I64)).toInt.toNat]'hlt == (0 : U8)) = false := by
    rw [beq_eq_false_iff_ne]; intro h; exact hlast' (by rw [← hlast_eq]; exact h)
  simp only [hlast_ne0, Bool.false_eq_true, ↓reduceIte]
  have hlast_nat_ne : last.toNat ≠ 0 := by
    intro h
    have hz : last = (0 : U8) := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h))
    exact hlast' (by rw [← hlast_eq]; exact hz)
  have hclz := (natClzAux_spec last.toNat 8 0 last.toFin.isLt).2 hlast_nat_ne
  have hu8clz : (u8Clz last).toNat = natClzAux last.toNat 8 0 := by
    unfold u8Clz; exact Nat.mod_eq_of_lt (by omega)
  let hb : I64 := (7 : I64) - u8ToI64 (u8Clz last)
  have hhb_toInt : hb.toInt = ↑(highestBit8 last) := by
    have h7 : (7 : I64).toInt = 7 := rfl
    rw [i64_sub_toInt (by rw [h7, u8ToI64_toInt, hu8clz]; omega) (by rw [h7, u8ToI64_toInt, hu8clz]; omega),
        h7, u8ToI64_toInt]
    unfold highestBit8; omega
  have hhb_le7 : highestBit8 last ≤ 7 := by unfold highestBit8; omega
  have hmul8 : ((Int64.ofInt (src.size : Int) - (1 : I64)) * (8 : I64)).toInt = ((src.size : Int) - 1) * 8 := by
    have h8 : (8 : I64).toInt = 8 := rfl
    rw [i64_mul_toInt (by rw [hsub_toInt, h8]; omega) (by unfold i64MaxInt at hsize; rw [hsub_toInt, h8]; omega), hsub_toInt, h8]
  let bp : I64 := ((Int64.ofInt (src.size : Int) - (1 : I64)) * (8 : I64)) + hb
  have hbp_toInt : bp.toInt = ((src.size : Int) - 1) * 8 + ↑(highestBit8 last) := by
    rw [i64_add_toInt (by rw [hmul8, hhb_toInt]; omega) (by unfold i64MaxInt at hsize; rw [hmul8, hhb_toInt]; omega), hmul8, hhb_toInt]
  let r0 : Rev_Bits := { data := src, bit_pos := bp }
  have href := rev_refill_no_ub_and_valid r0 fuel
    (by show bp.toInt + 7 ≤ i64MaxInt; omega)
    (by show (bp.toInt + 7) / 8 ≤ (src.size : Int); omega)
    hfuel
  rcases href with ⟨r', href_eq, hd', hbp', _, _, _, hval'⟩
  rw [href_eq]
  simp only [derefMut, result_bind_ok, result_pure_eq]
  refine ⟨r', rfl, hd', ?_, ?_, hval' (by show 0 ≤ bp.toInt; omega)⟩
  · rw [hbp', show r0.bit_pos = bp from rfl, hbp_toInt, hlast_eq, hbz_eq]
  · rw [hbp', show r0.bit_pos = bp from rfl]
    unfold sliceBitAt byteOrZero
    have hdiv : bp.toInt.toNat / 8 = src.size - 1 := by omega
    have hmod : bp.toInt.toNat % 8 = highestBit8 last := by omega
    rw [hdiv, hmod]
    have hlt_src : src.size - 1 < src.size := by omega
    simp only [hlt_src, ↓reduceDIte, ← hlast_eq]
    have hge_pow : 2 ^ highestBit8 last ≤ last.toNat := by
      have : highestBit8 last = 0 + 8 - 1 - natClzAux last.toNat 8 0 := by
        unfold highestBit8; rw [hu8clz]
      rw [this]; exact hclz.2.2.1
    have hlt_pow : last.toNat < 2 ^ (highestBit8 last + 1) := by
      have : highestBit8 last + 1 = 0 + 8 - natClzAux last.toNat 8 0 := by
        unfold highestBit8; rw [hu8clz]; omega
      rw [this]; exact hclz.2.2.2
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    have hq : last.toNat / 2 ^ highestBit8 last = 1 := by
      have hpos : 0 < 2 ^ highestBit8 last := Nat.pow_pos (by omega)
      have h1 : 1 ≤ last.toNat / 2 ^ highestBit8 last :=
        (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : last.toNat / 2 ^ highestBit8 last < 2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.pow_succ, Nat.mul_comm] using hlt_pow)
      omega
    rw [hq]; rfl

-- ============================================================
-- Group D: FSE Table Construction, Real TinyQuery Bug Proofs, and Table Readers
-- ============================================================

private theorem result_bind_assoc {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  cases x <;> rfl

private theorem i64_ofInt_toInt (x : Int) (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (Int64.ofInt x).toInt = x := by
  have hsz : (Int64.size : Int) = 2 ^ 64 := rfl
  rw [Int64.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64_add_toInt_d (a b : I64)
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hsz : (Int64.size : Int) = 2 ^ 64 := rfl
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64_sub_toInt_d (a b : I64)
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  have hsz : (Int64.size : Int) = 2 ^ 64 := rfl
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64_shr1_of_nonneg (a : I64) (ha0 : 0 ≤ a.toInt) :
    (a >>> (1 : I64)).toInt = a.toInt / 2 := by
  have hbv : (a >>> (1 : I64)).toBitVec = BitVec.sshiftRight a.toBitVec 1 := by
    rw [Int64.toBitVec_shiftRight]
    have hs : (1 : I64).toBitVec.smod 64 = BitVec.ofNat 64 1 := by decide
    rw [hs]
    rfl
  rw [← Int64.toInt_toBitVec, hbv, BitVec.toInt_sshiftRight, Int64.toInt_toBitVec]
  rw [Int.shiftRight_eq_div_pow]
  omega

private theorem nat_testBit_false_of_lt {n j : Nat} (h : n < 2 ^ j) : n.testBit j = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  decide

/-- `fse_build_rle` sets `tbl.log = 0` and `tbl.entries[0] = {0, 0, sym}`, producing a valid
    RLE FSE table with zero UB for every `tbl` and every `sym : U8`. -/
theorem fse_build_rle_exact (tbl : FSE_Table) (sym : U8) :
    ∃ tbl' : FSE_Table,
      fse_build_rle (some tbl) sym = .ok (some tbl') ∧
      tbl'.log = (0 : I64) ∧
      tbl'.entries[0]'(Nat.zero_lt_succ 511) = { baseline := (0 : U16), num_bits := (0 : U8), sym := sym } ∧
      fseTableValid tbl' 0 255 := by
  unfold fse_build_rle
  simp only [derefMut, result_bind_ok]
  rw [fixedSetI64_of_lt tbl.entries (0 : I64)
        { baseline := (0 : U16), num_bits := (0 : U8), sym := sym }
        (by decide) (by decide)]
  simp only [result_bind_ok, result_pure_eq]
  refine ⟨{ log := (0 : I64),
            entries := tbl.entries.set (0 : I64).toInt.toNat
              { baseline := (0 : U16), num_bits := (0 : U8), sym := sym } (by decide) },
    rfl, rfl, ?_, ?_⟩
  · simp
  · refine ⟨by decide, rfl, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨by omega, ?_⟩
    simp only [Vector.getElem_set, show (0 : I64).toInt.toNat = 0 by decide, ↓reduceIte]
    refine ⟨by have : sym.toNat < 256 := sym.toFin.isLt; omega, by decide, by decide⟩

/-- `fse_build` cleanly rejects any accuracy log outside `[0, 9]` without modifying `tbl`. -/
theorem fse_build_rejects_bad_log (fuel : Nat) (tbl : FSE_Table) (norm : OdinSlice I16) (log : I64)
    (hbad : log.toInt < 0 ∨ log.toInt > 9) :
    fse_build fuel (some tbl) norm log = .ok (false, some tbl) := by
  unfold fse_build
  have hcond : ((decide (log < (0 : I64))) || (decide (log > (9 : I64)))) = true := by
    rcases hbad with hlt | hgt
    · have h1 : log < (0 : I64) := Int64.lt_iff_toInt_lt.mpr (by exact hlt)
      simp [h1]
    · have h2 : log > (9 : I64) := Int64.lt_iff_toInt_lt.mpr (by
        have h9 : (9 : I64).toInt = 9 := rfl
        omega)
      simp [h2]
  simp only [hcond, ↓reduceIte, result_pure_eq]

/-- Helper for the `log ∈ {1, 3}` even-step bug in `fse_build`:
    whenever `((0 + step) &&& mask) = 0` and `¬ ((0 : I64) > high)`, running the inner
    `rangeLoopNat` `n` times starting at `pos = 0` writes ONLY to `entries[0]`, leaves `pos = 0`,
    and never touches any slot `idx > 0`. -/
private theorem fse_stuck_slot0_loop
    (fuel : Nat) (hfuel : 1 ≤ fuel) (high mask size step : I64) (sym_next : Vector U16 256)
    (symByte : U8)
    (hstep0 : (((0 : I64) + step) &&& mask) = (0 : I64))
    (hnot_hi : ¬ ((0 : I64) > high))
    (body : I64 → (I64 × I64 × I64 × I64 × I64 × Vector U16 256 × Option FSE_Table) →
      Result (LoopStep (I64 × I64 × I64 × I64 × I64 × Vector U16 256 × Option FSE_Table)
        (OdinBool × Option FSE_Table)))
    (hbody : ∀ k tbl_i,
      body k (high, mask, (0 : I64), size, step, sym_next, some tbl_i) = do
        let e0 ← fixedGetI64 tbl_i.entries (0 : I64)
        let entries' ← fixedSetI64 tbl_i.entries (0 : I64) { e0 with sym := symByte }
        let pos' := ((0 : I64) + step) &&& mask
        match ← whileLoop fuel
          (fun st => pure (st.2.2.1 > st.1))
          (fun st => pure (.cont (st.1, st.2.1, (st.2.2.1 + st.2.2.2.2.1) &&& st.2.1,
            st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2)))
          (high, mask, pos', size, step, sym_next, some { tbl_i with entries := entries' }) with
        | .ret r => pure (.ret r)
        | .done d => pure (.cont d)) :
    ∀ (n : Nat) (cur : Int) (tbl_cur : FSE_Table),
      ∃ tbl_out : FSE_Table,
        rangeLoopNat cur n (high, mask, (0 : I64), size, step, sym_next, some tbl_cur) body =
          .ok (.done (high, mask, (0 : I64), size, step, sym_next, some tbl_out)) ∧
        tbl_out.log = tbl_cur.log ∧
        (n > 0 → tbl_out.entries[0].sym = symByte) ∧
        (∀ i (hi : i < 512), i ≠ 0 → tbl_out.entries[i]'hi = tbl_cur.entries[i]'hi) := by
  intro n
  induction n with
  | zero =>
    intro cur tbl_cur
    unfold rangeLoopNat
    exact ⟨tbl_cur, rfl, rfl, fun h => absurd h (by omega), fun _ _ _ => rfl⟩
  | succ m ih =>
    intro cur tbl_cur
    unfold rangeLoopNat
    rw [hbody]
    rw [fixedGetI64_of_lt tbl_cur.entries (0 : I64) (by decide) (by decide), result_bind_ok,
        fixedSetI64_of_lt tbl_cur.entries (0 : I64) _ (by decide) (by decide), result_bind_ok]
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    unfold whileLoop
    simp only [hstep0, hnot_hi, decide_false, Bool.not_false, ↓reduceIte,
               result_pure_eq, result_bind_ok]
    let tbl_next : FSE_Table :=
      { tbl_cur with
        entries := tbl_cur.entries.set (0 : I64).toInt.toNat
          { tbl_cur.entries[(0 : I64).toInt.toNat] with sym := symByte } (by decide) }
    obtain ⟨tbl_out, hloop, hlog, hsym0, hother⟩ := ih (cur + 1) tbl_next
    rw [hloop]
    refine ⟨tbl_out, rfl, hlog, ?_, ?_⟩
    · intro _
      cases m with
      | zero =>
        unfold rangeLoopNat at hloop
        have heq : tbl_out = tbl_next := by
          injection hloop with h1; injection h1 with h2
          have := congrArg (fun x => x.2.2.2.2.2.2) h2
          injection this with h3
          exact h3.symm
        subst heq
        simp [tbl_next]
      | succ _ => exact hsym0 (by omega)
    · intro i hi hne
      rw [hother i hi hne]
      have h0ne : (0 : I64).toInt.toNat ≠ i := by
        have : (0 : I64).toInt.toNat = 0 := rfl; omega
      simp only [tbl_next, Vector.getElem_set, h0ne, ↓reduceIte]

private theorem fse_stuck_slot0_bind_elim {α : Type} {P : Result α → Prop}
    (fuel : Nat) (hfuel : 1 ≤ fuel) (high mask size step : I64) (sym_next : Vector U16 256)
    (symByte : U8) (n : Nat) (cur : Int) (tbl_cur : FSE_Table)
    (hstep0 : (((0 : I64) + step) &&& mask) = (0 : I64))
    (hnot_hi : ¬ ((0 : I64) > high))
    (body : I64 → (I64 × I64 × I64 × I64 × I64 × Vector U16 256 × Option FSE_Table) →
      Result (LoopStep (I64 × I64 × I64 × I64 × I64 × Vector U16 256 × Option FSE_Table)
        (OdinBool × Option FSE_Table)))
    (cont : LoopOut (I64 × I64 × I64 × I64 × I64 × Vector U16 256 × Option FSE_Table)
      (OdinBool × Option FSE_Table) → Result α)
    (hbody : ∀ k tbl_i,
      body k (high, mask, (0 : I64), size, step, sym_next, some tbl_i) = do
        let e0 ← fixedGetI64 tbl_i.entries (0 : I64)
        let entries' ← fixedSetI64 tbl_i.entries (0 : I64) { e0 with sym := symByte }
        let pos' := ((0 : I64) + step) &&& mask
        match ← whileLoop fuel
          (fun st => pure (st.2.2.1 > st.1))
          (fun st => pure (.cont (st.1, st.2.1, (st.2.2.1 + st.2.2.2.2.1) &&& st.2.1,
            st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2)))
          (high, mask, pos', size, step, sym_next, some { tbl_i with entries := entries' }) with
        | .ret r => pure (.ret r)
        | .done d => pure (.cont d))
    (hcont : ∀ tbl_out : FSE_Table,
      tbl_out.log = tbl_cur.log →
      (n > 0 → tbl_out.entries[0].sym = symByte) →
      (∀ i (hi : i < 512), i ≠ 0 → tbl_out.entries[i]'hi = tbl_cur.entries[i]'hi) →
      P (cont (.done (high, mask, (0 : I64), size, step, sym_next, some tbl_out)))) :
    P (rangeLoopNat cur n (high, mask, (0 : I64), size, step, sym_next, some tbl_cur) body >>= cont) := by
  obtain ⟨tbl_out, hloop, hlog, hsym0, hother⟩ :=
    fse_stuck_slot0_loop fuel hfuel high mask size step sym_next symByte hstep0 hnot_hi body hbody n cur tbl_cur
  rw [hloop, result_bind_ok]
  exact hcont tbl_out hlog hsym0 hother

/-- **REAL TINYQUERY BUG (`zstd.odin:196,213`) — Stale Table Corruption for `log = 1`**:
    `fse_build` accepts `log = 1` (`size = 2`), where `step = (size >> 1) + (size >> 3) + 3 = 4`
    is EVEN, so `pos = (pos + step) & 1` stays stuck at `0` on every write.
    Starting from ANY table whose `entries[1].sym = 1` (e.g. reused after a previous block or
    `fse_build_rle`), `fse_build` with `norm = #[1, 1]` and `log = 1` returns `ok = true` while
    silently dropping symbol `0` — BOTH slots `entries[0]` and `entries[1]` emit symbol `1`! -/
theorem fse_build_log1_stale_corruption_bug (fuel : Nat) (tbl : FSE_Table)
    (hfuel : 1 ≤ fuel) (hstale : (tbl.entries[1]'(Nat.succ_lt_succ (Nat.zero_lt_succ 510))).sym = (1 : U8)) :
    ∃ tbl' : FSE_Table,
      fse_build fuel (some tbl) (#[1, 1] : OdinSlice I16) (1 : I64) = .ok (true, some tbl') ∧
      tbl'.log = (1 : I64) ∧
      (tbl'.entries[0]'(Nat.zero_lt_succ 511)).sym = (1 : U8) ∧
      (tbl'.entries[1]'(Nat.succ_lt_succ (Nat.zero_lt_succ 510))).sym = (1 : U8) := by
  unfold fse_build
  have hlog_ok : ¬ (((1 : I64) < (0 : I64)) || ((1 : I64) > (9 : I64))) = true := by decide
  simp only [hlog_ok, Bool.false_eq_true, ↓reduceIte, derefMut, result_bind_ok]
  rw [show i64Shl (1 : I64) (u64ToI64 (i64ToU64 (1 : I64))) = .ok (2 : I64) by decide, result_bind_ok]
  unfold sliceLoop
  have hsz_ok : ¬ (((#[(1 : I16), (1 : I16)] : OdinSlice I16).size : Int) > i64MaxInt) := by decide
  rw [ite_eq_right hsz_ok]
  unfold sliceLoopAux
  simp only [show (0 : Nat) < (#[(1 : I16), (1 : I16)] : OdinSlice I16).size by decide, ↓reduceDIte,
             show (#[(1 : I16), (1 : I16)] : OdinSlice I16)[0] = (1 : I16) from rfl,
             show ((1 : I16) == -(1 : I16)) = false by decide, Bool.false_eq_true, ↓reduceIte,
             show (1 : I16) > (0 : I16) by decide]
  rw [fixedSetI64_of_lt _ (Int64.ofInt (0 : Nat)) (i16ToU16 (1 : I16)) (by decide) (by decide),
      result_bind_ok, result_pure_eq, result_bind_ok]
  unfold sliceLoopAux
  simp only [show (1 : Nat) < (#[(1 : I16), (1 : I16)] : OdinSlice I16).size by decide, ↓reduceDIte,
             show (#[(1 : I16), (1 : I16)] : OdinSlice I16)[1] = (1 : I16) from rfl,
             show ((1 : I16) == -(1 : I16)) = false by decide, Bool.false_eq_true, ↓reduceIte,
             show (1 : I16) > (0 : I16) by decide]
  rw [fixedSetI64_of_lt _ (Int64.ofInt (1 : Nat)) (i16ToU16 (1 : I16)) (by decide) (by decide),
      result_bind_ok, result_pure_eq, result_bind_ok]
  unfold sliceLoopAux
  simp only [show ¬ ((2 : Nat) < (#[(1 : I16), (1 : I16)] : OdinSlice I16).size) by decide,
             ↓reduceDIte, result_bind_ok]
  rw [show i64Shr ((2 : I64)) (1 : I64) = .ok (1 : I64) by decide, result_bind_ok,
      show i64Shr ((2 : I64)) (3 : I64) = .ok (0 : I64) by decide, result_bind_ok]
  -- Loop 2: step = 4 (EVEN!), so both symbols write ONLY to slot 0!
  rw [ite_eq_right hsz_ok]
  simp only [show (0 : Nat) < (#[(1 : I16), (1 : I16)] : OdinSlice I16).size by decide, ↓reduceDIte,
             show (#[(1 : I16), (1 : I16)] : OdinSlice I16)[0] = (1 : I16) from rfl,
             show ¬ ((1 : I16) ≤ (0 : I16)) by decide, ↓reduceIte]
  unfold rangeLoop
  simp only [show (0 : I64).toInt < (i16ToI64 (1 : I16)).toInt by decide, ↓reduceIte,
             show ((i16ToI64 (1 : I16)).toInt - (0 : I64).toInt).toNat = 1 by decide]
  rw [result_bind_assoc, result_bind_assoc]
  apply fse_stuck_slot0_bind_elim (P := fun res => ∃ tbl' : FSE_Table,
      res = .ok (true, some tbl') ∧ tbl'.log = (1 : I64) ∧ tbl'.entries[0].sym = (1 : U8) ∧ tbl'.entries[1].sym = (1 : U8))
    fuel hfuel ((2 : I64) - (1 : I64)) ((2 : I64) - (1 : I64)) (2 : I64)
    (((1 : I64) + (0 : I64)) + (3 : I64)) _ (i64ToU8 (Int64.ofInt (0 : Nat)))
    1 (0 : I64).toInt { tbl with log := (1 : I64) } (by decide) (by decide)
  · intro k tbl_i; rfl
  · intro tbl1 hlog1 _ hother1
    dsimp only
    simp only [result_pure_eq, result_bind_ok]
    rw [result_bind_assoc, result_bind_assoc]
    apply fse_stuck_slot0_bind_elim (P := fun res => ∃ tbl' : FSE_Table,
        res = .ok (true, some tbl') ∧ tbl'.log = (1 : I64) ∧ tbl'.entries[0].sym = (1 : U8) ∧ tbl'.entries[1].sym = (1 : U8))
      fuel hfuel ((2 : I64) - (1 : I64)) ((2 : I64) - (1 : I64)) (2 : I64)
      (((1 : I64) + (0 : I64)) + (3 : I64)) _ (i64ToU8 (Int64.ofInt (1 : Nat)))
      1 (0 : I64).toInt tbl1 (by decide) (by decide)
    · intro k tbl_i; rfl
    · intro tbl2 hlog2 hsym0_2 hother2
      dsimp only
      simp only [result_pure_eq, result_bind_ok,
                 show ((0 : I64) != (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte,
                 show (0 : I64).toInt < (2 : I64).toInt by decide,
                 show ((2 : I64).toInt - (0 : I64).toInt).toNat = 2 by decide]
      unfold rangeLoopNat
      simp only [derefMut, result_bind_ok]
      rw [fixedGetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) (by decide) (by decide), result_bind_ok]
      have hsym0 : (tbl2.entries[(Int64.ofInt (0 : I64).toInt).toInt.toNat]'(by decide)).sym = (1 : U8) := by
        have h0 : (Int64.ofInt (0 : I64).toInt).toInt.toNat = 0 := rfl
        simp only [h0]; exact hsym0_2 (by omega)
      rw [hsym0, fixedGet_of_lt _ (u8ToU64 (1 : U8)) (by decide), result_bind_ok, result_bind_ok,
          fixedSet_of_lt _ (u8ToU64 (1 : U8)) _ (by decide), result_bind_ok]
      have hns0 : (((Vector.replicate 256 (0 : U16)).set (Int64.ofInt (0 : Nat)).toInt.toNat (i16ToU16 (1 : I16)) (by decide)).set
          (Int64.ofInt (1 : Nat)).toInt.toNat (i16ToU16 (1 : I16)) (by decide))[(u8ToU64 (1 : U8)).toNat]'(by decide) = (1 : U16) := by
        simp only [Vector.getElem_set, show (Int64.ofInt (1 : Nat)).toInt.toNat = (u8ToU64 (1 : U8)).toNat by decide, ↓reduceIte]; rfl
      rw [hns0, show highest_bit_u32 (u16ToU32 (1 : U16)) = .ok (0 : I64) by decide, result_bind_ok,
          result_bind_ok,
          fixedSetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) _ (by decide) (by decide), result_bind_ok,
          show i64Shl (u32ToI64 (u16ToU32 (1 : U16))) (u64ToI64 (i64ToU64 ((1 : I64) - (0 : I64)))) = .ok (2 : I64) by decide,
          result_bind_ok,
          fixedGetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) (by decide) (by decide), result_bind_ok,
          fixedSetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) _ (by decide) (by decide), result_bind_ok,
          result_bind_ok]
      unfold rangeLoopNat
      simp only [result_bind_ok]
      rw [fixedGetI64_of_lt _ (Int64.ofInt ((0 : I64).toInt + 1)) (by decide) (by decide), result_bind_ok]
      have hsym1 : ∀ e1 e2 : FSE_Entry,
          ((tbl2.entries.set (Int64.ofInt (0 : I64).toInt).toInt.toNat e1 (by decide)).set
            (Int64.ofInt (0 : I64).toInt).toInt.toNat e2 (by decide))[(Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat]'(by decide) = tbl.entries[1] := by
        intro e1 e2
        simp only [Vector.getElem_set,
          show (Int64.ofInt (0 : I64).toInt).toInt.toNat ≠ (Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat by decide,
          ↓reduceIte]
        have h1 : (Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat = 1 := rfl
        simp only [h1]
        rw [hother2 1 (by omega) (by omega), hother1 1 (by omega) (by omega)]
      rw [hsym1, hstale,
          fixedGet_of_lt _ (u8ToU64 (1 : U8)) (by decide), result_bind_ok, result_bind_ok,
          fixedSet_of_lt _ (u8ToU64 (1 : U8)) _ (by decide), result_bind_ok]
      have hns1 : (((((Vector.replicate 256 (0 : U16)).set (Int64.ofInt (0 : Nat)).toInt.toNat (i16ToU16 (1 : I16)) (by decide)).set
          (Int64.ofInt (1 : Nat)).toInt.toNat (i16ToU16 (1 : I16)) (by decide)).set (u8ToU64 (1 : U8)).toNat ((1 : U16) + (1 : U16)) (by decide))[(u8ToU64 (1 : U8)).toNat]'(by decide)) = (2 : U16) := by
        simp only [Vector.getElem_set, ↓reduceIte]; rfl
      rw [hns1, show highest_bit_u32 (u16ToU32 (2 : U16)) = .ok (1 : I64) by decide, result_bind_ok,
          result_bind_ok,
          fixedSetI64_of_lt _ (Int64.ofInt ((0 : I64).toInt + 1)) _ (by decide) (by decide), result_bind_ok,
          show i64Shl (u32ToI64 (u16ToU32 (2 : U16))) (u64ToI64 (i64ToU64 ((1 : I64) - (1 : I64)))) = .ok (2 : I64) by decide,
          result_bind_ok,
          fixedGetI64_of_lt _ (Int64.ofInt ((0 : I64).toInt + 1)) (by decide) (by decide), result_bind_ok,
          fixedSetI64_of_lt _ (Int64.ofInt ((0 : I64).toInt + 1)) _ (by decide) (by decide), result_bind_ok,
          result_bind_ok]
      unfold rangeLoopNat
      simp only [result_bind_ok, result_pure_eq]
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · exact hlog2.trans hlog1
      · simp only [Vector.getElem_set,
          show (Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat ≠ 0 by decide,
          show (Int64.ofInt (0 : I64).toInt).toInt.toNat = 0 by decide, ↓reduceIte]
        exact hsym0_2 (by omega)
      · simp only [Vector.getElem_set,
          show (Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat = 1 by decide, ↓reduceIte]
        exact hstale

/-- **REAL TINYQUERY BUG (`zstd.odin:196,213`) — Shift-Overflow UB Crash for `log = 1`**:
    With `log = 1` (`size = 2`, even `step = 4`) and `norm = #[0, 2]` on ANY table whose
    `entries[1].sym = 0` (including the fresh zero-initialized `{}` table), slot `1` is never
    written (`pos` stays stuck at `0`), `sym_next[0] = 0`, `highest_bit_u32(0)` wraps to
    `0xFFFFFFFF`, and `i64Shl` hits undefined behavior (`shift left out of range (i64)`)! -/
theorem fse_build_log1_shift_ub_bug (fuel : Nat) (tbl : FSE_Table)
    (hfuel : 1 ≤ fuel) (hslot1 : (tbl.entries[1]'(Nat.succ_lt_succ (Nat.zero_lt_succ 510))).sym = (0 : U8)) :
    fse_build fuel (some tbl) (#[0, 2] : OdinSlice I16) (1 : I64) =
      .ub "shift left out of range (i64)" := by
  unfold fse_build
  have hlog_ok : ¬ (((1 : I64) < (0 : I64)) || ((1 : I64) > (9 : I64))) = true := by decide
  simp only [hlog_ok, Bool.false_eq_true, ↓reduceIte, derefMut, result_bind_ok]
  rw [show i64Shl (1 : I64) (u64ToI64 (i64ToU64 (1 : I64))) = .ok (2 : I64) by decide, result_bind_ok]
  unfold sliceLoop
  have hsz_ok : ¬ (((#[(0 : I16), (2 : I16)] : OdinSlice I16).size : Int) > i64MaxInt) := by decide
  rw [ite_eq_right hsz_ok]
  unfold sliceLoopAux
  simp only [show (0 : Nat) < (#[(0 : I16), (2 : I16)] : OdinSlice I16).size by decide, ↓reduceDIte,
             show (#[(0 : I16), (2 : I16)] : OdinSlice I16)[0] = (0 : I16) from rfl,
             show ((0 : I16) == -(1 : I16)) = false by decide, Bool.false_eq_true, ↓reduceIte,
             show ¬ ((0 : I16) > (0 : I16)) by decide, result_pure_eq, result_bind_ok]
  unfold sliceLoopAux
  simp only [show (1 : Nat) < (#[(0 : I16), (2 : I16)] : OdinSlice I16).size by decide, ↓reduceDIte,
             show (#[(0 : I16), (2 : I16)] : OdinSlice I16)[1] = (2 : I16) from rfl,
             show ((2 : I16) == -(1 : I16)) = false by decide, Bool.false_eq_true, ↓reduceIte,
             show (2 : I16) > (0 : I16) by decide]
  rw [fixedSetI64_of_lt _ (Int64.ofInt (1 : Nat)) (i16ToU16 (2 : I16)) (by decide) (by decide),
      result_bind_ok, result_bind_ok]
  unfold sliceLoopAux
  simp only [show ¬ ((2 : Nat) < (#[(0 : I16), (2 : I16)] : OdinSlice I16).size) by decide,
             ↓reduceDIte, result_bind_ok]
  rw [show i64Shr ((2 : I64)) (1 : I64) = .ok (1 : I64) by decide, result_bind_ok,
      show i64Shr ((2 : I64)) (3 : I64) = .ok (0 : I64) by decide, result_bind_ok]
  rw [ite_eq_right hsz_ok]
  simp only [show ((0 : I16) ≤ (0 : I16)) by decide, ↓reduceIte, result_bind_ok,
             show ¬ ((2 : I16) ≤ (0 : I16)) by decide]
  unfold rangeLoop
  simp only [show (0 : I64).toInt < (i16ToI64 (2 : I16)).toInt by decide, ↓reduceIte,
             show ((i16ToI64 (2 : I16)).toInt - (0 : I64).toInt).toNat = 2 by decide]
  rw [result_bind_assoc, result_bind_assoc]
  apply fse_stuck_slot0_bind_elim (P := fun r => r = .ub "shift left out of range (i64)")
    fuel hfuel ((2 : I64) - (1 : I64)) ((2 : I64) - (1 : I64)) (2 : I64)
    (((1 : I64) + (0 : I64)) + (3 : I64)) _ (i64ToU8 (Int64.ofInt (1 : Nat)))
    2 (0 : I64).toInt { tbl with log := (1 : I64) } (by decide) (by decide)
  · intro k tbl_i; rfl
  · intro tbl1 _ hsym0_1 hother1
    dsimp only
    simp only [result_pure_eq, result_bind_ok,
               show ((0 : I64) != (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte,
               show (0 : I64).toInt < (2 : I64).toInt by decide,
               show ((2 : I64).toInt - (0 : I64).toInt).toNat = 2 by decide]
    unfold rangeLoopNat
    simp only [derefMut, result_bind_ok]
    rw [fixedGetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) (by decide) (by decide), result_bind_ok]
    have hsym0 : (tbl1.entries[(Int64.ofInt (0 : I64).toInt).toInt.toNat]'(by decide)).sym = (1 : U8) := by
      have h0 : (Int64.ofInt (0 : I64).toInt).toInt.toNat = 0 := rfl
      simp only [h0]; exact hsym0_1 (by omega)
    rw [hsym0, fixedGet_of_lt _ (u8ToU64 (1 : U8)) (by decide), result_bind_ok, result_bind_ok,
        fixedSet_of_lt _ (u8ToU64 (1 : U8)) _ (by decide), result_bind_ok]
    have hns0 : ((Vector.replicate 256 (0 : U16)).set (Int64.ofInt (1 : Nat)).toInt.toNat (i16ToU16 (2 : I16)) (by decide))[(u8ToU64 (1 : U8)).toNat]'(by decide) = (2 : U16) := by
      simp only [Vector.getElem_set, show (Int64.ofInt (1 : Nat)).toInt.toNat = (u8ToU64 (1 : U8)).toNat by decide, ↓reduceIte]; rfl
    rw [hns0, show highest_bit_u32 (u16ToU32 (2 : U16)) = .ok (1 : I64) by decide, result_bind_ok,
        result_bind_ok,
        fixedSetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) _ (by decide) (by decide), result_bind_ok,
        show i64Shl (u32ToI64 (u16ToU32 (2 : U16))) (u64ToI64 (i64ToU64 ((1 : I64) - (1 : I64)))) = .ok (2 : I64) by decide,
        result_bind_ok,
        fixedGetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) (by decide) (by decide), result_bind_ok,
        fixedSetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) _ (by decide) (by decide), result_bind_ok,
        result_bind_ok]
    unfold rangeLoopNat
    simp only [result_bind_ok]
    rw [fixedGetI64_of_lt _ (Int64.ofInt ((0 : I64).toInt + 1)) (by decide) (by decide), result_bind_ok]
    have hsym1 : ∀ e1 e2 : FSE_Entry,
        ((tbl1.entries.set (Int64.ofInt (0 : I64).toInt).toInt.toNat e1 (by decide)).set
          (Int64.ofInt (0 : I64).toInt).toInt.toNat e2 (by decide))[(Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat]'(by decide) = tbl.entries[1] := by
      intro e1 e2
      simp only [Vector.getElem_set,
        show (Int64.ofInt (0 : I64).toInt).toInt.toNat ≠ (Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat by decide,
        ↓reduceIte]
      have h1 : (Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat = 1 := rfl
      simp only [h1]
      exact hother1 1 (by omega) (by omega)
    rw [hsym1, hslot1,
        fixedGet_of_lt _ (u8ToU64 (0 : U8)) (by decide), result_bind_ok, result_bind_ok,
        fixedSet_of_lt _ (u8ToU64 (0 : U8)) _ (by decide), result_bind_ok]
    have hns1 : (((Vector.replicate 256 (0 : U16)).set (Int64.ofInt (1 : Nat)).toInt.toNat (i16ToU16 (2 : I16)) (by decide)).set (u8ToU64 (1 : U8)).toNat ((2 : U16) + (1 : U16)) (by decide))[(u8ToU64 (0 : U8)).toNat]'(by decide) = (0 : U16) := by
      simp only [Vector.getElem_set, Vector.getElem_replicate,
        show (u8ToU64 (1 : U8)).toNat ≠ (u8ToU64 (0 : U8)).toNat by decide,
        show (Int64.ofInt (1 : Nat)).toInt.toNat ≠ (u8ToU64 (0 : U8)).toNat by decide, ↓reduceIte]
    rw [hns1, show highest_bit_u32 (u16ToU32 (0 : U16)) = .ok (4294967295 : I64) by decide, result_bind_ok,
        result_bind_ok,
        fixedSetI64_of_lt _ (Int64.ofInt ((0 : I64).toInt + 1)) _ (by decide) (by decide), result_bind_ok]
    rw [show i64Shl (u32ToI64 (u16ToU32 (0 : U16))) (u64ToI64 (i64ToU64 ((1 : I64) - (4294967295 : I64)))) =
        .ub "shift left out of range (i64)" by decide]
    rfl

/-- **REAL TINYQUERY BUG (`zstd.odin:196,213`) — Shift-Overflow UB Crash for `log = 3`**:
    With `log = 3` (`size = 8`), `step = (8 >> 1) + (8 >> 3) + 3 = 8` is a multiple of `size`,
    so `pos = (pos + step) & 7` stays stuck at `0` on ALL 8 writes! With `norm = #[0, 8]` on ANY
    table whose `entries[1].sym = 0`, `fse_build` passes `if pos != 0` and immediately hits
    `.ub "shift left out of range (i64)"` at `i = 1`! -/
theorem fse_build_log3_shift_ub_bug (fuel : Nat) (tbl : FSE_Table)
    (hfuel : 1 ≤ fuel) (hslot1 : (tbl.entries[1]'(Nat.succ_lt_succ (Nat.zero_lt_succ 510))).sym = (0 : U8)) :
    fse_build fuel (some tbl) (#[0, 8] : OdinSlice I16) (3 : I64) =
      .ub "shift left out of range (i64)" := by
  unfold fse_build
  have hlog_ok : ¬ (((3 : I64) < (0 : I64)) || ((3 : I64) > (9 : I64))) = true := by decide
  simp only [hlog_ok, Bool.false_eq_true, ↓reduceIte, derefMut, result_bind_ok]
  rw [show i64Shl (1 : I64) (u64ToI64 (i64ToU64 (3 : I64))) = .ok (8 : I64) by decide, result_bind_ok]
  unfold sliceLoop
  have hsz_ok : ¬ (((#[(0 : I16), (8 : I16)] : OdinSlice I16).size : Int) > i64MaxInt) := by decide
  rw [ite_eq_right hsz_ok]
  unfold sliceLoopAux
  simp only [show (0 : Nat) < (#[(0 : I16), (8 : I16)] : OdinSlice I16).size by decide, ↓reduceDIte,
             show (#[(0 : I16), (8 : I16)] : OdinSlice I16)[0] = (0 : I16) from rfl,
             show ((0 : I16) == -(1 : I16)) = false by decide, Bool.false_eq_true, ↓reduceIte,
             show ¬ ((0 : I16) > (0 : I16)) by decide, result_pure_eq, result_bind_ok]
  unfold sliceLoopAux
  simp only [show (1 : Nat) < (#[(0 : I16), (8 : I16)] : OdinSlice I16).size by decide, ↓reduceDIte,
             show (#[(0 : I16), (8 : I16)] : OdinSlice I16)[1] = (8 : I16) from rfl,
             show ((8 : I16) == -(1 : I16)) = false by decide, Bool.false_eq_true, ↓reduceIte,
             show (8 : I16) > (0 : I16) by decide]
  rw [fixedSetI64_of_lt _ (Int64.ofInt (1 : Nat)) (i16ToU16 (8 : I16)) (by decide) (by decide),
      result_bind_ok, result_bind_ok]
  unfold sliceLoopAux
  simp only [show ¬ ((2 : Nat) < (#[(0 : I16), (8 : I16)] : OdinSlice I16).size) by decide,
             ↓reduceDIte, result_bind_ok]
  rw [show i64Shr ((8 : I64)) (1 : I64) = .ok (4 : I64) by decide, result_bind_ok,
      show i64Shr ((8 : I64)) (3 : I64) = .ok (1 : I64) by decide, result_bind_ok]
  rw [ite_eq_right hsz_ok]
  simp only [show ((0 : I16) ≤ (0 : I16)) by decide, ↓reduceIte, result_bind_ok,
             show ¬ ((8 : I16) ≤ (0 : I16)) by decide]
  unfold rangeLoop
  simp only [show (0 : I64).toInt < (i16ToI64 (8 : I16)).toInt by decide, ↓reduceIte,
             show ((i16ToI64 (8 : I16)).toInt - (0 : I64).toInt).toNat = 8 by decide]
  rw [result_bind_assoc, result_bind_assoc]
  apply fse_stuck_slot0_bind_elim (P := fun r => r = .ub "shift left out of range (i64)")
    fuel hfuel ((8 : I64) - (1 : I64)) ((8 : I64) - (1 : I64)) (8 : I64)
    (((4 : I64) + (1 : I64)) + (3 : I64)) _ (i64ToU8 (Int64.ofInt (1 : Nat)))
    8 (0 : I64).toInt { tbl with log := (3 : I64) } (by decide) (by decide)
  · intro k tbl_i; rfl
  · intro tbl1 _ hsym0_1 hother1
    dsimp only
    simp only [result_pure_eq, result_bind_ok,
               show ((0 : I64) != (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte,
               show (0 : I64).toInt < (8 : I64).toInt by decide,
               show ((8 : I64).toInt - (0 : I64).toInt).toNat = 8 by decide]
    unfold rangeLoopNat
    simp only [derefMut, result_bind_ok]
    rw [fixedGetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) (by decide) (by decide), result_bind_ok]
    have hsym0 : (tbl1.entries[(Int64.ofInt (0 : I64).toInt).toInt.toNat]'(by decide)).sym = (1 : U8) := by
      have h0 : (Int64.ofInt (0 : I64).toInt).toInt.toNat = 0 := rfl
      simp only [h0]; exact hsym0_1 (by omega)
    rw [hsym0, fixedGet_of_lt _ (u8ToU64 (1 : U8)) (by decide), result_bind_ok, result_bind_ok,
        fixedSet_of_lt _ (u8ToU64 (1 : U8)) _ (by decide), result_bind_ok]
    have hns0 : ((Vector.replicate 256 (0 : U16)).set (Int64.ofInt (1 : Nat)).toInt.toNat (i16ToU16 (8 : I16)) (by decide))[(u8ToU64 (1 : U8)).toNat]'(by decide) = (8 : U16) := by
      simp only [Vector.getElem_set, show (Int64.ofInt (1 : Nat)).toInt.toNat = (u8ToU64 (1 : U8)).toNat by decide, ↓reduceIte]; rfl
    rw [hns0, show highest_bit_u32 (u16ToU32 (8 : U16)) = .ok (3 : I64) by decide, result_bind_ok,
        result_bind_ok,
        fixedSetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) _ (by decide) (by decide), result_bind_ok,
        show i64Shl (u32ToI64 (u16ToU32 (8 : U16))) (u64ToI64 (i64ToU64 ((3 : I64) - (3 : I64)))) = .ok (8 : I64) by decide,
        result_bind_ok,
        fixedGetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) (by decide) (by decide), result_bind_ok,
        fixedSetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) _ (by decide) (by decide), result_bind_ok,
        result_bind_ok]
    unfold rangeLoopNat
    simp only [result_bind_ok]
    rw [fixedGetI64_of_lt _ (Int64.ofInt ((0 : I64).toInt + 1)) (by decide) (by decide), result_bind_ok]
    have hsym1 : ∀ e1 e2 : FSE_Entry,
        ((tbl1.entries.set (Int64.ofInt (0 : I64).toInt).toInt.toNat e1 (by decide)).set
          (Int64.ofInt (0 : I64).toInt).toInt.toNat e2 (by decide))[(Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat]'(by decide) = tbl.entries[1] := by
      intro e1 e2
      simp only [Vector.getElem_set,
        show (Int64.ofInt (0 : I64).toInt).toInt.toNat ≠ (Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat by decide,
        ↓reduceIte]
      have h1 : (Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat = 1 := rfl
      simp only [h1]
      exact hother1 1 (by omega) (by omega)
    rw [hsym1, hslot1,
        fixedGet_of_lt _ (u8ToU64 (0 : U8)) (by decide), result_bind_ok, result_bind_ok,
        fixedSet_of_lt _ (u8ToU64 (0 : U8)) _ (by decide), result_bind_ok]
    have hns1 : (((Vector.replicate 256 (0 : U16)).set (Int64.ofInt (1 : Nat)).toInt.toNat (i16ToU16 (8 : I16)) (by decide)).set (u8ToU64 (1 : U8)).toNat ((8 : U16) + (1 : U16)) (by decide))[(u8ToU64 (0 : U8)).toNat]'(by decide) = (0 : U16) := by
      simp only [Vector.getElem_set, Vector.getElem_replicate,
        show (u8ToU64 (1 : U8)).toNat ≠ (u8ToU64 (0 : U8)).toNat by decide,
        show (Int64.ofInt (1 : Nat)).toInt.toNat ≠ (u8ToU64 (0 : U8)).toNat by decide, ↓reduceIte]
    rw [hns1, show highest_bit_u32 (u16ToU32 (0 : U16)) = .ok (4294967295 : I64) by decide, result_bind_ok,
        result_bind_ok,
        fixedSetI64_of_lt _ (Int64.ofInt ((0 : I64).toInt + 1)) _ (by decide) (by decide), result_bind_ok]
    rw [show i64Shl (u32ToI64 (u16ToU32 (0 : U16))) (u64ToI64 (i64ToU64 ((3 : I64) - (4294967295 : I64)))) =
        .ub "shift left out of range (i64)" by decide]
    rfl

/-- `fse_read_table` cleanly rejects an empty source slice without UB. -/
theorem fse_read_table_rejects_empty (fuel : Nat) (tbl : FSE_Table) (max_sym max_log : I64) :
    fse_read_table fuel (#[] : OdinSlice U8) (some tbl) max_sym max_log =
      .ok (((0 : I64), false), some tbl) := by
  unfold fse_read_table sliceLen
  have h : ¬ (((#[] : OdinSlice U8).size : Int) > i64MaxInt) := by decide
  simp only [h, ↓reduceIte, result_bind_ok, result_pure_eq]
  simp

/-- `fse_read_table` cleanly rejects any non-empty header whose 4-bit accuracy log (`(src[0] & 15) + 5`)
    exceeds `max_log` without UB or modifying `tbl`. -/
theorem fse_read_table_rejects_overlog (fuel : Nat) (src : OdinSlice U8) (tbl : FSE_Table)
    (max_sym max_log : I64)
    (hfuel : 9 ≤ fuel)
    (hne : 0 < src.size) (hsize : (src.size : Int) ≤ i64MaxInt / 8)
    (hover : ((src[0]'hne).toNat % 16 : Int) + 5 > max_log.toInt) :
    fse_read_table fuel src (some tbl) max_sym max_log =
      .ok (((0 : I64), false), some tbl) := by
  unfold fse_read_table sliceLen
  have hmax : i64MaxInt = 9223372036854775807 := rfl
  have hlen_ok : ¬ ((src.size : Int) > i64MaxInt) := by omega
  have hlen_toInt : (Int64.ofInt (src.size : Int)).toInt = (src.size : Int) :=
    i64_ofInt_toInt (src.size : Int) (by omega) (by omega)
  have hne0 : (Int64.ofInt (src.size : Int) == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg Int64.toInt heq
    rw [hlen_toInt] at this
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  simp only [hlen_ok, ↓reduceIte, result_bind_ok, hne0, Bool.false_eq_true]
  obtain ⟨v, hf_eq, hv_bits⟩ := fwd_peek_exact { data := src, bit_pos := (0 : I64) } (4 : I64) fuel
    (by dsimp only; omega) (by dsimp only; decide) (by dsimp only; rw [show (0 : I64).toInt = 0 from rfl]; omega)
    (by decide) (by decide) hfuel
  rw [hf_eq, result_bind_ok]
  simp only [derefMut, result_bind_ok]
  have hv_mod : v.toNat = (src[0]'hne).toNat % 16 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj32 : j < 32
    · rw [hv_bits j hj32]
      have h4n : (4 : I64).toInt.toNat = 4 := rfl
      have h0n : (0 : I64).toInt.toNat = 0 := rfl
      rw [h4n, h0n]
      by_cases hj4 : j < 4
      · simp only [hj4, decide_true, Bool.true_and, Nat.zero_add]
        unfold sliceBitAt byteOrZero
        have hdiv : j / 8 = 0 := by omega
        simp only [hdiv, hne, ↓reduceDIte, show j % 8 = j by omega]
        rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
        simp [hj4]
      · simp only [hj4, decide_false, Bool.false_and]
        have hlt16 : (src[0]'hne).toNat % 16 < 2 ^ j := by
          have h1 : (src[0]'hne).toNat % 16 < 2 ^ 4 := Nat.mod_lt _ (by omega)
          have h2 : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact (nat_testBit_false_of_lt hlt16).symm
    · have hv_lt : v.toNat < 2 ^ j := by
        have h1 : v.toNat < 2 ^ 32 := v.toFin.isLt
        have h2 : 2 ^ 32 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hm_lt : (src[0]'hne).toNat % 16 < 2 ^ j := by
        have h1 : (src[0]'hne).toNat % 16 < 2 ^ 4 := Nat.mod_lt _ (by omega)
        have h2 : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [nat_testBit_false_of_lt hv_lt, nat_testBit_false_of_lt hm_lt]
  have hv_toInt : (u32ToI64 v).toInt = (v.toNat : Int) := by
    unfold u32ToI64
    change (Int64.ofInt (v.toNat : Int)).toInt = _
    have hv32 : v.toNat < 2 ^ 32 := v.toFin.isLt
    exact i64_ofInt_toInt (v.toNat : Int) (by omega) (by omega)
  have hlog_toInt : (u32ToI64 v + (5 : I64)).toInt = ((src[0]'hne).toNat % 16 : Int) + 5 := by
    have h5 : (5 : I64).toInt = 5 := rfl
    rw [i64_add_toInt_d _ _ (by rw [hv_toInt, hv_mod, h5]; omega) (by rw [hv_toInt, hv_mod, h5]; omega),
        hv_toInt, hv_mod, h5]
    omega
  have hgt : u32ToI64 v + (5 : I64) > max_log := by
    rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hlog_toInt]; omega
  simp only [hgt, ↓reduceIte, result_pure_eq]

/-- `huff_read_table` cleanly rejects an empty source slice without UB. -/
theorem huff_read_table_rejects_empty (fuel : Nat) (h : Huff_Table) :
    huff_read_table fuel (#[] : OdinSlice U8) (some h) = .ok (((0 : I64), false), some h) := by
  unfold huff_read_table sliceLen
  have hlen : ¬ (((#[] : OdinSlice U8).size : Int) > i64MaxInt) := by decide
  simp only [hlen, ↓reduceIte, result_bind_ok, result_pure_eq]
  simp

/-- `huff_read_table` cleanly rejects any truncated direct-representation header (`src[0] ≥ 128`,
    `src.size < 1 + (src[0] - 127 + 1) / 2`) without UB or modifying `h`. -/
theorem huff_read_table_rejects_truncated_direct (fuel : Nat) (src : OdinSlice U8) (h : Huff_Table)
    (hne : 0 < src.size) (hsize : (src.size : Int) ≤ i64MaxInt)
    (hdir : 128 ≤ (src[0]'hne).toNat)
    (htrunc : src.size < 1 + ((src[0]'hne).toNat - 127 + 1) / 2) :
    huff_read_table fuel src (some h) = .ok (((0 : I64), false), some h) := by
  unfold huff_read_table sliceLen
  have hmax : i64MaxInt = 9223372036854775807 := rfl
  have hlen_ok : ¬ ((src.size : Int) > i64MaxInt) := by omega
  have hlen_toInt : (Int64.ofInt (src.size : Int)).toInt = (src.size : Int) :=
    i64_ofInt_toInt (src.size : Int) (by omega) (by omega)
  have hne0 : (Int64.ofInt (src.size : Int) == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg Int64.toInt heq
    rw [hlen_toInt] at this
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  simp only [hlen_ok, ↓reduceIte, result_bind_ok, hne0, Bool.false_eq_true]
  unfold sliceGet
  have h0neg : ¬ ((0 : I64).toInt < 0) := by decide
  have h0lt : (0 : I64).toInt.toNat < src.size := by change 0 < src.size; exact hne
  simp only [h0neg, h0lt, ↓reduceDIte, result_bind_ok]
  have hlt256 : (src[0]'hne).toNat < 256 := (src[0]'hne).toFin.isLt
  have hb_toInt : (u8ToI64 (src[0]'hne)).toInt = ((src[0]'hne).toNat : Int) := by
    unfold u8ToI64
    change (Int64.ofInt ((src[0]'hne).toNat : Int)).toInt = _
    exact i64_ofInt_toInt ((src[0]'hne).toNat : Int) (by omega) (by omega)
  have hb_ge128 : u8ToI64 (src[0]'hne) ≥ (128 : I64) := by
    rw [ge_iff_le, Int64.le_iff_toInt_le, hb_toInt]
    have h128 : (128 : I64).toInt = 128 := rfl
    omega
  simp only [show (0 : I64).toInt.toNat = 0 from rfl, hb_ge128, ↓reduceIte]
  have hns_toInt : (u8ToI64 (src[0]'hne) - (127 : I64)).toInt = ((src[0]'hne).toNat : Int) - 127 := by
    have h127 : (127 : I64).toInt = 127 := rfl
    rw [i64_sub_toInt_d _ _ (by rw [hb_toInt, h127]; omega) (by rw [hb_toInt, h127]; omega), hb_toInt, h127]
  have hns1_toInt : ((u8ToI64 (src[0]'hne) - (127 : I64)) + (1 : I64)).toInt =
      ((src[0]'hne).toNat : Int) - 127 + 1 := by
    have h1 : (1 : I64).toInt = 1 := rfl
    rw [i64_add_toInt_d _ _ (by rw [hns_toInt, h1]; omega) (by rw [hns_toInt, h1]; omega), hns_toInt, h1]
  have hshr_ok : i64Shr ((u8ToI64 (src[0]'hne) - (127 : I64)) + (1 : I64)) (1 : I64) =
      .ok (((u8ToI64 (src[0]'hne) - (127 : I64)) + (1 : I64)) >>> (1 : I64)) := by
    unfold i64Shr; rfl
  rw [hshr_ok, result_bind_ok]
  have hnb_toInt : (((u8ToI64 (src[0]'hne) - (127 : I64)) + (1 : I64)) >>> (1 : I64)).toInt =
      (((src[0]'hne).toNat - 127 + 1) / 2 : Int) := by
    rw [i64_shr1_of_nonneg _ (by rw [hns1_toInt]; omega), hns1_toInt]
  have hneed_toInt : ((1 : I64) + (((u8ToI64 (src[0]'hne) - (127 : I64)) + (1 : I64)) >>> (1 : I64))).toInt =
      1 + (((src[0]'hne).toNat - 127 + 1) / 2 : Int) := by
    have h1 : (1 : I64).toInt = 1 := rfl
    rw [i64_add_toInt_d _ _ (by rw [h1, hnb_toInt]; omega) (by rw [h1, hnb_toInt]; omega), h1, hnb_toInt]
    omega
  have hgt : (1 : I64) + (((u8ToI64 (src[0]'hne) - (127 : I64)) + (1 : I64)) >>> (1 : I64)) >
      Int64.ofInt (src.size : Int) := by
    rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hneed_toInt, hlen_toInt]; omega
  simp only [hgt, ↓reduceIte, result_pure_eq]

/-- `huff_read_table` cleanly rejects any truncated FSE-compressed header (`src[0] < 128`,
    `src.size < 1 + src[0]`) without UB or modifying `h`. -/
theorem huff_read_table_rejects_truncated_fse (fuel : Nat) (src : OdinSlice U8) (h : Huff_Table)
    (hne : 0 < src.size) (hsize : (src.size : Int) ≤ i64MaxInt)
    (hfse : (src[0]'hne).toNat < 128)
    (htrunc : src.size < 1 + (src[0]'hne).toNat) :
    huff_read_table fuel src (some h) = .ok (((0 : I64), false), some h) := by
  unfold huff_read_table sliceLen
  have hmax : i64MaxInt = 9223372036854775807 := rfl
  have hlen_ok : ¬ ((src.size : Int) > i64MaxInt) := by omega
  have hlen_toInt : (Int64.ofInt (src.size : Int)).toInt = (src.size : Int) :=
    i64_ofInt_toInt (src.size : Int) (by omega) (by omega)
  have hne0 : (Int64.ofInt (src.size : Int) == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg Int64.toInt heq
    rw [hlen_toInt] at this
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  simp only [hlen_ok, ↓reduceIte, result_bind_ok, hne0, Bool.false_eq_true]
  unfold sliceGet
  have h0neg : ¬ ((0 : I64).toInt < 0) := by decide
  have h0lt : (0 : I64).toInt.toNat < src.size := by change 0 < src.size; exact hne
  simp only [h0neg, h0lt, ↓reduceDIte, result_bind_ok]
  have hb_toInt : (u8ToI64 (src[0]'hne)).toInt = ((src[0]'hne).toNat : Int) := by
    unfold u8ToI64
    change (Int64.ofInt ((src[0]'hne).toNat : Int)).toInt = _
    exact i64_ofInt_toInt ((src[0]'hne).toNat : Int) (by omega) (by omega)
  have hb_lt128 : ¬ (u8ToI64 (src[0]'hne) ≥ (128 : I64)) := by
    rw [ge_iff_le, Int64.le_iff_toInt_le, hb_toInt]
    have h128 : (128 : I64).toInt = 128 := rfl
    omega
  simp only [show (0 : I64).toInt.toNat = 0 from rfl, hb_lt128, ↓reduceIte]
  have hneed_toInt : ((1 : I64) + u8ToI64 (src[0]'hne)).toInt = 1 + ((src[0]'hne).toNat : Int) := by
    have h1 : (1 : I64).toInt = 1 := rfl
    rw [i64_add_toInt_d _ _ (by rw [h1, hb_toInt]; omega) (by rw [h1, hb_toInt]; omega), h1, hb_toInt]
    omega
  have hgt : (1 : I64) + u8ToI64 (src[0]'hne) > Int64.ofInt (src.size : Int) := by
    rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hneed_toInt, hlen_toInt]; omega
  simp only [hgt, ↓reduceIte, result_pure_eq]

-- ============================================================
-- Group E: Universal Huffman Builder (`huff_build`), Kraft Soundness/Completeness,
-- `#no_bounds_check` Safety, and RFC 8878 Direct Table Vectors
-- ============================================================

private theorem u64ToI64_toInt_of_lt {x : U64} (hx : x.toNat < 2 ^ 63) :
    (u64ToI64 x).toInt = ↑x.toNat := by
  have hnat : (u64ToI64 x).toBitVec.toNat = x.toNat := rfl
  change (u64ToI64 x).toBitVec.toInt = ↑x.toNat
  rw [BitVec.toInt_eq_toNat_cond, hnat]
  simp only [show 2 * x.toNat < 2 ^ 64 by omega, ↓reduceIte]


private theorem i64ToU8_toNat_of_range {x : I64} (h0 : 0 ≤ x.toInt) (h256 : x.toInt < 256) :
    (i64ToU8 x).toNat = x.toInt.toNat := by
  have h1 : (i64ToU8 x).toNat = (i64ToU64 x).toNat % 256 := rfl
  rw [h1, i64ToU64_toNat_of_nonneg h0]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u32Shl_one_of_lt {s : U32} (hs : s.toNat < 32) :
    u32Shl (1 : U32) s = .ok ((1 : U32) <<< s) ∧ ((1 : U32) <<< s).toNat = 2 ^ s.toNat := by
  constructor
  · unfold u32Shl
    have h : ¬ (s.toNat ≥ 32) := by omega
    simp only [h, ↓reduceIte]
  · rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hs]
    have h1 : (1 : U32).toNat = 1 := rfl
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hs)

private theorem i64Shl_of_nonneg {a s : I64} (ha0 : 0 ≤ a.toInt) (hs0 : 0 ≤ s.toInt)
    (hs64 : s.toInt < 64) (hbound : a.toInt * ((2 ^ s.toInt.toNat : Nat) : Int) < 2 ^ 63) :
    i64Shl a s = .ok (a <<< s) ∧ (a <<< s).toInt = a.toInt * ((2 ^ s.toInt.toNat : Nat) : Int) := by
  constructor
  · unfold i64Shl
    have h1 : ¬ (s.toInt < 0) := by omega
    have h2 : ¬ (s.toInt ≥ 64) := by omega
    simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hof : Int64.ofInt s.toInt = s := Int64.toInt_inj.mp (i64_ofInt_toInt_of_bounds hs0 (by unfold i64MaxInt; omega))
    rw [hof]
  · have hs_nat : s.toBitVec.toNat = s.toInt.toNat := by
      have h1 : s.toUInt64.toNat = s.toBitVec.toNat := by rw [← UInt64.toNat_toBitVec]; rfl
      rw [← h1]; exact i64ToU64_toNat_of_nonneg hs0
    have ha_nat : a.toBitVec.toNat = a.toInt.toNat := by
      have h1 : a.toUInt64.toNat = a.toBitVec.toNat := by rw [← UInt64.toNat_toBitVec]; rfl
      rw [← h1]; exact i64ToU64_toNat_of_nonneg ha0
    have hs_smod_toInt : (s.toBitVec.smod 64).toInt = s.toInt := by
      rw [BitVec.toInt_smod]
      have h64 : (64 : BitVec 64).toInt = 64 := rfl
      rw [h64]; change s.toInt.fmod 64 = s.toInt
      exact Int.fmod_eq_of_lt hs0 hs64
    have hs_smod_nat : (s.toBitVec.smod 64).toNat = s.toInt.toNat := by
      rw [BitVec.toInt_eq_toNat_cond] at hs_smod_toInt
      by_cases hlt : 2 * (s.toBitVec.smod 64).toNat < 2 ^ 64
      · simp only [hlt, ↓reduceIte] at hs_smod_toInt; omega
      · exfalso
        simp only [hlt, ↓reduceIte] at hs_smod_toInt
        have := (s.toBitVec.smod 64).isLt; omega
    have hprod_bound : a.toInt.toNat * 2 ^ s.toInt.toNat < 2 ^ 63 := by
      have ha_eq : (a.toInt.toNat : Int) = a.toInt := Int.toNat_of_nonneg ha0
      have hcast : ((a.toInt.toNat * 2 ^ s.toInt.toNat : Nat) : Int) = a.toInt * ((2 ^ s.toInt.toNat : Nat) : Int) := by
        rw [Int.natCast_mul, ha_eq]
      omega
    have hnat : (a <<< s).toBitVec.toNat = a.toInt.toNat * 2 ^ s.toInt.toNat := by
      rw [Int64.toBitVec_shiftLeft]
      change (a.toBitVec <<< (s.toBitVec.smod 64).toNat).toNat = _
      rw [BitVec.toNat_shiftLeft, ha_nat, hs_smod_nat, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    change (a <<< s).toBitVec.toInt = a.toInt * ((2 ^ s.toInt.toNat : Nat) : Int)
    rw [BitVec.toInt_eq_toNat_cond, hnat]
    have hlt2 : 2 * (a.toInt.toNat * 2 ^ s.toInt.toNat) < 2 ^ 64 := by omega
    simp only [hlt2, ↓reduceIte]
    rw [Int.natCast_mul, Int.toNat_of_nonneg ha0]

private theorem u32_pow2_of_and_sub_eq_zero {x : U32} (hx : x ≠ (0 : U32))
    (hand : (x &&& (x - (1 : U32))) = (0 : U32)) :
    x.toNat = 2 ^ (u32Log2 x).toNat := by
  obtain ⟨r, hr_eq, hr0, hr31, hge, hlt⟩ := highest_bit_u32_spec x hx
  have hr_nat : r.toInt.toNat = (u32Log2 x).toNat := by
    have heq : r = u32ToI64 (u32Log2 x) := Result.ok.inj hr_eq.symm
    subst heq
    have hxlt : (u32Log2 x).toNat < 2 ^ 32 := (u32Log2 x).toFin.isLt
    have hto : (u32ToI64 (u32Log2 x)).toInt = ↑(u32Log2 x).toNat := by
      have hnat : (u32ToI64 (u32Log2 x)).toBitVec.toNat = (u32Log2 x).toNat := by
        show (u32Log2 x).toNat % 2 ^ 64 = (u32Log2 x).toNat
        exact Nat.mod_eq_of_lt (by omega)
      change (u32ToI64 (u32Log2 x)).toBitVec.toInt = _
      rw [BitVec.toInt_eq_toNat_cond, hnat]
      simp only [show 2 * (u32Log2 x).toNat < 2 ^ 64 by omega, ↓reduceIte]
    rw [hto]; exact Int.toNat_natCast _
  rw [← hr_nat]
  by_cases heq : x.toNat = 2 ^ r.toInt.toNat
  · exact heq
  · exfalso
    have hgt : 2 ^ r.toInt.toNat < x.toNat := by omega
    have hxpos : 1 ≤ x.toNat := by have := Nat.one_le_two_pow (n := r.toInt.toNat); omega
    have hsub : (x - (1 : U32)).toNat = x.toNat - 1 := by
      have hle : (1 : U32) ≤ x := by rw [UInt32.le_iff_toNat_le]; exact hxpos
      rw [UInt32.toNat_sub_of_le _ _ hle]; rfl
    have hpos : 0 < 2 ^ r.toInt.toNat := Nat.pow_pos (by omega)
    have hdiv_x : x.toNat / 2 ^ r.toInt.toNat = 1 := by
      have h1 : 1 ≤ x.toNat / 2 ^ r.toInt.toNat := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : x.toNat / 2 ^ r.toInt.toNat < 2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.pow_succ, Nat.mul_comm] using hlt)
      omega
    have hdiv_xm1 : (x.toNat - 1) / 2 ^ r.toInt.toNat = 1 := by
      have h1 : 1 ≤ (x.toNat - 1) / 2 ^ r.toInt.toNat := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : (x.toNat - 1) / 2 ^ r.toInt.toNat < 2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by
          have : x.toNat - 1 < 2 ^ (r.toInt.toNat + 1) := by omega
          simpa [Nat.pow_succ, Nat.mul_comm] using this)
      omega
    have hbx : Nat.testBit x.toNat r.toInt.toNat = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_x]; rfl
    have hbxm1 : Nat.testBit (x - (1 : U32)).toNat r.toInt.toNat = true := by
      rw [hsub, Nat.testBit_eq_decide_div_mod_eq, hdiv_xm1]; rfl
    have hband : Nat.testBit (x &&& (x - (1 : U32))).toNat r.toInt.toNat = true := by
      rw [UInt32.toNat_and, Nat.testBit_and, hbx, hbxm1]; rfl
    rw [hand] at hband
    have h0 : Nat.testBit (0 : U32).toNat r.toInt.toNat = false := Nat.zero_testBit _
    rw [h0] at hband
    exact Bool.false_ne_true hband

private theorem u32_and_sub_eq_zero_of_pow2 {x : U32} {k : Nat}
    (hx : x.toNat = 2 ^ k) :
    (x &&& (x - (1 : U32))) = (0 : U32) := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (x &&& (x - (1 : U32))).toNat = (0 : U32).toNat
  apply Nat.eq_of_testBit_eq
  intro j
  rw [UInt32.toNat_and, Nat.testBit_and]
  have h0 : (0 : U32).toNat.testBit j = false := Nat.zero_testBit j
  rw [h0]
  have h1le : (1 : U32) ≤ x := by
    rw [UInt32.le_iff_toNat_le, hx]; exact Nat.one_le_two_pow
  have hsub : (x - (1 : U32)).toNat = 2 ^ k - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ h1le, hx]; rfl
  rw [hx, hsub, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hjk : k = j
  · subst hjk; simp
  · simp [hjk]

-- Pure arithmetic facts linking weightSumAux and rankCountAux

private def rankWeightedSum (weights : OdinSlice U8) (k : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => rankWeightedSum weights k r + rankCountAux weights (r + 1) k * 2 ^ r

private theorem rankCountAux_le (weights : OdinSlice U8) (r : Nat) :
    ∀ k, rankCountAux weights r k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold rankCountAux
    have ih := rankCountAux_le weights r k
    by_cases h : k < weights.size
    · simp only [h, ↓reduceDIte]
      by_cases heq : ((weights[k]'h).toNat == r) = true
      · simp only [heq, ↓reduceIte]; omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [h, ↓reduceDIte]; omega

private theorem rankCountAux_eq_zero_of_gt (weights : OdinSlice U8) (r : Nat) :
    ∀ k (hk : k ≤ weights.size),
      (∀ i (hi : i < k), (weights[i]'(Nat.lt_of_lt_of_le hi hk)).toNat < r) →
      rankCountAux weights r k = 0
  | 0, _, _ => rfl
  | k + 1, hk, hall => by
    unfold rankCountAux
    have ih := rankCountAux_eq_zero_of_gt weights r k (by omega)
      (fun i hi => hall i (Nat.lt_succ_of_lt hi))
    have hlt : k < weights.size := by omega
    have hwk : (weights[k]'hlt).toNat < r := hall k (Nat.lt_succ_self k)
    have hne : ((weights[k]'hlt).toNat == r) = false := by
      rw [beq_eq_false_iff_ne]; omega
    simp only [hlt, ↓reduceDIte, hne, ih]
    rfl

private theorem rankWeightedSum_step (weights : OdinSlice U8) {k : Nat} (hk : k < weights.size)
    (m : Nat) :
    rankWeightedSum weights (k + 1) m =
      rankWeightedSum weights k m +
        if (weights[k]'hk).toNat > 0 ∧ (weights[k]'hk).toNat ≤ m then
          2 ^ ((weights[k]'hk).toNat - 1)
        else 0 := by
  induction m with
  | zero =>
    simp [rankWeightedSum]; omega
  | succ r ih =>
    unfold rankWeightedSum
    rw [ih]
    have hrc : rankCountAux weights (r + 1) (k + 1) =
        rankCountAux weights (r + 1) k + if (weights[k]'hk).toNat = r + 1 then 1 else 0 := by
      conv => lhs; unfold rankCountAux
      simp only [hk, ↓reduceDIte]
      by_cases h : (weights[k]'hk).toNat = r + 1
      · simp [h]
      · have hne : ((weights[k]'hk).toNat == r + 1) = false := by rw [beq_eq_false_iff_ne]; exact h
        simp [h, hne]
    rw [hrc, Nat.add_mul]
    by_cases heq : (weights[k]'hk).toNat = r + 1
    · simp only [heq, ↓reduceIte, show r + 1 > 0 by omega, show ¬ (r + 1 ≤ r) by omega,
                 show r + 1 ≤ r + 1 by omega, and_false, and_self, Nat.one_mul, Nat.add_zero,
                 show r + 1 - 1 = r by omega]
      omega
    · by_cases hle : (weights[k]'hk).toNat > 0 ∧ (weights[k]'hk).toNat ≤ r
      · have h2 : (weights[k]'hk).toNat > 0 ∧ (weights[k]'hk).toNat ≤ r + 1 := by omega
        simp only [heq, ↓reduceIte, hle, h2, Nat.zero_mul, Nat.add_zero]
        omega
      · have h2 : ¬ ((weights[k]'hk).toNat > 0 ∧ (weights[k]'hk).toNat ≤ r + 1) := by omega
        simp only [heq, ↓reduceIte, hle, h2, Nat.zero_mul, Nat.add_zero]

private theorem weightSumAux_eq_rankWeightedSum (weights : OdinSlice U8) :
    ∀ k (hk : k ≤ weights.size),
      (∀ i (hi : i < k), (weights[i]'(Nat.lt_of_lt_of_le hi hk)).toNat ≤ 11) →
      weightSumAux weights k = rankWeightedSum weights k 11
  | 0, _, _ => by simp [weightSumAux, rankWeightedSum, rankCountAux]
  | k + 1, hk, hall => by
    conv => lhs; unfold weightSumAux
    have hlt : k < weights.size := by omega
    have hwk : (weights[k]'hlt).toNat ≤ 11 := hall k (Nat.lt_succ_self k)
    have ih := weightSumAux_eq_rankWeightedSum weights k (by omega)
      (fun i hi => hall i (Nat.lt_succ_of_lt hi))
    rw [ih, rankWeightedSum_step weights hlt 11]
    simp only [hlt, ↓reduceDIte]
    by_cases hpos : (weights[k]'hlt).toNat > 0
    · simp only [hpos, hwk, and_self, ↓reduceIte]
    · simp only [hpos, false_and, ↓reduceIte]

private theorem weightSumAux_le (weights : OdinSlice U8) :
    ∀ k (hk : k ≤ weights.size),
      (∀ i (hi : i < k), (weights[i]'(Nat.lt_of_lt_of_le hi hk)).toNat ≤ 11) →
      weightSumAux weights k ≤ k * 1024
  | 0, _, _ => Nat.le_refl 0
  | k + 1, hk, hall => by
    conv => lhs; unfold weightSumAux
    have hlt : k < weights.size := by omega
    have hwk : (weights[k]'hlt).toNat ≤ 11 := hall k (Nat.lt_succ_self k)
    have ih := weightSumAux_le weights k (by omega) (fun i hi => hall i (Nat.lt_succ_of_lt hi))
    simp only [hlt, ↓reduceDIte]
    by_cases hpos : (weights[k]'hlt).toNat > 0
    · simp only [hpos, ↓reduceIte]
      have hpow : 2 ^ ((weights[k]'hlt).toNat - 1) ≤ 1024 := by
        rw [show (1024 : Nat) = 2 ^ 10 by rfl]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [hpos, ↓reduceIte, Nat.add_zero]
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_add_right_of_le ih

private theorem weight_le_of_weightSum_lt (weights : OdinSlice U8) (mb : Nat)
    (hsum : weightSum weights < 2 ^ mb) :
    ∀ i (hi : i < weights.size), (weights[i]'hi).toNat ≤ mb := by
  have hge : ∀ k (hk : k ≤ weights.size),
      ∀ i (hi : i < k), (weights[i]'(Nat.lt_of_lt_of_le hi hk)).toNat > 0 →
      2 ^ ((weights[i]'(Nat.lt_of_lt_of_le hi hk)).toNat - 1) ≤ weightSumAux weights k := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi hpos
      conv => rhs; unfold weightSumAux
      have hlt : k < weights.size := by omega
      simp only [hlt, ↓reduceDIte]
      by_cases heq : i = k
      · subst heq; simp only [hpos, ↓reduceIte]; omega
      · have hlti : i < k := by omega
        have := ih (by omega) i hlti hpos
        omega
  intro i hi
  by_cases hpos : (weights[i]'hi).toNat > 0
  · have h1 := hge weights.size (Nat.le_refl _) i hi hpos
    unfold weightSum at hsum
    by_cases hle : (weights[i]'hi).toNat ≤ mb
    · exact hle
    · exfalso
      have hpow : 2 ^ mb ≤ 2 ^ ((weights[i]'hi).toNat - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
  · omega

-- Prefix sums of a rank count function `cnt : Nat → Nat` (counting weights 1..maxBits)
private def rankPrefix (cnt : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | w + 2 => rankPrefix cnt (w + 1) + cnt (w + 1) * 2 ^ w

private theorem rankPrefix_succ_pos (cnt : Nat → Nat) {w : Nat} (hw : 1 ≤ w) :
    rankPrefix cnt (w + 1) = rankPrefix cnt w + cnt w * 2 ^ (w - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  rfl

private theorem rankPrefix_mono (cnt : Nat → Nat) : ∀ {a b : Nat}, a ≤ b → rankPrefix cnt a ≤ rankPrefix cnt b := by
  intro a b hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl 0
  | succ b ih =>
    by_cases h : a ≤ b
    · have h1 := ih h
      cases b with
      | zero => exact h1
      | succ m =>
        rw [rankPrefix_succ_pos cnt (by omega)]
        omega
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

private theorem rankPrefix_partition (cnt : Nat → Nat) :
    ∀ m idx, idx < rankPrefix cnt (m + 1) →
      ∃ w, 1 ≤ w ∧ w ≤ m ∧ rankPrefix cnt w ≤ idx ∧ idx < rankPrefix cnt (w + 1)
  | 0, idx, h => by simp [rankPrefix] at h
  | m + 1, idx, h => by
    by_cases hlt : idx < rankPrefix cnt (m + 1)
    · obtain ⟨w, hw1, hwm, hlo, hhi⟩ := rankPrefix_partition cnt m idx hlt
      exact ⟨w, hw1, by omega, hlo, hhi⟩
    · exact ⟨m + 1, by omega, Nat.le_refl _, by omega, h⟩

private theorem rankPrefix_totalCount_eq (weights : OdinSlice U8) (mb lastW : Nat)
    (hmb1 : 1 ≤ mb) (hmb11 : mb ≤ 11) (hlw1 : 1 ≤ lastW) (hlw_le : lastW ≤ mb)
    (hall : ∀ i (hi : i < weights.size), (weights[i]'hi).toNat ≤ mb) :
    rankPrefix (fun r => rankCountAux weights r weights.size + if r = lastW then 1 else 0) (mb + 1) =
      weightSum weights + 2 ^ (lastW - 1) := by
  have hgen : ∀ m, m ≤ 11 →
      rankPrefix (fun r => rankCountAux weights r weights.size + if r = lastW then 1 else 0) (m + 1) =
        rankWeightedSum weights weights.size m + if lastW ≤ m then 2 ^ (lastW - 1) else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have hnot : ¬ (lastW ≤ 0) := by omega
      simp [rankPrefix, rankWeightedSum, hnot]
    | succ r ih =>
      intro hr11
      rw [rankPrefix_succ_pos _ (by omega), ih (by omega)]
      conv => rhs; unfold rankWeightedSum
      rw [Nat.add_mul]
      by_cases heq : r + 1 = lastW
      · subst heq
        have hnot : ¬ (r + 1 ≤ r) := by omega
        have hle : r + 1 ≤ r + 1 := by omega
        simp only [↓reduceIte, hnot, hle, Nat.one_mul, Nat.add_zero, show r + 1 - 1 = r by omega]
        omega
      · by_cases hle : lastW ≤ r
        · have hle' : lastW ≤ r + 1 := by omega
          simp only [heq, ↓reduceIte, hle, hle', Nat.zero_mul, Nat.add_zero, show r + 1 - 1 = r by omega]
          omega
        · have hle' : ¬ (lastW ≤ r + 1) := by omega
          simp only [heq, ↓reduceIte, hle, hle', Nat.zero_mul, Nat.add_zero, show r + 1 - 1 = r by omega]
  rw [hgen mb hmb11]
  simp only [hlw_le, ↓reduceIte]
  have hws : weightSum weights = rankWeightedSum weights weights.size 11 :=
    weightSumAux_eq_rankWeightedSum weights weights.size (Nat.le_refl _)
      (fun i hi => Nat.le_trans (hall i hi) hmb11)
  have htail : ∀ m, mb ≤ m → m ≤ 11 →
      rankWeightedSum weights weights.size m = rankWeightedSum weights weights.size mb := by
    intro m
    induction m with
    | zero => intro h _; omega
    | succ r ih =>
      intro hge hr11
      by_cases heq : r + 1 = mb
      · rw [heq]
      · conv => lhs; unfold rankWeightedSum
        have hz : rankCountAux weights (r + 1) weights.size = 0 :=
          rankCountAux_eq_zero_of_gt weights (r + 1) weights.size (Nat.le_refl _)
            (fun i hi => by have := hall i hi; omega)
        rw [hz, Nat.zero_mul, Nat.add_zero, ih (by omega) (by omega)]
  rw [hws, htail 11 hmb11 (Nat.le_refl _)]

-- Loop 1 of `huff_build`
private theorem huff_loop1_spec (h0 : Huff_Table) (weights : OdinSlice U8)
    (hlen : weights.size ≤ 255)
    (body : U8 → I64 → (Option Huff_Table × Vector I64 13 × U32) →
      Result (LoopStep (Option Huff_Table × Vector I64 13 × U32) (OdinBool × Option Huff_Table)))
    (hbody : ∀ w idx rc ws,
      body w idx (some h0, rc, ws) =
        if w > (11 : U8) then pure (.ret (false, some h0))
        else if w > (0 : U8) then do
          let sh ← u32Shl (1 : U32) (u64ToU32 (u8ToU64 (w - (1 : U8))))
          let prev ← fixedGet rc (u8ToU64 w)
          let rc' ← fixedSet rc (u8ToU64 w) (prev + (1 : I64))
          pure (.cont (some h0, rc', ws + sh))
        else pure (.cont (some h0, rc, ws)))
    (idx : Nat) (hidx : idx ≤ weights.size) (rc : Vector I64 13) (ws : U32)
    (hall : ∀ i (hi : i < idx), (weights[i]'(Nat.lt_of_lt_of_le hi hidx)).toNat ≤ 11)
    (hws : ws.toNat = weightSumAux weights idx)
    (hrc : ∀ r (hr : r < 13), (rc[r]'hr).toInt = if r = 0 then 0 else (rankCountAux weights r idx : Int)) :
    ((∃ i, ∃ hi : i < weights.size, (weights[i]'hi).toNat > 11) ∧
      sliceLoopAux weights idx (some h0, rc, ws) body = .ok (.ret (false, some h0))) ∨
    ((∀ i (hi : i < weights.size), (weights[i]'hi).toNat ≤ 11) ∧
      ∃ rc' ws',
        sliceLoopAux weights idx (some h0, rc, ws) body = .ok (.done (some h0, rc', ws')) ∧
        ws'.toNat = weightSum weights ∧
        (∀ r (hr : r < 13), (rc'[r]'hr).toInt = if r = 0 then 0 else (rankCountAux weights r weights.size : Int))) := by
  unfold sliceLoopAux
  by_cases hlt : idx < weights.size
  · simp only [hlt, ↓reduceDIte]
    rw [hbody]
    let w : U8 := weights[idx]'hlt
    by_cases hw11 : w > (11 : U8)
    · left
      have hw_gt : w.toNat > 11 := UInt8.lt_iff_toNat_lt.mp hw11
      refine ⟨⟨idx, hlt, hw_gt⟩, ?_⟩
      rw [if_pos hw11, result_pure_eq, result_bind_ok]
    · have hw_le : w.toNat ≤ 11 := by
        have : ¬ ((11 : U8).toNat < w.toNat) := fun h => hw11 (UInt8.lt_iff_toNat_lt.mpr h)
        have h11 : (11 : U8).toNat = 11 := rfl
        omega
      rw [if_neg hw11]
      have hall' : ∀ i (hi : i < idx + 1), (weights[i]'(Nat.lt_of_lt_of_le hi (by omega))).toNat ≤ 11 := by
        intro i hi
        by_cases heq : i = idx
        · subst heq; exact hw_le
        · exact hall i (by omega)
      by_cases hw0 : w > (0 : U8)
      · rw [if_pos hw0]
        have hw_pos : 0 < w.toNat := UInt8.lt_iff_toNat_lt.mp hw0
        have hw_sub1 : (w - (1 : U8)).toNat = w.toNat - 1 := by
          have hle : (1 : U8) ≤ w := by rw [UInt8.le_iff_toNat_le]; exact hw_pos
          rw [UInt8.toNat_sub_of_le _ _ hle]; rfl
        have hsh_nat : (u64ToU32 (u8ToU64 (w - (1 : U8)))).toNat = w.toNat - 1 := by
          rw [u64ToU32_toNat, u8ToU64_toNat, hw_sub1]
          exact Nat.mod_eq_of_lt (by omega)
        obtain ⟨hsh_ok, hsh_val⟩ := u32Shl_one_of_lt (s := u64ToU32 (u8ToU64 (w - (1 : U8)))) (by omega)
        have hw_lt13 : (u8ToU64 w).toNat < 13 := by rw [u8ToU64_toNat]; omega
        rw [hsh_ok, result_bind_ok, fixedGet_of_lt rc (u8ToU64 w) hw_lt13, result_bind_ok,
            fixedSet_of_lt rc (u8ToU64 w) _ hw_lt13, result_bind_ok, result_pure_eq, result_bind_ok]
        have hws_le : ws.toNat ≤ idx * 1024 := by
          rw [hws]; exact weightSumAux_le weights idx (by omega) hall
        have hpow_le : 2 ^ (w.toNat - 1) ≤ 1024 := by
          rw [show (1024 : Nat) = 2 ^ 10 by rfl]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have hws' : (ws + ((1 : U32) <<< u64ToU32 (u8ToU64 (w - (1 : U8))))).toNat = weightSumAux weights (idx + 1) := by
          rw [UInt32.toNat_add, hws, hsh_val, hsh_nat]
          have hmod : (weightSumAux weights idx + 2 ^ (w.toNat - 1)) % 2 ^ 32 =
              weightSumAux weights idx + 2 ^ (w.toNat - 1) :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          conv => rhs; unfold weightSumAux
          simp only [hlt, ↓reduceDIte, show (weights[idx]'hlt).toNat > 0 by exact hw_pos, ↓reduceIte]
          rfl
        have hrc' : ∀ r (hr : r < 13),
            ((rc.set (u8ToU64 w).toNat (rc[(u8ToU64 w).toNat]'hw_lt13 + (1 : I64)) hw_lt13)[r]'hr).toInt =
              if r = 0 then 0 else (rankCountAux weights r (idx + 1) : Int) := by
          intro r hr
          by_cases hreq : r = w.toNat
          · subst hreq
            have hidx_eq : (u8ToU64 w).toNat = w.toNat := u8ToU64_toNat w
            simp only [Vector.getElem_set, hidx_eq, ↓reduceIte]
            have hprev := hrc w.toNat hr
            have hne0 : ¬ (w.toNat = 0) := by omega
            simp only [hne0, ↓reduceIte] at hprev ⊢
            have hcnt_le : rankCountAux weights w.toNat idx ≤ idx := rankCountAux_le weights w.toNat idx
            have h1 : (1 : I64).toInt = 1 := rfl
            rw [i64_add_toInt (by rw [hprev, h1]; omega) (by rw [hprev, h1]; omega), hprev, h1]
            conv => rhs; unfold rankCountAux
            have hbeq_self : ((weights[idx]'hlt).toNat == w.toNat) = true := beq_self_eq_true _
            simp only [hlt, ↓reduceDIte, hbeq_self, ↓reduceIte]
            rw [Int.natCast_add]; rfl
          · have hidx_ne : (u8ToU64 w).toNat ≠ r := by rw [u8ToU64_toNat]; exact fun h => hreq h.symm
            simp only [Vector.getElem_set, hidx_ne, ↓reduceIte]
            rw [hrc r hr]
            by_cases hr0 : r = 0
            · simp only [hr0, ↓reduceIte]
            · simp only [hr0, ↓reduceIte]
              conv => rhs; unfold rankCountAux
              have hbeq : ((weights[idx]'hlt).toNat == r) = false := by
                rw [beq_eq_false_iff_ne]; exact fun h => hreq h.symm
              simp only [hlt, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact huff_loop1_spec h0 weights hlen body hbody (idx + 1) (by omega) _ _ hall' hws' hrc'
      · rw [if_neg hw0, result_pure_eq, result_bind_ok]
        have hw_zero : (weights[idx]'hlt).toNat = 0 := by
          have : ¬ ((0 : U8).toNat < w.toNat) := fun h => hw0 (UInt8.lt_iff_toNat_lt.mpr h)
          have h0 : (0 : U8).toNat = 0 := rfl
          change w.toNat = 0; omega
        have hws' : ws.toNat = weightSumAux weights (idx + 1) := by
          rw [hws]; conv => rhs; unfold weightSumAux
          simp only [hlt, ↓reduceDIte, show ¬ ((weights[idx]'hlt).toNat > 0) by omega, ↓reduceIte, Nat.add_zero]
        have hrc' : ∀ r (hr : r < 13), (rc[r]'hr).toInt =
            if r = 0 then 0 else (rankCountAux weights r (idx + 1) : Int) := by
          intro r hr
          rw [hrc r hr]
          by_cases hr0 : r = 0
          · simp only [hr0, ↓reduceIte]
          · simp only [hr0, ↓reduceIte]
            conv => rhs; unfold rankCountAux
            have hbeq : ((weights[idx]'hlt).toNat == r) = false := by
              rw [beq_eq_false_iff_ne]; omega
            simp only [hlt, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact huff_loop1_spec h0 weights hlen body hbody (idx + 1) (by omega) rc ws hall' hws' hrc'
  · simp only [hlt, ↓reduceDIte]
    have heq : idx = weights.size := by omega
    subst heq
    right
    exact ⟨hall, rc, ws, rfl, hws, hrc⟩
termination_by weights.size - idx

-- Loop 2 of `huff_build` (`rangeLoopIncl 1 max_bits`)
private theorem huff_loop2_spec {ρ : Type}
    (h0 : Option Huff_Table) (last_w : U8) (leftover : U32) (max_bits : I64)
    (rc : Vector I64 13) (ws : U32) (cnt : Nat → Nat)
    (hmb1 : 1 ≤ max_bits.toInt) (hmb11 : max_bits.toInt ≤ 11)
    (hrc : ∀ r (hr : r < 13), (rc[r]'hr).toInt = if r = 0 then 0 else (cnt r : Int))
    (hcnt_bound : ∀ r, 1 ≤ r → r ≤ max_bits.toInt.toNat → rankPrefix cnt (r + 1) ≤ 2048)
    (body : I64 → (I64 × Option Huff_Table × U8 × U32 × I64 × Vector I64 13 × Vector I64 13 × U32) →
      Result (LoopStep (I64 × Option Huff_Table × U8 × U32 × I64 × Vector I64 13 × Vector I64 13 × U32) ρ))
    (hbody : ∀ w cur ri,
      body w (cur, h0, last_w, leftover, max_bits, rc, ri, ws) = do
        let ri' ← fixedSetI64 ri w cur
        let c ← fixedGetI64 rc w
        let sh ← i64Shl c (u64ToI64 (i64ToU64 (w - (1 : I64))))
        pure (.cont (cur + sh, h0, last_w, leftover, max_bits, rc, ri', ws))) :
    ∀ (rem : Nat) (w_cur : Int) cur ri,
      1 ≤ w_cur →
      w_cur + ↑rem = max_bits.toInt + 1 →
      cur.toInt = ↑(rankPrefix cnt w_cur.toNat) →
      (∀ r (hr : r < 13), 1 ≤ r → r < w_cur.toNat → (ri[r]'hr).toInt = ↑(rankPrefix cnt r)) →
      ∃ cur' ri',
        rangeLoopNat w_cur rem (cur, h0, last_w, leftover, max_bits, rc, ri, ws) body =
          .ok (.done (cur', h0, last_w, leftover, max_bits, rc, ri', ws)) ∧
        cur'.toInt = ↑(rankPrefix cnt (max_bits.toInt.toNat + 1)) ∧
        (∀ r (hr : r < 13), 1 ≤ r → r ≤ max_bits.toInt.toNat → (ri'[r]'hr).toInt = ↑(rankPrefix cnt r)) := by
  intro rem
  induction rem with
  | zero =>
    intro w_cur cur ri hw1 hweq hcur hri
    refine ⟨cur, ri, rfl, ?_, ?_⟩
    · rw [hcur]; congr 2; omega
    · intro r hr hr1 hrmb; exact hri r hr hr1 (by omega)
  | succ rem ih =>
    intro w_cur cur ri hw1 hweq hcur hri
    unfold rangeLoopNat
    rw [hbody]
    have hw_toInt : (Int64.ofInt w_cur).toInt = w_cur :=
      i64_ofInt_toInt_of_bounds (by omega) (by unfold i64MaxInt; omega)
    have hw_lt13 : (Int64.ofInt w_cur).toInt.toNat < 13 := by omega
    have hw_nn : 0 ≤ (Int64.ofInt w_cur).toInt := by omega
    rw [fixedSetI64_of_lt ri (Int64.ofInt w_cur) cur hw_nn hw_lt13, result_bind_ok,
        fixedGetI64_of_lt rc (Int64.ofInt w_cur) hw_nn hw_lt13, result_bind_ok]
    have h1 : (1 : I64).toInt = 1 := rfl
    have hwm1 : (Int64.ofInt w_cur - (1 : I64)).toInt = w_cur - 1 := by
      rw [i64_sub_toInt (by rw [hw_toInt, h1]; omega) (by rw [hw_toInt, h1]; omega), hw_toInt, h1]
    have hsh_toInt : (u64ToI64 (i64ToU64 (Int64.ofInt w_cur - (1 : I64)))).toInt = w_cur - 1 := by
      have hu : (i64ToU64 (Int64.ofInt w_cur - (1 : I64))).toNat = (w_cur - 1).toNat := by
        rw [i64ToU64_toNat_of_nonneg (by omega), hwm1]
      rw [u64ToI64_toInt_of_lt (by omega), hu]; omega
    have hc_toInt : (rc[(Int64.ofInt w_cur).toInt.toNat]'hw_lt13).toInt = ↑(cnt w_cur.toNat) := by
      rw [hrc _ hw_lt13]
      have hne0 : ¬ ((Int64.ofInt w_cur).toInt.toNat = 0) := by omega
      simp only [hne0, ↓reduceIte]
      exact congrArg (fun x => (cnt x : Int)) (by omega)
    have hpref_next : rankPrefix cnt (w_cur.toNat + 1) =
        rankPrefix cnt w_cur.toNat + cnt w_cur.toNat * 2 ^ (w_cur.toNat - 1) :=
      rankPrefix_succ_pos cnt (by omega)
    have hbound_next : rankPrefix cnt (w_cur.toNat + 1) ≤ 2048 :=
      hcnt_bound w_cur.toNat (by omega) (by omega)
    have hmul_cast : (cnt w_cur.toNat : Int) * ((2 ^ (w_cur.toNat - 1) : Nat) : Int) =
        ((cnt w_cur.toNat * 2 ^ (w_cur.toNat - 1) : Nat) : Int) := (Int.natCast_mul _ _).symm
    have hsh_bound_int : (rc[(Int64.ofInt w_cur).toInt.toNat]'hw_lt13).toInt *
        ((2 ^ (u64ToI64 (i64ToU64 (Int64.ofInt w_cur - (1 : I64)))).toInt.toNat : Nat) : Int) < 2 ^ 63 := by
      rw [hc_toInt, hsh_toInt, show (w_cur - 1).toNat = w_cur.toNat - 1 by omega, hmul_cast]; omega
    obtain ⟨hsh_ok, hsh_val⟩ := i64Shl_of_nonneg
      (a := rc[(Int64.ofInt w_cur).toInt.toNat]'hw_lt13)
      (s := u64ToI64 (i64ToU64 (Int64.ofInt w_cur - (1 : I64))))
      (by omega) (by omega) (by omega) hsh_bound_int
    rw [hsh_ok, result_bind_ok, result_pure_eq, result_bind_ok]
    have hcur'_toInt : (cur + (rc[(Int64.ofInt w_cur).toInt.toNat]'hw_lt13 <<<
        u64ToI64 (i64ToU64 (Int64.ofInt w_cur - (1 : I64))))).toInt =
        ↑(rankPrefix cnt (w_cur + 1).toNat) := by
      rw [i64_add_toInt
            (by rw [hcur, hsh_val, hc_toInt, hsh_toInt, show (w_cur - 1).toNat = w_cur.toNat - 1 by omega, hmul_cast]; omega)
            (by rw [hcur, hsh_val, hc_toInt, hsh_toInt, show (w_cur - 1).toNat = w_cur.toNat - 1 by omega, hmul_cast]; omega),
          hcur, hsh_val, hc_toInt, hsh_toInt,
          show (w_cur - 1).toNat = w_cur.toNat - 1 by omega,
          show (w_cur + 1).toNat = w_cur.toNat + 1 by omega, hpref_next]
      push_cast; rfl
    have hri' : ∀ r (hr : r < 13), 1 ≤ r → r < (w_cur + 1).toNat →
        ((ri.set (Int64.ofInt w_cur).toInt.toNat cur hw_lt13)[r]'hr).toInt = ↑(rankPrefix cnt r) := by
      intro r hr hr1 hrlt
      by_cases hreq : r = w_cur.toNat
      · subst hreq
        have hidx_eq : (Int64.ofInt w_cur).toInt.toNat = w_cur.toNat := by omega
        simp only [Vector.getElem_set, hidx_eq, ↓reduceIte]
        exact hcur
      · have hidx_ne : (Int64.ofInt w_cur).toInt.toNat ≠ r := by omega
        simp only [Vector.getElem_set, hidx_ne, ↓reduceIte]
        exact hri r hr hr1 (by omega)
    exact ih (w_cur + 1) _ _ (by omega) (by omega) hcur'_toInt hri'

-- Inner `#no_bounds_check` fill loop (`zstd.odin:332`) inside inlined `fill_sym`
private theorem huff_fill_slots_spec {ρ : Type}
    (entry : Huff_Entry) (nb : U8) (ri : Option (Vector I64 13)) (slots start : I64)
    (hstart0 : 0 ≤ start.toInt) (hslots0 : 0 ≤ slots.toInt)
    (hbound : start.toInt + slots.toInt ≤ 2048)
    (body : I64 → (Huff_Entry × Option Huff_Table × U8 × Option (Vector I64 13) × I64 × I64) →
      Result (LoopStep (Huff_Entry × Option Huff_Table × U8 × Option (Vector I64 13) × I64 × I64) ρ))
    (hbody : ∀ k h_cur,
      body k (entry, some h_cur, nb, ri, slots, start) = do
        let entries' ← fixedSetI64 h_cur.entries (start + k) entry
        pure (.cont (entry, some { h_cur with entries := entries' }, nb, ri, slots, start))) :
    ∀ (rem : Nat) (k_cur : Int) (h_cur : Huff_Table),
      0 ≤ k_cur →
      k_cur + ↑rem = slots.toInt →
      ∃ h_out : Huff_Table,
        rangeLoopNat k_cur rem (entry, some h_cur, nb, ri, slots, start) body =
          .ok (.done (entry, some h_out, nb, ri, slots, start)) ∧
        h_out.max_bits = h_cur.max_bits ∧
        h_out.ready = h_cur.ready ∧
        (∀ idx (hidx : idx < 2048),
          h_out.entries[idx]'hidx =
            if start.toInt.toNat + k_cur.toNat ≤ idx ∧ idx < start.toInt.toNat + slots.toInt.toNat then
              entry
            else h_cur.entries[idx]'hidx) := by
  intro rem
  induction rem with
  | zero =>
    intro k_cur h_cur hk0 hkeq
    refine ⟨h_cur, rfl, rfl, rfl, ?_⟩
    intro idx hidx
    have hnot : ¬ (start.toInt.toNat + k_cur.toNat ≤ idx ∧ idx < start.toInt.toNat + slots.toInt.toNat) := by omega
    simp only [hnot, ↓reduceIte]
  | succ rem ih =>
    intro k_cur h_cur hk0 hkeq
    unfold rangeLoopNat
    rw [hbody]
    have hk_toInt : (Int64.ofInt k_cur).toInt = k_cur :=
      i64_ofInt_toInt_of_bounds (by omega) (by unfold i64MaxInt; omega)
    have hadd_toInt : (start + Int64.ofInt k_cur).toInt = start.toInt + k_cur := by
      rw [i64_add_toInt (by rw [hk_toInt]; omega) (by rw [hk_toInt]; omega), hk_toInt]
    have hadd_nn : 0 ≤ (start + Int64.ofInt k_cur).toInt := by omega
    have hadd_lt : (start + Int64.ofInt k_cur).toInt.toNat < 2048 := by omega
    rw [fixedSetI64_of_lt h_cur.entries (start + Int64.ofInt k_cur) entry hadd_nn hadd_lt,
        result_bind_ok, result_pure_eq, result_bind_ok]
    obtain ⟨h_out, hloop, hmb, hrdy, hent⟩ :=
      ih (k_cur + 1) { h_cur with entries := h_cur.entries.set (start + Int64.ofInt k_cur).toInt.toNat entry hadd_lt }
        (by omega) (by omega)
    refine ⟨h_out, hloop, hmb, hrdy, ?_⟩
    intro idx hidx
    rw [hent idx hidx]
    by_cases hhi : start.toInt.toNat + (k_cur + 1).toNat ≤ idx ∧ idx < start.toInt.toNat + slots.toInt.toNat
    · have hhi' : start.toInt.toNat + k_cur.toNat ≤ idx ∧ idx < start.toInt.toNat + slots.toInt.toNat := by omega
      rw [if_pos hhi, if_pos hhi']
    · rw [if_neg hhi]
      by_cases heq : idx = start.toInt.toNat + k_cur.toNat
      · have hhi' : start.toInt.toNat + k_cur.toNat ≤ idx ∧ idx < start.toInt.toNat + slots.toInt.toNat := by omega
        have hpos : (start + Int64.ofInt k_cur).toInt.toNat = idx := by omega
        rw [if_pos hhi']
        simp only [Vector.getElem_set, hpos, ↓reduceIte]
      · have hhi' : ¬ (start.toInt.toNat + k_cur.toNat ≤ idx ∧ idx < start.toInt.toNat + slots.toInt.toNat) := by omega
        have hpos : (start + Int64.ofInt k_cur).toInt.toNat ≠ idx := by omega
        rw [if_neg hhi']
        simp only [Vector.getElem_set, hpos, ↓reduceIte]

-- Single inlined `fill_sym` call correctness
private theorem huff_fill_sym_step
    (h_cur : Huff_Table) (ri : Vector I64 13) (max_bits : I64) (sym w : U8)
    (cnt : Nat → Nat) (used : Nat → Nat)
    (hmb1 : 1 ≤ max_bits.toInt) (hmb11 : max_bits.toInt ≤ 11)
    (hw_le : w.toNat ≤ max_bits.toInt.toNat)
    (hpref_le : rankPrefix cnt (max_bits.toInt.toNat + 1) ≤ 2048)
    (hused_lt : w.toNat > 0 → used w.toNat + 1 ≤ cnt w.toNat)
    (hri : ∀ r (hr : r < 13), 1 ≤ r → r ≤ max_bits.toInt.toNat →
      (ri[r]'hr).toInt = ↑(rankPrefix cnt r + used r * 2 ^ (r - 1)))
    (body_inner : I64 → (Huff_Entry × Option Huff_Table × U8 × Option (Vector I64 13) × I64 × I64) →
      Result (LoopStep (Huff_Entry × Option Huff_Table × U8 × Option (Vector I64 13) × I64 × I64)
        (Option Huff_Table × Option (Vector I64 13))))
    (hbody_inner : ∀ entry nb ri' slots start k h_i,
      body_inner k (entry, some h_i, nb, ri', slots, start) = do
        let entries' ← fixedSetI64 h_i.entries (start + k) entry
        pure (.cont (entry, some { h_i with entries := entries' }, nb, ri', slots, start))) :
    ∃ h_out ri_out,
      ((if (w == (0 : U8)) = true then Result.ok (some h_cur, some ri)
        else do
          let __do_lift ← i64Shl (1 : I64) (u64ToI64 (u8ToU64 (w - (1 : U8))))
          let __do_lift_1 ← derefMut (some ri)
          let __do_lift_2 ← fixedGet __do_lift_1 (u8ToU64 w)
          let __do_lift_3 ← derefMut (some ri)
          let __do_lift_4 ← fixedSet __do_lift_3 (u8ToU64 w) (__do_lift_2 + __do_lift)
          let __do_lift ←
            rangeLoop (0 : I64) __do_lift
              ({ sym := sym, num_bits := i64ToU8 ((max_bits + (1 : I64)) - u8ToI64 w) },
                some h_cur, i64ToU8 ((max_bits + (1 : I64)) - u8ToI64 w), some __do_lift_4, __do_lift, __do_lift_2)
              body_inner
          match __do_lift with
          | .ret r => Result.ok r
          | .done d => Result.ok (d.2.1, d.2.2.2.1)) : Result (Option Huff_Table × Option (Vector I64 13))) =
        .ok (some h_out, some ri_out) ∧
      (∀ r (hr : r < 13), 1 ≤ r → r ≤ max_bits.toInt.toNat →
        (ri_out[r]'hr).toInt =
          ↑(rankPrefix cnt r + (used r + if r = w.toNat then 1 else 0) * 2 ^ (r - 1))) ∧
      (∀ idx (hidx : idx < 2048),
        if w.toNat > 0 ∧
           rankPrefix cnt w.toNat + used w.toNat * 2 ^ (w.toNat - 1) ≤ idx ∧
           idx < rankPrefix cnt w.toNat + (used w.toNat + 1) * 2 ^ (w.toNat - 1) then
          (h_out.entries[idx]'hidx).sym = sym ∧
          (h_out.entries[idx]'hidx).num_bits.toNat = max_bits.toInt.toNat + 1 - w.toNat
        else
          h_out.entries[idx]'hidx = h_cur.entries[idx]'hidx) := by
  by_cases hw0 : w == (0 : U8)
  · have hwz : w.toNat = 0 := by have := eq_of_beq hw0; subst this; rfl
    simp only [hw0, ↓reduceIte, result_pure_eq]
    refine ⟨h_cur, ri, rfl, ?_, ?_⟩
    · intro r hr hr1 hrmb
      have hne : ¬ (r = w.toNat) := by omega
      simp only [hne, ↓reduceIte, Nat.add_zero]
      exact hri r hr hr1 hrmb
    · intro idx hidx
      have hnot : ¬ (w.toNat > 0 ∧
          rankPrefix cnt w.toNat + used w.toNat * 2 ^ (w.toNat - 1) ≤ idx ∧
          idx < rankPrefix cnt w.toNat + (used w.toNat + 1) * 2 ^ (w.toNat - 1)) := by omega
      simp only [hnot, ↓reduceIte]
  · have hw_pos : 0 < w.toNat := by
      have hne : w ≠ (0 : U8) := fun h => hw0 (by simp [h])
      by_cases h : 0 < w.toNat
      · exact h
      · exfalso; apply hne
        exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change w.toNat = 0; omega))
    simp only [hw0, Bool.false_eq_true, ↓reduceIte]
    have hw_sub1 : (w - (1 : U8)).toNat = w.toNat - 1 := by
      have hle : (1 : U8) ≤ w := by rw [UInt8.le_iff_toNat_le]; exact hw_pos
      rw [UInt8.toNat_sub_of_le _ _ hle]; rfl
    have hsh_toInt : (u64ToI64 (u8ToU64 (w - (1 : U8)))).toInt = ↑(w.toNat - 1) := by
      rw [u64ToI64_toInt_of_lt (by rw [u8ToU64_toNat, hw_sub1]; omega), u8ToU64_toNat, hw_sub1]
    have h1_toInt : (1 : I64).toInt = 1 := rfl
    have hpow_le : 2 ^ (w.toNat - 1) ≤ 1024 := by
      rw [show (1024 : Nat) = 2 ^ 10 by rfl]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨hsh_ok, hsh_val⟩ := i64Shl_of_nonneg (a := (1 : I64))
      (s := u64ToI64 (u8ToU64 (w - (1 : U8))))
      (by omega) (by omega) (by omega) (by rw [h1_toInt, hsh_toInt, Int.toNat_natCast]; omega)
    have hslots_toInt : ((1 : I64) <<< u64ToI64 (u8ToU64 (w - (1 : U8)))).toInt = ((2 ^ (w.toNat - 1) : Nat) : Int) := by
      rw [hsh_val, h1_toInt, hsh_toInt, Int.toNat_natCast, Int.one_mul]
    have hw_lt13 : (u8ToU64 w).toNat < 13 := by rw [u8ToU64_toNat]; omega
    have hstart_toInt : (ri[(u8ToU64 w).toNat]'hw_lt13).toInt =
        ↑(rankPrefix cnt w.toNat + used w.toNat * 2 ^ (w.toNat - 1)) := by
      rw [hri _ hw_lt13 (by rw [u8ToU64_toNat]; omega) (by rw [u8ToU64_toNat]; omega), u8ToU64_toNat]
    have hused_le := hused_lt hw_pos
    have hpref_w1_le : rankPrefix cnt (w.toNat + 1) ≤ 2048 :=
      Nat.le_trans (rankPrefix_mono cnt (by omega)) hpref_le
    have hpref_succ : rankPrefix cnt (w.toNat + 1) = rankPrefix cnt w.toNat + cnt w.toNat * 2 ^ (w.toNat - 1) :=
      rankPrefix_succ_pos cnt hw_pos
    have hmul_le : (used w.toNat + 1) * 2 ^ (w.toNat - 1) ≤ cnt w.toNat * 2 ^ (w.toNat - 1) :=
      Nat.mul_le_mul_right _ hused_le
    have hbound_nat :
        rankPrefix cnt w.toNat + used w.toNat * 2 ^ (w.toNat - 1) + 2 ^ (w.toNat - 1) ≤ 2048 := by
      have : used w.toNat * 2 ^ (w.toNat - 1) + 2 ^ (w.toNat - 1) = (used w.toNat + 1) * 2 ^ (w.toNat - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hbound_2048 :
        (ri[(u8ToU64 w).toNat]'hw_lt13).toInt + ((1 : I64) <<< u64ToI64 (u8ToU64 (w - (1 : U8)))).toInt ≤ 2048 := by
      rw [hstart_toInt, hslots_toInt]
      have hcast : ((rankPrefix cnt w.toNat + used w.toNat * 2 ^ (w.toNat - 1) : Nat) : Int) +
          ((2 ^ (w.toNat - 1) : Nat) : Int) =
          ((rankPrefix cnt w.toNat + used w.toNat * 2 ^ (w.toNat - 1) + 2 ^ (w.toNat - 1) : Nat) : Int) := by
        push_cast; rfl
      rw [hcast]; exact Int.ofNat_le.mpr hbound_nat
    rw [hsh_ok, result_bind_ok]
    simp only [derefMut, result_bind_ok]
    rw [fixedGet_of_lt ri (u8ToU64 w) hw_lt13, result_bind_ok,
        fixedSet_of_lt ri (u8ToU64 w) _ hw_lt13, result_bind_ok]
    unfold rangeLoop
    have h0_toInt : (0 : I64).toInt = 0 := rfl
    have hlt_slots : (0 : I64).toInt < ((1 : I64) <<< u64ToI64 (u8ToU64 (w - (1 : U8)))).toInt := by
      rw [hslots_toInt, h0_toInt]
      have := Nat.pow_pos (a := 2) (n := w.toNat - 1) (by omega)
      omega
    rw [if_pos hlt_slots]
    let nb : U8 := i64ToU8 ((max_bits + (1 : I64)) - u8ToI64 w)
    let slots : I64 := (1 : I64) <<< u64ToI64 (u8ToU64 (w - (1 : U8)))
    let start : I64 := ri[(u8ToU64 w).toNat]'hw_lt13
    let ri_out : Vector I64 13 := ri.set (u8ToU64 w).toNat (start + slots) hw_lt13
    let entry : Huff_Entry := { sym := sym, num_bits := nb }
    obtain ⟨h_out, hloop, _, _, hent⟩ :=
      huff_fill_slots_spec entry nb (some ri_out) slots start
        (by dsimp only [start]; rw [hstart_toInt]; omega)
        (by dsimp only [slots]; rw [hslots_toInt]; omega)
        (by dsimp only [start, slots]; exact hbound_2048)
        body_inner (hbody_inner entry nb (some ri_out) slots start)
        (slots.toInt - (0 : I64).toInt).toNat (0 : I64).toInt h_cur (by omega)
        (by dsimp only [slots]; rw [hslots_toInt, h0_toInt]; omega)
    rw [hloop, result_bind_ok]
    dsimp only
    refine ⟨h_out, ri_out, rfl, ?_, ?_⟩
    · intro r hr hr1 hrmb
      by_cases hreq : r = w.toNat
      · subst hreq
        have hidx_eq : (u8ToU64 w).toNat = w.toNat := u8ToU64_toNat w
        simp only [ri_out, Vector.getElem_set, hidx_eq, ↓reduceIte]
        rw [i64_add_toInt (by dsimp only [start, slots]; rw [hstart_toInt, hslots_toInt]; omega)
              (by dsimp only [start, slots]; omega),
            hstart_toInt, hslots_toInt, Nat.add_mul, Nat.one_mul]
        push_cast; omega
      · have hidx_ne : (u8ToU64 w).toNat ≠ r := by rw [u8ToU64_toNat]; exact fun h => hreq h.symm
        simp only [ri_out, Vector.getElem_set, hidx_ne, hreq, ↓reduceIte, Nat.add_zero]
        exact hri r hr hr1 hrmb
    · intro idx hidx
      rw [hent idx hidx]
      have hstart_nat : start.toInt.toNat = rankPrefix cnt w.toNat + used w.toNat * 2 ^ (w.toNat - 1) := by
        rw [hstart_toInt]; exact Int.toNat_natCast _
      have hslots_nat : slots.toInt.toNat = 2 ^ (w.toNat - 1) := by
        rw [hslots_toInt]; exact Int.toNat_natCast _
      have h0_nat : (0 : I64).toInt.toNat = 0 := rfl
      have hnb_nat : nb.toNat = max_bits.toInt.toNat + 1 - w.toNat := by
        have hmb1_toInt : (max_bits + (1 : I64)).toInt = max_bits.toInt + 1 := by
          rw [i64_add_toInt (by rw [h1_toInt]; omega) (by rw [h1_toInt]; omega), h1_toInt]
        have hsub_toInt : ((max_bits + (1 : I64)) - u8ToI64 w).toInt = max_bits.toInt + 1 - ↑w.toNat := by
          rw [i64_sub_toInt (by rw [hmb1_toInt, u8ToI64_toInt]; omega) (by rw [hmb1_toInt, u8ToI64_toInt]; omega),
              hmb1_toInt, u8ToI64_toInt]
        rw [i64ToU8_toNat_of_range (by omega) (by omega), hsub_toInt]
        omega
      have hadd_eq : rankPrefix cnt w.toNat + used w.toNat * 2 ^ (w.toNat - 1) + 2 ^ (w.toNat - 1) =
          rankPrefix cnt w.toNat + (used w.toNat + 1) * 2 ^ (w.toNat - 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hstart_nat, hslots_nat, h0_nat, hadd_eq]
      simp only [Nat.add_zero]
      by_cases hin : rankPrefix cnt w.toNat + used w.toNat * 2 ^ (w.toNat - 1) ≤ idx ∧
          idx < rankPrefix cnt w.toNat + (used w.toNat + 1) * 2 ^ (w.toNat - 1)
      · rw [if_pos hin, if_pos ⟨hw_pos, hin⟩]
        exact ⟨rfl, hnb_nat⟩
      · rw [if_neg hin, if_neg (fun h => hin h.2)]

private theorem rankCountAux_mono (weights : OdinSlice U8) (r : Nat) :
    ∀ {a b : Nat}, a ≤ b → rankCountAux weights r a ≤ rankCountAux weights r b := by
  intro a b hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl 0
  | succ b ih =>
    by_cases h : a ≤ b
    · have h1 := ih h
      conv => rhs; unfold rankCountAux
      by_cases hb : b < weights.size
      · simp only [hb, ↓reduceDIte]
        by_cases heq : ((weights[b]'hb).toNat == r) = true
        · simp only [heq, ↓reduceIte]; omega
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [hb, ↓reduceDIte]; omega
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

private theorem rankCountAux_step_eq (weights : OdinSlice U8) {idx : Nat} (hlt : idx < weights.size) (r : Nat) :
    rankCountAux weights r (idx + 1) =
      rankCountAux weights r idx + if r = (weights[idx]'hlt).toNat then 1 else 0 := by
  conv => lhs; unfold rankCountAux
  simp only [hlt, ↓reduceDIte]
  by_cases h : r = (weights[idx]'hlt).toNat
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte]
  · have hb : ((weights[idx]'hlt).toNat == r) = false := by rw [beq_eq_false_iff_ne]; exact fun heq => h heq.symm
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]

-- Loop 3 of `huff_build` (`sliceLoop weights` calling inlined `fill_sym`)
private theorem huff_loop3_spec
    (weights : OdinSlice U8) (cur max_bits : I64) (last_w : U8) (leftover ws : U32)
    (rc : Vector I64 13) (cnt : Nat → Nat)
    (hlen : weights.size ≤ 255)
    (hmb1 : 1 ≤ max_bits.toInt) (hmb11 : max_bits.toInt ≤ 11)
    (hall : ∀ i (hi : i < weights.size), (weights[i]'hi).toNat ≤ max_bits.toInt.toNat)
    (hpref_le : rankPrefix cnt (max_bits.toInt.toNat + 1) ≤ 2048)
    (hcnt_ge : ∀ r, rankCountAux weights r weights.size ≤ cnt r)
    (body_inner : I64 → (Huff_Entry × Option Huff_Table × U8 × Option (Vector I64 13) × I64 × I64) →
      Result (LoopStep (Huff_Entry × Option Huff_Table × U8 × Option (Vector I64 13) × I64 × I64)
        (Option Huff_Table × Option (Vector I64 13))))
    (hbody_inner : ∀ entry nb ri' slots start k h_i,
      body_inner k (entry, some h_i, nb, ri', slots, start) = do
        let entries' ← fixedSetI64 h_i.entries (start + k) entry
        pure (.cont (entry, some { h_i with entries := entries' }, nb, ri', slots, start)))
    (body : U8 → I64 → (I64 × Option Huff_Table × U8 × U32 × I64 × Vector I64 13 × Vector I64 13 × U32) →
      Result (LoopStep (I64 × Option Huff_Table × U8 × U32 × I64 × Vector I64 13 × Vector I64 13 × U32)
        (OdinBool × Option Huff_Table)))
    (hbody : ∀ w s h_cur ri,
      body w s (cur, some h_cur, last_w, leftover, max_bits, rc, ri, ws) = do
        let res ← (if (w == (0 : U8)) = true then Result.ok (some h_cur, some ri)
          else do
            let __do_lift ← i64Shl (1 : I64) (u64ToI64 (u8ToU64 (w - (1 : U8))))
            let __do_lift_1 ← derefMut (some ri)
            let __do_lift_2 ← fixedGet __do_lift_1 (u8ToU64 w)
            let __do_lift_3 ← derefMut (some ri)
            let __do_lift_4 ← fixedSet __do_lift_3 (u8ToU64 w) (__do_lift_2 + __do_lift)
            let __do_lift ←
              rangeLoop (0 : I64) __do_lift
                ({ sym := i64ToU8 s, num_bits := i64ToU8 ((max_bits + (1 : I64)) - u8ToI64 w) },
                  some h_cur, i64ToU8 ((max_bits + (1 : I64)) - u8ToI64 w), some __do_lift_4, __do_lift, __do_lift_2)
                body_inner
            match __do_lift with
            | .ret r => Result.ok r
            | .done d => Result.ok (d.2.1, d.2.2.2.1))
        let ri' ← derefMut res.2
        pure (.cont (cur, res.1, last_w, leftover, max_bits, rc, ri', ws)))
    (idx : Nat) (hidx : idx ≤ weights.size) (h_cur : Huff_Table) (ri : Vector I64 13)
    (hri : ∀ r (hr : r < 13), 1 ≤ r → r ≤ max_bits.toInt.toNat →
      (ri[r]'hr).toInt = ↑(rankPrefix cnt r + rankCountAux weights r idx * 2 ^ (r - 1)))
    (hent : ∀ r, 1 ≤ r → r ≤ max_bits.toInt.toNat →
      ∀ j (hj : j < 2048),
        rankPrefix cnt r ≤ j → j < rankPrefix cnt r + rankCountAux weights r idx * 2 ^ (r - 1) →
        1 ≤ (h_cur.entries[j]'hj).num_bits.toNat ∧
        (h_cur.entries[j]'hj).num_bits.toNat ≤ max_bits.toInt.toNat ∧
        (h_cur.entries[j]'hj).sym.toNat ≤ weights.size) :
    ∃ h_out ri_out,
      sliceLoopAux weights idx (cur, some h_cur, last_w, leftover, max_bits, rc, ri, ws) body =
        .ok (.done (cur, some h_out, last_w, leftover, max_bits, rc, ri_out, ws)) ∧
      (∀ r (hr : r < 13), 1 ≤ r → r ≤ max_bits.toInt.toNat →
        (ri_out[r]'hr).toInt = ↑(rankPrefix cnt r + rankCountAux weights r weights.size * 2 ^ (r - 1))) ∧
      (∀ r, 1 ≤ r → r ≤ max_bits.toInt.toNat →
        ∀ j (hj : j < 2048),
          rankPrefix cnt r ≤ j → j < rankPrefix cnt r + rankCountAux weights r weights.size * 2 ^ (r - 1) →
          1 ≤ (h_out.entries[j]'hj).num_bits.toNat ∧
          (h_out.entries[j]'hj).num_bits.toNat ≤ max_bits.toInt.toNat ∧
          (h_out.entries[j]'hj).sym.toNat ≤ weights.size) := by
  unfold sliceLoopAux
  by_cases hlt : idx < weights.size
  · simp only [hlt, ↓reduceDIte]
    rw [hbody]
    let w : U8 := weights[idx]'hlt
    have hw_le : w.toNat ≤ max_bits.toInt.toNat := hall idx hlt
    have hused_lt : w.toNat > 0 → rankCountAux weights w.toNat idx + 1 ≤ cnt w.toNat := by
      intro _
      have hstep := rankCountAux_step_eq weights hlt w.toNat
      have hself : w.toNat = (weights[idx]'hlt).toNat := rfl
      rw [if_pos hself] at hstep
      have hmono := rankCountAux_mono weights w.toNat (a := idx + 1) (b := weights.size) (by omega)
      have hge := hcnt_ge w.toNat
      omega
    obtain ⟨h_next, ri_next, hfill, hri_next, hent_next⟩ :=
      huff_fill_sym_step h_cur ri max_bits (i64ToU8 (Int64.ofInt (idx : Int))) w
        cnt (fun r => rankCountAux weights r idx)
        hmb1 hmb11 hw_le hpref_le hused_lt hri body_inner hbody_inner
    rw [hfill, result_bind_ok]
    simp only [derefMut, result_bind_ok, result_pure_eq]
    have hri' : ∀ r (hr : r < 13), 1 ≤ r → r ≤ max_bits.toInt.toNat →
        (ri_next[r]'hr).toInt = ↑(rankPrefix cnt r + rankCountAux weights r (idx + 1) * 2 ^ (r - 1)) := by
      intro r hr hr1 hrmb
      rw [hri_next r hr hr1 hrmb, rankCountAux_step_eq weights hlt r]
    have hsym_le : (i64ToU8 (Int64.ofInt (idx : Int))).toNat ≤ weights.size := by
      have hidx_toInt : (Int64.ofInt (idx : Int)).toInt = (idx : Int) :=
        i64_ofInt_toInt_of_bounds (by omega) (by unfold i64MaxInt; omega)
      rw [i64ToU8_toNat_of_range (by omega) (by omega), hidx_toInt]
      omega
    have hent' : ∀ r, 1 ≤ r → r ≤ max_bits.toInt.toNat →
        ∀ j (hj : j < 2048),
          rankPrefix cnt r ≤ j → j < rankPrefix cnt r + rankCountAux weights r (idx + 1) * 2 ^ (r - 1) →
          1 ≤ (h_next.entries[j]'hj).num_bits.toNat ∧
          (h_next.entries[j]'hj).num_bits.toNat ≤ max_bits.toInt.toNat ∧
          (h_next.entries[j]'hj).sym.toNat ≤ weights.size := by
      intro r hr1 hrmb j hj hjlo hjhi
      have hjstep := hent_next j hj
      by_cases hin : w.toNat > 0 ∧
          rankPrefix cnt w.toNat + rankCountAux weights w.toNat idx * 2 ^ (w.toNat - 1) ≤ j ∧
          j < rankPrefix cnt w.toNat + (rankCountAux weights w.toNat idx + 1) * 2 ^ (w.toNat - 1)
      · rw [if_pos hin] at hjstep
        rw [hjstep.1, hjstep.2]
        exact ⟨by omega, by omega, hsym_le⟩
      · rw [if_neg hin] at hjstep
        rw [hjstep]
        rw [rankCountAux_step_eq weights hlt r] at hjhi
        by_cases hreq : r = w.toNat
        · subst hreq
          simp only [show w.toNat = (weights[idx]'hlt).toNat from rfl, ↓reduceIte] at hjhi
          have hj_old : j < rankPrefix cnt w.toNat + rankCountAux weights w.toNat idx * 2 ^ (w.toNat - 1) := by
            by_cases hlt_old : j < rankPrefix cnt w.toNat + rankCountAux weights w.toNat idx * 2 ^ (w.toNat - 1)
            · exact hlt_old
            · exfalso; exact hin ⟨by omega, by omega, hjhi⟩
          exact hent w.toNat hr1 hrmb j hj hjlo hj_old
        · have hne : ¬ (r = (weights[idx]'hlt).toNat) := hreq
          simp only [hne, ↓reduceIte, Nat.add_zero] at hjhi
          exact hent r hr1 hrmb j hj hjlo hjhi
    exact huff_loop3_spec weights cur max_bits last_w leftover ws rc cnt hlen hmb1 hmb11 hall
      hpref_le hcnt_ge body_inner hbody_inner body hbody (idx + 1) (by omega) h_next ri_next hri' hent'
  · simp only [hlt, ↓reduceDIte]
    have heq : idx = weights.size := by omega
    subst heq
    exact ⟨h_cur, ri, rfl, hri, hent⟩
termination_by weights.size - idx

/-- `huff_build` cleanly rejects empty or oversized (`> 255`) explicit weight slices without UB. -/
theorem huff_build_rejects_invalid_len (h : Huff_Table) (weights : OdinSlice U8)
    (hsize : (weights.size : Int) ≤ i64MaxInt)
    (hbad : weights.size = 0 ∨ weights.size > 255) :
    huff_build (some h) weights = .ok (false, some h) := by
  unfold huff_build sliceLen
  have hlen_ok : ¬ ((weights.size : Int) > i64MaxInt) := by omega
  have hlen_toInt : (Int64.ofInt (weights.size : Int)).toInt = (weights.size : Int) :=
    i64_ofInt_toInt_of_bounds (by omega) hsize
  simp only [hlen_ok, ↓reduceIte, result_bind_ok]
  rcases hbad with h0 | hgt
  · have hbeq : (Int64.ofInt (weights.size : Int) == (0 : I64)) = true := by
      rw [h0]; rfl
    simp only [hbeq, ↓reduceIte, result_pure_eq, result_bind_ok]
  · by_cases hbeq : (Int64.ofInt (weights.size : Int) == (0 : I64)) = true
    · simp only [hbeq, ↓reduceIte, result_pure_eq, result_bind_ok]
    · have hgt_i : Int64.ofInt (weights.size : Int) > (255 : I64) := by
        rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hlen_toInt]
        have h255 : (255 : I64).toInt = 255 := rfl
        omega
      rw [if_neg hbeq, result_pure_eq, result_bind_ok]
      simp only [hgt_i, decide_true, ↓reduceIte, result_pure_eq]

private theorem huff_loop1_bind_elim {P : Result (OdinBool × Option Huff_Table) → Prop}
    (h : Huff_Table) (weights : OdinSlice U8) (hlen255 : weights.size ≤ 255)
    (body : U8 → I64 → (Option Huff_Table × Vector I64 13 × U32) →
      Result (LoopStep (Option Huff_Table × Vector I64 13 × U32) (OdinBool × Option Huff_Table)))
    (cont : LoopOut (Option Huff_Table × Vector I64 13 × U32) (OdinBool × Option Huff_Table) →
      Result (OdinBool × Option Huff_Table))
    (hbody : ∀ w idx rc ws,
      body w idx (some h, rc, ws) =
        if w > (11 : U8) then pure (.ret (false, some h))
        else if w > (0 : U8) then do
          let sh ← u32Shl (1 : U32) (u64ToU32 (u8ToU64 (w - (1 : U8))))
          let prev ← fixedGet rc (u8ToU64 w)
          let rc' ← fixedSet rc (u8ToU64 w) (prev + (1 : I64))
          pure (.cont (some h, rc', ws + sh))
        else pure (.cont (some h, rc, ws)))
    (hret : (∃ i, ∃ hi : i < weights.size, (weights[i]'hi).toNat > 11) → P (cont (.ret (false, some h))))
    (hdone : (∀ i (hi : i < weights.size), (weights[i]'hi).toNat ≤ 11) →
      ∀ rc1 ws1,
        ws1.toNat = weightSum weights →
        (∀ r (hr : r < 13), (rc1[r]'hr).toInt = if r = 0 then 0 else (rankCountAux weights r weights.size : Int)) →
        P (cont (.done (some h, rc1, ws1)))) :
    P (sliceLoopAux weights 0 (some h, Vector.replicate 13 (0 : I64), (0 : U32)) body >>= cont) := by
  have h1 := huff_loop1_spec h weights hlen255 body hbody 0 (Nat.zero_le _)
    (Vector.replicate 13 (0 : I64)) (0 : U32)
    (fun i hi => by omega) rfl (fun r hr => by simp [rankCountAux])
  rcases h1 with ⟨hbad, hres⟩ | ⟨hall, rc1, ws1, hres, hws1, hrc1⟩
  · rw [hres, result_bind_ok]; exact hret hbad
  · rw [hres, result_bind_ok]; exact hdone hall rc1 ws1 hws1 hrc1

/-- `huff_build` cleanly rejects any weight slice containing a weight `> 11` (RFC 8878 max weight). -/
theorem huff_build_rejects_weight_gt_11 (h : Huff_Table) (weights : OdinSlice U8)
    (hlen1 : 1 ≤ weights.size) (hlen255 : weights.size ≤ 255)
    (hbad : ∃ i, ∃ hi : i < weights.size, (weights[i]'hi).toNat > 11) :
    huff_build (some h) weights = .ok (false, some h) := by
  unfold huff_build sliceLen
  have hsize : (weights.size : Int) ≤ i64MaxInt := by unfold i64MaxInt; omega
  have hlen_ok : ¬ ((weights.size : Int) > i64MaxInt) := by omega
  have hlen_toInt : (Int64.ofInt (weights.size : Int)).toInt = (weights.size : Int) :=
    i64_ofInt_toInt_of_bounds (by omega) hsize
  have hne0 : ¬ ((Int64.ofInt (weights.size : Int) == (0 : I64)) = true) := by
    intro h0; have := congrArg Int64.toInt (eq_of_beq h0)
    have hz : (0 : I64).toInt = 0 := rfl
    rw [hlen_toInt, hz] at this; omega
  have hle255 : ¬ (Int64.ofInt (weights.size : Int) > (255 : I64)) := by
    intro hgt; have := Int64.lt_iff_toInt_lt.mp hgt
    have h255 : (255 : I64).toInt = 255 := rfl
    rw [hlen_toInt, h255] at this; omega
  simp only [hlen_ok, ↓reduceIte, result_bind_ok, hne0, result_pure_eq, hle255, decide_false,
             Bool.false_eq_true]
  unfold sliceLoop
  rw [if_neg hlen_ok]
  apply huff_loop1_bind_elim (P := fun r => r = .ok (false, some h)) h weights hlen255
  · intro w idx rc ws
    by_cases hw11 : w > (11 : U8)
    · rw [if_pos hw11, if_pos hw11]; rfl
    · rw [if_neg hw11, if_neg hw11]
      by_cases hw0 : w > (0 : U8)
      · rw [if_pos hw0, if_pos hw0]; rfl
      · rw [if_neg hw0, if_neg hw0]; rfl
  · intro _; rfl
  · intro hall _ _ _ _
    exfalso
    rcases hbad with ⟨i, hi, hgt⟩
    have := hall i hi
    omega

private theorem huff_loop2_bind_elim {P : Result (OdinBool × Option Huff_Table) → Prop}
    (h0 : Option Huff_Table) (last_w : U8) (leftover : U32) (max_bits : I64)
    (rc : Vector I64 13) (ws : U32) (cnt : Nat → Nat)
    (hmb1 : 1 ≤ max_bits.toInt) (hmb11 : max_bits.toInt ≤ 11)
    (hrc : ∀ r (hr : r < 13), (rc[r]'hr).toInt = if r = 0 then 0 else (cnt r : Int))
    (hcnt_bound : ∀ r, 1 ≤ r → r ≤ max_bits.toInt.toNat → rankPrefix cnt (r + 1) ≤ 2048)
    (body : I64 → (I64 × Option Huff_Table × U8 × U32 × I64 × Vector I64 13 × Vector I64 13 × U32) →
      Result (LoopStep (I64 × Option Huff_Table × U8 × U32 × I64 × Vector I64 13 × Vector I64 13 × U32)
        (OdinBool × Option Huff_Table)))
    (cont : LoopOut (I64 × Option Huff_Table × U8 × U32 × I64 × Vector I64 13 × Vector I64 13 × U32)
        (OdinBool × Option Huff_Table) → Result (OdinBool × Option Huff_Table))
    (hbody : ∀ w cur ri,
      body w (cur, h0, last_w, leftover, max_bits, rc, ri, ws) = do
        let ri' ← fixedSetI64 ri w cur
        let c ← fixedGetI64 rc w
        let sh ← i64Shl c (u64ToI64 (i64ToU64 (w - (1 : I64))))
        pure (.cont (cur + sh, h0, last_w, leftover, max_bits, rc, ri', ws)))
    (hcont : ∀ cur2 ri2,
      cur2.toInt = ↑(rankPrefix cnt (max_bits.toInt.toNat + 1)) →
      (∀ r (hr : r < 13), 1 ≤ r → r ≤ max_bits.toInt.toNat → (ri2[r]'hr).toInt = ↑(rankPrefix cnt r)) →
      P (cont (.done (cur2, h0, last_w, leftover, max_bits, rc, ri2, ws)))) :
    P (rangeLoopNat (1 : I64).toInt (max_bits.toInt - (1 : I64).toInt + 1).toNat
        ((0 : I64), h0, last_w, leftover, max_bits, rc, Vector.replicate 13 (0 : I64), ws) body >>= cont) := by
  obtain ⟨cur2, ri2, hloop, hcur2, hri2⟩ :=
    huff_loop2_spec h0 last_w leftover max_bits rc ws cnt hmb1 hmb11 hrc hcnt_bound
      body hbody (max_bits.toInt - (1 : I64).toInt + 1).toNat (1 : I64).toInt (0 : I64)
      (Vector.replicate 13 (0 : I64)) (by decide) (by have h1 : (1 : I64).toInt = 1 := rfl; omega)
      rfl (fun r _ hr1 hrlt => by have h1 : (1 : I64).toInt = 1 := rfl; omega)
  rw [hloop, result_bind_ok]
  exact hcont cur2 ri2 hcur2 hri2

private theorem huff_loop3_bind_elim {P : Result (OdinBool × Option Huff_Table) → Prop}
    (weights : OdinSlice U8) (cur max_bits : I64) (last_w : U8) (leftover ws : U32)
    (rc : Vector I64 13) (h : Huff_Table) (ri2 : Vector I64 13) (cnt : Nat → Nat)
    (hlen : weights.size ≤ 255)
    (hmb1 : 1 ≤ max_bits.toInt) (hmb11 : max_bits.toInt ≤ 11)
    (hall : ∀ i (hi : i < weights.size), (weights[i]'hi).toNat ≤ max_bits.toInt.toNat)
    (hpref_le : rankPrefix cnt (max_bits.toInt.toNat + 1) ≤ 2048)
    (hcnt_ge : ∀ r, rankCountAux weights r weights.size ≤ cnt r)
    (hri2 : ∀ r (hr : r < 13), 1 ≤ r → r ≤ max_bits.toInt.toNat → (ri2[r]'hr).toInt = ↑(rankPrefix cnt r))
    (body : U8 → I64 → (I64 × Option Huff_Table × U8 × U32 × I64 × Vector I64 13 × Vector I64 13 × U32) →
      Result (LoopStep (I64 × Option Huff_Table × U8 × U32 × I64 × Vector I64 13 × Vector I64 13 × U32)
        (OdinBool × Option Huff_Table)))
    (cont : LoopOut (I64 × Option Huff_Table × U8 × U32 × I64 × Vector I64 13 × Vector I64 13 × U32)
        (OdinBool × Option Huff_Table) → Result (OdinBool × Option Huff_Table))
    (body_inner : I64 → (Huff_Entry × Option Huff_Table × U8 × Option (Vector I64 13) × I64 × I64) →
      Result (LoopStep (Huff_Entry × Option Huff_Table × U8 × Option (Vector I64 13) × I64 × I64)
        (Option Huff_Table × Option (Vector I64 13))))
    (hbody : ∀ w s h_cur ri,
      body w s (cur, some h_cur, last_w, leftover, max_bits, rc, ri, ws) = do
        let res ← (if (w == (0 : U8)) = true then Result.ok (some h_cur, some ri)
          else do
            let __do_lift ← i64Shl (1 : I64) (u64ToI64 (u8ToU64 (w - (1 : U8))))
            let __do_lift_1 ← derefMut (some ri)
            let __do_lift_2 ← fixedGet __do_lift_1 (u8ToU64 w)
            let __do_lift_3 ← derefMut (some ri)
            let __do_lift_4 ← fixedSet __do_lift_3 (u8ToU64 w) (__do_lift_2 + __do_lift)
            let __do_lift ←
              rangeLoop (0 : I64) __do_lift
                ({ sym := i64ToU8 s, num_bits := i64ToU8 ((max_bits + (1 : I64)) - u8ToI64 w) },
                  some h_cur, i64ToU8 ((max_bits + (1 : I64)) - u8ToI64 w), some __do_lift_4, __do_lift, __do_lift_2)
                body_inner
            match __do_lift with
            | .ret r => Result.ok r
            | .done d => Result.ok (d.2.1, d.2.2.2.1))
        let ri' ← derefMut res.2
        pure (.cont (cur, res.1, last_w, leftover, max_bits, rc, ri', ws)))
    (hbody_inner : ∀ entry nb ri' slots start k h_i,
      body_inner k (entry, some h_i, nb, ri', slots, start) = do
        let entries' ← fixedSetI64 h_i.entries (start + k) entry
        pure (.cont (entry, some { h_i with entries := entries' }, nb, ri', slots, start)))
    (hcont : ∀ h3 ri3,
      (∀ r (hr : r < 13), 1 ≤ r → r ≤ max_bits.toInt.toNat →
        (ri3[r]'hr).toInt = ↑(rankPrefix cnt r + rankCountAux weights r weights.size * 2 ^ (r - 1))) →
      (∀ r, 1 ≤ r → r ≤ max_bits.toInt.toNat →
        ∀ j (hj : j < 2048),
          rankPrefix cnt r ≤ j → j < rankPrefix cnt r + rankCountAux weights r weights.size * 2 ^ (r - 1) →
          1 ≤ (h3.entries[j]'hj).num_bits.toNat ∧
          (h3.entries[j]'hj).num_bits.toNat ≤ max_bits.toInt.toNat ∧
          (h3.entries[j]'hj).sym.toNat ≤ weights.size) →
      P (cont (.done (cur, some h3, last_w, leftover, max_bits, rc, ri3, ws)))) :
    P (sliceLoopAux weights 0 (cur, some h, last_w, leftover, max_bits, rc, ri2, ws) body >>= cont) := by
  obtain ⟨h3, ri3, hloop, hri3, hent3⟩ :=
    huff_loop3_spec weights cur max_bits last_w leftover ws rc cnt hlen hmb1 hmb11 hall hpref_le
      hcnt_ge body_inner hbody_inner body hbody 0 (Nat.zero_le _) h ri2
      (fun r hr hr1 hrmb => by rw [hri2 r hr hr1 hrmb]; simp [rankCountAux])
      (fun r _ _ j _ hjlo hjhi => by simp [rankCountAux] at hjhi; omega)
  rw [hloop, result_bind_ok]
  exact hcont h3 ri3 hri3 hent3

/-- Universal `#no_bounds_check` safety (`zstd.odin:332`), total UB-freedom, exact RFC 8878 Kraft
    equality (soundness AND completeness `↔`), and full table well-formedness (`huffTableValid`)
    of `huff_build` for ALL inputs. -/
theorem huff_build_kraft_iff_and_no_bounds_check_safe (h : Huff_Table) (weights : OdinSlice U8)
    (hsize : (weights.size : Int) ≤ i64MaxInt) :
    ∃ (ok : OdinBool) (h' : Huff_Table),
      huff_build (some h) weights = .ok (ok, some h') ∧
      (ok = true ↔
        1 ≤ weights.size ∧
        weights.size ≤ 255 ∧
        (∀ i (hi : i < weights.size), (weights[i]'hi).toNat ≤ 11) ∧
        ∃ mb lastW : Nat,
          1 ≤ mb ∧ mb ≤ 11 ∧ 1 ≤ lastW ∧ lastW ≤ mb ∧
          weightSum weights + 2 ^ (lastW - 1) = 2 ^ mb) ∧
      (ok = true →
        huffTableValid h' weights.size ∧
        ∃ lastW : Nat,
          1 ≤ lastW ∧
          lastW ≤ h'.max_bits.toInt.toNat ∧
          weightSum weights + 2 ^ (lastW - 1) = 2 ^ h'.max_bits.toInt.toNat) := by
  by_cases hbad_len : weights.size = 0 ∨ weights.size > 255
  · refine ⟨false, h, huff_build_rejects_invalid_len h weights hsize hbad_len, ?_, fun hf => by cases hf⟩
    constructor
    · intro hf; cases hf
    · rintro ⟨h1, h255, _⟩; omega
  have hlen1 : 1 ≤ weights.size := by omega
  have hlen255 : weights.size ≤ 255 := by omega
  unfold huff_build sliceLen
  have hlen_ok : ¬ ((weights.size : Int) > i64MaxInt) := by omega
  have hlen_toInt : (Int64.ofInt (weights.size : Int)).toInt = (weights.size : Int) :=
    i64_ofInt_toInt_of_bounds (by omega) hsize
  have hne0 : ¬ ((Int64.ofInt (weights.size : Int) == (0 : I64)) = true) := by
    intro h0; have := congrArg Int64.toInt (eq_of_beq h0)
    have hz : (0 : I64).toInt = 0 := rfl
    rw [hlen_toInt, hz] at this; omega
  have hle255 : ¬ (Int64.ofInt (weights.size : Int) > (255 : I64)) := by
    intro hgt; have := Int64.lt_iff_toInt_lt.mp hgt
    have h255 : (255 : I64).toInt = 255 := rfl
    rw [hlen_toInt, h255] at this; omega
  simp only [hlen_ok, ↓reduceIte, result_bind_ok, hne0, result_pure_eq, hle255, decide_false,
             Bool.false_eq_true]
  unfold sliceLoop
  rw [if_neg hlen_ok]
  apply huff_loop1_bind_elim (P := fun res =>
    ∃ (ok : OdinBool) (h' : Huff_Table),
      res = .ok (ok, some h') ∧
      (ok = true ↔
        1 ≤ weights.size ∧
        weights.size ≤ 255 ∧
        (∀ i (hi : i < weights.size), (weights[i]'hi).toNat ≤ 11) ∧
        ∃ mb lastW : Nat,
          1 ≤ mb ∧ mb ≤ 11 ∧ 1 ≤ lastW ∧ lastW ≤ mb ∧
          weightSum weights + 2 ^ (lastW - 1) = 2 ^ mb) ∧
      (ok = true →
        huffTableValid h' weights.size ∧
        ∃ lastW : Nat,
          1 ≤ lastW ∧
          lastW ≤ h'.max_bits.toInt.toNat ∧
          weightSum weights + 2 ^ (lastW - 1) = 2 ^ h'.max_bits.toInt.toNat)) h weights hlen255
  · intro w idx rc ws
    by_cases hw11 : w > (11 : U8)
    · rw [if_pos hw11, if_pos hw11]; rfl
    · rw [if_neg hw11, if_neg hw11]
      by_cases hw0 : w > (0 : U8)
      · rw [if_pos hw0, if_pos hw0]; rfl
      · rw [if_neg hw0, if_neg hw0]; rfl
  · intro hex
    refine ⟨false, h, rfl, ?_, fun hf => by cases hf⟩
    constructor
    · intro hf; cases hf
    · rintro ⟨_, _, hall, _⟩
      rcases hex with ⟨i, hi, hgt⟩
      have := hall i hi; omega
  · intro hall rc1 ws1 hws1 hrc1
    dsimp only
    by_cases hws0 : (ws1 == (0 : U32)) = true
    · rw [if_pos hws0]
      refine ⟨false, h, rfl, ?_, fun hf => by cases hf⟩
      constructor
      · intro hf; cases hf
      · rintro ⟨_, _, _, mb, lastW, hmb1, _, hlw1, hlw_le, hkraft⟩
        have hws_z : ws1.toNat = 0 := by have := eq_of_beq hws0; subst this; rfl
        have hpow_le : 2 ^ (lastW - 1) ≤ 2 ^ (mb - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hmb_split : 2 ^ mb = 2 ^ (mb - 1) + 2 ^ (mb - 1) := by
          have : mb = (mb - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ]
          omega
        have hpow_pos : 0 < 2 ^ (mb - 1) := Nat.pow_pos (by omega)
        omega
    · rw [if_neg hws0]
      have hws_ne0 : ws1 ≠ (0 : U32) := fun heq => hws0 (by rw [heq]; rfl)
      obtain ⟨hb_ws, hhb_eq, hhb0, hhb31, hhb_ge, hhb_lt⟩ := highest_bit_u32_spec ws1 hws_ne0
      rw [hhb_eq, result_bind_ok]
      let max_bits : I64 := hb_ws + (1 : I64)
      have h1_toInt : (1 : I64).toInt = 1 := rfl
      have hmb_toInt : max_bits.toInt = hb_ws.toInt + 1 := by
        rw [i64_add_toInt (by rw [h1_toInt]; omega) (by rw [h1_toInt]; omega), h1_toInt]
      by_cases hmb_gt11 : max_bits > (11 : I64)
      · rw [if_pos hmb_gt11]
        refine ⟨false, h, rfl, ?_, fun hf => by cases hf⟩
        constructor
        · intro hf; cases hf
        · rintro ⟨_, _, _, mb, lastW, _, hmb_le11, _, _, hkraft⟩
          have hgt11 : 11 < max_bits.toInt := Int64.lt_iff_toInt_lt.mp hmb_gt11
          have hpow11 : 2 ^ 11 ≤ 2 ^ hb_ws.toInt.toNat := Nat.pow_le_pow_right (by omega) (by omega)
          have hpowmb : 2 ^ mb ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) hmb_le11
          have hpow_pos : 0 < 2 ^ (lastW - 1) := Nat.pow_pos (by omega)
          omega
      · rw [if_neg hmb_gt11]
        have hmb1 : 1 ≤ max_bits.toInt := by omega
        have hmb11 : max_bits.toInt ≤ 11 := by
          have : ¬ ((11 : I64).toInt < max_bits.toInt) := fun hlt => hmb_gt11 (Int64.lt_iff_toInt_lt.mpr hlt)
          have h11 : (11 : I64).toInt = 11 := rfl
          omega
        have hmb_u32 : (u64ToU32 (i64ToU64 max_bits)).toNat = max_bits.toInt.toNat := by
          rw [u64ToU32_toNat, i64ToU64_toNat_of_nonneg (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        obtain ⟨hsh_mb_ok, hsh_mb_val⟩ := u32Shl_one_of_lt (s := u64ToU32 (i64ToU64 max_bits)) (by omega)
        rw [hsh_mb_ok, result_bind_ok]
        let leftover : U32 := ((1 : U32) <<< u64ToU32 (i64ToU64 max_bits)) - ws1
        have hws_lt_mb : ws1.toNat < 2 ^ max_bits.toInt.toNat := by
          have : hb_ws.toInt.toNat + 1 = max_bits.toInt.toNat := by omega
          rw [← this]; exact hhb_lt
        have hleft_nat : leftover.toNat = 2 ^ max_bits.toInt.toNat - ws1.toNat := by
          have hle : ws1 ≤ ((1 : U32) <<< u64ToU32 (i64ToU64 max_bits)) := by
            rw [UInt32.le_iff_toNat_le, hsh_mb_val, hmb_u32]; omega
          rw [UInt32.toNat_sub_of_le _ _ hle, hsh_mb_val, hmb_u32]
        by_cases hbad_left : ((leftover == (0 : U32)) || ((leftover &&& (leftover - (1 : U32))) != (0 : U32))) = true
        · rw [if_pos hbad_left]
          refine ⟨false, h, rfl, ?_, fun hf => by cases hf⟩
          constructor
          · intro hf; cases hf
          · rintro ⟨_, _, _, mb, lastW, hmb1', _, hlw1', hlw_le', hkraft'⟩
            have hmb_eq : mb = max_bits.toInt.toNat := by
              have hpow_le : 2 ^ (lastW - 1) ≤ 2 ^ (mb - 1) := Nat.pow_le_pow_right (by omega) (by omega)
              have hmb_split : 2 ^ mb = 2 ^ (mb - 1) + 2 ^ (mb - 1) := by
                have : mb = (mb - 1) + 1 := by omega
                conv => lhs; rw [this, Nat.pow_succ]
                omega
              have hlo_mb : 2 ^ (mb - 1) ≤ ws1.toNat := by omega
              have hhi_mb : ws1.toNat < 2 ^ mb := by
                have := Nat.pow_pos (a := 2) (n := lastW - 1) (by omega); omega
              by_cases hlt : mb < max_bits.toInt.toNat
              · have : 2 ^ mb ≤ 2 ^ hb_ws.toInt.toNat := Nat.pow_le_pow_right (by omega) (by omega)
                omega
              · by_cases hgt : max_bits.toInt.toNat < mb
                · have : 2 ^ max_bits.toInt.toNat ≤ 2 ^ (mb - 1) := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                · omega
            have hleft_pow2 : leftover.toNat = 2 ^ (lastW - 1) := by
              rw [hleft_nat, hws1, ← hmb_eq, ← hkraft']
              exact Nat.add_sub_cancel_left _ _
            have hleft_ne0 : leftover ≠ (0 : U32) := by
              intro hz; have : leftover.toNat = 0 := by rw [hz]; rfl
              have := Nat.pow_pos (a := 2) (n := lastW - 1) (by omega); omega
            have hleft_and : (leftover &&& (leftover - (1 : U32))) = (0 : U32) :=
              u32_and_sub_eq_zero_of_pow2 hleft_pow2
            have hbeq0 : (leftover == (0 : U32)) = false := by rw [beq_eq_false_iff_ne]; exact hleft_ne0
            have hbne0 : ((leftover &&& (leftover - (1 : U32))) != (0 : U32)) = false := by
              rw [hleft_and]; rfl
            rw [hbeq0, hbne0] at hbad_left
            exact False.elim (Bool.false_ne_true hbad_left)
        · rw [if_neg hbad_left]
          have hleft_ne0 : leftover ≠ (0 : U32) := by
            intro hz; apply hbad_left
            have : (leftover == (0 : U32)) = true := by rw [hz]; rfl
            simp [this]
          have hleft_pow2_and : (leftover &&& (leftover - (1 : U32))) = (0 : U32) := by
            by_cases heq : (leftover &&& (leftover - (1 : U32))) = (0 : U32)
            · exact heq
            · exfalso; apply hbad_left
              have hne : ((leftover &&& (leftover - (1 : U32))) != (0 : U32)) = true := by
                simp [bne, heq]
              simp [hne]
          obtain ⟨hb_lo, hlo_eq, hlo0, hlo31, hlo_ge, hlo_lt⟩ := highest_bit_u32_spec leftover hleft_ne0
          have hleft_exact : leftover.toNat = 2 ^ hb_lo.toInt.toNat := by
            have hpow2 := u32_pow2_of_and_sub_eq_zero hleft_ne0 hleft_pow2_and
            have hlog_eq : hb_lo.toInt.toNat = (u32Log2 leftover).toNat := by
              have hr : hb_lo = u32ToI64 (u32Log2 leftover) := Result.ok.inj hlo_eq.symm
              subst hr
              have hxlt : (u32Log2 leftover).toNat < 2 ^ 32 := (u32Log2 leftover).toFin.isLt
              have hto : (u32ToI64 (u32Log2 leftover)).toInt = ↑(u32Log2 leftover).toNat := by
                have hnat : (u32ToI64 (u32Log2 leftover)).toBitVec.toNat = (u32Log2 leftover).toNat := by
                  show (u32Log2 leftover).toNat % 2 ^ 64 = (u32Log2 leftover).toNat
                  exact Nat.mod_eq_of_lt (by omega)
                change (u32ToI64 (u32Log2 leftover)).toBitVec.toInt = _
                rw [BitVec.toInt_eq_toNat_cond, hnat]
                simp only [show 2 * (u32Log2 leftover).toNat < 2 ^ 64 by omega, ↓reduceIte]
              rw [hto]; exact Int.toNat_natCast _
            rw [hlog_eq]; exact hpow2
          have hlo_lt_mb : hb_lo.toInt.toNat < max_bits.toInt.toNat := by
            by_cases hlt : hb_lo.toInt.toNat < max_bits.toInt.toNat
            · exact hlt
            · exfalso
              have hpow : 2 ^ max_bits.toInt.toNat ≤ 2 ^ hb_lo.toInt.toNat :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hws_pos : 0 < ws1.toNat := by
                by_cases hp : 0 < ws1.toNat
                · exact hp
                · exfalso; apply hws_ne0
                  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change ws1.toNat = 0; omega))
              omega
          rw [hlo_eq, result_bind_ok]
          let last_w : U8 := i64ToU8 (hb_lo + (1 : I64))
          have hlw_toInt : (hb_lo + (1 : I64)).toInt = hb_lo.toInt + 1 := by
            rw [i64_add_toInt (by rw [h1_toInt]; omega) (by rw [h1_toInt]; omega), h1_toInt]
          have hlw_nat : last_w.toNat = hb_lo.toInt.toNat + 1 := by
            rw [i64ToU8_toNat_of_range (by omega) (by omega), hlw_toInt]; omega
          have hlw1 : 1 ≤ last_w.toNat := by omega
          have hlw_le_mb : last_w.toNat ≤ max_bits.toInt.toNat := by omega
          have hlw_lt13 : (u8ToU64 last_w).toNat < 13 := by rw [u8ToU64_toNat]; omega
          rw [fixedGet_of_lt rc1 (u8ToU64 last_w) hlw_lt13, result_bind_ok,
              fixedSet_of_lt rc1 (u8ToU64 last_w) _ hlw_lt13, result_bind_ok]
          let rc2 : Vector I64 13 := rc1.set (u8ToU64 last_w).toNat (rc1[(u8ToU64 last_w).toNat]'hlw_lt13 + (1 : I64)) hlw_lt13
          let totalCnt : Nat → Nat := fun r => rankCountAux weights r weights.size + if r = last_w.toNat then 1 else 0
          have hrc2 : ∀ r (hr : r < 13), (rc2[r]'hr).toInt = if r = 0 then 0 else (totalCnt r : Int) := by
            intro r hr
            by_cases hreq : r = last_w.toNat
            · subst hreq
              have hidx_eq : (u8ToU64 last_w).toNat = last_w.toNat := u8ToU64_toNat last_w
              simp only [rc2, Vector.getElem_set, hidx_eq, ↓reduceIte]
              have hprev := hrc1 last_w.toNat hr
              have hne0 : ¬ (last_w.toNat = 0) := by omega
              simp only [hne0, ↓reduceIte] at hprev ⊢
              have hcnt_le := rankCountAux_le weights last_w.toNat weights.size
              rw [i64_add_toInt (by rw [hprev, h1_toInt]; omega) (by rw [hprev, h1_toInt]; omega),
                  hprev, h1_toInt]
              simp only [totalCnt, ↓reduceIte, Int.natCast_add]; rfl
            · have hidx_ne : (u8ToU64 last_w).toNat ≠ r := by rw [u8ToU64_toNat]; exact fun h => hreq h.symm
              simp only [rc2, Vector.getElem_set, hidx_ne, ↓reduceIte]
              rw [hrc1 r hr]
              by_cases hr0 : r = 0
              · simp only [hr0, ↓reduceIte]
              · simp only [hr0, ↓reduceIte, totalCnt, hreq, Nat.add_zero]
          have hall_mb : ∀ i (hi : i < weights.size), (weights[i]'hi).toNat ≤ max_bits.toInt.toNat :=
            weight_le_of_weightSum_lt weights max_bits.toInt.toNat (by rw [← hws1]; exact hws_lt_mb)
          have hkraft : weightSum weights + 2 ^ (last_w.toNat - 1) = 2 ^ max_bits.toInt.toNat := by
            have hsub : last_w.toNat - 1 = hb_lo.toInt.toNat := by omega
            rw [hsub, ← hleft_exact, hleft_nat, ← hws1]; omega
          have hpref_eq : rankPrefix totalCnt (max_bits.toInt.toNat + 1) = 2 ^ max_bits.toInt.toNat := by
            rw [rankPrefix_totalCount_eq weights max_bits.toInt.toNat last_w.toNat
                (by omega) (by omega) hlw1 hlw_le_mb hall_mb, hkraft]
          have hpow_mb_le : 2 ^ max_bits.toInt.toNat ≤ 2048 := by
            rw [show (2048 : Nat) = 2 ^ 11 by rfl]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          have hpref_le : rankPrefix totalCnt (max_bits.toInt.toNat + 1) ≤ 2048 := by omega
          unfold rangeLoopIncl
          have h1_le_mb : (1 : I64).toInt ≤ max_bits.toInt := by omega
          rw [if_pos h1_le_mb]
          apply huff_loop2_bind_elim (P := fun res =>
            ∃ (ok : OdinBool) (h' : Huff_Table),
              res = .ok (ok, some h') ∧
              (ok = true ↔
                1 ≤ weights.size ∧
                weights.size ≤ 255 ∧
                (∀ i (hi : i < weights.size), (weights[i]'hi).toNat ≤ 11) ∧
                ∃ mb lastW : Nat,
                  1 ≤ mb ∧ mb ≤ 11 ∧ 1 ≤ lastW ∧ lastW ≤ mb ∧
                  weightSum weights + 2 ^ (lastW - 1) = 2 ^ mb) ∧
              (ok = true →
                huffTableValid h' weights.size ∧
                ∃ lastW : Nat,
                  1 ≤ lastW ∧
                  lastW ≤ h'.max_bits.toInt.toNat ∧
                  weightSum weights + 2 ^ (lastW - 1) = 2 ^ h'.max_bits.toInt.toNat))
            (some h) last_w leftover max_bits rc2 ws1 totalCnt hmb1 hmb11 hrc2
            (fun r hr1 hrmb => Nat.le_trans (rankPrefix_mono totalCnt (by omega)) hpref_le)
          · intro w cur ri; rfl
          · intro cur2 ri2 hcur2 hri2
            dsimp only
            have hmb_sh_toInt : (u64ToI64 (i64ToU64 max_bits)).toInt = max_bits.toInt := by
              have hu := i64ToU64_toNat_of_nonneg (x := max_bits) (by omega)
              rw [u64ToI64_toInt_of_lt (by omega), hu]; omega
            obtain ⟨hsh_mb64_ok, hsh_mb64_val⟩ := i64Shl_of_nonneg (a := (1 : I64))
              (s := u64ToI64 (i64ToU64 max_bits)) (by omega) (by omega) (by omega)
              (by rw [h1_toInt, hmb_sh_toInt]; omega)
            rw [hsh_mb64_ok, result_bind_ok]
            have hcur2_eq : cur2 = ((1 : I64) <<< u64ToI64 (i64ToU64 max_bits)) := by
              apply Int64.toInt_inj.mp
              rw [hcur2, hpref_eq, hsh_mb64_val, h1_toInt, hmb_sh_toInt, Int.one_mul]
            have hcur_ne_false : (cur2 != ((1 : I64) <<< u64ToI64 (i64ToU64 max_bits))) = false := by
              rw [hcur2_eq]; simp [bne]
            rw [if_neg (by rw [hcur_ne_false]; exact Bool.false_ne_true)]
            rw [if_neg hlen_ok]
            apply huff_loop3_bind_elim (P := fun res =>
              ∃ (ok : OdinBool) (h' : Huff_Table),
                res = .ok (ok, some h') ∧
                (ok = true ↔
                  1 ≤ weights.size ∧
                  weights.size ≤ 255 ∧
                  (∀ i (hi : i < weights.size), (weights[i]'hi).toNat ≤ 11) ∧
                  ∃ mb lastW : Nat,
                    1 ≤ mb ∧ mb ≤ 11 ∧ 1 ≤ lastW ∧ lastW ≤ mb ∧
                    weightSum weights + 2 ^ (lastW - 1) = 2 ^ mb) ∧
                (ok = true →
                  huffTableValid h' weights.size ∧
                  ∃ lastW : Nat,
                    1 ≤ lastW ∧
                    lastW ≤ h'.max_bits.toInt.toNat ∧
                    weightSum weights + 2 ^ (lastW - 1) = 2 ^ h'.max_bits.toInt.toNat))
              weights cur2 max_bits last_w leftover ws1 rc2 h ri2 totalCnt
              hlen255 hmb1 hmb11 hall_mb hpref_le
              (fun r => by simp only [totalCnt]; omega) hri2
            · intro w s h_cur ri
              rfl
            · intro entry nb ri' slots start k h_i
              simp only [derefMut, result_bind_ok, result_pure_eq]
            · intro h3 ri3 hri3 hent3
              dsimp only
              refine (fun hfill_last' => ?_) (huff_fill_sym_step h3 ri3 max_bits
                (i64ToU8 (Int64.ofInt (weights.size : Int))) last_w
                totalCnt (fun r => rankCountAux weights r weights.size)
                hmb1 hmb11 hlw_le_mb hpref_le
                (fun _ => by simp only [totalCnt, ↓reduceIte]; omega)
                hri3
                (fun k __bst_241 => do
                  let __do_lift ← derefMut __bst_241.2.1
                  let __do_lift_5 ← fixedSetI64 __do_lift.entries (__bst_241.2.2.2.2.2 + k) __bst_241.1
                  Result.ok (LoopStep.cont (__bst_241.1, some { __do_lift with entries := __do_lift_5 },
                    __bst_241.2.2.1, __bst_241.2.2.2.1, __bst_241.2.2.2.2.1, __bst_241.2.2.2.2.2)))
                (fun entry nb ri' slots start k h_i => by
                  simp only [derefMut, result_bind_ok, result_pure_eq]))
              rcases hfill_last' with ⟨h4, ri4, hfill_last, _, hent_last⟩
              change ∃ ok h', (do
                let __inl_254 ← (if (last_w == (0 : U8)) = true then Result.ok (some h3, some ri3)
                  else do
                    let __do_lift ← i64Shl (1 : I64) (u64ToI64 (u8ToU64 (last_w - (1 : U8))))
                    let __do_lift_1 ← derefMut (some ri3)
                    let __do_lift_2 ← fixedGet __do_lift_1 (u8ToU64 last_w)
                    let __do_lift_3 ← derefMut (some ri3)
                    let __do_lift_4 ← fixedSet __do_lift_3 (u8ToU64 last_w) (__do_lift_2 + __do_lift)
                    let __do_lift ← rangeLoop (0 : I64) __do_lift
                      ({ sym := i64ToU8 (Int64.ofInt (weights.size : Int)),
                         num_bits := i64ToU8 ((max_bits + (1 : I64)) - u8ToI64 last_w) },
                       some h3, i64ToU8 ((max_bits + (1 : I64)) - u8ToI64 last_w), some __do_lift_4, __do_lift, __do_lift_2)
                      (fun k __bst_241 => do
                        let __do_lift ← derefMut __bst_241.2.1
                        let __do_lift_5 ← fixedSetI64 __do_lift.entries (__bst_241.2.2.2.2.2 + k) __bst_241.1
                        Result.ok (LoopStep.cont (__bst_241.1, some { __do_lift with entries := __do_lift_5 },
                          __bst_241.2.2.1, __bst_241.2.2.2.1, __bst_241.2.2.2.2.1, __bst_241.2.2.2.2.2)))
                    match __do_lift with
                    | .ret r => Result.ok r
                    | .done d => Result.ok (d.2.1, d.2.2.2.1))
                let _ ← derefMut __inl_254.2
                let __do_lift ← derefMut __inl_254.1
                let __do_lift ← derefMut (some { __do_lift with max_bits := max_bits })
                Result.ok (true, some { __do_lift with ready := true })) = Result.ok (ok, some h') ∧ _
              rw [hfill_last, result_bind_ok]
              simp only [derefMut, result_bind_ok, result_pure_eq]
              let h_final : Huff_Table := { h4 with max_bits := max_bits, ready := true }
              refine ⟨true, h_final, rfl, ?_, ?_⟩
              · exact ⟨fun _ => ⟨hlen1, hlen255, hall, max_bits.toInt.toNat, last_w.toNat, by omega, by omega, hlw1, hlw_le_mb, hkraft⟩, fun _ => rfl⟩
              · intro _
                refine ⟨?_, last_w.toNat, hlw1, hlw_le_mb, hkraft⟩
                refine ⟨rfl, hmb1, hmb11, ?_⟩
                intro idx hidx_lt
                have hidx_2048 : idx < 2048 := Nat.lt_of_lt_of_le hidx_lt hpow_mb_le
                refine ⟨hidx_2048, ?_⟩
                have hidx_pref : idx < rankPrefix totalCnt (max_bits.toInt.toNat + 1) := by
                  rw [hpref_eq]; exact hidx_lt
                obtain ⟨r, hr1, hrmb, hrlo, hrhi⟩ := rankPrefix_partition totalCnt max_bits.toInt.toNat idx hidx_pref
                rw [rankPrefix_succ_pos totalCnt hr1] at hrhi
                have hlast_sym_le : (i64ToU8 (Int64.ofInt (weights.size : Int))).toNat ≤ weights.size := by
                  rw [i64ToU8_toNat_of_range (by omega) (by omega), hlen_toInt]; omega
                have hstep := hent_last idx hidx_2048
                by_cases hin : last_w.toNat > 0 ∧
                    rankPrefix totalCnt last_w.toNat + rankCountAux weights last_w.toNat weights.size * 2 ^ (last_w.toNat - 1) ≤ idx ∧
                    idx < rankPrefix totalCnt last_w.toNat + (rankCountAux weights last_w.toNat weights.size + 1) * 2 ^ (last_w.toNat - 1)
                · rw [if_pos hin] at hstep
                  change 1 ≤ (h4.entries[idx]'hidx_2048).num_bits.toNat ∧
                    (h4.entries[idx]'hidx_2048).num_bits.toNat ≤ max_bits.toInt.toNat ∧
                    (h4.entries[idx]'hidx_2048).sym.toNat ≤ weights.size
                  rw [hstep.1, hstep.2]
                  exact ⟨by omega, by omega, hlast_sym_le⟩
                · rw [if_neg hin] at hstep
                  change 1 ≤ (h4.entries[idx]'hidx_2048).num_bits.toNat ∧
                    (h4.entries[idx]'hidx_2048).num_bits.toNat ≤ max_bits.toInt.toNat ∧
                    (h4.entries[idx]'hidx_2048).sym.toNat ≤ weights.size
                  rw [hstep]
                  by_cases hreq : r = last_w.toNat
                  · subst hreq
                    simp only [totalCnt, ↓reduceIte] at hrhi
                    have hlt_old : idx < rankPrefix totalCnt last_w.toNat +
                        rankCountAux weights last_w.toNat weights.size * 2 ^ (last_w.toNat - 1) := by
                      by_cases hlt' : idx < rankPrefix totalCnt last_w.toNat +
                          rankCountAux weights last_w.toNat weights.size * 2 ^ (last_w.toNat - 1)
                      · exact hlt'
                      · exfalso; exact hin ⟨hlw1, by omega, hrhi⟩
                    exact hent3 last_w.toNat hr1 hrmb idx hidx_2048 hrlo hlt_old
                  · simp only [totalCnt, hreq, ↓reduceIte, Nat.add_zero] at hrhi
                    exact hent3 r hr1 hrmb idx hidx_2048 hrlo hrhi

-- Helper: slicing the first 3 elements of a 256-element Vector without unfolding Vector.replicate 256
private theorem sliceSub_vec256_3 (v : Vector U8 256) (a b c : U8)
    (h0 : v[0] = a) (h1 : v[1] = b) (h2 : v[2] = c) :
    sliceSub v.toArray (0 : I64) (3 : I64) = .ok #[a, b, c] := by
  unfold sliceSub
  have h0neg : ¬ ((0 : I64).toInt < 0) := by decide
  have hgt : ¬ ((0 : I64).toInt > (3 : I64).toInt) := by decide
  have hhi : ¬ ((3 : I64).toInt.toNat > v.toArray.size) := by rw [v.size_toArray]; decide
  simp only [h0neg, hgt, hhi, ↓reduceIte]
  congr 1
  apply Array.ext
  · simp [v.size_toArray]
  · intro i hi1 hi2
    have hi3 : i < 3 := by simpa using hi2
    rw [Array.getElem_extract]
    have h0n : (0 : I64).toInt.toNat = 0 := rfl
    simp only [h0n, Nat.zero_add]
    have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi012 with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

/-- Concrete RFC 8878 direct-header Huffman vector (`#[130, 0x22, 0x20]` -> explicit weights `[2, 2, 2]`):
    for ANY `fuel` and ANY starting table `h`, `huff_read_table` consumes 3 bytes, returns `ok = true`,
    and builds a valid 3-bit (`max_bits = 3`) Huffman table over 4 symbols (`0..3`) with zero UB. -/
theorem huff_read_table_direct_vector (fuel : Nat) (h : Huff_Table) :
    ∃ h' : Huff_Table,
      huff_read_table fuel huffDirect4SymVec (some h) = .ok (((3 : I64), true), some h') ∧
      h'.max_bits = (3 : I64) ∧
      huffTableValid h' 3 := by
  unfold huff_read_table huffDirect4SymVec sliceLen
  simp only [show ¬ (((#[(130 : U8), 0x22, 0x20] : OdinSlice U8).size : Int) > i64MaxInt) by decide,
             ↓reduceIte, result_bind_ok,
             show (Int64.ofInt ((#[(130 : U8), 0x22, 0x20] : OdinSlice U8).size : Int) == (0 : I64)) = false by decide,
             Bool.false_eq_true]
  unfold sliceGet
  simp only [show ¬ ((0 : I64).toInt < 0) by decide,
             show (0 : I64).toInt.toNat < (#[(130 : U8), 0x22, 0x20] : OdinSlice U8).size by decide,
             ↓reduceDIte, result_bind_ok,
             show u8ToI64 ((#[(130 : U8), 0x22, 0x20] : OdinSlice U8)[(0 : I64).toInt.toNat]) ≥ (128 : I64) by decide,
             ↓reduceIte,
             show i64Shr ((u8ToI64 ((#[(130 : U8), 0x22, 0x20] : OdinSlice U8)[(0 : I64).toInt.toNat]) - (127 : I64)) + (1 : I64)) (1 : I64) = .ok (2 : I64) by decide,
             show ¬ ((1 : I64) + (2 : I64) > Int64.ofInt ((#[(130 : U8), 0x22, 0x20] : OdinSlice U8).size : Int)) by decide]
  unfold rangeLoop
  simp only [show (0 : I64).toInt < (u8ToI64 ((#[(130 : U8), 0x22, 0x20] : OdinSlice U8)[(0 : I64).toInt.toNat]) - (127 : I64)).toInt by decide,
             ↓reduceIte,
             show ((u8ToI64 ((#[(130 : U8), 0x22, 0x20] : OdinSlice U8)[(0 : I64).toInt.toNat]) - (127 : I64)).toInt - (0 : I64).toInt).toNat = 3 by decide]
  -- Iteration i = 0
  unfold rangeLoopNat
  rw [show i64Shr (Int64.ofInt (0 : I64).toInt) (1 : I64) = .ok (0 : I64) by decide, result_bind_ok]
  simp only [show ¬ (((1 : I64) + (0 : I64)).toInt < 0) by decide,
             show ((1 : I64) + (0 : I64)).toInt.toNat < (#[(130 : U8), 0x22, 0x20] : OdinSlice U8).size by decide,
             ↓reduceDIte, result_bind_ok,
             show ((Int64.ofInt (0 : I64).toInt &&& (1 : I64)) == (0 : I64)) = true by decide, ↓reduceIte,
             show u8Shr ((#[(130 : U8), 0x22, 0x20] : OdinSlice U8)[((1 : I64) + (0 : I64)).toInt.toNat]) (4 : U8) = .ok (2 : U8) by decide,
             result_pure_eq]
  rw [fixedSetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) (2 : U8) (by decide) (by decide), result_bind_ok, result_bind_ok]
  dsimp only
  -- Iteration i = 1
  unfold rangeLoopNat
  rw [show i64Shr (Int64.ofInt ((0 : I64).toInt + 1)) (1 : I64) = .ok (0 : I64) by decide, result_bind_ok]
  simp only [show ¬ (((1 : I64) + (0 : I64)).toInt < 0) by decide,
             show ((1 : I64) + (0 : I64)).toInt.toNat < (#[(130 : U8), 0x22, 0x20] : OdinSlice U8).size by decide,
             ↓reduceDIte, result_bind_ok,
             show ((Int64.ofInt ((0 : I64).toInt + 1) &&& (1 : I64)) == (0 : I64)) = false by decide,
             Bool.false_eq_true, ↓reduceIte, result_pure_eq]
  rw [fixedSetI64_of_lt _ (Int64.ofInt ((0 : I64).toInt + 1)) _ (by decide) (by decide), result_bind_ok, result_bind_ok]
  dsimp only
  -- Iteration i = 2
  unfold rangeLoopNat
  rw [show i64Shr (Int64.ofInt ((0 : I64).toInt + 1 + 1)) (1 : I64) = .ok (1 : I64) by decide, result_bind_ok]
  simp only [show ¬ (((1 : I64) + (1 : I64)).toInt < 0) by decide,
             show ((1 : I64) + (1 : I64)).toInt.toNat < (#[(130 : U8), 0x22, 0x20] : OdinSlice U8).size by decide,
             ↓reduceDIte, result_bind_ok,
             show ((Int64.ofInt ((0 : I64).toInt + 1 + 1) &&& (1 : I64)) == (0 : I64)) = true by decide, ↓reduceIte,
             show u8Shr ((#[(130 : U8), 0x22, 0x20] : OdinSlice U8)[((1 : I64) + (1 : I64)).toInt.toNat]) (4 : U8) = .ok (2 : U8) by decide,
             result_pure_eq]
  rw [fixedSetI64_of_lt _ (Int64.ofInt ((0 : I64).toInt + 1 + 1)) (2 : U8) (by decide) (by decide), result_bind_ok, result_bind_ok]
  dsimp only
  unfold rangeLoopNat
  simp only [result_bind_ok]
  rw [show (u8ToI64 ((#[(130 : U8), 0x22, 0x20] : OdinSlice U8)[(0 : I64).toInt.toNat]) - (127 : I64)) = (3 : I64) by decide]
  rw [sliceSub_vec256_3 _ (2 : U8) (2 : U8) (2 : U8)
        (by simp only [Vector.getElem_set, show (Int64.ofInt ((0 : I64).toInt + 1 + 1)).toInt.toNat ≠ 0 by decide,
              show (Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat ≠ 0 by decide,
              show (Int64.ofInt (0 : I64).toInt).toInt.toNat = 0 by decide, ↓reduceIte])
        (by simp only [Vector.getElem_set, show (Int64.ofInt ((0 : I64).toInt + 1 + 1)).toInt.toNat ≠ 1 by decide,
              show (Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat = 1 by decide, ↓reduceIte]; rfl)
        (by simp only [Vector.getElem_set, show (Int64.ofInt ((0 : I64).toInt + 1 + 1)).toInt.toNat = 2 by decide, ↓reduceIte]),
      result_bind_ok]
  obtain ⟨ok, h', hbuild, hiff, hvalid⟩ :=
    huff_build_kraft_iff_and_no_bounds_check_safe h (#[(2 : U8), 2, 2] : OdinSlice U8) (by decide)
  have hok : ok = true := hiff.mpr ⟨by decide, by decide,
    fun i hi => by
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
        have : (#[(2 : U8), 2, 2] : OdinSlice U8).size = 3 := rfl; omega
      rcases hi3 with rfl | rfl | rfl <;> (change (2 : U8).toNat ≤ 11; decide),
    3, 2, by omega, by omega, by omega, by omega, by decide⟩
  subst hok
  obtain ⟨htv, lastW, hlw1, hlw_le, hkraft⟩ := hvalid rfl
  have hws6 : weightSum (#[(2 : U8), 2, 2] : OdinSlice U8) = 6 := by decide
  rw [hws6] at hkraft
  have hmb3_nat : h'.max_bits.toInt.toNat = 3 := by
    have hmb1 := htv.2.1
    have hmb11 := htv.2.2.1
    have hpow_le : 2 ^ (lastW - 1) ≤ 2 ^ (h'.max_bits.toInt.toNat - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsplit : 2 ^ h'.max_bits.toInt.toNat =
        2 ^ (h'.max_bits.toInt.toNat - 1) + 2 ^ (h'.max_bits.toInt.toNat - 1) := by
      have : h'.max_bits.toInt.toNat = (h'.max_bits.toInt.toNat - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
      omega
    by_cases hlt : h'.max_bits.toInt.toNat < 3
    · have : 2 ^ h'.max_bits.toInt.toNat ≤ 2 ^ 2 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.pow_pos (a := 2) (n := lastW - 1) (by omega)
      omega
    · by_cases hgt : 3 < h'.max_bits.toInt.toNat
      · have : 2 ^ 3 ≤ 2 ^ (h'.max_bits.toInt.toNat - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · omega
  have hmb3 : h'.max_bits = (3 : I64) := by
    apply Int64.toInt_inj.mp
    have h1 := htv.2.1
    have h3 : (3 : I64).toInt = 3 := rfl
    omega
  rw [hbuild, result_bind_ok]
  refine ⟨h', rfl, hmb3, htv⟩

/-- Concrete RFC 8878 direct-header Huffman bad-Kraft rejection vector (`#[130, 0x22, 0x10]` ->
    explicit weights `[2, 2, 1]`, weight sum `5`, leftover `3` not a power of 2):
    for ANY `fuel` and ANY `h`, `huff_read_table` cleanly rejects with `consumed = 0, ok = false`. -/
theorem huff_read_table_direct_bad_kraft_rejected (fuel : Nat) (h : Huff_Table) :
    huff_read_table fuel huffDirectBadKraftVec (some h) = .ok (((0 : I64), false), some h) := by
  unfold huff_read_table huffDirectBadKraftVec sliceLen
  simp only [show ¬ (((#[(130 : U8), 0x22, 0x10] : OdinSlice U8).size : Int) > i64MaxInt) by decide,
             ↓reduceIte, result_bind_ok,
             show (Int64.ofInt ((#[(130 : U8), 0x22, 0x10] : OdinSlice U8).size : Int) == (0 : I64)) = false by decide,
             Bool.false_eq_true]
  unfold sliceGet
  simp only [show ¬ ((0 : I64).toInt < 0) by decide,
             show (0 : I64).toInt.toNat < (#[(130 : U8), 0x22, 0x10] : OdinSlice U8).size by decide,
             ↓reduceDIte, result_bind_ok,
             show u8ToI64 ((#[(130 : U8), 0x22, 0x10] : OdinSlice U8)[(0 : I64).toInt.toNat]) ≥ (128 : I64) by decide,
             ↓reduceIte,
             show i64Shr ((u8ToI64 ((#[(130 : U8), 0x22, 0x10] : OdinSlice U8)[(0 : I64).toInt.toNat]) - (127 : I64)) + (1 : I64)) (1 : I64) = .ok (2 : I64) by decide,
             show ¬ ((1 : I64) + (2 : I64) > Int64.ofInt ((#[(130 : U8), 0x22, 0x10] : OdinSlice U8).size : Int)) by decide]
  unfold rangeLoop
  simp only [show (0 : I64).toInt < (u8ToI64 ((#[(130 : U8), 0x22, 0x10] : OdinSlice U8)[(0 : I64).toInt.toNat]) - (127 : I64)).toInt by decide,
             ↓reduceIte,
             show ((u8ToI64 ((#[(130 : U8), 0x22, 0x10] : OdinSlice U8)[(0 : I64).toInt.toNat]) - (127 : I64)).toInt - (0 : I64).toInt).toNat = 3 by decide]
  unfold rangeLoopNat
  rw [show i64Shr (Int64.ofInt (0 : I64).toInt) (1 : I64) = .ok (0 : I64) by decide, result_bind_ok]
  simp only [show ¬ (((1 : I64) + (0 : I64)).toInt < 0) by decide,
             show ((1 : I64) + (0 : I64)).toInt.toNat < (#[(130 : U8), 0x22, 0x10] : OdinSlice U8).size by decide,
             ↓reduceDIte, result_bind_ok,
             show ((Int64.ofInt (0 : I64).toInt &&& (1 : I64)) == (0 : I64)) = true by decide, ↓reduceIte,
             show u8Shr ((#[(130 : U8), 0x22, 0x10] : OdinSlice U8)[((1 : I64) + (0 : I64)).toInt.toNat]) (4 : U8) = .ok (2 : U8) by decide,
             result_pure_eq]
  rw [fixedSetI64_of_lt _ (Int64.ofInt (0 : I64).toInt) (2 : U8) (by decide) (by decide), result_bind_ok, result_bind_ok]
  dsimp only
  unfold rangeLoopNat
  rw [show i64Shr (Int64.ofInt ((0 : I64).toInt + 1)) (1 : I64) = .ok (0 : I64) by decide, result_bind_ok]
  simp only [show ¬ (((1 : I64) + (0 : I64)).toInt < 0) by decide,
             show ((1 : I64) + (0 : I64)).toInt.toNat < (#[(130 : U8), 0x22, 0x10] : OdinSlice U8).size by decide,
             ↓reduceDIte, result_bind_ok,
             show ((Int64.ofInt ((0 : I64).toInt + 1) &&& (1 : I64)) == (0 : I64)) = false by decide,
             Bool.false_eq_true, ↓reduceIte, result_pure_eq]
  rw [fixedSetI64_of_lt _ (Int64.ofInt ((0 : I64).toInt + 1)) _ (by decide) (by decide), result_bind_ok, result_bind_ok]
  dsimp only
  unfold rangeLoopNat
  rw [show i64Shr (Int64.ofInt ((0 : I64).toInt + 1 + 1)) (1 : I64) = .ok (1 : I64) by decide, result_bind_ok]
  simp only [show ¬ (((1 : I64) + (1 : I64)).toInt < 0) by decide,
             show ((1 : I64) + (1 : I64)).toInt.toNat < (#[(130 : U8), 0x22, 0x10] : OdinSlice U8).size by decide,
             ↓reduceDIte, result_bind_ok,
             show ((Int64.ofInt ((0 : I64).toInt + 1 + 1) &&& (1 : I64)) == (0 : I64)) = true by decide, ↓reduceIte,
             show u8Shr ((#[(130 : U8), 0x22, 0x10] : OdinSlice U8)[((1 : I64) + (1 : I64)).toInt.toNat]) (4 : U8) = .ok (1 : U8) by decide,
             result_pure_eq]
  rw [fixedSetI64_of_lt _ (Int64.ofInt ((0 : I64).toInt + 1 + 1)) (1 : U8) (by decide) (by decide), result_bind_ok, result_bind_ok]
  dsimp only
  unfold rangeLoopNat
  simp only [result_bind_ok]
  rw [show (u8ToI64 ((#[(130 : U8), 0x22, 0x10] : OdinSlice U8)[(0 : I64).toInt.toNat]) - (127 : I64)) = (3 : I64) by decide]
  rw [sliceSub_vec256_3 _ (2 : U8) (2 : U8) (1 : U8)
        (by simp only [Vector.getElem_set, show (Int64.ofInt ((0 : I64).toInt + 1 + 1)).toInt.toNat ≠ 0 by decide,
              show (Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat ≠ 0 by decide,
              show (Int64.ofInt (0 : I64).toInt).toInt.toNat = 0 by decide, ↓reduceIte])
        (by simp only [Vector.getElem_set, show (Int64.ofInt ((0 : I64).toInt + 1 + 1)).toInt.toNat ≠ 1 by decide,
              show (Int64.ofInt ((0 : I64).toInt + 1)).toInt.toNat = 1 by decide, ↓reduceIte]; rfl)
        (by simp only [Vector.getElem_set, show (Int64.ofInt ((0 : I64).toInt + 1 + 1)).toInt.toNat = 2 by decide, ↓reduceIte]),
      result_bind_ok]
  -- `huff_build` rejects `[2, 2, 1]` because weight_sum = 5, leftover = 3 (not a power of 2), leaving `h` unmodified!
  have hbuild_false : huff_build (some h) (#[(2 : U8), 2, 1] : OdinSlice U8) = .ok (false, some h) := by
    unfold huff_build sliceLen
    simp only [show ¬ (((#[(2 : U8), 2, 1] : OdinSlice U8).size : Int) > i64MaxInt) by decide,
               ↓reduceIte, result_bind_ok,
               show (Int64.ofInt ((#[(2 : U8), 2, 1] : OdinSlice U8).size : Int) == (0 : I64)) = false by decide,
               show ¬ (Int64.ofInt ((#[(2 : U8), 2, 1] : OdinSlice U8).size : Int) > (255 : I64)) by decide,
               Bool.false_eq_true, result_pure_eq]
    unfold sliceLoop
    rw [ite_eq_right (by decide)]
    apply huff_loop1_bind_elim (P := fun res => res = .ok (false, some h)) h (#[(2 : U8), 2, 1] : OdinSlice U8) (by decide)
    · intro w idx rc ws
      by_cases hw11 : w > (11 : U8)
      · rw [ite_eq_left hw11, ite_eq_left hw11]; rfl
      · rw [ite_eq_right hw11, ite_eq_right hw11]
        by_cases hw0 : w > (0 : U8)
        · rw [ite_eq_left hw0, ite_eq_left hw0]; rfl
        · rw [ite_eq_right hw0, ite_eq_right hw0]; rfl
    · intro _; rfl
    · intro _ _ ws1 hws1 _
      dsimp only
      have hws_val : ws1 = (5 : U32) := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change ws1.toNat = 5; rw [hws1]; decide
      rw [hws_val]
      simp only [show ((5 : U32) == (0 : U32)) = false by decide, Bool.false_eq_true, ↓reduceIte,
                 show highest_bit_u32 (5 : U32) = .ok (2 : I64) by decide, result_bind_ok,
                 show ¬ ((2 : I64) + (1 : I64) > (11 : I64)) by decide,
                 show u32Shl (1 : U32) (u64ToU32 (i64ToU64 ((2 : I64) + (1 : I64)))) = .ok (8 : U32) by decide,
                 show ((((8 : U32) - (5 : U32)) == (0 : U32)) || ((((8 : U32) - (5 : U32)) &&& (((8 : U32) - (5 : U32)) - (1 : U32))) != (0 : U32))) = true by decide,
                 result_pure_eq]
  rw [hbuild_false, result_bind_ok]
  rfl

end TinyQueryVerified.Stage19ZstdProof
