import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage25MorselSpanCaptured
import TinyQueryVerified.Stage25MorselSpanSpec

namespace TinyQueryVerified.Stage25MorselSpanProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage25MorselSpanCaptured
open TinyQueryVerified.Stage25MorselSpanSpec

/-! ## Signed/unsigned 64-bit arithmetic bridge helpers -/

private theorem int64_ofInt_toInt_range {n : Int}
    (hlo : i64MinInt ≤ n) (hhi : n ≤ i64MaxInt) :
    (Int64.ofInt n).toInt = n := by
  rw [Int64.toInt_ofInt]
  unfold i64MinInt at hlo
  unfold i64MaxInt at hhi
  change Int.bmod n (2 ^ 64) = n
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem satSpanMath_bounds (base top : I64) :
    0 ≤ satSpanMath base.toInt top.toInt ∧ satSpanMath base.toInt top.toInt ≤ i64MaxInt := by
  unfold satSpanMath i64MaxInt
  by_cases h : top.toInt < base.toInt
  · simp [h]
  · simp only [h, ↓reduceIte]
    omega

private theorem satSpanSpec_toInt (base top : I64) :
    (satSpanSpec base top).toInt = satSpanMath base.toInt top.toInt := by
  unfold satSpanSpec
  have ⟨hlo, hhi⟩ := satSpanMath_bounds base top
  exact int64_ofInt_toInt_range (by unfold i64MinInt; omega) hhi

private theorem i64ToU64_sub_toNat {base top : I64} (hle : base.toInt ≤ top.toInt) :
    ((i64ToU64 top - i64ToU64 base).toNat : Int) = top.toInt - base.toInt := by
  have hblo := Int64.le_toInt base
  have hbhi := Int64.toInt_lt base
  have htlo := Int64.le_toInt top
  have hthi := Int64.toInt_lt top
  -- Express UInt64.toNat via BitVec.toNat and Int64.toInt via BitVec.toInt
  have hsub : (i64ToU64 top - i64ToU64 base).toNat =
      (top.toUInt64.toNat + (2 ^ 64 - base.toUInt64.toNat)) % 2 ^ 64 := by
    unfold i64ToU64
    rw [UInt64.toNat_sub, Nat.add_comm]
  have hbt : (base.toUInt64.toNat : Int) =
      if base.toInt < 0 then base.toInt + 2 ^ 64 else base.toInt := by
    have hbv : base.toInt = base.toBitVec.toInt := rfl
    have hun : base.toUInt64.toNat = base.toBitVec.toNat := rfl
    rw [hun, hbv, BitVec.toInt_eq_toNat_cond]
    have hlt := base.toBitVec.isLt
    split <;> omega
  have htt : (top.toUInt64.toNat : Int) =
      if top.toInt < 0 then top.toInt + 2 ^ 64 else top.toInt := by
    have hbv : top.toInt = top.toBitVec.toInt := rfl
    have hun : top.toUInt64.toNat = top.toBitVec.toNat := rfl
    rw [hun, hbv, BitVec.toInt_eq_toNat_cond]
    have hlt := top.toBitVec.isLt
    split <;> omega
  rw [hsub]
  have hbn_le : base.toUInt64.toNat ≤ 2 ^ 64 := Nat.le_of_lt base.toUInt64.toBitVec.isLt
  have hmod : (((top.toUInt64.toNat + (2 ^ 64 - base.toUInt64.toNat)) % 2 ^ 64 : Nat) : Int) =
      (((top.toUInt64.toNat : Int) + (2 ^ 64 - (base.toUInt64.toNat : Int))) % (2 ^ 64 : Int)) := by
    omega
  rw [hmod, hbt, htt]
  split <;> split <;> omega

private theorem u64MaxI64_toNat :
    (i64ToU64 (Int64.ofInt i64MaxInt)).toNat = 2 ^ 63 - 1 := by
  decide

private theorem u64ToI64_add_one_toInt {span : U64} (hlt : span.toNat < 2 ^ 63 - 1) :
    (u64ToI64 span + (1 : I64)).toInt = (span.toNat : Int) + 1 := by
  have h1 : (u64ToI64 span).toInt = (span.toNat : Int) := by
    unfold u64ToI64
    change span.toBitVec.toInt = (span.toBitVec.toNat : Int)
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt2 : 2 * span.toBitVec.toNat < 2 ^ 64 := by
      have : span.toNat = span.toBitVec.toNat := rfl
      omega
    simp only [hlt2, ↓reduceIte]
  rw [Int64.toInt_add, h1]
  have h1i : (1 : I64).toInt = 1 := rfl
  rw [h1i]
  change Int.bmod ((span.toNat : Int) + 1) (2 ^ 64) = (span.toNat : Int) + 1
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-! ## 1. Unconditional UB-freedom & exact saturating span semantics over all `I64 × I64` -/

theorem sat_span_exact (base top : I64) :
    sat_span base top = .ok (satSpanSpec base top) ∧
    (satSpanSpec base top).toInt = satSpanMath base.toInt top.toInt := by
  refine ⟨?_, satSpanSpec_toInt base top⟩
  unfold sat_span
  by_cases hlt : top < base
  · have hltI : top.toInt < base.toInt := Int64.lt_iff_toInt_lt.mp hlt
    simp only [hlt, ↓reduceIte, result_pure_eq]
    apply congrArg Result.ok
    apply Int64.toInt_inj.mp
    rw [satSpanSpec_toInt]
    unfold satSpanMath
    simp only [hltI, ↓reduceIte]
    rfl
  · have hleI : base.toInt ≤ top.toInt := by
      have := mt Int64.lt_iff_toInt_lt.mpr hlt
      omega
    simp only [hlt, ↓reduceIte]
    have hdiff := i64ToU64_sub_toNat hleI
    by_cases hge : (i64ToU64 top - i64ToU64 base) ≥ i64ToU64 (Int64.ofInt i64MaxInt)
    · have hgeNat : (i64ToU64 top - i64ToU64 base).toNat ≥ 2 ^ 63 - 1 := by
        have := UInt64.le_iff_toNat_le.mp hge
        rw [u64MaxI64_toNat] at this
        exact this
      simp only [hge, ↓reduceIte, result_pure_eq]
      apply congrArg Result.ok
      apply Int64.toInt_inj.mp
      rw [satSpanSpec_toInt, int64_ofInt_toInt_range (by unfold i64MinInt i64MaxInt; omega) (Int.le_refl _)]
      unfold satSpanMath i64MaxInt
      have hng : ¬ (top.toInt < base.toInt) := by omega
      simp only [hng, ↓reduceIte]
      omega
    · have hltNat : (i64ToU64 top - i64ToU64 base).toNat < 2 ^ 63 - 1 := by
        have := mt UInt64.le_iff_toNat_le.mpr hge
        rw [u64MaxI64_toNat] at this
        omega
      simp only [hge, ↓reduceIte, result_pure_eq]
      apply congrArg Result.ok
      apply Int64.toInt_inj.mp
      rw [satSpanSpec_toInt, u64ToI64_add_one_toInt hltNat, hdiff]
      unfold satSpanMath i64MaxInt
      have hng : ¬ (top.toInt < base.toInt) := by omega
      simp only [hng, ↓reduceIte]
      omega

/-! ## 2. Non-negativity, range bounds, zero/one characterizations -/

theorem sat_span_bounds_and_endpoints (base top : I64) :
    0 ≤ (satSpanSpec base top).toInt ∧
    (satSpanSpec base top).toInt ≤ i64MaxInt ∧
    (satSpanSpec base top = (0 : I64) ↔ top < base) ∧
    (satSpanSpec base top = (1 : I64) ↔ top = base) := by
  have ⟨hlo, hhi⟩ := satSpanMath_bounds base top
  have hto := satSpanSpec_toInt base top
  refine ⟨by omega, by omega, ?_, ?_⟩
  · constructor
    · intro h0
      have h0i : satSpanMath base.toInt top.toInt = 0 := by
        rw [← hto, h0]; rfl
      unfold satSpanMath i64MaxInt at h0i
      apply Int64.lt_iff_toInt_lt.mpr
      by_cases h : top.toInt < base.toInt
      · exact h
      · simp only [h, ↓reduceIte] at h0i; omega
    · intro hlt
      have hltI := Int64.lt_iff_toInt_lt.mp hlt
      apply Int64.toInt_inj.mp
      rw [hto]
      unfold satSpanMath
      simp only [hltI, ↓reduceIte]; rfl
  · constructor
    · intro h1
      have h1i : satSpanMath base.toInt top.toInt = 1 := by
        rw [← hto, h1]; rfl
      unfold satSpanMath i64MaxInt at h1i
      apply Int64.toInt_inj.mp
      by_cases h : top.toInt < base.toInt
      · simp only [h, ↓reduceIte] at h1i; omega
      · simp only [h, ↓reduceIte] at h1i; omega
    · intro heq
      subst heq
      apply Int64.toInt_inj.mp
      rw [hto]
      unfold satSpanMath i64MaxInt
      have hnotlt : ¬ (top.toInt < top.toInt) := by omega
      simp only [hnotlt, ↓reduceIte]
      have : (1 : I64).toInt = 1 := rfl
      omega

/-! ## 3. Full two-argument monotonicity & interval containment -/

theorem sat_span_monotone (b1 b2 t1 t2 : I64) :
    (b1 ≤ b2 → satSpanSpec b2 t1 ≤ satSpanSpec b1 t1) ∧
    (t1 ≤ t2 → satSpanSpec b1 t1 ≤ satSpanSpec b1 t2) ∧
    (b1 ≤ b2 → t2 ≤ t1 → satSpanSpec b2 t2 ≤ satSpanSpec b1 t1) := by
  have hcomb : ∀ a1 a2 c1 c2 : I64, a1 ≤ a2 → c2 ≤ c1 → satSpanSpec a2 c2 ≤ satSpanSpec a1 c1 := by
    intro a1 a2 c1 c2 ha hc
    have haI := Int64.le_iff_toInt_le.mp ha
    have hcI := Int64.le_iff_toInt_le.mp hc
    apply Int64.le_iff_toInt_le.mpr
    rw [satSpanSpec_toInt, satSpanSpec_toInt]
    unfold satSpanMath i64MaxInt
    by_cases h2 : c2.toInt < a2.toInt <;> by_cases h1 : c1.toInt < a1.toInt <;>
      simp only [h2, h1, ↓reduceIte] <;> omega
  refine ⟨fun h => hcomb b1 b2 t1 t1 h (Int64.le_iff_toInt_le.mpr (Int.le_refl _)),
          fun h => hcomb b1 b1 t2 t1 (Int64.le_iff_toInt_le.mpr (Int.le_refl _)) h,
          hcomb b1 b2 t1 t2⟩

/-! ## 4. Translation invariance & negation/reflection symmetry -/

theorem sat_span_translation_and_reflection (base top d : I64) :
    (i64MinInt ≤ base.toInt + d.toInt → base.toInt + d.toInt ≤ i64MaxInt →
     i64MinInt ≤ top.toInt + d.toInt → top.toInt + d.toInt ≤ i64MaxInt →
     sat_span (base + d) (top + d) = sat_span base top) ∧
    (base.toInt ≠ i64MinInt → top.toInt ≠ i64MinInt →
     sat_span (-top) (-base) = sat_span base top) := by
  refine ⟨?_, ?_⟩
  · intro hb1 hb2 ht1 ht2
    rw [(sat_span_exact _ _).1, (sat_span_exact _ _).1]
    apply congrArg Result.ok
    apply Int64.toInt_inj.mp
    rw [satSpanSpec_toInt, satSpanSpec_toInt]
    have hbd : (base + d).toInt = base.toInt + d.toInt := by
      rw [Int64.toInt_add]
      unfold i64MinInt at hb1; unfold i64MaxInt at hb2
      change Int.bmod (base.toInt + d.toInt) (2 ^ 64) = base.toInt + d.toInt
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have htd : (top + d).toInt = top.toInt + d.toInt := by
      rw [Int64.toInt_add]
      unfold i64MinInt at ht1; unfold i64MaxInt at ht2
      change Int.bmod (top.toInt + d.toInt) (2 ^ 64) = top.toInt + d.toInt
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hbd, htd]
    unfold satSpanMath
    by_cases h : top.toInt < base.toInt
    · have h' : top.toInt + d.toInt < base.toInt + d.toInt := by omega
      simp [h, h']
    · have h' : ¬ (top.toInt + d.toInt < base.toInt + d.toInt) := by omega
      simp only [h, h', ↓reduceIte]
      have hd : top.toInt + d.toInt - (base.toInt + d.toInt) + 1 = top.toInt - base.toInt + 1 := by omega
      rw [hd]
  · intro hb ht
    rw [(sat_span_exact _ _).1, (sat_span_exact _ _).1]
    apply congrArg Result.ok
    apply Int64.toInt_inj.mp
    rw [satSpanSpec_toInt, satSpanSpec_toInt]
    have hblo := Int64.le_toInt base
    have hbhi := Int64.toInt_lt base
    have htlo := Int64.le_toInt top
    have hthi := Int64.toInt_lt top
    have hnb : (-base).toInt = -base.toInt := by
      rw [Int64.toInt_neg]
      unfold i64MinInt at hb
      change Int.bmod (-base.toInt) (2 ^ 64) = -base.toInt
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hnt : (-top).toInt = -top.toInt := by
      rw [Int64.toInt_neg]
      unfold i64MinInt at ht
      change Int.bmod (-top.toInt) (2 ^ 64) = -top.toInt
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hnb, hnt]
    unfold satSpanMath
    by_cases h : top.toInt < base.toInt
    · have h' : -base.toInt < -top.toInt := by omega
      simp [h, h']
    · have h' : ¬ (-base.toInt < -top.toInt) := by omega
      simp only [h, h', ↓reduceIte]
      have hd : -base.toInt - -top.toInt + 1 = top.toInt - base.toInt + 1 := by omega
      rw [hd]

/-! ## 5. Exactness vs saturation characterization & interval-splitting additivity -/

theorem sat_span_saturation_and_split (base mid top : I64) :
    (base ≤ top → top.toInt - base.toInt + 1 ≤ i64MaxInt →
      (satSpanSpec base top).toInt = top.toInt - base.toInt + 1) ∧
    (satSpanSpec base top = wI64Max ↔ top.toInt - base.toInt + 1 ≥ i64MaxInt) ∧
    (base ≤ mid → mid < top →
      (satSpanSpec base top).toInt =
        min ((satSpanSpec base mid).toInt + (satSpanSpec (mid + (1 : I64)) top).toInt) i64MaxInt) := by
  have hmaxI : wI64Max.toInt = i64MaxInt :=
    int64_ofInt_toInt_range (by unfold i64MinInt i64MaxInt; omega) (Int.le_refl _)
  refine ⟨?_, ?_, ?_⟩
  · intro hle hns
    have hleI := Int64.le_iff_toInt_le.mp hle
    rw [satSpanSpec_toInt]
    unfold satSpanMath
    have hng : ¬ (top.toInt < base.toInt) := by omega
    simp only [hng, ↓reduceIte]
    omega
  · constructor
    · intro hsat
      have hsi : satSpanMath base.toInt top.toInt = i64MaxInt := by
        rw [← satSpanSpec_toInt, hsat, hmaxI]
      unfold satSpanMath i64MaxInt at hsi
      unfold i64MaxInt
      by_cases h : top.toInt < base.toInt
      · simp only [h, ↓reduceIte] at hsi; omega
      · simp only [h, ↓reduceIte] at hsi; omega
    · intro hge
      apply Int64.toInt_inj.mp
      rw [satSpanSpec_toInt, hmaxI]
      unfold i64MaxInt at hge
      unfold satSpanMath i64MaxInt
      have hng : ¬ (top.toInt < base.toInt) := by omega
      simp only [hng, ↓reduceIte]
      omega
  · intro hbm hmt
    have hbmI := Int64.le_iff_toInt_le.mp hbm
    have hmtI := Int64.lt_iff_toInt_lt.mp hmt
    have hthi := Int64.toInt_lt top
    have hmlo := Int64.le_toInt mid
    have hm1 : (mid + (1 : I64)).toInt = mid.toInt + 1 := by
      rw [Int64.toInt_add]
      have h1i : (1 : I64).toInt = 1 := rfl
      rw [h1i]
      change Int.bmod (mid.toInt + 1) (2 ^ 64) = mid.toInt + 1
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [satSpanSpec_toInt, satSpanSpec_toInt, satSpanSpec_toInt, hm1]
    unfold satSpanMath i64MaxInt
    have h1 : ¬ (top.toInt < base.toInt) := by omega
    have h2 : ¬ (mid.toInt < base.toInt) := by omega
    have h3 : ¬ (top.toInt < mid.toInt + 1) := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    omega

/-! ## 6. Boundary witnesses & signed-subtraction overflow immunity -/

/-- Exact boundary witnesses and proof that `sat_span` is immune to signed-subtraction overflow
where naive `top - base` wraps negative (`(-1, i64Max)` and `(i64Min, 0)`). -/
theorem sat_span_boundaries_and_overflow_immunity :
    sat_span wI64Min wI64Max = .ok wI64Max ∧
    sat_span wI64Min (-1 : I64) = .ok wI64Max ∧
    sat_span wI64Min (-2 : I64) = .ok wI64Max ∧
    sat_span (0 : I64) wI64Max = .ok wI64Max ∧
    sat_span (1 : I64) wI64Max = .ok wI64Max ∧
    sat_span wI64Min wI64Min = .ok (1 : I64) ∧
    sat_span wI64Max wI64Max = .ok (1 : I64) ∧
    sat_span wI64Max wI64Min = .ok (0 : I64) ∧
    sat_span (0 : I64) (-1 : I64) = .ok (0 : I64) ∧
    sat_span (-10 : I64) (10 : I64) = .ok (21 : I64) ∧
    -- Overflow immunity vs naive signed subtraction:
    (wI64Max - (-1 : I64)).toInt < 0 ∧ sat_span (-1 : I64) wI64Max = .ok wI64Max ∧
    ((0 : I64) - wI64Min).toInt < 0 ∧ sat_span wI64Min (0 : I64) = .ok wI64Max := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, by decide, ?_⟩
  · rw [(sat_span_exact _ _).1]; decide
  · rw [(sat_span_exact _ _).1]; decide
  · rw [(sat_span_exact _ _).1]; decide
  · rw [(sat_span_exact _ _).1]; decide
  · rw [(sat_span_exact _ _).1]; decide
  · rw [(sat_span_exact _ _).1]; decide
  · rw [(sat_span_exact _ _).1]; decide
  · rw [(sat_span_exact _ _).1]; decide
  · rw [(sat_span_exact _ _).1]; decide
  · rw [(sat_span_exact _ _).1]; decide
  · rw [(sat_span_exact _ _).1]; decide
  · rw [(sat_span_exact _ _).1]; decide

end TinyQueryVerified.Stage25MorselSpanProof
