import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage22MongoGroupCaptured
import TinyQueryVerified.Stage22MongoGroupSpec

namespace TinyQueryVerified.Stage22MongoGroupProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage22MongoGroupCaptured
open TinyQueryVerified.Stage22MongoGroupSpec

/-! ## Shared `Int64` / `sliceLen` / `sliceSub` / ASCII helpers -/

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

private theorem int64_sub_nat {a b : Nat} (hle : b ≤ a) (hmax : (a : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) - Int64.ofInt (b : Int)).toInt = ((a - b : Nat) : Int) := by
  rw [Int64.toInt_sub, int64_toInt_ofInt_nat hmax, int64_toInt_ofInt_nat (by omega)]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem int64_add_nat {a b : Nat} (hmax : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) + Int64.ofInt (b : Int)).toInt = ((a + b : Nat) : Int) := by
  rw [Int64.toInt_add, int64_toInt_ofInt_nat (by omega), int64_toInt_ofInt_nat (by omega)]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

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

private theorem sliceGet_ok_nat {α : Type} (s : Array α) (i : Nat) (hi : i < s.size)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt (i : Int)) = .ok (s[i]'hi) := by
  unfold sliceGet
  rw [int64_toInt_ofInt_nat (by omega)]
  have h1 : ¬ ((i : Int) < 0) := by omega
  simp only [h1, Int.toNat_natCast, hi, ↓reduceDIte]

private theorem int64_ge_iff (a b : Int64) : (a ≥ b) ↔ b.toInt ≤ a.toInt := by
  change b ≤ a ↔ b.toInt ≤ a.toInt
  exact Int64.le_iff_toInt_le

private theorem int64_gt_iff (a b : Int64) : (a > b) ↔ b.toInt < a.toInt := by
  change b < a ↔ b.toInt < a.toInt
  exact Int64.lt_iff_toInt_lt

private theorem int64_le_iff (a b : Int64) : (a ≤ b) ↔ a.toInt ≤ b.toInt :=
  Int64.le_iff_toInt_le

private theorem odinStringIndexAux_eq (s sub : OdinString) (i rem : Nat) :
    odinStringIndexAux s sub i rem =
      match firstSubIndexAux s sub i rem with
      | some k => Int64.ofNat k
      | none => (-1 : Int64) := by
  induction rem generalizing i with
  | zero => rfl
  | succ rem ih =>
    unfold odinStringIndexAux firstSubIndexAux
    split
    · split
      · rfl
      · exact ih (i + 1)
    · rfl

private theorem odinStringIndex_eq (s sub : OdinString) (hs : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndex s sub = .ok (match firstSubIndex s sub with
      | some k => Int64.ofNat k
      | none => (-1 : Int64)) := by
  unfold odinStringIndex firstSubIndex
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · rw [odinStringIndexAux_eq]

private theorem firstSubIndexAux_bounds (s sub : OdinString) (i rem k : Nat)
    (h : firstSubIndexAux s sub i rem = some k) :
    k + sub.size ≤ s.size := by
  induction rem generalizing i with
  | zero => simp [firstSubIndexAux] at h
  | succ rem ih =>
    unfold firstSubIndexAux at h
    split at h
    · split at h
      · have hk : i = k := Option.some.inj h
        omega
      · exact ih (i + 1) h
    · cases h

private theorem firstSubIndex_bounds (s sub : OdinString) (k : Nat)
    (h : firstSubIndex s sub = some k) :
    k + sub.size ≤ s.size := by
  unfold firstSubIndex at h
  split at h
  · rename_i h0
    have hsz0 : sub.size = 0 := beq_iff_eq.mp h0
    have hk : 0 = k := Option.some.inj h
    omega
  · split at h
    · cases h
    · exact firstSubIndexAux_bounds s sub 0 _ k h

private theorem isAscii_extract {s : OdinString} (h : isAsciiStr s) (lo hi : Nat) :
    isAsciiStr (s.extract lo hi) := by
  intro j hj
  rw [Array.getElem_extract]
  exact h (lo + j) (by simp only [Array.size_extract] at hj; omega)

private theorem isAscii_trimSpace {s : OdinString} (h : isAsciiStr s) :
    isAsciiStr (odinStringTrimSpace s) := by
  unfold odinStringTrimSpace
  exact isAscii_extract h _ _

private theorem asciiToUpper_lt128 (b : U8) (hb : b < (128 : U8)) :
    odinAsciiToUpper b < (128 : U8) := by
  have hbN : b.toNat < 128 := UInt8.lt_iff_toNat_lt.mp hb
  unfold odinAsciiToUpper
  split
  · rename_i hc
    have hlo : 97 ≤ b.toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1)
    have hsub : (b - (32 : U8)).toNat = b.toNat - 32 := by
      rw [UInt8.toNat_sub_of_le b (32 : U8) (UInt8.le_iff_toNat_le.mpr (by change 32 ≤ b.toNat; omega))]
      rfl
    exact UInt8.lt_iff_toNat_lt.mpr (by change (b - (32 : U8)).toNat < 128; omega)
  · exact hb

private theorem asciiToUpperStr_eq_map (s : OdinString) :
    s.map odinAsciiToUpper = asciiToUpperStr s := by
  apply Array.toList_inj.mp
  simp [asciiToUpperStr]

private theorem isAscii_toUpper {s : OdinString} (h : isAsciiStr s) :
    isAsciiStr (asciiToUpperStr s) := by
  rw [← asciiToUpperStr_eq_map]
  intro j hj
  rw [Array.getElem_map]
  exact asciiToUpper_lt128 _ (h j (by simpa using hj))

private theorem isAscii_const {s : OdinString} (h : s.toList.all (fun b => decide (b < (128 : U8))) = true) :
    isAsciiStr s := by
  intro j hj
  have hmem : s[j]'hj ∈ s.toList := List.mem_iff_getElem.mpr ⟨j, by simpa using hj, rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp h _ hmem)

private theorem isAscii_any_ge128_false {s : OdinString} (h : isAsciiStr s) :
    s.any (fun b => b >= (128 : U8)) = false := by
  cases ha : s.any (fun b => b >= (128 : U8))
  · rfl
  · rw [Array.any_iff_exists] at ha
    obtain ⟨j, hj, _, _, hge⟩ := ha
    have hlt : (s[j]'hj).toNat < 128 := UInt8.lt_iff_toNat_lt.mp (h j hj)
    have hge' : 128 ≤ (s[j]'hj).toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hge)
    omega

private theorem odinStringEqualFold_ascii {u v : OdinString}
    (hu : isAsciiStr u) (hv : isAsciiStr v) :
    odinStringEqualFold u v = .ok (asciiEqualFold u v) := by
  unfold odinStringEqualFold asciiEqualFold
  simp only [isAscii_any_ge128_false hu, isAscii_any_ge128_false hv, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hsz : u.size = v.size
  · have h1 : (u.size != v.size) = false := by simp [bne, hsz]
    have h2 : (u.size == v.size) = true := beq_iff_eq.mpr hsz
    simp [h1, h2]
  · have h1 : (u.size != v.size) = true := by simp [bne, beq_false_of_ne hsz]
    have h2 : (u.size == v.size) = false := beq_false_of_ne hsz
    simp [h1, h2]

private theorem odinStringToUpper_ascii {s : OdinString} (hs : isAsciiStr s) :
    odinStringToUpper s = .ok (asciiToUpperStr s) := by
  unfold odinStringToUpper
  simp only [isAscii_any_ge128_false hs, Bool.false_eq_true, ↓reduceIte, asciiToUpperStr_eq_map]

private theorem trimSpace_size_le (s : OdinString) :
    (odinStringTrimSpace s).size ≤ s.size := by
  unfold odinStringTrimSpace
  simp only [Array.size_extract]
  omega

private theorem asciiToUpper_not_lower (b : U8) :
    odinAsciiToUpper b < (97 : U8) ∨ odinAsciiToUpper b > (122 : U8) := by
  unfold odinAsciiToUpper
  by_cases h : (b >= (97 : U8) && b <= (122 : U8)) = true
  · simp only [h, ↓reduceIte]
    have hlo : 97 ≤ b.toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1)
    have hhi : b.toNat ≤ 122 := UInt8.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2)
    have hsub : (b - (32 : U8)).toNat = b.toNat - 32 := by
      rw [UInt8.toNat_sub_of_le b (32 : U8) (UInt8.le_iff_toNat_le.mpr (by change 32 ≤ b.toNat; omega))]
      rfl
    left; exact UInt8.lt_iff_toNat_lt.mpr (by change (b - (32 : U8)).toNat < 97; omega)
  · have hf : (b >= (97 : U8) && b <= (122 : U8)) = false := by
      cases hc : (b >= (97 : U8) && b <= (122 : U8))
      · rfl
      · exact absurd hc h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt97 : b.toNat < 97
    · left; exact UInt8.lt_iff_toNat_lt.mpr hlt97
    · right
      have hgt122 : b.toNat > 122 := by
        by_cases hle : b.toNat ≤ 122
        · exfalso
          have h1 : decide (b ≥ (97 : U8)) = true := by
            apply decide_eq_true
            change (97 : U8) ≤ b
            rw [UInt8.le_iff_toNat_le]
            change 97 ≤ b.toNat; omega
          have h2 : decide (b ≤ (122 : U8)) = true := by
            apply decide_eq_true
            rw [UInt8.le_iff_toNat_le]
            change b.toNat ≤ 122; omega
          simp [h1, h2] at hf
        · omega
      exact UInt8.lt_iff_toNat_lt.mpr hgt122

private theorem nonLower_inj_of_toLower_eq (a b : U8)
    (ha' : a < (97 : U8) ∨ a > (122 : U8))
    (hb' : b < (97 : U8) ∨ b > (122 : U8))
    (heq : odinAsciiToLower a = odinAsciiToLower b) : a = b := by
  unfold odinAsciiToLower at heq
  have haN : a.toNat < 97 ∨ a.toNat > 122 := by
    rcases ha' with h | h
    · left; exact UInt8.lt_iff_toNat_lt.mp h
    · right; exact UInt8.lt_iff_toNat_lt.mp h
  have hbN : b.toNat < 97 ∨ b.toNat > 122 := by
    rcases hb' with h | h
    · left; exact UInt8.lt_iff_toNat_lt.mp h
    · right; exact UInt8.lt_iff_toNat_lt.mp h
  by_cases hca : (a >= (65 : U8) && a <= (90 : U8)) = true <;>
  by_cases hcb : (b >= (65 : U8) && b <= (90 : U8)) = true
  · simp only [hca, hcb, ↓reduceIte] at heq
    have ha1 : 65 ≤ a.toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hca).1)
    have ha2 : a.toNat ≤ 90 := UInt8.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hca).2)
    have hb1 : 65 ≤ b.toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcb).1)
    have hb2 : b.toNat ≤ 90 := UInt8.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcb).2)
    have htn := congrArg UInt8.toNat heq
    have h1 : (a + (32 : U8)).toNat = (a.toNat + 32) % 256 := rfl
    have h2 : (b + (32 : U8)).toNat = (b.toNat + 32) % 256 := rfl
    exact UInt8.toNat_inj.mp (by omega)
  · have hcbF : (b >= (65 : U8) && b <= (90 : U8)) = false := by
      cases h : (b >= (65 : U8) && b <= (90 : U8))
      · rfl
      · exact absurd h hcb
    simp only [hca, hcbF, ↓reduceIte, Bool.false_eq_true] at heq
    have ha1 : 65 ≤ a.toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hca).1)
    have ha2 : a.toNat ≤ 90 := UInt8.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hca).2)
    have htn := congrArg UInt8.toNat heq
    have h1 : (a + (32 : U8)).toNat = (a.toNat + 32) % 256 := rfl
    omega
  · have hcaF : (a >= (65 : U8) && a <= (90 : U8)) = false := by
      cases h : (a >= (65 : U8) && a <= (90 : U8))
      · rfl
      · exact absurd h hca
    simp only [hcaF, hcb, ↓reduceIte, Bool.false_eq_true] at heq
    have hb1 : 65 ≤ b.toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcb).1)
    have hb2 : b.toNat ≤ 90 := UInt8.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcb).2)
    have htn := congrArg UInt8.toNat heq
    have h2 : (b + (32 : U8)).toNat = (b.toNat + 32) % 256 := rfl
    omega
  · have hcaF : (a >= (65 : U8) && a <= (90 : U8)) = false := by
      cases h : (a >= (65 : U8) && a <= (90 : U8))
      · rfl
      · exact absurd h hca
    have hcbF : (b >= (65 : U8) && b <= (90 : U8)) = false := by
      cases h : (b >= (65 : U8) && b <= (90 : U8))
      · rfl
      · exact absurd h hcb
    simp only [hcaF, hcbF, ↓reduceIte, Bool.false_eq_true] at heq
    exact heq

private theorem asciiToUpper_eq_of_fold_upper {u v : OdinString}
    (hv_upper : ∀ j (hj : j < v.size), v[j]'hj < (97 : U8) ∨ v[j]'hj > (122 : U8))
    (hfold : asciiEqualFold (asciiToUpperStr u) v = true) :
    asciiToUpperStr u = v := by
  unfold asciiEqualFold at hfold
  have hsz : (asciiToUpperStr u).size = v.size :=
    beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hfold).1
  have haux : odinAsciiEqualFoldAux (asciiToUpperStr u) v 0 (asciiToUpperStr u).size = true :=
    ((Bool.and_eq_true _ _).mp hfold).2
  have hstep : ∀ (rem i : Nat), i + rem = (asciiToUpperStr u).size →
      odinAsciiEqualFoldAux (asciiToUpperStr u) v i rem = true →
      ∀ j (hj : j < (asciiToUpperStr u).size), i ≤ j →
        odinAsciiToLower ((asciiToUpperStr u)[j]'hj) = odinAsciiToLower (v[j]'(by omega)) := by
    intro rem
    induction rem with
    | zero => intro i hi _ j hj hij; omega
    | succ rem ih =>
      intro i hi ha j hj hij
      unfold odinAsciiEqualFoldAux at ha
      have hbounds : i < (asciiToUpperStr u).size ∧ i < v.size := ⟨by omega, by omega⟩
      simp only [hbounds] at ha
      cases heq : (odinAsciiToLower ((asciiToUpperStr u)[i]'hbounds.1) == odinAsciiToLower (v[i]'hbounds.2))
      · simp [heq] at ha
      · simp only [heq, ↓reduceIte] at ha
        by_cases hji : j = i
        · subst hji; exact beq_iff_eq.mp heq
        · exact ih (i + 1) (by omega) ha j hj (by omega)
  apply Array.ext (by exact hsz)
  intro j hj1 hj2
  have hlow := hstep (asciiToUpperStr u).size 0 (by omega) haux j hj1 (Nat.zero_le j)
  have ha_nl : (asciiToUpperStr u)[j]'hj1 < (97 : U8) ∨ (asciiToUpperStr u)[j]'hj1 > (122 : U8) := by
    have hget : (asciiToUpperStr u)[j]'hj1 = odinAsciiToUpper (u[j]'(by simpa [asciiToUpperStr] using hj1)) := by
      simp [asciiToUpperStr]
    rw [hget]
    exact asciiToUpper_not_lower _
  exact nonLower_inj_of_toLower_eq _ _ ha_nl (hv_upper j hj2) hlow

private theorem noLower_const {s : OdinString}
    (h : s.toList.all (fun b => decide (b < (97 : U8) ∨ b > (122 : U8))) = true) :
    ∀ j (hj : j < s.size), s[j]'hj < (97 : U8) ∨ s[j]'hj > (122 : U8) := by
  intro j hj
  have hmem : s[j]'hj ∈ s.toList := List.mem_iff_getElem.mpr ⟨j, by simpa using hj, rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp h _ hmem)

/-! ## 1. `strings_has_suffix` (`#no_bounds_check` at `core/strings/strings.odin:616`) -/

/-- Exact specification of `core:strings.has_suffix`, certifying `#no_bounds_check` UB-free. -/
theorem strings_has_suffix_exact (s suffix : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) (hsuf : (suffix.size : Int) ≤ i64MaxInt) :
    strings_has_suffix s suffix = .ok (hasSuffixSpec s suffix) := by
  unfold strings_has_suffix hasSuffixSpec
  rw [sliceLen_ok s hs, sliceLen_ok suffix hsuf]
  simp only [result_bind_ok]
  have hge_iff : (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) ↔ suffix.size ≤ s.size := by
    rw [int64_ge_iff, int64_toInt_ofInt_nat hs, int64_toInt_ofInt_nat hsuf]
    omega
  by_cases hle : suffix.size ≤ s.size
  · have hge : Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int) := hge_iff.mpr hle
    have hge_nat : s.size ≥ suffix.size := hle
    simp only [hge, hge_nat, ↓reduceIte]
    have hsub := sliceSub_ok_toInt s
      (Int64.ofInt (s.size : Int) - Int64.ofInt (suffix.size : Int))
      (Int64.ofInt (s.size : Int))
      (s.size - suffix.size) s.size
      (int64_sub_nat hle hs) (int64_toInt_ofInt_nat hs)
      (Nat.sub_le _ _) (Nat.le_refl _)
    rw [hsub]
    rfl
  · have hnge : ¬ (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) := by
      intro h; exact hle (hge_iff.mp h)
    have hnge_nat : ¬ (s.size ≥ suffix.size) := hle
    simp only [hnge, hnge_nat, ↓reduceIte, result_pure_eq]

/-! ## 2. `uop_split_alias` (`uop/types.odin:68`) -/

/-- Exact specification of `uop.split_alias` on all strings within `i64MaxInt`. -/
theorem uop_split_alias_exact (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    uop_split_alias name = .ok (splitAliasSpec name) := by
  unfold uop_split_alias splitAliasSpec
  have hsep : (#[(32 : U8), (65 : U8), (83 : U8), (32 : U8)] : OdinString) = sAS := rfl
  rw [hsep, odinStringIndex_eq name sAS hmax]
  simp only [result_bind_ok]
  cases hidx : firstSubIndex name sAS with
  | none =>
    have hneg : ¬ ((-1 : Int64) ≥ (0 : Int64)) := by decide
    simp only [hneg, ↓reduceIte]
    rfl
  | some k =>
    have hbk : k + 4 ≤ name.size := firstSubIndex_bounds name sAS k hidx
    have hk_toInt : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat (by omega)
    have hge : Int64.ofNat k ≥ (0 : Int64) := by
      rw [int64_ge_iff, hk_toInt]
      have h0 : (0 : Int64).toInt = 0 := by decide
      omega
    simp only [hge, ↓reduceIte]
    have hsub1 := sliceSub_ok_toInt name (0 : Int64) (Int64.ofNat k) 0 k
      (by decide) hk_toInt (Nat.zero_le k) (by omega)
    have h4 : (4 : Int64) = Int64.ofInt (4 : Int) := rfl
    have hadd : (Int64.ofNat k + (4 : Int64)).toInt = ((k + 4 : Nat) : Int) := by
      rw [int64_ofNat_eq_ofInt, h4]
      exact int64_add_nat (a := k) (b := 4) (by omega)
    rw [sliceLen_ok name hmax]
    have hsub2 := sliceSub_ok_toInt name (Int64.ofNat k + (4 : Int64)) (Int64.ofInt (name.size : Int))
      (k + 4) name.size hadd (int64_toInt_ofInt_nat hmax) (by omega) (Nat.le_refl _)
    simp only [result_bind_ok, hsub1, hsub2]
    rfl

/-! ## 3. `is_aggregate_name` (`parse_expr.odin:162`) & `is_call_text` (`mongo_group.odin:147`) -/

/-- Exact ASCII specification of `is_aggregate_name`. -/
theorem is_aggregate_name_exact (name : OdinString) (ha : isAsciiStr name) :
    is_aggregate_name name = .ok (isAggregateNameSpec name) := by
  unfold is_aggregate_name eq_ci isAggregateNameSpec
  have h1 : isAsciiStr sCOUNT := isAscii_const (by decide)
  have h2 : isAsciiStr sSUM   := isAscii_const (by decide)
  have h3 : isAsciiStr sMIN   := isAscii_const (by decide)
  have h4 : isAsciiStr sMAX   := isAscii_const (by decide)
  have h5 : isAsciiStr sAVG   := isAscii_const (by decide)
  change (do return (← (if (← (if (← (if (← (if (← odinStringEqualFold name sCOUNT) then pure true else (do pure (← odinStringEqualFold name sSUM)))) then pure true else (do pure (← odinStringEqualFold name sMIN)))) then pure true else (do pure (← odinStringEqualFold name sMAX)))) then pure true else (do pure (← odinStringEqualFold name sAVG))))) = _
  rw [odinStringEqualFold_ascii ha h1, odinStringEqualFold_ascii ha h2,
      odinStringEqualFold_ascii ha h3, odinStringEqualFold_ascii ha h4,
      odinStringEqualFold_ascii ha h5]
  cases asciiEqualFold name sCOUNT <;> cases asciiEqualFold name sSUM <;>
  cases asciiEqualFold name sMIN <;> cases asciiEqualFold name sMAX <;>
  cases asciiEqualFold name sAVG <;> rfl

/-- Exact specification of `is_call_text`. -/
theorem is_call_text_exact (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    is_call_text name = .ok (isCallTextSpec name) := by
  unfold is_call_text isCallTextSpec
  have hlp : (#[(40 : U8)] : OdinString) = sLParen := rfl
  rw [hlp, odinStringIndex_eq name sLParen hmax]
  simp only [result_bind_ok]
  cases hidx : firstSubIndex name sLParen with
  | none =>
    have hgt : (decide ((-1 : Int64) > (0 : Int64))) = false := by decide
    simp only [hgt]; rfl
  | some k =>
    have hbk : k + 1 ≤ name.size := firstSubIndex_bounds name sLParen k hidx
    have hk_toInt : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat (by omega)
    have hiff : (Int64.ofNat k > (0 : Int64)) ↔ k > 0 := by
      rw [int64_gt_iff, hk_toInt]
      have h0 : (0 : Int64).toInt = 0 := by decide
      omega
    by_cases hk0 : k > 0
    · have hgt : Int64.ofNat k > (0 : Int64) := hiff.mpr hk0
      simp [hgt, hk0]
    · have hngt : ¬ (Int64.ofNat k > (0 : Int64)) := fun h => hk0 (hiff.mp h)
      simp [hngt, hk0]

/-! ## 4. `parse_agg` (`mongo_group.odin:16`) — exact spec, invariants, and fix theorems -/

private theorem int64_eq_iff_toInt (a b : Int64) : (a == b) = decide (a.toInt = b.toInt) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.toInt ≠ b.toInt := fun ht => h (Int64.toInt_inj.mp ht)
    simp [beq_false_of_ne h, hne]

private theorem rp_ne_last_eq (expr : OdinString) (hge1 : 1 ≤ expr.size)
    (hmax : (expr.size : Int) ≤ i64MaxInt) :
    ((match firstSubIndex expr sRParen with
      | some k => Int64.ofNat k
      | none => (-1 : Int64)) != (Int64.ofInt (expr.size : Int) - (1 : Int64))) =
    (firstSubIndex expr sRParen != some (expr.size - 1)) := by
  have hsub1 : (Int64.ofInt (expr.size : Int) - (1 : Int64)).toInt = ((expr.size - 1 : Nat) : Int) :=
    int64_sub_nat (a := expr.size) (b := 1) hge1 hmax
  cases hrp : firstSubIndex expr sRParen with
  | none =>
    have hne : (-1 : Int64) ≠ (Int64.ofInt (expr.size : Int) - (1 : Int64)) := by
      intro heq
      have ht := congrArg Int64.toInt heq
      rw [hsub1] at ht
      have hm1 : (-1 : Int64).toInt = -1 := by decide
      omega
    simp [bne, beq_false_of_ne hne]
  | some k =>
    have hbk : k + 1 ≤ expr.size := firstSubIndex_bounds expr sRParen k hrp
    have hk_toInt : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat (by omega)
    by_cases hkeq : k = expr.size - 1
    · have heq : Int64.ofNat k = Int64.ofInt (expr.size : Int) - (1 : Int64) :=
        Int64.toInt_inj.mp (by rw [hk_toInt, hsub1]; omega)
      dsimp only
      rw [heq]
      simp [bne, hkeq]
    · have hne : Int64.ofNat k ≠ Int64.ofInt (expr.size : Int) - (1 : Int64) := by
        intro heq
        have ht := congrArg Int64.toInt heq
        rw [hk_toInt, hsub1] at ht
        omega
      simp [bne, beq_false_of_ne hne, hkeq]

/-- Universal UB-freedom and exact specification of `mongo_group.odin:parse_agg` on all ASCII inputs. -/
theorem parse_agg_exact (spec : OdinString)
    (hmax : (spec.size : Int) ≤ i64MaxInt) (ha : isAsciiStr spec) :
    parse_agg spec = .ok (parseAggSpec spec) := by
  unfold parse_agg parseAggSpec
  rw [uop_split_alias_exact spec hmax]
  simp only [result_bind_ok]
  have hexpr0_sz : (splitAliasSpec spec).1.size ≤ spec.size := by
    unfold splitAliasSpec
    cases firstSubIndex spec sAS with
    | none => exact Nat.le_refl _
    | some k => simp only [Array.size_extract]; omega
  have hexpr0_ascii : isAsciiStr (splitAliasSpec spec).1 := by
    unfold splitAliasSpec
    cases firstSubIndex spec sAS with
    | none => exact ha
    | some k => exact isAscii_extract ha 0 k
  have hexpr_sz : (odinStringTrimSpace (splitAliasSpec spec).1).size ≤ spec.size :=
    Nat.le_trans (trimSpace_size_le _) hexpr0_sz
  have hexpr_max : ((odinStringTrimSpace (splitAliasSpec spec).1).size : Int) ≤ i64MaxInt := by omega
  have hexpr_ascii : isAsciiStr (odinStringTrimSpace (splitAliasSpec spec).1) :=
    isAscii_trimSpace hexpr0_ascii
  generalize hexpr : odinStringTrimSpace (splitAliasSpec spec).1 = expr at hexpr_sz hexpr_max hexpr_ascii ⊢
  generalize halias : odinStringTrimSpace (splitAliasSpec spec).2 = alias
  clear hexpr halias
  have hlp_eq : (#[(40 : U8)] : OdinString) = sLParen := rfl
  have hrp_eq : (#[(41 : U8)] : OdinString) = sRParen := rfl
  have hd_eq : (#[(68 : U8), (73 : U8), (83 : U8), (84 : U8), (73 : U8), (78 : U8), (67 : U8), (84 : U8)] : OdinString) = sDistinct := rfl
  have hstar_eq : (#[(42 : U8)] : OdinString) = sStar := rfl
  rw [hlp_eq, hrp_eq, odinStringIndex_eq expr sLParen hexpr_max, result_bind_ok,
      odinStringIndex_eq expr sRParen hexpr_max, result_bind_ok]
  cases hidx : firstSubIndex expr sLParen with
  | none =>
    have hle : (-1 : Int64) ≤ (0 : Int64) := by decide
    simp only [hle, ↓reduceIte, result_pure_eq, result_bind_ok]
  | some lp =>
    have hblp : lp + 1 ≤ expr.size := firstSubIndex_bounds expr sLParen lp hidx
    have hlp_toInt : (Int64.ofNat lp).toInt = (lp : Int) := int64_toInt_ofNat (by omega)
    have hle_iff : (Int64.ofNat lp ≤ (0 : Int64)) ↔ lp = 0 := by
      rw [int64_le_iff, hlp_toInt]
      have h0 : (0 : Int64).toInt = 0 := by decide
      omega
    by_cases hlp0 : lp = 0
    · have hle : Int64.ofNat lp ≤ (0 : Int64) := hle_iff.mpr hlp0
      have hbeq : (lp == 0) = true := beq_iff_eq.mpr hlp0
      simp only [hle, hbeq, Bool.true_or, ↓reduceIte, result_pure_eq, result_bind_ok]
    · have hnle : ¬ (Int64.ofNat lp ≤ (0 : Int64)) := fun h => hlp0 (hle_iff.mp h)
      have hbeq : (lp == 0) = false := beq_false_of_ne hlp0
      simp only [hnle, hbeq, Bool.false_or, ↓reduceIte,
        sliceLen_ok expr hexpr_max, result_bind_ok, result_pure_eq]
      rw [rp_ne_last_eq expr (by omega) hexpr_max]
      cases hrp_ne : (firstSubIndex expr sRParen != some (expr.size - 1))
      · have hfi_rp : firstSubIndex expr sRParen = some (expr.size - 1) := by
          cases h : firstSubIndex expr sRParen <;> simp [h] at hrp_ne
          exact congrArg some hrp_ne
        have hlast_rp : expr[expr.size - 1]'(by omega) = (41 : U8) := by
          have hmatch : ∀ (rem i : Nat), firstSubIndexAux expr sRParen i rem = some (expr.size - 1) →
              odinStringMatchAt expr sRParen (expr.size - 1) 1 = true := by
            intro rem
            induction rem with
            | zero => intro i h; simp [firstSubIndexAux] at h
            | succ rem ih =>
              intro i h; unfold firstSubIndexAux at h
              split at h
              · split at h
                · rename_i hm; have hi : i = expr.size - 1 := Option.some.inj h; subst hi; exact hm
                · exact ih (i + 1) h
              · cases h
          have h1 : odinStringMatchAt expr sRParen (expr.size - 1) 1 = true := by
            unfold firstSubIndex at hfi_rp
            have hne0 : (sRParen.size == 0) = false := by decide
            have hngt : ¬ (sRParen.size > expr.size) := by change ¬ (1 > expr.size); omega
            simp only [hne0, Bool.false_eq_true, ↓reduceIte, hngt] at hfi_rp
            exact hmatch _ 0 hfi_rp
          unfold odinStringMatchAt at h1
          have h1a : expr.size - 1 + 0 < expr.size := by omega
          have h1b : 0 < sRParen.size := by decide
          simp only [h1a, h1b, ↓reduceDIte] at h1
          split at h1
          · rename_i heq; simpa [sRParen] using beq_iff_eq.mp heq
          · cases h1
        have hsuf : hasSuffixSpec expr sRParen = true := by
          unfold hasSuffixSpec
          have hge1 : expr.size ≥ sRParen.size := by change expr.size ≥ 1; omega
          simp only [hge1, ↓reduceIte, beq_iff_eq]
          apply Array.ext
          · simp only [Array.size_extract]; change min expr.size expr.size - (expr.size - 1) = 1; omega
          · intro j hj1 hj2
            have hj0 : j = 0 := by change j < 1 at hj2; omega
            subst hj0
            rw [Array.getElem_extract]
            simpa [sRParen] using hlast_rp
        simp only [hsuf, Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
        have hsub_fn := sliceSub_ok_toInt expr (0 : Int64) (Int64.ofNat lp) 0 lp
          (by decide) hlp_toInt (Nat.zero_le lp) (by omega)
        have ha_fn : isAsciiStr (odinStringTrimSpace (expr.extract 0 lp)) :=
          isAscii_trimSpace (isAscii_extract hexpr_ascii 0 lp)
        rw [hsub_fn, result_bind_ok, odinStringToUpper_ascii ha_fn, result_bind_ok]
        have hfn_ascii : isAsciiStr (asciiToUpperStr (odinStringTrimSpace (expr.extract 0 lp))) := isAscii_toUpper ha_fn
        rw [is_aggregate_name_exact _ hfn_ascii, result_bind_ok]
        cases hagg : isAggregateNameSpec (asciiToUpperStr (odinStringTrimSpace (expr.extract 0 lp)))
        · simp only [Bool.not_false, ↓reduceIte]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hlp_eq_40 : expr[lp]'(by omega) = (40 : U8) := by
            have hmatch : ∀ (rem i : Nat), firstSubIndexAux expr sLParen i rem = some lp →
                odinStringMatchAt expr sLParen lp 1 = true := by
              intro rem
              induction rem with
              | zero => intro i h; simp [firstSubIndexAux] at h
              | succ rem ih =>
                intro i h
                unfold firstSubIndexAux at h
                split at h
                · split at h
                  · rename_i hm
                    have hi : i = lp := Option.some.inj h
                    subst hi; exact hm
                  · exact ih (i + 1) h
                · cases h
            have h1 : odinStringMatchAt expr sLParen lp 1 = true := by
              unfold firstSubIndex at hidx
              have hne0 : (sLParen.size == 0) = false := by decide
              have hngt : ¬ (sLParen.size > expr.size) := by change ¬ (1 > expr.size); omega
              simp only [hne0, Bool.false_eq_true, ↓reduceIte, hngt] at hidx
              exact hmatch _ 0 hidx
            unfold odinStringMatchAt at h1
            have h1a : lp + 0 < expr.size := by omega
            have h1b : 0 < sLParen.size := by decide
            simp only [h1a, h1b, ↓reduceDIte] at h1
            split at h1
            · rename_i heq
              simpa [sLParen] using beq_iff_eq.mp heq
            · cases h1
          have hlp_lt_last : lp + 1 ≤ expr.size - 1 := by
            by_cases hlt : lp + 1 ≤ expr.size - 1
            · exact hlt
            · exfalso
              have heq_idx : lp = expr.size - 1 := by omega
              have hsame : expr[lp]'(by omega) = expr[expr.size - 1]'(by omega) := by congr 1
              rw [hlp_eq_40, hlast_rp] at hsame
              cases hsame
          have hadd1 : (Int64.ofNat lp + (1 : Int64)).toInt = ((lp + 1 : Nat) : Int) := by
            rw [int64_ofNat_eq_ofInt]
            exact int64_add_nat (a := lp) (b := 1) (by omega)
          have hsub1_len : (Int64.ofInt (expr.size : Int) - (1 : Int64)).toInt = ((expr.size - 1 : Nat) : Int) :=
            int64_sub_nat (a := expr.size) (b := 1) (by omega) hexpr_max
          have hsub_inner := sliceSub_ok_toInt expr
            (Int64.ofNat lp + (1 : Int64))
            (Int64.ofInt (expr.size : Int) - (1 : Int64))
            (lp + 1) (expr.size - 1)
            hadd1 hsub1_len hlp_lt_last (by omega)
          rw [hsub_inner, result_bind_ok]
          have hinner0_sz : (odinStringTrimSpace (expr.extract (lp + 1) (expr.size - 1))).size ≤ expr.size := by
            have h1 := trimSpace_size_le (expr.extract (lp + 1) (expr.size - 1))
            simp only [Array.size_extract] at h1; omega
          have hinner0_max : ((odinStringTrimSpace (expr.extract (lp + 1) (expr.size - 1))).size : Int) ≤ i64MaxInt := by omega
          have hinner0_ascii : isAsciiStr (odinStringTrimSpace (expr.extract (lp + 1) (expr.size - 1))) :=
            isAscii_trimSpace (isAscii_extract hexpr_ascii (lp + 1) (expr.size - 1))
          generalize hinner0 : odinStringTrimSpace (expr.extract (lp + 1) (expr.size - 1)) = inner0 at hinner0_sz hinner0_max hinner0_ascii ⊢
          clear hinner0
          unfold parseDistinctSpec
          rw [sliceLen_ok inner0 hinner0_max, result_bind_ok]
          have hge8_iff : (Int64.ofInt (inner0.size : Int) ≥ (8 : Int64)) ↔ 8 ≤ inner0.size := by
            rw [int64_ge_iff, int64_toInt_ofInt_nat hinner0_max]
            have h8 : (8 : Int64).toInt = 8 := by decide
            omega
          by_cases h8 : 8 ≤ inner0.size
          · have hge8 : Int64.ofInt (inner0.size : Int) ≥ (8 : Int64) := hge8_iff.mpr h8
            have hsub8 := sliceSub_ok_toInt inner0 (0 : Int64) (8 : Int64) 0 8
              (by decide) (by decide) (by omega) h8
            have ha8 : isAsciiStr (inner0.extract 0 8) := isAscii_extract hinner0_ascii 0 8
            have had : isAsciiStr sDistinct := isAscii_const (by decide)
            simp only [hge8, h8, ↓reduceDIte, ↓reduceIte, hsub8, result_bind_ok, hd_eq,
              odinStringEqualFold_ascii ha8 had]
            cases hdist : asciiEqualFold (inner0.extract 0 8) sDistinct
            · simp only [Bool.false_eq_true, ↓reduceIte, hstar_eq]
              cases (inner0 == #[]) <;> rfl
            · simp only [↓reduceIte]
              have heq8_iff : (Int64.ofInt (inner0.size : Int) == (8 : Int64)) = decide (inner0.size = 8) := by
                rw [int64_eq_iff_toInt, int64_toInt_ofInt_nat hinner0_max]
                have h8t : (8 : Int64).toInt = 8 := by decide
                rw [h8t]; simp; omega
              by_cases hsz8 : inner0.size = 8
              · have heq8T : (Int64.ofInt (inner0.size : Int) == (8 : Int64)) = true := by
                  rw [heq8_iff]; exact decide_eq_true hsz8
                rw [heq8T]
                simp only [hsz8, ↓reduceDIte, ↓reduceIte]
              · have heq8F : (Int64.ofInt (inner0.size : Int) == (8 : Int64)) = false := by
                  rw [heq8_iff]; exact decide_eq_false hsz8
                have h8lt : 8 < inner0.size := by omega
                have hget8 : sliceGet inner0 (8 : Int64) = .ok (inner0[8]'h8lt) :=
                  sliceGet_ok_nat inner0 8 h8lt hinner0_max
                simp only [heq8F, hsz8, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, hget8, result_bind_ok]
                unfold isDistinctSep
                cases hsep : (((inner0[8]'h8lt == (32 : U8)) || (inner0[8]'h8lt == (9 : U8))) || (inner0[8]'h8lt == (10 : U8))) || (inner0[8]'h8lt == (13 : U8))
                · simp only [Bool.false_eq_true, ↓reduceIte, hstar_eq]
                  cases (inner0 == #[]) <;> rfl
                · simp only [↓reduceIte]
                  have hsub9 := sliceSub_ok_toInt inner0 (9 : Int64) (Int64.ofInt (inner0.size : Int))
                    9 inner0.size (by decide) (int64_toInt_ofInt_nat hinner0_max) (by omega) (Nat.le_refl _)
                  rw [hsub9, result_bind_ok, hstar_eq]
                  cases (odinStringTrimSpace (inner0.extract 9 inner0.size) == #[]) <;> rfl
          · have hnge8 : ¬ (Int64.ofInt (inner0.size : Int) ≥ (8 : Int64)) := fun h => h8 (hge8_iff.mp h)
            simp only [hnge8, h8, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, result_bind_ok, hstar_eq]
            cases (inner0 == #[]) <;> rfl
      · cases hasSuffixSpec expr sRParen <;> simp [result_bind_ok, result_pure_eq]

/-- Universal structural invariants whenever `parse_agg spec` succeeds:
    `fn` is one of the 5 canonical uppercase aggregate names (`COUNT`, `SUM`, `MIN`, `MAX`, `AVG`),
    `col` is non-empty, `star` equals `col == "*"`, `expr` and `alias` are trimmed,
    `name` defaults to `expr` iff the trimmed alias is empty, `expr` satisfies `is_call_text` and
    trailing `")"`, and the first `')'` is the final character (ruling out compound expressions). -/
theorem parse_agg_ok_invariants (spec : OdinString) (agg : Agg)
    (hmax : (spec.size : Int) ≤ i64MaxInt) (ha : isAsciiStr spec)
    (hok : parse_agg spec = .ok (agg, true)) :
    isCanonicalAggFn agg.fn ∧
    agg.col ≠ #[] ∧
    agg.star = (agg.col == sStar) ∧
    agg.expr = odinStringTrimSpace (splitAliasSpec spec).1 ∧
    agg.name = (if odinStringTrimSpace (splitAliasSpec spec).2 != #[] then odinStringTrimSpace (splitAliasSpec spec).2 else agg.expr) ∧
    is_call_text agg.expr = .ok true ∧
    strings_has_suffix agg.expr sRParen = .ok true ∧
    firstSubIndex agg.expr sRParen = some (agg.expr.size - 1) := by
  rw [parse_agg_exact spec hmax ha] at hok
  have hspec := Result.ok.inj hok
  unfold parseAggSpec at hspec
  dsimp only at hspec
  have hexpr0_sz : (splitAliasSpec spec).1.size ≤ spec.size := by
    unfold splitAliasSpec
    cases firstSubIndex spec sAS with
    | none => exact Nat.le_refl _
    | some k => simp only [Array.size_extract]; omega
  have hexpr_sz : (odinStringTrimSpace (splitAliasSpec spec).1).size ≤ spec.size :=
    Nat.le_trans (trimSpace_size_le _) hexpr0_sz
  have hexpr_max : ((odinStringTrimSpace (splitAliasSpec spec).1).size : Int) ≤ i64MaxInt := by omega
  generalize hexpr : odinStringTrimSpace (splitAliasSpec spec).1 = expr at hexpr_sz hexpr_max hspec ⊢
  generalize halias : odinStringTrimSpace (splitAliasSpec spec).2 = alias at hspec ⊢
  clear hexpr halias
  cases hidx : firstSubIndex expr sLParen with
  | none =>
    simp [hidx] at hspec
  | some lp =>
    simp only [hidx] at hspec
    by_cases hbad : (lp == 0 || !hasSuffixSpec expr sRParen || firstSubIndex expr sRParen != some (expr.size - 1)) = true
    · simp [hbad] at hspec
    · have hbadF : (lp == 0 || !hasSuffixSpec expr sRParen || firstSubIndex expr sRParen != some (expr.size - 1)) = false := by
        cases h : (lp == 0 || !hasSuffixSpec expr sRParen || firstSubIndex expr sRParen != some (expr.size - 1))
        · rfl
        · exact absurd h hbad
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hspec
      have hlp_ne0 : lp ≠ 0 := by
        intro h0; simp [h0] at hbadF
      have hsufT : hasSuffixSpec expr sRParen = true := by
        cases hs : hasSuffixSpec expr sRParen
        · simp [hs] at hbadF
        · rfl
      have hrp_eq : firstSubIndex expr sRParen = some (expr.size - 1) := by
        have hneF : (firstSubIndex expr sRParen != some (expr.size - 1)) = false := by
          cases hr : (firstSubIndex expr sRParen != some (expr.size - 1))
          · rfl
          · simp [hr] at hbadF
        simpa [bne] using hneF
      cases hagg : isAggregateNameSpec (asciiToUpperStr (odinStringTrimSpace (expr.extract 0 lp)))
      · simp [hagg] at hspec
      · simp only [hagg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hspec
        cases hres : parseDistinctSpec (odinStringTrimSpace (expr.extract (lp + 1) (expr.size - 1))) with
        | none => simp [hres] at hspec
        | some pair =>
          rw [hres] at hspec
          rcases pair with ⟨inner, isDistinct⟩
          dsimp only at hspec
          cases hempty : (inner == #[])
          · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hspec
            have hne_empty : inner ≠ #[] := by
              intro h; simp [h] at hempty
            have hagg_eq := (Prod.mk.inj hspec).1.symm
            subst hagg_eq
            refine ⟨?_, hne_empty, rfl, rfl, rfl, ?_, ?_, hrp_eq⟩
            · unfold isCanonicalAggFn
              unfold isAggregateNameSpec at hagg
              cases h1 : asciiEqualFold (asciiToUpperStr (odinStringTrimSpace (expr.extract 0 lp))) sCOUNT
              · cases h2 : asciiEqualFold (asciiToUpperStr (odinStringTrimSpace (expr.extract 0 lp))) sSUM
                · cases h3 : asciiEqualFold (asciiToUpperStr (odinStringTrimSpace (expr.extract 0 lp))) sMIN
                  · cases h4 : asciiEqualFold (asciiToUpperStr (odinStringTrimSpace (expr.extract 0 lp))) sMAX
                    · cases h5 : asciiEqualFold (asciiToUpperStr (odinStringTrimSpace (expr.extract 0 lp))) sAVG
                      · simp [h1, h2, h3, h4, h5] at hagg
                      · right; right; right; right
                        exact asciiToUpper_eq_of_fold_upper (noLower_const (by decide)) h5
                    · right; right; right; left
                      exact asciiToUpper_eq_of_fold_upper (noLower_const (by decide)) h4
                  · right; right; left
                    exact asciiToUpper_eq_of_fold_upper (noLower_const (by decide)) h3
                · right; left
                  exact asciiToUpper_eq_of_fold_upper (noLower_const (by decide)) h2
              · left
                exact asciiToUpper_eq_of_fold_upper (noLower_const (by decide)) h1
            · rw [is_call_text_exact expr hexpr_max]
              unfold isCallTextSpec
              rw [hidx]
              have hgt0 : lp > 0 := Nat.pos_of_ne_zero hlp_ne0
              simp [hgt0]
            · rw [strings_has_suffix_exact expr sRParen hexpr_max (by decide), hsufT]
          · simp [hempty] at hspec

/-- Golden vectors covering all 5 aggregate functions, case folding, whitespace trimming,
    aliases, `COUNT(*)`, and `DISTINCT`. -/
theorem parse_agg_valid_golden :
    parse_agg strCountStar = .ok ({ fn := sCOUNT, col := sStar, expr := strCountStar, name := strCountStar, star := true, dedupe := false }, true) ∧
    parse_agg strLowerCountX = .ok ({ fn := sCOUNT, col := #[120], expr := strLowerCountX, name := strLowerCountX, star := false, dedupe := false }, true) ∧
    parse_agg strSumAlias = .ok ({ fn := sSUM, col := #[97, 109, 116], expr := #[83, 85, 77, 40, 97, 109, 116, 41], name := #[116, 111, 116], star := false, dedupe := false }, true) ∧
    parse_agg strAvgSpaced = .ok ({ fn := sAVG, col := #[112], expr := strAvgSpaced, name := strAvgSpaced, star := false, dedupe := false }, true) ∧
    parse_agg strMinQual = .ok ({ fn := sMIN, col := #[97, 46, 98], expr := strMinQual, name := strMinQual, star := false, dedupe := false }, true) ∧
    parse_agg strMaxV = .ok ({ fn := sMAX, col := #[118], expr := strMaxV, name := strMaxV, star := false, dedupe := false }, true) ∧
    parse_agg strCountDistinctAs = .ok ({ fn := sCOUNT, col := #[117], expr := #[67, 79, 85, 78, 84, 40, 68, 73, 83, 84, 73, 78, 67, 84, 32, 117, 41], name := #[110], star := false, dedupe := true }, true) ∧
    parse_agg strLowerDistinct = .ok ({ fn := sCOUNT, col := #[120], expr := strLowerDistinct, name := strLowerDistinct, star := false, dedupe := true }, true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [parse_agg_exact _ (by decide) (isAscii_const (by decide))]; decide +kernel)

/-- Malformed / non-aggregate inputs are rejected by `parse_agg`, including lowercase `as` aliases. -/
theorem parse_agg_malformed_rejected :
    parse_agg #[] = .ok ({}, false) ∧
    parse_agg strBareCount = .ok ({}, false) ∧
    parse_agg strEmptyParens = .ok ({}, false) ∧
    parse_agg strParenX = .ok ({}, false) ∧
    parse_agg strFooX = .ok ({}, false) ∧
    parse_agg strUnclosedCount = .ok ({}, false) ∧
    parse_agg strReversedParens = .ok ({}, false) ∧
    parse_agg strCoalesce = .ok ({}, false) ∧
    parse_agg strLowerAs = .ok ({}, false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [parse_agg_exact _ (by decide) (isAscii_const (by decide))]; decide +kernel)

/-- Machine-checked fix theorem for patched `mongo_group.odin:parse_agg`:
    requiring the first `')'` to equal `len(expr) - 1` rejects compound arithmetic expressions
    like `"COUNT(a) + SUM(b)"` and `"SUM(a) + (b)"` cleanly. -/
theorem parse_agg_compound_expr_rejected :
    parse_agg strCompoundAgg = .ok ({}, false) ∧
    parse_agg strSumPlusParen = .ok ({}, false) := by
  refine ⟨?_, ?_⟩ <;>
    (rw [parse_agg_exact _ (by decide) (isAscii_const (by decide))]; decide +kernel)

/-- Machine-checked fix theorem for patched `mongo_group.odin:parse_agg`:
    1. Symmetric whitespace trimming: `" COUNT(*)"`, `"COUNT(*) "`, and `"COUNT(*)  AS c"` all
       parse cleanly with canonical trimmed `expr = "COUNT(*)"` and `name`.
    2. Tab/whitespace separator after `DISTINCT`: `"COUNT(DISTINCT\tx)"` parses with `dedupe = true, col = "x"`.
    3. Empty arguments `"COUNT()"` and `"COUNT(DISTINCT )"` are rejected. -/
theorem parse_agg_whitespace_and_distinct_fixed :
    parse_agg strLeadSpaceCount = .ok ({ fn := sCOUNT, col := sStar, expr := strCountStar, name := strCountStar, star := true, dedupe := false }, true) ∧
    parse_agg strTrailSpaceCount = .ok ({ fn := sCOUNT, col := sStar, expr := strCountStar, name := strCountStar, star := true, dedupe := false }, true) ∧
    parse_agg strDoubleSpaceAs = .ok ({ fn := sCOUNT, col := sStar, expr := strCountStar, name := #[99], star := true, dedupe := false }, true) ∧
    parse_agg strDistinctTab = .ok ({ fn := sCOUNT, col := #[120], expr := strDistinctTab, name := strDistinctTab, star := false, dedupe := true }, true) ∧
    parse_agg strEmptyArgCount = .ok ({}, false) ∧
    parse_agg strDistinctEmpty = .ok ({}, false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [parse_agg_exact _ (by decide) (isAscii_const (by decide))]; decide +kernel)

end TinyQueryVerified.Stage22MongoGroupProof
