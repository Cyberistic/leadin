import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage22S3TableCaptured
import TinyQueryVerified.Stage22S3TableSpec

namespace TinyQueryVerified.Stage22S3TableProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage22S3TableCaptured
open TinyQueryVerified.Stage22S3TableSpec

/-! ## Shared `Int64` / string / ASCII helpers -/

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

private theorem int64_ge_iff (a b : Int64) : (a ≥ b) ↔ b.toInt ≤ a.toInt := by
  change b ≤ a ↔ b.toInt ≤ a.toInt
  exact Int64.le_iff_toInt_le

private theorem int64_gt_iff (a b : Int64) : (a > b) ↔ b.toInt < a.toInt := by
  change b < a ↔ b.toInt < a.toInt
  exact Int64.lt_iff_toInt_lt

private theorem int64_lt_iff (a b : Int64) : (a < b) ↔ a.toInt < b.toInt :=
  Int64.lt_iff_toInt_lt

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

private theorem asciiToLowerStr_eq_map (s : OdinString) :
    s.map odinAsciiToLower = asciiToLowerStr s := by
  apply Array.toList_inj.mp
  simp [asciiToLowerStr]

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

private theorem odinStringToLower_ascii {s : OdinString} (hs : isAsciiStr s) :
    odinStringToLower s = .ok (asciiToLowerStr s) := by
  unfold odinStringToLower
  simp only [isAscii_any_ge128_false hs, Bool.false_eq_true, ↓reduceIte, asciiToLowerStr_eq_map]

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

private theorem odinStringLastIndexByteAux_eq (s : OdinString) (c : U8) (n : Nat) :
    odinStringLastIndexByteAux s c n =
      match lastByteIndexAux s c n with
      | some i => Int64.ofNat i
      | none => (-1 : Int64) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold odinStringLastIndexByteAux lastByteIndexAux
    split
    · split
      · rfl
      · exact ih
    · exact ih

private theorem odinStringLastIndexByte_eq (s : OdinString) (c : U8) (hs : (s.size : Int) ≤ i64MaxInt) :
    odinStringLastIndexByte s c = .ok (match lastByteIndex s c with
      | some i => Int64.ofNat i
      | none => (-1 : Int64)) := by
  unfold odinStringLastIndexByte lastByteIndex
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte, odinStringLastIndexByteAux_eq]

private theorem lastByteIndexAux_lt (s : OdinString) (c : U8) (n i : Nat)
    (h : lastByteIndexAux s c n = some i) :
    i < n ∧ i < s.size := by
  induction n with
  | zero => simp [lastByteIndexAux] at h
  | succ n ih =>
    unfold lastByteIndexAux at h
    split at h
    · rename_i hlt
      split at h
      · have hi : n = i := Option.some.inj h; subst hi; exact ⟨Nat.lt_succ_self _, hlt⟩
      · obtain ⟨h1, h2⟩ := ih h; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · obtain ⟨h1, h2⟩ := ih h; exact ⟨Nat.lt_succ_of_lt h1, h2⟩

private theorem odinStringIndexByteAux_eq (s : OdinString) (c : U8) (i : Nat) :
    odinStringIndexByteAux s c i =
      match firstByteIndexAux s c i with
      | some k => Int64.ofNat k
      | none => (-1 : Int64) := by
  unfold odinStringIndexByteAux firstByteIndexAux
  split
  · split
    · rfl
    · exact odinStringIndexByteAux_eq s c (i + 1)
  · rfl
termination_by s.size - i

private theorem odinStringIndexByte_eq (s : OdinString) (c : U8) (hs : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndexByte s c = .ok (match firstByteIndex s c with
      | some k => Int64.ofNat k
      | none => (-1 : Int64)) := by
  unfold odinStringIndexByte firstByteIndex
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte, odinStringIndexByteAux_eq]

private theorem firstByteIndexAux_lt (s : OdinString) (c : U8) (i k : Nat)
    (h : firstByteIndexAux s c i = some k) :
    k < s.size := by
  unfold firstByteIndexAux at h
  split at h
  · rename_i hlt
    split at h
    · have hk : i = k := Option.some.inj h; omega
    · exact firstByteIndexAux_lt s c (i + 1) k h
  · cases h
termination_by s.size - i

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
      · have hk : i = k := Option.some.inj h; omega
      · exact ih (i + 1) h
    · cases h

private theorem firstSubIndex_bounds (s sub : OdinString) (k : Nat)
    (h : firstSubIndex s sub = some k) :
    k + sub.size ≤ s.size := by
  unfold firstSubIndex at h
  split at h
  · rename_i h0
    have hsz0 : sub.size = 0 := beq_iff_eq.mp h0
    have hk : 0 = k := Option.some.inj h; omega
  · split at h
    · cases h
    · exact firstSubIndexAux_bounds s sub 0 _ k h

private theorem trimSpace_size_le (s : OdinString) :
    (odinStringTrimSpace s).size ≤ s.size := by
  unfold odinStringTrimSpace
  simp only [Array.size_extract]; omega

private theorem ite_prop {P : OdinString → Prop} {c : Bool} {a b : OdinString}
    (ha : P a) (hb : P b) : P (if c then a else b) := by
  cases c <;> assumption

private theorem if_ok_else (c : Bool) (a b : OdinString) :
    (if c = true then Result.ok a else Result.ok b) = Result.ok (if c = true then a else b) := by
  cases c <;> rfl

private theorem mimeForLowerExt_ascii (ext : OdinString) :
    isAsciiStr (mimeForLowerExt ext) := by
  unfold mimeForLowerExt
  repeat (apply ite_prop; · exact isAscii_const (by decide))
  exact isAscii_const (by decide)

private theorem inferContentTypeSpec_ascii (key : OdinString) :
    isAsciiStr (inferContentTypeSpec key) := by
  unfold inferContentTypeSpec
  cases lastByteIndex key (46 : U8) with
  | none => dsimp only; exact isAscii_const (by decide)
  | some d =>
    dsimp only
    cases lastByteIndex key (47 : U8) with
    | none => dsimp only; exact mimeForLowerExt_ascii _
    | some sl =>
      dsimp only
      by_cases hlt : d < sl
      · simp only [hlt, ↓reduceIte]; exact isAscii_const (by decide)
      · simp only [hlt, ↓reduceIte]; exact mimeForLowerExt_ascii _

private theorem mimeForLowerExt_size_le (ext : OdinString) :
    ((mimeForLowerExt ext).size : Int) ≤ i64MaxInt := by
  unfold mimeForLowerExt
  repeat (apply ite_prop (P := fun s => (s.size : Int) ≤ i64MaxInt); · decide)
  decide

private theorem inferContentTypeSpec_size_le (key : OdinString) :
    ((inferContentTypeSpec key).size : Int) ≤ i64MaxInt := by
  unfold inferContentTypeSpec
  cases lastByteIndex key (46 : U8) with
  | none => dsimp only; decide
  | some d =>
    dsimp only
    cases lastByteIndex key (47 : U8) with
    | none => dsimp only; exact mimeForLowerExt_size_le _
    | some sl =>
      dsimp only
      by_cases hlt : d < sl
      · simp only [hlt, ↓reduceIte]; decide
      · simp only [hlt, ↓reduceIte]; exact mimeForLowerExt_size_le _

/-! ## 1. `strings_has_suffix` (`#no_bounds_check` at `core/strings/strings.odin:616`) -/

/-- Exact specification of `core:strings.has_suffix`, certifying `#no_bounds_check` UB-free. -/
theorem strings_has_suffix_exact (s suffix : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) (hsuf : (suffix.size : Int) ≤ i64MaxInt) :
    strings_has_suffix s suffix = .ok (hasSuffixSpec s suffix) := by
  unfold strings_has_suffix hasSuffixSpec
  rw [sliceLen_ok s hs, sliceLen_ok suffix hsuf]
  simp only [result_bind_ok]
  have hge_iff : (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) ↔ suffix.size ≤ s.size := by
    rw [int64_ge_iff, int64_toInt_ofInt_nat hs, int64_toInt_ofInt_nat hsuf]; omega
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
    rw [hsub]; rfl
  · have hnge : ¬ (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) := fun h => hle (hge_iff.mp h)
    have hnge_nat : ¬ (s.size ≥ suffix.size) := hle
    simp only [hnge, hnge_nat, ↓reduceIte, result_pure_eq]

/-! ## 2. `parse_mode_and_format` (`s3/table.odin:80`) -/

/-- Exact specification and UB-freedom of `s3/table.odin:parse_mode_and_format` on all ASCII inputs. -/
theorem parse_mode_and_format_exact (mode_s fmt_s : OdinString)
    (hm_a : isAsciiStr mode_s) (hf_a : isAsciiStr fmt_s)
    (hm_sz : ((mode_s.size + 19 : Nat) : Int) ≤ i64MaxInt)
    (hf_sz : ((fmt_s.size + 21 : Nat) : Int) ≤ i64MaxInt) :
    parse_mode_and_format mode_s fmt_s = .ok (parseModeAndFormatSpec mode_s fmt_s) := by
  unfold parse_mode_and_format parseModeAndFormatSpec
  have hds_a : isAsciiStr sDataset := isAscii_const (by decide)
  have hbl_a : isAsciiStr sBlob := isAscii_const (by decide)
  have hds_eq : (#[(100 : U8), (97 : U8), (116 : U8), (97 : U8), (115 : U8), (101 : U8), (116 : U8)] : OdinString) = sDataset := rfl
  have hbl_eq : (#[(98 : U8), (108 : U8), (111 : U8), (98 : U8)] : OdinString) = sBlob := rfl
  have hm_pfx : (#[(115 : U8), (51 : U8), (58 : U8), (32 : U8), (117 : U8), (110 : U8), (107 : U8), (110 : U8), (111 : U8), (119 : U8), (110 : U8), (32 : U8), (109 : U8), (111 : U8), (100 : U8), (101 : U8), (32 : U8), (39 : U8)] : OdinString) = sUnknownModePfx := rfl
  have hf_pfx : (#[(115 : U8), (51 : U8), (58 : U8), (32 : U8), (117 : U8), (110 : U8), (107 : U8), (110 : U8), (111 : U8), (119 : U8), (110 : U8), (32 : U8), (102 : U8), (111 : U8), (114 : U8), (109 : U8), (97 : U8), (116 : U8), (32 : U8), (39 : U8)] : OdinString) = sUnknownFmtPfx := rfl
  have hq : (#[(39 : U8)] : OdinString) = sQuote := rfl
  have hauto : (#[(97 : U8), (117 : U8), (116 : U8), (111 : U8)] : OdinString) = sAuto := rfl
  have hparq : (#[(112 : U8), (97 : U8), (114 : U8), (113 : U8), (117 : U8), (101 : U8), (116 : U8)] : OdinString) = sParquet := rfl
  have hcsv  : (#[(99 : U8), (115 : U8), (118 : U8)] : OdinString) = sCsv := rfl
  have hjson : (#[(106 : U8), (115 : U8), (111 : U8), (110 : U8)] : OdinString) = sJson := rfl
  rw [hds_eq, odinStringEqualFold_ascii hm_a hds_a, result_bind_ok]
  cases hds : asciiEqualFold mode_s sDataset
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hm_ne : (mode_s != #[]) = true
    · simp only [hm_ne, ↓reduceIte, hbl_eq, odinStringEqualFold_ascii hm_a hbl_a, result_bind_ok,
        result_pure_eq, Bool.true_and]
      cases hbl : asciiEqualFold mode_s sBlob
      · simp only [Bool.not_false, ↓reduceIte, hm_pfx, hq]
        have hcat := odinStringConcatenate_three sUnknownModePfx mode_s sQuote (by
          change ((18 + mode_s.size + 1 : Nat) : Int) ≤ i64MaxInt; omega)
        rw [hcat, result_bind_ok]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, odinStringToLower_ascii hf_a,
          result_bind_ok, hauto, hparq, hcsv, hjson, hf_pfx, hq]
        have hcat := odinStringConcatenate_three sUnknownFmtPfx fmt_s sQuote (by
          change ((20 + fmt_s.size + 1 : Nat) : Int) ≤ i64MaxInt; omega)
        cases ((asciiToLowerStr fmt_s == #[]) || (asciiToLowerStr fmt_s == sAuto)) <;>
        cases (asciiToLowerStr fmt_s == sParquet) <;>
        cases (asciiToLowerStr fmt_s == sCsv) <;>
        cases (asciiToLowerStr fmt_s == sJson) <;>
        (simp only [↓reduceIte, Bool.false_eq_true, hcat, result_bind_ok, result_pure_eq]; try rfl)
    · have hm_neF : (mode_s != #[]) = false := by
        cases h : (mode_s != #[])
        · rfl
        · exact absurd h hm_ne
      simp only [hm_neF, Bool.false_eq_true, Bool.false_and, ↓reduceIte, result_pure_eq,
        result_bind_ok, odinStringToLower_ascii hf_a, hauto, hparq, hcsv, hjson, hf_pfx, hq]
      have hcat := odinStringConcatenate_three sUnknownFmtPfx fmt_s sQuote (by
        change ((20 + fmt_s.size + 1 : Nat) : Int) ≤ i64MaxInt; omega)
      cases ((asciiToLowerStr fmt_s == #[]) || (asciiToLowerStr fmt_s == sAuto)) <;>
      cases (asciiToLowerStr fmt_s == sParquet) <;>
      cases (asciiToLowerStr fmt_s == sCsv) <;>
      cases (asciiToLowerStr fmt_s == sJson) <;>
      (simp only [↓reduceIte, Bool.false_eq_true, hcat, result_bind_ok, result_pure_eq]; try rfl)
  · simp only [↓reduceIte, odinStringToLower_ascii hf_a, result_bind_ok,
      hauto, hparq, hcsv, hjson, hf_pfx, hq]
    have hcat := odinStringConcatenate_three sUnknownFmtPfx fmt_s sQuote (by
      change ((20 + fmt_s.size + 1 : Nat) : Int) ≤ i64MaxInt; omega)
    cases ((asciiToLowerStr fmt_s == #[]) || (asciiToLowerStr fmt_s == sAuto)) <;>
    cases (asciiToLowerStr fmt_s == sParquet) <;>
    cases (asciiToLowerStr fmt_s == sCsv) <;>
    cases (asciiToLowerStr fmt_s == sJson) <;>
    (simp only [↓reduceIte, Bool.false_eq_true, hcat, result_bind_ok, result_pure_eq]; try rfl)

/-- Exact validity characterization and case-insensitive golden vectors for `parse_mode_and_format`:
    returns empty `err = #[]` iff `mode_s` is `""`/`"blob"`/`"dataset"` (ASCII case-insensitive)
    and `fmt_s` lowercased is in `{"", "auto", "parquet", "csv", "json"}`. -/
theorem parse_mode_and_format_validity_and_golden :
    (∀ mode_s fmt_s : OdinString,
      isAsciiStr mode_s → isAsciiStr fmt_s →
      ((mode_s.size + 19 : Nat) : Int) ≤ i64MaxInt →
      ((fmt_s.size + 21 : Nat) : Int) ≤ i64MaxInt →
      ((∃ m f, parse_mode_and_format mode_s fmt_s = .ok (m, f, #[])) ↔
        (asciiEqualFold mode_s sDataset = true ∨ mode_s = #[] ∨ asciiEqualFold mode_s sBlob = true) ∧
        (asciiToLowerStr fmt_s = #[] ∨ asciiToLowerStr fmt_s = sAuto ∨
         asciiToLowerStr fmt_s = sParquet ∨ asciiToLowerStr fmt_s = sCsv ∨
         asciiToLowerStr fmt_s = sJson))) ∧
    parse_mode_and_format #[] #[] = .ok (.BLOB, .AUTO, #[]) ∧
    parse_mode_and_format strUpperBlob strUpperAuto = .ok (.BLOB, .AUTO, #[]) ∧
    parse_mode_and_format strMixedDataset strUpperParquet = .ok (.DATASET, .PARQUET, #[]) ∧
    parse_mode_and_format strMixedDataset strMixedCsv = .ok (.DATASET, .CSV, #[]) ∧
    parse_mode_and_format strMixedDataset strMixedJson = .ok (.DATASET, .JSON, #[]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro mode_s fmt_s hm_a hf_a hm_sz hf_sz
    rw [parse_mode_and_format_exact mode_s fmt_s hm_a hf_a hm_sz hf_sz]
    unfold parseModeAndFormatSpec
    have herr_m : sUnknownModePfx ++ mode_s ++ sQuote ≠ #[] := by
      intro h
      have hsz := congrArg Array.size h
      simp [sUnknownModePfx, sQuote] at hsz
    have herr_f : sUnknownFmtPfx ++ fmt_s ++ sQuote ≠ #[] := by
      intro h
      have hsz := congrArg Array.size h
      simp [sUnknownFmtPfx, sQuote] at hsz
    have hfmt_iff : ∀ (md : Table_Mode),
        (∃ m f, Result.ok (if asciiToLowerStr fmt_s == #[] || asciiToLowerStr fmt_s == sAuto then (md, Dataset_Format.AUTO, #[])
          else if asciiToLowerStr fmt_s == sParquet then (md, Dataset_Format.PARQUET, #[])
          else if asciiToLowerStr fmt_s == sCsv then (md, Dataset_Format.CSV, #[])
          else if asciiToLowerStr fmt_s == sJson then (md, Dataset_Format.JSON, #[])
          else (md, Dataset_Format.AUTO, sUnknownFmtPfx ++ fmt_s ++ sQuote)) = Result.ok (m, f, #[])) ↔
        (asciiToLowerStr fmt_s = #[] ∨ asciiToLowerStr fmt_s = sAuto ∨
         asciiToLowerStr fmt_s = sParquet ∨ asciiToLowerStr fmt_s = sCsv ∨
         asciiToLowerStr fmt_s = sJson) := by
      intro md
      cases h1 : (asciiToLowerStr fmt_s == #[]) <;>
      cases h2 : (asciiToLowerStr fmt_s == sAuto) <;>
      cases h3 : (asciiToLowerStr fmt_s == sParquet) <;>
      cases h4 : (asciiToLowerStr fmt_s == sCsv) <;>
      cases h5 : (asciiToLowerStr fmt_s == sJson) <;>
      simp only [Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      all_goals
        constructor
        · rintro ⟨m, f, hok⟩
          have h := (Prod.mk.inj (Prod.mk.inj (Result.ok.inj hok)).2).2
          first
            | (left; exact beq_iff_eq.mp h1)
            | (right; left; exact beq_iff_eq.mp h2)
            | (right; right; left; exact beq_iff_eq.mp h3)
            | (right; right; right; left; exact beq_iff_eq.mp h4)
            | (right; right; right; right; exact beq_iff_eq.mp h5)
            | exact absurd h herr_f
        · intro hdisj
          first
            | exact ⟨md, _, rfl⟩
            | (rcases hdisj with heq | heq | heq | heq | heq
               · rw [beq_iff_eq.mpr heq] at h1; cases h1
               · rw [beq_iff_eq.mpr heq] at h2; cases h2
               · rw [beq_iff_eq.mpr heq] at h3; cases h3
               · rw [beq_iff_eq.mpr heq] at h4; cases h4
               · rw [beq_iff_eq.mpr heq] at h5; cases h5)
    cases hds : asciiEqualFold mode_s sDataset
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hm0 : mode_s = #[]
      · have hne : (mode_s != #[]) = false := by simp [bne, hm0]
        simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [hfmt_iff .BLOB]
        exact ⟨fun hf => ⟨Or.inr (Or.inl hm0), hf⟩, fun h => h.2⟩
      · have hne : (mode_s != #[]) = true := by simp [bne, beq_false_of_ne hm0]
        simp only [hne, Bool.true_and]
        cases hbl : asciiEqualFold mode_s sBlob
        · simp only [Bool.not_false, ↓reduceIte]
          constructor
          · rintro ⟨m, f, hok⟩
            exact absurd (Prod.mk.inj (Prod.mk.inj (Result.ok.inj hok)).2).2 herr_m
          · rintro ⟨h1 | h2 | h3, _⟩
            · cases h1
            · exact absurd h2 hm0
            · cases h3
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hfmt_iff .BLOB]
          exact ⟨fun hf => ⟨by simp [hbl], hf⟩, fun h => h.2⟩
    · simp only [↓reduceIte]
      rw [hfmt_iff .DATASET]
      exact ⟨fun hf => ⟨by simp [hds], hf⟩, fun h => h.2⟩
  · rw [parse_mode_and_format_exact _ _ (isAscii_const (by decide)) (isAscii_const (by decide)) (by decide) (by decide)]; rfl
  · rw [parse_mode_and_format_exact _ _ (isAscii_const (by decide)) (isAscii_const (by decide)) (by decide) (by decide)]; rfl
  · rw [parse_mode_and_format_exact _ _ (isAscii_const (by decide)) (isAscii_const (by decide)) (by decide) (by decide)]; rfl
  · rw [parse_mode_and_format_exact _ _ (isAscii_const (by decide)) (isAscii_const (by decide)) (by decide) (by decide)]; rfl
  · rw [parse_mode_and_format_exact _ _ (isAscii_const (by decide)) (isAscii_const (by decide)) (by decide) (by decide)]; rfl

/-- Real validation edge-case bugs in unmodified `s3/table.odin:80-89`:
    1. Dataset-only formats (`"parquet"`, `"csv"`, `"json"`) are accepted in `BLOB` mode without error.
    2. Unknown format after `"dataset"` returns partial `mode = .DATASET` alongside non-empty error string.
    3. Format vocabulary mismatch: `"tsv"`, `"jsonl"`, and `"ndjson"` are rejected by `parse_mode_and_format`
       even though `infer_content_type` and `infer_dataset_format` recognize them.
    4. Surrounding whitespace (`" dataset "`, `" csv "`) is not trimmed and triggers unknown mode/format errors. -/
theorem parse_mode_and_format_edge_case_bugs :
    parse_mode_and_format sBlob sParquet = .ok (.BLOB, .PARQUET, #[]) ∧
    parse_mode_and_format #[] sCsv = .ok (.BLOB, .CSV, #[]) ∧
    parse_mode_and_format sDataset strBad = .ok (.DATASET, .AUTO, sUnknownFmtPfx ++ strBad ++ sQuote) ∧
    parse_mode_and_format strBad sParquet = .ok (.BLOB, .AUTO, sUnknownModePfx ++ strBad ++ sQuote) ∧
    parse_mode_and_format sDataset strTsv = .ok (.DATASET, .AUTO, sUnknownFmtPfx ++ strTsv ++ sQuote) ∧
    parse_mode_and_format sDataset strJsonl = .ok (.DATASET, .AUTO, sUnknownFmtPfx ++ strJsonl ++ sQuote) ∧
    parse_mode_and_format sDataset strNdjson = .ok (.DATASET, .AUTO, sUnknownFmtPfx ++ strNdjson ++ sQuote) ∧
    parse_mode_and_format strSpacedDataset sCsv = .ok (.BLOB, .AUTO, sUnknownModePfx ++ strSpacedDataset ++ sQuote) ∧
    parse_mode_and_format sDataset strSpacedCsv = .ok (.DATASET, .AUTO, sUnknownFmtPfx ++ strSpacedCsv ++ sQuote) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [parse_mode_and_format_exact _ _ (isAscii_const (by decide)) (isAscii_const (by decide)) (by decide) (by decide)]; rfl)

/-! ## 3. `infer_content_type` (`s3/table.odin:96`) -/

/-- Exact specification and UB-freedom of `s3/table.odin:infer_content_type`.
    Only the extension suffix after the final `'.'` (when after the final `'/'`) need be ASCII;
    directory and filename stem bytes may be arbitrary bytes. -/
theorem infer_content_type_exact (key : OdinString)
    (hmax : (key.size : Int) ≤ i64MaxInt) (hext : hasAsciiExt key) :
    infer_content_type key = .ok (inferContentTypeSpec key) := by
  unfold infer_content_type inferContentTypeSpec
  rw [odinStringLastIndexByte_eq key (46 : U8) hmax,
      odinStringLastIndexByte_eq key (47 : U8) hmax]
  simp only [result_bind_ok]
  cases hd : lastByteIndex key (46 : U8) with
  | none =>
    have hlt : ((-1 : Int64) < (0 : Int64)) = true := by decide
    simp only [hlt, Bool.true_or, ↓reduceIte]
    rfl
  | some d =>
    have hd_lt : d < key.size := (lastByteIndexAux_lt key (46 : U8) key.size d hd).2
    have hd_toInt : (Int64.ofNat d).toInt = (d : Int) := int64_toInt_ofNat (by omega)
    have hnot_neg : decide (Int64.ofNat d < (0 : Int64)) = false := by
      apply decide_eq_false
      rw [int64_lt_iff, hd_toInt]
      have h0 : (0 : Int64).toInt = 0 := by decide
      omega
    have hdispatch : ∀ (ext : OdinString),
        (do
          if ((ext == extPng)) then return mimePng
          else if ((ext == extJpg) || (ext == extJpeg)) then return mimeJpeg
          else if ((ext == extGif)) then return mimeGif
          else if ((ext == extWebp)) then return mimeWebp
          else if ((ext == extSvg)) then return mimeSvg
          else if ((ext == extAvif)) then return mimeAvif
          else if ((ext == extIco)) then return mimeIco
          else if ((ext == extPdf)) then return mimePdf
          else if ((ext == extJson)) then return mimeJson
          else if ((ext == extJsonl) || (ext == extNdjson)) then return mimeNdjson
          else if ((ext == extCsv)) then return mimeCsv
          else if ((ext == extTsv)) then return mimeTsv
          else if ((ext == extParquet)) then return mimeParquet
          else if ((ext == extTxt) || (ext == extLog) || (ext == extMd)) then return mimePlain
          else if ((ext == extHtml) || (ext == extHtm)) then return mimeHtml
          else if ((ext == extXml)) then return mimeXml
          else if ((ext == extWasm)) then return mimeWasm
          else if ((ext == extZip)) then return mimeZip
          else if ((ext == extGz)) then return mimeGzip
          else if ((ext == extMp4)) then return mimeMp4
          else if ((ext == extMp3)) then return mimeMp3
          else pure ()
          return mimeOctet : Result OdinString) = .ok (mimeForLowerExt ext) := by
      intro ext
      unfold mimeForLowerExt
      simp only [result_pure_eq, result_bind_ok, if_ok_else]
    cases hsl : lastByteIndex key (47 : U8) with
    | none =>
      have hnot_lt : decide (Int64.ofNat d < (-1 : Int64)) = false := by
        apply decide_eq_false
        rw [int64_lt_iff, hd_toInt]
        have hm1 : (-1 : Int64).toInt = -1 := by decide
        omega
      simp only [hnot_neg, hnot_lt, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [sliceLen_ok key hmax, result_bind_ok]
      have hsub := sliceSub_ok_toInt key (Int64.ofNat d) (Int64.ofInt (key.size : Int))
        d key.size hd_toInt (int64_toInt_ofInt_nat hmax) (Nat.le_of_lt hd_lt) (Nat.le_refl _)
      have ha_ext : isAsciiStr (key.extract d key.size) := by
        unfold hasAsciiExt at hext; rw [hd, hsl] at hext; exact hext
      rw [hsub, result_bind_ok, odinStringToLower_ascii ha_ext, result_bind_ok]
      exact hdispatch _
    | some sl =>
      have hsl_lt : sl < key.size := (lastByteIndexAux_lt key (47 : U8) key.size sl hsl).2
      have hsl_toInt : (Int64.ofNat sl).toInt = (sl : Int) := int64_toInt_ofNat (by omega)
      have hlt_iff : (Int64.ofNat d < Int64.ofNat sl) ↔ d < sl := by
        rw [int64_lt_iff, hd_toInt, hsl_toInt]; omega
      by_cases hlt : d < sl
      · have hlt_b : decide (Int64.ofNat d < Int64.ofNat sl) = true := decide_eq_true (hlt_iff.mpr hlt)
        simp only [hnot_neg, hlt_b, Bool.false_or, ↓reduceIte, hlt]
        rfl
      · have hlt_b : decide (Int64.ofNat d < Int64.ofNat sl) = false :=
          decide_eq_false (fun h => hlt (hlt_iff.mp h))
        simp only [hnot_neg, hlt_b, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hlt]
        rw [sliceLen_ok key hmax, result_bind_ok]
        have hsub := sliceSub_ok_toInt key (Int64.ofNat d) (Int64.ofInt (key.size : Int))
          d key.size hd_toInt (int64_toInt_ofInt_nat hmax) (Nat.le_of_lt hd_lt) (Nat.le_refl _)
        have ha_ext : isAsciiStr (key.extract d key.size) := by
          unfold hasAsciiExt at hext; rw [hd, hsl] at hext; exact hext (by omega)
        rw [hsub, result_bind_ok, odinStringToLower_ascii ha_ext, result_bind_ok]
        exact hdispatch _

/-- All 26 recognized extensions in `infer_content_type` (plus case folding and unknown fallback)
    map to their exact RFC/IANA MIME types. -/
theorem infer_content_type_all_26_extensions :
    infer_content_type extPng = .ok mimePng ∧
    infer_content_type extJpg = .ok mimeJpeg ∧
    infer_content_type extJpeg = .ok mimeJpeg ∧
    infer_content_type extGif = .ok mimeGif ∧
    infer_content_type extWebp = .ok mimeWebp ∧
    infer_content_type extSvg = .ok mimeSvg ∧
    infer_content_type extAvif = .ok mimeAvif ∧
    infer_content_type extIco = .ok mimeIco ∧
    infer_content_type extPdf = .ok mimePdf ∧
    infer_content_type extJson = .ok mimeJson ∧
    infer_content_type extJsonl = .ok mimeNdjson ∧
    infer_content_type extNdjson = .ok mimeNdjson ∧
    infer_content_type extCsv = .ok mimeCsv ∧
    infer_content_type extTsv = .ok mimeTsv ∧
    infer_content_type extParquet = .ok mimeParquet ∧
    infer_content_type extTxt = .ok mimePlain ∧
    infer_content_type extLog = .ok mimePlain ∧
    infer_content_type extMd = .ok mimePlain ∧
    infer_content_type extHtml = .ok mimeHtml ∧
    infer_content_type extHtm = .ok mimeHtml ∧
    infer_content_type extXml = .ok mimeXml ∧
    infer_content_type extWasm = .ok mimeWasm ∧
    infer_content_type extZip = .ok mimeZip ∧
    infer_content_type extGz = .ok mimeGzip ∧
    infer_content_type extMp4 = .ok mimeMp4 ∧
    infer_content_type extMp3 = .ok mimeMp3 ∧
    infer_content_type strUpperPng = .ok mimePng ∧
    infer_content_type strMixedParquet = .ok mimeParquet ∧
    infer_content_type strUpperJsonl = .ok mimeNdjson ∧
    infer_content_type strBinFile = .ok mimeOctet := by
  have hasc : ∀ s : OdinString, isAsciiStr s → hasAsciiExt s := by
    intro s hs
    unfold hasAsciiExt
    cases lastByteIndex s (46 : U8) with
    | none => trivial
    | some d =>
      cases lastByteIndex s (47 : U8) with
      | none => exact isAscii_extract hs d s.size
      | some sl => intro _; exact isAscii_extract hs d s.size
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [infer_content_type_exact _ (by decide) (hasc _ (isAscii_const (by decide)))]; rfl)

/-- Extension/slash boundary behavior and dotfile edge cases in `infer_content_type`:
    1. Universal fallback: any key with no `'.'` or whose last `'.'` precedes its last `'/'`
       returns `"application/octet-stream"` (even with non-ASCII bytes!).
    2. Directory dots (`"dir.png/file"`) and trailing slashes (`"a.png/"`) fall back to `"application/octet-stream"`.
    3. Multi-dot keys (`"a.tar.gz"`) classify by the final extension (`"application/gzip"`).
    4. Bare dotfiles (`".png"`, `"dir/.json"`) are classified by extension despite having an empty filename stem. -/
theorem infer_content_type_boundaries :
    (∀ key : OdinString, (key.size : Int) ≤ i64MaxInt →
      (lastByteIndex key (46 : U8) = none ∨
       ∃ d sl, lastByteIndex key (46 : U8) = some d ∧ lastByteIndex key (47 : U8) = some sl ∧ d < sl) →
      infer_content_type key = .ok mimeOctet) ∧
    infer_content_type #[] = .ok mimeOctet ∧
    infer_content_type strDirPngFile = .ok mimeOctet ∧
    infer_content_type strTrailSlashPng = .ok mimeOctet ∧
    infer_content_type strATarGz = .ok mimeGzip ∧
    infer_content_type strDirDotJson = .ok mimeJson := by
  have hasc : ∀ s : OdinString, isAsciiStr s → hasAsciiExt s := by
    intro s hs
    unfold hasAsciiExt
    cases lastByteIndex s (46 : U8) with
    | none => trivial
    | some d =>
      cases lastByteIndex s (47 : U8) with
      | none => exact isAscii_extract hs d s.size
      | some sl => intro _; exact isAscii_extract hs d s.size
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro key hmax hcond
    have hext : hasAsciiExt key := by
      unfold hasAsciiExt
      rcases hcond with hnone | ⟨d, sl, hd, hsl, hlt⟩
      · rw [hnone]; trivial
      · rw [hd, hsl]; intro hge; omega
    rw [infer_content_type_exact key hmax hext]
    unfold inferContentTypeSpec
    rcases hcond with hnone | ⟨d, sl, hd, hsl, hlt⟩
    · rw [hnone]
    · rw [hd, hsl]; simp [hlt]
  · rw [infer_content_type_exact _ (by decide) (hasc _ (isAscii_const (by decide)))]; rfl
  · rw [infer_content_type_exact _ (by decide) (hasc _ (isAscii_const (by decide)))]; rfl
  · rw [infer_content_type_exact _ (by decide) (hasc _ (isAscii_const (by decide)))]; rfl
  · rw [infer_content_type_exact _ (by decide) (hasc _ (isAscii_const (by decide)))]; rfl
  · rw [infer_content_type_exact _ (by decide) (hasc _ (isAscii_const (by decide)))]; rfl

/-! ## 4. `valid_segment_value` (`s3/table.odin:154`) -/

/-- Exact specification and UB-freedom of `s3/table.odin:valid_segment_value`,
    plus concrete traversal-rejection and over-rejection (`"a..b"`) witnesses. -/
theorem valid_segment_value_exact (v : OdinString) (hmax : (v.size : Int) ≤ i64MaxInt) :
    valid_segment_value v = .ok (validSegmentValueSpec v) := by
  unfold valid_segment_value validSegmentValueSpec
  rw [sliceLen_ok v hmax, result_bind_ok]
  have hgt0_iff : (Int64.ofInt (v.size : Int) > (0 : Int64)) ↔ v.size > 0 := by
    rw [int64_gt_iff, int64_toInt_ofInt_nat hmax]
    have h0 : (0 : Int64).toInt = 0 := by decide
    omega
  have hgt0_eq : decide (Int64.ofInt (v.size : Int) > (0 : Int64)) = decide (v.size > 0) := by
    by_cases h : v.size > 0
    · rw [decide_eq_true (hgt0_iff.mpr h), decide_eq_true h]
    · rw [decide_eq_false (fun hc => h (hgt0_iff.mp hc)), decide_eq_false h]
  have hdot1 : (#[(46 : U8)] : OdinString) = sDotSingle := rfl
  have hdot2 : (#[(46 : U8), (46 : U8)] : OdinString) = sDotDot := rfl
  rw [hgt0_eq, hdot1]
  cases h0 : (decide (v.size > 0) && (v != sDotSingle))
  · simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and]
    have hlt_byte : ∀ (c : U8),
        odinStringIndexByte v c >>= (fun x => pure (decide (x < (0 : Int64)))) =
        .ok (firstByteIndex v c).isNone := by
      intro c
      rw [odinStringIndexByte_eq v c hmax, result_bind_ok, result_pure_eq]
      cases hfb : firstByteIndex v c with
      | none => decide
      | some k =>
        have hk_lt : k < v.size := firstByteIndexAux_lt v c 0 k hfb
        have hk_toInt : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat (by omega)
        have hnotlt : decide (Int64.ofNat k < (0 : Int64)) = false := by
          apply decide_eq_false
          rw [int64_lt_iff, hk_toInt]
          have hz : (0 : Int64).toInt = 0 := by decide
          omega
        simp [hnotlt]
    rw [odinStringIndexByte_eq v (47 : U8) hmax, result_bind_ok, result_pure_eq]
    cases hf1 : firstByteIndex v (47 : U8) with
    | some k1 =>
      have hk1_lt : k1 < v.size := firstByteIndexAux_lt v (47 : U8) 0 k1 hf1
      have hnotlt1 : decide (Int64.ofNat k1 < (0 : Int64)) = false := by
        apply decide_eq_false
        rw [int64_lt_iff, int64_toInt_ofNat (by omega)]
        have hz : (0 : Int64).toInt = 0 := by decide
        omega
      simp [hnotlt1]
    | none =>
      have hlt1 : decide ((-1 : Int64) < (0 : Int64)) = true := by decide
      simp only [hlt1, ↓reduceIte, Option.isNone_none, Bool.true_and,
        odinStringIndexByte_eq v (92 : U8) hmax, result_bind_ok, result_pure_eq]
      cases hf2 : firstByteIndex v (92 : U8) with
      | some k2 =>
        have hk2_lt : k2 < v.size := firstByteIndexAux_lt v (92 : U8) 0 k2 hf2
        have hnotlt2 : decide (Int64.ofNat k2 < (0 : Int64)) = false := by
          apply decide_eq_false
          rw [int64_lt_iff, int64_toInt_ofNat (by omega)]
          have hz : (0 : Int64).toInt = 0 := by decide
          omega
        simp [hnotlt2]
      | none =>
        simp only [hlt1, ↓reduceIte, Option.isNone_none, Bool.true_and,
          odinStringIndexByte_eq v (0 : U8) hmax, result_bind_ok, result_pure_eq]
        cases hf3 : firstByteIndex v (0 : U8) with
        | some k3 =>
          have hk3_lt : k3 < v.size := firstByteIndexAux_lt v (0 : U8) 0 k3 hf3
          have hnotlt3 : decide (Int64.ofNat k3 < (0 : Int64)) = false := by
            apply decide_eq_false
            rw [int64_lt_iff, int64_toInt_ofNat (by omega)]
            have hz : (0 : Int64).toInt = 0 := by decide
            omega
          simp [hnotlt3]
        | none =>
          simp only [hlt1, ↓reduceIte, Option.isNone_none, Bool.true_and, hdot2]
          unfold odinStringContains
          rw [odinStringIndex_eq v sDotDot hmax, result_bind_ok, result_pure_eq]
          cases hdd : firstSubIndex v sDotDot with
          | none => decide
          | some k4 =>
            have hk4_le : k4 + 2 ≤ v.size := firstSubIndex_bounds v sDotDot k4 hdd
            have hge0 : decide (Int64.ofNat k4 ≥ (0 : Int64)) = true := by
              apply decide_eq_true
              rw [int64_ge_iff, int64_toInt_ofNat (by omega)]
              have hz : (0 : Int64).toInt = 0 := by decide
              omega
            simp [hge0]

/-- Concrete witnesses for `valid_segment_value`, including path-traversal rejections
    (`""`, `"."`, `".."`, `"a/b"`, `"a\\b"`, `"a\0b"`) and benign `"a..b"` over-rejection. -/
theorem valid_segment_value_witnesses :
    valid_segment_value strSegOk = .ok true ∧
    valid_segment_value #[] = .ok false ∧
    valid_segment_value sDotSingle = .ok false ∧
    valid_segment_value sDotDot = .ok false ∧
    valid_segment_value strSegSlash = .ok false ∧
    valid_segment_value strSegBackslash = .ok false ∧
    valid_segment_value strSegNul = .ok false ∧
    valid_segment_value strSegMidDotDot = .ok false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [valid_segment_value_exact _ (by decide)]; decide +kernel)

/-! ## 5. `check_accept` (`s3/table.odin:121`) -/

private theorem check_accept_step_eq (key content_type eff ext_mime raw : OdinString)
    (hkey_sz : (key.size : Int) ≤ i64MaxInt) (hkey_a : isAsciiStr key)
    (heff_sz : (eff.size : Int) ≤ i64MaxInt) (heff_a : isAsciiStr eff)
    (hext_sz : (ext_mime.size : Int) ≤ i64MaxInt) (hext_a : isAsciiStr ext_mime)
    (hraw_sz : (raw.size : Int) ≤ i64MaxInt) (hraw_a : isAsciiStr raw)
    (idx_i64 : I64) :
    (fun (raw : OdinString) (__idx_16 : I64) (__bst_17 : (OdinString × OdinString)) => do
      let (__bst_17_eff, __bst_17_ext_mime) := __bst_17
      let mut eff : OdinString := __bst_17_eff
      let mut ext_mime : OdinString := __bst_17_ext_mime
      let __init_18 : OdinString := (odinStringTrimSpace (raw))
      let mut r : OdinString := __init_18
      if (r == (#[] : OdinString)) then do
        return LoopStep.cont (eff, ext_mime)
      if ((r == (#[(42 : U8)] : OdinString)) || (r == (#[(42 : U8), (47 : U8), (42 : U8)] : OdinString))) then do
        return LoopStep.ret (true)
      if ((← sliceGet (r) ((0 : I64))) == (46 : U8)) then do
        if (← (if ((← sliceLen (key)) >= (← sliceLen (r))) then (do pure ((← odinStringEqualFold ((← sliceSub (key) (((← sliceLen (key)) - (← sliceLen (r)))) ((← sliceLen (key))))) (r)))) else pure false)) then do
          return LoopStep.ret (true)
      else do
        if (← strings_has_suffix (r) ((#[(47 : U8), (42 : U8)] : OdinString))) then do
          let __init_19 : OdinString := (← sliceSub (r) ((0 : I64)) (((← sliceLen (r)) - (1 : I64))))
          let mut px : OdinString := __init_19
          if (← (if ((← (if ((← sliceLen (eff)) > (← sliceLen (px))) then (do pure ((← odinStringEqualFold ((← sliceSub (eff) ((0 : I64)) ((← sliceLen (px))))) (px)))) else pure false))) then pure true else (do pure (((← (if (← (if (content_type == (#[] : OdinString)) then (do pure (decide (((← sliceLen (ext_mime)) > (← sliceLen (px)))))) else pure false)) then (do pure ((← odinStringEqualFold ((← sliceSub (ext_mime) ((0 : I64)) ((← sliceLen (px))))) (px)))) else pure false))))))) then do
            return LoopStep.ret (true)
        else do
          if (← (if (← odinStringEqualFold (eff) (r)) then pure true else (do pure (((← (if (content_type == (#[] : OdinString)) then (do pure ((← odinStringEqualFold (ext_mime) (r)))) else pure false))))))) then do
            return LoopStep.ret (true)
      return LoopStep.cont (eff, ext_mime)) raw idx_i64 (eff, ext_mime) =
    .ok (if acceptRuleMatches key content_type eff ext_mime raw then
           LoopStep.ret true
         else
           LoopStep.cont (eff, ext_mime)) := by
  dsimp only
  unfold acceptRuleMatches
  have hr_sz : ((odinStringTrimSpace raw).size : Int) ≤ i64MaxInt := by
    have := trimSpace_size_le raw; omega
  have hr_a : isAsciiStr (odinStringTrimSpace raw) := isAscii_trimSpace hraw_a
  generalize hr : odinStringTrimSpace raw = r at hr_sz hr_a ⊢
  clear hr
  have hst : (#[(42 : U8)] : OdinString) = sStar := rfl
  have hss1 : (#[(42 : U8), (47 : U8), (42 : U8)] : OdinString) = sStarSlash := rfl
  have hss2 : (#[(47 : U8), (42 : U8)] : OdinString) = sSlashStar := rfl
  rw [hst, hss1, hss2]
  by_cases hremp : r = #[]
  · have hb : (r == #[]) = true := beq_iff_eq.mpr hremp
    simp [hb]
  · have hb : (r == #[]) = false := beq_false_of_ne hremp
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hwild : ((r == sStar) || (r == sStarSlash)) = true
    · simp [hwild]
    · have hwildF : ((r == sStar) || (r == sStarSlash)) = false := by
        cases h : ((r == sStar) || (r == sStarSlash))
        · rfl
        · exact absurd h hwild
      simp only [hwildF, Bool.false_eq_true, ↓reduceIte]
      have hr_pos : 0 < r.size := by
        cases hsz0 : r.size
        · exfalso; exact hremp (Array.eq_empty_of_size_eq_zero hsz0)
        · omega
      simp only [hr_pos, ↓reduceDIte]
      have hget0 : sliceGet r (0 : I64) = .ok (r[0]'hr_pos) := by
        unfold sliceGet
        have h0 : (0 : I64).toInt = 0 := by decide
        simp [h0, hr_pos]
      rw [hget0, result_bind_ok]
      cases hdot0 : (r[0]'hr_pos == (46 : U8))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [strings_has_suffix_exact r sSlashStar hr_sz (by decide), result_bind_ok]
        cases hss : hasSuffixSpec r sSlashStar
        · simp only [Bool.false_eq_true, ↓reduceIte,
            odinStringEqualFold_ascii heff_a hr_a, result_bind_ok]
          cases heq1 : asciiEqualFold eff r
          · simp only [Bool.false_eq_true, Bool.false_or, ↓reduceIte]
            cases hct : (content_type == #[])
            · simp [hct]
            · simp only [↓reduceIte, Bool.true_and, odinStringEqualFold_ascii hext_a hr_a,
                result_bind_ok, result_pure_eq]
              cases asciiEqualFold ext_mime r <;> rfl
          · simp
        · simp only [↓reduceIte, sliceLen_ok r hr_sz, result_bind_ok]
          have hsub_px := sliceSub_ok_toInt r (0 : I64) (Int64.ofInt (r.size : Int) - (1 : I64))
            0 (r.size - 1) (by decide) (int64_sub_nat (a := r.size) (b := 1) (by omega) hr_sz)
            (Nat.zero_le _) (Nat.sub_le _ _)
          rw [hsub_px, result_bind_ok]
          have hpx_sz : ((r.extract 0 (r.size - 1)).size : Int) ≤ i64MaxInt := by
            simp only [Array.size_extract]; omega
          have hpx_a : isAsciiStr (r.extract 0 (r.size - 1)) := isAscii_extract hr_a 0 (r.size - 1)
          generalize hpx : r.extract 0 (r.size - 1) = px at hpx_sz hpx_a ⊢
          clear hpx
          simp only [sliceLen_ok eff heff_sz, sliceLen_ok px hpx_sz, result_bind_ok]
          have hgt_eff : (Int64.ofInt (eff.size : Int) > Int64.ofInt (px.size : Int)) ↔ eff.size > px.size := by
            rw [int64_gt_iff, int64_toInt_ofInt_nat heff_sz, int64_toInt_ofInt_nat hpx_sz]; omega
          have hbranch1 :
              (if (Int64.ofInt (eff.size : Int) > Int64.ofInt (px.size : Int)) then
                (do pure (← odinStringEqualFold (← sliceSub eff (0 : I64) (Int64.ofInt (px.size : Int))) px))
              else pure false) =
              .ok (decide (eff.size > px.size) && asciiEqualFold (eff.extract 0 px.size) px) := by
            by_cases h1 : eff.size > px.size
            · have h1i : Int64.ofInt (eff.size : Int) > Int64.ofInt (px.size : Int) := hgt_eff.mpr h1
              have hsub1 := sliceSub_ok_toInt eff (0 : I64) (Int64.ofInt (px.size : Int))
                0 px.size (by decide) (int64_toInt_ofInt_nat hpx_sz) (Nat.zero_le _) (Nat.le_of_lt h1)
              simp only [h1i, h1, decide_true, Bool.true_and, ↓reduceIte, hsub1, result_bind_ok,
                odinStringEqualFold_ascii (isAscii_extract heff_a 0 px.size) hpx_a, result_pure_eq]
            · have h1i : ¬ (Int64.ofInt (eff.size : Int) > Int64.ofInt (px.size : Int)) := fun hc => h1 (hgt_eff.mp hc)
              simp [h1i, h1]
          rw [hbranch1, result_bind_ok]
          cases hb1 : (decide (eff.size > px.size) && asciiEqualFold (eff.extract 0 px.size) px)
          · simp only [Bool.false_eq_true, Bool.false_or, ↓reduceIte]
            cases hct : (content_type == #[])
            · simp [hct]
            · simp only [↓reduceIte, Bool.true_and, sliceLen_ok ext_mime hext_sz,
                sliceLen_ok px hpx_sz, result_bind_ok, result_pure_eq]
              have hgt_ext : (Int64.ofInt (ext_mime.size : Int) > Int64.ofInt (px.size : Int)) ↔ ext_mime.size > px.size := by
                rw [int64_gt_iff, int64_toInt_ofInt_nat hext_sz, int64_toInt_ofInt_nat hpx_sz]; omega
              by_cases h2 : ext_mime.size > px.size
              · have h2i : decide (Int64.ofInt (ext_mime.size : Int) > Int64.ofInt (px.size : Int)) = true :=
                  decide_eq_true (hgt_ext.mpr h2)
                have hsub2 := sliceSub_ok_toInt ext_mime (0 : I64) (Int64.ofInt (px.size : Int))
                  0 px.size (by decide) (int64_toInt_ofInt_nat hpx_sz) (Nat.zero_le _) (Nat.le_of_lt h2)
                simp only [h2i, h2, decide_true, Bool.true_and, ↓reduceIte, hsub2, result_bind_ok,
                  odinStringEqualFold_ascii (isAscii_extract hext_a 0 px.size) hpx_a, result_pure_eq]
                cases asciiEqualFold (ext_mime.extract 0 px.size) px <;> rfl
              · have h2i : decide (Int64.ofInt (ext_mime.size : Int) > Int64.ofInt (px.size : Int)) = false :=
                  decide_eq_false (fun hc => h2 (hgt_ext.mp hc))
                simp [h2i, h2]
          · simp
      · simp only [↓reduceIte, sliceLen_ok key hkey_sz, sliceLen_ok r hr_sz, result_bind_ok]
        have hge_iff : (Int64.ofInt (key.size : Int) ≥ Int64.ofInt (r.size : Int)) ↔ r.size ≤ key.size := by
          rw [int64_ge_iff, int64_toInt_ofInt_nat hkey_sz, int64_toInt_ofInt_nat hr_sz]; omega
        by_cases hle : r.size ≤ key.size
        · have hge : Int64.ofInt (key.size : Int) ≥ Int64.ofInt (r.size : Int) := hge_iff.mpr hle
          have hge_nat : key.size ≥ r.size := hle
          have hsub_k := sliceSub_ok_toInt key
            (Int64.ofInt (key.size : Int) - Int64.ofInt (r.size : Int))
            (Int64.ofInt (key.size : Int))
            (key.size - r.size) key.size
            (int64_sub_nat hle hkey_sz) (int64_toInt_ofInt_nat hkey_sz)
            (Nat.sub_le _ _) (Nat.le_refl _)
          simp only [hge, hge_nat, ↓reduceIte, hsub_k, result_bind_ok,
            odinStringEqualFold_ascii (isAscii_extract hkey_a (key.size - r.size) key.size) hr_a,
            result_pure_eq]
          cases asciiEqualFold (key.extract (key.size - r.size) key.size) r <;> rfl
        · have hnge : ¬ (Int64.ofInt (key.size : Int) ≥ Int64.ofInt (r.size : Int)) := fun hc => hle (hge_iff.mp hc)
          have hnge_nat : ¬ (key.size ≥ r.size) := hle
          simp [hnge, hnge_nat]

private theorem sliceLoopAux_any_match {α σ : Type}
    (xs : Array α) (st : σ) (pred : α → Bool)
    (step : α → I64 → σ → Result (LoopStep σ Bool))
    (hstep : ∀ j (hj : j < xs.size),
      step (xs[j]'hj) (Int64.ofInt ↑j) st =
        .ok (if pred (xs[j]'hj) then LoopStep.ret true else LoopStep.cont st))
    (idx : Nat) :
    sliceLoopAux xs idx st step =
      if (xs.toList.drop idx).any pred then .ok (.ret true) else .ok (.done st) := by
  unfold sliceLoopAux
  by_cases hlt : idx < xs.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : xs.toList.drop idx = xs[idx]'hlt :: xs.toList.drop (idx + 1) := by
      have hi' : idx < xs.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hi']; rfl
    rw [hdrop, List.any_cons, hstep idx hlt, result_bind_ok]
    cases pred (xs[idx]'hlt)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact sliceLoopAux_any_match xs st pred step hstep (idx + 1)
    · simp only [↓reduceIte, Bool.true_or]
  · simp only [hlt, ↓reduceDIte]
    have hdrop : xs.toList.drop idx = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hlt)
    rw [hdrop]; rfl
termination_by xs.size - idx

/-- Exact specification and UB-freedom of `s3/table.odin:check_accept` on all ASCII inputs. -/
theorem check_accept_exact (accept : OdinSlice OdinString) (key content_type : OdinString)
    (hacc_len : (accept.size : Int) ≤ i64MaxInt)
    (hkey_sz : (key.size : Int) ≤ i64MaxInt) (hkey_a : isAsciiStr key)
    (hct_sz : (content_type.size : Int) ≤ i64MaxInt) (hct_a : isAsciiStr content_type)
    (hacc_sz : ∀ j (hj : j < accept.size), ((accept[j]'hj).size : Int) ≤ i64MaxInt)
    (hacc_a : ∀ j (hj : j < accept.size), isAsciiStr (accept[j]'hj)) :
    check_accept accept key content_type = .ok (checkAcceptSpec accept key content_type) := by
  unfold check_accept checkAcceptSpec
  rw [sliceLen_ok accept hacc_len, result_bind_ok]
  by_cases h0 : accept.size = 0
  · have hb1 : (Int64.ofInt (accept.size : Int) == (0 : I64)) = true := by rw [h0]; decide
    have hb2 : (accept.size == 0) = true := beq_iff_eq.mpr h0
    simp [hb1, hb2]
  · have hb1 : (Int64.ofInt (accept.size : Int) == (0 : I64)) = false := by
      apply beq_false_of_ne
      intro heq
      have hti := congrArg Int64.toInt heq
      rw [int64_toInt_ofInt_nat hacc_len] at hti
      have hz : (0 : I64).toInt = 0 := by decide
      omega
    have hb2 : (accept.size == 0) = false := beq_false_of_ne h0
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    have hkey_ext : hasAsciiExt key := by
      unfold hasAsciiExt
      cases lastByteIndex key (46 : U8) with
      | none => trivial
      | some d =>
        cases lastByteIndex key (47 : U8) with
        | none => exact isAscii_extract hkey_a d key.size
        | some sl => intro _; exact isAscii_extract hkey_a d key.size
    rw [infer_content_type_exact key hkey_sz hkey_ext, result_bind_ok]
    have heff0_sz : ((odinStringTrimSpace content_type).size : Int) ≤ i64MaxInt := by
      have := trimSpace_size_le content_type; omega
    have heff0_a : isAsciiStr (odinStringTrimSpace content_type) := isAscii_trimSpace hct_a
    generalize heff0_gen : odinStringTrimSpace content_type = eff0 at heff0_sz heff0_a ⊢
    clear heff0_gen
    rw [odinStringIndexByte_eq eff0 (59 : U8) heff0_sz, result_bind_ok]
    have hloop_tail : ∀ (eff1 : OdinString),
        (eff1.size : Int) ≤ i64MaxInt → isAsciiStr eff1 →
        (do
          let mut eff := eff1
          if (eff == (#[] : OdinString)) then do
            let __asgn_14 : OdinString := inferContentTypeSpec key
            eff := __asgn_14
          match ← sliceLoop accept (eff, inferContentTypeSpec key)
            (fun (raw : OdinString) (__idx_16 : I64) (__bst_17 : (OdinString × OdinString)) => do
              let (__bst_17_eff, __bst_17_ext_mime) := __bst_17
              let mut eff : OdinString := __bst_17_eff
              let mut ext_mime : OdinString := __bst_17_ext_mime
              let __init_18 : OdinString := (odinStringTrimSpace (raw))
              let mut r : OdinString := __init_18
              if (r == (#[] : OdinString)) then do return LoopStep.cont (eff, ext_mime)
              if ((r == (#[(42 : U8)] : OdinString)) || (r == (#[(42 : U8), (47 : U8), (42 : U8)] : OdinString))) then do return LoopStep.ret (true)
              if ((← sliceGet (r) ((0 : I64))) == (46 : U8)) then do
                if (← (if ((← sliceLen (key)) >= (← sliceLen (r))) then (do pure ((← odinStringEqualFold ((← sliceSub (key) (((← sliceLen (key)) - (← sliceLen (r)))) ((← sliceLen (key))))) (r)))) else pure false)) then do return LoopStep.ret (true)
              else do
                if (← strings_has_suffix (r) ((#[(47 : U8), (42 : U8)] : OdinString))) then do
                  let __init_19 : OdinString := (← sliceSub (r) ((0 : I64)) (((← sliceLen (r)) - (1 : I64))))
                  let mut px : OdinString := __init_19
                  if (← (if ((← (if ((← sliceLen (eff)) > (← sliceLen (px))) then (do pure ((← odinStringEqualFold ((← sliceSub (eff) ((0 : I64)) ((← sliceLen (px))))) (px)))) else pure false))) then pure true else (do pure (((← (if (← (if (content_type == (#[] : OdinString)) then (do pure (decide (((← sliceLen (ext_mime)) > (← sliceLen (px)))))) else pure false)) then (do pure ((← odinStringEqualFold ((← sliceSub (ext_mime) ((0 : I64)) ((← sliceLen (px))))) (px)))) else pure false))))))) then do return LoopStep.ret (true)
                else do
                  if (← (if (← odinStringEqualFold (eff) (r)) then pure true else (do pure (((← (if (content_type == (#[] : OdinString)) then (do pure ((← odinStringEqualFold (ext_mime) (r)))) else pure false))))))) then do return LoopStep.ret (true)
              return LoopStep.cont (eff, ext_mime)) with
          | .ret __lret_20 => return __lret_20
          | .done __ldone_21 => do
            let (__ldone_21_eff, __ldone_21_ext_mime) := __ldone_21
            eff := __ldone_21_eff
          return false) =
        .ok (accept.toList.any (fun raw => acceptRuleMatches key content_type (if eff1 == #[] then inferContentTypeSpec key else eff1) (inferContentTypeSpec key) raw)) := by
      intro eff1 heff1_sz heff1_a
      have hgt : ¬ ((accept.size : Int) > i64MaxInt) := by omega
      cases heq1 : (eff1 == #[])
      · simp only [heq1, Bool.false_eq_true, ↓reduceIte]
        unfold sliceLoop
        simp only [hgt, ↓reduceIte]
        rw [sliceLoopAux_any_match accept (eff1, inferContentTypeSpec key)
          (fun raw => acceptRuleMatches key content_type eff1 (inferContentTypeSpec key) raw)
          _ (fun j hj => check_accept_step_eq key content_type eff1 (inferContentTypeSpec key) (accept[j]'hj)
              hkey_sz hkey_a heff1_sz heff1_a
              (inferContentTypeSpec_size_le key) (inferContentTypeSpec_ascii key)
              (hacc_sz j hj) (hacc_a j hj) (Int64.ofInt ↑j)) 0]
        simp only [List.drop_zero]
        cases accept.toList.any (fun raw => acceptRuleMatches key content_type eff1 (inferContentTypeSpec key) raw) <;> rfl
      · simp only [heq1, ↓reduceIte]
        unfold sliceLoop
        simp only [hgt, ↓reduceIte]
        rw [sliceLoopAux_any_match accept (inferContentTypeSpec key, inferContentTypeSpec key)
          (fun raw => acceptRuleMatches key content_type (inferContentTypeSpec key) (inferContentTypeSpec key) raw)
          _ (fun j hj => check_accept_step_eq key content_type (inferContentTypeSpec key) (inferContentTypeSpec key) (accept[j]'hj)
              hkey_sz hkey_a
              (inferContentTypeSpec_size_le key) (inferContentTypeSpec_ascii key)
              (inferContentTypeSpec_size_le key) (inferContentTypeSpec_ascii key)
              (hacc_sz j hj) (hacc_a j hj) (Int64.ofInt ↑j)) 0]
        simp only [List.drop_zero]
        cases accept.toList.any (fun raw => acceptRuleMatches key content_type (inferContentTypeSpec key) (inferContentTypeSpec key) raw) <;> rfl
    cases hfb : firstByteIndex eff0 (59 : U8) with
    | none =>
      have hneg : ¬ ((-1 : Int64) ≥ (0 : Int64)) := by decide
      simp only [hneg, ↓reduceIte]
      exact hloop_tail eff0 heff0_sz heff0_a
    | some semi =>
      have hlt : semi < eff0.size := firstByteIndexAux_lt eff0 (59 : U8) 0 semi hfb
      have htoInt : (Int64.ofNat semi).toInt = (semi : Int) := int64_toInt_ofNat (by omega)
      have hge : Int64.ofNat semi ≥ (0 : Int64) := by
        rw [int64_ge_iff, htoInt]
        have hz : (0 : Int64).toInt = 0 := by decide
        omega
      have hsub := sliceSub_ok_toInt eff0 (0 : I64) (Int64.ofNat semi) 0 semi
        (by decide) htoInt (Nat.zero_le _) (Nat.le_of_lt hlt)
      simp only [hge, ↓reduceIte, hsub, result_bind_ok]
      have heff1_sz : ((odinStringTrimSpace (eff0.extract 0 semi)).size : Int) ≤ i64MaxInt := by
        have h1 := trimSpace_size_le (eff0.extract 0 semi)
        simp only [Array.size_extract] at h1; omega
      have heff1_a : isAsciiStr (odinStringTrimSpace (eff0.extract 0 semi)) :=
        isAscii_trimSpace (isAscii_extract heff0_a 0 semi)
      exact hloop_tail (odinStringTrimSpace (eff0.extract 0 semi)) heff1_sz heff1_a

/-- Unconditional empty-accept theorem + wildcard/parameter/edge-case witnesses for `check_accept`:
    1. Empty `accept = #[]` unconditionally accepts ANY `(key, content_type)` (even non-ASCII!).
    2. Wildcard `"*"` and `"*/*"` accept, extension `".csv"` matches `"d/2.CSV"` case-insensitively,
       and `"image/*"` matches both `"p.png"` (inferred) and `"image/png; c=1"` (param-stripped).
    3. Edge case: whitespace-only `accept = #["   "]` rejects everything (`false`), unlike `accept = #[]` (`true`).
    4. Edge case: `content_type = "; c=1"` strips to empty media type and falls back to `infer_content_type(key)`.
    5. Edge case: extension rule `".png"` accepts bare dotfile `".png"`. -/
theorem check_accept_laws_and_edge_cases :
    (∀ key ct : OdinString, check_accept #[] key ct = .ok true) ∧
    check_accept #[sStar] strBinFile #[] = .ok true ∧
    check_accept #[sStarSlash] strBinFile #[] = .ok true ∧
    check_accept #[extCsv] strDataUpperCsv #[] = .ok true ∧
    check_accept #[strImageWild] strPhotoPng #[] = .ok true ∧
    check_accept #[strImageWild] strBinFile strPngWithParam = .ok true ∧
    check_accept #[strSpaces] strPhotoPng #[] = .ok false ∧
    check_accept #[strImageWild] strPhotoPng strEmptyParamCt = .ok true ∧
    check_accept #[extPng] extPng #[] = .ok true := by
  have hall : ∀ (a : OdinSlice OdinString),
      a.toList.all (fun s => s.toList.all (fun b => decide (b < (128 : U8)))) = true →
      ∀ j (hj : j < a.size), isAsciiStr (a[j]'hj) := by
    intro a h j hj
    have hmem : a[j]'hj ∈ a.toList := List.mem_iff_getElem.mpr ⟨j, by simpa using hj, rfl⟩
    exact isAscii_const (List.all_eq_true.mp h _ hmem)
  have hsz : ∀ (a : OdinSlice OdinString),
      a.toList.all (fun s => decide ((s.size : Int) ≤ i64MaxInt)) = true →
      ∀ j (hj : j < a.size), ((a[j]'hj).size : Int) ≤ i64MaxInt := by
    intro a h j hj
    have hmem : a[j]'hj ∈ a.toList := List.mem_iff_getElem.mpr ⟨j, by simpa using hj, rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp h _ hmem)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro key ct
    unfold check_accept
    have hlen0 : sliceLen (#[] : OdinSlice OdinString) = .ok (0 : I64) := by
      unfold sliceLen; decide
    rw [hlen0, result_bind_ok]
    have h00 : ((0 : I64) == (0 : I64)) = true := by decide
    simp only [h00, ↓reduceIte, result_pure_eq]
  all_goals
    rw [check_accept_exact _ _ _ (by decide) (by decide) (isAscii_const (by decide))
          (by decide) (isAscii_const (by decide)) (hsz _ (by decide)) (hall _ (by decide))]
    decide +kernel

end TinyQueryVerified.Stage22S3TableProof
