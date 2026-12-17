import LeadinTrusted.Semantics
import TinyQueryVerified.Stage23ParseSelectCaptured
import TinyQueryVerified.Stage23ParseSelectSpec

open LeadinTrusted
open TinyQueryVerified.Stage23ParseSelectCaptured
open TinyQueryVerified.Stage23ParseSelectSpec

namespace TinyQueryVerified.Stage23ParseSelectProof

/-! ## Shared `Int64`, Slice, and ASCII Helpers -/

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at hmax
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) :=
  Int64.toBitVec_inj.mp (by simp [Int64.toBitVec_ofInt, BitVec.ofInt_natCast])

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
    sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]

private theorem sliceSub_ok_toInt {α : Type} (s : Array α) (lo hi : Int64)
    (loN hiN : Nat)
    (hlo : lo.toInt = (loN : Int)) (hhi : hi.toInt = (hiN : Int))
    (hle : loN ≤ hiN) (hsz : hiN ≤ s.size) :
    sliceSub s lo hi = Result.ok (s.extract loN hiN) := by
  unfold sliceSub
  rw [hlo, hhi]
  have h1 : ¬ ((loN : Int) < 0) := by omega
  have h2 : ¬ ((loN : Int) > (hiN : Int)) := by omega
  have h3 : ¬ (hiN > s.size) := by omega
  simp only [h1, h2, Int.toNat_natCast, h3, ↓reduceIte]

private theorem sliceGet_of_nat {α : Type} {s : Array α} {idx : Nat}
    (hlt : idx < s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt (idx : Int)) = Result.ok (s[idx]'hlt) := by
  unfold sliceGet
  have hti : (Int64.ofInt (idx : Int)).toInt = (idx : Int) := int64_toInt_ofInt_nat (by omega)
  have hnn : ¬((Int64.ofInt (idx : Int)).toInt < 0) := by omega
  have hnat : (Int64.ofInt (idx : Int)).toInt.toNat = idx := by omega
  simp only [hnn, ↓reduceDIte, hnat, hlt]

private theorem int64_ge_iff (a b : Int64) : (a ≥ b) ↔ b.toInt ≤ a.toInt :=
  Int64.le_iff_toInt_le

private theorem int64_gt_iff (a b : Int64) : (a > b) ↔ b.toInt < a.toInt :=
  Int64.lt_iff_toInt_lt

private theorem int64_le_iff (a b : Int64) : (a ≤ b) ↔ a.toInt ≤ b.toInt :=
  Int64.le_iff_toInt_le

private theorem isAscii_extract {s : OdinString} (h : isAsciiStr s) (lo hi : Nat) :
    isAsciiStr (s.extract lo hi) := by
  intro j hj
  rw [Array.getElem_extract]
  exact h (lo + j) (by simp only [Array.size_extract] at hj; omega)

private theorem isAscii_of_toList_all (s : OdinString)
    (h : s.toList.all (fun b => b < (128 : U8)) = true) :
    isAsciiStr s := by
  intro j hj
  exact of_decide_eq_true ((List.all_eq_true.mp h) (s[j]'hj) (Array.getElem_mem_toList hj))

private theorem any_ge128_false_of_ascii {s : OdinString} (h : isAsciiStr s) :
    s.any (fun b => b >= (128 : U8)) = false := by
  rw [← Array.any_toList]
  cases ha : s.toList.any (fun b => b >= (128 : U8))
  · rfl
  · rw [List.any_eq_true] at ha
    obtain ⟨b, hmem, hge⟩ := ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have hj' : j < s.size := by simpa [Array.length_toList] using hj
    have hlt : (s[j]'hj').toNat < 128 := UInt8.lt_iff_toNat_lt.mp (h j hj')
    have hge' : 128 ≤ (s[j]'hj').toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hge)
    omega

private theorem odinStringEqualFold_ascii {u v : OdinString}
    (hu : isAsciiStr u) (hv : isAsciiStr v) :
    odinStringEqualFold u v = Result.ok (asciiEqualFold u v) := by
  unfold odinStringEqualFold asciiEqualFold
  rw [any_ge128_false_of_ascii hu, any_ge128_false_of_ascii hv]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hsz : u.size = v.size
  · have h1 : (u.size != v.size) = false := by simp [bne, hsz]
    have h2 : (u.size == v.size) = true := beq_iff_eq.mpr hsz
    simp [h1, h2]
  · have h1 : (u.size != v.size) = true := by simp [bne, beq_false_of_ne hsz]
    have h2 : (u.size == v.size) = false := beq_false_of_ne hsz
    simp [h1, h2]

private theorem asciiToUpperStr_eq_map (s : OdinString) :
    s.map odinAsciiToUpper = asciiToUpperStr s := by
  apply Array.toList_inj.mp
  simp [asciiToUpperStr]

private theorem odinStringToUpper_ascii {s : OdinString} (hs : isAsciiStr s) :
    odinStringToUpper s = Result.ok (asciiToUpperStr s) := by
  unfold odinStringToUpper
  rw [any_ge128_false_of_ascii hs]
  simp only [Bool.false_eq_true, ↓reduceIte, asciiToUpperStr_eq_map]

private theorem asciiToUpper_eq_of_toLower_eq (a b : U8)
    (h : odinAsciiToLower a = odinAsciiToLower b) :
    odinAsciiToUpper a = odinAsciiToUpper b := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hEq : (odinAsciiToLower a).toNat = (odinAsciiToLower b).toNat := congrArg UInt8.toNat h
  apply UInt8.toNat_inj.mp
  unfold odinAsciiToLower at hEq
  unfold odinAsciiToUpper
  by_cases haU : 65 ≤ a.toNat ∧ a.toNat ≤ 90
  · have haU' : (a >= (65 : U8) && a <= (90 : U8)) = true := by
      simp [UInt8.le_iff_toNat_le, haU.1, haU.2]
    have haL' : (a >= (97 : U8) && a <= (122 : U8)) = false := by
      simp [UInt8.le_iff_toNat_le]; omega
    simp only [haU', ↓reduceIte] at hEq
    simp only [haL', Bool.false_eq_true, ↓reduceIte]
    have haAdd : (a + (32 : U8)).toNat = a.toNat + 32 := by
      rw [UInt8.toNat_add]; change (a.toNat + 32) % 256 = a.toNat + 32; omega
    rw [haAdd] at hEq
    by_cases hbU : 65 ≤ b.toNat ∧ b.toNat ≤ 90
    · have hbU' : (b >= (65 : U8) && b <= (90 : U8)) = true := by
        simp [UInt8.le_iff_toNat_le, hbU.1, hbU.2]
      have hbL' : (b >= (97 : U8) && b <= (122 : U8)) = false := by
        simp [UInt8.le_iff_toNat_le]; omega
      simp only [hbU', ↓reduceIte] at hEq
      simp only [hbL', Bool.false_eq_true, ↓reduceIte]
      have hbAdd : (b + (32 : U8)).toNat = b.toNat + 32 := by
        rw [UInt8.toNat_add]; change (b.toNat + 32) % 256 = b.toNat + 32; omega
      rw [hbAdd] at hEq; omega
    · have hbU' : (b >= (65 : U8) && b <= (90 : U8)) = false := by
        simp [UInt8.le_iff_toNat_le]; omega
      simp only [hbU', Bool.false_eq_true, ↓reduceIte] at hEq
      have hbL' : (b >= (97 : U8) && b <= (122 : U8)) = true := by
        simp [UInt8.le_iff_toNat_le]; omega
      simp only [hbL', ↓reduceIte]
      have hbSub : (b - (32 : U8)).toNat = b.toNat - 32 := by
        rw [UInt8.toNat_sub_of_le b (32 : U8) (UInt8.le_iff_toNat_le.mpr (by change 32 ≤ b.toNat; omega))]; rfl
      rw [hbSub]; omega
  · have haU' : (a >= (65 : U8) && a <= (90 : U8)) = false := by
      simp [UInt8.le_iff_toNat_le]; omega
    simp only [haU', Bool.false_eq_true, ↓reduceIte] at hEq
    by_cases haL : 97 ≤ a.toNat ∧ a.toNat ≤ 122
    · have haL' : (a >= (97 : U8) && a <= (122 : U8)) = true := by
        simp [UInt8.le_iff_toNat_le, haL.1, haL.2]
      simp only [haL', ↓reduceIte]
      have haSub : (a - (32 : U8)).toNat = a.toNat - 32 := by
        rw [UInt8.toNat_sub_of_le a (32 : U8) (UInt8.le_iff_toNat_le.mpr (by change 32 ≤ a.toNat; omega))]; rfl
      rw [haSub]
      by_cases hbU : 65 ≤ b.toNat ∧ b.toNat ≤ 90
      · have hbU' : (b >= (65 : U8) && b <= (90 : U8)) = true := by
          simp [UInt8.le_iff_toNat_le, hbU.1, hbU.2]
        have hbL' : (b >= (97 : U8) && b <= (122 : U8)) = false := by
          simp [UInt8.le_iff_toNat_le]; omega
        simp only [hbU', ↓reduceIte] at hEq
        simp only [hbL', Bool.false_eq_true, ↓reduceIte]
        have hbAdd : (b + (32 : U8)).toNat = b.toNat + 32 := by
          rw [UInt8.toNat_add]; change (b.toNat + 32) % 256 = b.toNat + 32; omega
        rw [hbAdd] at hEq; omega
      · have hbU' : (b >= (65 : U8) && b <= (90 : U8)) = false := by
          simp [UInt8.le_iff_toNat_le]; omega
        simp only [hbU', Bool.false_eq_true, ↓reduceIte] at hEq
        have hbL' : (b >= (97 : U8) && b <= (122 : U8)) = true := by
          simp [UInt8.le_iff_toNat_le]; omega
        simp only [hbL', ↓reduceIte]
        have hbSub : (b - (32 : U8)).toNat = b.toNat - 32 := by
          rw [UInt8.toNat_sub_of_le b (32 : U8) (UInt8.le_iff_toNat_le.mpr (by change 32 ≤ b.toNat; omega))]; rfl
        rw [hbSub]; omega
    · have haL' : (a >= (97 : U8) && a <= (122 : U8)) = false := by
        simp [UInt8.le_iff_toNat_le]; omega
      simp only [haL', Bool.false_eq_true, ↓reduceIte]
      by_cases hbU : 65 ≤ b.toNat ∧ b.toNat ≤ 90
      · have hbU' : (b >= (65 : U8) && b <= (90 : U8)) = true := by
          simp [UInt8.le_iff_toNat_le, hbU.1, hbU.2]
        simp only [hbU', ↓reduceIte] at hEq
        have hbAdd : (b + (32 : U8)).toNat = b.toNat + 32 := by
          rw [UInt8.toNat_add]; change (b.toNat + 32) % 256 = b.toNat + 32; omega
        rw [hbAdd] at hEq; omega
      · have hbU' : (b >= (65 : U8) && b <= (90 : U8)) = false := by
          simp [UInt8.le_iff_toNat_le]; omega
        simp only [hbU', Bool.false_eq_true, ↓reduceIte] at hEq
        have hbL' : (b >= (97 : U8) && b <= (122 : U8)) = false := by
          simp [UInt8.le_iff_toNat_le]; omega
        simp only [hbL', Bool.false_eq_true, ↓reduceIte]
        omega

private theorem asciiEqualFoldAux_getElem (u v : OdinString) (i rem : Nat)
    (h : odinAsciiEqualFoldAux u v i rem = true) :
    ∀ k, i ≤ k → k < i + rem → ∃ (hu : k < u.size) (hv : k < v.size),
      odinAsciiToLower (u[k]'hu) = odinAsciiToLower (v[k]'hv) := by
  induction rem generalizing i with
  | zero => intro k h1 h2; omega
  | succ r ih =>
    unfold odinAsciiEqualFoldAux at h
    split at h
    · rename_i hlt
      split at h
      · rename_i heq
        intro k hk1 hk2
        by_cases hki : k = i
        · subst hki
          exact ⟨hlt.1, hlt.2, beq_iff_eq.mp heq⟩
        · exact ih (i + 1) h k (by omega) (by omega)
      · cases h
    · cases h

private theorem asciiToUpperStr_eq_of_equalFold (u v : OdinString)
    (h : asciiEqualFold u v = true) :
    asciiToUpperStr u = asciiToUpperStr v := by
  unfold asciiEqualFold at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← asciiToUpperStr_eq_map, ← asciiToUpperStr_eq_map]
  apply Array.ext
  · simp [h.1]
  · intro k hk1 hk2
    simp only [Array.getElem_map]
    have hku : k < u.size := by simpa using hk1
    obtain ⟨hu, hv, hlow⟩ := asciiEqualFoldAux_getElem u v 0 u.size h.2 k (Nat.zero_le k) (by omega)
    exact asciiToUpper_eq_of_toLower_eq (u[k]'hu) (v[k]'hv) hlow

private theorem extractBytes_eq_extract (s : OdinString) (lo hi : Nat) :
    extractBytes s lo hi = s.extract lo hi := by
  apply Array.toList_inj.mp
  simp [extractBytes, Array.toList_extract, List.extract_eq_take_drop]

private theorem extract_append_split (s : OdinString) (k : Nat) :
    s.extract 0 k ++ s.extract k s.size = s := by
  apply Array.toList_inj.mp
  simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop,
    List.drop_zero, Nat.sub_zero]
  have hlen : s.toList.length = s.size := Array.length_toList
  have htake : (s.toList.drop k).take (s.size - k) = s.toList.drop k := by
    apply List.take_of_length_le
    simp [hlen]
  rw [htake, List.take_append_drop]

private theorem extract_extract_zero (s : OdinString) (a b : Nat) (hab : a ≤ b) :
    (s.extract 0 b).extract 0 a = s.extract 0 a := by
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero,
    List.take_take]
  rw [Nat.min_eq_left hab]

private theorem int64_add_nat {a b : Nat} (hmax : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) + Int64.ofInt (b : Int)) = Int64.ofInt ((a + b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_add, int64_toInt_ofInt_nat (by omega), int64_toInt_ofInt_nat (by omega),
      int64_toInt_ofInt_nat hmax]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem int64_sub_nat_eq {a b : Nat} (hle : b ≤ a) (hmax : (a : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) - Int64.ofInt (b : Int)) = Int64.ofInt ((a - b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  rw [int64_sub_nat hle hmax, int64_toInt_ofInt_nat (by omega)]

private theorem isAscii_trimSpace {s : OdinString} (h : isAsciiStr s) :
    isAsciiStr (odinStringTrimSpace s) := by
  unfold odinStringTrimSpace
  exact isAscii_extract h _ _

private theorem isAscii_trimRightSpace {s : OdinString} (h : isAsciiStr s) :
    isAsciiStr (odinStringTrimRightSpace s) := by
  unfold odinStringTrimRightSpace
  exact isAscii_extract h _ _

private theorem trimSpace_size_le (s : OdinString) :
    (odinStringTrimSpace s).size ≤ s.size := by
  unfold odinStringTrimSpace
  rw [Array.size_extract]; omega

private theorem trimRightSpace_prefix (s : OdinString) :
    (odinStringTrimRightSpace s).size ≤ s.size ∧
    odinStringTrimRightSpace s = s.extract 0 (odinStringTrimRightSpace s).size := by
  unfold odinStringTrimRightSpace
  dsimp only
  have hsz : (s.extract 0 (odinTrimRightSpaceAux s 0 s.size s.size)).size =
      min (odinTrimRightSpaceAux s 0 s.size s.size) s.size := by
    simp [Array.size_extract]
  refine ⟨by rw [hsz]; omega, ?_⟩
  rw [hsz]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  have hlen : s.toList.length = s.size := Array.length_toList
  by_cases hle : odinTrimRightSpaceAux s 0 s.size s.size ≤ s.size
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-! ## `split_order_parts` and `split_order_suffix` Helpers -/

private theorem trim_ci_exact (body tail : OdinString)
    (hbody : isAsciiStr body) (htail : isAsciiStr tail)
    (hszB : (body.size : Int) ≤ i64MaxInt) (hszT : (tail.size : Int) ≤ i64MaxInt) :
    split_order_parts__trim_ci body tail = Result.ok (trimCiSpec body tail) := by
  unfold split_order_parts__trim_ci trimCiSpec eq_ci
  rw [sliceLen_ok body hszB, sliceLen_ok tail hszT]
  simp only [result_bind_ok]
  by_cases hgt : body.size > tail.size
  · have hgtI : Int64.ofInt (body.size : Int) > Int64.ofInt (tail.size : Int) := by
      rw [int64_gt_iff, int64_toInt_ofInt_nat hszB, int64_toInt_ofInt_nat hszT]
      omega
    have hsub := int64_sub_nat (by omega : tail.size ≤ body.size) hszB
    have hlo := int64_toInt_ofInt_nat hszB
    have hsub1 := sliceSub_ok_toInt body (Int64.ofInt (body.size : Int) - Int64.ofInt (tail.size : Int))
      (Int64.ofInt (body.size : Int)) (body.size - tail.size) body.size hsub hlo (by omega) (Nat.le_refl _)
    have hfold := odinStringEqualFold_ascii (isAscii_extract hbody (body.size - tail.size) body.size) htail
    simp only [hgt, hgtI, ↓reduceIte, ↓reduceDIte, result_bind_ok,
      hsub1, hfold, result_pure, extractBytes_eq_extract]
    cases hm : asciiEqualFold (body.extract (body.size - tail.size) body.size) tail
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      have h1_i64 : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := rfl
      have hidx_eq : (Int64.ofInt (body.size : Int) - Int64.ofInt (tail.size : Int) - (1 : I64)) =
          Int64.ofInt ((body.size - tail.size - 1 : Nat) : Int) := by
        rw [int64_sub_nat_eq (by omega) hszB, h1_i64, int64_sub_nat_eq (by omega) (by omega)]
      rw [hidx_eq, sliceGet_of_nat (by omega : body.size - tail.size - 1 < body.size) hszB, result_bind_ok]
      change (if isOrderSepByte (body[body.size - tail.size - 1]'(by omega)) = true then _ else _) = _
      cases hsep : isOrderSepByte (body[body.size - tail.size - 1]'(by omega))
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        have hsub2 := sliceSub_ok_toInt body (0 : I64)
          (Int64.ofInt (body.size : Int) - Int64.ofInt (tail.size : Int)) 0 (body.size - tail.size)
          rfl hsub (Nat.zero_le _) (by omega)
        rw [hsub2, result_bind_ok]
        have hhd_sz : (odinStringTrimSpace (odinStringTrimRightSpace (body.extract 0 (body.size - tail.size)))).size ≤ body.size := by
          have h1 := trimSpace_size_le (odinStringTrimRightSpace (body.extract 0 (body.size - tail.size)))
          have h2 := (trimRightSpace_prefix (body.extract 0 (body.size - tail.size))).1
          rw [Array.size_extract] at h2
          omega
        rw [sliceLen_ok _ (by omega), result_bind_ok]
        by_cases hpos : (odinStringTrimSpace (odinStringTrimRightSpace (body.extract 0 (body.size - tail.size)))).size > 0
        · have hposI : Int64.ofInt ((odinStringTrimSpace (odinStringTrimRightSpace (body.extract 0 (body.size - tail.size)))).size : Int) > (0 : I64) := by
            rw [int64_gt_iff, int64_toInt_ofInt_nat (by omega)]
            change (0 : Int) < _; omega
          simp only [hpos, hposI, ↓reduceIte]
        · have hposI : ¬ (Int64.ofInt ((odinStringTrimSpace (odinStringTrimRightSpace (body.extract 0 (body.size - tail.size)))).size : Int) > (0 : I64)) := by
            rw [int64_gt_iff, int64_toInt_ofInt_nat (by omega)]
            change ¬ ((0 : Int) < _); omega
          simp only [hpos, hposI, ↓reduceIte]
  · have hgtI : ¬ (Int64.ofInt (body.size : Int) > Int64.ofInt (tail.size : Int)) := by
      rw [int64_gt_iff, int64_toInt_ofInt_nat hszB, int64_toInt_ofInt_nat hszT]
      omega
    simp only [hgt, hgtI, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, result_pure, result_bind_ok]

private theorem trimCiSpec_prefix (body tail : OdinString) :
    (trimCiSpec body tail).1.size ≤ body.size ∧
    (trimCiSpec body tail).1 = body.extract 0 (trimCiSpec body tail).1.size ∧
    (tail.size > 0 → (trimCiSpec body tail).2 = true → (trimCiSpec body tail).1.size < body.size) := by
  unfold trimCiSpec
  simp only [extractBytes_eq_extract]
  split
  · rename_i hgt
    split
    · split
      · split
        · have ⟨h1, h2⟩ := trimRightSpace_prefix (body.extract 0 (body.size - tail.size))
          have hsz_ex : (body.extract 0 (body.size - tail.size)).size = body.size - tail.size := by
            simp [Array.size_extract, Nat.min_eq_left (Nat.sub_le _ _)]
          have h1' : (odinStringTrimRightSpace (body.extract 0 (body.size - tail.size))).size ≤ body.size - tail.size := by
            omega
          dsimp only
          refine ⟨by omega, ?_, fun ht _ => by omega⟩
          have hex := extract_extract_zero body (odinStringTrimRightSpace (body.extract 0 (body.size - tail.size))).size (body.size - tail.size) (by omega)
          rw [← h2] at hex
          exact hex
        · refine ⟨Nat.le_refl _, by apply Array.toList_inj.mp; simp, fun _ h => by cases h⟩
      · refine ⟨Nat.le_refl _, by apply Array.toList_inj.mp; simp, fun _ h => by cases h⟩
    · refine ⟨Nat.le_refl _, by apply Array.toList_inj.mp; simp, fun _ h => by cases h⟩
  · refine ⟨Nat.le_refl _, by apply Array.toList_inj.mp; simp, fun _ h => by cases h⟩

private theorem trimCiSpec_isAscii {body tail : OdinString} (h : isAsciiStr body) :
    isAsciiStr (trimCiSpec body tail).1 := by
  rw [(trimCiSpec_prefix body tail).2.1]
  exact isAscii_extract h 0 _

private theorem trimCiSpec_size_le (body tail : OdinString) :
    (trimCiSpec body tail).1.size ≤ body.size :=
  (trimCiSpec_prefix body tail).1

private theorem isAscii_sNullsFirst : isAsciiStr sNullsFirst :=
  isAscii_of_toList_all _ (by decide)
private theorem isAscii_sNullsLast : isAsciiStr sNullsLast :=
  isAscii_of_toList_all _ (by decide)
private theorem isAscii_sDesc : isAsciiStr sDesc :=
  isAscii_of_toList_all _ (by decide)
private theorem isAscii_sAsc : isAsciiStr sAsc :=
  isAscii_of_toList_all _ (by decide)
private theorem isAscii_sSpNullsFirst : isAsciiStr sSpNullsFirst :=
  isAscii_of_toList_all _ (by decide)
private theorem isAscii_sSpNullsLast : isAsciiStr sSpNullsLast :=
  isAscii_of_toList_all _ (by decide)
private theorem isAscii_sSpDesc : isAsciiStr sSpDesc :=
  isAscii_of_toList_all _ (by decide)
private theorem isAscii_sSpAsc : isAsciiStr sSpAsc :=
  isAscii_of_toList_all _ (by decide)
private theorem isAscii_sCOUNT : isAsciiStr sCOUNT :=
  isAscii_of_toList_all _ (by decide)
private theorem isAscii_sSUM : isAsciiStr sSUM :=
  isAscii_of_toList_all _ (by decide)
private theorem isAscii_sMIN : isAsciiStr sMIN :=
  isAscii_of_toList_all _ (by decide)
private theorem isAscii_sMAX : isAsciiStr sMAX :=
  isAscii_of_toList_all _ (by decide)
private theorem isAscii_sAVG : isAsciiStr sAVG :=
  isAscii_of_toList_all _ (by decide)

private theorem split_order_parts_eval (s : OdinString)
    (hs : isAsciiStr s) (hsz : (s.size : Int) ≤ i64MaxInt) :
    split_order_parts s = Result.ok (expectedSplitOrderParts s) := by
  unfold split_order_parts expectedSplitOrderParts
  have hs0A : isAsciiStr (odinStringTrimRightSpace s) := isAscii_trimRightSpace hs
  have hs0S : ((odinStringTrimRightSpace s).size : Int) ≤ i64MaxInt := by
    have := (trimRightSpace_prefix s).1; omega
  generalize odinStringTrimRightSpace s = s0 at hs0A hs0S ⊢
  have h1 := trim_ci_exact s0 sNullsFirst hs0A isAscii_sNullsFirst hs0S (by decide)
  have h2 := trim_ci_exact s0 sNullsLast hs0A isAscii_sNullsLast hs0S (by decide)
  dsimp only
  change (do
    let __tup_4 ← split_order_parts__trim_ci s0 sNullsFirst
    let (col, nulls) ←
      if __tup_4.2 then pure (__tup_4.1, sFirst)
      else do
        let __tup_7 ← split_order_parts__trim_ci s0 sNullsLast
        if __tup_7.2 then pure (__tup_7.1, sLast)
        else pure (s0, (#[] : OdinString))
    let __tup_10 ← split_order_parts__trim_ci col sDesc
    if __tup_10.2 then pure (__tup_10.1, sDesc, nulls)
    else do
      let __tup_15 ← split_order_parts__trim_ci col sAsc
      if __tup_15.2 then pure (__tup_15.1, sAsc, nulls)
      else pure (col, (#[] : OdinString), nulls)) = _
  rw [h1, result_bind_ok]
  cases hok1 : (trimCiSpec s0 sNullsFirst).2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h2, result_bind_ok]
    cases hok2 : (trimCiSpec s0 sNullsLast).2
    · simp only [Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
      have h3 := trim_ci_exact s0 sDesc hs0A isAscii_sDesc hs0S (by decide)
      have h4 := trim_ci_exact s0 sAsc hs0A isAscii_sAsc hs0S (by decide)
      rw [h3, result_bind_ok]
      cases hok3 : (trimCiSpec s0 sDesc).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h4, result_bind_ok]
        cases hok4 : (trimCiSpec s0 sAsc).2 <;> simp
      · simp
    · simp only [↓reduceIte, result_pure, result_bind_ok]
      have hc1A := trimCiSpec_isAscii (tail := sNullsLast) hs0A
      have hc1S : ((trimCiSpec s0 sNullsLast).1.size : Int) ≤ i64MaxInt := by
        have := trimCiSpec_size_le s0 sNullsLast; omega
      have h3 := trim_ci_exact (trimCiSpec s0 sNullsLast).1 sDesc hc1A isAscii_sDesc hc1S (by decide)
      have h4 := trim_ci_exact (trimCiSpec s0 sNullsLast).1 sAsc hc1A isAscii_sAsc hc1S (by decide)
      rw [h3, result_bind_ok]
      cases hok3 : (trimCiSpec (trimCiSpec s0 sNullsLast).1 sDesc).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h4, result_bind_ok]
        cases hok4 : (trimCiSpec (trimCiSpec s0 sNullsLast).1 sAsc).2 <;> simp
      · simp
  · simp only [↓reduceIte, result_pure, result_bind_ok]
    have hc1A := trimCiSpec_isAscii (tail := sNullsFirst) hs0A
    have hc1S : ((trimCiSpec s0 sNullsFirst).1.size : Int) ≤ i64MaxInt := by
      have := trimCiSpec_size_le s0 sNullsFirst; omega
    have h3 := trim_ci_exact (trimCiSpec s0 sNullsFirst).1 sDesc hc1A isAscii_sDesc hc1S (by decide)
    have h4 := trim_ci_exact (trimCiSpec s0 sNullsFirst).1 sAsc hc1A isAscii_sAsc hc1S (by decide)
    rw [h3, result_bind_ok]
    cases hok3 : (trimCiSpec (trimCiSpec s0 sNullsFirst).1 sDesc).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h4, result_bind_ok]
      cases hok4 : (trimCiSpec (trimCiSpec s0 sNullsFirst).1 sAsc).2 <;> simp
    · simp

private theorem expectedSplitOrderParts_prefix (s : OdinString) :
    (expectedSplitOrderParts s).1.size ≤ s.size ∧
    (expectedSplitOrderParts s).1 = s.extract 0 (expectedSplitOrderParts s).1.size := by
  unfold expectedSplitOrderParts
  have ⟨hs0_le, hs0_eq⟩ := trimRightSpace_prefix s
  have step : ∀ (c1 : OdinString), c1.size ≤ s.size → c1 = s.extract 0 c1.size →
      let (col2, _) :=
        let (b, ok) := trimCiSpec c1 sDesc
        if ok then (b, sDesc)
        else
          let (b2, ok2) := trimCiSpec c1 sAsc
          if ok2 then (b2, sAsc) else (c1, #[])
      col2.size ≤ s.size ∧ col2 = s.extract 0 col2.size := by
    intro c1 hle heq
    dsimp only
    split
    · have ⟨h1, h2, _⟩ := trimCiSpec_prefix c1 sDesc
      refine ⟨Nat.le_trans h1 hle, ?_⟩
      have hsub := extract_extract_zero s (trimCiSpec c1 sDesc).1.size c1.size h1
      rw [← heq, ← h2] at hsub
      exact hsub
    · split
      · have ⟨h1, h2, _⟩ := trimCiSpec_prefix c1 sAsc
        refine ⟨Nat.le_trans h1 hle, ?_⟩
        have hsub := extract_extract_zero s (trimCiSpec c1 sAsc).1.size c1.size h1
        rw [← heq, ← h2] at hsub
        exact hsub
      · exact ⟨hle, heq⟩
  dsimp only
  split
  · have ⟨h1, h2, _⟩ := trimCiSpec_prefix (odinStringTrimRightSpace s) sNullsFirst
    have hsub := extract_extract_zero s (trimCiSpec (odinStringTrimRightSpace s) sNullsFirst).1.size (odinStringTrimRightSpace s).size h1
    rw [← hs0_eq, ← h2] at hsub
    exact step _ (Nat.le_trans h1 hs0_le) hsub
  · split
    · have ⟨h1, h2, _⟩ := trimCiSpec_prefix (odinStringTrimRightSpace s) sNullsLast
      have hsub := extract_extract_zero s (trimCiSpec (odinStringTrimRightSpace s) sNullsLast).1.size (odinStringTrimRightSpace s).size h1
      rw [← hs0_eq, ← h2] at hsub
      exact step _ (Nat.le_trans h1 hs0_le) hsub
    · exact step (odinStringTrimRightSpace s) hs0_le hs0_eq

/-! ## Helpers for `strings_has_suffix`, `parser_agg_call`, `simple_column`, `is_all_digits`, `window_for`, `call_text_name` -/

private theorem strings_has_suffix_exact (s suffix : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) (hsuf : (suffix.size : Int) ≤ i64MaxInt) :
    strings_has_suffix s suffix = Result.ok (hasSuffixSpec s suffix) := by
  unfold strings_has_suffix hasSuffixSpec
  rw [sliceLen_ok s hs, sliceLen_ok suffix hsuf]
  simp only [result_bind_ok]
  by_cases hge : s.size ≥ suffix.size
  · have hgeI : Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int) := by
      rw [int64_ge_iff, int64_toInt_ofInt_nat hs, int64_toInt_ofInt_nat hsuf]
      omega
    have hsub := sliceSub_ok_toInt s (Int64.ofInt (s.size : Int) - Int64.ofInt (suffix.size : Int))
      (Int64.ofInt (s.size : Int)) (s.size - suffix.size) s.size
      (int64_sub_nat hge hs) (int64_toInt_ofInt_nat hs) (by omega) (Nat.le_refl _)
    simp only [hgeI, hge, ↓reduceIte, result_bind_ok, hsub, result_pure, extractBytes_eq_extract]
  · have hgeI : ¬ (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) := by
      rw [int64_ge_iff, int64_toInt_ofInt_nat hs, int64_toInt_ofInt_nat hsuf]
      omega
    simp only [hgeI, hge, ↓reduceIte, result_pure]

private theorem is_aggregate_name_exact (name : OdinString) (h : isAsciiStr name) :
    is_aggregate_name name = Result.ok (expectedIsAggregateName name) := by
  unfold is_aggregate_name expectedIsAggregateName eq_ci
  have hC : odinStringEqualFold name (#[(67 : U8), (79 : U8), (85 : U8), (78 : U8), (84 : U8)] : OdinString) =
      Result.ok (asciiEqualFold name sCOUNT) := odinStringEqualFold_ascii h isAscii_sCOUNT
  have hS : odinStringEqualFold name (#[(83 : U8), (85 : U8), (77 : U8)] : OdinString) =
      Result.ok (asciiEqualFold name sSUM) := odinStringEqualFold_ascii h isAscii_sSUM
  have hMi : odinStringEqualFold name (#[(77 : U8), (73 : U8), (78 : U8)] : OdinString) =
      Result.ok (asciiEqualFold name sMIN) := odinStringEqualFold_ascii h isAscii_sMIN
  have hMa : odinStringEqualFold name (#[(77 : U8), (65 : U8), (88 : U8)] : OdinString) =
      Result.ok (asciiEqualFold name sMAX) := odinStringEqualFold_ascii h isAscii_sMAX
  have hA : odinStringEqualFold name (#[(65 : U8), (86 : U8), (71 : U8)] : OdinString) =
      Result.ok (asciiEqualFold name sAVG) := odinStringEqualFold_ascii h isAscii_sAVG
  rw [hC, result_bind_ok]
  cases asciiEqualFold name sCOUNT
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, hS, result_bind_ok]
    cases asciiEqualFold name sSUM
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, hMi, result_bind_ok]
      cases asciiEqualFold name sMIN
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, hMa, result_bind_ok]
        cases asciiEqualFold name sMAX
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, hA]
        · rfl
      · rfl
    · rfl
  · rfl

private theorem odinStringIndexByteAux_eq (s : OdinString) (c : U8) (i rem : Nat)
    (hsum : i + rem = s.size) :
    odinStringIndexByteAux s c i =
      match firstByteIndexAux s c i rem with
      | some k => Int64.ofNat k
      | none => (-1 : Int64) := by
  induction rem generalizing i with
  | zero =>
    unfold odinStringIndexByteAux firstByteIndexAux
    have hnot : ¬ (i < s.size) := by omega
    simp [hnot]
  | succ r ih =>
    unfold odinStringIndexByteAux firstByteIndexAux
    have hlt : i < s.size := by omega
    simp only [hlt, ↓reduceDIte]
    split
    · rfl
    · exact ih (i + 1) (by omega)

private theorem firstByteIndexAux_lt (s : OdinString) (c : U8) (i rem k : Nat)
    (h : firstByteIndexAux s c i rem = some k) : k < s.size := by
  induction rem generalizing i with
  | zero => simp [firstByteIndexAux] at h
  | succ r ih =>
    unfold firstByteIndexAux at h
    split at h
    · split at h
      · have hk : i = k := Option.some.inj h; omega
      · exact ih (i + 1) h
    · cases h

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
    odinStringIndex s sub = Result.ok (match firstSubIndex s sub with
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
    (h : firstSubIndexAux s sub i rem = some k) : k + sub.size ≤ s.size := by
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
    (h : firstSubIndex s sub = some k) : k + sub.size ≤ s.size := by
  unfold firstSubIndex at h
  split at h
  · rename_i h0
    have hsz0 : sub.size = 0 := beq_iff_eq.mp h0
    have hk : 0 = k := Option.some.inj h
    omega
  · split at h
    · cases h
    · exact firstSubIndexAux_bounds s sub 0 _ k h

private theorem firstByteIndexAux_get (s : OdinString) (c : U8) (i rem k : Nat)
    (h : firstByteIndexAux s c i rem = some k) :
    ∃ hk : k < s.size, s[k]'hk = c := by
  induction rem generalizing i with
  | zero => simp [firstByteIndexAux] at h
  | succ r ih =>
    unfold firstByteIndexAux at h
    split at h
    · rename_i hlt
      split at h
      · rename_i heq
        have hk : i = k := Option.some.inj h
        subst hk
        exact ⟨hlt, beq_iff_eq.mp heq⟩
      · exact ih (i + 1) h
    · cases h

private theorem hasSuffix_sRParen_last (t : OdinString) (h : hasSuffixSpec t sRParen = true) :
    ∃ hpos : 0 < t.size, t[t.size - 1]'(by omega) = (41 : U8) := by
  unfold hasSuffixSpec at h
  have hs1 : sRParen.size = 1 := rfl
  split at h
  · rename_i hge
    have hpos : 0 < t.size := by omega
    have heq : t.extract (t.size - 1) t.size = #[41] := by
      rw [extractBytes_eq_extract, hs1] at h
      exact beq_iff_eq.mp h
    have hget : (t.extract (t.size - 1) t.size)[0]'(by rw [heq]; decide) = (41 : U8) := by
      simp [heq]
    rw [Array.getElem_extract] at hget
    refine ⟨hpos, ?_⟩
    simpa [Nat.add_zero] using hget
  · cases h

private theorem simple_column_loop_exact (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt)
    (cur rem : Nat) (hsum : cur + rem = s.size) (seg : OdinBool) :
    (do
      match ← rangeLoopNat (cur : Int) rem seg
        (fun (i : I64) (__bst_24 : OdinBool) => do
          let mut seg_start : OdinBool := __bst_24
          let __init_25 : U8 := (← sliceGet (s) (i))
          let mut c : U8 := __init_25
          if (c == (46 : U8)) then do
            if (← (if seg_start then pure true else pure ((i + (1 : I64)) == Int64.ofInt (s.size : Int)))) then do
              return LoopStep.ret (false)
            let __asgn_26 : OdinBool := true
            seg_start := __asgn_26
            return LoopStep.cont seg_start
          let __init_27 : OdinBool := (((((c >= (97 : U8)) && (c <= (122 : U8)))) || (((c >= (65 : U8)) && (c <= (90 : U8))))) || (c == (95 : U8)))
          let mut is_alpha : OdinBool := __init_27
          let __init_28 : OdinBool := ((c >= (48 : U8)) && (c <= (57 : U8)))
          let mut is_digit : OdinBool := __init_28
          if seg_start then do
            if (!(is_alpha)) then do
              return LoopStep.ret (false)
            let __asgn_29 : OdinBool := false
            seg_start := __asgn_29
          else do
            if ((!(is_alpha)) && (!(is_digit))) then do
              return LoopStep.ret (false)
          return LoopStep.cont seg_start) with
      | .ret __lret_30 => return __lret_30
      | .done __ldone_31 => do
        return (!__ldone_31)) =
    Result.ok (simpleColList seg (s.toList.drop cur)) := by
  induction rem generalizing cur seg with
  | zero =>
    have hge : s.toList.length ≤ cur := by simp only [Array.length_toList]; omega
    rw [List.drop_eq_nil_of_le hge]; rfl
  | succ k ih =>
    have hlt : cur < s.size := by omega
    have hdrop : s.toList.drop cur = (s[cur]'hlt) :: s.toList.drop (cur + 1) := by
      have hlt' : cur < s.toList.length := by simpa [Array.length_toList] using hlt
      rw [List.drop_eq_getElem_cons hlt']; simp
    rw [hdrop]
    unfold rangeLoopNat simpleColList
    rw [sliceGet_of_nat hlt hmax, result_bind_ok]
    dsimp only
    by_cases hdot : (s[cur]'hlt == (46 : U8)) = true
    · simp only [hdot, ↓reduceIte]
      cases seg
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        have h1 : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := rfl
        have haddEq : Int64.ofInt (cur : Int) + (1 : I64) = Int64.ofInt ((cur + 1 : Nat) : Int) := by
          rw [h1]; exact int64_add_nat (by omega)
        have hadd1 : (Int64.ofInt (cur : Int) + (1 : I64)).toInt = ((cur + 1 : Nat) : Int) := by
          rw [haddEq, int64_toInt_ofInt_nat (by omega)]
        have hcmp : (Int64.ofInt (cur : Int) + (1 : I64) == Int64.ofInt (s.size : Int)) =
            (s.toList.drop (cur + 1)).isEmpty := by
          by_cases hk0 : k = 0
          · have hcur1 : cur + 1 = s.size := by omega
            have heq : Int64.ofInt (cur : Int) + (1 : I64) = Int64.ofInt (s.size : Int) := by
              rw [haddEq, hcur1]
            have hemp : s.toList.drop (cur + 1) = [] := by
              apply List.drop_eq_nil_of_le; simp only [Array.length_toList]; omega
            rw [heq, hemp]; simp
          · have hne : Int64.ofInt (cur : Int) + (1 : I64) ≠ Int64.ofInt (s.size : Int) := by
              intro heq
              have hti := congrArg Int64.toInt heq
              rw [hadd1, int64_toInt_ofInt_nat hmax] at hti; omega
            have hneEmp : (s.toList.drop (cur + 1)).isEmpty = false := by
              have hlt1 : cur + 1 < s.toList.length := by simp only [Array.length_toList]; omega
              rw [List.drop_eq_getElem_cons hlt1]; rfl
            rw [beq_false_of_ne hne, hneEmp]
        rw [hcmp, result_pure, result_bind_ok]
        cases (s.toList.drop (cur + 1)).isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [result_pure, result_bind_ok]
          have hstep : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
          rw [hstep]
          exact ih (cur + 1) (by omega) true
        · simp only [↓reduceIte, result_pure, result_bind_ok]
      · simp only [↓reduceIte, Bool.true_or, result_pure, result_bind_ok]
    · have hdotF : (s[cur]'hlt == (46 : U8)) = false := Bool.eq_false_iff.mpr hdot
      simp only [hdotF, Bool.false_eq_true, ↓reduceIte]
      unfold isIdentStartByte isIdentDigitByte
      cases seg
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases ha : (((s[cur]'hlt ≥ (97 : U8) && s[cur]'hlt ≤ (122 : U8)) ||
            (s[cur]'hlt ≥ (65 : U8) && s[cur]'hlt ≤ (90 : U8))) || s[cur]'hlt == (95 : U8)) <;>
        cases hd : (s[cur]'hlt ≥ (48 : U8) && s[cur]'hlt ≤ (57 : U8))
        · simp only [Bool.not_false, Bool.and_self, Bool.or_self, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
        · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          rw [result_pure, result_bind_ok]
          have hstep : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
          rw [hstep]
          exact ih (cur + 1) (by omega) false
        · simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
          rw [result_pure, result_bind_ok]
          have hstep : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
          rw [hstep]
          exact ih (cur + 1) (by omega) false
        · simp only [Bool.not_true, Bool.and_self, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [result_pure, result_bind_ok]
          have hstep : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
          rw [hstep]
          exact ih (cur + 1) (by omega) false
      · simp only [↓reduceIte]
        cases ha : (((s[cur]'hlt ≥ (97 : U8) && s[cur]'hlt ≤ (122 : U8)) ||
            (s[cur]'hlt ≥ (65 : U8) && s[cur]'hlt ≤ (90 : U8))) || s[cur]'hlt == (95 : U8))
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [result_pure, result_bind_ok]
          have hstep : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
          rw [hstep]
          exact ih (cur + 1) (by omega) false

private theorem agg_paren_loop_exact (t : OdinString) (lpI : I64)
    (hmax : (t.size : Int) ≤ i64MaxInt)
    (cur rem d : Nat) (hsum : cur + rem ≤ t.size) (hdpos : d ≥ 1)
    (hdbnd : ((d + rem : Nat) : Int) ≤ i64MaxInt) :
    (do
      match ← rangeLoopNat (cur : Int) rem (Int64.ofNat d, lpI, t)
        (fun (i : I64) (__bst_36 : (I64 × I64 × OdinString)) => do
          let (__bst_36_depth, __bst_36_lp, __bst_36_t) := __bst_36
          let mut depth : I64 := __bst_36_depth
          let mut lp : I64 := __bst_36_lp
          let mut t : OdinString := __bst_36_t
          if ((← sliceGet (t) (i)) == (40 : U8)) then do
            let __asgn_37 : I64 := (1 : I64)
            let __upd_38 : I64 := (depth + __asgn_37)
            depth := __upd_38
          else do
            if ((← sliceGet (t) (i)) == (41 : U8)) then do
              let __asgn_39 : I64 := (1 : I64)
              let __upd_40 : I64 := (depth - __asgn_39)
              depth := __upd_40
              if (depth == (0 : I64)) then do
                return LoopStep.ret (false)
          return LoopStep.cont (depth, lp, t)) with
      | .ret __lret_41 => return __lret_41
      | .done __ldone_42 => do
        return (__ldone_42.1 == (1 : I64))) =
    Result.ok (aggParenScanAux t cur rem d == some 1) := by
  induction rem generalizing cur d with
  | zero =>
    unfold rangeLoopNat aggParenScanAux
    rw [result_bind_ok]
    dsimp only
    rw [result_pure]
    congr 1
    have hdI : (Int64.ofNat d).toInt = (d : Int) := int64_toInt_ofNat (by omega)
    by_cases hd1 : d = 1
    · subst hd1; rfl
    · have hneI : Int64.ofNat d ≠ (1 : I64) := by
        intro heq
        have hti := congrArg Int64.toInt heq
        rw [hdI] at hti
        have h1 : (1 : I64).toInt = 1 := rfl
        omega
      have hneO : (some d == some 1) = false := beq_false_of_ne (fun h => hd1 (Option.some.inj h))
      rw [beq_false_of_ne hneI, hneO]
  | succ k ih =>
    have hlt : cur < t.size := by omega
    unfold rangeLoopNat aggParenScanAux
    simp only [hlt, ↓reduceDIte]
    rw [sliceGet_of_nat hlt hmax, result_bind_ok]
    by_cases hlp : (t[cur]'hlt == (40 : U8)) = true
    · simp only [hlp, ↓reduceIte]
      rw [result_pure, result_bind_ok]
      have hadd : Int64.ofNat d + (1 : I64) = Int64.ofNat (d + 1) := by
        apply Int64.toInt_inj.mp
        have h1_i64 : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := rfl
        have h2 : Int64.ofNat d = Int64.ofInt (d : Int) := by
          apply Int64.toInt_inj.mp
          rw [int64_toInt_ofNat (by omega), int64_toInt_ofInt_nat (by omega)]
        rw [h2, h1_i64, int64_add_nat (by omega), int64_toInt_ofInt_nat (by omega), int64_toInt_ofNat (by omega)]
      have hstep : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
      rw [hadd, hstep]
      exact ih (cur + 1) (d + 1) (by omega) (by omega) (by omega)
    · have hlpF : (t[cur]'hlt == (40 : U8)) = false := Bool.eq_false_iff.mpr hlp
      simp only [hlpF, Bool.false_eq_true, ↓reduceIte]
      rw [result_bind_ok]
      by_cases hrp : (t[cur]'hlt == (41 : U8)) = true
      · simp only [hrp, ↓reduceIte]
        have hsub : Int64.ofNat d - (1 : I64) = Int64.ofNat (d - 1) := by
          apply Int64.toInt_inj.mp
          have h2 : Int64.ofNat d = Int64.ofInt (d : Int) := by
            apply Int64.toInt_inj.mp
            rw [int64_toInt_ofNat (by omega), int64_toInt_ofInt_nat (by omega)]
          have h1 := int64_sub_nat_eq (a := d) (b := 1) (by omega) (by omega)
          rw [h2]
          have h1' : Int64.ofInt (1 : Nat) = (1 : I64) := rfl
          rw [h1'] at h1
          rw [h1, int64_toInt_ofInt_nat (by omega), int64_toInt_ofNat (by omega)]
        rw [hsub]
        by_cases hd1 : d ≤ 1
        · have hdEq : d = 1 := by omega
          subst hdEq
          simp only [Nat.sub_self, Nat.le_refl, ↓reduceIte]
          have h0 : (Int64.ofNat 0 == (0 : I64)) = true := rfl
          simp only [h0, ↓reduceIte, result_pure, result_bind_ok]
          rfl
        · have hdGt : d - 1 ≠ 0 := by omega
          have hne0 : Int64.ofNat (d - 1) ≠ (0 : I64) := by
            intro heq
            have hti := congrArg Int64.toInt heq
            rw [int64_toInt_ofNat (by omega)] at hti
            have h0 : (0 : I64).toInt = 0 := rfl
            omega
          simp only [hd1, ↓reduceIte, beq_false_of_ne hne0, Bool.false_eq_true]
          rw [result_pure, result_bind_ok]
          have hstep : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
          rw [hstep]
          exact ih (cur + 1) (d - 1) (by omega) (by omega) (by omega)
      · have hrpF : (t[cur]'hlt == (41 : U8)) = false := Bool.eq_false_iff.mpr hrp
        simp only [hrpF, Bool.false_eq_true, ↓reduceIte]
        rw [result_pure, result_bind_ok]
        have hstep : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
        rw [hstep]
        exact ih (cur + 1) d (by omega) hdpos (by omega)

private theorem is_all_digits_loop_exact (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt)
    (cur rem : Nat) (hsum : cur + rem = s.size) :
    (do
      match ← rangeLoopNat (cur : Int) rem ()
        (fun (i : I64) (__bst_27 : Unit) => do
          if (← (if ((← sliceGet s i) < (48 : U8)) then pure true else (do pure ((← sliceGet s i) > (57 : U8))))) then do
            return LoopStep.ret false
          return LoopStep.cont ()) with
      | .ret __lret_28 => return __lret_28
      | .done _ => pure ()
      return true) =
    Result.ok ((s.toList.drop cur).all isDigitByte) := by
  induction rem generalizing cur with
  | zero =>
    have hge : s.toList.length ≤ cur := by simp only [Array.length_toList]; omega
    rw [List.drop_eq_nil_of_le hge]; rfl
  | succ k ih =>
    have hlt : cur < s.size := by omega
    have hdrop : s.toList.drop cur = (s[cur]'hlt) :: s.toList.drop (cur + 1) := by
      have hlt' : cur < s.toList.length := by simpa [Array.length_toList] using hlt
      rw [List.drop_eq_getElem_cons hlt']; simp
    rw [hdrop, List.all_cons]
    unfold rangeLoopNat
    rw [sliceGet_of_nat hlt hmax, result_bind_ok]
    unfold isDigitByte
    by_cases hlo : s[cur]'hlt < (48 : U8)
    · simp only [hlo, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, result_pure, result_bind_ok]
    · simp only [hlo, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and, result_bind_ok, result_pure]
      by_cases hhi : s[cur]'hlt > (57 : U8)
      · simp only [hhi, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, result_bind_ok]
      · simp only [hhi, decide_false, Bool.not_false, Bool.true_and]
        have hstep : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
        rw [hstep]
        exact ih (cur + 1) (by omega)

private theorem window_for_loop_exact (windows : OdinSlice Window_Def) (col : OdinString) (idx : Nat)
    (hcol : isAsciiStr col)
    (hwin : ∀ j (hj : j < windows.size), isAsciiStr (windows[j]'hj).alias) :
    (do
      match ← sliceLoopAux windows idx ()
        (fun (w : Window_Def) (__idx_48 : I64) (__bst_49 : Unit) => do
          if (← odinStringEqualFold ((w).alias) (col)) then do
            return LoopStep.ret ((w, true))
          return LoopStep.cont ()) with
      | .ret __lret_50 => return __lret_50
      | .done _ => pure ()
      return (({} : Window_Def), false)) =
    Result.ok (expectedWindowForList col (windows.toList.drop idx)) := by
  unfold sliceLoopAux
  split
  · rename_i h
    have hdrop : windows.toList.drop idx = (windows[idx]'h) :: windows.toList.drop (idx + 1) := by
      have hlt : idx < windows.toList.length := by simpa [Array.length_toList] using h
      rw [List.drop_eq_getElem_cons hlt]; simp
    rw [hdrop]
    unfold expectedWindowForList
    rw [odinStringEqualFold_ascii (hwin idx h) hcol, result_bind_ok]
    cases heq : asciiEqualFold (windows[idx]'h).alias col
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [result_pure, result_bind_ok]
      exact window_for_loop_exact windows col (idx + 1) hcol hwin
    · simp only [↓reduceIte, result_pure, result_bind_ok]
  · rename_i h
    have hge : windows.toList.length ≤ idx := by simp only [Array.length_toList]; omega
    rw [List.drop_eq_nil_of_le hge]; rfl
termination_by windows.size - idx

private theorem tcat2_ok (a b : OdinString) (hres : ((a ++ b).size : Int) ≤ i64MaxInt) :
    tcat #[a, b] = Result.ok (a ++ b) := by
  unfold tcat odinStringConcatenate odinStringJoin
  have hsz2 : (#[a, b] : OdinSlice OdinString).size = 2 := rfl
  have hsz0 : (#[] : OdinString).size = 0 := rfl
  have hov1 : (((#[a, b] : OdinSlice OdinString).size : Int) > i64MaxInt || ((#[] : OdinString).size : Int) > i64MaxInt) = false := by
    rw [hsz2, hsz0]; unfold i64MaxInt; decide
  have hne : ¬ ((#[a, b] : OdinSlice OdinString).size = 0) := by rw [hsz2]; omega
  simp only [hov1, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte]
  have hloop : odinStringJoinLoop #[a, b] #[] 1 a = a ++ b := by
    unfold odinStringJoinLoop
    have h1 : (1 : Nat) < (#[a, b] : OdinSlice OdinString).size := by rw [hsz2]; omega
    simp only [h1, ↓reduceDIte]
    unfold odinStringJoinLoop
    have h2 : ¬ ((2 : Nat) < (#[a, b] : OdinSlice OdinString).size) := by rw [hsz2]; omega
    simp only [h2, ↓reduceDIte]
    apply Array.toList_inj.mp; simp
  change (if (((odinStringJoinLoop #[a, b] #[] 1 a).size : Int) > i64MaxInt) then _ else _) = _
  rw [hloop]
  have hgt : ¬ (((a ++ b).size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]
  exact congrArg Result.ok hloop

private theorem func_name_eval (name : OdinString) (d : dialect_Dialect) (h : isAsciiStr name) :
    func_name name d = Result.ok (expectedFuncName name d) := by
  unfold func_name expectedFuncName
  rw [odinStringToUpper_ascii h, result_bind_ok]
  dsimp only
  change (if (asciiToUpperStr name == sLENGTH || asciiToUpperStr name == sSTRLEN) then
      if (d == .SQLITE || d == .POSTGRES) then pure sLENGTH
      else if (d == .MYSQL) then pure sCHAR_LENGTH
      else if (d == .CLICKHOUSE) then pure sLengthUTF8
      else pure name
    else if (asciiToUpperStr name == sSUBSTR || asciiToUpperStr name == sSUBSTRING) then
      if (d == .CLICKHOUSE) then pure sSubstringUTF8 else pure name
    else if (asciiToUpperStr name == sJSON_OBJECT) then
      if (d == .POSTGRES) then pure sJsonBuildObject else pure name
    else if (asciiToUpperStr name == sJSON_ARRAY) then
      if (d == .POSTGRES) then pure sJsonBuildArray else pure name
    else if (asciiToUpperStr name == sJSON_AGG) then
      if (d == .SQLITE || d == .DUCKDB) then pure sJsonGroupArray
      else if (d == .MYSQL) then pure sJSON_ARRAYAGG
      else pure name
    else pure name) = _
  cases h1 : (asciiToUpperStr name == sLENGTH || asciiToUpperStr name == sSTRLEN)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : (asciiToUpperStr name == sSUBSTR || asciiToUpperStr name == sSUBSTRING)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h3 : (asciiToUpperStr name == sJSON_OBJECT)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h4 : (asciiToUpperStr name == sJSON_ARRAY)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases h5 : (asciiToUpperStr name == sJSON_AGG)
          · simp only [Bool.false_eq_true, ↓reduceIte, result_pure]
          · cases d <;> simp [result_pure]
        · cases d <;> simp [result_pure]
      · cases d <;> simp [result_pure]
    · cases d <;> simp [result_pure]
  · cases d <;> simp [result_pure]

private theorem expectedFuncName_isAscii (name : OdinString) (d : dialect_Dialect) (h : isAsciiStr name) :
    isAsciiStr (expectedFuncName name d) := by
  unfold expectedFuncName
  dsimp only
  cases (asciiToUpperStr name == sLENGTH || asciiToUpperStr name == sSTRLEN)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (asciiToUpperStr name == sSUBSTR || asciiToUpperStr name == sSUBSTRING)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (asciiToUpperStr name == sJSON_OBJECT)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (asciiToUpperStr name == sJSON_ARRAY)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases (asciiToUpperStr name == sJSON_AGG)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact h
          · simp only [↓reduceIte]; cases d <;> dsimp only <;> first | exact h | exact isAscii_of_toList_all _ (by decide)
        · simp only [↓reduceIte]; cases d <;> dsimp only <;> first | exact h | exact isAscii_of_toList_all _ (by decide)
      · simp only [↓reduceIte]; cases d <;> dsimp only <;> first | exact h | exact isAscii_of_toList_all _ (by decide)
    · simp only [↓reduceIte]; cases d <;> dsimp only <;> first | exact h | exact isAscii_of_toList_all _ (by decide)
  · simp only [↓reduceIte]; cases d <;> dsimp only <;> first | exact h | exact isAscii_of_toList_all _ (by decide)

/-! ## Audited Theorems -/

/-- Exact universal specification of `shared.odin:split_order_parts` on ASCII strings,
    including canonical `dir`/`nulls` domains and prefix invariants. -/
theorem split_order_parts_exact (s : OdinString)
    (hs : isAsciiStr s) (hsz : (s.size : Int) ≤ i64MaxInt) :
    let res := expectedSplitOrderParts s
    split_order_parts s = Result.ok res ∧
    (res.2.1 = #[] ∨ res.2.1 = sAsc ∨ res.2.1 = sDesc) ∧
    (res.2.2 = #[] ∨ res.2.2 = sFirst ∨ res.2.2 = sLast) ∧
    res.1.size ≤ s.size ∧
    res.1 = s.extract 0 res.1.size := by
  have heval := split_order_parts_eval s hs hsz
  have ⟨hle, hext⟩ := expectedSplitOrderParts_prefix s
  refine ⟨heval, ?_, ?_, hle, hext⟩
  · unfold expectedSplitOrderParts
    dsimp only
    generalize (if (trimCiSpec (odinStringTrimRightSpace s) sNullsFirst).2 = true
        then ((trimCiSpec (odinStringTrimRightSpace s) sNullsFirst).1, sFirst)
      else if (trimCiSpec (odinStringTrimRightSpace s) sNullsLast).2 = true
        then ((trimCiSpec (odinStringTrimRightSpace s) sNullsLast).1, sLast)
      else (odinStringTrimRightSpace s, #[])) = p1
    cases (trimCiSpec p1.1 sDesc).2 <;> simp
    cases (trimCiSpec p1.1 sAsc).2 <;> simp
  · unfold expectedSplitOrderParts
    dsimp only
    cases (trimCiSpec (odinStringTrimRightSpace s) sNullsFirst).2 <;> simp
    cases (trimCiSpec (odinStringTrimRightSpace s) sNullsLast).2 <;> simp

/-- Exact universal specification and lossless reconstruction `body ++ suffix = entry`
    for `parse_select.odin:split_order_suffix` on all ASCII inputs. -/
theorem split_order_suffix_exact_and_reconstruct (entry : OdinString)
    (hs : isAsciiStr entry) (hsz : (entry.size : Int) ≤ i64MaxInt) :
    let res := expectedSplitOrderSuffix entry
    split_order_suffix entry = Result.ok res ∧
    res.1 ++ res.2 = entry ∧
    res.1.size ≤ entry.size ∧
    res.1.size + res.2.size = entry.size := by
  have hparts := split_order_parts_eval entry hs hsz
  have ⟨hle, hext⟩ := expectedSplitOrderParts_prefix entry
  have hbodySz : ((expectedSplitOrderParts entry).1.size : Int) ≤ i64MaxInt := by omega
  have hsub := sliceSub_ok_toInt entry
    (Int64.ofInt ((expectedSplitOrderParts entry).1.size : Int))
    (Int64.ofInt (entry.size : Int))
    (expectedSplitOrderParts entry).1.size entry.size
    (int64_toInt_ofInt_nat hbodySz) (int64_toInt_ofInt_nat hsz) hle (Nat.le_refl _)
  have heval : split_order_suffix entry = Result.ok (expectedSplitOrderSuffix entry) := by
    unfold split_order_suffix expectedSplitOrderSuffix
    rw [hparts, result_bind_ok]
    dsimp only
    rw [sliceLen_ok _ hbodySz, sliceLen_ok _ hsz,
      result_bind_ok, result_bind_ok, hsub, result_bind_ok]
    simp only [extractBytes_eq_extract, result_pure]
  have hrec : (expectedSplitOrderSuffix entry).1 ++ (expectedSplitOrderSuffix entry).2 = entry := by
    unfold expectedSplitOrderSuffix
    simp only [extractBytes_eq_extract]
    have hsplit := extract_append_split entry (expectedSplitOrderParts entry).1.size
    rw [← hext] at hsplit
    exact hsplit
  refine ⟨heval, hrec, hle, ?_⟩
  have hszApp := congrArg Array.size hrec
  simpa [Array.size_append] using hszApp

/-- Universal idempotence characterization for `parse_select.odin:split_order_suffix`:
    `split_order_suffix body = .ok (body, #[])` iff `odinStringTrimRightSpace body = body ∧ hasOrderSuffix body = false`,
    together with a concrete stacked-suffix witness (`"x ASC DESC"`) showing `split_order_suffix`
    peels one `(dir, nulls)` layer per call. -/
theorem split_order_suffix_idempotent_iff :
    (∀ (body : OdinString), isAsciiStr body → (body.size : Int) ≤ i64MaxInt →
      (split_order_suffix body = Result.ok (body, #[]) ↔
        (odinStringTrimRightSpace body = body ∧ hasOrderSuffix body = false))) ∧
    (split_order_suffix strXAscDesc = Result.ok (strXAsc, sSpDesc) ∧
      split_order_suffix strXAsc = Result.ok (strX, sSpAsc) ∧
      split_order_suffix strXAsc ≠ Result.ok (strXAsc, #[])) := by
  have hiff : ∀ (body : OdinString), isAsciiStr body → (body.size : Int) ≤ i64MaxInt →
      (split_order_suffix body = Result.ok (body, #[]) ↔
        (odinStringTrimRightSpace body = body ∧ hasOrderSuffix body = false)) := by
    intro body hb hsz
    have hex := (split_order_suffix_exact_and_reconstruct body hb hsz).1
    rw [hex]
    constructor
    · intro h
      have hpair := Result.ok.inj h
      have hbEq : (expectedSplitOrderSuffix body).1 = body := congrArg Prod.fst hpair
      unfold expectedSplitOrderSuffix at hbEq
      have ⟨hs0_le, hs0_eq⟩ := trimRightSpace_prefix body
      have hbody_le_s0 : (expectedSplitOrderParts body).1.size ≤ (odinStringTrimRightSpace body).size := by
        unfold expectedSplitOrderParts
        dsimp only
        have hstep2 : ∀ c1 : OdinString,
            (let (b, ok) := trimCiSpec c1 sDesc
             if ok then (b, sDesc)
             else let (b2, ok2) := trimCiSpec c1 sAsc; if ok2 then (b2, sAsc) else (c1, #[])).1.size ≤ c1.size := by
          intro c1
          dsimp only
          split
          · exact (trimCiSpec_prefix c1 sDesc).1
          · split
            · exact (trimCiSpec_prefix c1 sAsc).1
            · exact Nat.le_refl _
        split
        · exact Nat.le_trans (hstep2 _) (trimCiSpec_prefix _ sNullsFirst).1
        · split
          · exact Nat.le_trans (hstep2 _) (trimCiSpec_prefix _ sNullsLast).1
          · exact hstep2 _
      have hs0_sz : (odinStringTrimRightSpace body).size = body.size := by
        have h1 : (expectedSplitOrderParts body).1.size = body.size := congrArg Array.size hbEq
        omega
      have hs0_id : odinStringTrimRightSpace body = body := by
        rw [hs0_eq, hs0_sz]
        apply Array.toList_inj.mp; simp
      refine ⟨hs0_id, ?_⟩
      unfold expectedSplitOrderParts at hbEq
      rw [hs0_id] at hbEq
      unfold hasOrderSuffix
      dsimp only at hbEq
      cases hnf : (trimCiSpec body sNullsFirst).2
      · cases hnl : (trimCiSpec body sNullsLast).2
        · cases hd : (trimCiSpec body sDesc).2
          · cases ha : (trimCiSpec body sAsc).2
            · rfl
            · simp only [hnf, hnl, hd, ha, Bool.false_eq_true, ↓reduceIte] at hbEq
              have hlt := (trimCiSpec_prefix body sAsc).2.2 (by decide) ha
              rw [hbEq] at hlt; omega
          · simp only [hnf, hnl, hd, Bool.false_eq_true, ↓reduceIte] at hbEq
            have hlt := (trimCiSpec_prefix body sDesc).2.2 (by decide) hd
            rw [hbEq] at hlt; omega
        · simp only [hnf, hnl, Bool.false_eq_true, ↓reduceIte] at hbEq
          have hlt1 := (trimCiSpec_prefix body sNullsLast).2.2 (by decide) hnl
          have hle2 : (expectedSplitOrderParts body).1.size ≤ (trimCiSpec body sNullsLast).1.size := by
            unfold expectedSplitOrderParts
            rw [hs0_id]
            simp only [hnf, hnl, Bool.false_eq_true, ↓reduceIte]
            split
            · exact (trimCiSpec_prefix _ sDesc).1
            · split
              · exact (trimCiSpec_prefix _ sAsc).1
              · exact Nat.le_refl _
          have hlt2 : (expectedSplitOrderParts body).1.size < body.size := by omega
          unfold expectedSplitOrderParts at hlt2
          rw [hs0_id] at hlt2
          simp only [hnf, hnl, Bool.false_eq_true, ↓reduceIte] at hlt2
          rw [hbEq] at hlt2; omega
      · simp only [hnf, ↓reduceIte] at hbEq
        have hlt1 := (trimCiSpec_prefix body sNullsFirst).2.2 (by decide) hnf
        have hle2 : (expectedSplitOrderParts body).1.size ≤ (trimCiSpec body sNullsFirst).1.size := by
          unfold expectedSplitOrderParts
          rw [hs0_id]
          simp only [hnf, ↓reduceIte]
          split
          · exact (trimCiSpec_prefix _ sDesc).1
          · split
            · exact (trimCiSpec_prefix _ sAsc).1
            · exact Nat.le_refl _
        have hlt2 : (expectedSplitOrderParts body).1.size < body.size := by omega
        unfold expectedSplitOrderParts at hlt2
        rw [hs0_id] at hlt2
        simp only [hnf, ↓reduceIte] at hlt2
        rw [hbEq] at hlt2; omega
    · rintro ⟨hs0_id, hno⟩
      unfold hasOrderSuffix at hno
      simp only [Bool.or_eq_false_iff] at hno
      rcases hno with ⟨⟨⟨hnf, hnl⟩, hd⟩, ha⟩
      congr 1
      unfold expectedSplitOrderSuffix expectedSplitOrderParts
      rw [hs0_id]
      simp only [hnf, hnl, hd, ha, Bool.false_eq_true, ↓reduceIte]
      have hemp : extractBytes body body.size body.size = #[] := by
        rw [extractBytes_eq_extract]
        apply Array.toList_inj.mp; simp
      rw [hemp]
  refine ⟨hiff, ?_⟩
  have h1 := (split_order_suffix_exact_and_reconstruct strXAscDesc (isAscii_of_toList_all _ (by decide)) (by decide)).1
  have h2 := (split_order_suffix_exact_and_reconstruct strXAsc (isAscii_of_toList_all _ (by decide)) (by decide)).1
  rw [h1, h2]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Machine-checked fix-correctness for Stage 23 `split_order_suffix` / `split_order_parts` fixes:
    1. Case-insensitive recognition preserves original suffix bytes (`"x desc nulls first"`, `"x Asc Nulls Last"`).
    2. Trailing whitespace is trimmed cleanly: `"x DESC "` -> `("x", " DESC ")`.
    3. Multi-space separator no longer leaks trailing space into `body`: `"x  DESC"` -> `("x", "  DESC")`.
    4. Tab separator is recognized: `"x\tDESC"` -> `("x", "\tDESC")`.
    5. Keyword-only inputs never produce an empty body: `" DESC"` -> `(" DESC", "")` and
       `" ASC NULLS LAST"` -> `(" ASC", " NULLS LAST")` (body non-empty). -/
theorem split_order_suffix_case_and_bugfixes :
    (split_order_suffix strXDescNullsFirstLo = Result.ok (strX, strDescNullsFirstLo) ∧
      split_order_suffix strXAscNullsLastMix = Result.ok (strX, strAscNullsLastMix)) ∧
    split_order_suffix strXDescTrailSp = Result.ok (strX, #[32, 68, 69, 83, 67, 32]) ∧
    split_order_suffix strXDoubleSpDesc = Result.ok (strX, #[32, 32, 68, 69, 83, 67]) ∧
    split_order_suffix strXTabDesc = Result.ok (strX, #[9, 68, 69, 83, 67]) ∧
    (split_order_suffix sSpDesc = Result.ok (sSpDesc, #[]) ∧
      split_order_suffix strSpAscNullsLast = Result.ok (sSpAsc, sSpNullsLast)) := by
  have hsuf : ∀ s, isAsciiStr s → (s.size : Int) ≤ i64MaxInt →
      split_order_suffix s = Result.ok (expectedSplitOrderSuffix s) :=
    fun s ha hsz => (split_order_suffix_exact_and_reconstruct s ha hsz).1
  rw [hsuf strXDescNullsFirstLo (isAscii_of_toList_all _ (by decide)) (by decide),
      hsuf strXAscNullsLastMix (isAscii_of_toList_all _ (by decide)) (by decide),
      hsuf strXDescTrailSp (isAscii_of_toList_all _ (by decide)) (by decide),
      hsuf strXDoubleSpDesc (isAscii_of_toList_all _ (by decide)) (by decide),
      hsuf strXTabDesc (isAscii_of_toList_all _ (by decide)) (by decide),
      hsuf sSpDesc isAscii_sSpDesc (by decide),
      hsuf strSpAscNullsLast (isAscii_of_toList_all _ (by decide)) (by decide)]
  exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel⟩⟩

/-- Exact universal specification of patched `parse_select.odin:simple_column` plus
    fix-correctness witnesses proving all 7 Stage 23 malformed inputs (`"."`, `".."`,
    `"a..b"`, `".a"`, `"a."`, `"123"`, `"3.14"`) are now rejected. -/
theorem simple_column_exact_and_bugfixes :
    (∀ (s : OdinString), (s.size : Int) ≤ i64MaxInt →
      simple_column s = Result.ok (expectedSimpleColumn s)) ∧
    (simple_column #[] = Result.ok false ∧
      simple_column strDot = Result.ok false ∧
      simple_column strDotDot = Result.ok false ∧
      simple_column strADotDotB = Result.ok false ∧
      simple_column strDotA = Result.ok false ∧
      simple_column strADot = Result.ok false ∧
      simple_column str123 = Result.ok false ∧
      simple_column str314 = Result.ok false) := by
  have hex : ∀ (s : OdinString), (s.size : Int) ≤ i64MaxInt →
      simple_column s = Result.ok (expectedSimpleColumn s) := by
    intro s hsz
    unfold simple_column expectedSimpleColumn
    rw [sliceLen_ok s hsz, result_bind_ok]
    by_cases h0 : s.size = 0
    · simp [h0, result_pure]
    · have h0I : (Int64.ofInt (s.size : Int) == (0 : I64)) = false := by
        apply beq_false_of_ne
        intro heq
        have hti := congrArg Int64.toInt heq
        rw [int64_toInt_ofInt_nat hsz] at hti
        change (s.size : Int) = 0 at hti
        omega
      have hne : (s.size != 0) = true := by simp [bne, beq_false_of_ne h0]
      simp only [h0I, Bool.false_eq_true, ↓reduceIte, hne, Bool.true_and, result_bind_ok]
      unfold rangeLoop
      have hlt : ((0 : I64).toInt < (Int64.ofInt (s.size : Int)).toInt) := by
        rw [int64_toInt_ofInt_nat hsz]; change (0 : Int) < (s.size : Int); omega
      simp only [hlt, ↓reduceIte]
      have hsub : ((Int64.ofInt (s.size : Int)).toInt - (0 : I64).toInt).toNat = s.size := by
        rw [int64_toInt_ofInt_nat hsz]; change ((s.size : Int) - 0).toNat = s.size; omega
      have hzero : (0 : I64).toInt = (0 : Nat) := rfl
      rw [hsub, hzero]
      exact simple_column_loop_exact s hsz 0 s.size (by omega) true
  refine ⟨hex, ?_⟩
  rw [hex #[] (by decide), hex strDot (by decide), hex strDotDot (by decide),
      hex strADotDotB (by decide), hex strDotA (by decide), hex strADot (by decide),
      hex str123 (by decide), hex str314 (by decide)]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact universal specification of patched `parse_select.odin:parser_agg_call` on ASCII inputs
    (including `#no_bounds_check`-verified `core:strings.has_suffix` and balanced-paren scanning)
    plus fix-correctness witnesses: compound `"COUNT(a) + SUM(b)"` and empty `"COUNT()"` rejected,
    while `" COUNT(x)"`, `"COUNT (x)"`, and `"COUNT(x) "` are accepted. -/
theorem parser_agg_call_exact_and_bugfixes :
    (∀ (text : OdinString), isAsciiStr text → (text.size : Int) ≤ i64MaxInt →
      parser_agg_call text = Result.ok (expectedParserAggCall text)) ∧
    (parser_agg_call strCompoundAgg = Result.ok false ∧
      parser_agg_call strCountEmpty = Result.ok false ∧
      parser_agg_call strLeadSpCount = Result.ok true ∧
      parser_agg_call strInnerSpCount = Result.ok true ∧
      parser_agg_call strTrailSpCount = Result.ok true) := by
  have hex : ∀ (text : OdinString), isAsciiStr text → (text.size : Int) ≤ i64MaxInt →
      parser_agg_call text = Result.ok (expectedParserAggCall text) := by
    intro text htext hsz
    unfold parser_agg_call expectedParserAggCall odinStringIndexByte
    have htAscii : isAsciiStr (odinStringTrimSpace text) := isAscii_trimSpace htext
    have htSzLe : (odinStringTrimSpace text).size ≤ text.size := trimSpace_size_le text
    have htSz : ((odinStringTrimSpace text).size : Int) ≤ i64MaxInt := by omega
    have hgt : ¬ (((odinStringTrimSpace text).size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte,
      odinStringIndexByteAux_eq (odinStringTrimSpace text) (40 : U8) 0 (odinStringTrimSpace text).size (Nat.zero_add _),
      result_bind_ok]
    unfold firstByteIndex
    generalize hteq : odinStringTrimSpace text = t at htAscii htSz ⊢
    cases hidx : firstByteIndexAux t (40 : U8) 0 t.size with
    | none =>
      have hle : (-1 : I64) ≤ (0 : I64) := by decide
      simp only [hle, ↓reduceIte, result_pure, result_bind_ok]
    | some lp =>
      have ⟨hlt, hgetLp⟩ := firstByteIndexAux_get t (40 : U8) 0 t.size lp hidx
      have hlpI : (Int64.ofNat lp).toInt = (lp : Int) := int64_toInt_ofNat (by omega)
      by_cases hpos : lp > 0
      · have hle0 : ¬ (Int64.ofNat lp ≤ (0 : I64)) := by
          rw [int64_le_iff, hlpI]; change ¬ ((lp : Int) ≤ 0); omega
        have hposD : decide (lp > 0) = true := decide_eq_true hpos
        have hRP : strings_has_suffix t (#[(41 : U8)] : OdinString) = Result.ok (hasSuffixSpec t sRParen) :=
          strings_has_suffix_exact t sRParen htSz (by decide)
        simp only [hle0, hposD, Bool.true_and, ↓reduceIte, hRP, result_bind_ok]
        cases hsuf : hasSuffixSpec t sRParen
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_and, Bool.false_eq_true, result_pure, result_bind_ok]
        · have ⟨hposT, hgetLast⟩ := hasSuffix_sRParen_last t hsuf
          have hlpLtLast : lp < t.size - 1 := by
            by_cases heq : lp = t.size - 1
            · subst heq
              rw [hgetLp] at hgetLast
              exact absurd hgetLast (by decide)
            · omega
          simp only [Bool.not_true, Bool.true_and]
          rw [result_pure, result_bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsubName := sliceSub_ok_toInt t (0 : I64) (Int64.ofNat lp) 0 lp rfl hlpI (Nat.zero_le _) (by omega)
          rw [hsubName, result_bind_ok, extractBytes_eq_extract,
            is_aggregate_name_exact _ (isAscii_trimSpace (isAscii_extract htAscii 0 lp)), result_bind_ok]
          cases hagg : expectedIsAggregateName (odinStringTrimSpace (t.extract 0 lp))
          · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, result_pure, result_bind_ok]
          · simp only [Bool.not_true, ↓reduceIte]
            rw [result_pure, result_bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hlpAdd : (Int64.ofNat lp + (1 : I64)).toInt = ((lp + 1 : Nat) : Int) := by
              have hEq : Int64.ofNat lp = Int64.ofInt (lp : Int) := by
                apply Int64.toInt_inj.mp
                rw [hlpI, int64_toInt_ofInt_nat (by omega)]
              have h1 : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := rfl
              rw [hEq, h1, int64_add_nat (by omega), int64_toInt_ofInt_nat (by omega)]
            have htSub1 : (Int64.ofInt (t.size : Int) - (1 : I64)).toInt = ((t.size - 1 : Nat) : Int) := by
              have h1 : (1 : I64) = Int64.ofInt (1 : Nat) := rfl
              rw [h1]
              exact int64_sub_nat (by omega) htSz
            have hsubInner := sliceSub_ok_toInt t (Int64.ofNat lp + (1 : I64))
              (Int64.ofInt (t.size : Int) - (1 : I64)) (lp + 1) (t.size - 1)
              hlpAdd htSub1 (by omega) (by omega)
            have hInnerTrimSz : ((odinStringTrimSpace (t.extract (lp + 1) (t.size - 1))).size : Int) ≤ i64MaxInt := by
              have h1 := trimSpace_size_le (t.extract (lp + 1) (t.size - 1))
              have h2 : (t.extract (lp + 1) (t.size - 1)).size ≤ t.size := by simp [Array.size_extract]; omega
              omega
            rw [sliceLen_ok t htSz, result_bind_ok, hsubInner, result_bind_ok,
              sliceLen_ok _ hInnerTrimSz, result_bind_ok, extractBytes_eq_extract]
            by_cases hInner0 : (odinStringTrimSpace (t.extract (lp + 1) (t.size - 1))).size = 0
            · have h0I : (Int64.ofInt ((odinStringTrimSpace (t.extract (lp + 1) (t.size - 1))).size : Int) == (0 : I64)) = true := by
                rw [hInner0]; rfl
              have h0N : ((odinStringTrimSpace (t.extract (lp + 1) (t.size - 1))).size == 0) = true := by
                rw [hInner0]; rfl
              simp only [h0I, h0N, ↓reduceIte]
            · have h0I : (Int64.ofInt ((odinStringTrimSpace (t.extract (lp + 1) (t.size - 1))).size : Int) == (0 : I64)) = false := by
                apply beq_false_of_ne
                intro heq
                have hti := congrArg Int64.toInt heq
                rw [int64_toInt_ofInt_nat hInnerTrimSz] at hti
                have h0 : (0 : I64).toInt = 0 := rfl
                omega
              have h0N : ((odinStringTrimSpace (t.extract (lp + 1) (t.size - 1))).size == 0) = false :=
                beq_false_of_ne hInner0
              simp only [h0I, h0N, Bool.false_eq_true, ↓reduceIte, result_bind_ok]
              unfold rangeLoop
              by_cases hltLoop : (lp + 1) < (t.size - 1)
              · have hltI : (Int64.ofNat lp + (1 : I64)).toInt < (Int64.ofInt (t.size : Int) - (1 : I64)).toInt := by
                  rw [hlpAdd, htSub1]; omega
                simp only [hltI, ↓reduceIte]
                have hsubLoop : ((Int64.ofInt (t.size : Int) - (1 : I64)).toInt - (Int64.ofNat lp + (1 : I64)).toInt).toNat =
                    t.size - 1 - (lp + 1) := by
                  rw [hlpAdd, htSub1]; omega
                rw [hsubLoop, hlpAdd]
                exact agg_paren_loop_exact t (Int64.ofNat lp) htSz (lp + 1) (t.size - 1 - (lp + 1)) 1
                  (by omega) (by omega) (by omega)
              · have hnotLtI : ¬ ((Int64.ofNat lp + (1 : I64)).toInt < (Int64.ofInt (t.size : Int) - (1 : I64)).toInt) := by
                  rw [hlpAdd, htSub1]; omega
                have hrem0 : t.size - 1 - (lp + 1) = 0 := by omega
                simp only [hnotLtI, ↓reduceIte, hrem0, aggParenScanAux, result_bind_ok, result_pure]
                rfl
      · have hle0 : Int64.ofNat lp ≤ (0 : I64) := by
          rw [int64_le_iff, hlpI]; change (lp : Int) ≤ 0; omega
        have hposD : decide (lp > 0) = false := decide_eq_false hpos
        simp only [hle0, hposD, Bool.false_and, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
  refine ⟨hex, ?_⟩
  rw [hex strCompoundAgg (isAscii_of_toList_all _ (by decide)) (by decide),
      hex strCountEmpty (isAscii_of_toList_all _ (by decide)) (by decide),
      hex strLeadSpCount (isAscii_of_toList_all _ (by decide)) (by decide),
      hex strInnerSpCount (isAscii_of_toList_all _ (by decide)) (by decide),
      hex strTrailSpCount (isAscii_of_toList_all _ (by decide)) (by decide)]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Exact universal specification of `parse_select.odin:window_keyword`, ASCII case-insensitivity,
    disjointness from `is_aggregate_name`, and concrete SQL:2011 frame-keyword omission bug witnesses
    (`"EXCLUDE"`, `"TIES"`, `"OTHERS"`, `"NO"` return `false`). -/
theorem window_keyword_exact_and_gaps :
    (∀ (s : OdinString), isAsciiStr s →
      window_keyword s = Result.ok (expectedWindowKeyword s)) ∧
    (∀ (u v : OdinString), isAsciiStr u → isAsciiStr v → asciiEqualFold u v = true →
      window_keyword u = window_keyword v) ∧
    (∀ (s : OdinString), isAsciiStr s →
      is_aggregate_name s = Result.ok true → window_keyword s = Result.ok false) ∧
    (window_keyword strEXCLUDE = Result.ok false ∧
      window_keyword strTIES = Result.ok false ∧
      window_keyword strOTHERS = Result.ok false ∧
      window_keyword strNO = Result.ok false) := by
  have hex : ∀ (s : OdinString), isAsciiStr s →
      window_keyword s = Result.ok (expectedWindowKeyword s) := by
    intro s hs
    unfold window_keyword expectedWindowKeyword
    rw [odinStringToUpper_ascii hs, result_bind_ok]
    generalize asciiToUpperStr s = u
    cases h : (u == #[80, 65, 82, 84, 73, 84, 73, 79, 78] ||
      u == #[66, 89] || u == #[79, 82, 68, 69, 82] || u == #[65, 83, 67] ||
      u == #[68, 69, 83, 67] || u == #[82, 79, 87, 83] || u == #[82, 65, 78, 71, 69] ||
      u == #[71, 82, 79, 85, 80, 83] || u == #[66, 69, 84, 87, 69, 69, 78] ||
      u == #[85, 78, 66, 79, 85, 78, 68, 69, 68] || u == #[80, 82, 69, 67, 69, 68, 73, 78, 71] ||
      u == #[70, 79, 76, 76, 79, 87, 73, 78, 71] || u == #[67, 85, 82, 82, 69, 78, 84] ||
      u == #[82, 79, 87] || u == #[78, 85, 76, 76, 83] || u == #[70, 73, 82, 83, 84] ||
      u == #[76, 65, 83, 84]) <;> simp [h, result_pure]
  refine ⟨hex, ?_, ?_, ?_⟩
  · intro u v hu hv hfold
    rw [hex u hu, hex v hv]
    congr 1
    unfold expectedWindowKeyword
    rw [asciiToUpperStr_eq_of_equalFold u v hfold]
  · intro s hs hagg
    rw [is_aggregate_name_exact s hs] at hagg
    have hagg' := Result.ok.inj hagg
    unfold expectedIsAggregateName at hagg'
    rw [hex s hs]
    congr 1
    unfold expectedWindowKeyword
    simp only [Bool.or_eq_true] at hagg'
    rcases hagg' with (((h | h) | h) | h) | h
    · rw [asciiToUpperStr_eq_of_equalFold s sCOUNT h]; decide
    · rw [asciiToUpperStr_eq_of_equalFold s sSUM h]; decide
    · rw [asciiToUpperStr_eq_of_equalFold s sMIN h]; decide
    · rw [asciiToUpperStr_eq_of_equalFold s sMAX h]; decide
    · rw [asciiToUpperStr_eq_of_equalFold s sAVG h]; decide
  · rw [hex strEXCLUDE (isAscii_of_toList_all _ (by decide)),
        hex strTIES (isAscii_of_toList_all _ (by decide)),
        hex strOTHERS (isAscii_of_toList_all _ (by decide)),
        hex strNO (isAscii_of_toList_all _ (by decide))]
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exact universal specification of `shared.odin:is_all_digits`, plus universal disjointness
    proving every all-digits string is REJECTED by patched `simple_column` (eliminating the
    Stage 23 numeric-literal-as-column bug). -/
theorem is_all_digits_exact (s : OdinString) (hsz : (s.size : Int) ≤ i64MaxInt) :
    is_all_digits s = Result.ok (expectedIsAllDigits s) ∧
    (is_all_digits s = Result.ok true → simple_column s = Result.ok false) := by
  have hex : is_all_digits s = Result.ok (expectedIsAllDigits s) := by
    unfold is_all_digits expectedIsAllDigits
    rw [sliceLen_ok s hsz, result_bind_ok]
    by_cases h0 : s.size = 0
    · simp [h0, result_pure]
    · have h0I : (Int64.ofInt (s.size : Int) == (0 : I64)) = false := by
        apply beq_false_of_ne
        intro heq
        have hti := congrArg Int64.toInt heq
        rw [int64_toInt_ofInt_nat hsz] at hti
        change (s.size : Int) = 0 at hti
        omega
      have hne : (s.size != 0) = true := by simp [bne, beq_false_of_ne h0]
      simp only [h0I, Bool.false_eq_true, ↓reduceIte, hne, Bool.true_and, result_bind_ok]
      unfold rangeLoop
      have hlt : ((0 : I64).toInt < (Int64.ofInt (s.size : Int)).toInt) := by
        rw [int64_toInt_ofInt_nat hsz]; change (0 : Int) < (s.size : Int); omega
      simp only [hlt, ↓reduceIte]
      have hsub : ((Int64.ofInt (s.size : Int)).toInt - (0 : I64).toInt).toNat = s.size := by
        rw [int64_toInt_ofInt_nat hsz]; change ((s.size : Int) - 0).toNat = s.size; omega
      have hzero : (0 : I64).toInt = (0 : Nat) := rfl
      rw [hsub, hzero]
      exact is_all_digits_loop_exact s hsz 0 s.size (by omega)
  refine ⟨hex, ?_⟩
  intro hdig
  rw [hex] at hdig
  have hval := Result.ok.inj hdig
  unfold expectedIsAllDigits at hval
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hval
  rw [simple_column_exact_and_bugfixes.1 s hsz]
  congr 1
  unfold expectedSimpleColumn
  have hne : (s.size != 0) = true := bne_iff_ne.mpr hval.1
  simp only [hne, Bool.true_and]
  cases hlist : s.toList with
  | nil =>
    have hsz0 : s.size = 0 := by rw [← Array.length_toList, hlist]; rfl
    exact absurd hsz0 hval.1
  | cons c rest =>
    have hd : isDigitByte c = true := by
      rw [hlist, List.all_cons, Bool.and_eq_true] at hval
      exact hval.2.1
    unfold isDigitByte at hd
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hd
    have hhd1 : ¬ (c < (48 : U8)) := hd.1
    have hhd2 : ¬ (c > (57 : U8)) := hd.2
    rw [UInt8.lt_iff_toNat_lt] at hhd1
    change ¬ ((57 : U8) < c) at hhd2
    rw [UInt8.lt_iff_toNat_lt] at hhd2
    have h48 : (48 : U8).toNat = 48 := rfl
    have h57 : (57 : U8).toNat = 57 := rfl
    have hc46 : (c == (46 : U8)) = false := by
      apply beq_false_of_ne; intro heq; subst heq; exact hhd1 (by decide)
    have halpha : isIdentStartByte c = false := by
      unfold isIdentStartByte
      have h1 : ¬ ((97 : U8) ≤ c) := by rw [UInt8.le_iff_toNat_le]; have : (97 : U8).toNat = 97 := rfl; omega
      have h2 : ¬ ((65 : U8) ≤ c) := by rw [UInt8.le_iff_toNat_le]; have : (65 : U8).toNat = 65 := rfl; omega
      have h3 : c ≠ (95 : U8) := by intro heq; subst heq; exact hhd2 (by decide)
      simp [h1, h2, beq_false_of_ne h3]
    unfold simpleColList
    simp [hc46, halpha]

/-- Exact case-insensitive first-match specification of patched `shared.odin:window_for`,
    plus fix-correctness witness proving `alias = "RN"` now matches `col = "rn"`. -/
theorem window_for_exact_and_case_fix :
    (∀ (windows : OdinSlice Window_Def) (col : OdinString),
      (windows.size : Int) ≤ i64MaxInt →
      isAsciiStr col →
      (∀ j (hj : j < windows.size), isAsciiStr (windows[j]'hj).alias) →
      window_for windows col = Result.ok (expectedWindowFor windows col)) ∧
    (window_for #[winRN] strRN = Result.ok (winRN, true) ∧
      window_for #[winRN] strRnLo = Result.ok (winRN, true)) := by
  have hex : ∀ (windows : OdinSlice Window_Def) (col : OdinString),
      (windows.size : Int) ≤ i64MaxInt →
      isAsciiStr col →
      (∀ j (hj : j < windows.size), isAsciiStr (windows[j]'hj).alias) →
      window_for windows col = Result.ok (expectedWindowFor windows col) := by
    intro windows col hsz hcol hwin
    unfold window_for expectedWindowFor sliceLoop
    have hgt : ¬ ((windows.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte]
    exact window_for_loop_exact windows col 0 hcol hwin
  refine ⟨hex, ?_⟩
  have hwinAscii : ∀ j (hj : j < (#[winRN] : OdinSlice Window_Def).size),
      isAsciiStr ((#[winRN] : OdinSlice Window_Def)[j]'hj).alias := by
    intro j hj
    have hj0 : j = 0 := by have : (#[winRN] : OdinSlice Window_Def).size = 1 := rfl; omega
    subst hj0
    exact isAscii_of_toList_all strRN (by decide)
  rw [hex #[winRN] strRN (by change (1 : Int) ≤ i64MaxInt; decide) (isAscii_of_toList_all _ (by decide)) hwinAscii,
      hex #[winRN] strRnLo (by change (1 : Int) ≤ i64MaxInt; decide) (isAscii_of_toList_all _ (by decide)) hwinAscii]
  exact ⟨by decide, by decide⟩

/-- Exact universal specification and universal per-dialect idempotence of `shared.odin:func_name`,
    exact universal specification of `shared.odin:call_text_name`, plus concrete edge-case witnesses
    (`" LENGTH(x)"` leading space unrewritten on MySQL, `"STRLEN(x)"` unrewritten on DuckDB). -/
theorem func_name_and_call_text_name_exact :
    (∀ (name : OdinString) (d : dialect_Dialect), isAsciiStr name →
      func_name name d = Result.ok (expectedFuncName name d)) ∧
    (∀ (name : OdinString) (d : dialect_Dialect), isAsciiStr name →
      func_name (expectedFuncName name d) d = Result.ok (expectedFuncName name d)) ∧
    (∀ (text : OdinString) (d : dialect_Dialect),
      isAsciiStr text → (text.size : Int) ≤ i64MaxInt →
      ((expectedCallTextName text d).size : Int) ≤ i64MaxInt →
      call_text_name text d = Result.ok (expectedCallTextName text d)) ∧
    (call_text_name strLeadSpLengthX .MYSQL = Result.ok strLeadSpLengthX ∧
      call_text_name strStrlenX .DUCKDB = Result.ok strStrlenX) := by
  have hidemp : ∀ (name : OdinString) (d : dialect_Dialect), isAsciiStr name →
      func_name (expectedFuncName name d) d = Result.ok (expectedFuncName name d) := by
    intro name d h
    rw [func_name_eval _ d (expectedFuncName_isAscii name d h)]
    congr 1
    unfold expectedFuncName
    by_cases h1 : (asciiToUpperStr name == sLENGTH || asciiToUpperStr name == sSTRLEN) = true
    · simp only [h1, ↓reduceIte]
      cases d <;> dsimp only
      · exact of_decide_eq_true (rfl : decide (expectedFuncName sLENGTH .SQLITE = sLENGTH) = true)
      · simp [h1]
      · exact of_decide_eq_true (rfl : decide (expectedFuncName sLENGTH .POSTGRES = sLENGTH) = true)
      · exact of_decide_eq_true (rfl : decide (expectedFuncName sCHAR_LENGTH .MYSQL = sCHAR_LENGTH) = true)
      · exact of_decide_eq_true (rfl : decide (expectedFuncName sLengthUTF8 .CLICKHOUSE = sLengthUTF8) = true)
    · simp only [h1]
      by_cases h2 : (asciiToUpperStr name == sSUBSTR || asciiToUpperStr name == sSUBSTRING) = true
      · simp only [h2, ↓reduceIte]
        cases d <;> dsimp only <;> first
          | exact of_decide_eq_true (rfl : decide (expectedFuncName sSubstringUTF8 .CLICKHOUSE = sSubstringUTF8) = true)
          | simp [h1, h2]
      · simp only [h2]
        by_cases h3 : (asciiToUpperStr name == sJSON_OBJECT) = true
        · simp only [h3, ↓reduceIte]
          cases d <;> dsimp only <;> first
            | exact of_decide_eq_true (rfl : decide (expectedFuncName sJsonBuildObject .POSTGRES = sJsonBuildObject) = true)
            | simp [h1, h2, h3]
        · simp only [h3]
          by_cases h4 : (asciiToUpperStr name == sJSON_ARRAY) = true
          · simp only [h4, ↓reduceIte]
            cases d <;> dsimp only <;> first
              | exact of_decide_eq_true (rfl : decide (expectedFuncName sJsonBuildArray .POSTGRES = sJsonBuildArray) = true)
              | simp [h1, h2, h3, h4]
          · simp only [h4]
            by_cases h5 : (asciiToUpperStr name == sJSON_AGG) = true
            · simp only [h5, ↓reduceIte]
              cases d <;> dsimp only <;> first
                | exact of_decide_eq_true (rfl : decide (expectedFuncName sJsonGroupArray .SQLITE = sJsonGroupArray) = true)
                | exact of_decide_eq_true (rfl : decide (expectedFuncName sJsonGroupArray .DUCKDB = sJsonGroupArray) = true)
                | exact of_decide_eq_true (rfl : decide (expectedFuncName sJSON_ARRAYAGG .MYSQL = sJSON_ARRAYAGG) = true)
                | simp [h1, h2, h3, h4, h5]
            · simp [h1, h2, h3, h4, h5]
  have hcall : ∀ (text : OdinString) (d : dialect_Dialect),
      isAsciiStr text → (text.size : Int) ≤ i64MaxInt →
      ((expectedCallTextName text d).size : Int) ≤ i64MaxInt →
      call_text_name text d = Result.ok (expectedCallTextName text d) := by
    intro text d htext hsz hres
    unfold call_text_name expectedCallTextName
    change (do
      let lp ← odinStringIndex text sLParen
      if lp ≤ (0 : I64) then pure text
      else do
        let mapped ← func_name (← sliceSub text (0 : I64) lp) d
        if mapped == (← sliceSub text (0 : I64) lp) then pure text
        else tcat #[mapped, ← sliceSub text lp (← sliceLen text)]) = _
    rw [odinStringIndex_eq text sLParen hsz, result_bind_ok]
    cases hidx : firstSubIndex text sLParen with
    | none =>
      have hle : (-1 : I64) ≤ (0 : I64) := by decide
      simp [hle, result_pure]
    | some lp =>
      have hbd := firstSubIndex_bounds text sLParen lp hidx
      have hlpSz : sLParen.size = 1 := rfl
      have hlpI : (Int64.ofNat lp).toInt = (lp : Int) := int64_toInt_ofNat (by omega)
      by_cases h0 : lp = 0
      · subst h0
        simp [result_pure]
      · have hle : ¬ (Int64.ofNat lp ≤ (0 : I64)) := by
          rw [int64_le_iff, hlpI]; change ¬ ((lp : Int) ≤ 0); omega
        have h0b : (lp == 0) = false := beq_false_of_ne h0
        simp only [hle, h0b, Bool.false_eq_true, ↓reduceIte]
        have hsubP := sliceSub_ok_toInt text (0 : I64) (Int64.ofNat lp) 0 lp rfl hlpI (Nat.zero_le _) (by omega)
        have hsubS := sliceSub_ok_toInt text (Int64.ofNat lp) (Int64.ofInt (text.size : Int)) lp text.size
          hlpI (int64_toInt_ofInt_nat hsz) (by omega) (Nat.le_refl _)
        rw [hsubP, result_bind_ok, func_name_eval _ d (isAscii_extract htext 0 lp), result_bind_ok]
        simp only [result_bind_ok, extractBytes_eq_extract]
        cases hsame : (expectedFuncName (text.extract 0 lp) d == text.extract 0 lp)
        · simp only [Bool.false_eq_true, ↓reduceIte, sliceLen_ok text hsz, result_bind_ok, hsubS]
          have hres' : ((expectedFuncName (text.extract 0 lp) d ++ text.extract lp text.size).size : Int) ≤ i64MaxInt := by
            unfold expectedCallTextName at hres
            simp only [hidx, h0b, extractBytes_eq_extract, hsame, Bool.false_eq_true, ↓reduceIte] at hres
            exact hres
          rw [tcat2_ok _ _ hres']
        · simp [result_pure]
  refine ⟨func_name_eval, hidemp, hcall, ?_⟩
  rw [hcall strLeadSpLengthX .MYSQL (isAscii_of_toList_all _ (by decide)) (by decide) (by decide),
      hcall strStrlenX .DUCKDB (isAscii_of_toList_all _ (by decide)) (by decide) (by decide)]
  exact ⟨by decide, by decide⟩

/-- Exhaustive total specification of `shared.odin:binary_op` across all 38 `uop_Expr_Kind` variants:
    UB-free, non-empty output on every variant, exact 14 SQL binary operators and `"?"` fallback. -/
theorem binary_op_exact_and_total (k : uop_Expr_Kind) :
    binary_op k = Result.ok (expectedBinaryOp k) ∧
    (expectedBinaryOp k).size > 0 := by
  cases k <;> exact ⟨by decide, by decide⟩

end TinyQueryVerified.Stage23ParseSelectProof
