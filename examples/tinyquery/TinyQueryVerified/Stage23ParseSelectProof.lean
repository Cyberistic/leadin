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

/-! ## `split_order_parts` and `split_order_suffix` Helpers -/

private theorem trim_ci_exact (body tail : OdinString)
    (hbody : isAsciiStr body) (htail : isAsciiStr tail)
    (hszB : (body.size : Int) ≤ i64MaxInt) (hszT : (tail.size : Int) ≤ i64MaxInt) :
    split_order_parts__trim_ci body tail = Result.ok (trimCiSpec body tail) := by
  unfold split_order_parts__trim_ci trimCiSpec eq_ci
  rw [sliceLen_ok body hszB, sliceLen_ok tail hszT]
  simp only [result_bind_ok]
  by_cases hge : body.size ≥ tail.size
  · have hgeI : Int64.ofInt (body.size : Int) ≥ Int64.ofInt (tail.size : Int) := by
      rw [int64_ge_iff, int64_toInt_ofInt_nat hszB, int64_toInt_ofInt_nat hszT]
      omega
    have hsub := int64_sub_nat hge hszB
    have hlo := int64_toInt_ofInt_nat hszB
    have hsub1 := sliceSub_ok_toInt body (Int64.ofInt (body.size : Int) - Int64.ofInt (tail.size : Int))
      (Int64.ofInt (body.size : Int)) (body.size - tail.size) body.size hsub hlo (by omega) (Nat.le_refl _)
    have hsub2 := sliceSub_ok_toInt body (0 : I64)
      (Int64.ofInt (body.size : Int) - Int64.ofInt (tail.size : Int)) 0 (body.size - tail.size)
      rfl hsub (Nat.zero_le _) (by omega)
    have hfold := odinStringEqualFold_ascii (isAscii_extract hbody (body.size - tail.size) body.size) htail
    simp only [hgeI, ↓reduceIte, result_bind_ok,
      hsub1, hfold, result_pure, extractBytes_eq_extract]
    have hgeD : decide (body.size ≥ tail.size) = true := decide_eq_true hge
    simp only [hgeD, Bool.true_and]
    cases hm : asciiEqualFold (body.extract (body.size - tail.size) body.size) tail
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, hsub2, result_bind_ok]
  · have hgeI : ¬ (Int64.ofInt (body.size : Int) ≥ Int64.ofInt (tail.size : Int)) := by
      rw [int64_ge_iff, int64_toInt_ofInt_nat hszB, int64_toInt_ofInt_nat hszT]
      omega
    have hgeD : decide (body.size ≥ tail.size) = false := decide_eq_false hge
    simp only [hgeI, hgeD, Bool.false_and, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]

private theorem trimCiSpec_prefix (body tail : OdinString) :
    (trimCiSpec body tail).1.size ≤ body.size ∧
    (trimCiSpec body tail).1 = body.extract 0 (trimCiSpec body tail).1.size := by
  unfold trimCiSpec
  simp only [extractBytes_eq_extract]
  split
  · rename_i h
    have hge : body.size ≥ tail.size := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1
    have hsz : (body.extract 0 (body.size - tail.size)).size = body.size - tail.size := by
      simp only [Array.size_extract, Nat.sub_zero]
      exact Nat.min_eq_left (Nat.sub_le _ _)
    exact ⟨by rw [hsz]; omega, by rw [hsz]⟩
  · refine ⟨Nat.le_refl _, ?_⟩
    apply Array.toList_inj.mp
    simp

private theorem trimCiSpec_isAscii {body tail : OdinString} (h : isAsciiStr body) :
    isAsciiStr (trimCiSpec body tail).1 := by
  rw [(trimCiSpec_prefix body tail).2]
  exact isAscii_extract h 0 _

private theorem trimCiSpec_size_le (body tail : OdinString) :
    (trimCiSpec body tail).1.size ≤ body.size :=
  (trimCiSpec_prefix body tail).1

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
  have h1 := trim_ci_exact s sSpNullsFirst hs isAscii_sSpNullsFirst hsz (by decide)
  have h2 := trim_ci_exact s sSpNullsLast hs isAscii_sSpNullsLast hsz (by decide)
  dsimp only
  change (do
    let __tup_2 ← split_order_parts__trim_ci s sSpNullsFirst
    let (col, nulls) ←
      if __tup_2.2 then pure (__tup_2.1, sFirst)
      else do
        let __tup_5 ← split_order_parts__trim_ci s sSpNullsLast
        if __tup_5.2 then pure (__tup_5.1, sLast)
        else pure (s, (#[] : OdinString))
    let __tup_8 ← split_order_parts__trim_ci col sSpDesc
    if __tup_8.2 then pure (__tup_8.1, sDesc, nulls)
    else do
      let __tup_13 ← split_order_parts__trim_ci col sSpAsc
      if __tup_13.2 then pure (__tup_13.1, sAsc, nulls)
      else pure (col, (#[] : OdinString), nulls)) = _
  rw [h1, result_bind_ok]
  cases hok1 : (trimCiSpec s sSpNullsFirst).2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h2, result_bind_ok]
    cases hok2 : (trimCiSpec s sSpNullsLast).2
    · simp only [Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
      have h3 := trim_ci_exact s sSpDesc hs isAscii_sSpDesc hsz (by decide)
      have h4 := trim_ci_exact s sSpAsc hs isAscii_sSpAsc hsz (by decide)
      rw [h3, result_bind_ok]
      cases hok3 : (trimCiSpec s sSpDesc).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h4, result_bind_ok]
        cases hok4 : (trimCiSpec s sSpAsc).2 <;> simp
      · simp
    · simp only [↓reduceIte, result_pure, result_bind_ok]
      have hc1A := trimCiSpec_isAscii (tail := sSpNullsLast) hs
      have hc1S : ((trimCiSpec s sSpNullsLast).1.size : Int) ≤ i64MaxInt := by
        have := trimCiSpec_size_le s sSpNullsLast; omega
      have h3 := trim_ci_exact (trimCiSpec s sSpNullsLast).1 sSpDesc hc1A isAscii_sSpDesc hc1S (by decide)
      have h4 := trim_ci_exact (trimCiSpec s sSpNullsLast).1 sSpAsc hc1A isAscii_sSpAsc hc1S (by decide)
      rw [h3, result_bind_ok]
      cases hok3 : (trimCiSpec (trimCiSpec s sSpNullsLast).1 sSpDesc).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h4, result_bind_ok]
        cases hok4 : (trimCiSpec (trimCiSpec s sSpNullsLast).1 sSpAsc).2 <;> simp
      · simp
  · simp only [↓reduceIte, result_pure, result_bind_ok]
    have hc1A := trimCiSpec_isAscii (tail := sSpNullsFirst) hs
    have hc1S : ((trimCiSpec s sSpNullsFirst).1.size : Int) ≤ i64MaxInt := by
      have := trimCiSpec_size_le s sSpNullsFirst; omega
    have h3 := trim_ci_exact (trimCiSpec s sSpNullsFirst).1 sSpDesc hc1A isAscii_sSpDesc hc1S (by decide)
    have h4 := trim_ci_exact (trimCiSpec s sSpNullsFirst).1 sSpAsc hc1A isAscii_sSpAsc hc1S (by decide)
    rw [h3, result_bind_ok]
    cases hok3 : (trimCiSpec (trimCiSpec s sSpNullsFirst).1 sSpDesc).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h4, result_bind_ok]
      cases hok4 : (trimCiSpec (trimCiSpec s sSpNullsFirst).1 sSpAsc).2 <;> simp
    · simp

private theorem expectedSplitOrderParts_prefix (s : OdinString) :
    (expectedSplitOrderParts s).1.size ≤ s.size ∧
    (expectedSplitOrderParts s).1 = s.extract 0 (expectedSplitOrderParts s).1.size := by
  unfold expectedSplitOrderParts
  have step : ∀ (c1 : OdinString), c1.size ≤ s.size → c1 = s.extract 0 c1.size →
      let (col2, _) :=
        let (b, ok) := trimCiSpec c1 sSpDesc
        if ok then (b, sDesc)
        else
          let (b2, ok2) := trimCiSpec c1 sSpAsc
          if ok2 then (b2, sAsc) else (c1, #[])
      col2.size ≤ s.size ∧ col2 = s.extract 0 col2.size := by
    intro c1 hle heq
    dsimp only
    split
    · have ⟨h1, h2⟩ := trimCiSpec_prefix c1 sSpDesc
      refine ⟨Nat.le_trans h1 hle, ?_⟩
      have hsub := extract_extract_zero s (trimCiSpec c1 sSpDesc).1.size c1.size h1
      rw [← heq, ← h2] at hsub
      exact hsub
    · split
      · have ⟨h1, h2⟩ := trimCiSpec_prefix c1 sSpAsc
        refine ⟨Nat.le_trans h1 hle, ?_⟩
        have hsub := extract_extract_zero s (trimCiSpec c1 sSpAsc).1.size c1.size h1
        rw [← heq, ← h2] at hsub
        exact hsub
      · exact ⟨hle, heq⟩
  dsimp only
  split
  · have ⟨h1, h2⟩ := trimCiSpec_prefix s sSpNullsFirst
    exact step _ h1 h2
  · split
    · have ⟨h1, h2⟩ := trimCiSpec_prefix s sSpNullsLast
      exact step _ h1 h2
    · refine step s (Nat.le_refl _) ?_
      apply Array.toList_inj.mp; simp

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

private theorem simple_column_loop_exact (s : OdinString) (idx : Nat) :
    (do
      match ← sliceLoopAux s idx ()
        (fun (c : U8) (__idx_21 : I64) (__bst_22 : Unit) => do
          if (!(isSimpleColByte c)) then do
            return LoopStep.ret false
          return LoopStep.cont ()) with
      | .ret __lret_23 => return __lret_23
      | .done _ => pure ()
      return true) =
    Result.ok ((s.toList.drop idx).all isSimpleColByte) := by
  unfold sliceLoopAux
  split
  · rename_i h
    have hdrop : s.toList.drop idx = (s[idx]'h) :: s.toList.drop (idx + 1) := by
      have hlt : idx < s.toList.length := by simpa [Array.length_toList] using h
      rw [List.drop_eq_getElem_cons hlt]; simp
    rw [hdrop, List.all_cons]
    cases hc : isSimpleColByte (s[idx]'h)
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_and, result_pure, result_bind_ok]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, result_pure, result_bind_ok]
      exact simple_column_loop_exact s (idx + 1)
  · rename_i h
    have hge : s.toList.length ≤ idx := by simp only [Array.length_toList]; omega
    rw [List.drop_eq_nil_of_le hge]; rfl
termination_by s.size - idx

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

private theorem window_for_loop_exact (windows : OdinSlice Window_Def) (col : OdinString) (idx : Nat) :
    (do
      match ← sliceLoopAux windows idx ()
        (fun (w : Window_Def) (__idx_31 : I64) (__bst_32 : Unit) => do
          if (w.alias == col) then do
            return LoopStep.ret (w, true)
          return LoopStep.cont ()) with
      | .ret __lret_33 => return __lret_33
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
    cases heq : ((windows[idx]'h).alias == col)
    · simp only [Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
      exact window_for_loop_exact windows col (idx + 1)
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
    generalize (if (trimCiSpec s sSpNullsFirst).2 = true then ((trimCiSpec s sSpNullsFirst).1, sFirst)
      else if (trimCiSpec s sSpNullsLast).2 = true then ((trimCiSpec s sSpNullsLast).1, sLast)
      else (s, #[])) = p1
    cases (trimCiSpec p1.1 sSpDesc).2 <;> simp
    cases (trimCiSpec p1.1 sSpAsc).2 <;> simp
  · unfold expectedSplitOrderParts
    dsimp only
    cases (trimCiSpec s sSpNullsFirst).2 <;> simp
    cases (trimCiSpec s sSpNullsLast).2 <;> simp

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
    `split_order_suffix body = .ok (body, #[])` iff `hasOrderSuffix body = false`,
    together with a concrete stacked-suffix counterexample (`"x ASC DESC"`) proving
    `split_order_suffix` is NOT unconditionally idempotent on `body`. -/
theorem split_order_suffix_idempotent_iff :
    (∀ (body : OdinString), isAsciiStr body → (body.size : Int) ≤ i64MaxInt →
      (split_order_suffix body = Result.ok (body, #[]) ↔ hasOrderSuffix body = false)) ∧
    (split_order_suffix strXAscDesc = Result.ok (strXAsc, sSpDesc) ∧
      split_order_suffix strXAsc = Result.ok (strX, sSpAsc) ∧
      split_order_suffix strXAsc ≠ Result.ok (strXAsc, #[])) := by
  have hiff : ∀ (body : OdinString), isAsciiStr body → (body.size : Int) ≤ i64MaxInt →
      (split_order_suffix body = Result.ok (body, #[]) ↔ hasOrderSuffix body = false) := by
    intro body hb hsz
    have hex := (split_order_suffix_exact_and_reconstruct body hb hsz).1
    rw [hex]
    constructor
    · intro h
      have hpair := Result.ok.inj h
      have hbEq : (expectedSplitOrderSuffix body).1 = body := congrArg Prod.fst hpair
      unfold expectedSplitOrderSuffix expectedSplitOrderParts at hbEq
      unfold hasOrderSuffix
      dsimp only at hbEq
      have htrimStrict : ∀ (s t : OdinString), t.size > 0 → (trimCiSpec s t).2 = true → (trimCiSpec s t).1.size < s.size := by
        intro s t ht hok
        unfold trimCiSpec at hok ⊢
        simp only [extractBytes_eq_extract] at hok ⊢
        split at hok
        · rename_i hc
          have hge : s.size ≥ t.size := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1
          simp only [hc, ↓reduceIte, Array.size_extract]; omega
        · cases hok
      cases hnf : (trimCiSpec body sSpNullsFirst).2
      · cases hnl : (trimCiSpec body sSpNullsLast).2
        · cases hd : (trimCiSpec body sSpDesc).2
          · cases ha : (trimCiSpec body sSpAsc).2
            · rfl
            · simp only [hnf, hnl, hd, ha, Bool.false_eq_true, ↓reduceIte] at hbEq
              have hlt := htrimStrict body sSpAsc (by decide) ha
              rw [hbEq] at hlt; omega
          · simp only [hnf, hnl, hd, Bool.false_eq_true, ↓reduceIte] at hbEq
            have hlt := htrimStrict body sSpDesc (by decide) hd
            rw [hbEq] at hlt; omega
        · simp only [hnf, hnl, Bool.false_eq_true, ↓reduceIte] at hbEq
          have hlt1 := htrimStrict body sSpNullsLast (by decide) hnl
          have hle2 : (expectedSplitOrderParts body).1.size ≤ (trimCiSpec body sSpNullsLast).1.size := by
            unfold expectedSplitOrderParts
            simp only [hnf, hnl, Bool.false_eq_true, ↓reduceIte]
            split
            · exact trimCiSpec_size_le _ sSpDesc
            · split
              · exact trimCiSpec_size_le _ sSpAsc
              · exact Nat.le_refl _
          have hlt2 : (expectedSplitOrderParts body).1.size < body.size := by omega
          unfold expectedSplitOrderParts at hlt2
          simp only [hnf, hnl, Bool.false_eq_true, ↓reduceIte] at hlt2
          rw [hbEq] at hlt2; omega
      · simp only [hnf, ↓reduceIte] at hbEq
        have hlt1 := htrimStrict body sSpNullsFirst (by decide) hnf
        have hle2 : (expectedSplitOrderParts body).1.size ≤ (trimCiSpec body sSpNullsFirst).1.size := by
          unfold expectedSplitOrderParts
          simp only [hnf, ↓reduceIte]
          split
          · exact trimCiSpec_size_le _ sSpDesc
          · split
            · exact trimCiSpec_size_le _ sSpAsc
            · exact Nat.le_refl _
        have hlt2 : (expectedSplitOrderParts body).1.size < body.size := by omega
        unfold expectedSplitOrderParts at hlt2
        simp only [hnf, ↓reduceIte] at hlt2
        rw [hbEq] at hlt2; omega
    · intro hno
      unfold hasOrderSuffix at hno
      simp only [Bool.or_eq_false_iff] at hno
      rcases hno with ⟨⟨⟨hnf, hnl⟩, hd⟩, ha⟩
      congr 1
      unfold expectedSplitOrderSuffix expectedSplitOrderParts
      simp only [hnf, hnl, hd, ha, Bool.false_eq_true, ↓reduceIte]
      have hemp : extractBytes body body.size body.size = #[] := by
        rw [extractBytes_eq_extract]
        apply Array.toList_inj.mp; simp
      rw [hemp]
  refine ⟨hiff, ?_⟩
  have h1 := (split_order_suffix_exact_and_reconstruct strXAscDesc (isAscii_of_toList_all _ (by decide)) (by decide)).1
  have h2 := (split_order_suffix_exact_and_reconstruct strXAsc (isAscii_of_toList_all _ (by decide)) (by decide)).1
  rw [h1, h2]
  exact ⟨by decide, by decide, by decide⟩

/-- Case-insensitivity plus 5 concrete real bugs in `split_order_suffix` / `split_order_parts`:
    1. Case-insensitive recognition preserves original suffix bytes (`"x desc nulls first"`, `"x Asc Nulls Last"`).
    2. Trailing space breaks recognition: `"x DESC "` -> `("x DESC ", "")`.
    3. Double space before `DESC` leaks a trailing space into `body`: `"x  DESC"` -> `("x ", " DESC")`.
    4. Multi-space `"x NULLS  FIRST"` and tab `"x\tDESC"` are missed.
    5. Keyword-only inputs yield empty `body` (`" DESC"` -> `("", " DESC")`, `" ASC NULLS LAST"` -> `("", " ASC NULLS LAST")`)
       and invalid reversed `"x NULLS FIRST DESC"` silently strips `" DESC"` leaving `col = "x NULLS FIRST"`. -/
theorem split_order_suffix_case_and_bugs :
    (split_order_suffix strXDescNullsFirstLo = Result.ok (strX, strDescNullsFirstLo) ∧
      split_order_suffix strXAscNullsLastMix = Result.ok (strX, strAscNullsLastMix)) ∧
    split_order_suffix strXDescTrailSp = Result.ok (strXDescTrailSp, #[]) ∧
    split_order_suffix strXDoubleSpDesc = Result.ok (strXSp, sSpDesc) ∧
    (split_order_suffix strXNulls2SpFirst = Result.ok (strXNulls2SpFirst, #[]) ∧
      split_order_suffix strXTabDesc = Result.ok (strXTabDesc, #[])) ∧
    (split_order_suffix sSpDesc = Result.ok (#[], sSpDesc) ∧
      split_order_suffix strSpAscNullsLast = Result.ok (#[], strSpAscNullsLast) ∧
      split_order_parts strXNullsFirstDesc = Result.ok (strXNullsFirst, sDesc, #[])) := by
  have hsuf : ∀ s, isAsciiStr s → (s.size : Int) ≤ i64MaxInt →
      split_order_suffix s = Result.ok (expectedSplitOrderSuffix s) :=
    fun s ha hsz => (split_order_suffix_exact_and_reconstruct s ha hsz).1
  rw [hsuf strXDescNullsFirstLo (isAscii_of_toList_all _ (by decide)) (by decide),
      hsuf strXAscNullsLastMix (isAscii_of_toList_all _ (by decide)) (by decide),
      hsuf strXDescTrailSp (isAscii_of_toList_all _ (by decide)) (by decide),
      hsuf strXDoubleSpDesc (isAscii_of_toList_all _ (by decide)) (by decide),
      hsuf strXNulls2SpFirst (isAscii_of_toList_all _ (by decide)) (by decide),
      hsuf strXTabDesc (isAscii_of_toList_all _ (by decide)) (by decide),
      hsuf sSpDesc isAscii_sSpDesc (by decide),
      hsuf strSpAscNullsLast (isAscii_of_toList_all _ (by decide)) (by decide),
      split_order_parts_eval strXNullsFirstDesc (isAscii_of_toList_all _ (by decide)) (by decide)]
  exact ⟨⟨by decide, by decide⟩, by decide, by decide, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩⟩

/-- Exact universal specification of `parse_select.odin:simple_column` plus real bug witnesses
    (bare dots `"."`/`".."`, consecutive/leading/trailing dots `"a..b"`/`".a"`/`"a."`,
    and numeric literals `"123"`/`"3.14"` all accepted as simple column names). -/
theorem simple_column_exact_and_bugs :
    (∀ (s : OdinString), (s.size : Int) ≤ i64MaxInt →
      simple_column s = Result.ok (expectedSimpleColumn s)) ∧
    (simple_column #[] = Result.ok false ∧
      simple_column strDot = Result.ok true ∧
      simple_column strDotDot = Result.ok true ∧
      simple_column strADotDotB = Result.ok true ∧
      simple_column strDotA = Result.ok true ∧
      simple_column strADot = Result.ok true ∧
      simple_column str123 = Result.ok true ∧
      simple_column str314 = Result.ok true) := by
  have hex : ∀ (s : OdinString), (s.size : Int) ≤ i64MaxInt →
      simple_column s = Result.ok (expectedSimpleColumn s) := by
    intro s hsz
    unfold simple_column expectedSimpleColumn sliceLoop
    by_cases he : s = #[]
    · subst he
      simp [result_pure]
    · have hne : (s == #[]) = false := beq_false_of_ne he
      have hne' : (s != #[]) = true := by simp [bne, hne]
      have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
      simp only [hne, hne', Bool.false_eq_true, Bool.true_and, ↓reduceIte, hgt]
      exact simple_column_loop_exact s 0
  refine ⟨hex, ?_⟩
  rw [hex #[] (by decide), hex strDot (by decide), hex strDotDot (by decide),
      hex strADotDotB (by decide), hex strDotA (by decide), hex strADot (by decide),
      hex str123 (by decide), hex str314 (by decide)]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact universal specification of `parse_select.odin:parser_agg_call` on ASCII inputs
    (including `#no_bounds_check`-verified `core:strings.has_suffix`) plus real bug witnesses:
    compound expression `"COUNT(a) + SUM(b)"` and empty `"COUNT()"` accepted, while
    `" COUNT(x)"`, `"COUNT (x)"`, and `"COUNT(x) "` are rejected. -/
theorem parser_agg_call_exact_and_bugs :
    (∀ (text : OdinString), isAsciiStr text → (text.size : Int) ≤ i64MaxInt →
      parser_agg_call text = Result.ok (expectedParserAggCall text)) ∧
    (parser_agg_call strCompoundAgg = Result.ok true ∧
      parser_agg_call strCountEmpty = Result.ok true ∧
      parser_agg_call strLeadSpCount = Result.ok false ∧
      parser_agg_call strInnerSpCount = Result.ok false ∧
      parser_agg_call strTrailSpCount = Result.ok false) := by
  have hex : ∀ (text : OdinString), isAsciiStr text → (text.size : Int) ≤ i64MaxInt →
      parser_agg_call text = Result.ok (expectedParserAggCall text) := by
    intro text htext hsz
    unfold parser_agg_call expectedParserAggCall odinStringIndexByte
    have hgt : ¬ ((text.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte, odinStringIndexByteAux_eq text (40 : U8) 0 text.size (Nat.zero_add _), result_bind_ok]
    unfold firstByteIndex
    cases hidx : firstByteIndexAux text (40 : U8) 0 text.size with
    | none =>
      have hnot : ¬ ((-1 : I64) > (0 : I64)) := by decide
      simp only [hnot, ↓reduceIte, Bool.false_eq_true, result_pure, result_bind_ok]
    | some lp =>
      have hlt : lp < text.size := firstByteIndexAux_lt text (40 : U8) 0 text.size lp hidx
      have hlpI : (Int64.ofNat lp).toInt = (lp : Int) := int64_toInt_ofNat (by omega)
      by_cases hpos : lp > 0
      · have hgt0 : Int64.ofNat lp > (0 : I64) := by
          rw [int64_gt_iff, hlpI]; change (0 : Int) < (lp : Int); omega
        have hposD : decide (lp > 0) = true := decide_eq_true hpos
        have hRP : strings_has_suffix text (#[(41 : U8)] : OdinString) = Result.ok (hasSuffixSpec text sRParen) :=
          strings_has_suffix_exact text sRParen hsz (by decide)
        simp only [hgt0, hposD, Bool.true_and, ↓reduceIte, hRP, result_bind_ok, result_pure]
        cases hsuf : hasSuffixSpec text sRParen
        · simp
        · simp only [↓reduceIte, Bool.true_and]
          have hsub := sliceSub_ok_toInt text (0 : I64) (Int64.ofNat lp) 0 lp rfl hlpI (Nat.zero_le _) (by omega)
          rw [hsub, result_bind_ok, is_aggregate_name_exact _ (isAscii_extract htext 0 lp), extractBytes_eq_extract]
      · have hgt0 : ¬ (Int64.ofNat lp > (0 : I64)) := by
          rw [int64_gt_iff, hlpI]; change ¬ ((0 : Int) < (lp : Int)); omega
        have hposD : decide (lp > 0) = false := decide_eq_false hpos
        simp only [hgt0, hposD, Bool.false_and, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
  refine ⟨hex, ?_⟩
  rw [hex strCompoundAgg (isAscii_of_toList_all _ (by decide)) (by decide),
      hex strCountEmpty (isAscii_of_toList_all _ (by decide)) (by decide),
      hex strLeadSpCount (isAscii_of_toList_all _ (by decide)) (by decide),
      hex strInnerSpCount (isAscii_of_toList_all _ (by decide)) (by decide),
      hex strTrailSpCount (isAscii_of_toList_all _ (by decide)) (by decide)]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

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

/-- Exact universal specification of `shared.odin:is_all_digits`, plus universal implication
    that every all-digits string is also accepted by `simple_column` (quantifying the
    numeric-literal bug in `call_refs`). -/
theorem is_all_digits_exact (s : OdinString) (hsz : (s.size : Int) ≤ i64MaxInt) :
    is_all_digits s = Result.ok (expectedIsAllDigits s) ∧
    (is_all_digits s = Result.ok true → simple_column s = Result.ok true) := by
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
  rw [simple_column_exact_and_bugs.1 s hsz]
  congr 1
  unfold expectedSimpleColumn
  have hneArr : (s != #[]) = true := by
    apply bne_iff_ne.mpr
    intro heq; subst heq; exact hval.1 rfl
  simp only [hneArr, Bool.true_and]
  rw [List.all_eq_true] at hval ⊢
  intro c hmem
  have hd := hval.2 c hmem
  unfold isDigitByte at hd
  unfold isSimpleColByte
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hd
  have hhd1 : ¬ (c < (48 : U8)) := hd.1
  have hhd2 : ¬ (c > (57 : U8)) := hd.2
  rw [UInt8.lt_iff_toNat_lt] at hhd1
  change ¬ ((57 : U8) < c) at hhd2
  rw [UInt8.lt_iff_toNat_lt] at hhd2
  have h48 : (48 : U8).toNat = 48 := rfl
  have h57 : (57 : U8).toNat = 57 := rfl
  have hc1 : (48 : U8) ≤ c := UInt8.le_iff_toNat_le.mpr (by omega)
  have hc2 : c ≤ (57 : U8) := UInt8.le_iff_toNat_le.mpr (by omega)
  simp [hc1, hc2]

/-- Exact first-match specification of `shared.odin:window_for`, plus a concrete witness
    of its case-sensitivity bug (`alias = "RN"` fails to match `col = "rn"`, conflicting
    with case-insensitive `is_project_alias`). -/
theorem window_for_exact_and_case_bug :
    (∀ (windows : OdinSlice Window_Def) (col : OdinString),
      (windows.size : Int) ≤ i64MaxInt →
      window_for windows col = Result.ok (expectedWindowFor windows col)) ∧
    (window_for #[winRN] strRN = Result.ok (winRN, true) ∧
      window_for #[winRN] strRnLo = Result.ok ({}, false)) := by
  have hex : ∀ (windows : OdinSlice Window_Def) (col : OdinString),
      (windows.size : Int) ≤ i64MaxInt →
      window_for windows col = Result.ok (expectedWindowFor windows col) := by
    intro windows col hsz
    unfold window_for expectedWindowFor sliceLoop
    have hgt : ¬ ((windows.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte]
    exact window_for_loop_exact windows col 0
  refine ⟨hex, ?_⟩
  rw [hex #[winRN] strRN (by change (1 : Int) ≤ i64MaxInt; decide),
      hex #[winRN] strRnLo (by change (1 : Int) ≤ i64MaxInt; decide)]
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
