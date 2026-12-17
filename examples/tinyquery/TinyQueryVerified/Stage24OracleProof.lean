import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage24OracleCaptured
import TinyQueryVerified.Stage24OracleSpec

namespace TinyQueryVerified.Stage24OracleProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage24OracleCaptured
open TinyQueryVerified.Stage24OracleSpec

/-! ## Shared `odinStringConcatenate` & `odinFormatI64` helpers -/

private theorem concat2_ok (a b : OdinString)
    (hsz : ((a.size + b.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b] = .ok (a ++ b) := by
  have hs : (#[a, b] : Array OdinString).size = 2 := rfl
  have hloop : odinStringJoinLoop #[a, b] #[] 1 a = a ++ b := by
    rw [odinStringJoinLoop]
    have h1 : (1 : Nat) < (#[a, b] : Array OdinString).size := by rw [hs]; decide
    simp only [h1, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h2 : ¬ ((2 : Nat) < (#[a, b] : Array OdinString).size) := by rw [hs]; decide
    simp only [h2, ↓reduceDIte]
    have hg1 : (#[a, b] : Array OdinString)[1]'h1 = b := rfl
    rw [hg1, Array.append_empty]
  unfold odinStringConcatenate odinStringJoin
  have hne : ¬ ((#[a, b] : Array OdinString).size = 0) := by rw [hs]; decide
  have h1 : ¬ ((#[a, b].size : Int) > i64MaxInt) := by rw [hs]; unfold i64MaxInt; omega
  have h2 : ¬ (((#[] : OdinString).size : Int) > i64MaxInt) := by unfold i64MaxInt; decide
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte]
  have hg0 : (#[a, b] : Array OdinString)[0]'(by rw [hs]; decide) = a := rfl
  rw [hg0, hloop]
  have hres : ¬ (((a ++ b).size : Int) > i64MaxInt) := by
    rw [Array.size_append]; omega
  simp only [hres, ↓reduceIte]

private theorem concat3_ok (a b c : OdinString)
    (hsz : ((a.size + b.size + c.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b, c] = .ok (a ++ b ++ c) := by
  have hs : (#[a, b, c] : Array OdinString).size = 3 := rfl
  have hloop : odinStringJoinLoop #[a, b, c] #[] 1 a = a ++ b ++ c := by
    rw [odinStringJoinLoop]
    have h1 : (1 : Nat) < (#[a, b, c] : Array OdinString).size := by rw [hs]; decide
    simp only [h1, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h2 : (2 : Nat) < (#[a, b, c] : Array OdinString).size := by rw [hs]; decide
    simp only [h2, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h3 : ¬ ((3 : Nat) < (#[a, b, c] : Array OdinString).size) := by rw [hs]; decide
    simp only [h3, ↓reduceDIte]
    have hg1 : (#[a, b, c] : Array OdinString)[1]'h1 = b := rfl
    have hg2 : (#[a, b, c] : Array OdinString)[2]'h2 = c := rfl
    rw [hg1, hg2, Array.append_empty, Array.append_empty]
  unfold odinStringConcatenate odinStringJoin
  have hne : ¬ ((#[a, b, c] : Array OdinString).size = 0) := by rw [hs]; decide
  have h1 : ¬ ((#[a, b, c].size : Int) > i64MaxInt) := by rw [hs]; unfold i64MaxInt; omega
  have h2 : ¬ (((#[] : OdinString).size : Int) > i64MaxInt) := by unfold i64MaxInt; decide
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte]
  have hg0 : (#[a, b, c] : Array OdinString)[0]'(by rw [hs]; decide) = a := rfl
  rw [hg0, hloop]
  have hres : ¬ (((a ++ b ++ c).size : Int) > i64MaxInt) := by
    rw [Array.size_append, Array.size_append]; omega
  simp only [hres, ↓reduceIte]

private theorem concat6_ok (a b c d e f : OdinString)
    (hsz : ((a.size + b.size + c.size + d.size + e.size + f.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b, c, d, e, f] = .ok (a ++ b ++ c ++ d ++ e ++ f) := by
  have hs : (#[a, b, c, d, e, f] : Array OdinString).size = 6 := rfl
  have hloop : odinStringJoinLoop #[a, b, c, d, e, f] #[] 1 a = a ++ b ++ c ++ d ++ e ++ f := by
    rw [odinStringJoinLoop]
    have h1 : (1 : Nat) < (#[a, b, c, d, e, f] : Array OdinString).size := by rw [hs]; decide
    simp only [h1, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h2 : (2 : Nat) < (#[a, b, c, d, e, f] : Array OdinString).size := by rw [hs]; decide
    simp only [h2, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h3 : (3 : Nat) < (#[a, b, c, d, e, f] : Array OdinString).size := by rw [hs]; decide
    simp only [h3, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h4 : (4 : Nat) < (#[a, b, c, d, e, f] : Array OdinString).size := by rw [hs]; decide
    simp only [h4, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h5 : (5 : Nat) < (#[a, b, c, d, e, f] : Array OdinString).size := by rw [hs]; decide
    simp only [h5, ↓reduceDIte]
    rw [odinStringJoinLoop]
    have h6 : ¬ ((6 : Nat) < (#[a, b, c, d, e, f] : Array OdinString).size) := by rw [hs]; decide
    simp only [h6, ↓reduceDIte]
    have hg1 : (#[a, b, c, d, e, f] : Array OdinString)[1]'h1 = b := rfl
    have hg2 : (#[a, b, c, d, e, f] : Array OdinString)[2]'h2 = c := rfl
    have hg3 : (#[a, b, c, d, e, f] : Array OdinString)[3]'h3 = d := rfl
    have hg4 : (#[a, b, c, d, e, f] : Array OdinString)[4]'h4 = e := rfl
    have hg5 : (#[a, b, c, d, e, f] : Array OdinString)[5]'h5 = f := rfl
    rw [hg1, hg2, hg3, hg4, hg5,
      Array.append_empty, Array.append_empty, Array.append_empty, Array.append_empty, Array.append_empty]
  unfold odinStringConcatenate odinStringJoin
  have hne : ¬ ((#[a, b, c, d, e, f] : Array OdinString).size = 0) := by rw [hs]; decide
  have h1 : ¬ ((#[a, b, c, d, e, f].size : Int) > i64MaxInt) := by rw [hs]; unfold i64MaxInt; omega
  have h2 : ¬ (((#[] : OdinString).size : Int) > i64MaxInt) := by unfold i64MaxInt; decide
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte]
  have hg0 : (#[a, b, c, d, e, f] : Array OdinString)[0]'(by rw [hs]; decide) = a := rfl
  rw [hg0, hloop]
  have hres : ¬ (((a ++ b ++ c ++ d ++ e ++ f).size : Int) > i64MaxInt) := by
    rw [Array.size_append, Array.size_append, Array.size_append, Array.size_append, Array.size_append]; omega
  simp only [hres, ↓reduceIte]

private theorem uint8_toNat_ofNat_lt {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  have hm : (UInt8.ofNat n).toNat = n % 256 := by
    simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
  rw [hm, Nat.mod_eq_of_lt h]

private theorem formatNatDigits_len_le :
    ∀ fuel n acc, (odinFormatNatDigits n acc fuel).length ≤ acc.length + fuel := by
  intro fuel
  induction fuel with
  | zero => intro n acc; simp [odinFormatNatDigits]
  | succ k ih =>
    intro n acc
    unfold odinFormatNatDigits
    by_cases hq : n / 10 == 0
    · simp only [hq, ↓reduceIte, List.length_cons]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      have h := ih (n / 10) (UInt8.ofNat (48 + n % 10) :: acc)
      simp only [List.length_cons] at h
      omega

private theorem formatI64_size_le (x : I64) : (odinFormatI64 x).size ≤ 21 := by
  unfold odinFormatI64
  dsimp only
  have hl := formatNatDigits_len_le 20 x.toInt.natAbs []
  simp only [List.length_nil, Nat.zero_add] at hl
  by_cases hneg : x.toInt < 0
  · simp only [hneg, ↓reduceIte, List.size_toArray, List.length_cons]; omega
  · simp only [hneg, ↓reduceIte, List.size_toArray]; omega

private theorem formatNatDigits_all_digits :
    ∀ fuel n acc, (∀ b ∈ acc, (48 : UInt8) ≤ b ∧ b ≤ (57 : UInt8)) →
      ∀ b ∈ odinFormatNatDigits n acc fuel, (48 : UInt8) ≤ b ∧ b ≤ (57 : UInt8) := by
  intro fuel
  induction fuel with
  | zero => intro n acc hacc b hb; exact hacc b hb
  | succ k ih =>
    intro n acc hacc b hb
    unfold odinFormatNatDigits at hb
    have hm : n % 10 < 10 := Nat.mod_lt n (by decide)
    have htn : (UInt8.ofNat (48 + n % 10)).toNat = 48 + n % 10 := uint8_toNat_ofNat_lt (by omega)
    have hd : (48 : UInt8) ≤ UInt8.ofNat (48 + n % 10) ∧ UInt8.ofNat (48 + n % 10) ≤ (57 : UInt8) := by
      constructor
      · exact UInt8.le_iff_toNat_le.mpr (by rw [htn]; change 48 ≤ 48 + n % 10; omega)
      · exact UInt8.le_iff_toNat_le.mpr (by rw [htn]; change 48 + n % 10 ≤ 57; omega)
    by_cases hq : n / 10 == 0
    · simp only [hq, ↓reduceIte, List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact hd
      · exact hacc b hb'
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hb
      apply ih (n / 10) (UInt8.ofNat (48 + n % 10) :: acc) _ b hb
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hd
      · exact hacc c hc'

private theorem formatNatDigits_nonempty :
    ∀ fuel n acc, 0 < fuel → odinFormatNatDigits n acc fuel ≠ [] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro n acc _
    unfold odinFormatNatDigits
    by_cases hq : n / 10 == 0
    · simp [hq]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      cases k with
      | zero => simp [odinFormatNatDigits]
      | succ k' => exact ih (n / 10) _ (Nat.succ_pos _)

private def parseDecimalDigits (ds : List UInt8) (acc : Nat) : Nat :=
  ds.foldl (fun a b => a * 10 + (b.toNat - 48)) acc

private theorem parseDecimalDigits_formatNatDigits :
    ∀ fuel n acc, n < 10 ^ fuel →
      parseDecimalDigits (odinFormatNatDigits n acc fuel) 0 =
      parseDecimalDigits acc n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n acc hlt
    have hn0 : n = 0 := by simp at hlt; exact hlt
    subst hn0; rfl
  | succ k ih =>
    intro n acc hlt
    unfold odinFormatNatDigits
    have hm : n % 10 < 10 := Nat.mod_lt n (by decide)
    have hd_val : (UInt8.ofNat (48 + n % 10)).toNat - 48 = n % 10 := by
      rw [uint8_toNat_ofNat_lt (by omega)]; omega
    by_cases hq : n / 10 == 0
    · have hq0 : n / 10 = 0 := eq_of_beq hq
      have hn : n = n % 10 := by omega
      simp only [hq, ↓reduceIte, parseDecimalDigits, List.foldl_cons, Nat.zero_mul, Nat.zero_add, hd_val]
      rw [← hn]
    · have hqne : n / 10 ≠ 0 := fun h => hq (beq_iff_eq.mpr h)
      have hqlt : n / 10 < 10 ^ k := by
        have hp : 10 ^ (k + 1) = 10 ^ k * 10 := Nat.pow_succ 10 k
        omega
      simp only [hq, Bool.false_eq_true, ↓reduceIte]
      rw [ih (n / 10) (UInt8.ofNat (48 + n % 10) :: acc) hqlt]
      unfold parseDecimalDigits
      simp only [List.foldl_cons, hd_val]
      have hdiv : n / 10 * 10 + n % 10 = n := by omega
      rw [hdiv]

private theorem formatI64_no_space (x : I64) : ∀ b ∈ (odinFormatI64 x).toList, b ≠ (32 : UInt8) := by
  unfold odinFormatI64
  dsimp only
  have hall := formatNatDigits_all_digits 20 x.toInt.natAbs [] (fun _ h => nomatch h)
  by_cases hneg : x.toInt < 0
  · simp only [hneg, ↓reduceIte, List.toList_toArray]
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · decide
    · have ⟨hlo, _⟩ := hall b hb'
      intro heq; subst heq; exact absurd hlo (by decide)
  · simp only [hneg, ↓reduceIte, List.toList_toArray]
    intro b hb
    have ⟨hlo, _⟩ := hall b hb
    intro heq; subst heq; exact absurd hlo (by decide)

private theorem formatI64_injective {x y : I64} (h : odinFormatI64 x = odinFormatI64 y) : x = y := by
  have hlist : (odinFormatI64 x).toList = (odinFormatI64 y).toList := congrArg Array.toList h
  have hx_lt : x.toInt.natAbs < 10 ^ 20 := by
    have hlo := Int64.le_toInt x
    have hhi := Int64.toInt_lt x
    omega
  have hy_lt : y.toInt.natAbs < 10 ^ 20 := by
    have hlo := Int64.le_toInt y
    have hhi := Int64.toInt_lt y
    omega
  have hx_all := formatNatDigits_all_digits 20 x.toInt.natAbs [] (fun _ h => nomatch h)
  have hy_all := formatNatDigits_all_digits 20 y.toInt.natAbs [] (fun _ h => nomatch h)
  have hx_ne := formatNatDigits_nonempty 20 x.toInt.natAbs [] (by decide)
  have hy_ne := formatNatDigits_nonempty 20 y.toInt.natAbs [] (by decide)
  unfold odinFormatI64 at hlist
  dsimp only at hlist
  by_cases hxn : x.toInt < 0 <;> by_cases hyn : y.toInt < 0
  · simp only [hxn, hyn, ↓reduceIte, List.toList_toArray, List.cons.injEq, true_and] at hlist
    have habs : x.toInt.natAbs = y.toInt.natAbs := by
      have hp1 := parseDecimalDigits_formatNatDigits 20 x.toInt.natAbs [] hx_lt
      have hp2 := parseDecimalDigits_formatNatDigits 20 y.toInt.natAbs [] hy_lt
      simp only [parseDecimalDigits, List.foldl_nil] at hp1 hp2
      rw [← hp1, ← hp2, hlist]
    exact Int64.toInt_inj.mp (by omega)
  · simp only [hxn, hyn, ↓reduceIte, List.toList_toArray] at hlist
    cases hd : odinFormatNatDigits y.toInt.natAbs [] 20 with
    | nil => exact absurd hd hy_ne
    | cons c cs =>
      rw [hd] at hlist
      have hc : c = (45 : UInt8) := (List.cons.inj hlist).1.symm
      have hge := (hy_all c (by rw [hd]; exact List.mem_cons_self)).1
      rw [hc] at hge
      exact absurd hge (by decide)
  · simp only [hxn, hyn, ↓reduceIte, List.toList_toArray] at hlist
    cases hd : odinFormatNatDigits x.toInt.natAbs [] 20 with
    | nil => exact absurd hd hx_ne
    | cons c cs =>
      rw [hd] at hlist
      have hc : c = (45 : UInt8) := (List.cons.inj hlist).1
      have hge := (hx_all c (by rw [hd]; exact List.mem_cons_self)).1
      rw [hc] at hge
      exact absurd hge (by decide)
  · simp only [hxn, hyn, ↓reduceIte, List.toList_toArray] at hlist
    have habs : x.toInt.natAbs = y.toInt.natAbs := by
      have hp1 := parseDecimalDigits_formatNatDigits 20 x.toInt.natAbs [] hx_lt
      have hp2 := parseDecimalDigits_formatNatDigits 20 y.toInt.natAbs [] hy_lt
      simp only [parseDecimalDigits, List.foldl_nil] at hp1 hp2
      rw [← hp1, ← hp2, hlist]
    exact Int64.toInt_inj.mp (by omega)

private theorem list_split_delim {α : Type} (d : α) :
    ∀ (a1 a2 b1 b2 : List α),
      (∀ c ∈ a1, c ≠ d) → (∀ c ∈ a2, c ≠ d) →
      a1 ++ d :: b1 = a2 ++ d :: b2 → a1 = a2 ∧ b1 = b2 := by
  intro a1
  induction a1 with
  | nil =>
    intro a2 b1 b2 _ ha2 h
    cases a2 with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons c cs =>
      have hc : d = c := (List.cons.inj h).1
      exact absurd hc.symm (ha2 c List.mem_cons_self)
  | cons x xs ih =>
    intro a2 b1 b2 ha1 ha2 h
    cases a2 with
    | nil =>
      have hx : x = d := (List.cons.inj h).1
      exact absurd hx (ha1 x List.mem_cons_self)
    | cons y ys =>
      have ⟨hxy, htail⟩ := List.cons.inj h
      subst hxy
      have ⟨hxs, hb⟩ := ih ys b1 b2
        (fun c hc => ha1 c (List.mem_cons_of_mem _ hc))
        (fun c hc => ha2 c (List.mem_cons_of_mem _ hc))
        htail
      exact ⟨congrArg (List.cons x) hxs, hb⟩

/-! ## 1. `verify_claim` exactness, soundness/completeness, and implication hierarchy -/

theorem verify_claim_exact (claim : uop_Claim) (row_count : I64)
    (hsz : ((claim.reason.size + 52 : Nat) : Int) ≤ i64MaxInt) :
    verify_claim claim row_count = .ok (verifyClaimSpec claim row_count) := by
  have hfsz : (odinFormatI64 row_count).size ≤ 21 := formatI64_size_le row_count
  unfold verify_claim verifyClaimSpec
  by_cases hneg : row_count < (0 : I64)
  · simp only [hneg, ↓reduceIte]
    have hcat := concat3_ok claim.reason sNegRowCount (odinFormatI64 row_count) (by simp [sNegRowCount]; omega)
    change (do
      let __do_lift ← odinStringConcatenate #[claim.reason, sNegRowCount, odinFormatI64 row_count]
      pure ({ status := Status.FAIL, message := __do_lift } : Check)) = _
    rw [hcat, result_bind_ok, result_pure_eq]
  · simp only [hneg, ↓reduceIte]
    cases hp : claim.proof
    · -- UNKNOWN
      simp only [beq_self_eq_true, ↓reduceIte]
      have hcat := concat2_ok sUncheckedPrefix claim.reason (by simp [sUncheckedPrefix]; omega)
      change (do
        let __do_lift ← odinStringConcatenate #[sUncheckedPrefix, claim.reason]
        pure ({ status := Status.UNCHECKED, message := __do_lift } : Check)) = _
      rw [hcat, result_bind_ok, result_pure_eq]
    · -- NONE
      simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte]
      by_cases h0 : row_count = (0 : I64)
      · simp [h0, result_pure_eq]
      · simp only [h0, ↓reduceIte]
        have hcat := concat3_ok claim.reason sExp0 (odinFormatI64 row_count) (by simp [sExp0]; omega)
        change (do
          let __do_lift ← odinStringConcatenate #[claim.reason, sExp0, odinFormatI64 row_count]
          pure ({ status := Status.FAIL, message := __do_lift } : Check)) = _
        rw [hcat, result_bind_ok, result_pure_eq]
    · -- AT_MOST_ONE
      simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte]
      by_cases h1 : row_count ≤ (1 : I64)
      · simp [h1, result_pure_eq]
      · simp only [h1, ↓reduceIte]
        have hcat := concat3_ok claim.reason sExpAtMost1 (odinFormatI64 row_count) (by simp [sExpAtMost1]; omega)
        change (do
          let __do_lift ← odinStringConcatenate #[claim.reason, sExpAtMost1, odinFormatI64 row_count]
          pure ({ status := Status.FAIL, message := __do_lift } : Check)) = _
        rw [hcat, result_bind_ok, result_pure_eq]
    · -- EXACTLY_ONE
      simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte]
      by_cases h1 : row_count = (1 : I64)
      · simp [h1, result_pure_eq]
      · simp only [h1, ↓reduceIte]
        have hcat := concat3_ok claim.reason sExpExactly1 (odinFormatI64 row_count) (by simp [sExpExactly1]; omega)
        change (do
          let __do_lift ← odinStringConcatenate #[claim.reason, sExpExactly1, odinFormatI64 row_count]
          pure ({ status := Status.FAIL, message := __do_lift } : Check)) = _
        rw [hcat, result_bind_ok, result_pure_eq]

theorem verify_claim_soundness_and_completeness (claim : uop_Claim) (row_count : I64)
    (hsz : ((claim.reason.size + 52 : Nat) : Int) ≤ i64MaxInt)
    (hnonneg : 0 ≤ row_count.toInt) :
    let res := verifyClaimSpec claim row_count
    verify_claim claim row_count = .ok res ∧
    (claim.proof = .UNKNOWN → res.status = .UNCHECKED) ∧
    (claim.proof ≠ .UNKNOWN → res.status ≠ .UNCHECKED) ∧
    (claim.proof = .NONE →
      (res.status = .PASS ↔ row_count.toInt = 0) ∧
      (res.status = .FAIL ↔ row_count.toInt ≠ 0)) ∧
    (claim.proof = .AT_MOST_ONE →
      (res.status = .PASS ↔ row_count.toInt = 0 ∨ row_count.toInt = 1) ∧
      (res.status = .FAIL ↔ 2 ≤ row_count.toInt)) ∧
    (claim.proof = .EXACTLY_ONE →
      (res.status = .PASS ↔ row_count.toInt = 1) ∧
      (res.status = .FAIL ↔ row_count.toInt ≠ 1)) := by
  have hExact := verify_claim_exact claim row_count hsz
  have hnotneg : ¬ (row_count < (0 : I64)) := by
    intro hlt
    have := Int64.lt_iff_toInt_lt.mp hlt
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  have h0_iff : (row_count == (0 : I64)) = true ↔ row_count.toInt = 0 := by
    rw [beq_iff_eq, ← Int64.toInt_inj]; rfl
  have h1_iff : (row_count == (1 : I64)) = true ↔ row_count.toInt = 1 := by
    rw [beq_iff_eq, ← Int64.toInt_inj]; rfl
  have hle1_iff : row_count ≤ (1 : I64) ↔ row_count.toInt ≤ 1 := Int64.le_iff_toInt_le
  refine ⟨hExact, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp; simp [verifyClaimSpec, hnotneg, hp]
  · intro hne
    cases hp : claim.proof
    · exact absurd hp hne
    · unfold verifyClaimSpec; simp only [hnotneg, ↓reduceIte, hp]; split <;> simp
    · unfold verifyClaimSpec; simp only [hnotneg, ↓reduceIte, hp]; split <;> simp
    · unfold verifyClaimSpec; simp only [hnotneg, ↓reduceIte, hp]; split <;> simp
  · intro hp
    unfold verifyClaimSpec; simp only [hnotneg, ↓reduceIte, hp]
    by_cases h0 : row_count == (0 : I64)
    · have hz : row_count.toInt = 0 := h0_iff.mp h0
      simp [h0, hz]
    · have hnz : row_count.toInt ≠ 0 := fun h => h0 (h0_iff.mpr h)
      simp [h0, hnz]
  · intro hp
    unfold verifyClaimSpec; simp only [hnotneg, ↓reduceIte, hp]
    by_cases h1 : row_count ≤ (1 : I64)
    · have hle : row_count.toInt ≤ 1 := hle1_iff.mp h1
      simp only [h1, ↓reduceIte, true_iff, reduceCtorEq, false_iff]
      omega
    · have hgt : ¬ (row_count.toInt ≤ 1) := fun h => h1 (hle1_iff.mpr h)
      simp only [h1, ↓reduceIte, reduceCtorEq, false_iff, true_iff]
      omega
  · intro hp
    unfold verifyClaimSpec; simp only [hnotneg, ↓reduceIte, hp]
    by_cases h1 : row_count == (1 : I64)
    · have ho : row_count.toInt = 1 := h1_iff.mp h1
      simp [h1, ho]
    · have hno : row_count.toInt ≠ 1 := fun h => h1 (h1_iff.mpr h)
      simp [h1, hno]

theorem verify_claim_implication_hierarchy (reason : OdinString) (row_count : I64)
    (hsz : ((reason.size + 52 : Nat) : Int) ≤ i64MaxInt)
    (hnonneg : 0 ≤ row_count.toInt) :
    ((verifyClaimSpec { proof := .NONE, reason := reason } row_count).status = .PASS →
      (verifyClaimSpec { proof := .AT_MOST_ONE, reason := reason } row_count).status = .PASS ∧
      (verifyClaimSpec { proof := .EXACTLY_ONE, reason := reason } row_count).status = .FAIL) ∧
    ((verifyClaimSpec { proof := .EXACTLY_ONE, reason := reason } row_count).status = .PASS →
      (verifyClaimSpec { proof := .AT_MOST_ONE, reason := reason } row_count).status = .PASS ∧
      (verifyClaimSpec { proof := .NONE, reason := reason } row_count).status = .FAIL) := by
  have hNone := (verify_claim_soundness_and_completeness { proof := .NONE, reason := reason } row_count hsz hnonneg).2.2.2.1 rfl
  have hAmo := (verify_claim_soundness_and_completeness { proof := .AT_MOST_ONE, reason := reason } row_count hsz hnonneg).2.2.2.2.1 rfl
  have hEx1 := (verify_claim_soundness_and_completeness { proof := .EXACTLY_ONE, reason := reason } row_count hsz hnonneg).2.2.2.2.2 rfl
  refine ⟨?_, ?_⟩
  · intro hp
    have hz : row_count.toInt = 0 := hNone.1.mp hp
    exact ⟨hAmo.1.mpr (Or.inl hz), hEx1.2.mpr (by omega)⟩
  · intro hp
    have ho : row_count.toInt = 1 := hEx1.1.mp hp
    exact ⟨hAmo.1.mpr (Or.inr ho), hNone.2.mpr (by omega)⟩

/-! ## 2. `record` exactness, monotonicity, conservation, commutativity, & message independence -/

private theorem int64_add_one_toInt {x : I64} (h : x.toInt < i64MaxInt) :
    (x + (1 : I64)).toInt = x.toInt + 1 := by
  rw [Int64.toInt_add]
  have h1 : (1 : I64).toInt = 1 := rfl
  rw [h1]
  have hlo := Int64.le_toInt x
  unfold i64MaxInt at h
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64Max_toInt : (Int64.ofInt i64MaxInt).toInt = i64MaxInt := by
  unfold i64MaxInt; decide

private theorem satInc_ge (x : I64) : x.toInt ≤ (satInc x).toInt := by
  unfold satInc
  by_cases hlt : x < Int64.ofInt i64MaxInt
  · simp only [hlt, ↓reduceIte]
    have hx : x.toInt < i64MaxInt := by
      have := Int64.lt_iff_toInt_lt.mp hlt; rw [i64Max_toInt] at this; exact this
    rw [int64_add_one_toInt hx]; omega
  · simp [hlt]

private theorem satInc_lt_eq {x : I64} (h : x.toInt < i64MaxInt) :
    (satInc x).toInt = x.toInt + 1 := by
  unfold satInc
  have hlt : x < Int64.ofInt i64MaxInt := Int64.lt_iff_toInt_lt.mpr (by rw [i64Max_toInt]; exact h)
  simp only [hlt, ↓reduceIte]
  exact int64_add_one_toInt h

theorem record_exact_and_monotonic (cov : Coverage) (c : Check) :
    record none c = .ok none ∧
    record (some cov) c = .ok (some (recordSpec cov c)) ∧
    (let cov' := recordSpec cov c
     cov.pass.toInt ≤ cov'.pass.toInt ∧
     cov.fail.toInt ≤ cov'.fail.toInt ∧
     cov.unchecked.toInt ≤ cov'.unchecked.toInt) ∧
    (cov.pass.toInt < i64MaxInt → cov.fail.toInt < i64MaxInt → cov.unchecked.toInt < i64MaxInt →
      let cov' := recordSpec cov c
      cov'.pass.toInt + cov'.fail.toInt + cov'.unchecked.toInt =
        cov.pass.toInt + cov.fail.toInt + cov.unchecked.toInt + 1) := by
  have hNone : record none c = .ok none := rfl
  have hExact : record (some cov) c = .ok (some (recordSpec cov c)) := by
    unfold record recordSpec satInc
    cases hs : c.status
    · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        derefMut, result_bind_ok]
      by_cases h : cov.pass < Int64.ofInt i64MaxInt <;> simp [h, result_pure_eq]
    · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        derefMut, result_bind_ok]
      by_cases h : cov.fail < Int64.ofInt i64MaxInt <;> simp [h, result_pure_eq]
    · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        derefMut, result_bind_ok]
      by_cases h : cov.unchecked < Int64.ofInt i64MaxInt <;> simp [h, result_pure_eq]
  refine ⟨hNone, hExact, ?_, ?_⟩
  · unfold recordSpec
    cases c.status
    · exact ⟨satInc_ge cov.pass, Int.le_refl _, Int.le_refl _⟩
    · exact ⟨Int.le_refl _, satInc_ge cov.fail, Int.le_refl _⟩
    · exact ⟨Int.le_refl _, Int.le_refl _, satInc_ge cov.unchecked⟩
  · intro hp hf hu
    unfold recordSpec
    cases c.status
    · simp only [satInc_lt_eq hp]; omega
    · simp only [satInc_lt_eq hf]; omega
    · simp only [satInc_lt_eq hu]; omega

theorem record_commutes_and_msg_independent (cov : Coverage) (c1 c2 : Check) (m : OdinString) :
    (do let cov1 ← record (some cov) c1; record cov1 c2) =
    (do let cov2 ← record (some cov) c2; record cov2 c1) ∧
    record (some cov) { c1 with message := m } = record (some cov) c1 := by
  refine ⟨?_, ?_⟩
  · rw [(record_exact_and_monotonic cov c1).2.1, result_bind_ok,
        (record_exact_and_monotonic (recordSpec cov c1) c2).2.1,
        (record_exact_and_monotonic cov c2).2.1, result_bind_ok,
        (record_exact_and_monotonic (recordSpec cov c2) c1).2.1]
    cases hs1 : c1.status <;> cases hs2 : c2.status <;> simp [recordSpec, hs1, hs2]
  · rw [(record_exact_and_monotonic cov { c1 with message := m }).2.1,
        (record_exact_and_monotonic cov c1).2.1]
    unfold recordSpec; dsimp only

/-! ## 3. `summary` unconditional exactness & full injectivity -/

theorem summary_exact_and_injective (cov1 cov2 : Coverage) :
    summary cov1 = .ok (summarySpec cov1) ∧
    (summary cov1 = summary cov2 ↔ cov1 = cov2) := by
  have hExact : ∀ cov : Coverage, summary cov = .ok (summarySpec cov) := by
    intro cov
    unfold summary summarySpec
    have h1 := formatI64_size_le cov.pass
    have h2 := formatI64_size_le cov.fail
    have h3 := formatI64_size_le cov.unchecked
    change odinStringConcatenate #[sPassEq, odinFormatI64 cov.pass, sSpaceFailEq,
      odinFormatI64 cov.fail, sSpaceUncheckedEq, odinFormatI64 cov.unchecked] = _
    exact concat6_ok sPassEq (odinFormatI64 cov.pass) sSpaceFailEq (odinFormatI64 cov.fail)
      sSpaceUncheckedEq (odinFormatI64 cov.unchecked)
      (by simp [sPassEq, sSpaceFailEq, sSpaceUncheckedEq]; unfold i64MaxInt; omega)
  refine ⟨hExact cov1, ?_⟩
  constructor
  · intro heq
    rw [hExact cov1, hExact cov2] at heq
    have hsp : summarySpec cov1 = summarySpec cov2 := Result.ok.inj heq
    have hl : (summarySpec cov1).toList = (summarySpec cov2).toList := congrArg Array.toList hsp
    unfold summarySpec at hl
    simp only [Array.toList_append, List.append_assoc] at hl
    have hPassStrip :
        (odinFormatI64 cov1.pass).toList ++ (sSpaceFailEq.toList ++ ((odinFormatI64 cov1.fail).toList ++
          (sSpaceUncheckedEq.toList ++ (odinFormatI64 cov1.unchecked).toList))) =
        (odinFormatI64 cov2.pass).toList ++ (sSpaceFailEq.toList ++ ((odinFormatI64 cov2.fail).toList ++
          (sSpaceUncheckedEq.toList ++ (odinFormatI64 cov2.unchecked).toList))) :=
      List.append_cancel_left hl
    have hSF : sSpaceFailEq.toList = (32 : UInt8) :: [102, 97, 105, 108, 61] := rfl
    have hSU : sSpaceUncheckedEq.toList = (32 : UInt8) :: [117, 110, 99, 104, 101, 99, 107, 101, 100, 61] := rfl
    rw [hSF, List.cons_append] at hPassStrip
    have ⟨hPassL, hRest1⟩ := list_split_delim (32 : UInt8) _ _ _ _
      (formatI64_no_space cov1.pass) (formatI64_no_space cov2.pass) hPassStrip
    have hFailStrip := List.append_cancel_left hRest1
    rw [hSU, List.cons_append] at hFailStrip
    have ⟨hFailL, hRest2⟩ := list_split_delim (32 : UInt8) _ _ _ _
      (formatI64_no_space cov1.fail) (formatI64_no_space cov2.fail) hFailStrip
    have hUnchL := List.append_cancel_left hRest2
    have hPass : cov1.pass = cov2.pass := formatI64_injective (Array.ext' hPassL)
    have hFail : cov1.fail = cov2.fail := formatI64_injective (Array.ext' hFailL)
    have hUnch : cov1.unchecked = cov2.unchecked := formatI64_injective (Array.ext' hUnchL)
    cases cov1; cases cov2; simp only [Coverage.mk.injEq]; exact ⟨hPass, hFail, hUnch⟩
  · intro heq; rw [heq]

/-! ## 4. Machine-checked Stage 25 fix-correctness theorems for `oracle.odin` -/

/-- Machine-checked fix-correctness theorems for patched `tinyquery/conformance/oracle.odin`:
1. **Negative `row_count < 0` universally rejected as `.FAIL`**: for EVERY `claim` (including
   `.AT_MOST_ONE`, `.NONE`, `.EXACTLY_ONE`, `.UNKNOWN`) and EVERY `rc < 0` (including `-1` and
   `i64MinInt`), `verify_claim claim rc` returns `.ok { status := .FAIL, ... }`, never `.PASS`.
2. **Universal nil-pointer safety in `record`**: `record none c = .ok none` for every `Check`
   (zero nil-deref UB).
3. **Saturating 64-bit counters in `record`**: incrementing `pass`/`fail`/`unchecked` at
   `i64MaxInt` saturates cleanly at `i64MaxInt` with zero wraparound to `i64MinInt`, preserving
   unconditional monotonicity.
4. **Golden `summary` / `odinFormatI64` vectors**: exact decimal ASCII on `0`, `-1`, `i64MaxInt`, `i64MinInt`. -/
theorem oracle_bugfixes :
    -- Fix 1a (universal): EVERY negative row_count < 0 returns .FAIL across ALL claim proofs
    (∀ (claim : uop_Claim) (rc : I64),
      ((claim.reason.size + 52 : Nat) : Int) ≤ i64MaxInt →
      rc.toInt < 0 →
      verify_claim claim rc =
        .ok { status := .FAIL, message := claim.reason ++ sNegRowCount ++ odinFormatI64 rc }) ∧
    -- Fix 1b (concrete): AT_MOST_ONE, NONE, EXACTLY_ONE, UNKNOWN all FAIL on -1 and i64Min
    (verifyClaimSpec { proof := .AT_MOST_ONE, reason := wLimit1 } (-1 : I64)).status = .FAIL ∧
    (verifyClaimSpec { proof := .AT_MOST_ONE, reason := wLimit1 } wI64Min).status = .FAIL ∧
    (verifyClaimSpec { proof := .NONE, reason := wLimit0 } (-1 : I64)).status = .FAIL ∧
    (verifyClaimSpec { proof := .EXACTLY_ONE, reason := wPkEq } (-1 : I64)).status = .FAIL ∧
    (verifyClaimSpec { proof := .UNKNOWN, reason := wLimit1 } (-1 : I64)).status = .FAIL ∧
    -- Fix 2 (universal): record(nil, c) is a safe no-op (zero UB)
    (∀ c : Check, record none c = .ok none) ∧
    -- Fix 3: record saturates at i64MaxInt instead of wrapping to i64MinInt
    record (some { pass := wI64Max, fail := 0, unchecked := 0 }) { status := .PASS, message := #[] } =
      .ok (some { pass := wI64Max, fail := 0, unchecked := 0 }) ∧
    record (some { pass := 0, fail := wI64Max, unchecked := 0 }) { status := .FAIL, message := #[] } =
      .ok (some { pass := 0, fail := wI64Max, unchecked := 0 }) ∧
    record (some { pass := 0, fail := 0, unchecked := wI64Max }) { status := .UNCHECKED, message := #[] } =
      .ok (some { pass := 0, fail := 0, unchecked := wI64Max }) ∧
    -- Golden summary checks (incl. 0, -1, i64MaxInt, i64MinInt)
    summary { pass := 0, fail := 0, unchecked := 0 } = .ok wSummaryZero ∧
    summary { pass := wI64Max, fail := wI64Min, unchecked := -1 } = .ok wSummaryExtremes := by
  have hFix1a : ∀ (claim : uop_Claim) (rc : I64),
      ((claim.reason.size + 52 : Nat) : Int) ≤ i64MaxInt →
      rc.toInt < 0 →
      verify_claim claim rc =
        .ok { status := .FAIL, message := claim.reason ++ sNegRowCount ++ odinFormatI64 rc } := by
    intro claim rc hsz hneg
    rw [verify_claim_exact claim rc hsz]
    unfold verifyClaimSpec
    have h0 : (0 : I64).toInt = 0 := rfl
    have hlt : rc < (0 : I64) := Int64.lt_iff_toInt_lt.mpr (by rw [h0]; exact hneg)
    simp only [hlt, ↓reduceIte]
  refine ⟨hFix1a, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(record_exact_and_monotonic _ _).2.1]; rfl
  · rw [(record_exact_and_monotonic _ _).2.1]; rfl
  · rw [(record_exact_and_monotonic _ _).2.1]; rfl
  · rw [(summary_exact_and_injective _ {}).1]; rfl
  · rw [(summary_exact_and_injective _ {}).1]; rfl

end TinyQueryVerified.Stage24OracleProof
