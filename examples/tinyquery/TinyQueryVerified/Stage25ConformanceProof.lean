import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage25ConformanceCaptured
import TinyQueryVerified.Stage25ConformanceSpec

namespace TinyQueryVerified.Stage25ConformanceProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage25ConformanceCaptured
open TinyQueryVerified.Stage25ConformanceSpec

/-! ## Shared `odinStringConcatenate` and `odinFormatI64` helpers -/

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

private theorem concat4_loop (a b c d : OdinString) :
    odinStringJoinLoop #[a, b, c, d] #[] 1 a = a ++ b ++ c ++ d := by
  have hs : (#[a, b, c, d] : Array OdinString).size = 4 := rfl
  rw [odinStringJoinLoop]
  have h1 : (1 : Nat) < (#[a, b, c, d] : Array OdinString).size := by rw [hs]; decide
  simp only [h1, ↓reduceDIte]
  rw [odinStringJoinLoop]
  have h2 : (2 : Nat) < (#[a, b, c, d] : Array OdinString).size := by rw [hs]; decide
  simp only [h2, ↓reduceDIte]
  rw [odinStringJoinLoop]
  have h3 : (3 : Nat) < (#[a, b, c, d] : Array OdinString).size := by rw [hs]; decide
  simp only [h3, ↓reduceDIte]
  rw [odinStringJoinLoop]
  have h4 : ¬ ((4 : Nat) < (#[a, b, c, d] : Array OdinString).size) := by rw [hs]; decide
  simp only [h4, ↓reduceDIte]
  have hg1 : (#[a, b, c, d] : Array OdinString)[1]'h1 = b := rfl
  have hg2 : (#[a, b, c, d] : Array OdinString)[2]'h2 = c := rfl
  have hg3 : (#[a, b, c, d] : Array OdinString)[3]'h3 = d := rfl
  rw [hg1, hg2, hg3, Array.append_empty, Array.append_empty, Array.append_empty]

private theorem concat4_ok (a b c d : OdinString)
    (hsz : ((a.size + b.size + c.size + d.size : Nat) : Int) ≤ i64MaxInt) :
    odinStringConcatenate #[a, b, c, d] = .ok (a ++ b ++ c ++ d) := by
  have hs : (#[a, b, c, d] : Array OdinString).size = 4 := rfl
  unfold odinStringConcatenate odinStringJoin
  have hne : ¬ ((#[a, b, c, d] : Array OdinString).size = 0) := by rw [hs]; decide
  have h1 : ¬ ((#[a, b, c, d].size : Int) > i64MaxInt) := by rw [hs]; unfold i64MaxInt; omega
  have h2 : ¬ (((#[] : OdinString).size : Int) > i64MaxInt) := by unfold i64MaxInt; decide
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte]
  have hg0 : (#[a, b, c, d] : Array OdinString)[0]'(by rw [hs]; decide) = a := rfl
  rw [hg0, concat4_loop]
  have hres : ¬ (((a ++ b ++ c ++ d).size : Int) > i64MaxInt) := by
    rw [Array.size_append, Array.size_append, Array.size_append]; omega
  simp only [hres, ↓reduceIte]

private theorem concat4_ub (a b c d : OdinString)
    (hov : ((a.size + b.size + c.size + d.size : Nat) : Int) > i64MaxInt) :
    odinStringConcatenate #[a, b, c, d] = .ub "strings.join: result length overflows i64" := by
  have hs : (#[a, b, c, d] : Array OdinString).size = 4 := rfl
  unfold odinStringConcatenate odinStringJoin
  have hne : ¬ ((#[a, b, c, d] : Array OdinString).size = 0) := by rw [hs]; decide
  have h1 : ¬ ((#[a, b, c, d].size : Int) > i64MaxInt) := by rw [hs]; unfold i64MaxInt; omega
  have h2 : ¬ (((#[] : OdinString).size : Int) > i64MaxInt) := by unfold i64MaxInt; decide
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte]
  have hg0 : (#[a, b, c, d] : Array OdinString)[0]'(by rw [hs]; decide) = a := rfl
  rw [hg0, concat4_loop]
  have hres : ((a ++ b ++ c ++ d).size : Int) > i64MaxInt := by
    rw [Array.size_append, Array.size_append, Array.size_append]; omega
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

private theorem formatNatDigits_len_ge_strict :
    ∀ fuel n acc k, k < fuel → n ≥ 10 ^ k → (odinFormatNatDigits n acc fuel).length ≥ acc.length + k + 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hk _; omega
  | succ f ih =>
    intro n acc k hk hge
    unfold odinFormatNatDigits
    cases k with
    | zero =>
      by_cases hq : n / 10 == 0
      · simp only [hq, ↓reduceIte, List.length_cons]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        have hrec : ∀ g m a, (odinFormatNatDigits m a g).length ≥ a.length := by
          intro g
          induction g with
          | zero => intro m a; simp [odinFormatNatDigits]
          | succ g' ihg =>
            intro m a; unfold odinFormatNatDigits
            by_cases hqm : m / 10 == 0
            · simp only [hqm, ↓reduceIte, List.length_cons]; omega
            · simp only [hqm, Bool.false_eq_true, ↓reduceIte]
              have hr := ihg (m / 10) (UInt8.ofNat (48 + m % 10) :: a)
              simp only [List.length_cons] at hr; omega
        have hr := hrec f (n / 10) (UInt8.ofNat (48 + n % 10) :: acc)
        simp only [List.length_cons] at hr; omega
    | succ k' =>
      have hp : 10 ^ (k' + 1) = 10 ^ k' * 10 := Nat.pow_succ 10 k'
      have hqpos : n / 10 ≥ 10 ^ k' := by omega
      have h1 : 1 ≤ 10 ^ k' := Nat.one_le_pow k' 10 (by decide)
      have hqne : (n / 10 == 0) = false := beq_false_of_ne (by omega)
      simp only [hqne, Bool.false_eq_true, ↓reduceIte]
      have hr := ih (n / 10) (UInt8.ofNat (48 + n % 10) :: acc) k' (by omega) hqpos
      simp only [List.length_cons] at hr; omega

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

private theorem formatI64_no_byte_outside_digits_minus (x : I64) (c : UInt8)
    (hc1 : c ≠ (45 : UInt8)) (hc2 : c < (48 : UInt8) ∨ (57 : UInt8) < c) :
    ∀ b ∈ (odinFormatI64 x).toList, b ≠ c := by
  unfold odinFormatI64
  dsimp only
  have hall := formatNatDigits_all_digits 20 x.toInt.natAbs [] (fun _ h => nomatch h)
  by_cases hneg : x.toInt < 0
  · simp only [hneg, ↓reduceIte, List.toList_toArray]
    intro b hb heq
    subst heq
    rcases List.mem_cons.mp hb with h | hb'
    · exact hc1 h
    · have ⟨hlo, hhi⟩ := hall b hb'
      rcases hc2 with hlt | hgt
      · exact absurd (UInt8.le_iff_toNat_le.mp hlo) (by have := UInt8.lt_iff_toNat_lt.mp hlt; omega)
      · exact absurd (UInt8.le_iff_toNat_le.mp hhi) (by have := UInt8.lt_iff_toNat_lt.mp hgt; omega)
  · simp only [hneg, ↓reduceIte, List.toList_toArray]
    intro b hb heq
    subst heq
    have ⟨hlo, hhi⟩ := hall b hb
    rcases hc2 with hlt | hgt
    · exact absurd (UInt8.le_iff_toNat_le.mp hlo) (by have := UInt8.lt_iff_toNat_lt.mp hlt; omega)
    · exact absurd (UInt8.le_iff_toNat_le.mp hhi) (by have := UInt8.lt_iff_toNat_lt.mp hgt; omega)

private theorem formatI64_no_colon (x : I64) : ∀ b ∈ (odinFormatI64 x).toList, b ≠ (58 : UInt8) :=
  formatI64_no_byte_outside_digits_minus x 58 (by decide) (Or.inr (by decide))

private theorem formatI64_no_pipe (x : I64) : ∀ b ∈ (odinFormatI64 x).toList, b ≠ (124 : UInt8) :=
  formatI64_no_byte_outside_digits_minus x 124 (by decide) (Or.inr (by decide))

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

private theorem list_append_eq_same_len {α : Type} :
    ∀ (a1 a2 b1 b2 : List α), a1.length = a2.length → a1 ++ b1 = a2 ++ b2 → a1 = a2 ∧ b1 = b2 := by
  intro a1
  induction a1 with
  | nil =>
    intro a2 b1 b2 hlen h
    cases a2 with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro a2 b1 b2 hlen h
    cases a2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ⟨hxy, htail⟩ := List.cons.inj h
      subst hxy
      have ⟨hxs, hb⟩ := ih ys b1 b2 hlen htail
      exact ⟨congrArg (List.cons x) hxs, hb⟩

private theorem int64_ofInt_toInt_nat {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  unfold i64MaxInt at h
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-! ## 1. Exact formatting specifications for all 4 canonical encoders -/

theorem canonical_exact :
    canonical_null = .ok canonicalNullSpec ∧
    (∀ v : I64, canonical_int v = .ok (canonicalIntSpec v)) ∧
    (∀ v : OdinBool, canonical_bool v = .ok (canonicalBoolSpec v)) ∧
    (∀ v : OdinString, ((v.size + 23 : Nat) : Int) ≤ i64MaxInt →
      canonical_str v = .ok (canonicalStrSpec v)) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro v
    unfold canonical_int canonicalIntSpec sI
    have hfsz := formatI64_size_le v
    change odinStringConcatenate #[#[73], odinFormatI64 v] = .ok (#[73] ++ odinFormatI64 v)
    exact concat2_ok #[73] (odinFormatI64 v) (by simp; unfold i64MaxInt; omega)
  · intro v
    cases v <;> rfl
  · intro v hsz
    unfold canonical_str canonicalStrSpec sS sColon sliceLen
    have hle : ¬ ((v.size : Int) > i64MaxInt) := by omega
    simp only [hle, ↓reduceIte, result_bind_ok]
    have hfsz := formatI64_size_le (Int64.ofInt v.size)
    change odinStringConcatenate #[#[83], odinFormatI64 (Int64.ofInt v.size), #[58], v] =
      .ok (#[83] ++ odinFormatI64 (Int64.ofInt v.size) ++ #[58] ++ v)
    exact concat4_ok #[83] (odinFormatI64 (Int64.ofInt v.size)) #[58] v
      (by simp; omega)

/-! ## 2. Zero prefix ambiguity of `canonical_str` (`S<len>:<bytes>`) -/

theorem canonical_str_prefix_free (s1 s2 r1 r2 : OdinString)
    (h1 : (s1.size : Int) ≤ i64MaxInt) (h2 : (s2.size : Int) ≤ i64MaxInt)
    (heq : canonicalStrSpec s1 ++ r1 = canonicalStrSpec s2 ++ r2) :
    s1 = s2 ∧ r1 = r2 := by
  have hl : (canonicalStrSpec s1 ++ r1).toList = (canonicalStrSpec s2 ++ r2).toList :=
    congrArg Array.toList heq
  unfold canonicalStrSpec sS sColon at hl
  simp only [Array.toList_append, List.append_assoc] at hl
  change (83 : UInt8) :: ((odinFormatI64 (Int64.ofInt s1.size)).toList ++ (58 : UInt8) :: (s1.toList ++ r1.toList)) =
         (83 : UInt8) :: ((odinFormatI64 (Int64.ofInt s2.size)).toList ++ (58 : UInt8) :: (s2.toList ++ r2.toList)) at hl
  have htail := (List.cons.inj hl).2
  have ⟨hfmtL, hrest⟩ := list_split_delim (58 : UInt8) _ _ _ _
    (formatI64_no_colon (Int64.ofInt s1.size))
    (formatI64_no_colon (Int64.ofInt s2.size))
    htail
  have hi : Int64.ofInt (s1.size : Int) = Int64.ofInt (s2.size : Int) :=
    formatI64_injective (Array.ext' hfmtL)
  have hsz : s1.size = s2.size := by
    have ht := congrArg Int64.toInt hi
    rw [int64_ofInt_toInt_nat h1, int64_ofInt_toInt_nat h2] at ht
    omega
  have hlen : s1.toList.length = s2.toList.length := by
    simp only [Array.length_toList]; exact hsz
  have ⟨hsL, hrL⟩ := list_append_eq_same_len s1.toList s2.toList r1.toList r2.toList hlen hrest
  exact ⟨Array.ext' hsL, Array.ext' hrL⟩

/-! ## 3. Full within-type injectivity -/

theorem canonical_within_type_injective :
    (∀ v1 v2 : I64, canonical_int v1 = canonical_int v2 ↔ v1 = v2) ∧
    (∀ b1 b2 : OdinBool, canonical_bool b1 = canonical_bool b2 ↔ b1 = b2) ∧
    (∀ s1 s2 : OdinString,
      ((s1.size + 23 : Nat) : Int) ≤ i64MaxInt →
      ((s2.size + 23 : Nat) : Int) ≤ i64MaxInt →
      (canonical_str s1 = canonical_str s2 ↔ s1 = s2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v1 v2
    constructor
    · intro h
      rw [canonical_exact.2.1 v1, canonical_exact.2.1 v2] at h
      have hsp := Result.ok.inj h
      have hl : (canonicalIntSpec v1).toList = (canonicalIntSpec v2).toList := congrArg Array.toList hsp
      unfold canonicalIntSpec sI at hl
      simp only [Array.toList_append] at hl
      have htail : (odinFormatI64 v1).toList = (odinFormatI64 v2).toList := (List.cons.inj hl).2
      exact formatI64_injective (Array.ext' htail)
    · intro h; rw [h]
  · intro b1 b2
    cases b1 <;> cases b2 <;> decide
  · intro s1 s2 h1 h2
    constructor
    · intro h
      rw [canonical_exact.2.2.2 s1 h1, canonical_exact.2.2.2 s2 h2] at h
      have hsp := Result.ok.inj h
      have happ : canonicalStrSpec s1 ++ #[] = canonicalStrSpec s2 ++ #[] := by
        simp [hsp]
      exact (canonical_str_prefix_free s1 s2 #[] #[] (by omega) (by omega) happ).1
    · intro h; rw [h]

/-! ## 4. Full cross-type injectivity (all pairs disjoint + unified sum type) -/

private theorem head_byte_canonical_null : (canonicalNullSpec).toList.head? = some (78 : UInt8) := rfl

private theorem head_byte_canonical_int (v : I64) :
    (canonicalIntSpec v).toList.head? = some (73 : UInt8) := by
  unfold canonicalIntSpec sI
  simp [Array.toList_append]

private theorem head_byte_canonical_bool (b : OdinBool) :
    (canonicalBoolSpec b).toList.head? = some (66 : UInt8) := by
  cases b <;> rfl

private theorem head_byte_canonical_str (s : OdinString) :
    (canonicalStrSpec s).toList.head? = some (83 : UInt8) := by
  unfold canonicalStrSpec sS sColon
  simp [Array.toList_append]

private theorem canonical_str_ok_or_ub (s : OdinString) :
    (∃ out, canonical_str s = .ok out ∧ out.toList.head? = some (83 : UInt8)) ∨
    (∃ msg, canonical_str s = .ub msg) := by
  unfold canonical_str sliceLen
  by_cases hlen : (s.size : Int) > i64MaxInt
  · right; exact ⟨"slice length overflows i64", by simp [hlen, Bind.bind]⟩
  · simp only [hlen, ↓reduceIte, result_bind_ok]
    by_cases hov : (((#[83] : OdinString).size + (odinFormatI64 (Int64.ofInt s.size)).size +
        (#[58] : OdinString).size + s.size : Nat) : Int) > i64MaxInt
    · right
      exact ⟨"strings.join: result length overflows i64",
        concat4_ub #[83] (odinFormatI64 (Int64.ofInt s.size)) #[58] s hov⟩
    · left
      refine ⟨canonicalStrSpec s, ?_, head_byte_canonical_str s⟩
      exact concat4_ok #[83] (odinFormatI64 (Int64.ofInt s.size)) #[58] s (by omega)

theorem canonical_cross_type_injective :
    (∀ v : I64, canonical_null ≠ canonical_int v) ∧
    (∀ b : OdinBool, canonical_null ≠ canonical_bool b) ∧
    (∀ s : OdinString, canonical_null ≠ canonical_str s) ∧
    (∀ (v : I64) (b : OdinBool), canonical_int v ≠ canonical_bool b) ∧
    (∀ (v : I64) (s : OdinString), canonical_int v ≠ canonical_str s) ∧
    (∀ (b : OdinBool) (s : OdinString), canonical_bool b ≠ canonical_str s) ∧
    (∀ a b : CanonicalVal, canonicalValValid a → canonicalValValid b →
      (canonicalValSpec a = canonicalValSpec b ↔ a = b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v h
    rw [canonical_exact.1, canonical_exact.2.1 v] at h
    have hh := congrArg (fun x => x.toList.head?) (Result.ok.inj h)
    rw [head_byte_canonical_null, head_byte_canonical_int] at hh
    exact absurd hh (by decide)
  · intro b h
    rw [canonical_exact.1, canonical_exact.2.2.1 b] at h
    have hh := congrArg (fun x => x.toList.head?) (Result.ok.inj h)
    rw [head_byte_canonical_null, head_byte_canonical_bool] at hh
    exact absurd hh (by decide)
  · intro s h
    rw [canonical_exact.1] at h
    rcases canonical_str_ok_or_ub s with ⟨out, hok, hhead⟩ | ⟨msg, hub⟩
    · rw [hok] at h
      have hh := congrArg (fun x => x.toList.head?) (Result.ok.inj h)
      rw [head_byte_canonical_null, hhead] at hh
      exact absurd hh (by decide)
    · rw [hub] at h; cases h
  · intro v b h
    rw [canonical_exact.2.1 v, canonical_exact.2.2.1 b] at h
    have hh := congrArg (fun x => x.toList.head?) (Result.ok.inj h)
    rw [head_byte_canonical_int, head_byte_canonical_bool] at hh
    exact absurd hh (by decide)
  · intro v s h
    rw [canonical_exact.2.1 v] at h
    rcases canonical_str_ok_or_ub s with ⟨out, hok, hhead⟩ | ⟨msg, hub⟩
    · rw [hok] at h
      have hh := congrArg (fun x => x.toList.head?) (Result.ok.inj h)
      rw [head_byte_canonical_int, hhead] at hh
      exact absurd hh (by decide)
    · rw [hub] at h; cases h
  · intro b s h
    rw [canonical_exact.2.2.1 b] at h
    rcases canonical_str_ok_or_ub s with ⟨out, hok, hhead⟩ | ⟨msg, hub⟩
    · rw [hok] at h
      have hh := congrArg (fun x => x.toList.head?) (Result.ok.inj h)
      rw [head_byte_canonical_bool, hhead] at hh
      exact absurd hh (by decide)
    · rw [hub] at h; cases h
  · intro a b ha hb
    constructor
    · intro h
      have hh := congrArg (fun x => x.toList.head?) h
      cases a <;> cases b
      · rfl
      · unfold canonicalValSpec at hh; rw [head_byte_canonical_null, head_byte_canonical_int] at hh; exact absurd hh (by decide)
      · unfold canonicalValSpec at hh; rw [head_byte_canonical_null, head_byte_canonical_bool] at hh; exact absurd hh (by decide)
      · unfold canonicalValSpec at hh; rw [head_byte_canonical_null, head_byte_canonical_str] at hh; exact absurd hh (by decide)
      · unfold canonicalValSpec at hh; rw [head_byte_canonical_int, head_byte_canonical_null] at hh; exact absurd hh (by decide)
      · rename_i v1 v2
        unfold canonicalValSpec canonicalIntSpec sI at h
        have hl : (odinFormatI64 v1).toList = (odinFormatI64 v2).toList := by
          have := congrArg Array.toList h
          simp only [Array.toList_append] at this
          exact (List.cons.inj this).2
        exact congrArg CanonicalVal.int (formatI64_injective (Array.ext' hl))
      · unfold canonicalValSpec at hh; rw [head_byte_canonical_int, head_byte_canonical_bool] at hh; exact absurd hh (by decide)
      · unfold canonicalValSpec at hh; rw [head_byte_canonical_int, head_byte_canonical_str] at hh; exact absurd hh (by decide)
      · unfold canonicalValSpec at hh; rw [head_byte_canonical_bool, head_byte_canonical_null] at hh; exact absurd hh (by decide)
      · unfold canonicalValSpec at hh; rw [head_byte_canonical_bool, head_byte_canonical_int] at hh; exact absurd hh (by decide)
      · rename_i b1 b2
        cases b1 <;> cases b2 <;> first | rfl | exact absurd h (by decide)
      · unfold canonicalValSpec at hh; rw [head_byte_canonical_bool, head_byte_canonical_str] at hh; exact absurd hh (by decide)
      · unfold canonicalValSpec at hh; rw [head_byte_canonical_str, head_byte_canonical_null] at hh; exact absurd hh (by decide)
      · unfold canonicalValSpec at hh; rw [head_byte_canonical_str, head_byte_canonical_int] at hh; exact absurd hh (by decide)
      · unfold canonicalValSpec at hh; rw [head_byte_canonical_str, head_byte_canonical_bool] at hh; exact absurd hh (by decide)
      · rename_i s1 s2
        unfold canonicalValSpec at h
        have happ : canonicalStrSpec s1 ++ #[] = canonicalStrSpec s2 ++ #[] := by simp [h]
        exact congrArg CanonicalVal.str (canonical_str_prefix_free s1 s2 #[] #[] ha hb happ).1
    · intro h; rw [h]

/-! ## 5. Universal row-key sequence injectivity under `'|'` separation -/

private theorem canonicalRowKeyList_nonempty :
    ∀ v vs, canonicalRowKeyList (v :: vs) ≠ [] := by
  intro v vs
  cases vs with
  | nil =>
    unfold canonicalRowKeyList
    cases v with
    | null => decide
    | int x =>
      unfold canonicalValSpec canonicalIntSpec sI
      simp [Array.toList_append]
    | bool b => cases b <;> decide
    | str s =>
      unfold canonicalValSpec canonicalStrSpec sS sColon
      simp [Array.toList_append]
  | cons v' vs' =>
    unfold canonicalRowKeyList
    cases v with
    | null => simp [canonicalValSpec, canonicalNullSpec, sN]
    | int x => simp [canonicalValSpec, canonicalIntSpec, sI, Array.toList_append]
    | bool b => cases b <;> simp [canonicalValSpec, canonicalBoolSpec, sB1, sB0]
    | str s => simp [canonicalValSpec, canonicalStrSpec, sS, sColon, Array.toList_append]

private theorem canonicalRowKeyList_step_eq (v1 v2 : CanonicalVal) (t1 t2 : List CanonicalVal)
    (hv1 : canonicalValValid v1) (hv2 : canonicalValValid v2)
    (heq : canonicalRowKeyList (v1 :: t1) = canonicalRowKeyList (v2 :: t2)) :
    v1 = v2 ∧ ((t1 = [] ∧ t2 = []) ∨ (t1 ≠ [] ∧ t2 ≠ [] ∧ canonicalRowKeyList t1 = canonicalRowKeyList t2)) := by
  -- Helper to express canonicalRowKeyList (v :: t) as (canonicalValSpec v).toList ++ suffix
  have hform : ∀ v t, canonicalRowKeyList (v :: t) =
      (canonicalValSpec v).toList ++ (match t with | [] => [] | _ :: _ => (124 : UInt8) :: canonicalRowKeyList t) := by
    intro v t
    cases t <;> simp [canonicalRowKeyList]
  rw [hform v1 t1, hform v2 t2] at heq
  let suf1 := match t1 with | [] => [] | _ :: _ => (124 : UInt8) :: canonicalRowKeyList t1
  let suf2 := match t2 with | [] => [] | _ :: _ => (124 : UInt8) :: canonicalRowKeyList t2
  change (canonicalValSpec v1).toList ++ suf1 = (canonicalValSpec v2).toList ++ suf2 at heq
  have hsuf_imp : suf1 = suf2 → (t1 = [] ∧ t2 = []) ∨ (t1 ≠ [] ∧ t2 ≠ [] ∧ canonicalRowKeyList t1 = canonicalRowKeyList t2) := by
    intro hs
    cases t1 with
    | nil =>
      cases t2 with
      | nil => exact Or.inl ⟨rfl, rfl⟩
      | cons _ _ => simp [suf1, suf2] at hs
    | cons _ _ =>
      cases t2 with
      | nil => simp [suf1, suf2] at hs
      | cons _ _ =>
        simp only [suf1, suf2, List.cons.injEq, true_and] at hs
        exact Or.inr ⟨by simp, by simp, hs⟩
  -- Inspect tag byte (byte 0)
  have hhead : ((canonicalValSpec v1).toList ++ suf1).head? = ((canonicalValSpec v2).toList ++ suf2).head? :=
    congrArg List.head? heq
  cases v1 with
  | null =>
    cases v2 with
    | null =>
      unfold canonicalValSpec canonicalNullSpec sN at heq
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, hsuf_imp heq⟩
    | int x =>
      unfold canonicalValSpec canonicalNullSpec canonicalIntSpec sN sI at hhead
      simp [Array.toList_append] at hhead
    | bool b =>
      cases b <;> (unfold canonicalValSpec canonicalNullSpec canonicalBoolSpec sN sB1 sB0 at hhead; simp at hhead)
    | str s =>
      unfold canonicalValSpec canonicalNullSpec canonicalStrSpec sN sS sColon at hhead
      simp [Array.toList_append] at hhead
  | int x1 =>
    cases v2 with
    | null =>
      unfold canonicalValSpec canonicalNullSpec canonicalIntSpec sN sI at hhead
      simp [Array.toList_append] at hhead
    | int x2 =>
      unfold canonicalValSpec canonicalIntSpec sI at heq
      simp only [Array.toList_append, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at heq
      cases t1 with
      | nil =>
        cases t2 with
        | nil =>
          simp only [suf1, suf2, List.append_nil] at heq
          exact ⟨congrArg CanonicalVal.int (formatI64_injective (Array.ext' heq)), Or.inl ⟨rfl, rfl⟩⟩
        | cons u2 us2 =>
          simp only [suf1, suf2, List.append_nil] at heq
          have hmem : (124 : UInt8) ∈ (odinFormatI64 x1).toList := by
            rw [heq]; exact List.mem_append_right _ List.mem_cons_self
          exact absurd rfl (formatI64_no_pipe x1 124 hmem)
      | cons u1 us1 =>
        cases t2 with
        | nil =>
          simp only [suf1, suf2, List.append_nil] at heq
          have hmem : (124 : UInt8) ∈ (odinFormatI64 x2).toList := by
            rw [← heq]; exact List.mem_append_right _ List.mem_cons_self
          exact absurd rfl (formatI64_no_pipe x2 124 hmem)
        | cons u2 us2 =>
          simp only [suf1, suf2] at heq
          have ⟨hfmtL, hrest⟩ := list_split_delim (124 : UInt8) _ _ _ _
            (formatI64_no_pipe x1) (formatI64_no_pipe x2) heq
          exact ⟨congrArg CanonicalVal.int (formatI64_injective (Array.ext' hfmtL)),
            Or.inr ⟨by simp, by simp, hrest⟩⟩
    | bool b =>
      cases b <;> (unfold canonicalValSpec canonicalIntSpec canonicalBoolSpec sI sB1 sB0 at hhead; simp [Array.toList_append] at hhead)
    | str s =>
      unfold canonicalValSpec canonicalIntSpec canonicalStrSpec sI sS sColon at hhead
      simp [Array.toList_append] at hhead
  | bool b1 =>
    cases v2 with
    | null =>
      cases b1 <;> (unfold canonicalValSpec canonicalNullSpec canonicalBoolSpec sN sB1 sB0 at hhead; simp at hhead)
    | int x =>
      cases b1 <;> (unfold canonicalValSpec canonicalIntSpec canonicalBoolSpec sI sB1 sB0 at hhead; simp [Array.toList_append] at hhead)
    | bool b2 =>
      cases b1 <;> cases b2
      · unfold canonicalValSpec canonicalBoolSpec sB0 at heq
        simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
        exact ⟨rfl, hsuf_imp heq⟩
      · unfold canonicalValSpec canonicalBoolSpec sB0 sB1 at heq; simp at heq
      · unfold canonicalValSpec canonicalBoolSpec sB0 sB1 at heq; simp at heq
      · unfold canonicalValSpec canonicalBoolSpec sB1 at heq
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
        exact ⟨rfl, hsuf_imp heq⟩
    | str s =>
      cases b1 <;> (unfold canonicalValSpec canonicalBoolSpec canonicalStrSpec sB1 sB0 sS sColon at hhead; simp [Array.toList_append] at hhead)
  | str s1 =>
    cases v2 with
    | null =>
      unfold canonicalValSpec canonicalNullSpec canonicalStrSpec sN sS sColon at hhead
      simp [Array.toList_append] at hhead
    | int x =>
      unfold canonicalValSpec canonicalIntSpec canonicalStrSpec sI sS sColon at hhead
      simp [Array.toList_append] at hhead
    | bool b =>
      cases b <;> (unfold canonicalValSpec canonicalBoolSpec canonicalStrSpec sB1 sB0 sS sColon at hhead; simp [Array.toList_append] at hhead)
    | str s2 =>
      unfold canonicalValSpec at heq
      have happ : canonicalStrSpec s1 ++ suf1.toArray = canonicalStrSpec s2 ++ suf2.toArray := by
        apply Array.ext'
        simp only [Array.toList_append]
        exact heq
      have ⟨hs, hsr⟩ := canonical_str_prefix_free s1 s2 suf1.toArray suf2.toArray hv1 hv2 happ
      have hsuf : suf1 = suf2 := congrArg Array.toList hsr
      exact ⟨congrArg CanonicalVal.str hs, hsuf_imp hsuf⟩

private theorem canonicalRowKeyList_injective :
    ∀ (r1 r2 : List CanonicalVal),
      (∀ v ∈ r1, canonicalValValid v) →
      (∀ v ∈ r2, canonicalValValid v) →
      canonicalRowKeyList r1 = canonicalRowKeyList r2 → r1 = r2 := by
  intro r1
  induction r1 with
  | nil =>
    intro r2 _ _ heq
    cases r2 with
    | nil => rfl
    | cons v2 t2 => exact absurd heq.symm (canonicalRowKeyList_nonempty v2 t2)
  | cons v1 t1 ih =>
    intro r2 hr1 hr2 heq
    cases r2 with
    | nil => exact absurd heq (canonicalRowKeyList_nonempty v1 t1)
    | cons v2 t2 =>
      have hv1 := hr1 v1 List.mem_cons_self
      have hv2 := hr2 v2 List.mem_cons_self
      have ⟨hv, ht⟩ := canonicalRowKeyList_step_eq v1 v2 t1 t2 hv1 hv2 heq
      subst hv
      rcases ht with ⟨rfl, rfl⟩ | ⟨_, _, htail⟩
      · rfl
      · have hteq := ih t2
          (fun v h => hr1 v (List.mem_cons_of_mem _ h))
          (fun v h => hr2 v (List.mem_cons_of_mem _ h))
          htail
        rw [hteq]

theorem canonical_row_key_injective (r1 r2 : List CanonicalVal)
    (h1 : ∀ v ∈ r1, canonicalValValid v) (h2 : ∀ v ∈ r2, canonicalValValid v) :
    canonicalRowKeySpec r1 = canonicalRowKeySpec r2 ↔ r1 = r2 := by
  constructor
  · intro h
    have hl : canonicalRowKeyList r1 = canonicalRowKeyList r2 := by
      have := congrArg Array.toList h
      unfold canonicalRowKeySpec at this
      exact this
    exact canonicalRowKeyList_injective r1 r2 h1 h2 hl
  · intro h; rw [h]

/-! ## 6. Length-overflow UB boundary in `canonical_str` + golden witnesses -/

/-- Exact length-overflow UB boundary for `conformance.odin:canonical_str` and golden vectors:
1. For any valid `OdinString` with `i64MaxInt - 20 ≤ v.size ≤ i64MaxInt`, `len(v)` formats as 19 decimal
   digits, so `"S" ++ format(len(v)) ++ ":" ++ v` has total length `v.size + 21 > i64MaxInt`, overflowing
   64-bit signed string length in `fmt.tprintf("S{0}:{1}", len(v), v)`.
2. For `v.size > i64MaxInt`, `len(v)` itself overflows `i64`.
3. Golden formatting checks for NULL, BOOL, INT (`0`, `-1`, `i64Min`, `i64Max`), STRING (`""`, `"a|I1"`, `"0:N"`),
   and pipe-delimited row-key non-collision between 1-col `["a|I1"]` and 2-col `["a", 1]`. -/
theorem canonical_str_overflow_and_golden :
    (∀ v : OdinString,
      i64MaxInt - 20 ≤ (v.size : Int) → (v.size : Int) ≤ i64MaxInt →
      canonical_str v = .ub "strings.join: result length overflows i64") ∧
    (∀ v : OdinString,
      (v.size : Int) > i64MaxInt →
      canonical_str v = .ub "slice length overflows i64") ∧
    canonical_null = .ok sN ∧
    canonical_bool true = .ok sB1 ∧
    canonical_bool false = .ok sB0 ∧
    canonical_int (0 : I64) = .ok wInt0 ∧
    canonical_int (-1 : I64) = .ok wIntNeg1 ∧
    canonical_int wI64Max = .ok wIntMax ∧
    canonical_int wI64Min = .ok wIntMin ∧
    canonical_str #[] = .ok wStrEmptyEnc ∧
    canonical_str wStrPipe = .ok wStrPipeEnc ∧
    canonical_str wStrColon = .ok wStrColonEnc ∧
    canonicalRowKeySpec [.str wStrPipe] ≠ canonicalRowKeySpec [.str wStrA, .int (1 : I64)] := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hlo hhi
    unfold canonical_str sliceLen
    have hnotgt : ¬ ((v.size : Int) > i64MaxInt) := by omega
    simp only [hnotgt, ↓reduceIte, result_bind_ok]
    have htoInt : (Int64.ofInt (v.size : Int)).toInt = (v.size : Int) :=
      int64_ofInt_toInt_nat hhi
    have hge18 : (Int64.ofInt (v.size : Int)).toInt.natAbs ≥ 10 ^ 18 := by
      rw [htoInt]
      unfold i64MaxInt at hlo
      omega
    have hfmtGe : (odinFormatI64 (Int64.ofInt (v.size : Int))).size ≥ 19 := by
      unfold odinFormatI64
      dsimp only
      have hnonneg : ¬ ((Int64.ofInt (v.size : Int)).toInt < 0) := by rw [htoInt]; omega
      simp only [hnonneg, ↓reduceIte, List.size_toArray]
      have h := formatNatDigits_len_ge_strict 20 (Int64.ofInt (v.size : Int)).toInt.natAbs [] 18
        (by decide) hge18
      simp only [List.length_nil, Nat.zero_add] at h
      exact h
    exact concat4_ub #[83] (odinFormatI64 (Int64.ofInt v.size)) #[58] v
      (by simp; omega)
  · intro v hgt
    unfold canonical_str sliceLen
    simp [hgt, Bind.bind]
  · rw [canonical_exact.2.1]; rfl
  · rw [canonical_exact.2.1]; rfl
  · rw [canonical_exact.2.1]; rfl
  · rw [canonical_exact.2.1]; rfl
  · rw [canonical_exact.2.2.2 _ (by decide)]; rfl
  · rw [canonical_exact.2.2.2 _ (by decide)]; rfl
  · rw [canonical_exact.2.2.2 _ (by decide)]; rfl
  · decide

end TinyQueryVerified.Stage25ConformanceProof
