import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage22MongoPipeCaptured
import TinyQueryVerified.Stage22MongoPipeSpec

namespace TinyQueryVerified.Stage22MongoPipeProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage22MongoPipeCaptured
open TinyQueryVerified.Stage22MongoPipeSpec

/-! ## Shared `Int64` / string-index / ASCII helpers -/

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

private theorem int64_ge_iff (a b : Int64) : (a ≥ b) ↔ b.toInt ≤ a.toInt := by
  change b ≤ a ↔ b.toInt ≤ a.toInt
  exact Int64.le_iff_toInt_le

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
    have hk : 0 = k := Option.some.inj h
    omega
  · split at h
    · cases h
    · exact firstSubIndexAux_bounds s sub 0 _ k h

private theorem matchAt_single_iff (s : OdinString) (b : U8) (pos : Nat) (hpos : pos < s.size) :
    odinStringMatchAt s #[b] pos 1 = true ↔ s[pos]'hpos = b := by
  unfold odinStringMatchAt
  have h1 : pos + 0 < s.size := by omega
  have h2 : 0 < (#[b] : OdinString).size := by simp
  have hget : (#[b] : OdinString)[0]'h2 = b := rfl
  simp only [h1, h2, ↓reduceDIte, hget, Nat.add_zero]
  constructor
  · intro h
    cases heq : (s[pos]'hpos == b)
    · simp [heq] at h
    · exact beq_iff_eq.mp heq
  · intro h
    have heq : (s[pos]'hpos == b) = true := beq_iff_eq.mpr h
    simp only [hpos, ↓reduceDIte, heq, ↓reduceIte]
    rfl

private theorem firstSubIndexAux_min_byte (s : OdinString) (b : U8) (i rem k : Nat)
    (h : firstSubIndexAux s #[b] i rem = some k) :
    ∀ j (hj : j < s.size), i ≤ j → j < k → s[j]'hj ≠ b := by
  induction rem generalizing i with
  | zero => simp [firstSubIndexAux] at h
  | succ rem ih =>
    unfold firstSubIndexAux at h
    split at h
    · rename_i hle
      split at h
      · have hk : i = k := Option.some.inj h
        intro j _ hij hjk; omega
      · rename_i hnm
        intro j hj hij hjk
        by_cases hji : j = i
        · subst hji
          intro heq
          exact hnm ((matchAt_single_iff s b j hj).mpr heq)
        · exact ih (i + 1) h j hj (by omega) hjk
    · cases h

private theorem odinStringLastIndexAux_eq (s sub : OdinString) (n : Nat) :
    odinStringLastIndexAux s sub n =
      match lastSubIndexAux s sub n with
      | some k => Int64.ofNat k
      | none => (-1 : Int64) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold odinStringLastIndexAux lastSubIndexAux
    split
    · rfl
    · exact ih

private theorem odinStringLastIndex_eq (s sub : OdinString) (hs : (s.size : Int) ≤ i64MaxInt) :
    odinStringLastIndex s sub = .ok (match lastSubIndex s sub with
      | some k => Int64.ofNat k
      | none => (-1 : Int64)) := by
  unfold odinStringLastIndex lastSubIndex
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · rw [odinStringLastIndexAux_eq]

private theorem lastSubIndexAux_lt (s sub : OdinString) (n k : Nat)
    (h : lastSubIndexAux s sub n = some k) :
    k < n ∧ odinStringMatchAt s sub k sub.size = true := by
  induction n with
  | zero => simp [lastSubIndexAux] at h
  | succ n ih =>
    unfold lastSubIndexAux at h
    split at h
    · rename_i hm
      have hk : n = k := Option.some.inj h
      subst hk; exact ⟨Nat.lt_succ_self _, hm⟩
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩

private theorem lastSubIndexAux_max_byte (s : OdinString) (b : U8) (n k : Nat)
    (h : lastSubIndexAux s #[b] n = some k) :
    ∀ j (hj : j < s.size), k < j → j < n → s[j]'hj ≠ b := by
  induction n with
  | zero => intro j _ _ hjn; omega
  | succ n ih =>
    unfold lastSubIndexAux at h
    split at h
    · have hk : n = k := Option.some.inj h
      intro j _ hkj hjn; omega
    · rename_i hnm
      intro j hj hkj hjn
      by_cases hjn' : j = n
      · subst hjn'
        intro heq
        exact hnm ((matchAt_single_iff s b j hj).mpr heq)
      · exact ih h j hj hkj (by omega)

private theorem lastSubIndexAux_none_byte (s : OdinString) (b : U8) (n : Nat)
    (h : lastSubIndexAux s #[b] n = none) :
    ∀ j (hj : j < s.size), j < n → s[j]'hj ≠ b := by
  induction n with
  | zero => intro j _ hjn; omega
  | succ n ih =>
    unfold lastSubIndexAux at h
    split at h
    · cases h
    · rename_i hnm
      intro j hj hjn
      by_cases hjn' : j = n
      · subst hjn'
        intro heq
        exact hnm ((matchAt_single_iff s b j hj).mpr heq)
      · exact ih h j hj (by omega)

private theorem lastSubIndexAux_none_of_noByte (s : OdinString) (b : U8) (n : Nat)
    (hno : hasNoByte s b) (hn : n ≤ s.size) :
    lastSubIndexAux s #[b] n = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold lastSubIndexAux
    have hlt : n < s.size := by omega
    have hnm : ¬ (odinStringMatchAt s #[b] n (#[b] : OdinString).size = true) := by
      intro hm
      exact hno n hlt ((matchAt_single_iff s b n hlt).mp hm)
    simp only [hnm, ↓reduceIte]
    exact ih (by omega)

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

/-! ## 1. `qualifier` (`mongo_expr.odin:136`) -/

/-- Exact specification of `mongo_expr.odin:qualifier`. -/
theorem qualifier_exact (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    qualifier name = .ok (qualifierSpec name) := by
  unfold qualifier qualifierSpec
  have hdot : (#[(46 : U8)] : OdinString) = sDot := rfl
  rw [hdot, odinStringIndex_eq name sDot hmax]
  simp only [result_bind_ok]
  cases hidx : firstSubIndex name sDot with
  | none =>
    have hneg : ¬ ((-1 : Int64) ≥ (0 : Int64)) := by decide
    simp only [hneg, ↓reduceIte, result_pure_eq]
  | some k =>
    have hbk : k + 1 ≤ name.size := firstSubIndex_bounds name sDot k hidx
    have hk_toInt : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat (by omega)
    have hge : Int64.ofNat k ≥ (0 : Int64) := by
      rw [int64_ge_iff, hk_toInt]
      have h0 : (0 : Int64).toInt = 0 := by decide
      omega
    have hsub := sliceSub_ok_toInt name (0 : Int64) (Int64.ofNat k) 0 k
      (by decide) hk_toInt (Nat.zero_le k) (by omega)
    simp only [hge, ↓reduceIte, hsub, result_bind_ok, result_pure_eq]

/-- `qualifier` output never contains `'.'` (`46 : U8`). -/
theorem qualifier_no_dot (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    ∃ out, qualifier name = .ok out ∧ hasNoByte out (46 : U8) := by
  refine ⟨qualifierSpec name, qualifier_exact name hmax, ?_⟩
  unfold qualifierSpec
  cases hidx : firstSubIndex name sDot with
  | none =>
    intro j hj; simp at hj
  | some k =>
    intro j hj
    rw [Array.getElem_extract]
    have hbk : k + 1 ≤ name.size := firstSubIndex_bounds name sDot k hidx
    have hjlt : j < k := by simp only [Array.size_extract] at hj; omega
    unfold firstSubIndex at hidx
    have hne0 : (sDot.size == 0) = false := by decide
    have hngt : ¬ (sDot.size > name.size) := by change ¬ (1 > name.size); omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hngt] at hidx
    have hmin := firstSubIndexAux_min_byte name (46 : U8) 0 _ k hidx j (by omega) (Nat.zero_le j) hjlt
    simpa using hmin

/-! ## 2. `correlation_sides` (`mongo_pipeline.odin:91`) -/

/-- Exact specification and UB-freedom of `mongo_pipeline.odin:correlation_sides`. -/
theorem correlation_sides_exact (lc rc sub_alias : OdinString)
    (hl : (lc.size : Int) ≤ i64MaxInt) (hr : (rc.size : Int) ≤ i64MaxInt) :
    correlation_sides lc rc sub_alias = .ok (correlationSidesSpec lc rc sub_alias) := by
  unfold correlation_sides correlationSidesSpec
  rw [qualifier_exact lc hl, qualifier_exact rc hr]
  simp only [result_bind_ok]
  cases hls : (qualifierSpec lc == sub_alias) <;>
  cases hrs : (qualifierSpec rc == sub_alias) <;>
  simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, result_pure_eq]
  · -- `!ls && !rs`
    cases hql : (qualifierSpec lc == #[]) <;>
    cases hqr : (qualifierSpec rc == #[]) <;>
    simp [bne, hql, hqr]

/-- Exact universal symmetry of `correlation_sides`: swapping `lc` and `rc` always produces
    the identical `(remote, local, ok)` triple! -/
theorem correlation_sides_symmetry (lc rc sub_alias : OdinString)
    (hl : (lc.size : Int) ≤ i64MaxInt) (hr : (rc.size : Int) ≤ i64MaxInt) :
    correlation_sides lc rc sub_alias = correlation_sides rc lc sub_alias := by
  rw [correlation_sides_exact lc rc sub_alias hl hr,
      correlation_sides_exact rc lc sub_alias hr hl]
  congr 1
  unfold correlationSidesSpec
  cases h1 : (qualifierSpec lc == sub_alias) <;>
  cases h2 : (qualifierSpec rc == sub_alias) <;>
  cases h3 : (qualifierSpec lc == #[]) <;>
  cases h4 : (qualifierSpec rc == #[]) <;>
  simp only [bne, h1, h2, h3, h4, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Alias isolation and equal-qualifier rejection for `correlation_sides`:
    1. When both `lc` and `rc` are qualified (`qualifierSpec ≠ #[]`) and `sub_alias ≠ #[]`,
       `correlation_sides lc rc sub_alias = .ok (r, l, true)` iff exactly one side has
       qualifier `sub_alias`, and in that case `qualifierSpec r = sub_alias ∧ qualifierSpec l ≠ sub_alias`.
    2. Whenever `qualifierSpec lc = qualifierSpec rc` (including self-correlation `lc = rc`),
       `correlation_sides` always rejects with `(# [], #[], false)`. -/
theorem correlation_sides_alias_isolation (lc rc sub_alias : OdinString)
    (hl : (lc.size : Int) ≤ i64MaxInt) (hr : (rc.size : Int) ≤ i64MaxInt) :
    ((qualifierSpec lc ≠ #[] ∧ qualifierSpec rc ≠ #[] ∧ sub_alias ≠ #[]) →
      ((∃ r l, correlation_sides lc rc sub_alias = .ok (r, l, true)) ↔
       (qualifierSpec lc = sub_alias ∧ qualifierSpec rc ≠ sub_alias) ∨
       (qualifierSpec rc = sub_alias ∧ qualifierSpec lc ≠ sub_alias)) ∧
      (∀ r l, correlation_sides lc rc sub_alias = .ok (r, l, true) →
        qualifierSpec r = sub_alias ∧ qualifierSpec l ≠ sub_alias)) ∧
    (qualifierSpec lc = qualifierSpec rc →
      correlation_sides lc rc sub_alias = .ok (#[], #[], false)) := by
  rw [correlation_sides_exact lc rc sub_alias hl hr]
  constructor
  · rintro ⟨hql_ne, hqr_ne, _⟩
    have hqlF : (qualifierSpec lc == #[]) = false := beq_false_of_ne hql_ne
    have hqrF : (qualifierSpec rc == #[]) = false := beq_false_of_ne hqr_ne
    constructor
    · constructor
      · rintro ⟨r, l, hok⟩
        have h := Result.ok.inj hok
        unfold correlationSidesSpec at h
        cases hls : (qualifierSpec lc == sub_alias) <;>
        cases hrs : (qualifierSpec rc == sub_alias)
        · simp [hls, hrs, hqlF, hqrF] at h
        · right; exact ⟨beq_iff_eq.mp hrs, fun heq => by rw [beq_iff_eq.mpr heq] at hls; cases hls⟩
        · left; exact ⟨beq_iff_eq.mp hls, fun heq => by rw [beq_iff_eq.mpr heq] at hrs; cases hrs⟩
        · simp [hls, hrs] at h
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨lc, rc, ?_⟩
          congr 1; unfold correlationSidesSpec
          simp [beq_iff_eq.mpr h1, beq_false_of_ne h2]
        · refine ⟨rc, lc, ?_⟩
          congr 1; unfold correlationSidesSpec
          simp [beq_iff_eq.mpr h1, beq_false_of_ne h2]
    · intro r l hok
      have h := Result.ok.inj hok
      unfold correlationSidesSpec at h
      cases hls : (qualifierSpec lc == sub_alias) <;>
      cases hrs : (qualifierSpec rc == sub_alias)
      · simp [hls, hrs, hqlF, hqrF] at h
      · simp only [hls, hrs, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte] at h
        have hr_eq : rc = r := (Prod.mk.inj h).1
        have hl_eq : lc = l := (Prod.mk.inj (Prod.mk.inj h).2).1
        subst hr_eq; subst hl_eq
        exact ⟨beq_iff_eq.mp hrs, fun heq => by rw [beq_iff_eq.mpr heq] at hls; cases hls⟩
      · simp only [hls, hrs, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte] at h
        have hr_eq : lc = r := (Prod.mk.inj h).1
        have hl_eq : rc = l := (Prod.mk.inj (Prod.mk.inj h).2).1
        subst hr_eq; subst hl_eq
        exact ⟨beq_iff_eq.mp hls, fun heq => by rw [beq_iff_eq.mpr heq] at hrs; cases hrs⟩
      · simp [hls, hrs] at h
  · intro heq
    congr 1
    unfold correlationSidesSpec
    rw [heq]
    cases h1 : (qualifierSpec rc == sub_alias) <;>
    cases h2 : (qualifierSpec rc == #[]) <;>
    simp only [bne, h1, h2, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Unqualified-column fallback law: when neither side matches `sub_alias`, `correlation_sides`
    accepts iff exactly one side is unqualified (`qualifierSpec = #[]`), always assigning the
    unqualified side to `remote` and the qualified side to `local`. -/
theorem correlation_sides_unqualified_fallback (lc rc sub_alias : OdinString)
    (hl : (lc.size : Int) ≤ i64MaxInt) (hr : (rc.size : Int) ≤ i64MaxInt)
    (hn1 : qualifierSpec lc ≠ sub_alias) (hn2 : qualifierSpec rc ≠ sub_alias) :
    ∀ r l, correlation_sides lc rc sub_alias = .ok (r, l, true) →
      qualifierSpec r = #[] ∧ qualifierSpec l ≠ #[] := by
  rw [correlation_sides_exact lc rc sub_alias hl hr]
  intro r l hok
  have h := Result.ok.inj hok
  unfold correlationSidesSpec at h
  have hlsF : (qualifierSpec lc == sub_alias) = false := beq_false_of_ne hn1
  have hrsF : (qualifierSpec rc == sub_alias) = false := beq_false_of_ne hn2
  simp only [hlsF, hrsF, Bool.not_false, Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  cases hql : (qualifierSpec lc == #[]) <;>
  cases hqr : (qualifierSpec rc == #[])
  · simp [bne, hql, hqr] at h
  · simp only [bne, hql, hqr, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte] at h
    have hr_eq : rc = r := (Prod.mk.inj h).1
    have hl_eq : lc = l := (Prod.mk.inj (Prod.mk.inj h).2).1
    subst hr_eq; subst hl_eq
    exact ⟨beq_iff_eq.mp hqr, fun heq => by rw [beq_iff_eq.mpr heq] at hql; cases hql⟩
  · simp only [bne, hql, hqr, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte] at h
    have hr_eq : lc = r := (Prod.mk.inj h).1
    have hl_eq : rc = l := (Prod.mk.inj (Prod.mk.inj h).2).1
    subst hr_eq; subst hl_eq
    exact ⟨beq_iff_eq.mp hql, fun heq => by rw [beq_iff_eq.mpr heq] at hqr; cases hqr⟩
  · simp [bne, hql, hqr] at h

/-- Real edge-case bugs proved in unmodified `mongo_pipeline.odin:91-100` & `mongo_expr.odin:136`:
    1. Case-sensitive alias comparison rejects `"SUB.id" = "o.id"` for `sub_alias = "sub"`,
       and **reverses remote/local** on `"SUB.id" = "id"` -> `(remote = "id", local = "SUB.id")`!
    2. Leading-dot malformed column `".id"` has `qualifier = ""`, so `correlation_sides(".id", "o.id", "sub")` accepts it!
    3. Trailing-dot malformed column `"sub."` has `qualifier = "sub"`, so `correlation_sides("sub.", "o.id", "sub")` accepts it!
    4. Multi-dot schema-qualified `"db.sub.id"` yields `qualifier = "db"` and fails to match `sub_alias = "sub"`.
    5. Empty `sub_alias = ""` matches unqualified `"id"` as subquery-qualified in `correlation_sides("id", "o.id", "")`. -/
theorem correlation_sides_edge_case_bugs :
    correlation_sides strSubId strOId strSub = .ok (strSubId, strOId, true) ∧
    correlation_sides strUpperSubId strOId strSub = .ok (#[], #[], false) ∧
    correlation_sides strUpperSubId strId strSub = .ok (strId, strUpperSubId, true) ∧
    qualifier strLeadDotId = .ok #[] ∧
    correlation_sides strLeadDotId strOId strSub = .ok (strLeadDotId, strOId, true) ∧
    qualifier strTrailDotSub = .ok strSub ∧
    correlation_sides strTrailDotSub strOId strSub = .ok (strTrailDotSub, strOId, true) ∧
    qualifier strSchemaSubId = .ok strDb ∧
    correlation_sides strSchemaSubId strOId strSub = .ok (#[], #[], false) ∧
    correlation_sides strId strOId #[] = .ok (strId, strOId, true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [correlation_sides_exact _ _ _ (by decide) (by decide)]; rfl
  · rw [correlation_sides_exact _ _ _ (by decide) (by decide)]; rfl
  · rw [correlation_sides_exact _ _ _ (by decide) (by decide)]; rfl
  · rw [qualifier_exact _ (by decide)]; rfl
  · rw [correlation_sides_exact _ _ _ (by decide) (by decide)]; rfl
  · rw [qualifier_exact _ (by decide)]; rfl
  · rw [correlation_sides_exact _ _ _ (by decide) (by decide)]; rfl
  · rw [qualifier_exact _ (by decide)]; rfl
  · rw [correlation_sides_exact _ _ _ (by decide) (by decide)]; rfl
  · rw [correlation_sides_exact _ _ _ (by decide) (by decide)]; rfl

/-! ## 3. `col_key` (`parse_subquery.odin:216`) -/

/-- Exact specification of `parse_subquery.odin:col_key`. -/
theorem col_key_exact (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    col_key name = .ok (colKeySpec name) := by
  unfold col_key colKeySpec
  have hdot : (#[(46 : U8)] : OdinString) = sDot := rfl
  rw [hdot, odinStringLastIndex_eq name sDot hmax]
  simp only [result_bind_ok]
  cases hidx : lastSubIndex name sDot with
  | none =>
    have hneg : ¬ ((-1 : Int64) ≥ (0 : Int64)) := by decide
    simp only [hneg, ↓reduceIte, result_pure_eq]
  | some k =>
    have hbk : k < name.size := by
      unfold lastSubIndex at hidx
      have hne0 : (sDot.size == 0) = false := by decide
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hidx
      split at hidx
      · cases hidx
      · have ⟨h1, _⟩ := lastSubIndexAux_lt name sDot _ k hidx
        change k < name.size - 1 + 1 at h1
        have : ¬ (1 > name.size) := by assumption
        omega
    have hk_toInt : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat (by omega)
    have hge : Int64.ofNat k ≥ (0 : Int64) := by
      rw [int64_ge_iff, hk_toInt]
      have h0 : (0 : Int64).toInt = 0 := by decide
      omega
    have hadd1 : (Int64.ofNat k + (1 : Int64)).toInt = ((k + 1 : Nat) : Int) := by
      rw [int64_ofNat_eq_ofInt]
      exact int64_add_nat (a := k) (b := 1) (by omega)
    rw [sliceLen_ok name hmax]
    have hsub := sliceSub_ok_toInt name (Int64.ofNat k + (1 : Int64)) (Int64.ofInt (name.size : Int))
      (k + 1) name.size hadd1 (int64_toInt_ofInt_nat hmax) (by omega) (Nat.le_refl _)
    simp only [hge, ↓reduceIte, result_bind_ok, hsub, result_pure_eq]

/-- `col_key` strips all `'.'` bytes and is universally idempotent. -/
theorem col_key_no_dot_and_idempotent (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    hasNoByte (colKeySpec name) (46 : U8) ∧
    (col_key name >>= col_key) = col_key name := by
  have hno : hasNoByte (colKeySpec name) (46 : U8) := by
    unfold colKeySpec
    cases hidx : lastSubIndex name sDot with
    | none =>
      dsimp only
      unfold lastSubIndex at hidx
      have hne0 : (sDot.size == 0) = false := by decide
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hidx
      split at hidx
      · rename_i hgt
        intro j hj; change 1 > name.size at hgt; omega
      · rename_i hngt
        intro j hj
        have hlen : name.size - sDot.size + 1 = name.size := by change name.size - 1 + 1 = name.size; change ¬ (1 > name.size) at hngt; omega
        exact lastSubIndexAux_none_byte name (46 : U8) _ hidx j hj (by omega)
    | some k =>
      dsimp only
      unfold lastSubIndex at hidx
      have hne0 : (sDot.size == 0) = false := by decide
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hidx
      split at hidx
      · cases hidx
      · rename_i hngt
        have hlen : name.size - sDot.size + 1 = name.size := by change name.size - 1 + 1 = name.size; change ¬ (1 > name.size) at hngt; omega
        intro j hj
        rw [Array.getElem_extract]
        have hjlt : k + 1 + j < name.size := by simp only [Array.size_extract] at hj; omega
        exact lastSubIndexAux_max_byte name (46 : U8) _ k hidx (k + 1 + j) hjlt (by omega) (by omega)
  refine ⟨hno, ?_⟩
  have hsz_le : (colKeySpec name).size ≤ name.size := by
    unfold colKeySpec
    cases lastSubIndex name sDot with
    | none => exact Nat.le_refl _
    | some k => simp only [Array.size_extract]; omega
  rw [col_key_exact name hmax, result_bind_ok, col_key_exact (colKeySpec name) (by omega)]
  congr 1
  have hnone : lastSubIndex (colKeySpec name) sDot = none := by
    unfold lastSubIndex
    have hne0 : (sDot.size == 0) = false := by decide
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rename_i hngt
      have hle : (colKeySpec name).size - sDot.size + 1 ≤ (colKeySpec name).size := by
        change (colKeySpec name).size - 1 + 1 ≤ (colKeySpec name).size
        change ¬ (1 > (colKeySpec name).size) at hngt
        omega
      exact lastSubIndexAux_none_of_noByte (colKeySpec name) (46 : U8) _ hno hle
  have hck : colKeySpec (colKeySpec name) =
      match lastSubIndex (colKeySpec name) sDot with
      | some i => (colKeySpec name).extract (i + 1) (colKeySpec name).size
      | none => colKeySpec name := rfl
  rw [hck, hnone]

/-! ## 4. `projected_name` (`mongo_pipeline.odin:374`) -/

private theorem strings_has_suffix_exact_pipe (s suffix : OdinString)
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

private theorem uop_split_alias_exact_pipe (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    uop_split_alias name = .ok (splitAliasSpec name) := by
  unfold uop_split_alias splitAliasSpec
  have hsep : (#[(32 : U8), (65 : U8), (83 : U8), (32 : U8)] : OdinString) = sAS := rfl
  rw [hsep, odinStringIndex_eq name sAS hmax]
  simp only [result_bind_ok]
  cases hidx : firstSubIndex name sAS with
  | none =>
    have hneg : ¬ ((-1 : Int64) ≥ (0 : Int64)) := by decide
    simp only [hneg, ↓reduceIte]; rfl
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
    simp only [result_bind_ok, hsub1, hsub2]; rfl

private theorem is_aggregate_name_exact_pipe (name : OdinString) (ha : isAsciiStr name) :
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

private theorem parse_agg_exact_pipe (spec : OdinString)
    (hmax : (spec.size : Int) ≤ i64MaxInt) (ha : isAsciiStr spec) :
    parse_agg spec = .ok (parseAggSpec spec) := by
  unfold parse_agg parseAggSpec
  rw [uop_split_alias_exact_pipe spec hmax]
  simp only [result_bind_ok]
  have hexpr_sz : (splitAliasSpec spec).1.size ≤ spec.size := by
    unfold splitAliasSpec
    cases firstSubIndex spec sAS with
    | none => exact Nat.le_refl _
    | some k => simp only [Array.size_extract]; omega
  have hexpr_max : ((splitAliasSpec spec).1.size : Int) ≤ i64MaxInt := by omega
  have hexpr_ascii : isAsciiStr (splitAliasSpec spec).1 := by
    unfold splitAliasSpec
    cases firstSubIndex spec sAS with
    | none => exact ha
    | some k => exact isAscii_extract ha 0 k
  generalize hp : splitAliasSpec spec = p at hexpr_sz hexpr_max hexpr_ascii ⊢
  clear hp
  have hlp_eq : (#[(40 : U8)] : OdinString) = sLParen := rfl
  have hrp_eq : (#[(41 : U8)] : OdinString) = sRParen := rfl
  have hds_eq : (#[(68 : U8), (73 : U8), (83 : U8), (84 : U8), (73 : U8), (78 : U8), (67 : U8), (84 : U8), (32 : U8)] : OdinString) = sDistinctSp := rfl
  have hstar_eq : (#[(42 : U8)] : OdinString) = sStar := rfl
  rw [hlp_eq, odinStringIndex_eq p.1 sLParen hexpr_max]
  simp only [result_bind_ok]
  cases hidx : firstSubIndex p.1 sLParen with
  | none =>
    have hle : (-1 : Int64) ≤ (0 : Int64) := by decide
    simp only [hle, ↓reduceIte, result_pure_eq, result_bind_ok]
  | some lp =>
    have hblp : lp + 1 ≤ p.1.size := firstSubIndex_bounds p.1 sLParen lp hidx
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
      have hrp_max : (sRParen.size : Int) ≤ i64MaxInt := by decide
      simp only [hnle, hbeq, Bool.false_or, ↓reduceIte, hrp_eq,
        strings_has_suffix_exact_pipe p.1 sRParen hexpr_max hrp_max, result_bind_ok, result_pure_eq]
      cases hsuf : hasSuffixSpec p.1 sRParen
      · simp only [Bool.not_false, ↓reduceIte]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hsub_fn := sliceSub_ok_toInt p.1 (0 : Int64) (Int64.ofNat lp) 0 lp
          (by decide) hlp_toInt (Nat.zero_le lp) (by omega)
        have ha_fn : isAsciiStr (odinStringTrimSpace (p.1.extract 0 lp)) :=
          isAscii_trimSpace (isAscii_extract hexpr_ascii 0 lp)
        rw [hsub_fn, result_bind_ok, odinStringToUpper_ascii ha_fn, result_bind_ok]
        have hfn_ascii : isAsciiStr (asciiToUpperStr (odinStringTrimSpace (p.1.extract 0 lp))) := isAscii_toUpper ha_fn
        rw [is_aggregate_name_exact_pipe _ hfn_ascii, result_bind_ok]
        cases hagg : isAggregateNameSpec (asciiToUpperStr (odinStringTrimSpace (p.1.extract 0 lp)))
        · simp only [Bool.not_false, ↓reduceIte]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hlast_rp : p.1[p.1.size - 1]'(by omega) = (41 : U8) := by
            unfold hasSuffixSpec at hsuf
            have hge1 : p.1.size ≥ sRParen.size := by change p.1.size ≥ 1; omega
            simp only [hge1, ↓reduceIte] at hsuf
            have heq := beq_iff_eq.mp hsuf
            have hget := congrArg (fun a => a[0]?) heq
            have hsz_ext : (p.1.extract (p.1.size - sRParen.size) p.1.size).size = 1 := by
              simp only [Array.size_extract]; change min p.1.size p.1.size - (p.1.size - 1) = 1; omega
            rw [Array.getElem?_eq_getElem (by omega)] at hget
            rw [Array.getElem_extract] at hget
            change some (p.1[p.1.size - 1 + 0]'(by omega)) = some (41 : U8) at hget
            simpa using Option.some.inj hget
          have hlp_eq_40 : p.1[lp]'(by omega) = (40 : U8) := by
            have hmatch : ∀ (rem i : Nat), firstSubIndexAux p.1 sLParen i rem = some lp →
                odinStringMatchAt p.1 sLParen lp 1 = true := by
              intro rem
              induction rem with
              | zero => intro i h; simp [firstSubIndexAux] at h
              | succ rem ih =>
                intro i h
                unfold firstSubIndexAux at h
                split at h
                · split at h
                  · rename_i hm
                    have hi : i = lp := Option.some.inj h; subst hi; exact hm
                  · exact ih (i + 1) h
                · cases h
            have h1 : odinStringMatchAt p.1 sLParen lp 1 = true := by
              unfold firstSubIndex at hidx
              have hne0 : (sLParen.size == 0) = false := by decide
              have hngt : ¬ (sLParen.size > p.1.size) := by change ¬ (1 > p.1.size); omega
              simp only [hne0, Bool.false_eq_true, ↓reduceIte, hngt] at hidx
              exact hmatch _ 0 hidx
            exact (matchAt_single_iff p.1 (40 : U8) lp (by omega)).mp h1
          have hlp_lt_last : lp + 1 ≤ p.1.size - 1 := by
            by_cases hlt : lp + 1 ≤ p.1.size - 1
            · exact hlt
            · exfalso
              have heq_idx : lp = p.1.size - 1 := by omega
              have hsame : p.1[lp]'(by omega) = p.1[p.1.size - 1]'(by omega) := by congr 1
              rw [hlp_eq_40, hlast_rp] at hsame
              cases hsame
          have hadd1 : (Int64.ofNat lp + (1 : Int64)).toInt = ((lp + 1 : Nat) : Int) := by
            rw [int64_ofNat_eq_ofInt]
            exact int64_add_nat (a := lp) (b := 1) (by omega)
          have hsub1_len : (Int64.ofInt (p.1.size : Int) - (1 : Int64)).toInt = ((p.1.size - 1 : Nat) : Int) :=
            int64_sub_nat (a := p.1.size) (b := 1) (by omega) hexpr_max
          rw [sliceLen_ok p.1 hexpr_max, result_bind_ok]
          have hsub_inner := sliceSub_ok_toInt p.1
            (Int64.ofNat lp + (1 : Int64))
            (Int64.ofInt (p.1.size : Int) - (1 : Int64))
            (lp + 1) (p.1.size - 1)
            hadd1 hsub1_len hlp_lt_last (by omega)
          rw [hsub_inner, result_bind_ok]
          have hinner0_sz : (odinStringTrimSpace (p.1.extract (lp + 1) (p.1.size - 1))).size ≤ p.1.size := by
            have h1 := trimSpace_size_le (p.1.extract (lp + 1) (p.1.size - 1))
            simp only [Array.size_extract] at h1; omega
          have hinner0_max : ((odinStringTrimSpace (p.1.extract (lp + 1) (p.1.size - 1))).size : Int) ≤ i64MaxInt := by omega
          have hinner0_ascii : isAsciiStr (odinStringTrimSpace (p.1.extract (lp + 1) (p.1.size - 1))) :=
            isAscii_trimSpace (isAscii_extract hexpr_ascii (lp + 1) (p.1.size - 1))
          generalize hinner0 : odinStringTrimSpace (p.1.extract (lp + 1) (p.1.size - 1)) = inner0 at hinner0_sz hinner0_max hinner0_ascii ⊢
          clear hinner0
          rw [sliceLen_ok inner0 hinner0_max, result_bind_ok]
          have hge9_iff : (Int64.ofInt (inner0.size : Int) ≥ (9 : Int64)) ↔ 9 ≤ inner0.size := by
            rw [int64_ge_iff, int64_toInt_ofInt_nat hinner0_max]
            have h9 : (9 : Int64).toInt = 9 := by decide
            omega
          by_cases h9 : 9 ≤ inner0.size
          · have hge9 : Int64.ofInt (inner0.size : Int) ≥ (9 : Int64) := hge9_iff.mpr h9
            have hsub9 := sliceSub_ok_toInt inner0 (0 : Int64) (9 : Int64) 0 9
              (by decide) (by decide) (by omega) h9
            have ha9 : isAsciiStr (inner0.extract 0 9) := isAscii_extract hinner0_ascii 0 9
            have hads : isAsciiStr sDistinctSp := isAscii_const (by decide)
            simp only [hge9, ↓reduceIte, hsub9, result_bind_ok, hds_eq,
              odinStringEqualFold_ascii ha9 hads, h9, decide_true, Bool.true_and]
            cases hdist : asciiEqualFold (inner0.extract 0 9) sDistinctSp
            · simp only [Bool.false_eq_true, ↓reduceIte, hstar_eq]
            · simp only [↓reduceIte]
              have hsub_rest := sliceSub_ok_toInt inner0 (9 : Int64) (Int64.ofInt (inner0.size : Int))
                9 inner0.size (by decide) (int64_toInt_ofInt_nat hinner0_max) h9 (Nat.le_refl _)
              rw [hsub_rest, result_bind_ok, hstar_eq]
          · have hnge9 : ¬ (Int64.ofInt (inner0.size : Int) ≥ (9 : Int64)) := fun h => h9 (hge9_iff.mp h)
            have h9f : decide (inner0.size ≥ 9) = false := decide_eq_false h9
            simp only [hnge9, ↓reduceIte, result_bind_ok, h9f, Bool.false_and,
              Bool.false_eq_true, hstar_eq]

/-- Exact specification and UB-freedom of `mongo_pipeline.odin:projected_name` on ASCII inputs. -/
theorem projected_name_exact (c : OdinString)
    (hmax : (c.size : Int) ≤ i64MaxInt) (ha : isAsciiStr c) :
    projected_name c = .ok (projectedNameSpec c) := by
  unfold projected_name projectedNameSpec
  rw [uop_split_alias_exact_pipe c hmax]
  simp only [result_bind_ok]
  have hexpr_sz : (splitAliasSpec c).1.size ≤ c.size := by
    unfold splitAliasSpec
    cases firstSubIndex c sAS with
    | none => exact Nat.le_refl _
    | some k => simp only [Array.size_extract]; omega
  have hexpr_max : ((splitAliasSpec c).1.size : Int) ≤ i64MaxInt := by omega
  by_cases halias : ((splitAliasSpec c).2 != #[]) = true
  · simp only [halias, ↓reduceIte, result_pure_eq]
  · have haliasF : ((splitAliasSpec c).2 != #[]) = false := by
      cases h : ((splitAliasSpec c).2 != #[])
      · rfl
      · exact absurd h halias
    simp only [haliasF, Bool.false_eq_true, ↓reduceIte]
    rw [parse_agg_exact_pipe c hmax ha, result_bind_ok]
    cases hagg : (parseAggSpec c).2
    · simp only [Bool.false_eq_true, ↓reduceIte, col_key_exact _ hexpr_max]
    · simp only [↓reduceIte, result_pure_eq]

/-- Golden vectors and real compositional bug in `mongo_pipeline.odin:374-379`:
    `projected_name("COUNT(t.id)")` preserves `"COUNT(t.id)"`, but adding a single trailing space
    `"COUNT(t.id) "` causes `parse_agg` to return `false`, falling through to `col_key` which
    strips everything up to `'.'` and returns the corrupted projection name `"id) "`! -/
theorem projected_name_trailing_space_agg_bug :
    projected_name strTAasX = .ok #[120] ∧
    projected_name strTCol = .ok #[99, 111, 108] ∧
    projected_name strCountTId = .ok strCountTId ∧
    projected_name strCountTIdAs = .ok #[99, 110, 116] ∧
    projected_name strCountTIdSp = .ok strCorruptIdSp := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [projected_name_exact _ (by decide) (isAscii_const (by decide))]; decide +kernel)

end TinyQueryVerified.Stage22MongoPipeProof
