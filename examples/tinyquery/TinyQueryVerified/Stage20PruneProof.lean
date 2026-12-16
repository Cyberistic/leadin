import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage20PruneCaptured
import TinyQueryVerified.Stage20PruneSpec

namespace TinyQueryVerified.Stage20PruneProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage20PruneCaptured
open TinyQueryVerified.Stage20PruneSpec

/-! ## Shared `Int64` / `sliceLen` / `sliceSub` helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) := by
  exact Int64.toBitVec_inj.mp (by simp [Int64.toBitVec_ofNat, Int64.toBitVec_ofInt, BitVec.ofInt_natCast])

private theorem int64_toInt_ofNat_lt {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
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

/-! ## 1. `strings_has_suffix` (`#no_bounds_check` at `core/strings/strings.odin:616`) -/

/-- Exact specification of `core:strings.has_suffix` (certifying the `#no_bounds_check` site UB-free). -/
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

/-! ## 2. `last_segment` verification (`shape.odin:177`) -/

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

private theorem lastByteIndexAux_lt (s : OdinString) (c : U8) (n i : Nat)
    (h : lastByteIndexAux s c n = some i) :
    i < n ∧ ∃ hlt : i < s.size, s[i]'hlt = c := by
  induction n with
  | zero => simp [lastByteIndexAux] at h
  | succ n ih =>
    unfold lastByteIndexAux at h
    split at h
    · rename_i hlt
      split at h
      · rename_i heq
        have hi : n = i := Option.some.inj h
        subst hi
        exact ⟨Nat.lt_succ_self _, hlt, beq_iff_eq.mp heq⟩
      · obtain ⟨h1, h2, h3⟩ := ih h
        exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

private theorem lastByteIndexAux_max (s : OdinString) (c : U8) (n i : Nat)
    (h : lastByteIndexAux s c n = some i) :
    ∀ k (hk : k < s.size), i < k → k < n → s[k]'hk ≠ c := by
  induction n with
  | zero => intro k _ _ hkn; omega
  | succ n ih =>
    unfold lastByteIndexAux at h
    split at h
    · rename_i hlt
      split at h
      · rename_i heq
        have hi : n = i := Option.some.inj h
        subst hi
        intro k _ h1 h2; omega
      · rename_i hne
        intro k hk hik hkn
        by_cases hkn' : k = n
        · subst hkn'
          intro heq
          exact hne (beq_iff_eq.mpr heq)
        · exact ih h k hk hik (by omega)
    · rename_i hge
      intro k hk hik hkn
      exact ih h k hk hik (by omega)

private theorem lastByteIndexAux_none_iff (s : OdinString) (c : U8) (n : Nat) :
    lastByteIndexAux s c n = none ↔ ∀ k (hk : k < s.size), k < n → s[k]'hk ≠ c := by
  induction n with
  | zero =>
    constructor
    · intro _ k _ h; omega
    · intro _; rfl
  | succ n ih =>
    unfold lastByteIndexAux
    split
    · rename_i hlt
      split
      · rename_i heq
        constructor
        · intro h; nomatch h
        · intro hall; exact absurd (beq_iff_eq.mp heq) (hall n hlt (Nat.lt_succ_self n))
      · rename_i hne
        rw [ih]
        constructor
        · intro hall k hk hkn
          by_cases hkeq : k = n
          · subst hkeq; intro heq; exact hne (beq_iff_eq.mpr heq)
          · exact hall k hk (by omega)
        · intro hall k hk hkn; exact hall k hk (Nat.lt_succ_of_lt hkn)
    · rename_i hge
      rw [ih]
      constructor
      · intro hall k hk hkn; exact hall k hk (by omega)
      · intro hall k hk hkn; exact hall k hk (Nat.lt_succ_of_lt hkn)

/-- Exact specification of `shape.last_segment` on all bounded strings (zero UB). -/
theorem last_segment_exact (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    last_segment name = .ok (lastSegmentSpec name) := by
  unfold last_segment lastSegmentSpec odinStringLastIndexByte lastByteIndex
  have hgt : ¬ ((name.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte, result_bind_ok]
  rw [odinStringLastIndexByteAux_eq]
  cases hidx : lastByteIndexAux name (46 : U8) name.size with
  | none =>
    have hnge : ¬ ((-1 : Int64) ≥ (0 : Int64)) := by decide
    simp only [hnge, ↓reduceIte, result_pure_eq]
  | some i =>
    have ⟨_, hilt, _⟩ := lastByteIndexAux_lt name (46 : U8) name.size i hidx
    have hi_toInt : (Int64.ofNat i).toInt = (i : Int) := int64_toInt_ofNat_lt (by omega)
    have hge : (Int64.ofNat i) ≥ (0 : Int64) := by
      rw [int64_ge_iff, hi_toInt]; change (0 : Int) ≤ (i : Int); omega
    simp only [hge, ↓reduceIte, sliceLen_ok name hmax, result_bind_ok]
    have hi1 : (Int64.ofNat i + (1 : Int64)).toInt = ((i + 1 : Nat) : Int) := by
      rw [int64_ofNat_eq_ofInt]
      have h1 : (1 : Int64) = Int64.ofInt ((1 : Nat) : Int) := rfl
      rw [h1]
      exact int64_add_nat (by omega)
    exact sliceSub_ok_toInt name (Int64.ofNat i + (1 : Int64)) (Int64.ofInt (name.size : Int))
      (i + 1) name.size hi1 (int64_toInt_ofInt_nat hmax) (by omega) (Nat.le_refl _)

/-- The output of `lastSegmentSpec` contains no `'.'` (46) byte. -/
private theorem lastSegmentSpec_no_dot (name : OdinString) :
    hasNoByte (lastSegmentSpec name) (46 : U8) := by
  unfold lastSegmentSpec lastByteIndex
  cases hidx : lastByteIndexAux name (46 : U8) name.size with
  | none =>
    intro k hk
    exact (lastByteIndexAux_none_iff name (46 : U8) name.size).mp hidx k hk hk
  | some i =>
    have ⟨_, hilt, _⟩ := lastByteIndexAux_lt name (46 : U8) name.size i hidx
    have hmax := lastByteIndexAux_max name (46 : U8) name.size i hidx
    intro k hk
    simp only [Array.size_extract] at hk
    rw [Array.getElem_extract]
    exact hmax (i + 1 + k) (by omega) (by omega) (by omega)

/-- `lastSegmentSpec` is a no-op on any string containing no `'.'` byte. -/
private theorem lastSegmentSpec_of_no_dot {s : OdinString} (h : hasNoByte s (46 : U8)) :
    lastSegmentSpec s = s := by
  unfold lastSegmentSpec lastByteIndex
  have hnone : lastByteIndexAux s (46 : U8) s.size = none :=
    (lastByteIndexAux_none_iff s (46 : U8) s.size).mpr (fun k hk _ => h k hk)
  rw [hnone]

private theorem lastSegmentSpec_size_le (s : OdinString) : (lastSegmentSpec s).size ≤ s.size := by
  unfold lastSegmentSpec
  cases lastByteIndex s (46 : U8) with
  | none => exact Nat.le_refl _
  | some i => simp only [Array.size_extract]; omega

/-- The output of `last_segment` never contains a `'.'` byte. -/
theorem last_segment_no_dot (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    ∃ out, last_segment name = .ok out ∧ hasNoByte out (46 : U8) := by
  refine ⟨lastSegmentSpec name, last_segment_exact name hmax, lastSegmentSpec_no_dot name⟩

/-- `last_segment` is strictly idempotent. -/
theorem last_segment_idempotent (name : OdinString) (hmax : (name.size : Int) ≤ i64MaxInt) :
    (last_segment name >>= last_segment) = last_segment name := by
  rw [last_segment_exact name hmax, result_bind_ok]
  have hsz : ((lastSegmentSpec name).size : Int) ≤ i64MaxInt := by
    have := lastSegmentSpec_size_le name; omega
  rw [last_segment_exact (lastSegmentSpec name) hsz]
  rw [lastSegmentSpec_of_no_dot (lastSegmentSpec_no_dot name)]

private theorem dotArr_size : (#[(46 : U8)] : OdinString).size = 1 := rfl

private theorem lastByteIndexAux_append_dot_nodot (pfx col : OdinString)
    (hcol : hasNoByte col (46 : U8)) (rem : Nat) (hrem : rem ≤ col.size) :
    lastByteIndexAux (pfx ++ #[(46 : U8)] ++ col) (46 : U8) (pfx.size + 1 + rem) = some pfx.size := by
  have hfull_sz : (pfx ++ #[(46 : U8)] ++ col).size = pfx.size + 1 + col.size := by
    simp only [Array.size_append, dotArr_size]
  have hleft_sz : (pfx ++ #[(46 : U8)]).size = pfx.size + 1 := by
    simp only [Array.size_append, dotArr_size]
  induction rem with
  | zero =>
    unfold lastByteIndexAux
    have hlt : pfx.size < (pfx ++ #[(46 : U8)] ++ col).size := by omega
    simp only [hlt, ↓reduceDIte]
    have hdot : (pfx ++ #[(46 : U8)] ++ col)[pfx.size]'hlt = (46 : U8) := by
      rw [Array.getElem_append_left (by omega)]
      rw [Array.getElem_append_right (Nat.le_refl pfx.size)]
      simp
    simp only [hdot, beq_self_eq_true, ↓reduceIte]
  | succ rem ih =>
    have hlt : pfx.size + 1 + rem < (pfx ++ #[(46 : U8)] ++ col).size := by omega
    have hidx_eq : pfx.size + 1 + (rem + 1) = (pfx.size + 1 + rem) + 1 := by omega
    rw [hidx_eq]
    unfold lastByteIndexAux
    simp only [hlt, ↓reduceDIte]
    have hne : ((pfx ++ #[(46 : U8)] ++ col)[pfx.size + 1 + rem]'hlt == (46 : U8)) = false := by
      rw [beq_eq_false_iff_ne]
      rw [Array.getElem_append_right (by omega)]
      have hpos : pfx.size + 1 + rem - (pfx ++ #[(46 : U8)]).size = rem := by omega
      simp only [hpos]
      exact hcol rem (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (by omega)

/-- On any qualified column `pfx ++ "." ++ col` where `col` has no `'.'`, `last_segment` returns `col`. -/
theorem last_segment_qualified (pfx col : OdinString)
    (hcol : hasNoByte col (46 : U8))
    (hmax : ((pfx.size + 1 + col.size : Nat) : Int) ≤ i64MaxInt) :
    last_segment (pfx ++ #[(46 : U8)] ++ col) = .ok col := by
  have hleft_sz : (pfx ++ #[(46 : U8)]).size = pfx.size + 1 := by
    simp only [Array.size_append, dotArr_size]
  have hlen : (pfx ++ #[(46 : U8)] ++ col).size = pfx.size + 1 + col.size := by
    simp only [Array.size_append, dotArr_size]
  have hsz : ((pfx ++ #[(46 : U8)] ++ col).size : Int) ≤ i64MaxInt := by omega
  rw [last_segment_exact _ hsz, result_ok_inj]
  unfold lastSegmentSpec lastByteIndex
  rw [hlen, lastByteIndexAux_append_dot_nodot pfx col hcol col.size (Nat.le_refl _)]
  simp only []
  apply Array.ext
  · simp only [Array.size_extract]; omega
  · intro i h1 h2
    rw [Array.getElem_extract]
    rw [Array.getElem_append_right (by omega)]
    have hpos : pfx.size + 1 + i - (pfx ++ #[(46 : U8)]).size = i := by omega
    simp only [hpos]

/-! ## 3. `name_matches` verification (`prune.odin:27`) -/

/-- Exact specification of `prune.name_matches`: equality of `last_segment`s (the `a == b` guard is redundant). -/
theorem name_matches_exact (a b : OdinString)
    (ha : (a.size : Int) ≤ i64MaxInt) (hb : (b.size : Int) ≤ i64MaxInt) :
    name_matches a b = .ok (nameMatchesSpec a b) := by
  unfold name_matches nameMatchesSpec
  by_cases hab : (a == b) = true
  · have heq : a = b := beq_iff_eq.mp hab
    subst heq
    simp only [hab, ↓reduceIte, result_pure_eq, beq_self_eq_true]
  · have hfalse : (a == b) = false := Bool.eq_false_iff.mpr hab
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte,
               last_segment_exact a ha, last_segment_exact b hb, result_bind_ok, result_pure_eq]

/-- `name_matches` is an exact equivalence relation (reflexive, symmetric, transitive) on bounded strings. -/
theorem name_matches_equivalence (a b c : OdinString)
    (ha : (a.size : Int) ≤ i64MaxInt)
    (hb : (b.size : Int) ≤ i64MaxInt)
    (hc : (c.size : Int) ≤ i64MaxInt) :
    (name_matches a a = .ok true) ∧
    (name_matches a b = name_matches b a) ∧
    (name_matches a b = .ok true → name_matches b c = .ok true → name_matches a c = .ok true) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [name_matches_exact a a ha ha]; unfold nameMatchesSpec; simp
  · rw [name_matches_exact a b ha hb, name_matches_exact b a hb ha]
    unfold nameMatchesSpec
    by_cases h : lastSegmentSpec a = lastSegmentSpec b
    · simp [h]
    · have hne : lastSegmentSpec b ≠ lastSegmentSpec a := fun heq => h heq.symm
      have h1 : (lastSegmentSpec a == lastSegmentSpec b) = false := beq_eq_false_iff_ne.mpr h
      have h2 : (lastSegmentSpec b == lastSegmentSpec a) = false := beq_eq_false_iff_ne.mpr hne
      rw [h1, h2]
  · intro hab hbc
    rw [name_matches_exact a b ha hb] at hab
    rw [name_matches_exact b c hb hc] at hbc
    rw [name_matches_exact a c ha hc]
    unfold nameMatchesSpec at hab hbc ⊢
    have h1 : lastSegmentSpec a = lastSegmentSpec b := beq_iff_eq.mp (Result.ok.inj hab)
    have h2 : lastSegmentSpec b = lastSegmentSpec c := beq_iff_eq.mp (Result.ok.inj hbc)
    rw [h1, h2, beq_self_eq_true]

/-- Cross-table & trailing-dot equivalence-class witnesses: `name_matches` identifies distinct
qualified columns sharing a tail (`"t1.id"` and `"t2.id"`) and collapses `"t1."` with `""`. -/
theorem name_matches_cross_table_collision :
    name_matches #[(116 : U8), 49, 46, 105, 100] #[(116 : U8), 50, 46, 105, 100] = .ok true ∧
    name_matches #[(116 : U8), 49, 46] #[] = .ok true := by
  constructor
  · rw [name_matches_exact _ _ (by decide) (by decide)]; rfl
  · rw [name_matches_exact _ _ (by decide) (by decide)]; rfl

/-! ## 4. `order_key` and `is_star` verification (`prune.odin:63, 268`) -/

private theorem hasSuffixSpec_size_ge {s suf : OdinString} (h : hasSuffixSpec s suf = true) :
    suf.size ≤ s.size := by
  unfold hasSuffixSpec at h
  by_cases hge : s.size ≥ suf.size
  · exact hge
  · simp [hge] at h

/-- Exact specification of `prune.order_key` on all bounded strings (zero UB). -/
theorem order_key_exact (s : OdinString) (hs : (s.size : Int) ≤ i64MaxInt) :
    order_key s = .ok (orderKeySpec s) := by
  unfold order_key orderKeySpec
  have h5 : ((#[(32 : U8), 68, 69, 83, 67] : OdinString).size : Int) ≤ i64MaxInt := by decide
  have h4 : ((#[(32 : U8), 65, 83, 67] : OdinString).size : Int) ≤ i64MaxInt := by decide
  rw [strings_has_suffix_exact s _ hs h5]
  simp only [result_bind_ok]
  cases hdesc : hasSuffixSpec s #[(32 : U8), 68, 69, 83, 67] with
  | true =>
    simp only [↓reduceIte, sliceLen_ok s hs, result_bind_ok]
    have hge : 5 ≤ s.size := hasSuffixSpec_size_ge hdesc
    have h5eq : (5 : Int64) = Int64.ofInt ((5 : Nat) : Int) := rfl
    rw [h5eq]
    exact sliceSub_ok_toInt s (0 : Int64) (Int64.ofInt (s.size : Int) - Int64.ofInt ((5 : Nat) : Int))
      0 (s.size - 5) rfl (int64_sub_nat hge hs) (Nat.zero_le _) (Nat.sub_le _ _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [strings_has_suffix_exact s _ hs h4]
    simp only [result_bind_ok]
    cases hasc : hasSuffixSpec s #[(32 : U8), 65, 83, 67] with
    | true =>
      simp only [↓reduceIte, sliceLen_ok s hs, result_bind_ok]
      have hge : 4 ≤ s.size := hasSuffixSpec_size_ge hasc
      have h4eq : (4 : Int64) = Int64.ofInt ((4 : Nat) : Int) := rfl
      rw [h4eq]
      exact sliceSub_ok_toInt s (0 : Int64) (Int64.ofInt (s.size : Int) - Int64.ofInt ((4 : Nat) : Int))
        0 (s.size - 4) rfl (int64_sub_nat hge hs) (Nat.zero_le _) (Nat.sub_le _ _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq]

/-- `order_key` never increases string length. -/
theorem order_key_length_le (s : OdinString) (hs : (s.size : Int) ≤ i64MaxInt) :
    ∃ out, order_key s = .ok out ∧ out.size ≤ s.size := by
  refine ⟨orderKeySpec s, order_key_exact s hs, ?_⟩
  unfold orderKeySpec
  split
  · simp only [Array.size_extract]; omega
  · split
    · simp only [Array.size_extract]; omega
    · exact Nat.le_refl _

/-- Counterexample: `order_key` is NOT idempotent on stacked direction suffixes (`"x ASC DESC"`). -/
theorem order_key_not_idempotent_counterexample :
    let s : OdinString := #[(120 : U8), 32, 65, 83, 67, 32, 68, 69, 83, 67] -- "x ASC DESC"
    order_key s = .ok #[(120 : U8), 32, 65, 83, 67] ∧
    (order_key s >>= order_key) = .ok #[(120 : U8)] ∧
    (order_key s >>= order_key) ≠ order_key s := by
  intro s
  have h1 : order_key s = .ok #[(120 : U8), 32, 65, 83, 67] := by
    rw [order_key_exact s (by decide)]; rfl
  have h2 : order_key #[(120 : U8), 32, 65, 83, 67] = .ok #[(120 : U8)] := by
    rw [order_key_exact _ (by decide)]; rfl
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, result_bind_ok, h2]
  · rw [h1, result_bind_ok, h2]
    intro heq
    have hsz := congrArg Array.size (Result.ok.inj heq)
    simp at hsz

/-- Edge-case witnesses: `order_key` is strictly case-sensitive and does not strip `NULLS LAST`. -/
theorem order_key_case_and_nulls_unstripped :
    -- "id desc" (lowercase) left untouched
    order_key #[(105 : U8), 100, 32, 100, 101, 115, 99] = .ok #[(105 : U8), 100, 32, 100, 101, 115, 99] ∧
    -- "id asc" (lowercase) left untouched
    order_key #[(105 : U8), 100, 32, 97, 115, 99] = .ok #[(105 : U8), 100, 32, 97, 115, 99] ∧
    -- "id DESC NULLS LAST" left untouched
    order_key #[(105 : U8), 100, 32, 68, 69, 83, 67, 32, 78, 85, 76, 76, 83, 32, 76, 65, 83, 84] =
      .ok #[(105 : U8), 100, 32, 68, 69, 83, 67, 32, 78, 85, 76, 76, 83, 32, 76, 65, 83, 84] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [order_key_exact _ (by decide)]; rfl
  · rw [order_key_exact _ (by decide)]; rfl
  · rw [order_key_exact _ (by decide)]; rfl

/-- Exact specification of `prune.is_star` on all bounded strings (zero UB). -/
theorem is_star_exact (c : OdinString) (hc : (c.size : Int) ≤ i64MaxInt) :
    is_star c = .ok (isStarSpec c) := by
  unfold is_star isStarSpec
  have h2 : ((#[(46 : U8), 42] : OdinString).size : Int) ≤ i64MaxInt := by decide
  by_cases heq : (c == #[(42 : U8)]) = true
  · simp only [heq, ↓reduceIte, result_pure_eq, Bool.true_or]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte, Bool.false_or,
               strings_has_suffix_exact c _ hc h2, result_bind_ok, result_pure_eq]

/-! ## 5. Golden vectors -/

/-- Golden vectors for `last_segment`, `name_matches`, `order_key`, and `is_star`. -/
theorem prune_golden_vectors :
    -- last_segment
    last_segment #[(111 : U8), 46, 105, 100] = .ok #[(105 : U8), 100] ∧                  -- "o.id" -> "id"
    last_segment #[(100 : U8), 98, 46, 111, 46, 105, 100] = .ok #[(105 : U8), 100] ∧     -- "db.o.id" -> "id"
    last_segment #[(105 : U8), 100] = .ok #[(105 : U8), 100] ∧                           -- "id" -> "id"
    last_segment #[] = .ok #[] ∧                                                          -- "" -> ""
    -- name_matches
    name_matches #[(111 : U8), 46, 105, 100] #[(105 : U8), 100] = .ok true ∧             -- "o.id" ~ "id"
    name_matches #[(111 : U8), 46, 105, 100] #[(111 : U8), 46, 110] = .ok false ∧        -- "o.id" !~ "o.n"
    -- order_key
    order_key #[(97 : U8), 32, 68, 69, 83, 67] = .ok #[(97 : U8)] ∧                      -- "a DESC" -> "a"
    order_key #[(97 : U8), 32, 65, 83, 67] = .ok #[(97 : U8)] ∧                          -- "a ASC" -> "a"
    order_key #[(32 : U8), 68, 69, 83, 67] = .ok #[] ∧                                   -- " DESC" -> ""
    order_key #[(97 : U8)] = .ok #[(97 : U8)] ∧                                          -- "a" -> "a"
    -- is_star
    is_star #[(42 : U8)] = .ok true ∧                                                    -- "*" -> true
    is_star #[(111 : U8), 46, 42] = .ok true ∧                                           -- "o.*" -> true
    is_star #[(111 : U8), 42] = .ok false ∧                                              -- "o*" -> false
    is_star #[] = .ok false := by                                                         -- "" -> false
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [last_segment_exact _ (by decide)]; rfl
  · rw [last_segment_exact _ (by decide)]; rfl
  · rw [last_segment_exact _ (by decide)]; rfl
  · rw [last_segment_exact _ (by decide)]; rfl
  · rw [name_matches_exact _ _ (by decide) (by decide)]; rfl
  · rw [name_matches_exact _ _ (by decide) (by decide)]; rfl
  · rw [order_key_exact _ (by decide)]; rfl
  · rw [order_key_exact _ (by decide)]; rfl
  · rw [order_key_exact _ (by decide)]; rfl
  · rw [order_key_exact _ (by decide)]; rfl
  · rw [is_star_exact _ (by decide)]; rfl
  · rw [is_star_exact _ (by decide)]; rfl
  · rw [is_star_exact _ (by decide)]; rfl
  · rw [is_star_exact _ (by decide)]; rfl

end TinyQueryVerified.Stage20PruneProof
