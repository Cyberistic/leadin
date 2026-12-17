import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage21KeysCaptured
import TinyQueryVerified.Stage21KeysSpec

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage21KeysCaptured
open TinyQueryVerified.Stage21KeysSpec

namespace TinyQueryVerified.Stage21KeysProof

/-! ## Shared `Int64` / `slice` / `sliceLoopAux` helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) :=
  Int64.toBitVec_inj.mp (by simp [Int64.toBitVec_ofInt, BitVec.ofInt_natCast])

private theorem int64_toInt_ofNat_le {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofNat n).toInt = (n : Int) := by
  rw [int64_ofNat_eq_ofInt]
  exact int64_toInt_ofInt_nat hmax

private theorem int64_add_nat_eq {a b : Nat} (hmax : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    Int64.ofInt (a : Int) + Int64.ofInt (b : Int) = Int64.ofInt ((a + b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_add, int64_toInt_ofInt_nat (by omega), int64_toInt_ofInt_nat (by omega),
      int64_toInt_ofInt_nat hmax]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem int64_add_one_eq {a : Nat} (hmax : ((a + 1 : Nat) : Int) ≤ i64MaxInt) :
    Int64.ofInt (a : Int) + (1 : I64) = Int64.ofInt ((a + 1 : Nat) : Int) := by
  have h1 : (1 : I64) = Int64.ofInt (1 : Nat) := by decide
  rw [h1]
  exact int64_add_nat_eq hmax

private theorem sliceLen_ok {α : Type} (s : Array α) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]

private theorem sliceGet_ok_nat {α : Type} (s : Array α) (idxN : Nat)
    (hlt : idxN < s.size) (hmax : (idxN : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt (idxN : Int)) = .ok (s[idxN]'hlt) := by
  unfold sliceGet
  rw [int64_toInt_ofInt_nat hmax]
  have hneg : ¬ ((idxN : Int) < 0) := by omega
  simp only [hneg, ↓reduceDIte, Int.toNat_natCast, hlt]

private theorem sliceSub_ok_nat {α : Type} (s : Array α) (lo hi : Int64) (loN hiN : Nat)
    (hlo : lo.toInt = (loN : Int)) (hhi : hi.toInt = (hiN : Int))
    (hle : loN ≤ hiN) (hsz : hiN ≤ s.size) :
    sliceSub s lo hi = .ok (s.extract loN hiN) := by
  unfold sliceSub
  rw [hlo, hhi]
  have h1 : ¬ ((loN : Int) < 0) := by omega
  have h2 : ¬ ((loN : Int) > (hiN : Int)) := by omega
  have h3 : ¬ (hiN > s.size) := by omega
  simp only [h1, h2, Int.toNat_natCast, h3, ↓reduceIte]

private def anyFromPred {α : Type} (s : Array α) (p : α → Bool) (idx : Nat) : Bool :=
  if h : idx < s.size then
    if p (s[idx]'h) then true else anyFromPred s p (idx + 1)
  else false
termination_by s.size - idx

private theorem anyFromPred_iff {α : Type} (s : Array α) (p : α → Bool) (idx : Nat) :
    anyFromPred s p idx = true ↔ ∃ (j : Nat) (hj : j < s.size), idx ≤ j ∧ p (s[j]'hj) = true := by
  unfold anyFromPred
  split
  · rename_i hlt
    by_cases hc : p (s[idx]'hlt) = true
    · simp only [hc, ↓reduceIte, true_iff]; exact ⟨idx, hlt, Nat.le_refl _, hc⟩
    · have hcf : p (s[idx]'hlt) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      rw [anyFromPred_iff s p (idx + 1)]
      constructor
      · intro ⟨j, hj, hge, hp⟩; exact ⟨j, hj, by omega, hp⟩
      · intro ⟨j, hj, hge, hp⟩
        by_cases hji : j = idx
        · subst hji; exact absurd hp hc
        · exact ⟨j, hj, by omega, hp⟩
  · rename_i hge
    simp only [Bool.false_eq_true, false_iff]
    intro ⟨j, hj, hle, _⟩; omega
termination_by s.size - idx

private theorem anyFromPred_zero_eq {α : Type} (s : Array α) (p : α → Bool) :
    anyFromPred s p 0 = s.any p := by
  apply Bool.eq_iff_iff.mpr
  rw [anyFromPred_iff, Array.any_eq_true]
  constructor
  · intro ⟨j, hj, _, hp⟩; exact ⟨j, hj, hp⟩
  · intro ⟨j, hj, hp⟩; exact ⟨j, hj, Nat.zero_le _, hp⟩

private def allFromPred {α : Type} (s : Array α) (p : α → Bool) (idx : Nat) : Bool :=
  if h : idx < s.size then
    if p (s[idx]'h) then allFromPred s p (idx + 1) else false
  else true
termination_by s.size - idx

private theorem allFromPred_iff {α : Type} (s : Array α) (p : α → Bool) (idx : Nat) :
    allFromPred s p idx = true ↔ ∀ j (hj : j < s.size), idx ≤ j → p (s[j]'hj) = true := by
  unfold allFromPred
  split
  · rename_i hlt
    by_cases hc : p (s[idx]'hlt) = true
    · simp only [hc, ↓reduceIte]
      rw [allFromPred_iff s p (idx + 1)]
      constructor
      · intro h j hj hge
        by_cases hji : j = idx
        · subst hji; exact hc
        · exact h j hj (by omega)
      · intro h j hj hge; exact h j hj (by omega)
    · have hcf : p (s[idx]'hlt) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro h; exact hc (h idx hlt (Nat.le_refl _))
  · rename_i hge
    simp only [true_iff]
    intro j hj hle; omega
termination_by s.size - idx

private theorem allFromPred_zero_eq {α : Type} (s : Array α) (p : α → Bool) :
    allFromPred s p 0 = s.all p := by
  apply Bool.eq_iff_iff.mpr
  rw [allFromPred_iff, Array.all_eq_true]
  constructor
  · intro h j hj; exact h j hj (Nat.zero_le _)
  · intro h j hj _; exact h j hj

private theorem sliceLoopAux_search_brk {α σ ρ : Type} (s : Array α) (p : α → Bool)
    (idx : Nat) (st0 stHit : σ) (body : α → I64 → σ → Result (LoopStep σ ρ))
    (hstep : ∀ k (hk : k < s.size), idx ≤ k →
      body (s[k]'hk) (Int64.ofInt k) st0 = .ok (if p (s[k]'hk) then .brk stHit else .cont st0)) :
    sliceLoopAux s idx st0 body =
      .ok (.done (if anyFromPred s p idx then stHit else st0)) := by
  conv => lhs; unfold sliceLoopAux
  conv => rhs; unfold anyFromPred
  split
  · rename_i hlt
    rw [hstep idx hlt (Nat.le_refl _)]
    cases hp : p (s[idx]'hlt)
    · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
      exact sliceLoopAux_search_brk s p (idx + 1) st0 stHit body
        (fun k hk hle => hstep k hk (by omega))
    · simp only [↓reduceIte, result_bind_ok]
  · simp
termination_by s.size - idx

private theorem sliceLoopAux_all_brk {α σ ρ : Type} (s : Array α) (p : α → Bool)
    (idx : Nat) (st0 stFail : σ) (body : α → I64 → σ → Result (LoopStep σ ρ))
    (hstep : ∀ k (hk : k < s.size), idx ≤ k →
      body (s[k]'hk) (Int64.ofInt k) st0 = .ok (if p (s[k]'hk) then .cont st0 else .brk stFail)) :
    sliceLoopAux s idx st0 body =
      .ok (.done (if allFromPred s p idx then st0 else stFail)) := by
  conv => lhs; unfold sliceLoopAux
  conv => rhs; unfold allFromPred
  split
  · rename_i hlt
    rw [hstep idx hlt (Nat.le_refl _)]
    cases hp : p (s[idx]'hlt)
    · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
    · simp only [↓reduceIte, result_bind_ok]
      exact sliceLoopAux_all_brk s p (idx + 1) st0 stFail body
        (fun k hk hle => hstep k hk (by omega))
  · simp
termination_by s.size - idx

private def firstMatchFrom {α ρ : Type} (s : Array α) (p : α → Bool) (f : α → ρ) (idx : Nat) : Option ρ :=
  if h : idx < s.size then
    if p (s[idx]'h) then some (f (s[idx]'h)) else firstMatchFrom s p f (idx + 1)
  else none
termination_by s.size - idx

private theorem sliceLoopAux_first_ret {α ρ : Type} (s : Array α) (p : α → Bool) (f : α → ρ)
    (idx : Nat) (body : α → I64 → Unit → Result (LoopStep Unit ρ))
    (hstep : ∀ k (hk : k < s.size), idx ≤ k →
      body (s[k]'hk) (Int64.ofInt k) () = .ok (if p (s[k]'hk) then .ret (f (s[k]'hk)) else .cont ())) :
    sliceLoopAux s idx () body =
      .ok (match firstMatchFrom s p f idx with | some r => .ret r | none => .done ()) := by
  unfold sliceLoopAux firstMatchFrom
  split
  · rename_i hlt
    rw [hstep idx hlt (Nat.le_refl _)]
    cases hp : p (s[idx]'hlt)
    · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
      exact sliceLoopAux_first_ret s p f (idx + 1) body (fun k hk hle => hstep k hk (by omega))
    · simp only [↓reduceIte, result_bind_ok]
  · simp
termination_by s.size - idx

/-! ## 1. `qual_matches` (`keys.odin:255-258`) -/

private theorem array_eq_append_dot_iff (name pfx col : OdinString) :
    name = pfx ++ #[dotByte] ++ col ↔
      (name.size = pfx.size + 1 + col.size ∧
       ∃ hlt : pfx.size < name.size,
         name[pfx.size]'hlt = dotByte ∧
         name.extract 0 pfx.size = pfx ∧
         name.extract (pfx.size + 1) name.size = col) := by
  constructor
  · intro heq
    subst heq
    have hsz : (pfx ++ #[dotByte] ++ col).size = pfx.size + 1 + col.size := by simp
    have hlt : pfx.size < (pfx ++ #[dotByte] ++ col).size := by omega
    refine ⟨hsz, hlt, ?_, ?_, ?_⟩
    · have hlt1 : pfx.size < (pfx ++ #[dotByte]).size := by simp
      rw [Array.getElem_append_left hlt1, Array.getElem_append_right (Nat.le_refl _)]
      simp
    · apply Array.ext
      · simp
      · intro j hj1 hj2
        rw [Array.getElem_extract]
        have hlt1 : 0 + j < (pfx ++ #[dotByte]).size := by simp; omega
        rw [Array.getElem_append_left hlt1, Array.getElem_append_left (by omega)]
        simp
    · apply Array.ext
      · simp
      · intro j hj1 hj2
        rw [Array.getElem_extract]
        have hge : (pfx ++ #[dotByte]).size ≤ pfx.size + 1 + j := by simp
        rw [Array.getElem_append_right hge]
        simp
  · intro ⟨hsz, hlt, hdot, hpfx, hcol⟩
    apply Array.ext
    · simp [hsz]
    · intro j hj1 hj2
      by_cases hjlt : j < pfx.size
      · have h1 : j < (pfx ++ #[dotByte]).size := by simp; omega
        rw [Array.getElem_append_left h1, Array.getElem_append_left hjlt]
        have hext : (name.extract 0 pfx.size)[j]'(by simp; omega) = pfx[j]'hjlt := by simp [hpfx]
        rw [Array.getElem_extract] at hext
        simpa using hext
      · by_cases hjeq : j = pfx.size
        · subst hjeq
          have h1 : pfx.size < (pfx ++ #[dotByte]).size := by simp
          rw [Array.getElem_append_left h1, Array.getElem_append_right (Nat.le_refl _)]
          simpa using hdot
        · have hjgt : pfx.size + 1 ≤ j := by omega
          have hge : (pfx ++ #[dotByte]).size ≤ j := by simp; omega
          rw [Array.getElem_append_right hge]
          have hext : (name.extract (pfx.size + 1) name.size)[j - (pfx.size + 1)]'(by simp; omega) =
              col[j - (pfx.size + 1)]'(by simp at hj2; omega) := by
            simp [hcol]
          rw [Array.getElem_extract] at hext
          have hidx1 : pfx.size + 1 + (j - (pfx.size + 1)) = j := by omega
          have hidx2 : j - (pfx ++ #[dotByte]).size = j - (pfx.size + 1) := by simp
          simp only [hidx1] at hext
          simp only [hidx2]
          exact hext

/-- Universal exact specification and UB-freedom of patched `keys.odin:qual_matches`:
    `0 < len(prefix) ∧ 0 < len(col) ∧ name == prefix ++ "." ++ col`. -/
theorem qual_matches_exact (name pfx col : OdinString)
    (hname : (name.size : Int) ≤ i64MaxInt)
    (hsum : ((pfx.size + 1 + col.size : Nat) : Int) ≤ i64MaxInt) :
    qual_matches name pfx col = Result.ok (qualMatchesSpec name pfx col) := by
  unfold qual_matches qualMatchesSpec
  rw [sliceLen_ok pfx (by omega), sliceLen_ok col (by omega), sliceLen_ok name hname]
  simp only [result_bind_ok]
  have hp_pos_iff : (Int64.ofInt (pfx.size : Int) > (0 : I64)) ↔ 0 < pfx.size := by
    change ((0 : I64) < Int64.ofInt (pfx.size : Int)) ↔ 0 < pfx.size
    rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat (by omega)]
    have h0 : (0 : I64).toInt = 0 := by decide
    omega
  have hc_pos_iff : (Int64.ofInt (col.size : Int) > (0 : I64)) ↔ 0 < col.size := by
    change ((0 : I64) < Int64.ofInt (col.size : Int)) ↔ 0 < col.size
    rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat (by omega)]
    have h0 : (0 : I64).toInt = 0 := by decide
    omega
  by_cases hp_pos : 0 < pfx.size
  · have hp_gt : Int64.ofInt (pfx.size : Int) > (0 : I64) := hp_pos_iff.mpr hp_pos
    simp only [hp_gt, ↓reduceIte, result_pure_eq, result_bind_ok]
    by_cases hc_pos : 0 < col.size
    · have hc_gt : Int64.ofInt (col.size : Int) > (0 : I64) := hc_pos_iff.mpr hc_pos
      simp only [hc_gt, decide_true, ↓reduceIte, result_pure_eq, result_bind_ok]
      have hadd1 : Int64.ofInt (pfx.size : Int) + (1 : I64) = Int64.ofInt ((pfx.size + 1 : Nat) : Int) :=
        int64_add_one_eq (by omega)
      have hadd2 : Int64.ofInt ((pfx.size + 1 : Nat) : Int) + Int64.ofInt (col.size : Int) =
          Int64.ofInt ((pfx.size + 1 + col.size : Nat) : Int) :=
        int64_add_nat_eq hsum
      rw [hadd1, hadd2]
      have hsz_eq_iff : (Int64.ofInt (name.size : Int) == Int64.ofInt ((pfx.size + 1 + col.size : Nat) : Int)) =
          decide (name.size = pfx.size + 1 + col.size) := by
        by_cases h : name.size = pfx.size + 1 + col.size
        · rw [h]; simp
        · have hne : Int64.ofInt (name.size : Int) ≠ Int64.ofInt ((pfx.size + 1 + col.size : Nat) : Int) := by
            intro heq
            have ht := congrArg Int64.toInt heq
            rw [int64_toInt_ofInt_nat hname, int64_toInt_ofInt_nat hsum] at ht
            omega
          rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h]
      rw [hsz_eq_iff]
      by_cases hsz : name.size = pfx.size + 1 + col.size
      · have hlt : pfx.size < name.size := by omega
        have hsub1 := sliceSub_ok_nat name (0 : I64) (Int64.ofInt (pfx.size : Int))
          0 pfx.size (by decide) (int64_toInt_ofInt_nat (by omega)) (Nat.zero_le _) (by omega)
        have hsub2 := sliceSub_ok_nat name (Int64.ofInt ((pfx.size + 1 : Nat) : Int)) (Int64.ofInt (name.size : Int))
          (pfx.size + 1) name.size (int64_toInt_ofInt_nat (by omega)) (int64_toInt_ofInt_nat hname) (by omega) (Nat.le_refl _)
        have hget := sliceGet_ok_nat name pfx.size hlt (by omega)
        rw [decide_eq_true hsz]
        simp only [↓reduceIte, hget, result_bind_ok, result_pure_eq]
        by_cases hdot : name[pfx.size]'hlt = dotByte
        · have hdotb : (name[pfx.size]'hlt == (46 : U8)) = true := beq_iff_eq.mpr hdot
          simp only [hdotb, ↓reduceIte, hsub1, result_bind_ok]
          by_cases hp : name.extract 0 pfx.size = pfx
          · have hpb : (name.extract 0 pfx.size == pfx) = true := beq_iff_eq.mpr hp
            simp only [hpb, ↓reduceIte, hsub2, result_bind_ok]
            congr 1
            by_cases hc : name.extract (pfx.size + 1) name.size = col
            · have hcb : (name.extract (pfx.size + 1) name.size == col) = true := beq_iff_eq.mpr hc
              have hwhole : name = pfx ++ #[dotByte] ++ col :=
                (array_eq_append_dot_iff name pfx col).mpr ⟨hsz, hlt, hdot, hp, hc⟩
              rw [hcb, decide_eq_true ⟨hp_pos, hc_pos, hwhole⟩]
            · have hcb : (name.extract (pfx.size + 1) name.size == col) = false := beq_eq_false_iff_ne.mpr hc
              have hnot : ¬ (0 < pfx.size ∧ 0 < col.size ∧ name = pfx ++ #[dotByte] ++ col) := fun ⟨_, _, heq⟩ =>
                hc ((array_eq_append_dot_iff name pfx col).mp heq).2.2.2.2
              rw [hcb, decide_eq_false hnot]
          · have hpb : (name.extract 0 pfx.size == pfx) = false := beq_eq_false_iff_ne.mpr hp
            have hnot : ¬ (0 < pfx.size ∧ 0 < col.size ∧ name = pfx ++ #[dotByte] ++ col) := fun ⟨_, _, heq⟩ =>
              hp ((array_eq_append_dot_iff name pfx col).mp heq).2.2.2.1
            rw [hpb, decide_eq_false hnot]; rfl
        · have hdotb : (name[pfx.size]'hlt == (46 : U8)) = false := beq_eq_false_iff_ne.mpr hdot
          have hnot : ¬ (0 < pfx.size ∧ 0 < col.size ∧ name = pfx ++ #[dotByte] ++ col) := fun ⟨_, _, heq⟩ =>
            hdot ((array_eq_append_dot_iff name pfx col).mp heq).2.2.1
          rw [hdotb, decide_eq_false hnot]; rfl
      · have hnot : ¬ (0 < pfx.size ∧ 0 < col.size ∧ name = pfx ++ #[dotByte] ++ col) := fun ⟨_, _, heq⟩ =>
          hsz ((array_eq_append_dot_iff name pfx col).mp heq).1
        rw [decide_eq_false hsz, decide_eq_false hnot]; rfl
    · have hc_ngt : ¬ (Int64.ofInt (col.size : Int) > (0 : I64)) := fun h => hc_pos (hc_pos_iff.mp h)
      have hnot : ¬ (0 < pfx.size ∧ 0 < col.size ∧ name = pfx ++ #[dotByte] ++ col) := fun ⟨_, h, _⟩ => hc_pos h
      simp only [hc_ngt, decide_false, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok, decide_eq_false hnot]
  · have hp_ngt : ¬ (Int64.ofInt (pfx.size : Int) > (0 : I64)) := fun h => hp_pos (hp_pos_iff.mp h)
    have hnot : ¬ (0 < pfx.size ∧ 0 < col.size ∧ name = pfx ++ #[dotByte] ++ col) := fun ⟨h, _, _⟩ => hp_pos h
    simp only [hp_ngt, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok, decide_eq_false hnot]

/-! ## 2. `column_matches` (`keys.odin:260-262`) -/

/-- Universal exact specification and UB-freedom of `keys.odin:column_matches`. -/
theorem column_matches_exact (name col table alias : OdinString)
    (hname : (name.size : Int) ≤ i64MaxInt)
    (htab : ((table.size + 1 + col.size : Nat) : Int) ≤ i64MaxInt)
    (hali : ((alias.size + 1 + col.size : Nat) : Int) ≤ i64MaxInt) :
    column_matches name col table alias = Result.ok (columnMatchesSpec name col table alias) := by
  unfold column_matches columnMatchesSpec
  rw [qual_matches_exact name table col hname htab, qual_matches_exact name alias col hname hali]
  by_cases h1 : (name == col) = true
  · simp [h1]
  · have h1f : (name == col) = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte, Bool.false_or, result_bind_ok, result_pure_eq]
    by_cases h2 : qualMatchesSpec name table col = true
    · simp [h2]
    · have h2f : qualMatchesSpec name table col = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      by_cases hne : (alias != table) = true
      · simp [hne]
      · have heq : alias = table := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne)
        subst heq
        simp [h2f]

/-- Propositional iff characterization of `column_matches`. -/
theorem column_matches_iff (name col table alias : OdinString)
    (hname : (name.size : Int) ≤ i64MaxInt)
    (htab : ((table.size + 1 + col.size : Nat) : Int) ≤ i64MaxInt)
    (hali : ((alias.size + 1 + col.size : Nat) : Int) ≤ i64MaxInt) :
    column_matches name col table alias = Result.ok true ↔ columnMatchesProp name col table alias := by
  rw [column_matches_exact name col table alias hname htab hali]
  unfold columnMatchesSpec qualMatchesSpec columnMatchesProp
  constructor
  · intro h
    have hb := Result.ok.inj h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    rcases hb with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro h
    congr 1
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases h with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3

/-- `column_matches` is symmetric in `(table, alias)` (the `alias != table` guard is a pure optimization). -/
theorem column_matches_symm_table_alias (name col table alias : OdinString)
    (hname : (name.size : Int) ≤ i64MaxInt)
    (htab : ((table.size + 1 + col.size : Nat) : Int) ≤ i64MaxInt)
    (hali : ((alias.size + 1 + col.size : Nat) : Int) ≤ i64MaxInt) :
    column_matches name col table alias = column_matches name col alias table := by
  rw [column_matches_exact name col table alias hname htab hali,
      column_matches_exact name col alias table hname hali htab]
  congr 1
  unfold columnMatchesSpec
  cases (name == col) <;> cases qualMatchesSpec name table col <;> cases qualMatchesSpec name alias col <;> rfl

/-! ## 3. `column_belongs_to` and `column_belongs_to_any` (`keys.odin:264-272`) -/

private theorem odinStringIndexByteAux_eq (s : OdinString) (c : U8) (i : Nat) :
    odinStringIndexByteAux s c i =
      match firstByteFrom s c i with
      | some k => Int64.ofNat k
      | none => (-1 : I64) := by
  unfold odinStringIndexByteAux firstByteFrom
  split
  · split
    · rfl
    · exact odinStringIndexByteAux_eq s c (i + 1)
  · rfl
termination_by s.size - i

private theorem firstByteFrom_lt (s : OdinString) (c : U8) (i k : Nat)
    (h : firstByteFrom s c i = some k) : i ≤ k ∧ k < s.size := by
  unfold firstByteFrom at h
  split at h
  · rename_i hlt
    split at h
    · have heq := Option.some.inj h; subst heq; exact ⟨Nat.le_refl _, hlt⟩
    · have ⟨h1, h2⟩ := firstByteFrom_lt s c (i + 1) k h; exact ⟨by omega, h2⟩
  · cases h
termination_by s.size - i

private theorem odinStringIndexByte_eq (s : OdinString) (c : U8) (hs : (s.size : Int) ≤ i64MaxInt) :
    odinStringIndexByte s c = .ok (match firstByteFrom s c 0 with | some k => Int64.ofNat k | none => (-1 : I64)) := by
  unfold odinStringIndexByte
  have hnotgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hnotgt, ↓reduceIte]
  rw [odinStringIndexByteAux_eq]

/-- Universal exact specification and UB-freedom of patched `keys.odin:column_belongs_to`. -/
theorem column_belongs_to_exact (name table alias : OdinString)
    (hname : (name.size : Int) ≤ i64MaxInt) :
    column_belongs_to name table alias = Result.ok (columnBelongsToSpec name table alias) := by
  unfold column_belongs_to columnBelongsToSpec firstDotIdx dotByte
  rw [odinStringIndexByte_eq name (46 : U8) hname]
  simp only [result_bind_ok]
  cases hf : firstByteFrom name (46 : U8) 0 with
  | none =>
    have hgt : ¬ ((-1 : I64) > (0 : I64)) := by decide
    simp [hgt]
  | some k =>
    have ⟨_, hklt⟩ := firstByteFrom_lt name (46 : U8) 0 k hf
    have hk_toInt : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat_le (by omega)
    have hgt_iff : ((Int64.ofNat k) > (0 : I64)) ↔ 0 < k := by
      change ((0 : I64) < Int64.ofNat k) ↔ 0 < k
      rw [Int64.lt_iff_toInt_lt, hk_toInt]
      have h0 : (0 : I64).toInt = 0 := by decide
      omega
    have hk1_eq : Int64.ofNat k + (1 : I64) = Int64.ofInt ((k + 1 : Nat) : Int) := by
      rw [int64_ofNat_eq_ofInt]
      exact int64_add_one_eq (by omega)
    have hlt_len_iff : (Int64.ofNat k + (1 : I64) < Int64.ofInt (name.size : Int)) ↔ k + 1 < name.size := by
      rw [hk1_eq, Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat (by omega), int64_toInt_ofInt_nat hname]
      omega
    by_cases hpos : 0 < k
    · have hgt : (Int64.ofNat k) > (0 : I64) := hgt_iff.mpr hpos
      rw [sliceLen_ok name hname]
      simp only [hgt, hpos, decide_true, Bool.true_and, ↓reduceIte, result_bind_ok, result_pure_eq]
      by_cases hrem : k + 1 < name.size
      · have hlt_len : Int64.ofNat k + (1 : I64) < Int64.ofInt (name.size : Int) := hlt_len_iff.mpr hrem
        have hsub := sliceSub_ok_nat name (0 : I64) (Int64.ofNat k) 0 k (by decide) hk_toInt (Nat.zero_le _) (by omega)
        simp only [hlt_len, hrem, decide_true, Bool.true_and, ↓reduceIte, hsub, result_bind_ok, result_pure_eq]
        cases (name.extract 0 k == table) <;> cases (name.extract 0 k == alias) <;> rfl
      · have hnlt_len : ¬ (Int64.ofNat k + (1 : I64) < Int64.ofInt (name.size : Int)) := fun h => hrem (hlt_len_iff.mp h)
        simp [hnlt_len, hrem]
    · have hngt : ¬ ((Int64.ofNat k) > (0 : I64)) := fun h => hpos (hgt_iff.mp h)
      simp [hngt, hpos]

/-- Propositional iff characterization of `column_belongs_to`. -/
theorem column_belongs_to_iff (name table alias : OdinString)
    (hname : (name.size : Int) ≤ i64MaxInt) :
    column_belongs_to name table alias = Result.ok true ↔ columnBelongsToProp name table alias := by
  rw [column_belongs_to_exact name table alias hname]
  unfold columnBelongsToSpec columnBelongsToProp
  cases hf : firstDotIdx name with
  | none =>
    constructor
    · intro h; cases Result.ok.inj h
    · intro ⟨i, hi, _⟩; cases hi
  | some k =>
    constructor
    · intro h
      have hb := Result.ok.inj h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hb
      exact ⟨k, rfl, hb.1.1, hb.1.2, hb.2⟩
    · intro ⟨i, hi, hpos, hrem, hor⟩
      have heq := Option.some.inj hi; subst heq
      congr 1
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
      exact ⟨⟨hpos, hrem⟩, hor⟩

/-- Universal exact specification and UB-freedom of patched `keys.odin:column_belongs_to_any`. -/
theorem column_belongs_to_any_exact (name : OdinString) (aliases : OdinSlice OdinString)
    (hname : (name.size : Int) ≤ i64MaxInt) :
    column_belongs_to_any name aliases = Result.ok (columnBelongsToAnySpec name aliases) := by
  unfold column_belongs_to_any columnBelongsToAnySpec firstDotIdx dotByte
  rw [odinStringIndexByte_eq name (46 : U8) hname]
  simp only [result_bind_ok]
  cases hf : firstByteFrom name (46 : U8) 0 with
  | none =>
    have hgt : ¬ ((-1 : I64) > (0 : I64)) := by decide
    simp [hgt]
  | some k =>
    have ⟨_, hklt⟩ := firstByteFrom_lt name (46 : U8) 0 k hf
    have hk_toInt : (Int64.ofNat k).toInt = (k : Int) := int64_toInt_ofNat_le (by omega)
    have hgt_iff : ((Int64.ofNat k) > (0 : I64)) ↔ 0 < k := by
      change ((0 : I64) < Int64.ofNat k) ↔ 0 < k
      rw [Int64.lt_iff_toInt_lt, hk_toInt]
      have h0 : (0 : I64).toInt = 0 := by decide
      omega
    have hk1_eq : Int64.ofNat k + (1 : I64) = Int64.ofInt ((k + 1 : Nat) : Int) := by
      rw [int64_ofNat_eq_ofInt]
      exact int64_add_one_eq (by omega)
    have hlt_len_iff : (Int64.ofNat k + (1 : I64) < Int64.ofInt (name.size : Int)) ↔ k + 1 < name.size := by
      rw [hk1_eq, Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat (by omega), int64_toInt_ofInt_nat hname]
      omega
    by_cases hpos : 0 < k
    · have hgt : (Int64.ofNat k) > (0 : I64) := hgt_iff.mpr hpos
      rw [sliceLen_ok name hname]
      simp only [hgt, hpos, decide_true, Bool.true_and, ↓reduceIte, result_bind_ok, result_pure_eq]
      by_cases hrem : k + 1 < name.size
      · have hlt_len : Int64.ofNat k + (1 : I64) < Int64.ofInt (name.size : Int) := hlt_len_iff.mpr hrem
        have hsub := sliceSub_ok_nat name (0 : I64) (Int64.ofNat k) 0 k (by decide) hk_toInt (Nat.zero_le _) (by omega)
        simp only [hlt_len, hrem, decide_true, Bool.true_and, ↓reduceIte, hsub, result_bind_ok, result_pure_eq]
      · have hnlt_len : ¬ (Int64.ofNat k + (1 : I64) < Int64.ofInt (name.size : Int)) := fun h => hrem (hlt_len_iff.mp h)
        simp [hnlt_len, hrem]
    · have hngt : ¬ ((Int64.ofNat k) > (0 : I64)) := fun h => hpos (hgt_iff.mp h)
      simp [hngt, hpos]

/-- Propositional iff characterization of `column_belongs_to_any`. -/
theorem column_belongs_to_any_iff (name : OdinString) (aliases : OdinSlice OdinString)
    (hname : (name.size : Int) ≤ i64MaxInt) :
    column_belongs_to_any name aliases = Result.ok true ↔ columnBelongsToAnyProp name aliases := by
  rw [column_belongs_to_any_exact name aliases hname]
  unfold columnBelongsToAnySpec columnBelongsToAnyProp
  cases hf : firstDotIdx name with
  | none =>
    constructor
    · intro h; cases Result.ok.inj h
    · intro ⟨i, hi, _⟩; cases hi
  | some k =>
    constructor
    · intro h
      have hb := Result.ok.inj h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact ⟨k, rfl, hb.1.1, hb.1.2, hb.2⟩
    · intro ⟨i, hi, hpos, hrem, hc⟩
      have heq := Option.some.inj hi; subst heq
      congr 1
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hpos, hrem⟩, hc⟩

/-- Empty alias list matches no column. -/
theorem column_belongs_to_any_empty_false (name : OdinString)
    (hname : (name.size : Int) ≤ i64MaxInt) :
    column_belongs_to_any name #[] = Result.ok false := by
  rw [column_belongs_to_any_exact name #[] hname]
  unfold columnBelongsToAnySpec
  cases firstDotIdx name with
  | none => rfl
  | some _ => simp

/-! ## 4. `covers_key` (`keys.odin:107-125`) -/

private theorem odinStringJoin_comma_ok (cols : OdinSlice OdinString)
    (hcols : (cols.size : Int) ≤ i64MaxInt)
    (hres : ((joinStrings cols commaStr).size : Int) ≤ i64MaxInt) :
    odinStringJoin cols #[(44 : U8)] = .ok (joinStrings cols commaStr) := by
  change odinStringJoin cols commaStr = .ok (joinStrings cols commaStr)
  unfold odinStringJoin
  unfold joinStrings at hres ⊢
  have hc_sz : (commaStr.size : Int) ≤ i64MaxInt := by unfold commaStr i64MaxInt; decide
  have h1 : (decide ((cols.size : Int) > i64MaxInt) || decide ((commaStr.size : Int) > i64MaxInt)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · rename_i hne
    have hnotgt : ¬ (((odinStringJoinLoop cols commaStr 1 (cols[0]'(by omega))).size : Int) > i64MaxInt) := by
      simp only [hne, ↓reduceDIte] at hres; omega
    simp [hnotgt]

private theorem odinStringConcatenate_lbl_ok (table j : OdinString)
    (hlbl : ((table ++ lparenStr ++ j ++ rparenStr).size : Int) ≤ i64MaxInt) :
    odinStringConcatenate (#[table, #[(40 : U8)], j, #[(41 : U8)]] : OdinSlice OdinString) =
      .ok (table ++ lparenStr ++ j ++ rparenStr) := by
  change odinStringConcatenate (#[table, lparenStr, j, rparenStr] : OdinSlice OdinString) = _
  unfold odinStringConcatenate odinStringJoin
  have h4 : (decide (((#[table, lparenStr, j, rparenStr] : OdinSlice OdinString).size : Int) > i64MaxInt) ||
             decide (((#[] : OdinString).size : Int) > i64MaxInt)) = false := by
    simp [i64MaxInt]
  simp only [h4, Bool.false_eq_true, ↓reduceIte]
  have hne4 : ¬ ((#[table, lparenStr, j, rparenStr] : OdinSlice OdinString).size = 0) := by simp
  simp only [hne4, ↓reduceDIte]
  have hconcat_eq :
      odinStringJoinLoop (#[table, lparenStr, j, rparenStr] : OdinSlice OdinString) #[] 1
        ((#[table, lparenStr, j, rparenStr] : OdinSlice OdinString)[0]'(by simp)) =
      table ++ lparenStr ++ j ++ rparenStr := by
    unfold odinStringJoinLoop
    simp only [show 1 < (#[table, lparenStr, j, rparenStr] : OdinSlice OdinString).size by simp, ↓reduceDIte]
    unfold odinStringJoinLoop
    simp only [show 2 < (#[table, lparenStr, j, rparenStr] : OdinSlice OdinString).size by simp, ↓reduceDIte]
    unfold odinStringJoinLoop
    simp only [show 3 < (#[table, lparenStr, j, rparenStr] : OdinSlice OdinString).size by simp, ↓reduceDIte]
    unfold odinStringJoinLoop
    simp
  rw [hconcat_eq]
  have hnotgt_lbl : ¬ (((table ++ lparenStr ++ j ++ rparenStr).size : Int) > i64MaxInt) := by omega
  simp only [hnotgt_lbl, ↓reduceIte]

private theorem firstMatchFrom_eq_coversKeyFrom (keys : OdinSlice Key_Fact) (eqs : OdinSlice Equality)
    (scope : Key_Scope) (idx : Nat) :
    (match firstMatchFrom keys (fun k => keyCoveredSpec k eqs scope)
       (fun k => (formatKeyLabel scope.table k.cols, true)) idx with
     | some r => r
     | none => (#[], false)) = coversKeyFrom keys eqs scope idx := by
  unfold firstMatchFrom coversKeyFrom
  by_cases hlt : idx < keys.size
  · simp only [hlt, ↓reduceDIte]
    cases keyCoveredSpec (keys[idx]'hlt) eqs scope
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact firstMatchFrom_eq_coversKeyFrom keys eqs scope (idx + 1)
    · rfl
  · simp only [hlt, ↓reduceDIte]
termination_by keys.size - idx

/-- Universal exact specification and UB-freedom of `keys.odin:covers_key`. -/
theorem covers_key_exact (keys : OdinSlice Key_Fact) (eqs : OdinSlice Equality) (scope : Key_Scope)
    (hkeys : (keys.size : Int) ≤ i64MaxInt)
    (heqs : (eqs.size : Int) ≤ i64MaxInt)
    (hcols_sz : ∀ ki (hki : ki < keys.size), ((keys[ki]'hki).cols.size : Int) ≤ i64MaxInt)
    (htab : ∀ ki (hki : ki < keys.size) j (hj : j < (keys[ki]'hki).cols.size),
      ((scope.table.size + 1 + ((keys[ki]'hki).cols[j]'hj).size : Nat) : Int) ≤ i64MaxInt)
    (hali : ∀ ki (hki : ki < keys.size) j (hj : j < (keys[ki]'hki).cols.size),
      ((scope.alias.size + 1 + ((keys[ki]'hki).cols[j]'hj).size : Nat) : Int) ≤ i64MaxInt)
    (heqL : ∀ i (hi : i < eqs.size), ((eqs[i]'hi).l.size : Int) ≤ i64MaxInt)
    (heqR : ∀ i (hi : i < eqs.size), ((eqs[i]'hi).r.size : Int) ≤ i64MaxInt)
    (hlbl : ∀ ki (hki : ki < keys.size), ((formatKeyLabel scope.table (keys[ki]'hki).cols).size : Int) ≤ i64MaxInt) :
    covers_key keys eqs scope = Result.ok (coversKeySpec keys eqs scope) := by
  unfold covers_key coversKeySpec sliceLoop
  have hnotgt : ¬ ((keys.size : Int) > i64MaxInt) := by omega
  simp only [hnotgt, ↓reduceIte]
  rw [sliceLoopAux_first_ret (p := fun k => keyCoveredSpec k eqs scope)
      (f := fun k => (formatKeyLabel scope.table k.cols, true))]
  · rw [← firstMatchFrom_eq_coversKeyFrom keys eqs scope 0]
    cases firstMatchFrom keys (fun k => keyCoveredSpec k eqs scope)
      (fun k => (formatKeyLabel scope.table k.cols, true)) 0 <;> rfl
  · intro ki hki _
    rw [sliceLen_ok (keys[ki]'hki).cols (hcols_sz ki hki)]
    simp only [result_bind_ok]
    by_cases hzero : (keys[ki]'hki).cols.size = 0
    · have heq0 : (Int64.ofInt ((keys[ki]'hki).cols.size : Int) == (0 : I64)) = true := by
        rw [hzero]; rfl
      have hkcov_f : keyCoveredSpec (keys[ki]'hki) eqs scope = false := by
        unfold keyCoveredSpec; simp [hzero]
      simp [heq0, hkcov_f]
    · have hne0 : (Int64.ofInt ((keys[ki]'hki).cols.size : Int) == (0 : I64)) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have ht := congrArg Int64.toInt heq
        rw [int64_toInt_ofInt_nat (hcols_sz ki hki)] at ht
        have h0i : (0 : I64).toInt = 0 := by decide
        omega
      have hpos : 0 < (keys[ki]'hki).cols.size := by omega
      have hcsz_notgt : ¬ (((keys[ki]'hki).cols.size : Int) > i64MaxInt) := by
        have := hcols_sz ki hki; omega
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, hcsz_notgt]
      rw [sliceLoopAux_all_brk (p := fun col => eqs.any (fun e => eqCoversColSpec e col scope)) (stFail := false)]
      · rw [allFromPred_zero_eq]
        have hcov_eq : (keys[ki]'hki).cols.all (fun col => eqs.any (fun e => eqCoversColSpec e col scope)) =
            keyCoveredSpec (keys[ki]'hki) eqs scope := by
          unfold keyCoveredSpec; simp [hpos]
        rw [hcov_eq]
        cases hcov : keyCoveredSpec (keys[ki]'hki) eqs scope
        · rfl
        · simp only [↓reduceIte, result_bind_ok]
          have hlbl_k := hlbl ki hki
          unfold formatKeyLabel at hlbl_k
          have hj_sz : ((joinStrings (keys[ki]'hki).cols commaStr).size : Int) ≤ i64MaxInt := by
            simp only [Array.size_append] at hlbl_k; omega
          rw [odinStringJoin_comma_ok (keys[ki]'hki).cols (hcols_sz ki hki) hj_sz, result_bind_ok]
          rw [odinStringConcatenate_lbl_ok scope.table (joinStrings (keys[ki]'hki).cols commaStr) hlbl_k, result_bind_ok]
          rfl
      · intro j hj _
        have heqs_notgt : ¬ ((eqs.size : Int) > i64MaxInt) := by omega
        simp only [heqs_notgt, ↓reduceIte]
        rw [sliceLoopAux_search_brk (p := fun e => eqCoversColSpec e ((keys[ki]'hki).cols[j]'hj) scope)
            (stHit := (true, true))]
        · rw [anyFromPred_zero_eq]
          cases eqs.any (fun e => eqCoversColSpec e ((keys[ki]'hki).cols[j]'hj) scope) <;> rfl
        · intro i hi _
          rw [column_matches_exact (eqs[i]'hi).l ((keys[ki]'hki).cols[j]'hj) scope.table scope.alias (heqL i hi) (htab ki hki j hj) (hali ki hki j hj)]
          rw [column_belongs_to_exact (eqs[i]'hi).r scope.table scope.alias (heqR i hi)]
          rw [column_belongs_to_exact (eqs[i]'hi).r scope.other_table scope.other_alias (heqR i hi)]
          rw [column_belongs_to_any_exact (eqs[i]'hi).r scope.other_aliases (heqR i hi)]
          unfold eqCoversColSpec
          simp only [result_bind_ok, result_pure_eq]
          cases hm : columnMatchesSpec (eqs[i]'hi).l ((keys[ki]'hki).cols[j]'hj) scope.table scope.alias
          · simp [Bind.bind]
          · cases hc : (eqs[i]'hi).const
            · cases hjm : (scope.mode == Cover_Mode.Join)
              · simp [Bind.bind]
              · cases hne : ((eqs[i]'hi).r != #[])
                · simp [Bind.bind]
                · cases hself : ((eqs[i]'hi).r != (eqs[i]'hi).l)
                  · simp [Bind.bind]
                  · cases hown : columnBelongsToSpec (eqs[i]'hi).r scope.table scope.alias
                    · cases h1 : columnBelongsToSpec (eqs[i]'hi).r scope.other_table scope.other_alias
                      · cases h2 : columnBelongsToAnySpec (eqs[i]'hi).r scope.other_aliases <;> simp [Bind.bind]
                      · simp [Bind.bind]
                    · simp [Bind.bind]
            · simp [Bind.bind]

private theorem eqCoversColSpec_iff (e : Equality) (col : OdinString) (scope : Key_Scope) :
    eqCoversColSpec e col scope = true ↔ eqCoversColProp e col scope := by
  unfold eqCoversColSpec eqCoversColProp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  have hcm : columnMatchesSpec e.l col scope.table scope.alias = true ↔
      columnMatchesProp e.l col scope.table scope.alias := by
    unfold columnMatchesSpec qualMatchesSpec columnMatchesProp
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ((h1 | h2) | h3)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · rintro (h1 | h2 | h3)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
  have hbt_own : columnBelongsToSpec e.r scope.table scope.alias = true ↔
      columnBelongsToProp e.r scope.table scope.alias := by
    unfold columnBelongsToSpec columnBelongsToProp
    cases hf : firstDotIdx e.r with
    | none =>
      constructor
      · intro h; cases h
      · intro ⟨i, hi, _⟩; cases hi
    | some k =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
      constructor
      · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨k, rfl, h1, h2, h3⟩
      · intro ⟨i, hi, h1, h2, h3⟩; cases hi; exact ⟨⟨h1, h2⟩, h3⟩
  have hbt : columnBelongsToSpec e.r scope.other_table scope.other_alias = true ↔
      columnBelongsToProp e.r scope.other_table scope.other_alias := by
    unfold columnBelongsToSpec columnBelongsToProp
    cases hf : firstDotIdx e.r with
    | none =>
      constructor
      · intro h; cases h
      · intro ⟨i, hi, _⟩; cases hi
    | some k =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
      constructor
      · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨k, rfl, h1, h2, h3⟩
      · intro ⟨i, hi, h1, h2, h3⟩; cases hi; exact ⟨⟨h1, h2⟩, h3⟩
  have hbta : columnBelongsToAnySpec e.r scope.other_aliases = true ↔
      columnBelongsToAnyProp e.r scope.other_aliases := by
    unfold columnBelongsToAnySpec columnBelongsToAnyProp
    cases hf : firstDotIdx e.r with
    | none =>
      constructor
      · intro h; cases h
      · intro ⟨i, hi, _⟩; cases hi
    | some k =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨k, rfl, h1, h2, h3⟩
      · intro ⟨i, hi, h1, h2, h3⟩; cases hi; exact ⟨⟨h1, h2⟩, h3⟩
  have hnot_own : (!(columnBelongsToSpec e.r scope.table scope.alias)) = true ↔
      ¬ columnBelongsToProp e.r scope.table scope.alias := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hbt_own]
  rw [hcm, hnot_own, hbt, hbta]
  constructor
  · rintro ⟨h1, h2 | ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr ⟨h3, h4, h5, h6, h7⟩⟩
  · rintro ⟨h1, h2 | ⟨h3, h4, h5, h6, h7⟩⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩⟩

private theorem keyCoveredSpec_iff (k : Key_Fact) (eqs : OdinSlice Equality) (scope : Key_Scope) :
    keyCoveredSpec k eqs scope = true ↔ keyCoveredProp k eqs scope := by
  unfold keyCoveredSpec keyCoveredProp
  simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true]
  constructor
  · intro ⟨hpos, h⟩
    refine ⟨hpos, fun j hj => ?_⟩
    have hany := h j hj
    rw [Array.any_eq_true] at hany
    obtain ⟨i, hi, he⟩ := hany
    exact ⟨i, hi, (eqCoversColSpec_iff _ _ _).mp he⟩
  · intro ⟨hpos, h⟩
    refine ⟨hpos, fun j hj => ?_⟩
    rw [Array.any_eq_true]
    obtain ⟨i, hi, he⟩ := h j hj
    exact ⟨i, hi, (eqCoversColSpec_iff _ _ _).mpr he⟩

private theorem coversKeyFrom_snd_iff (keys : OdinSlice Key_Fact) (eqs : OdinSlice Equality)
    (scope : Key_Scope) (idx : Nat) :
    (coversKeyFrom keys eqs scope idx).2 = true ↔
      ∃ (ki : Nat) (hki : ki < keys.size), idx ≤ ki ∧ keyCoveredProp (keys[ki]'hki) eqs scope := by
  unfold coversKeyFrom
  split
  · rename_i hlt
    by_cases hc : keyCoveredSpec (keys[idx]'hlt) eqs scope = true
    · simp only [hc, ↓reduceIte, true_iff]
      exact ⟨idx, hlt, Nat.le_refl _, (keyCoveredSpec_iff _ _ _).mp hc⟩
    · have hcf : keyCoveredSpec (keys[idx]'hlt) eqs scope = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      rw [coversKeyFrom_snd_iff keys eqs scope (idx + 1)]
      constructor
      · intro ⟨ki, hki, hge, hk⟩; exact ⟨ki, hki, by omega, hk⟩
      · intro ⟨ki, hki, hge, hk⟩
        by_cases hki_eq : ki = idx
        · subst hki_eq; exact absurd ((keyCoveredSpec_iff _ _ _).mpr hk) hc
        · exact ⟨ki, hki, by omega, hk⟩
  · rename_i hge
    simp only [Bool.false_eq_true, false_iff]
    intro ⟨ki, hki, hle, _⟩; omega
termination_by keys.size - idx

private theorem coversKeyFrom_false_eq (keys : OdinSlice Key_Fact) (eqs : OdinSlice Equality)
    (scope : Key_Scope) (idx : Nat) (hf : (coversKeyFrom keys eqs scope idx).2 = false) :
    coversKeyFrom keys eqs scope idx = (#[], false) := by
  unfold coversKeyFrom at hf ⊢
  split at hf
  · rename_i hlt
    simp only [hlt, ↓reduceDIte]
    by_cases hc : keyCoveredSpec (keys[idx]'hlt) eqs scope = true
    · simp [hc] at hf
    · have hcf : keyCoveredSpec (keys[idx]'hlt) eqs scope = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact coversKeyFrom_false_eq keys eqs scope (idx + 1) hf
  · rename_i hge
    simp only [hge, ↓reduceDIte]
termination_by keys.size - idx

/-- Propositional iff characterization of `covers_key`. -/
theorem covers_key_iff (keys : OdinSlice Key_Fact) (eqs : OdinSlice Equality) (scope : Key_Scope)
    (hkeys : (keys.size : Int) ≤ i64MaxInt)
    (heqs : (eqs.size : Int) ≤ i64MaxInt)
    (hcols_sz : ∀ ki (hki : ki < keys.size), ((keys[ki]'hki).cols.size : Int) ≤ i64MaxInt)
    (htab : ∀ ki (hki : ki < keys.size) j (hj : j < (keys[ki]'hki).cols.size),
      ((scope.table.size + 1 + ((keys[ki]'hki).cols[j]'hj).size : Nat) : Int) ≤ i64MaxInt)
    (hali : ∀ ki (hki : ki < keys.size) j (hj : j < (keys[ki]'hki).cols.size),
      ((scope.alias.size + 1 + ((keys[ki]'hki).cols[j]'hj).size : Nat) : Int) ≤ i64MaxInt)
    (heqL : ∀ i (hi : i < eqs.size), ((eqs[i]'hi).l.size : Int) ≤ i64MaxInt)
    (heqR : ∀ i (hi : i < eqs.size), ((eqs[i]'hi).r.size : Int) ≤ i64MaxInt)
    (hlbl : ∀ ki (hki : ki < keys.size), ((formatKeyLabel scope.table (keys[ki]'hki).cols).size : Int) ≤ i64MaxInt) :
    (∃ lbl, covers_key keys eqs scope = Result.ok (lbl, true)) ↔
      ∃ (ki : Nat) (hki : ki < keys.size), keyCoveredProp (keys[ki]'hki) eqs scope := by
  rw [covers_key_exact keys eqs scope hkeys heqs hcols_sz htab hali heqL heqR hlbl]
  unfold coversKeySpec
  constructor
  · intro ⟨lbl, h⟩
    have hp := Result.ok.inj h
    have hsnd : (coversKeyFrom keys eqs scope 0).2 = true := by rw [hp]
    obtain ⟨ki, hki, _, hk⟩ := (coversKeyFrom_snd_iff keys eqs scope 0).mp hsnd
    exact ⟨ki, hki, hk⟩
  · intro ⟨ki, hki, hk⟩
    have hsnd : (coversKeyFrom keys eqs scope 0).2 = true :=
      (coversKeyFrom_snd_iff keys eqs scope 0).mpr ⟨ki, hki, Nat.zero_le _, hk⟩
    refine ⟨(coversKeyFrom keys eqs scope 0).1, ?_⟩
    congr 1
    cases hp : coversKeyFrom keys eqs scope 0 with
    | mk l b =>
      simp only [hp] at hsnd
      subst hsnd
      rfl

/-- Scope isolation in `.Constant` mode (unconditional, even if `keys` contains empty keys!):
    non-constant join equalities can never cover any key when `scope.mode = .Constant`. -/
theorem covers_key_constant_scope_isolation (keys : OdinSlice Key_Fact) (eqs : OdinSlice Equality)
    (scope : Key_Scope)
    (hmode : scope.mode = Cover_Mode.Constant)
    (hnonconst : ∀ i (hi : i < eqs.size), (eqs[i]'hi).const = false)
    (hkeys : (keys.size : Int) ≤ i64MaxInt)
    (heqs : (eqs.size : Int) ≤ i64MaxInt)
    (hcols_sz : ∀ ki (hki : ki < keys.size), ((keys[ki]'hki).cols.size : Int) ≤ i64MaxInt)
    (htab : ∀ ki (hki : ki < keys.size) j (hj : j < (keys[ki]'hki).cols.size),
      ((scope.table.size + 1 + ((keys[ki]'hki).cols[j]'hj).size : Nat) : Int) ≤ i64MaxInt)
    (hali : ∀ ki (hki : ki < keys.size) j (hj : j < (keys[ki]'hki).cols.size),
      ((scope.alias.size + 1 + ((keys[ki]'hki).cols[j]'hj).size : Nat) : Int) ≤ i64MaxInt)
    (heqL : ∀ i (hi : i < eqs.size), ((eqs[i]'hi).l.size : Int) ≤ i64MaxInt)
    (heqR : ∀ i (hi : i < eqs.size), ((eqs[i]'hi).r.size : Int) ≤ i64MaxInt)
    (hlbl : ∀ ki (hki : ki < keys.size), ((formatKeyLabel scope.table (keys[ki]'hki).cols).size : Int) ≤ i64MaxInt) :
    covers_key keys eqs scope = Result.ok (#[], false) := by
  rw [covers_key_exact keys eqs scope hkeys heqs hcols_sz htab hali heqL heqR hlbl]
  have hno : ¬ ∃ (ki : Nat) (hki : ki < keys.size), keyCoveredProp (keys[ki]'hki) eqs scope := by
    intro ⟨ki, hki, hpos, hcov⟩
    obtain ⟨i, hi, _, hsat⟩ := hcov 0 hpos
    rcases hsat with hc | ⟨hj, _⟩
    · rw [hnonconst i hi] at hc; cases hc
    · rw [hmode] at hj; cases hj
  have hsnd : (coversKeyFrom keys eqs scope 0).2 = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨ki, hki, _, hk⟩ := (coversKeyFrom_snd_iff keys eqs scope 0).mp ht
    exact hno ⟨ki, hki, hk⟩
  exact congrArg Result.ok (coversKeyFrom_false_eq keys eqs scope 0 hsnd)

/-- Scope isolation in `.Join` mode (unconditional, even if `keys` contains empty keys!):
    non-constant equalities whose RHS belongs neither to `(other_table, other_alias)` nor
    to `other_aliases` can never cover any key. -/
theorem covers_key_join_scope_isolation (keys : OdinSlice Key_Fact) (eqs : OdinSlice Equality)
    (scope : Key_Scope)
    (hnonconst : ∀ i (hi : i < eqs.size), (eqs[i]'hi).const = false)
    (houtside : ∀ i (hi : i < eqs.size),
      ¬ columnBelongsToProp (eqs[i]'hi).r scope.other_table scope.other_alias ∧
      ¬ columnBelongsToAnyProp (eqs[i]'hi).r scope.other_aliases)
    (hkeys : (keys.size : Int) ≤ i64MaxInt)
    (heqs : (eqs.size : Int) ≤ i64MaxInt)
    (hcols_sz : ∀ ki (hki : ki < keys.size), ((keys[ki]'hki).cols.size : Int) ≤ i64MaxInt)
    (htab : ∀ ki (hki : ki < keys.size) j (hj : j < (keys[ki]'hki).cols.size),
      ((scope.table.size + 1 + ((keys[ki]'hki).cols[j]'hj).size : Nat) : Int) ≤ i64MaxInt)
    (hali : ∀ ki (hki : ki < keys.size) j (hj : j < (keys[ki]'hki).cols.size),
      ((scope.alias.size + 1 + ((keys[ki]'hki).cols[j]'hj).size : Nat) : Int) ≤ i64MaxInt)
    (heqL : ∀ i (hi : i < eqs.size), ((eqs[i]'hi).l.size : Int) ≤ i64MaxInt)
    (heqR : ∀ i (hi : i < eqs.size), ((eqs[i]'hi).r.size : Int) ≤ i64MaxInt)
    (hlbl : ∀ ki (hki : ki < keys.size), ((formatKeyLabel scope.table (keys[ki]'hki).cols).size : Int) ≤ i64MaxInt) :
    covers_key keys eqs scope = Result.ok (#[], false) := by
  rw [covers_key_exact keys eqs scope hkeys heqs hcols_sz htab hali heqL heqR hlbl]
  have hno : ¬ ∃ (ki : Nat) (hki : ki < keys.size), keyCoveredProp (keys[ki]'hki) eqs scope := by
    intro ⟨ki, hki, hpos, hcov⟩
    obtain ⟨i, hi, _, hsat⟩ := hcov 0 hpos
    rcases hsat with hc | ⟨_, _, _, _, hrel⟩
    · rw [hnonconst i hi] at hc; cases hc
    · rcases hrel with h1 | h2
      · exact (houtside i hi).1 h1
      · exact (houtside i hi).2 h2
  have hsnd : (coversKeyFrom keys eqs scope 0).2 = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨ki, hki, _, hk⟩ := (coversKeyFrom_snd_iff keys eqs scope 0).mp ht
    exact hno ⟨ki, hki, hk⟩
  exact congrArg Result.ok (coversKeyFrom_false_eq keys eqs scope 0 hsnd)

private theorem firstByteFrom_step (s : OdinString) (c : U8) (i : Nat) (h : i < s.size) :
    firstByteFrom s c i = if s[i]'h == c then some i else firstByteFrom s c (i + 1) := by
  conv => lhs; unfold firstByteFrom
  simp [h]

private theorem keyCoveredSpec_single (k : Key_Fact) (eqs : OdinSlice Equality) (scope : Key_Scope) :
    keyCoveredSpec k eqs scope =
      (decide (0 < k.cols.size) && k.cols.toList.all (fun col => eqs.toList.any (fun e => eqCoversColSpec e col scope))) := by
  unfold keyCoveredSpec
  rw [← Array.all_toList]
  congr 2
  funext col
  rw [← Array.any_toList]

/-- Universal fix for Stage 21 empty-key bug (`keys.odin:109`):
    keys with empty `cols = #[]` are NEVER vacuously covered, for ANY `eqs` and ANY `scope`. -/
theorem covers_key_empty_keys_rejected (keys : OdinSlice Key_Fact) (eqs : OdinSlice Equality)
    (scope : Key_Scope)
    (hempty : ∀ ki (hki : ki < keys.size), (keys[ki]'hki).cols.size = 0)
    (hkeys : (keys.size : Int) ≤ i64MaxInt)
    (heqs : (eqs.size : Int) ≤ i64MaxInt)
    (heqL : ∀ i (hi : i < eqs.size), ((eqs[i]'hi).l.size : Int) ≤ i64MaxInt)
    (heqR : ∀ i (hi : i < eqs.size), ((eqs[i]'hi).r.size : Int) ≤ i64MaxInt)
    (hlbl : ((formatKeyLabel scope.table #[]).size : Int) ≤ i64MaxInt) :
    covers_key keys eqs scope = Result.ok (#[], false) := by
  have hcols_sz : ∀ ki (hki : ki < keys.size), ((keys[ki]'hki).cols.size : Int) ≤ i64MaxInt := by
    intro ki hki; rw [hempty ki hki]; unfold i64MaxInt; decide
  have hlbl_all : ∀ ki (hki : ki < keys.size), ((formatKeyLabel scope.table (keys[ki]'hki).cols).size : Int) ≤ i64MaxInt := by
    intro ki hki
    have h0 : (keys[ki]'hki).cols = #[] := Array.eq_empty_of_size_eq_zero (hempty ki hki)
    rw [h0]; exact hlbl
  rw [covers_key_exact keys eqs scope hkeys heqs hcols_sz
    (fun ki hki j hj => by have := hempty ki hki; omega)
    (fun ki hki j hj => by have := hempty ki hki; omega)
    heqL heqR hlbl_all]
  have hno : ¬ ∃ (ki : Nat) (hki : ki < keys.size), keyCoveredProp (keys[ki]'hki) eqs scope := by
    intro ⟨ki, hki, hpos, _⟩
    have := hempty ki hki; omega
  have hsnd : (coversKeyFrom keys eqs scope 0).2 = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨ki, hki, _, hk⟩ := (coversKeyFrom_snd_iff keys eqs scope 0).mp ht
    exact hno ⟨ki, hki, hk⟩
  exact congrArg Result.ok (coversKeyFrom_false_eq keys eqs scope 0 hsnd)

/-- Universal fix for Stage 21 self-join tautology bug (`keys.odin:115-116`):
    non-constant self-equalities (`e.r = e.l`) or same-side RHS columns can NEVER cover any key. -/
theorem covers_key_self_tautology_rejected (keys : OdinSlice Key_Fact) (eqs : OdinSlice Equality)
    (scope : Key_Scope)
    (hnonconst : ∀ i (hi : i < eqs.size), (eqs[i]'hi).const = false)
    (hself : ∀ i (hi : i < eqs.size),
      (eqs[i]'hi).r = (eqs[i]'hi).l ∨ columnBelongsToProp (eqs[i]'hi).r scope.table scope.alias)
    (hkeys : (keys.size : Int) ≤ i64MaxInt)
    (heqs : (eqs.size : Int) ≤ i64MaxInt)
    (hcols_sz : ∀ ki (hki : ki < keys.size), ((keys[ki]'hki).cols.size : Int) ≤ i64MaxInt)
    (htab : ∀ ki (hki : ki < keys.size) j (hj : j < (keys[ki]'hki).cols.size),
      ((scope.table.size + 1 + ((keys[ki]'hki).cols[j]'hj).size : Nat) : Int) ≤ i64MaxInt)
    (hali : ∀ ki (hki : ki < keys.size) j (hj : j < (keys[ki]'hki).cols.size),
      ((scope.alias.size + 1 + ((keys[ki]'hki).cols[j]'hj).size : Nat) : Int) ≤ i64MaxInt)
    (heqL : ∀ i (hi : i < eqs.size), ((eqs[i]'hi).l.size : Int) ≤ i64MaxInt)
    (heqR : ∀ i (hi : i < eqs.size), ((eqs[i]'hi).r.size : Int) ≤ i64MaxInt)
    (hlbl : ∀ ki (hki : ki < keys.size), ((formatKeyLabel scope.table (keys[ki]'hki).cols).size : Int) ≤ i64MaxInt) :
    covers_key keys eqs scope = Result.ok (#[], false) := by
  rw [covers_key_exact keys eqs scope hkeys heqs hcols_sz htab hali heqL heqR hlbl]
  have hno : ¬ ∃ (ki : Nat) (hki : ki < keys.size), keyCoveredProp (keys[ki]'hki) eqs scope := by
    intro ⟨ki, hki, hpos, hcov⟩
    obtain ⟨i, hi, _, hsat⟩ := hcov 0 hpos
    rcases hsat with hc | ⟨_, _, hne, hnotown, _⟩
    · rw [hnonconst i hi] at hc; cases hc
    · rcases hself i hi with heq | hown
      · exact hne heq
      · exact hnotown hown
  have hsnd : (coversKeyFrom keys eqs scope 0).2 = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨ki, hki, _, hk⟩ := (coversKeyFrom_snd_iff keys eqs scope 0).mp ht
    exact hno ⟨ki, hki, hk⟩
  exact congrArg Result.ok (coversKeyFrom_false_eq keys eqs scope 0 hsnd)

/-- Fixed Stage 21 `keys.odin` concrete witnesses:
    1. Empty key `cols = #[]` is rejected (`(#[], false)`).
    2. Self-join tautology `t.id = t.id` is rejected (`(#[], false)`), while valid aliased
       self-join `x.id = y.id` (`t AS x JOIN t AS y`) still covers `t(id)`!
    3. Trailing-dot malformed RHS `t.id = o.` is rejected (`(#[], false)`), and
       `column_belongs_to "o." "o" "o" = false`.
    4. Leading-dot empty prefix `".id"` is now rejected by both `qual_matches` and `column_matches`. -/
theorem covers_key_self_join_and_parser_edges_fixed :
    let t : OdinString := #[116]
    let o : OdinString := #[111]
    let x : OdinString := #[120]
    let y : OdinString := #[121]
    let a : OdinString := #[97]
    let idCol : OdinString := #[105, 100]
    let tid : OdinString := #[116, 46, 105, 100]
    let xid : OdinString := #[120, 46, 105, 100]
    let yid : OdinString := #[121, 46, 105, 100]
    let odot : OdinString := #[111, 46]
    let dotid : OdinString := #[46, 105, 100]
    let emptyKey : Key_Fact := { kind := Key_Kind.UNIQUE, cols := #[] }
    let key : Key_Fact := { kind := Key_Kind.PRIMARY, cols := #[idCol] }
    let constScope : Key_Scope := { table := t, alias := t, mode := Cover_Mode.Constant }
    let selfScope : Key_Scope := { table := t, alias := t, other_table := t, other_alias := t, mode := Cover_Mode.Join }
    let aliasSelfScope : Key_Scope := { table := t, alias := x, other_table := t, other_alias := y, mode := Cover_Mode.Join }
    let joinScope : Key_Scope := { table := t, alias := t, other_table := o, other_alias := o, mode := Cover_Mode.Join }
    let selfEq : Equality := { l := tid, r := tid, const := false }
    let aliasSelfEq : Equality := { l := xid, r := yid, const := false }
    let trailEq : Equality := { l := tid, r := odot, const := false }
    covers_key #[emptyKey] #[] constScope = Result.ok (#[], false) ∧
    covers_key #[key] #[selfEq] selfScope = Result.ok (#[], false) ∧
    covers_key #[key] #[aliasSelfEq] aliasSelfScope = Result.ok (#[116, 40, 105, 100, 41], true) ∧
    covers_key #[key] #[trailEq] joinScope = Result.ok (#[], false) ∧
    column_belongs_to odot o o = Result.ok false ∧
    column_matches dotid idCol #[] a = Result.ok false := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact covers_key_empty_keys_rejected _ _ _
      (fun ki hki => by have h0 : ki = 0 := by simp at hki; omega
                        subst h0; rfl)
      (by unfold i64MaxInt; decide) (by unfold i64MaxInt; decide)
      (fun i hi => by simp at hi) (fun i hi => by simp at hi)
      (by unfold formatKeyLabel joinStrings lparenStr rparenStr i64MaxInt; decide)
  · exact covers_key_self_tautology_rejected _ _ _
      (fun i hi => by have h0 : i = 0 := by simp at hi; omega
                      subst h0; rfl)
      (fun i hi => by have h0 : i = 0 := by simp at hi; omega
                      subst h0; exact Or.inl rfl)
      (by unfold i64MaxInt; decide) (by unfold i64MaxInt; decide)
      (fun ki hki => by have h0 : ki = 0 := by simp at hki; omega
                        subst h0; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun ki hki j hj => by have h0 : ki = 0 := by simp at hki; omega
                             subst h0; have h1 : j = 0 := by simp at hj; omega
                             subst h1; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun ki hki j hj => by have h0 : ki = 0 := by simp at hki; omega
                             subst h0; have h1 : j = 0 := by simp at hj; omega
                             subst h1; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun i hi => by have h0 : i = 0 := by simp at hi; omega
                      subst h0; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun i hi => by have h0 : i = 0 := by simp at hi; omega
                      subst h0; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun ki hki => by have h0 : ki = 0 := by simp at hki; omega
                        subst h0; simp only [Array.getElem_singleton]; unfold formatKeyLabel joinStrings odinStringJoinLoop lparenStr rparenStr i64MaxInt; decide)
  · rw [covers_key_exact _ _ _
      (by unfold i64MaxInt; decide) (by unfold i64MaxInt; decide)
      (fun ki hki => by have h0 : ki = 0 := by simp at hki; omega
                        subst h0; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun ki hki j hj => by have h0 : ki = 0 := by simp at hki; omega
                             subst h0; have h1 : j = 0 := by simp at hj; omega
                             subst h1; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun ki hki j hj => by have h0 : ki = 0 := by simp at hki; omega
                             subst h0; have h1 : j = 0 := by simp at hj; omega
                             subst h1; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun i hi => by have h0 : i = 0 := by simp at hi; omega
                      subst h0; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun i hi => by have h0 : i = 0 := by simp at hi; omega
                      subst h0; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun ki hki => by have h0 : ki = 0 := by simp at hki; omega
                        subst h0; simp only [Array.getElem_singleton]; unfold formatKeyLabel joinStrings odinStringJoinLoop lparenStr rparenStr i64MaxInt; decide)]
    unfold coversKeySpec coversKeyFrom
    simp only [Array.getElem_singleton, keyCoveredSpec_single]
    have hcov : eqCoversColSpec { l := #[120, 46, 105, 100], r := #[121, 46, 105, 100], const := false }
        #[105, 100] { table := #[116], alias := #[120], other_table := #[116], other_alias := #[121], mode := Cover_Mode.Join } = true := by
      unfold eqCoversColSpec columnMatchesSpec qualMatchesSpec columnBelongsToSpec firstDotIdx
      dsimp only
      have hdot : firstByteFrom #[121, 46, 105, 100] dotByte 0 = some 1 := by
        rw [firstByteFrom_step _ _ 0 (by decide), firstByteFrom_step _ _ 1 (by decide)]
        decide
      rw [hdot]; decide
    simp only [Array.size_singleton, show 0 < 1 by omega, decide_true, Bool.true_and, ↓reduceDIte,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hcov, ↓reduceIte]
    unfold formatKeyLabel joinStrings odinStringJoinLoop lparenStr rparenStr; decide
  · rw [covers_key_exact _ _ _
      (by unfold i64MaxInt; decide) (by unfold i64MaxInt; decide)
      (fun ki hki => by have h0 : ki = 0 := by simp at hki; omega
                        subst h0; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun ki hki j hj => by have h0 : ki = 0 := by simp at hki; omega
                             subst h0; have h1 : j = 0 := by simp at hj; omega
                             subst h1; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun ki hki j hj => by have h0 : ki = 0 := by simp at hki; omega
                             subst h0; have h1 : j = 0 := by simp at hj; omega
                             subst h1; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun i hi => by have h0 : i = 0 := by simp at hi; omega
                      subst h0; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun i hi => by have h0 : i = 0 := by simp at hi; omega
                      subst h0; simp only [Array.getElem_singleton]; unfold i64MaxInt; decide)
      (fun ki hki => by have h0 : ki = 0 := by simp at hki; omega
                        subst h0; simp only [Array.getElem_singleton]; unfold formatKeyLabel joinStrings odinStringJoinLoop lparenStr rparenStr i64MaxInt; decide)]
    unfold coversKeySpec coversKeyFrom
    simp only [Array.getElem_singleton, keyCoveredSpec_single]
    have hcov : eqCoversColSpec { l := #[116, 46, 105, 100], r := #[111, 46], const := false }
        #[105, 100] { table := #[116], alias := #[116], other_table := #[111], other_alias := #[111], mode := Cover_Mode.Join } = false := by
      unfold eqCoversColSpec columnMatchesSpec qualMatchesSpec columnBelongsToSpec columnBelongsToAnySpec firstDotIdx
      dsimp only
      have hdot : firstByteFrom #[111, 46] dotByte 0 = some 1 := by
        rw [firstByteFrom_step _ _ 0 (by decide), firstByteFrom_step _ _ 1 (by decide)]
        decide
      rw [hdot]; decide
    simp only [Array.size_singleton, show 0 < 1 by omega, decide_true, Bool.true_and, ↓reduceDIte,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hcov, Bool.false_eq_true, ↓reduceIte]
    unfold coversKeyFrom; simp
  · rw [column_belongs_to_exact _ _ _ (by unfold i64MaxInt; decide)]
    unfold columnBelongsToSpec firstDotIdx
    have hdot : firstByteFrom #[111, 46] dotByte 0 = some 1 := by
      rw [firstByteFrom_step _ _ 0 (by decide), firstByteFrom_step _ _ 1 (by decide)]
      decide
    rw [hdot]; decide
  · rw [column_matches_exact _ _ _ _ (by unfold i64MaxInt; decide) (by unfold i64MaxInt; decide) (by unfold i64MaxInt; decide)]
    decide

/-! ## 5. `column_ref` and `is_const` (`keys.odin:245-253`) -/

/-- Universal exact specification and UB-freedom of `keys.odin:column_ref` on `Option Expr`. -/
theorem column_ref_exact (e : Option Expr) :
    column_ref e = Result.ok (columnRefSpec e, e) := by
  cases e with
  | none => rfl
  | some ex =>
    unfold column_ref columnRefSpec derefMut
    simp only [Option.isSome_some, ↓reduceIte, result_bind_ok, result_pure_eq]
    cases ex.kind <;> rfl

/-- Universal exact specification and UB-freedom of `keys.odin:is_const` on `Option Expr`. -/
theorem is_const_exact (e : Option Expr) :
    is_const e = Result.ok (isConstSpec e, e) := by
  cases e with
  | none => rfl
  | some ex =>
    unfold is_const isConstSpec isConstKind derefMut
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure_eq]
    cases ex.kind <;> rfl

/-- `column_ref` and `is_const` are strictly disjoint: any constant expression
    (including `.NULL`) yields empty `column_ref`. -/
theorem column_ref_is_const_disjoint (e : Option Expr) :
    ∀ e', is_const e = Result.ok (true, e') → column_ref e = Result.ok (#[], e) := by
  intro e' h
  rw [is_const_exact] at h
  rw [column_ref_exact]
  cases e with
  | none =>
    have hp := Result.ok.inj h
    simp [isConstSpec] at hp
  | some ex =>
    have hp := Result.ok.inj h
    have hc : isConstKind ex.kind = true := by simpa [isConstSpec] using congrArg Prod.fst hp
    cases hk : ex.kind <;> simp [hk, isConstKind] at hc <;> simp [columnRefSpec, hk]

end TinyQueryVerified.Stage21KeysProof
