import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage21SchedulerCaptured
import TinyQueryVerified.Stage21SchedulerSpec

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage21SchedulerCaptured
open TinyQueryVerified.Stage21SchedulerSpec

namespace TinyQueryVerified.Stage21SchedulerProof

/-! ## Shared `Int64` / `slice` / `sliceLoopAux` helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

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

private theorem fixedGetI64_0 (e : Vector I64 2) : fixedGetI64 e (0 : I64) = .ok e[0] :=
  fixedGetI64_of_lt e (0 : I64) (by decide) (by decide)

private theorem fixedGetI64_1 (e : Vector I64 2) : fixedGetI64 e (1 : I64) = .ok e[1] :=
  fixedGetI64_of_lt e (1 : I64) (by decide) (by decide)

private theorem decide_i64_lt_eq (a b : I64) :
    decide (a < b) = decide (a.toInt < b.toInt) := by
  by_cases h : a.toInt < b.toInt
  · have hlt : a < b := Int64.lt_iff_toInt_lt.mpr h
    simp [hlt, h]
  · have hnlt : ¬ (a < b) := fun hc => h (Int64.lt_iff_toInt_lt.mp hc)
    simp [hnlt, h]

private theorem sliceLoopAux_congr {α σ ρ : Type} (s : Array α) (idx : Nat) (st : σ)
    (b1 b2 : α → I64 → σ → Result (LoopStep σ ρ))
    (heq : ∀ k (hk : k < s.size) st', idx ≤ k → b1 (s[k]'hk) (Int64.ofInt k) st' = b2 (s[k]'hk) (Int64.ofInt k) st') :
    sliceLoopAux s idx st b1 = sliceLoopAux s idx st b2 := by
  conv => lhs; unfold sliceLoopAux
  conv => rhs; unfold sliceLoopAux
  split
  · rename_i hlt
    rw [heq idx hlt st (Nat.le_refl _)]
    cases b2 (s[idx]'hlt) (Int64.ofInt idx) st with
    | ub m => rfl
    | ok step =>
      cases step with
      | cont st' =>
        simp only [result_bind_ok]
        exact sliceLoopAux_congr s (idx + 1) st' b1 b2 (fun k hk st'' hle => heq k hk st'' (by omega))
      | brk st' => rfl
      | ret r => rfl
  · rfl
termination_by s.size - idx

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

/-- General early-break search lemma for `sliceLoopAux`: if at state `st0`, every element `s[k]`
    either breaks with `stHit` (when `p s[k] = true`) or continues unchanged with `st0` (when `false`),
    then the loop evaluates to `stHit` iff `anyFromPred s p idx = true`. -/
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

/-! ## 1. `order_cross_count` (`scheduler.odin:45-57`) -/

/-- Fixed Stage 21 bug (`scheduler.odin:46`): empty `order = #[]` now returns `0` cleanly
    instead of triggering `.ub "slice low > high"`, for arbitrary `edges` (no bounds needed on `edges`). -/
theorem order_cross_count_empty_zero (edges : OdinSlice (Vector I64 2)) :
    order_cross_count #[] edges = Result.ok (0 : I64) := by
  unfold order_cross_count
  rfl

private theorem crossCountFrom_le (order : OdinSlice I64) (edges : OdinSlice (Vector I64 2)) (idx : Nat) :
    crossCountFrom order edges idx ≤ order.size - 1 - idx := by
  unfold crossCountFrom
  split
  · rename_i hlt
    have ih := crossCountFrom_le order edges (idx + 1)
    split <;> omega
  · omega
termination_by order.size - idx

private theorem outer_count_loop (order : OdinSlice I64) (edges : OdinSlice (Vector I64 2))
    (idx acc : Nat)
    (hord : (order.size : Int) ≤ i64MaxInt)
    (hacc : ((acc + crossCountFrom order edges idx : Nat) : Int) ≤ i64MaxInt) :
    (sliceLoopAux (order.extract 1 order.size) idx (Int64.ofInt (acc : Int))
      (fun ti i cross =>
        .ok (LoopStep.cont (if hasEdgeToPrefix order edges (i.toInt.toNat + 1) ti then cross else cross + (1 : I64))))
      : Result (LoopOut I64 I64)) =
    .ok (.done (Int64.ofInt ((acc + crossCountFrom order edges idx : Nat) : Int))) := by
  conv => lhs; unfold sliceLoopAux
  have hsz_ext : (order.extract 1 order.size).size = order.size - 1 := by simp [Array.size_extract]
  split
  · rename_i hlt
    have hlt1 : idx + 1 < order.size := by omega
    have hget : (order.extract 1 order.size)[idx]'hlt = order[idx + 1]'hlt1 := by
      simp [Array.getElem_extract, Nat.add_comm]
    have hidx : (Int64.ofInt (idx : Int)).toInt.toNat = idx := by
      rw [int64_toInt_ofInt_nat (by omega)]; simp
    simp only [hget, hidx, result_bind_ok]
    have hcf : crossCountFrom order edges idx =
        (if hasEdgeToPrefix order edges (idx + 1) (order[idx + 1]'hlt1) then 0 else 1) +
        crossCountFrom order edges (idx + 1) := by
      conv => lhs; unfold crossCountFrom
      simp [hlt1]
    cases hc : hasEdgeToPrefix order edges (idx + 1) (order[idx + 1]'hlt1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hc] at hcf; simp only [Bool.false_eq_true, ↓reduceIte] at hcf
      rw [int64_add_one_eq (by omega)]
      have hrec := outer_count_loop order edges (idx + 1) (acc + 1) hord (by omega)
      have heq : acc + 1 + crossCountFrom order edges (idx + 1) = acc + crossCountFrom order edges idx := by omega
      rw [heq] at hrec; exact hrec
    · simp only [↓reduceIte]
      rw [hc] at hcf; simp only [↓reduceIte, Nat.zero_add] at hcf
      have hrec := outer_count_loop order edges (idx + 1) acc hord (by omega)
      rw [← hcf] at hrec; exact hrec
  · rename_i hge
    have hge1 : ¬ (idx + 1 < order.size) := by omega
    have hcf0 : crossCountFrom order edges idx = 0 := by unfold crossCountFrom; simp [hge1]
    simp [hcf0]
termination_by (order.extract 1 order.size).size - idx

/-- Universal exact Cartesian-product cut specification and UB-freedom of
    `scheduler.odin:order_cross_count` for ALL join orders (including empty `#[]`, singleton,
    `len(order) > 64`, and arbitrary `i64` node IDs — zero panic, zero 64-bit shift UB,
    zero node-ID OOB!). -/
theorem order_cross_count_exact (order : OdinSlice I64) (edges : OdinSlice (Vector I64 2))
    (hord : (order.size : Int) ≤ i64MaxInt)
    (hedges : (edges.size : Int) ≤ i64MaxInt) :
    order_cross_count order edges = Result.ok (Int64.ofInt (crossCountNat order edges : Int)) := by
  unfold order_cross_count crossCountNat
  rw [sliceLen_ok order hord]
  simp only [result_bind_ok]
  have hle1_iff : (Int64.ofInt (order.size : Int) ≤ (1 : I64)) ↔ order.size ≤ 1 := by
    rw [Int64.le_iff_toInt_le, int64_toInt_ofInt_nat hord]
    have h1 : (1 : I64).toInt = 1 := by decide
    omega
  by_cases hle1 : order.size ≤ 1
  · have hc : Int64.ofInt (order.size : Int) ≤ (1 : I64) := hle1_iff.mpr hle1
    simp only [hc, ↓reduceIte, result_pure_eq]
    unfold crossCountFrom
    have hnot : ¬ (0 + 1 < order.size) := by omega
    simp [hnot]
  · have hnc : ¬ (Int64.ofInt (order.size : Int) ≤ (1 : I64)) := fun h => hle1 (hle1_iff.mp h)
    have hne : 1 ≤ order.size := by omega
    simp only [hnc, ↓reduceIte]
    have hsub := sliceSub_ok_nat order (1 : I64) (Int64.ofInt (order.size : Int))
      1 order.size (by decide) (int64_toInt_ofInt_nat hord) hne (Nat.le_refl _)
    rw [hsub]
    simp only [result_bind_ok, sliceLoop]
    have hsz_ext : (order.extract 1 order.size).size = order.size - 1 := by simp [Array.size_extract]
    have hnotgt : ¬ (((order.extract 1 order.size).size : Int) > i64MaxInt) := by omega
    simp only [hnotgt, ↓reduceIte]
    have h0 : (0 : I64) = Int64.ofInt ((0 : Nat) : Int) := by decide
    have hle : crossCountFrom order edges 0 ≤ order.size - 1 := by
      have := crossCountFrom_le order edges 0; omega
    have hloop := outer_count_loop order edges 0 0 hord (by omega)
    simp only [Nat.zero_add] at hloop
    rw [← h0] at hloop
    have houter :
        sliceLoopAux (order.extract 1 order.size) 0 (0 : I64)
          (fun ti i cross =>
            .ok (LoopStep.cont (if hasEdgeToPrefix order edges (i.toInt.toNat + 1) ti then cross else cross + (1 : I64)))) =
        .ok (.done (Int64.ofInt (crossCountFrom order edges 0 : Int))) := hloop
    suffices hmain :
        (do
          let __do_lift ← sliceLoopAux (order.extract 1 order.size) 0 (0 : I64)
            (fun ti i cross =>
              .ok (LoopStep.cont (if hasEdgeToPrefix order edges (i.toInt.toNat + 1) ti then cross else cross + (1 : I64))))
          match __do_lift with
          | .ret r => pure r
          | .done r => pure r) =
        Result.ok (Int64.ofInt (crossCountFrom order edges 0 : Int)) by
      rw [← hmain]
      congr 1
      apply sliceLoopAux_congr
      intro k hk cross _
      have hk1 : k + 1 ≤ order.size := by omega
      have hedg_notgt : ¬ ((edges.size : Int) > i64MaxInt) := by omega
      have hadd : Int64.ofInt (k : Int) + (1 : I64) = Int64.ofInt ((k + 1 : Nat) : Int) :=
        int64_add_one_eq (by omega)
      have hsub_k : sliceSub order (0 : I64) (Int64.ofInt (k : Int) + (1 : I64)) = .ok (order.extract 0 (k + 1)) := by
        rw [hadd]
        exact sliceSub_ok_nat order (0 : I64) (Int64.ofInt ((k + 1 : Nat) : Int))
          0 (k + 1) (by decide) (int64_toInt_ofInt_nat (by omega)) (Nat.zero_le _) hk1
      have hpref_notgt : ¬ (((order.extract 0 (k + 1)).size : Int) > i64MaxInt) := by
        simp only [Array.size_extract]; omega
      simp only [hedg_notgt, ↓reduceIte]
      have hidx : (Int64.ofInt (k : Int)).toInt.toNat = k := by
        rw [int64_toInt_ofInt_nat (by omega)]; simp
      rw [hidx]
      rw [sliceLoopAux_search_brk (p := fun e => edgeHitsPrefix order e ((order.extract 1 order.size)[k]'hk) (k + 1))
          (stHit := (true, true, cross))]
      · rw [anyFromPred_zero_eq]
        unfold hasEdgeToPrefix
        cases edges.any (fun e => edgeHitsPrefix order e ((order.extract 1 order.size)[k]'hk) (k + 1)) <;> rfl
      · intro ei hei _
        rw [hsub_k, result_bind_ok]
        simp only [hpref_notgt, ↓reduceIte]
        rw [sliceLoopAux_search_brk (p := fun tj => edgeConnects (edges[ei]'hei) ((order.extract 1 order.size)[k]'hk) tj)
            (stHit := (true, true, cross))]
        · rw [anyFromPred_zero_eq]
          unfold edgeHitsPrefix
          cases (order.extract 0 (k + 1)).any (fun tj => edgeConnects (edges[ei]'hei) ((order.extract 1 order.size)[k]'hk) tj) <;> rfl
        · intro j hj _
          rw [fixedGetI64_0, fixedGetI64_1]
          unfold edgeConnects
          simp only [result_bind_ok, result_pure_eq]
          cases h0 : ((edges[ei]'hei)[0] == (order.extract 1 order.size)[k]'hk) <;>
          cases h1 : ((edges[ei]'hei)[1] == (order.extract 0 (k + 1))[j]'hj) <;>
          cases h2 : ((edges[ei]'hei)[1] == (order.extract 1 order.size)[k]'hk) <;>
          cases h3 : ((edges[ei]'hei)[0] == (order.extract 0 (k + 1))[j]'hj) <;>
            simp [Bind.bind]
    rw [houter]
    rfl

/-- Universal UB-freedom of `order_cross_count` across ALL `order` and `edges`. -/
theorem order_cross_count_no_ub (order : OdinSlice I64) (edges : OdinSlice (Vector I64 2))
    (hord : (order.size : Int) ≤ i64MaxInt)
    (hedges : (edges.size : Int) ≤ i64MaxInt) :
    ∃ c : I64, order_cross_count order edges = Result.ok c :=
  ⟨Int64.ofInt (crossCountNat order edges : Int), order_cross_count_exact order edges hord hedges⟩

/-- Exact range bounds: `0 ≤ count ≤ len(order) - 1` for EVERY `order` (including empty). -/
theorem order_cross_count_bounds (order : OdinSlice I64) (edges : OdinSlice (Vector I64 2))
    (hord : (order.size : Int) ≤ i64MaxInt)
    (hedges : (edges.size : Int) ≤ i64MaxInt) :
    ∃ c : I64,
      order_cross_count order edges = Result.ok c ∧
      0 ≤ c.toInt ∧
      c.toInt ≤ ((order.size - 1 : Nat) : Int) := by
  rw [order_cross_count_exact order edges hord hedges]
  have hle : crossCountNat order edges ≤ order.size - 1 := by
    unfold crossCountNat
    have := crossCountFrom_le order edges 0; omega
  refine ⟨Int64.ofInt (crossCountNat order edges : Int), rfl, ?_, ?_⟩
  · rw [int64_toInt_ofInt_nat (by omega)]; omega
  · rw [int64_toInt_ofInt_nat (by omega)]; omega

/-- A singleton join order always has `0` Cartesian products (even for arbitrary `edges`). -/
theorem order_cross_count_singleton (t : I64) (edges : OdinSlice (Vector I64 2)) :
    order_cross_count #[t] edges = Result.ok (0 : I64) := by
  unfold order_cross_count
  rfl

private theorem crossCountFrom_no_edges (order : OdinSlice I64) (idx : Nat) :
    crossCountFrom order #[] idx = order.size - 1 - idx := by
  unfold crossCountFrom
  split
  · rename_i hlt
    have hno : hasEdgeToPrefix order #[] (idx + 1) (order[idx + 1]'hlt) = false := by
      unfold hasEdgeToPrefix; simp
    rw [hno, crossCountFrom_no_edges order (idx + 1)]
    simp; omega
  · omega
termination_by order.size - idx

/-- Completely disconnected graph (`edges = #[]`): every join step after the first
    is a Cartesian product (`count = len(order) - 1`, or `0` for empty `order`). -/
theorem order_cross_count_disconnected (order : OdinSlice I64)
    (hord : (order.size : Int) ≤ i64MaxInt) :
    order_cross_count order #[] = Result.ok (Int64.ofInt ((order.size - 1 : Nat) : Int)) := by
  have hedges : ((#[] : OdinSlice (Vector I64 2)).size : Int) ≤ i64MaxInt := by
    unfold i64MaxInt; decide
  rw [order_cross_count_exact order #[] hord hedges]
  unfold crossCountNat
  rw [crossCountFrom_no_edges order 0]
  simp

private theorem hasEdgeToPrefix_iff (order : OdinSlice I64) (edges : OdinSlice (Vector I64 2))
    (k : Nat) (hk : k < order.size) :
    hasEdgeToPrefix order edges k (order[k]'hk) = true ↔
      isConnectedToPrefix order edges k hk := by
  unfold hasEdgeToPrefix edgeHitsPrefix isConnectedToPrefix
  rw [Array.any_eq_true]
  constructor
  · intro ⟨ei, hei, hany⟩
    rw [Array.any_eq_true] at hany
    obtain ⟨j, hj, he⟩ := hany
    have hjlt : j < k := by simp only [Array.size_extract] at hj; omega
    have hget : (order.extract 0 k)[j]'hj = order[j]'(by omega) := by
      simp [Array.getElem_extract]
    rw [hget] at he
    exact ⟨ei, hei, j, hjlt, he⟩
  · intro ⟨ei, hei, j, hj, he⟩
    refine ⟨ei, hei, ?_⟩
    rw [Array.any_eq_true]
    have hj' : j < (order.extract 0 k).size := by simp only [Array.size_extract]; omega
    refine ⟨j, hj', ?_⟩
    have hget : (order.extract 0 k)[j]'hj' = order[j]'(by omega) := by
      simp [Array.getElem_extract]
    rw [hget]
    exact he

private theorem crossCountFrom_eq_zero_iff (order : OdinSlice I64) (edges : OdinSlice (Vector I64 2)) (idx : Nat) :
    crossCountFrom order edges idx = 0 ↔
      ∀ k (hk : k < order.size), idx + 1 ≤ k → isConnectedToPrefix order edges k hk := by
  unfold crossCountFrom
  split
  · rename_i hlt
    rw [Nat.add_eq_zero_iff, crossCountFrom_eq_zero_iff order edges (idx + 1)]
    constructor
    · intro ⟨hhead, htail⟩ k hk hge
      by_cases heq : k = idx + 1
      · subst heq
        have ht : hasEdgeToPrefix order edges (idx + 1) (order[idx + 1]'hlt) = true := by
          cases hc : hasEdgeToPrefix order edges (idx + 1) (order[idx + 1]'hlt)
          · simp [hc] at hhead
          · rfl
        exact (hasEdgeToPrefix_iff order edges (idx + 1) hlt).mp ht
      · exact htail k hk (by omega)
    · intro hall
      have hconn := hall (idx + 1) hlt (Nat.le_refl _)
      have ht := (hasEdgeToPrefix_iff order edges (idx + 1) hlt).mpr hconn
      exact ⟨by simp [ht], fun k hk hge => hall k hk (by omega)⟩
  · rename_i hge
    simp only [true_iff]
    intro k hk hle; omega
termination_by order.size - idx

/-- Exact zero-cross characterization: ANY join order (including empty) has `0` Cartesian products
    iff every table `order[k]` (`1 ≤ k < len(order)`) is connected by at least one edge in
    `edges` to some earlier table `order[0..k-1]`. -/
theorem order_cross_count_zero_iff_connected (order : OdinSlice I64) (edges : OdinSlice (Vector I64 2))
    (hord : (order.size : Int) ≤ i64MaxInt)
    (hedges : (edges.size : Int) ≤ i64MaxInt) :
    order_cross_count order edges = Result.ok (0 : I64) ↔
      ∀ k (hk : k < order.size), 1 ≤ k → isConnectedToPrefix order edges k hk := by
  rw [order_cross_count_exact order edges hord hedges]
  have hle : crossCountNat order edges ≤ order.size - 1 := by
    unfold crossCountNat; have := crossCountFrom_le order edges 0; omega
  have hzero : Int64.ofInt (crossCountNat order edges : Int) = (0 : I64) ↔ crossCountNat order edges = 0 := by
    constructor
    · intro h
      have ht := congrArg Int64.toInt h
      rw [int64_toInt_ofInt_nat (by omega)] at ht
      have h0 : (0 : I64).toInt = 0 := by decide
      omega
    · intro h; rw [h]; rfl
  constructor
  · intro h
    have hc0 := hzero.mp (Result.ok.inj h)
    exact (crossCountFrom_eq_zero_iff order edges 0).mp hc0
  · intro hall
    congr 1
    exact hzero.mpr ((crossCountFrom_eq_zero_iff order edges 0).mpr hall)

private theorem hasEdgeToPrefix_append_mono (order : OdinSlice I64)
    (e1 e2 : OdinSlice (Vector I64 2)) (plen : Nat) (ti : I64)
    (h : hasEdgeToPrefix order e1 plen ti = true) :
    hasEdgeToPrefix order (e1 ++ e2) plen ti = true := by
  unfold hasEdgeToPrefix at h ⊢
  rw [Array.any_eq_true] at h ⊢
  obtain ⟨ei, hei, hit⟩ := h
  refine ⟨ei, by simp only [Array.size_append]; omega, ?_⟩
  rw [Array.getElem_append_left hei]
  exact hit

private theorem crossCountFrom_append_edges_le (order : OdinSlice I64)
    (e1 e2 : OdinSlice (Vector I64 2)) (idx : Nat) :
    crossCountFrom order (e1 ++ e2) idx ≤ crossCountFrom order e1 idx := by
  unfold crossCountFrom
  split
  · rename_i hlt
    have ih := crossCountFrom_append_edges_le order e1 e2 (idx + 1)
    cases h1 : hasEdgeToPrefix order e1 (idx + 1) (order[idx + 1]'hlt)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> omega
    · have h12 := hasEdgeToPrefix_append_mono order e1 e2 (idx + 1) (order[idx + 1]'hlt) h1
      simp only [h12, ↓reduceIte, Nat.zero_add]
      exact ih
  · exact Nat.le_refl 0
termination_by order.size - idx

/-- Monotonicity in edges: adding join edges never increases `order_cross_count`. -/
theorem order_cross_count_monotone_edges (order : OdinSlice I64)
    (e1 e2 : OdinSlice (Vector I64 2))
    (hord : (order.size : Int) ≤ i64MaxInt)
    (he12 : ((e1 ++ e2).size : Int) ≤ i64MaxInt) :
    ∃ c1 c12 : I64,
      order_cross_count order e1 = Result.ok c1 ∧
      order_cross_count order (e1 ++ e2) = Result.ok c12 ∧
      c12.toInt ≤ c1.toInt := by
  have he1 : (e1.size : Int) ≤ i64MaxInt := by simp only [Array.size_append] at he12; omega
  rw [order_cross_count_exact order e1 hord he1,
      order_cross_count_exact order (e1 ++ e2) hord he12]
  have hle1 : crossCountNat order e1 ≤ order.size - 1 := by
    unfold crossCountNat; have := crossCountFrom_le order e1 0; omega
  have hmono : crossCountNat order (e1 ++ e2) ≤ crossCountNat order e1 :=
    crossCountFrom_append_edges_le order e1 e2 0
  refine ⟨Int64.ofInt (crossCountNat order e1 : Int),
          Int64.ofInt (crossCountNat order (e1 ++ e2) : Int), rfl, rfl, ?_⟩
  rw [int64_toInt_ofInt_nat (by omega), int64_toInt_ofInt_nat (by omega)]
  exact Int.ofNat_le.mpr hmono

/-- Concrete witnesses confirming NO `len(order) > 64` shift UB, NO out-of-range/negative
    node ID UB, plus the self-loop duplicate-node edge case. -/
theorem order_cross_count_large_and_extreme_ids_safe :
    let order70 : OdinSlice I64 := Array.replicate 70 (0 : I64)
    let extremeOrder : OdinSlice I64 := #[Int64.ofInt i64MinInt, Int64.ofInt i64MaxInt]
    let extremeEdges : OdinSlice (Vector I64 2) := #[#v[Int64.ofInt i64MaxInt, Int64.ofInt i64MinInt]]
    let dupOrder : OdinSlice I64 := #[(0 : I64), (0 : I64)]
    let selfLoop : OdinSlice (Vector I64 2) := #[#v[(0 : I64), (0 : I64)]]
    order_cross_count order70 #[] = Result.ok (69 : I64) ∧
    order_cross_count extremeOrder extremeEdges = Result.ok (0 : I64) ∧
    order_cross_count dupOrder selfLoop = Result.ok (0 : I64) := by
  refine ⟨?_, ?_, ?_⟩
  · have hord : ((Array.replicate 70 (0 : I64)).size : Int) ≤ i64MaxInt := by
      unfold i64MaxInt; decide
    rw [order_cross_count_disconnected _ hord]
    decide
  · rw [order_cross_count_zero_iff_connected _ _ (by unfold i64MaxInt; decide) (by unfold i64MaxInt; decide)]
    intro k hk hge
    have hk1 : k = 1 := by simp at hk; omega
    subst hk1
    refine ⟨0, by decide, 0, by omega, ?_⟩
    unfold edgeConnects
    simp
  · rw [order_cross_count_zero_iff_connected _ _ (by unfold i64MaxInt; decide) (by unfold i64MaxInt; decide)]
    intro k hk hge
    have hk1 : k = 1 := by simp at hk; omega
    subst hk1
    refine ⟨0, by decide, 0, by omega, ?_⟩
    unfold edgeConnects
    simp

/-! ## 2. `order_before` (`scheduler.odin:274-277`) -/

private theorem odinMinI64_nat (m n : Nat) (hm : (m : Int) ≤ i64MaxInt) (hn : (n : Int) ≤ i64MaxInt) :
    odinMinI64 (Int64.ofInt (m : Int)) (Int64.ofInt (n : Int)) = Int64.ofInt ((min m n : Nat) : Int) := by
  unfold odinMinI64
  have hle_iff : (Int64.ofInt (m : Int) ≤ Int64.ofInt (n : Int)) ↔ m ≤ n := by
    rw [Int64.le_iff_toInt_le, int64_toInt_ofInt_nat hm, int64_toInt_ofInt_nat hn]; omega
  by_cases h : m ≤ n
  · have hle : Int64.ofInt (m : Int) ≤ Int64.ofInt (n : Int) := hle_iff.mpr h
    have hmin : min m n = m := Nat.min_eq_left h
    simp [hle, hmin]
  · have hnle : ¬ (Int64.ofInt (m : Int) ≤ Int64.ofInt (n : Int)) := fun hc => h (hle_iff.mp hc)
    have hmin : min m n = n := Nat.min_eq_right (by omega)
    simp [hnle, hmin]

private def lexDiffFrom (a b : OdinSlice I64) (i : Nat) : Option Bool :=
  if h : i < a.size ∧ i < b.size then
    if (a[i]'h.1) != (b[i]'h.2) then
      some (decide ((a[i]'h.1).toInt < (b[i]'h.2).toInt))
    else
      lexDiffFrom a b (i + 1)
  else none
termination_by min a.size b.size - i

private theorem lexDiffFrom_to_lexBeforeAux (a b : OdinSlice I64) (i : Nat) :
    (match lexDiffFrom a b i with
     | some r => r
     | none => decide (a.size < b.size)) = lexBeforeAux a b i := by
  unfold lexDiffFrom lexBeforeAux
  by_cases h : i < a.size ∧ i < b.size
  · simp only [h.1, h.2, and_self, ↓reduceDIte]
    cases ((a[i]'h.1) != (b[i]'h.2))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact lexDiffFrom_to_lexBeforeAux a b (i + 1)
    · rfl
  · simp only [h, ↓reduceDIte]
termination_by min a.size b.size - i

private theorem order_before_loop_aux (a b : OdinSlice I64) (i rem : Nat)
    (hsum : i + rem = min a.size b.size)
    (ha : (a.size : Int) ≤ i64MaxInt) :
    (rangeLoopNat (i : Int) rem ()
      (fun (idx : I64) (__bst_23 : Unit) => do
        if ((← sliceGet a idx) != (← sliceGet b idx)) then do
          return LoopStep.ret (decide ((← sliceGet a idx) < (← sliceGet b idx)))
        return LoopStep.cont ()) : Result (LoopOut Unit OdinBool)) =
      .ok (match lexDiffFrom a b i with | some r => LoopOut.ret r | none => LoopOut.done ()) := by
  induction rem generalizing i with
  | zero =>
    unfold rangeLoopNat lexDiffFrom
    have hnot : ¬ (i < a.size ∧ i < b.size) := by omega
    simp only [hnot, ↓reduceDIte]
  | succ rem ih =>
    conv => lhs; unfold rangeLoopNat
    have hlt : i < a.size ∧ i < b.size := by omega
    have hga := sliceGet_ok_nat a i hlt.1 (by omega)
    have hgb := sliceGet_ok_nat b i hlt.2 (by omega)
    have hbody :
        (do
          if ((← sliceGet a (Int64.ofInt (i : Int))) != (← sliceGet b (Int64.ofInt (i : Int)))) then do
            return LoopStep.ret (decide ((← sliceGet a (Int64.ofInt (i : Int))) < (← sliceGet b (Int64.ofInt (i : Int)))))
          return LoopStep.cont () : Result (LoopStep Unit OdinBool)) =
        .ok (if ((a[i]'hlt.1) != (b[i]'hlt.2)) then LoopStep.ret (decide ((a[i]'hlt.1).toInt < (b[i]'hlt.2).toInt)) else LoopStep.cont ()) := by
      rw [hga, hgb]
      simp only [result_bind_ok, decide_i64_lt_eq]
      cases ((a[i]'hlt.1) != (b[i]'hlt.2)) <;> rfl
    have hld : lexDiffFrom a b i =
        if (a[i]'hlt.1) != (b[i]'hlt.2) then some (decide ((a[i]'hlt.1).toInt < (b[i]'hlt.2).toInt))
        else lexDiffFrom a b (i + 1) := by
      conv => lhs; unfold lexDiffFrom
      simp [hlt]
    rw [hld]
    conv =>
      lhs
      arg 1
      rw [hbody]
    cases hne : ((a[i]'hlt.1) != (b[i]'hlt.2))
    · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
      have hstep : (i : Int) + 1 = ((i + 1 : Nat) : Int) := by omega
      rw [hstep]
      exact ih (i + 1) (by omega)
    · simp only [↓reduceIte, result_bind_ok]

/-- Universal exact lexicographical specification and UB-freedom of `scheduler.odin:order_before`. -/
theorem order_before_exact (a b : OdinSlice I64)
    (ha : (a.size : Int) ≤ i64MaxInt) (hb : (b.size : Int) ≤ i64MaxInt) :
    order_before a b = Result.ok (lexBeforeSpec a b) := by
  unfold order_before lexBeforeSpec
  rw [sliceLen_ok a ha, sliceLen_ok b hb]
  simp only [result_bind_ok, odinMinI64_nat a.size b.size ha hb, rangeLoop]
  have h0 : (0 : I64).toInt = 0 := by decide
  have hm : (Int64.ofInt ((min a.size b.size : Nat) : Int)).toInt = ((min a.size b.size : Nat) : Int) :=
    int64_toInt_ofInt_nat (by omega)
  rw [h0, hm]
  have hlen_lt : decide (Int64.ofInt (a.size : Int) < Int64.ofInt (b.size : Int)) = decide (a.size < b.size) := by
    rw [decide_i64_lt_eq, int64_toInt_ofInt_nat ha, int64_toInt_ofInt_nat hb]
    by_cases hlt : a.size < b.size <;> simp [hlt]
  by_cases hpos : (0 : Int) < ((min a.size b.size : Nat) : Int)
  · simp only [hpos, ↓reduceIte, Int.sub_zero, Int.toNat_natCast]
    have hloop := order_before_loop_aux a b 0 (min a.size b.size) (by omega) ha
    simp only [Int.ofNat_zero] at hloop
    rw [hloop]
    rw [← lexDiffFrom_to_lexBeforeAux a b 0]
    cases lexDiffFrom a b 0 with
    | some r => rfl
    | none =>
      simp only [result_bind_ok, result_pure_eq]
      exact congrArg Result.ok hlen_lt
  · have hm0 : min a.size b.size = 0 := by omega
    simp only [hpos, ↓reduceIte, result_bind_ok, result_pure_eq]
    unfold lexBeforeAux
    have hnot : ¬ (0 < a.size ∧ 0 < b.size) := by omega
    simp only [hnot, ↓reduceDIte]
    exact congrArg Result.ok hlen_lt

private theorem lexBeforeAux_irrefl (a : OdinSlice I64) (i : Nat) :
    lexBeforeAux a a i = false := by
  unfold lexBeforeAux
  split
  · rename_i h
    have hne : ((a[i]'h.1) != (a[i]'h.2)) = false := by simp
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact lexBeforeAux_irrefl a (i + 1)
  · simp
termination_by min a.size a.size - i

private theorem lexBeforeAux_asymm (a b : OdinSlice I64) (i : Nat)
    (h : lexBeforeAux a b i = true) : lexBeforeAux b a i = false := by
  unfold lexBeforeAux at h ⊢
  split at h
  · rename_i hlt
    have hlt' : i < b.size ∧ i < a.size := ⟨hlt.2, hlt.1⟩
    simp only [hlt']
    by_cases hne : ((a[i]'hlt.1) != (b[i]'hlt.2)) = true
    · simp only [hne, ↓reduceIte] at h
      have hlt_ab : (a[i]'hlt.1).toInt < (b[i]'hlt.2).toInt := of_decide_eq_true h
      have hne' : ((b[i]'hlt'.1) != (a[i]'hlt'.2)) = true := by
        rw [bne_iff_ne] at hne ⊢; exact Ne.symm hne
      simp only [hne', ↓reduceIte]
      exact decide_eq_false (by omega)
    · have hnef : ((a[i]'hlt.1) != (b[i]'hlt.2)) = false := Bool.eq_false_iff.mpr hne
      have hnef' : ((b[i]'hlt'.1) != (a[i]'hlt'.2)) = false := by
        rw [bne_eq_false_iff_eq] at hnef ⊢; exact hnef.symm
      simp only [hnef, Bool.false_eq_true, ↓reduceIte] at h
      simp only [hnef', Bool.false_eq_true, ↓reduceIte]
      exact lexBeforeAux_asymm a b (i + 1) h
  · rename_i hnot
    have hnot' : ¬ (i < b.size ∧ i < a.size) := fun hc => hnot ⟨hc.2, hc.1⟩
    simp only [hnot', ↓reduceDIte, decide_eq_false_iff_not]
    simp only [decide_eq_true_eq] at h
    omega
termination_by min a.size b.size - i

private theorem lexBeforeAux_trans (a b c : OdinSlice I64) (i : Nat)
    (hab : lexBeforeAux a b i = true) (hbc : lexBeforeAux b c i = true) :
    lexBeforeAux a c i = true := by
  unfold lexBeforeAux at hab hbc ⊢
  by_cases hlt_ab : i < a.size ∧ i < b.size
  · simp only [hlt_ab] at hab
    by_cases hlt_bc : i < b.size ∧ i < c.size
    · simp only [hlt_bc] at hbc
      have hlt_ac : i < a.size ∧ i < c.size := ⟨hlt_ab.1, hlt_bc.2⟩
      simp only [hlt_ac]
      by_cases hne1 : ((a[i]'hlt_ab.1) != (b[i]'hlt_ab.2)) = true
      · simp only [hne1, ↓reduceIte] at hab
        have h1 : (a[i]'hlt_ab.1).toInt < (b[i]'hlt_ab.2).toInt := of_decide_eq_true hab
        by_cases hne2 : ((b[i]'hlt_bc.1) != (c[i]'hlt_bc.2)) = true
        · simp only [hne2, ↓reduceIte] at hbc
          have h2 : (b[i]'hlt_bc.1).toInt < (c[i]'hlt_bc.2).toInt := of_decide_eq_true hbc
          have hne3 : ((a[i]'hlt_ac.1) != (c[i]'hlt_ac.2)) = true := by
            rw [bne_iff_ne]; intro heq; have := congrArg Int64.toInt heq; omega
          simp only [hne3, ↓reduceIte]
          exact decide_eq_true (by omega)
        · have heq2 : b[i]'hlt_bc.1 = c[i]'hlt_bc.2 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne2)
          have hne3 : ((a[i]'hlt_ac.1) != (c[i]'hlt_ac.2)) = true := by
            rw [← heq2]; exact hne1
          simp only [hne3, ↓reduceIte]
          exact decide_eq_true (by rw [← heq2]; exact h1)
      · have heq1 : a[i]'hlt_ab.1 = b[i]'hlt_ab.2 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne1)
        simp only [Bool.eq_false_iff.mpr hne1, Bool.false_eq_true, ↓reduceIte] at hab
        by_cases hne2 : ((b[i]'hlt_bc.1) != (c[i]'hlt_bc.2)) = true
        · simp only [hne2, ↓reduceIte] at hbc
          have h2 : (b[i]'hlt_bc.1).toInt < (c[i]'hlt_bc.2).toInt := of_decide_eq_true hbc
          have hne3 : ((a[i]'hlt_ac.1) != (c[i]'hlt_ac.2)) = true := by
            rw [heq1]; exact hne2
          simp only [hne3, ↓reduceIte]
          exact decide_eq_true (by rw [heq1]; exact h2)
        · have heq2 : b[i]'hlt_bc.1 = c[i]'hlt_bc.2 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne2)
          simp only [Bool.eq_false_iff.mpr hne2, Bool.false_eq_true, ↓reduceIte] at hbc
          have hne3 : ((a[i]'hlt_ac.1) != (c[i]'hlt_ac.2)) = false := by
            rw [bne_eq_false_iff_eq]; exact heq1.trans heq2
          simp only [hne3, Bool.false_eq_true, ↓reduceIte]
          exact lexBeforeAux_trans a b c (i + 1) hab hbc
    · simp only [hlt_bc, ↓reduceDIte, decide_eq_true_eq] at hbc
      omega
  · simp only [hlt_ab, ↓reduceDIte, decide_eq_true_eq] at hab
    by_cases hlt_bc : i < b.size ∧ i < c.size
    · have hnot_ac : ¬ (i < a.size ∧ i < c.size) := by omega
      simp only [hnot_ac, ↓reduceDIte, decide_eq_true_eq]; omega
    · simp only [hlt_bc, ↓reduceDIte, decide_eq_true_eq] at hbc
      have hnot_ac : ¬ (i < a.size ∧ i < c.size) := by omega
      simp only [hnot_ac, ↓reduceDIte, decide_eq_true_eq]; omega
termination_by min a.size b.size - i

private theorem lexBeforeAux_total (a b : OdinSlice I64) (i : Nat)
    (hpref : ∀ j (hj1 : j < a.size) (hj2 : j < b.size), j < i → a[j]'hj1 = b[j]'hj2) :
    a = b ∨ lexBeforeAux a b i = true ∨ lexBeforeAux b a i = true := by
  by_cases hlt : i < a.size ∧ i < b.size
  · by_cases heq : a[i]'hlt.1 = b[i]'hlt.2
    · have hpref' : ∀ j (hj1 : j < a.size) (hj2 : j < b.size), j < i + 1 → a[j]'hj1 = b[j]'hj2 := by
        intro j hj1 hj2 hjlt
        by_cases hji : j = i
        · subst hji; exact heq
        · exact hpref j hj1 hj2 (by omega)
      have hrec := lexBeforeAux_total a b (i + 1) hpref'
      have hne1 : ((a[i]'hlt.1) != (b[i]'hlt.2)) = false := bne_eq_false_iff_eq.mpr heq
      have hne2 : ((b[i]'hlt.2) != (a[i]'hlt.1)) = false := bne_eq_false_iff_eq.mpr heq.symm
      rcases hrec with hab | h1 | h2
      · exact Or.inl hab
      · right; left
        unfold lexBeforeAux; simp only [hlt, hne1, Bool.false_eq_true, ↓reduceIte]; exact h1
      · right; right
        have hlt' : i < b.size ∧ i < a.size := ⟨hlt.2, hlt.1⟩
        unfold lexBeforeAux; simp only [hlt', hne2, Bool.false_eq_true, ↓reduceIte]; exact h2
    · have hne_int : (a[i]'hlt.1).toInt ≠ (b[i]'hlt.2).toInt := fun h => heq (Int64.toInt_inj.mp h)
      by_cases hlt_val : (a[i]'hlt.1).toInt < (b[i]'hlt.2).toInt
      · right; left
        have hne1 : ((a[i]'hlt.1) != (b[i]'hlt.2)) = true := bne_iff_ne.mpr heq
        unfold lexBeforeAux; simp [hlt, hne1, hlt_val]
      · right; right
        have hlt' : i < b.size ∧ i < a.size := ⟨hlt.2, hlt.1⟩
        have hne2 : ((b[i]'hlt.2) != (a[i]'hlt.1)) = true := bne_iff_ne.mpr (Ne.symm heq)
        unfold lexBeforeAux
        simp only [hlt', hne2, ↓reduceIte]
        exact decide_eq_true (by omega)
  · by_cases hsz : a.size = b.size
    · left
      apply Array.ext
      · exact hsz
      · intro j hj1 hj2
        exact hpref j hj1 hj2 (by omega)
    · by_cases hlt_sz : a.size < b.size
      · right; left
        unfold lexBeforeAux; simp [hlt, hlt_sz]
      · right; right
        have hnot' : ¬ (i < b.size ∧ i < a.size) := fun hc => hlt ⟨hc.2, hc.1⟩
        unfold lexBeforeAux; simp only [hnot', ↓reduceDIte, decide_eq_true_eq]; omega
termination_by min a.size b.size - i

/-- `scheduler.odin:order_before` is a strict total order on join-order slices
    (irreflexive, asymmetric, transitive, trichotomous), validating `slice.sort_by` at `scheduler.odin:166`. -/
theorem order_before_strict_total_order (a b c : OdinSlice I64)
    (ha : (a.size : Int) ≤ i64MaxInt) (hb : (b.size : Int) ≤ i64MaxInt)
    (hc : (c.size : Int) ≤ i64MaxInt) :
    order_before a a = Result.ok false ∧
    (order_before a b = Result.ok true → order_before b a = Result.ok false) ∧
    (order_before a b = Result.ok true → order_before b c = Result.ok true → order_before a c = Result.ok true) ∧
    (a = b ∨ order_before a b = Result.ok true ∨ order_before b a = Result.ok true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [order_before_exact a a ha ha]; exact congrArg Result.ok (lexBeforeAux_irrefl a 0)
  · intro hab
    rw [order_before_exact a b ha hb] at hab
    rw [order_before_exact b a hb ha]
    exact congrArg Result.ok (lexBeforeAux_asymm a b 0 (Result.ok.inj hab))
  · intro hab hbc
    rw [order_before_exact a b ha hb] at hab
    rw [order_before_exact b c hb hc] at hbc
    rw [order_before_exact a c ha hc]
    exact congrArg Result.ok (lexBeforeAux_trans a b c 0 (Result.ok.inj hab) (Result.ok.inj hbc))
  · rw [order_before_exact a b ha hb, order_before_exact b a hb ha]
    rcases lexBeforeAux_total a b 0 (fun _ _ _ h => by omega) with heq | h1 | h2
    · exact Or.inl heq
    · exact Or.inr (Or.inl (congrArg Result.ok h1))
    · exact Or.inr (Or.inr (congrArg Result.ok h2))

end TinyQueryVerified.Stage21SchedulerProof
