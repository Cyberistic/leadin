import TinyQueryVerified.Stage7.TopNCaptured
import TinyQueryVerified.Stage7.TopNSpec
import LeadinTheory

namespace TinyQueryVerified.Stage7.TopNProof

open LeadinTrusted
open TinyQueryVerified.Stage7.TopNCaptured

private theorem sliceGet_of_lt {α : Type} {s : OdinSlice α} {i : I64} (h0 : 0 ≤ i.toInt)
    (hlt : i.toInt.toNat < s.size) :
    sliceGet s i = .ok s[i.toInt.toNat] := by
  unfold sliceGet
  have hnn : ¬(i.toInt < 0) := Int.not_lt.mpr h0
  simp only [hnn, ↓reduceDIte, hlt]

private theorem sliceSet_of_lt {α : Type} {s : OdinSlice α} {i : I64} (v : α) (h0 : 0 ≤ i.toInt)
    (hlt : i.toInt.toNat < s.size) :
    sliceSet s i v = .ok (s.set i.toInt.toNat v hlt) := by
  unfold sliceSet
  have hnn : ¬(i.toInt < 0) := Int.not_lt.mpr h0
  simp only [hnn, ↓reduceIte, hlt, ↓reduceDIte]

private theorem i64_add_toInt {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hmod : (Int64.ofInt (a.toInt + b.toInt)).toInt = a.toInt + b.toInt :=
    int64_toInt_ofInt_of_range hlo hhi
  have hadd : a + b = Int64.ofInt (a.toInt + b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_add]
    rw [Int64.toInt_ofInt]
  rw [hadd]
  exact hmod

private theorem i64_sub_toInt {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt - b.toInt)
    (hhi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  have hmod : (Int64.ofInt (a.toInt - b.toInt)).toInt = a.toInt - b.toInt :=
    int64_toInt_ofInt_of_range hlo hhi
  have hsub : a - b = Int64.ofInt (a.toInt - b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_sub]
    rw [Int64.toInt_ofInt]
  rw [hsub]
  exact hmod

private theorem i64_mul_toInt {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt * b.toInt)
    (hhi : a.toInt * b.toInt < 2 ^ 63) :
    (a * b).toInt = a.toInt * b.toInt := by
  have hmod : (Int64.ofInt (a.toInt * b.toInt)).toInt = a.toInt * b.toInt :=
    int64_toInt_ofInt_of_range hlo hhi
  have hmul : a * b = Int64.ofInt (a.toInt * b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_mul]
    rw [Int64.toInt_ofInt]
  rw [hmul]
  exact hmod

private theorem shr_one_toInt (x : I64) : (x >>> (1:I64)).toInt = x.toInt / 2 := by
  have h1 : (x >>> (1:I64)).toBitVec = x.toBitVec.sshiftRight' (((1:I64).toBitVec).smod 64) :=
    Int64.toBitVec_shiftRight x 1
  have h2 : (x >>> (1:I64)).toInt = (x >>> (1:I64)).toBitVec.toInt := rfl
  rw [h2, h1, BitVec.toInt_sshiftRight']
  simp [Int.shiftRight_eq_div_pow]

private theorem i64Shr_one (x : I64) : i64Shr x 1 = .ok (x >>> (1:I64)) := by
  unfold i64Shr
  simp

private theorem better_ok (a b : Fast_Hit_i64) : ∃ v, fast_hit_better a b = .ok v := by
  unfold fast_hit_better
  split
  · split <;> exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

private theorem better_true_iff (a b : Fast_Hit_i64) :
    fast_hit_better a b = .ok true ↔
      a.val.toInt < b.val.toInt ∨
      (a.val.toInt = b.val.toInt ∧ a.morsel.toInt < b.morsel.toInt) ∨
      (a.val.toInt = b.val.toInt ∧ a.morsel.toInt = b.morsel.toInt ∧ a.row.toInt < b.row.toInt) := by
  unfold fast_hit_better
  by_cases hv : a.val = b.val
  · by_cases hm : a.morsel = b.morsel
    · have h1 : (a.val != b.val) = false := by simp [hv]
      have h2 : (a.morsel != b.morsel) = false := by simp [hm]
      have hvi : a.val.toInt = b.val.toInt := by rw [hv]
      have hmi : a.morsel.toInt = b.morsel.toInt := by rw [hm]
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Int32.lt_iff_toInt_lt,
        LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj, decide_eq_true_eq, Bool.false_eq_true]
      constructor
      · intro h; exact Or.inr (Or.inr ⟨hvi, hmi, h⟩)
      · intro h
        rcases h with h | ⟨_, h⟩ | ⟨_, _, h⟩
        · omega
        · omega
        · exact h
    · have h1 : (a.val != b.val) = false := by simp [hv]
      have h2 : (a.morsel != b.morsel) = true := by simp [hm]
      have hvi : a.val.toInt = b.val.toInt := by rw [hv]
      have hmi : a.morsel.toInt ≠ b.morsel.toInt := fun h => hm (Int32.toInt_inj.mp h)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Int32.lt_iff_toInt_lt,
        LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj, decide_eq_true_eq, Bool.false_eq_true]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨hvi, h⟩)
      · intro h
        rcases h with h | ⟨_, h⟩ | ⟨_, _, h⟩
        · omega
        · exact h
        · omega
  · have h1 : (a.val != b.val) = true := by simp [hv]
    have hvi : a.val.toInt ≠ b.val.toInt := fun h => hv (Int64.toInt_inj.mp h)
    simp only [h1, ↓reduceIte, Int64.lt_iff_toInt_lt,
      LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj, decide_eq_true_eq, Bool.false_eq_true]
    constructor
    · intro h
      exact Or.inl h
    · intro h
      rcases h with h | ⟨h, _⟩ | ⟨h, _, _⟩
      · exact h
      · exact absurd h hvi
      · exact absurd h hvi

theorem fast_hit_better_irrefl :
    ∀ a : Fast_Hit_i64, fast_hit_better a a = .ok false := by
  intro a
  unfold fast_hit_better
  simp

theorem fast_hit_better_asymm :
    ∀ a b : Fast_Hit_i64, fast_hit_better a b = .ok true →
      fast_hit_better b a = .ok false := by
  intro a b h
  obtain ⟨v, hv⟩ := better_ok b a
  have hlex := (better_true_iff a b).mp h
  have hnot : ¬ (b.val.toInt < a.val.toInt ∨
      (b.val.toInt = a.val.toInt ∧ b.morsel.toInt < a.morsel.toInt) ∨
      (b.val.toInt = a.val.toInt ∧ b.morsel.toInt = a.morsel.toInt ∧
        b.row.toInt < a.row.toInt)) := by
    rcases hlex with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> omega
  have hvf : v = false := by
    cases v with
    | false => rfl
    | true => exact absurd ((better_true_iff b a).mp hv) hnot
  rw [hv, hvf]

theorem fast_hit_better_trans :
    ∀ a b c : Fast_Hit_i64, fast_hit_better a b = .ok true →
      fast_hit_better b c = .ok true → fast_hit_better a c = .ok true := by
  intro a b c h1 h2
  have hl1 := (better_true_iff a b).mp h1
  have hl2 := (better_true_iff b c).mp h2
  apply (better_true_iff a c).mpr
  rcases hl1 with h | ⟨h, h'⟩ | ⟨h, h', h''⟩ <;>
    rcases hl2 with g | ⟨g, g'⟩ | ⟨g, g', g''⟩ <;>
    omega

private theorem sift_up_loop_aux : ∀ (fuel : Nat) (sz : Nat) (h : OdinSlice Fast_Hit_i64) (i : I64),
    h.size = sz → (sz : Int) ≤ i64MaxInt → 0 ≤ i.toInt → i.toInt < (sz : Int) →
    i.toInt.toNat + 1 ≤ fuel →
    ∃ out, whileLoop fuel
      (fun (__cst_19 : ((OdinSlice Fast_Hit_i64) × I64)) => do
        let (__cst_19_h, __cst_19_i) := __cst_19
        let h : (OdinSlice Fast_Hit_i64) := __cst_19_h
        let i : I64 := __cst_19_i
        pure ((i > (0 : I64))))
      (fun (__bst_20 : ((OdinSlice Fast_Hit_i64) × I64)) => do
        let (__bst_20_h, __bst_20_i) := __bst_20
        let mut h : (OdinSlice Fast_Hit_i64) := __bst_20_h
        let mut i : I64 := __bst_20_i
        let __init_21 : I64 := (← i64Shr (((i - (1 : I64)))) ((1 : I64)))
        let mut p : I64 := __init_21
        if (!((← fast_hit_better ((← sliceGet (h) (p))) ((← sliceGet (h) (i)))))) then do
          return LoopStep.ret (h)
        let __asgn_22 : Fast_Hit_i64 := (← sliceGet (h) (i))
        let __asgn_23 : Fast_Hit_i64 := (← sliceGet (h) (p))
        let __idx_24 : I64 := p
        let __set_25 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_24) (__asgn_22))
        h := __set_25
        let __idx_26 : I64 := i
        let __set_27 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_26) (__asgn_23))
        h := __set_27
        let __asgn_28 : I64 := p
        i := __asgn_28
        return LoopStep.cont (h, i)) (h, i) = .ok out ∧
      (∀ hh, out = .ret hh → hh.size = sz) ∧
      (∀ hh ii, out = .done (hh, ii) → hh.size = sz) := by
  intro fuel
  induction fuel with
  | zero =>
    intro sz h i _ _ _ _ hf
    omega
  | succ fuel ih =>
    intro sz h i hsize hmax hi0 hilt hfuel
    by_cases hpos : 0 < i.toInt
    · have hcond : (0 : I64) < i := by
        rw [Int64.lt_iff_toInt_lt]; simpa using hpos
      have hsub : (i - (1:I64)).toInt = i.toInt - 1 := by
        have hh := i64_sub_toInt (a := i) (b := (1:I64))
          (by unfold i64MaxInt at hmax; simp at *; omega) (by unfold i64MaxInt at hmax; simp at *; omega)
        simpa using hh
      generalize hpdef : ((i - (1:I64)) >>> (1:I64)) = p
      have hpInt : p.toInt = (i.toInt - 1) / 2 := by rw [← hpdef, shr_one_toInt, hsub]
      have hp0 : 0 ≤ p.toInt := by rw [hpInt]; omega
      have hplt : p.toInt < i.toInt := by rw [hpInt]; omega
      have hpltSize : p.toInt < (sz : Int) := by omega
      have hpNatlt : p.toInt.toNat < i.toInt.toNat := by omega
      have hshr : i64Shr (i - (1:I64)) 1 = .ok p := by rw [← hpdef]; exact i64Shr_one _
      have hgetp : sliceGet h p = .ok h[p.toInt.toNat] := sliceGet_of_lt hp0 (by omega)
      have hgeti : sliceGet h i = .ok h[i.toInt.toNat] := sliceGet_of_lt hi0 (by omega)
      obtain ⟨bv, hbv⟩ := better_ok h[p.toInt.toNat] h[i.toInt.toNat]
      cases bv with
      | false =>
        have hbody : (fun (__bst_20 : ((OdinSlice Fast_Hit_i64) × I64)) => do
            let (__bst_20_h, __bst_20_i) := __bst_20
            let mut h : (OdinSlice Fast_Hit_i64) := __bst_20_h
            let mut i : I64 := __bst_20_i
            let __init_21 : I64 := (← i64Shr (((i - (1 : I64)))) ((1 : I64)))
            let mut p : I64 := __init_21
            if (!((← fast_hit_better ((← sliceGet (h) (p))) ((← sliceGet (h) (i)))))) then do
              return LoopStep.ret (h)
            let __asgn_22 : Fast_Hit_i64 := (← sliceGet (h) (i))
            let __asgn_23 : Fast_Hit_i64 := (← sliceGet (h) (p))
            let __idx_24 : I64 := p
            let __set_25 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_24) (__asgn_22))
            h := __set_25
            let __idx_26 : I64 := i
            let __set_27 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_26) (__asgn_23))
            h := __set_27
            let __asgn_28 : I64 := p
            i := __asgn_28
            return LoopStep.cont (h, i)) (h, i) = .ok (LoopStep.ret h) := by
          simp only [hshr, hgetp, hgeti, hbv, LeadinTheory.result_bind_ok,
            LeadinTheory.result_pure_eq]
          simp
        refine ⟨.ret h, ?_, fun hh hhEq => by cases hhEq; exact hsize, fun hh ii hhEq => by cases hhEq⟩
        unfold whileLoop
        simp only [hcond, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, (show decide True = true from rfl), hshr, hgetp, hgeti, hbv,
          LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      | true =>
        have hset1 : sliceSet h p h[i.toInt.toNat] =
            .ok (h.set p.toInt.toNat h[i.toInt.toNat] (by omega)) :=
          sliceSet_of_lt _ hp0 (by omega)
        have hset2 : sliceSet (h.set p.toInt.toNat h[i.toInt.toNat] (by omega)) i h[p.toInt.toNat] =
            .ok ((h.set p.toInt.toNat h[i.toInt.toNat] (by omega)).set i.toInt.toNat h[p.toInt.toNat]
              (by rw [Array.size_set]; omega)) :=
          sliceSet_of_lt _ hi0 (by rw [Array.size_set]; omega)
        have hbody : (fun (__bst_20 : ((OdinSlice Fast_Hit_i64) × I64)) => do
            let (__bst_20_h, __bst_20_i) := __bst_20
            let mut h : (OdinSlice Fast_Hit_i64) := __bst_20_h
            let mut i : I64 := __bst_20_i
            let __init_21 : I64 := (← i64Shr (((i - (1 : I64)))) ((1 : I64)))
            let mut p : I64 := __init_21
            if (!((← fast_hit_better ((← sliceGet (h) (p))) ((← sliceGet (h) (i)))))) then do
              return LoopStep.ret (h)
            let __asgn_22 : Fast_Hit_i64 := (← sliceGet (h) (i))
            let __asgn_23 : Fast_Hit_i64 := (← sliceGet (h) (p))
            let __idx_24 : I64 := p
            let __set_25 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_24) (__asgn_22))
            h := __set_25
            let __idx_26 : I64 := i
            let __set_27 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_26) (__asgn_23))
            h := __set_27
            let __asgn_28 : I64 := p
            i := __asgn_28
            return LoopStep.cont (h, i)) (h, i) =
            .ok (LoopStep.cont
              ((h.set p.toInt.toNat h[i.toInt.toNat] (by omega)).set i.toInt.toNat h[p.toInt.toNat]
                (by rw [Array.size_set]; omega), p)) := by
          simp only [hshr, hgetp, hgeti, hbv, hset1, hset2,
            LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
          simp
        obtain ⟨out', houtEq, houtRet, houtDone⟩ := ih sz
          ((h.set p.toInt.toNat h[i.toInt.toNat] (by omega)).set i.toInt.toNat h[p.toInt.toNat]
            (by rw [Array.size_set]; omega)) p
          (by rw [Array.size_set, Array.size_set]; exact hsize) hmax hp0 hpltSize (by omega)
        refine ⟨out', ?_, houtRet, houtDone⟩
        unfold whileLoop
        simp only [hcond, ↓reduceIte, Bool.not_true, Bool.false_eq_true, (show decide True = true from rfl), hshr, hgetp, hgeti, hbv, hset1, hset2,
          LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
        exact houtEq
    · have hnotcond : ¬ ((0 : I64) < i) := by
        rw [Int64.lt_iff_toInt_lt]; simpa using hpos
      refine ⟨.done (h, i), ?_, ?_, ?_⟩
      · unfold whileLoop
        simp [hnotcond]
      · intro hh hhEq
        cases hhEq
      · intro hh ii hhEq
        cases hhEq
        exact hsize

theorem fast_sift_up_no_ub_and_preserves_size : ∀ (fuel : Nat) (h : OdinSlice Fast_Hit_i64) (i_in : I64),
    (h.size : Int) ≤ i64MaxInt → 0 ≤ i_in.toInt → i_in.toInt < (h.size : Int) →
    i_in.toInt.toNat + 1 ≤ fuel →
    ∃ h', fast_sift_up fuel h i_in = .ok h' ∧ h'.size = h.size := by
  intro fuel h i hmax hi0 hilt hf
  obtain ⟨out, hout, hret, hdone⟩ := sift_up_loop_aux fuel h.size h i rfl hmax hi0 hilt hf
  have hmain : fast_sift_up fuel h i =
      (do
        match ← whileLoop fuel
          (fun (__cst_19 : ((OdinSlice Fast_Hit_i64) × I64)) => do
            let (__cst_19_h, __cst_19_i) := __cst_19
            let h : (OdinSlice Fast_Hit_i64) := __cst_19_h
            let i : I64 := __cst_19_i
            pure ((i > (0 : I64))))
          (fun (__bst_20 : ((OdinSlice Fast_Hit_i64) × I64)) => do
            let (__bst_20_h, __bst_20_i) := __bst_20
            let mut h : (OdinSlice Fast_Hit_i64) := __bst_20_h
            let mut i : I64 := __bst_20_i
            let __init_21 : I64 := (← i64Shr (((i - (1 : I64)))) ((1 : I64)))
            let mut p : I64 := __init_21
            if (!((← fast_hit_better ((← sliceGet (h) (p))) ((← sliceGet (h) (i)))))) then do
              return LoopStep.ret (h)
            let __asgn_22 : Fast_Hit_i64 := (← sliceGet (h) (i))
            let __asgn_23 : Fast_Hit_i64 := (← sliceGet (h) (p))
            let __idx_24 : I64 := p
            let __set_25 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_24) (__asgn_22))
            h := __set_25
            let __idx_26 : I64 := i
            let __set_27 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_26) (__asgn_23))
            h := __set_27
            let __asgn_28 : I64 := p
            i := __asgn_28
            return LoopStep.cont (h, i)) (h, i) with
        | .ret __lret_29 => return __lret_29
        | .done __ldone_30 => do
          let (__ldone_30_h, __ldone_30_i) := __ldone_30
          return __ldone_30_h) := rfl
  cases out with
  | ret hh =>
    refine ⟨hh, ?_, hret hh rfl⟩
    rw [hmain, hout]
    simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  | done st =>
    obtain ⟨hh, ii⟩ := st
    refine ⟨hh, ?_, hdone hh ii rfl⟩
    rw [hmain, hout]
    simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]

private theorem sift_down_loop_aux : ∀ (fuel : Nat) (sz : Nat) (h : OdinSlice Fast_Hit_i64) (i n : I64),
    h.size = sz → n.toInt = (sz : Int) → (2 * (sz : Int) + 1) ≤ i64MaxInt →
    0 ≤ i.toInt → i.toInt ≤ n.toInt → (n.toInt - i.toInt).toNat + 1 ≤ fuel →
    ∃ out, whileLoop fuel
      (fun (__cst_3 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
        let (__cst_3_h, __cst_3_i, __cst_3_n) := __cst_3
        let h : (OdinSlice Fast_Hit_i64) := __cst_3_h
        let i : I64 := __cst_3_i
        let n : I64 := __cst_3_n
        pure (true))
      (fun (__bst_4 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
        let (__bst_4_h, __bst_4_i, __bst_4_n) := __bst_4
        let mut h : (OdinSlice Fast_Hit_i64) := __bst_4_h
        let mut i : I64 := __bst_4_i
        let mut n : I64 := __bst_4_n
        let __init_5 : I64 := i
        let __init_6 : I64 := (((2 : I64) * i) + (1 : I64))
        let mut worst : I64 := __init_5
        let mut l : I64 := __init_6
        if (l >= n) then do
          return LoopStep.ret (h)
        if (← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) (l)))) then do
          let __asgn_7 : I64 := l
          worst := __asgn_7
        if (← (if ((l + (1 : I64)) < n) then (do pure ((← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) ((l + (1 : I64)))))))) else pure false)) then do
          let __asgn_8 : I64 := (l + (1 : I64))
          worst := __asgn_8
        if (worst == i) then do
          return LoopStep.ret (h)
        let __asgn_9 : Fast_Hit_i64 := (← sliceGet (h) (worst))
        let __asgn_10 : Fast_Hit_i64 := (← sliceGet (h) (i))
        let __idx_11 : I64 := i
        let __set_12 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_11) (__asgn_9))
        h := __set_12
        let __idx_13 : I64 := worst
        let __set_14 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_13) (__asgn_10))
        h := __set_14
        let __asgn_15 : I64 := worst
        i := __asgn_15
        return LoopStep.cont (h, i, n)) (h, i, n) = .ok out ∧
      (∀ hh, out = .ret hh → hh.size = sz) ∧
      (∀ hh ii nn, out = .done (hh, ii, nn) → hh.size = sz) := by
  intro fuel
  induction fuel with
  | zero =>
    intro sz h i n _ _ _ _ _ hf
    omega
  | succ fuel ih =>
    intro sz h i n hsize hnInt hmax hi0 hile hfuel
    generalize hldef : (((2 : I64) * i) + (1 : I64)) = l
    have hlInt : l.toInt = 2 * i.toInt + 1 := by
      rw [← hldef]
      have hmul : ((2 : I64) * i).toInt = 2 * i.toInt := by
        have hh := i64_mul_toInt (a := (2 : I64)) (b := i)
          (by show -(2 ^ 63 : Int) ≤ 2 * i.toInt; omega) (by unfold i64MaxInt at hmax; show 2 * i.toInt < 2 ^ 63; omega)
        simpa using hh
      have hadd : (((2 : I64) * i) + (1 : I64)).toInt = ((2 : I64) * i).toInt + 1 := by
        have hh := i64_add_toInt (a := ((2 : I64) * i)) (b := (1 : I64))
          (by rw [hmul]; show -(2 ^ 63 : Int) ≤ 2 * i.toInt + 1; omega) (by rw [hmul]; unfold i64MaxInt at hmax; show 2 * i.toInt + 1 < 2 ^ 63; omega)
        simpa using hh
      rw [hadd, hmul]
    by_cases hge : n.toInt ≤ l.toInt
    · have hgeI64 : l ≥ n := by
        rw [ge_iff_le, Int64.le_iff_toInt_le]
        exact hge
      have hbody : (fun (__bst_4 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
          let (__bst_4_h, __bst_4_i, __bst_4_n) := __bst_4
          let mut h : (OdinSlice Fast_Hit_i64) := __bst_4_h
          let mut i : I64 := __bst_4_i
          let mut n : I64 := __bst_4_n
          let __init_5 : I64 := i
          let __init_6 : I64 := (((2 : I64) * i) + (1 : I64))
          let mut worst : I64 := __init_5
          let mut l : I64 := __init_6
          if (l >= n) then do
            return LoopStep.ret (h)
          if (← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) (l)))) then do
            let __asgn_7 : I64 := l
            worst := __asgn_7
          if (← (if ((l + (1 : I64)) < n) then (do pure ((← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) ((l + (1 : I64)))))))) else pure false)) then do
            let __asgn_8 : I64 := (l + (1 : I64))
            worst := __asgn_8
          if (worst == i) then do
            return LoopStep.ret (h)
          let __asgn_9 : Fast_Hit_i64 := (← sliceGet (h) (worst))
          let __asgn_10 : Fast_Hit_i64 := (← sliceGet (h) (i))
          let __idx_11 : I64 := i
          let __set_12 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_11) (__asgn_9))
          h := __set_12
          let __idx_13 : I64 := worst
          let __set_14 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_13) (__asgn_10))
          h := __set_14
          let __asgn_15 : I64 := worst
          i := __asgn_15
          return LoopStep.cont (h, i, n)) (h, i, n) = .ok (LoopStep.ret h) := by
        simp only [hldef, hgeI64, ↓reduceIte, LeadinTheory.result_pure_eq]
      refine ⟨.ret h, ?_, ?_, ?_⟩
      · unfold whileLoop
        simp only [hgeI64, hldef, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      · intro hh hhEq
        cases hhEq
        exact hsize
      · intro hh ii nn hhEq
        cases hhEq
    · have hlt : l.toInt < n.toInt := by omega
      have hiSize : i.toInt < (sz : Int) := by omega
      have hlSize : l.toInt < (sz : Int) := by omega
      have hnotge : ¬ (l ≥ n) := by
        rw [ge_iff_le, Int64.le_iff_toInt_le]
        omega
      have hl1Int : (l + (1 : I64)).toInt = l.toInt + 1 := by
        have hh := i64_add_toInt (a := l) (b := (1 : I64))
          (by show -(2 ^ 63 : Int) ≤ l.toInt + 1; omega) (by unfold i64MaxInt at hmax; show l.toInt + 1 < 2 ^ 63; omega)
        simpa using hh
      have hlne : l ≠ i := by
        intro he
        have h2 := congrArg Int64.toInt he
        omega
      have hbeql : (l == i) = false := by simp [hlne]
      have hgeti : sliceGet h i = .ok h[i.toInt.toNat] := sliceGet_of_lt hi0 (by omega)
      have hgetl : sliceGet h l = .ok h[l.toInt.toNat] := sliceGet_of_lt (by omega) (by omega)
      obtain ⟨bv1, hbv1⟩ := better_ok h[i.toInt.toNat] h[l.toInt.toNat]
      cases bv1 with
      | false =>
        by_cases hlt1 : (l + (1 : I64)).toInt < n.toInt
        · have hlt1I64 : (l + (1 : I64)) < n := by
            rw [Int64.lt_iff_toInt_lt]
            exact hlt1
          have hl1Size : (l + (1 : I64)).toInt < (sz : Int) := by omega
          have hgetl1 : sliceGet h (l + (1 : I64)) = .ok h[(l + (1 : I64)).toInt.toNat] :=
            sliceGet_of_lt (by omega) (by omega)
          have hl1ne : (l + (1 : I64)) ≠ i := by
            intro he
            have h2 := congrArg Int64.toInt he
            rw [hl1Int] at h2
            omega
          have hbeql1 : ((l + (1 : I64)) == i) = false := by simp [hl1ne]
          obtain ⟨bv2, hbv2⟩ := better_ok h[i.toInt.toNat] h[(l + (1 : I64)).toInt.toNat]
          cases bv2 with
          | false =>
            have hbody : (fun (__bst_4 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
            let (__bst_4_h, __bst_4_i, __bst_4_n) := __bst_4
            let mut h : (OdinSlice Fast_Hit_i64) := __bst_4_h
            let mut i : I64 := __bst_4_i
            let mut n : I64 := __bst_4_n
            let __init_5 : I64 := i
            let __init_6 : I64 := (((2 : I64) * i) + (1 : I64))
            let mut worst : I64 := __init_5
            let mut l : I64 := __init_6
            if (l >= n) then do
              return LoopStep.ret (h)
            if (← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) (l)))) then do
              let __asgn_7 : I64 := l
              worst := __asgn_7
            if (← (if ((l + (1 : I64)) < n) then (do pure ((← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) ((l + (1 : I64)))))))) else pure false)) then do
              let __asgn_8 : I64 := (l + (1 : I64))
              worst := __asgn_8
            if (worst == i) then do
              return LoopStep.ret (h)
            let __asgn_9 : Fast_Hit_i64 := (← sliceGet (h) (worst))
            let __asgn_10 : Fast_Hit_i64 := (← sliceGet (h) (i))
            let __idx_11 : I64 := i
            let __set_12 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_11) (__asgn_9))
            h := __set_12
            let __idx_13 : I64 := worst
            let __set_14 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_13) (__asgn_10))
            h := __set_14
            let __asgn_15 : I64 := worst
            i := __asgn_15
            return LoopStep.cont (h, i, n)) (h, i, n) = .ok (LoopStep.ret h) := by
              simp only [hldef, hnotge, hgeti, hgetl, hgetl1, hbv1, hbv2, hlt1I64, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            refine ⟨.ret h, ?_, ?_, ?_⟩
            · unfold whileLoop
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hldef, hnotge, hgeti, hgetl, hgetl1, hbv1, hbv2, hlt1I64, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            · intro hh hhEq
              cases hhEq
              exact hsize
            · intro hh ii nn hhEq
              cases hhEq
          | true =>
            have hset1 : sliceSet h i h[(l + (1 : I64)).toInt.toNat] =
                .ok (h.set i.toInt.toNat h[(l + (1 : I64)).toInt.toNat] (by omega)) :=
              sliceSet_of_lt _ hi0 (by omega)
            have hset2 : sliceSet (h.set i.toInt.toNat h[(l + (1 : I64)).toInt.toNat] (by omega)) (l + (1 : I64)) h[i.toInt.toNat] =
                .ok ((h.set i.toInt.toNat h[(l + (1 : I64)).toInt.toNat] (by omega)).set (l + (1 : I64)).toInt.toNat h[i.toInt.toNat] (by rw [Array.size_set]; omega)) :=
              sliceSet_of_lt _ (by omega) (by rw [Array.size_set]; omega)
            have hbody : (fun (__bst_4 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
            let (__bst_4_h, __bst_4_i, __bst_4_n) := __bst_4
            let mut h : (OdinSlice Fast_Hit_i64) := __bst_4_h
            let mut i : I64 := __bst_4_i
            let mut n : I64 := __bst_4_n
            let __init_5 : I64 := i
            let __init_6 : I64 := (((2 : I64) * i) + (1 : I64))
            let mut worst : I64 := __init_5
            let mut l : I64 := __init_6
            if (l >= n) then do
              return LoopStep.ret (h)
            if (← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) (l)))) then do
              let __asgn_7 : I64 := l
              worst := __asgn_7
            if (← (if ((l + (1 : I64)) < n) then (do pure ((← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) ((l + (1 : I64)))))))) else pure false)) then do
              let __asgn_8 : I64 := (l + (1 : I64))
              worst := __asgn_8
            if (worst == i) then do
              return LoopStep.ret (h)
            let __asgn_9 : Fast_Hit_i64 := (← sliceGet (h) (worst))
            let __asgn_10 : Fast_Hit_i64 := (← sliceGet (h) (i))
            let __idx_11 : I64 := i
            let __set_12 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_11) (__asgn_9))
            h := __set_12
            let __idx_13 : I64 := worst
            let __set_14 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_13) (__asgn_10))
            h := __set_14
            let __asgn_15 : I64 := worst
            i := __asgn_15
            return LoopStep.cont (h, i, n)) (h, i, n) = .ok (LoopStep.cont (((h.set i.toInt.toNat h[(l + (1 : I64)).toInt.toNat] (by omega)).set (l + (1 : I64)).toInt.toNat h[i.toInt.toNat] (by rw [Array.size_set]; omega)), (l + (1 : I64)), n)) := by
              simp only [hldef, hnotge, hgeti, hgetl, hgetl1, hbv1, hbv2, hlt1I64, hbeql1, hset1, hset2, ↓reduceIte, Bool.false_eq_true, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            obtain ⟨out', houtEq, houtRet, houtDone⟩ := ih sz (((h.set i.toInt.toNat h[(l + (1 : I64)).toInt.toNat] (by omega)).set (l + (1 : I64)).toInt.toNat h[i.toInt.toNat] (by rw [Array.size_set]; omega))) ((l + (1 : I64))) n
              (by rw [Array.size_set, Array.size_set]; exact hsize) hnInt hmax (by omega) (by omega) (by omega)
            refine ⟨out', ?_, houtRet, houtDone⟩
            unfold whileLoop
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hldef, hnotge, hgeti, hgetl, hgetl1, hbv1, hbv2, hlt1I64, hbeql1, hset1, hset2, ↓reduceIte, Bool.false_eq_true, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            exact houtEq
        · have hnotlt1 : ¬ ((l + (1 : I64)) < n) := by
            rw [Int64.lt_iff_toInt_lt]
            exact hlt1
          have hbody : (fun (__bst_4 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
            let (__bst_4_h, __bst_4_i, __bst_4_n) := __bst_4
            let mut h : (OdinSlice Fast_Hit_i64) := __bst_4_h
            let mut i : I64 := __bst_4_i
            let mut n : I64 := __bst_4_n
            let __init_5 : I64 := i
            let __init_6 : I64 := (((2 : I64) * i) + (1 : I64))
            let mut worst : I64 := __init_5
            let mut l : I64 := __init_6
            if (l >= n) then do
              return LoopStep.ret (h)
            if (← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) (l)))) then do
              let __asgn_7 : I64 := l
              worst := __asgn_7
            if (← (if ((l + (1 : I64)) < n) then (do pure ((← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) ((l + (1 : I64)))))))) else pure false)) then do
              let __asgn_8 : I64 := (l + (1 : I64))
              worst := __asgn_8
            if (worst == i) then do
              return LoopStep.ret (h)
            let __asgn_9 : Fast_Hit_i64 := (← sliceGet (h) (worst))
            let __asgn_10 : Fast_Hit_i64 := (← sliceGet (h) (i))
            let __idx_11 : I64 := i
            let __set_12 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_11) (__asgn_9))
            h := __set_12
            let __idx_13 : I64 := worst
            let __set_14 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_13) (__asgn_10))
            h := __set_14
            let __asgn_15 : I64 := worst
            i := __asgn_15
            return LoopStep.cont (h, i, n)) (h, i, n) = .ok (LoopStep.ret h) := by
            simp only [hldef, hnotge, hgeti, hgetl, hbv1, hnotlt1, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
          refine ⟨.ret h, ?_, ?_, ?_⟩
          · unfold whileLoop
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hldef, hnotge, hgeti, hgetl, hbv1, hnotlt1, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
          · intro hh hhEq
            cases hhEq
            exact hsize
          · intro hh ii nn hhEq
            cases hhEq
      | true =>
        by_cases hlt1 : (l + (1 : I64)).toInt < n.toInt
        · have hlt1I64 : (l + (1 : I64)) < n := by
            rw [Int64.lt_iff_toInt_lt]
            exact hlt1
          have hl1Size : (l + (1 : I64)).toInt < (sz : Int) := by omega
          have hgetl1 : sliceGet h (l + (1 : I64)) = .ok h[(l + (1 : I64)).toInt.toNat] :=
            sliceGet_of_lt (by omega) (by omega)
          obtain ⟨bv2, hbv2⟩ := better_ok h[l.toInt.toNat] h[(l + (1 : I64)).toInt.toNat]
          cases bv2 with
          | false =>
            have hset1 : sliceSet h i h[l.toInt.toNat] =
                .ok (h.set i.toInt.toNat h[l.toInt.toNat] (by omega)) :=
              sliceSet_of_lt _ hi0 (by omega)
            have hset2 : sliceSet (h.set i.toInt.toNat h[l.toInt.toNat] (by omega)) l h[i.toInt.toNat] =
                .ok ((h.set i.toInt.toNat h[l.toInt.toNat] (by omega)).set l.toInt.toNat h[i.toInt.toNat] (by rw [Array.size_set]; omega)) :=
              sliceSet_of_lt _ (by omega) (by rw [Array.size_set]; omega)
            have hbody : (fun (__bst_4 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
            let (__bst_4_h, __bst_4_i, __bst_4_n) := __bst_4
            let mut h : (OdinSlice Fast_Hit_i64) := __bst_4_h
            let mut i : I64 := __bst_4_i
            let mut n : I64 := __bst_4_n
            let __init_5 : I64 := i
            let __init_6 : I64 := (((2 : I64) * i) + (1 : I64))
            let mut worst : I64 := __init_5
            let mut l : I64 := __init_6
            if (l >= n) then do
              return LoopStep.ret (h)
            if (← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) (l)))) then do
              let __asgn_7 : I64 := l
              worst := __asgn_7
            if (← (if ((l + (1 : I64)) < n) then (do pure ((← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) ((l + (1 : I64)))))))) else pure false)) then do
              let __asgn_8 : I64 := (l + (1 : I64))
              worst := __asgn_8
            if (worst == i) then do
              return LoopStep.ret (h)
            let __asgn_9 : Fast_Hit_i64 := (← sliceGet (h) (worst))
            let __asgn_10 : Fast_Hit_i64 := (← sliceGet (h) (i))
            let __idx_11 : I64 := i
            let __set_12 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_11) (__asgn_9))
            h := __set_12
            let __idx_13 : I64 := worst
            let __set_14 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_13) (__asgn_10))
            h := __set_14
            let __asgn_15 : I64 := worst
            i := __asgn_15
            return LoopStep.cont (h, i, n)) (h, i, n) = .ok (LoopStep.cont (((h.set i.toInt.toNat h[l.toInt.toNat] (by omega)).set l.toInt.toNat h[i.toInt.toNat] (by rw [Array.size_set]; omega)), l, n)) := by
              simp only [hldef, hnotge, hgeti, hgetl, hgetl1, hbv1, hbv2, hlt1I64, hbeql, hset1, hset2, ↓reduceIte, Bool.false_eq_true, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            obtain ⟨out', houtEq, houtRet, houtDone⟩ := ih sz (((h.set i.toInt.toNat h[l.toInt.toNat] (by omega)).set l.toInt.toNat h[i.toInt.toNat] (by rw [Array.size_set]; omega))) (l) n
              (by rw [Array.size_set, Array.size_set]; exact hsize) hnInt hmax (by omega) (by omega) (by omega)
            refine ⟨out', ?_, houtRet, houtDone⟩
            unfold whileLoop
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hldef, hnotge, hgeti, hgetl, hgetl1, hbv1, hbv2, hlt1I64, hbeql, hset1, hset2, ↓reduceIte, Bool.false_eq_true, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            exact houtEq
          | true =>
            have hl1ne : (l + (1 : I64)) ≠ i := by
              intro he
              have h2 := congrArg Int64.toInt he
              rw [hl1Int] at h2
              omega
            have hbeql1 : ((l + (1 : I64)) == i) = false := by simp [hl1ne]
            have hset1 : sliceSet h i h[(l + (1 : I64)).toInt.toNat] =
                .ok (h.set i.toInt.toNat h[(l + (1 : I64)).toInt.toNat] (by omega)) :=
              sliceSet_of_lt _ hi0 (by omega)
            have hset2 : sliceSet (h.set i.toInt.toNat h[(l + (1 : I64)).toInt.toNat] (by omega)) (l + (1 : I64)) h[i.toInt.toNat] =
                .ok ((h.set i.toInt.toNat h[(l + (1 : I64)).toInt.toNat] (by omega)).set (l + (1 : I64)).toInt.toNat h[i.toInt.toNat] (by rw [Array.size_set]; omega)) :=
              sliceSet_of_lt _ (by omega) (by rw [Array.size_set]; omega)
            have hbody : (fun (__bst_4 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
            let (__bst_4_h, __bst_4_i, __bst_4_n) := __bst_4
            let mut h : (OdinSlice Fast_Hit_i64) := __bst_4_h
            let mut i : I64 := __bst_4_i
            let mut n : I64 := __bst_4_n
            let __init_5 : I64 := i
            let __init_6 : I64 := (((2 : I64) * i) + (1 : I64))
            let mut worst : I64 := __init_5
            let mut l : I64 := __init_6
            if (l >= n) then do
              return LoopStep.ret (h)
            if (← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) (l)))) then do
              let __asgn_7 : I64 := l
              worst := __asgn_7
            if (← (if ((l + (1 : I64)) < n) then (do pure ((← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) ((l + (1 : I64)))))))) else pure false)) then do
              let __asgn_8 : I64 := (l + (1 : I64))
              worst := __asgn_8
            if (worst == i) then do
              return LoopStep.ret (h)
            let __asgn_9 : Fast_Hit_i64 := (← sliceGet (h) (worst))
            let __asgn_10 : Fast_Hit_i64 := (← sliceGet (h) (i))
            let __idx_11 : I64 := i
            let __set_12 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_11) (__asgn_9))
            h := __set_12
            let __idx_13 : I64 := worst
            let __set_14 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_13) (__asgn_10))
            h := __set_14
            let __asgn_15 : I64 := worst
            i := __asgn_15
            return LoopStep.cont (h, i, n)) (h, i, n) = .ok (LoopStep.cont (((h.set i.toInt.toNat h[(l + (1 : I64)).toInt.toNat] (by omega)).set (l + (1 : I64)).toInt.toNat h[i.toInt.toNat] (by rw [Array.size_set]; omega)), (l + (1 : I64)), n)) := by
              simp only [hldef, hnotge, hgeti, hgetl, hgetl1, hbv1, hbv2, hlt1I64, hbeql1, hset1, hset2, ↓reduceIte, Bool.false_eq_true, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            obtain ⟨out', houtEq, houtRet, houtDone⟩ := ih sz (((h.set i.toInt.toNat h[(l + (1 : I64)).toInt.toNat] (by omega)).set (l + (1 : I64)).toInt.toNat h[i.toInt.toNat] (by rw [Array.size_set]; omega))) ((l + (1 : I64))) n
              (by rw [Array.size_set, Array.size_set]; exact hsize) hnInt hmax (by omega) (by omega) (by omega)
            refine ⟨out', ?_, houtRet, houtDone⟩
            unfold whileLoop
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hldef, hnotge, hgeti, hgetl, hgetl1, hbv1, hbv2, hlt1I64, hbeql1, hset1, hset2, ↓reduceIte, Bool.false_eq_true, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            exact houtEq
        · have hnotlt1 : ¬ ((l + (1 : I64)) < n) := by
            rw [Int64.lt_iff_toInt_lt]
            exact hlt1
          have hset1 : sliceSet h i h[l.toInt.toNat] =
              .ok (h.set i.toInt.toNat h[l.toInt.toNat] (by omega)) :=
            sliceSet_of_lt _ hi0 (by omega)
          have hset2 : sliceSet (h.set i.toInt.toNat h[l.toInt.toNat] (by omega)) l h[i.toInt.toNat] =
              .ok ((h.set i.toInt.toNat h[l.toInt.toNat] (by omega)).set l.toInt.toNat h[i.toInt.toNat] (by rw [Array.size_set]; omega)) :=
            sliceSet_of_lt _ (by omega) (by rw [Array.size_set]; omega)
          have hbody : (fun (__bst_4 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
            let (__bst_4_h, __bst_4_i, __bst_4_n) := __bst_4
            let mut h : (OdinSlice Fast_Hit_i64) := __bst_4_h
            let mut i : I64 := __bst_4_i
            let mut n : I64 := __bst_4_n
            let __init_5 : I64 := i
            let __init_6 : I64 := (((2 : I64) * i) + (1 : I64))
            let mut worst : I64 := __init_5
            let mut l : I64 := __init_6
            if (l >= n) then do
              return LoopStep.ret (h)
            if (← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) (l)))) then do
              let __asgn_7 : I64 := l
              worst := __asgn_7
            if (← (if ((l + (1 : I64)) < n) then (do pure ((← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) ((l + (1 : I64)))))))) else pure false)) then do
              let __asgn_8 : I64 := (l + (1 : I64))
              worst := __asgn_8
            if (worst == i) then do
              return LoopStep.ret (h)
            let __asgn_9 : Fast_Hit_i64 := (← sliceGet (h) (worst))
            let __asgn_10 : Fast_Hit_i64 := (← sliceGet (h) (i))
            let __idx_11 : I64 := i
            let __set_12 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_11) (__asgn_9))
            h := __set_12
            let __idx_13 : I64 := worst
            let __set_14 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_13) (__asgn_10))
            h := __set_14
            let __asgn_15 : I64 := worst
            i := __asgn_15
            return LoopStep.cont (h, i, n)) (h, i, n) = .ok (LoopStep.cont (((h.set i.toInt.toNat h[l.toInt.toNat] (by omega)).set l.toInt.toNat h[i.toInt.toNat] (by rw [Array.size_set]; omega)), l, n)) := by
            simp only [hldef, hnotge, hgeti, hgetl, hbv1, hnotlt1, hbeql, hset1, hset2, ↓reduceIte, Bool.false_eq_true, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
          obtain ⟨out', houtEq, houtRet, houtDone⟩ := ih sz (((h.set i.toInt.toNat h[l.toInt.toNat] (by omega)).set l.toInt.toNat h[i.toInt.toNat] (by rw [Array.size_set]; omega))) (l) n
            (by rw [Array.size_set, Array.size_set]; exact hsize) hnInt hmax (by omega) (by omega) (by omega)
          refine ⟨out', ?_, houtRet, houtDone⟩
          unfold whileLoop
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hldef, hnotge, hgeti, hgetl, hbv1, hnotlt1, hbeql, hset1, hset2, ↓reduceIte, Bool.false_eq_true, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
          exact houtEq

theorem fast_sift_down_no_ub_and_preserves_size : ∀ (fuel : Nat) (h : OdinSlice Fast_Hit_i64),
    (2 * (h.size : Int) + 1) ≤ i64MaxInt → h.size + 1 ≤ fuel →
    ∃ h', fast_sift_down fuel h = .ok h' ∧ h'.size = h.size := by
  intro fuel h hmax hfuel
  have hnInt : (Int64.ofInt (h.size : Int)).toInt = (h.size : Int) := by
    apply Int64.toInt_ofInt_of_le
    · omega
    · unfold i64MaxInt at hmax
      omega
  obtain ⟨out, hout, hret, hdone⟩ := sift_down_loop_aux fuel h.size h (0 : I64)
    (Int64.ofInt (h.size : Int)) rfl hnInt hmax (by simp) (by rw [hnInt]; simp)
    (by simp [hnInt]; omega)
  have hmain : fast_sift_down fuel h =
      (do
        match ← whileLoop fuel
          (fun (__cst_3 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
            let (__cst_3_h, __cst_3_i, __cst_3_n) := __cst_3
            let h : (OdinSlice Fast_Hit_i64) := __cst_3_h
            let i : I64 := __cst_3_i
            let n : I64 := __cst_3_n
            pure (true))
          (fun (__bst_4 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
            let (__bst_4_h, __bst_4_i, __bst_4_n) := __bst_4
            let mut h : (OdinSlice Fast_Hit_i64) := __bst_4_h
            let mut i : I64 := __bst_4_i
            let mut n : I64 := __bst_4_n
            let __init_5 : I64 := i
            let __init_6 : I64 := (((2 : I64) * i) + (1 : I64))
            let mut worst : I64 := __init_5
            let mut l : I64 := __init_6
            if (l >= n) then do
              return LoopStep.ret (h)
            if (← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) (l)))) then do
              let __asgn_7 : I64 := l
              worst := __asgn_7
            if (← (if ((l + (1 : I64)) < n) then (do pure ((← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) ((l + (1 : I64)))))))) else pure false)) then do
              let __asgn_8 : I64 := (l + (1 : I64))
              worst := __asgn_8
            if (worst == i) then do
              return LoopStep.ret (h)
            let __asgn_9 : Fast_Hit_i64 := (← sliceGet (h) (worst))
            let __asgn_10 : Fast_Hit_i64 := (← sliceGet (h) (i))
            let __idx_11 : I64 := i
            let __set_12 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_11) (__asgn_9))
            h := __set_12
            let __idx_13 : I64 := worst
            let __set_14 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_13) (__asgn_10))
            h := __set_14
            let __asgn_15 : I64 := worst
            i := __asgn_15
            return LoopStep.cont (h, i, n)) (h, (0 : I64), Int64.ofInt (h.size : Int)) with
        | .ret __lret_16 => return __lret_16
        | .done __ldone_17 => do
          let (__ldone_17_h, __ldone_17_i, __ldone_17_n) := __ldone_17
          return __ldone_17_h) := by
    unfold fast_sift_down sliceLen
    have hnotgt : ¬ ((h.size : Int) > i64MaxInt) := by
      have hmax2 : (2 * (h.size : Int) + 1) ≤ i64MaxInt := by
        unfold i64MaxInt at hmax ⊢
        omega
      omega
    simp only [hnotgt, ↓reduceIte, LeadinTheory.result_bind_ok]
    rfl
  cases out with
  | ret hh =>
    refine ⟨hh, ?_, hret hh rfl⟩
    rw [hmain, hout]
    simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  | done st =>
    obtain ⟨hh, ii, nn⟩ := st
    refine ⟨hh, ?_, hdone hh ii nn rfl⟩
    rw [hmain, hout]
    simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]

theorem fast_sift_down_two_swaps_better_child : ∀ (fuel : Nat) (a b : Fast_Hit_i64), 2 ≤ fuel →
    fast_hit_better a b = .ok true → fast_sift_down fuel #[a, b] = .ok #[b, a] := by
  intro fuel a b hfuel hb
  obtain ⟨f1, hf1⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
  obtain ⟨f2, hf2⟩ := Nat.exists_eq_succ_of_ne_zero (show f1 ≠ 0 by omega)
  subst hf1
  subst hf2
  have hmain : fast_sift_down (f2 + 1 + 1) #[a, b] =
      (do
        match ← whileLoop (f2 + 1 + 1)
          (fun (__cst_3 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
            let (__cst_3_h, __cst_3_i, __cst_3_n) := __cst_3
            let h : (OdinSlice Fast_Hit_i64) := __cst_3_h
            let i : I64 := __cst_3_i
            let n : I64 := __cst_3_n
            pure (true))
          (fun (__bst_4 : ((OdinSlice Fast_Hit_i64) × I64 × I64)) => do
            let (__bst_4_h, __bst_4_i, __bst_4_n) := __bst_4
            let mut h : (OdinSlice Fast_Hit_i64) := __bst_4_h
            let mut i : I64 := __bst_4_i
            let mut n : I64 := __bst_4_n
            let __init_5 : I64 := i
            let __init_6 : I64 := (((2 : I64) * i) + (1 : I64))
            let mut worst : I64 := __init_5
            let mut l : I64 := __init_6
            if (l >= n) then do
              return LoopStep.ret (h)
            if (← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) (l)))) then do
              let __asgn_7 : I64 := l
              worst := __asgn_7
            if (← (if ((l + (1 : I64)) < n) then (do pure ((← fast_hit_better ((← sliceGet (h) (worst))) ((← sliceGet (h) ((l + (1 : I64)))))))) else pure false)) then do
              let __asgn_8 : I64 := (l + (1 : I64))
              worst := __asgn_8
            if (worst == i) then do
              return LoopStep.ret (h)
            let __asgn_9 : Fast_Hit_i64 := (← sliceGet (h) (worst))
            let __asgn_10 : Fast_Hit_i64 := (← sliceGet (h) (i))
            let __idx_11 : I64 := i
            let __set_12 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_11) (__asgn_9))
            h := __set_12
            let __idx_13 : I64 := worst
            let __set_14 : (OdinSlice Fast_Hit_i64) := (← sliceSet (h) (__idx_13) (__asgn_10))
            h := __set_14
            let __asgn_15 : I64 := worst
            i := __asgn_15
            return LoopStep.cont (h, i, n)) (#[a, b], (0 : I64), Int64.ofInt ((#[a, b].size : Int))) with
        | .ret __lret_16 => return __lret_16
        | .done __ldone_17 => do
          let (__ldone_17_h, __ldone_17_i, __ldone_17_n) := __ldone_17
          return __ldone_17_h) := by
    unfold fast_sift_down sliceLen
    have hnotgt : ¬ (((#[a, b].size : Int)) > i64MaxInt) := by
      show ¬ ((2 : Int) > i64MaxInt)
      unfold i64MaxInt
      omega
    simp only [hnotgt, ↓reduceIte, LeadinTheory.result_bind_ok]
    rfl
  have hget0 : sliceGet (#[a, b] : OdinSlice Fast_Hit_i64) (0 : I64) = .ok a := by
    unfold sliceGet
    simp
  have hget1 : sliceGet (#[a, b] : OdinSlice Fast_Hit_i64) (1 : I64) = .ok b := by
    unfold sliceGet
    simp
  have hset0 : sliceSet (#[a, b] : OdinSlice Fast_Hit_i64) (0 : I64) b = .ok #[b, b] := by
    unfold sliceSet
    simp [Array.set]
  have hset1 : sliceSet (#[b, b] : OdinSlice Fast_Hit_i64) (1 : I64) a = .ok #[b, a] := by
    unfold sliceSet
    simp [Array.set]
  have hl0 : (((2 : I64) * (0 : I64)) + (1 : I64)) = 1 := by decide
  have hl1 : (((2 : I64) * (1 : I64)) + (1 : I64)) = 3 := by decide
  rw [hmain]
  unfold whileLoop
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl0,
    (show ¬ ((1 : I64) ≥ Int64.ofInt ((#[a, b].size : Int))) by
      show ¬ ((1 : I64) ≥ (2 : I64))
      decide),
    (show ¬ (((1 : I64) + (1 : I64)) < Int64.ofInt ((#[a, b].size : Int))) by
      show ¬ (((1 : I64) + (1 : I64)) < (2 : I64))
      decide),
    show (((1 : I64)) == (0 : I64)) = false by decide,
    hget0, hget1, hb, hset0, hset1,
    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  unfold whileLoop
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl1,
    (show ((3 : I64) ≥ Int64.ofInt ((#[a, b].size : Int))) by
      show ((3 : I64) ≥ (2 : I64))
      decide),
    LeadinTheory.result_bind_ok]

end TinyQueryVerified.Stage7.TopNProof
