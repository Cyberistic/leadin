import TinyQueryVerified.Stage30FilterBandSpec

open LeadinTrusted
open TinyQueryVerified.Stage30FilterBandCaptured
open TinyQueryVerified.Stage30FilterBandSpec

namespace TinyQueryVerified.Stage30FilterBandProof

/-! ## Formal Proofs for Post-Fix `tinybound/filter_band.odin`

Verifies all 4 captured procedures:
- `uop_sat_add`
- `filter_exact_freq`
- `filter_exact_min_support`
- `filter_exact_has`

Includes full positive soundness, bounded termination, saturating arithmetic, and
fail-closed bounds/nil/non-power-of-2 safety theorems covering all Stage 31 fixes
in `tinyquery/tinybound/filter_band.odin`.
-/

/-! ### Part 0: Core `Result`, `Int64`, `UInt64`, `UInt16`, slice, and loop lemmas -/

private theorem result_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

private theorem result_pure {α : Type} (x : α) :
    (pure x : Result α) = Result.ok x := rfl

private theorem rangeLoop_eq_nat {σ ρ : Type} (lo hi : I64) (init : σ)
    (body : I64 → σ → Result (LoopStep σ ρ)) (hlt : lo.toInt < hi.toInt) :
    rangeLoop lo hi init body = rangeLoopNat lo.toInt (hi.toInt - lo.toInt).toNat init body := by
  unfold rangeLoop; simp [hlt]

private theorem rangeLoop_eq_done {σ ρ : Type} (lo hi : I64) (init : σ)
    (body : I64 → σ → Result (LoopStep σ ρ)) (hle : ¬ (lo.toInt < hi.toInt)) :
    rangeLoop lo hi init body = .ok (.done init) := by
  unfold rangeLoop; simp [hle]

private theorem rangeLoopNat_step_cont {σ ρ : Type} (i : Int) (n : Nat) (s s' : σ)
    (body : I64 → σ → Result (LoopStep σ ρ))
    (hstep : body (Int64.ofInt i) s = .ok (.cont s')) :
    rangeLoopNat i (n + 1) s body = rangeLoopNat (i + 1) n s' body := by
  change (do
    match ← body (Int64.ofInt i) s with
    | .cont s' => rangeLoopNat (i + 1) n s' body
    | .brk s' => pure (.done s')
    | .ret r => pure (.ret r)) = rangeLoopNat (i + 1) n s' body
  rw [hstep]; rfl

private theorem i64_toInt_ge_min (x : I64) : i64MinInt ≤ x.toInt := by
  have := x.le_toInt; unfold i64MinInt; omega

private theorem i64_toInt_le_max (x : I64) : x.toInt ≤ i64MaxInt := by
  have := x.toInt_lt; unfold i64MaxInt; omega

private theorem int64_toInt_ofInt_inRange (n : Int) (hlo : i64MinInt ≤ n) (hhi : n ≤ i64MaxInt) :
    (Int64.ofInt n).toInt = n := by
  rw [Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 2 ^ 64 := rfl
  unfold i64MinInt at hlo
  unfold i64MaxInt at hhi
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int64_toInt_ofInt_nat (n : Nat) (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) :=
  int64_toInt_ofInt_inRange (n : Int) (by unfold i64MinInt; omega) h

private theorem int64_ofInt_toInt (x : I64) : Int64.ofInt x.toInt = x :=
  Int64.ofInt_toInt x

private theorem sliceLen_ok {α : Type} (s : OdinSlice α) (h : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hle : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp [hle]

private theorem sliceGet_ofInt_ok {α : Type} (s : OdinSlice α) (i : Nat)
    (hi : i < s.size) (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt (i : Int)) = .ok (s[i]'hi) := by
  unfold sliceGet
  have hto := int64_toInt_ofInt_nat i (by omega)
  rw [hto]
  have hnn : ¬ ((i : Int) < 0) := by omega
  have hnat : (i : Int).toNat = i := Int.toNat_natCast i
  simp [hnn, hnat, hi]

private theorem sliceGetU64_ok {α : Type} (s : OdinSlice α) (idx : U64) (hi : idx.toNat < s.size) :
    sliceGetU64 s idx = .ok (s[idx.toNat]'hi) := by
  unfold sliceGetU64
  simp [hi]

private theorem fixedGetI64_ofInt_ok {α : Type} {n : Nat} (v : Vector α n) (i : Nat)
    (hi : i < n) (hn : (n : Int) ≤ i64MaxInt) :
    fixedGetI64 v (Int64.ofInt (i : Int)) = .ok (v[i]'hi) := by
  unfold fixedGetI64
  have hto := int64_toInt_ofInt_nat i (by omega)
  rw [hto]
  have hnn : ¬ ((i : Int) < 0) := by omega
  have hnat : (i : Int).toNat = i := Int.toNat_natCast i
  simp [hnn, hnat, hi]

private theorem u8ToI64_eq (x : U8) : u8ToI64 x = Int64.ofInt (x.toNat : Int) := by
  unfold u8ToI64
  apply Int64.toInt_inj.mp
  have hx := x.toNat_lt
  rw [Int64.toInt_ofNat', int64_toInt_ofInt_nat x.toNat (by unfold i64MaxInt; omega)]
  have hsz : (Int64.size : Int) = 2 ^ 64 := rfl
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem u8ToU64_toNat (x : U8) : (u8ToU64 x).toNat = x.toNat := by
  unfold u8ToU64
  exact UInt8.toNat_toUInt64 x

private theorem u16ToI64_eq (x : U16) : u16ToI64 x = Int64.ofInt (x.toNat : Int) := by
  unfold u16ToI64
  apply Int64.toInt_inj.mp
  have hx := x.toNat_lt
  rw [Int64.toInt_ofNat', int64_toInt_ofInt_nat x.toNat (by unfold i64MaxInt; omega)]
  have hsz : (Int64.size : Int) = 2 ^ 64 := rfl
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem u64ToI64_of_lt (x : U64) (_hx : (x.toNat : Int) ≤ i64MaxInt) :
    u64ToI64 x = Int64.ofInt (x.toNat : Int) := by
  unfold u64ToI64
  apply Int64.toBitVec_inj.mp
  simp [Int64.toBitVec_ofInt, UInt64.toBitVec_toInt64]

private theorem u64Shr_ok (h : U64) (s : U64) (hs : s.toNat < 64) :
    u64Shr h s = .ok (h >>> s) := by
  unfold u64Shr
  have : ¬ (s.toNat ≥ 64) := by omega
  simp [this]

private theorem u16Shl_ok (x : U16) (s : U16) (hs : s.toNat < 16) :
    u16Shl x s = .ok (x <<< s) := by
  unfold u16Shl
  have : ¬ (s.toNat ≥ 16) := by omega
  simp [this]

private theorem i64ToU64_ofInt_nat (n : Nat) (_hn : (n : Int) ≤ i64MaxInt) :
    i64ToU64 (Int64.ofInt (n : Int)) = UInt64.ofNat n := by
  unfold i64ToU64
  apply UInt64.toBitVec_inj.mp
  simp [Int64.toBitVec_toUInt64, Int64.toBitVec_ofInt]
  rfl

private theorem i64Div_pos2 (n : Nat) (hn : (n : Int) ≤ i64MaxInt) :
    i64Div (Int64.ofInt (n : Int)) (2 : I64) = .ok (Int64.ofInt ((n / 2 : Nat) : Int)) := by
  unfold i64Div
  have h2z : ¬ ((2 : I64) == (0 : I64)) = true := by decide
  have hto := int64_toInt_ofInt_nat n hn
  have h2to : (2 : I64).toInt = 2 := by decide
  have hmin : ¬ ((n : Int) == i64MinInt && (2 : Int) == (-1 : Int)) = true := by
    have : ((2 : Int) == (-1 : Int)) = false := by decide
    simp [this]
  simp only [h2z, Bool.false_eq_true, ↓reduceIte, hto, h2to, hmin]
  have htdiv : Int.tdiv (n : Int) 2 = ((n / 2 : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    exact Int.natCast_ediv n 2
  rw [htdiv]

/-! ### Part 1: `uop_sat_add` exactness & bounds -/

/-- Exact saturating addition specification and non-negative range invariant for `uop_sat_add`. -/
theorem uop_sat_add_exact_and_bounds (a b : I64) :
    uop_sat_add a b = .ok (Int64.ofInt (satAddInt a.toInt b.toInt)) ∧
    (0 ≤ a.toInt → 0 ≤ b.toInt → 0 ≤ satAddInt a.toInt b.toInt ∧ satAddInt a.toInt b.toInt ≤ i64MaxInt) := by
  constructor
  · unfold uop_sat_add i64SaturatingAdd satAddInt
    dsimp only
    split
    · rfl
    · split <;> rfl
  · intro ha hb
    unfold satAddInt i64MaxInt i64MinInt
    split
    · omega
    · split <;> omega

private theorem uop_sat_add_nat_no_sat (a b : Nat) (hab : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    uop_sat_add (Int64.ofInt (a : Int)) (Int64.ofInt (b : Int)) = .ok (Int64.ofInt ((a + b : Nat) : Int)) := by
  rw [(uop_sat_add_exact_and_bounds _ _).1]
  rw [int64_toInt_ofInt_nat a (by omega), int64_toInt_ofInt_nat b (by omega)]
  unfold satAddInt i64MaxInt i64MinInt at *
  have h1 : ¬ ((a : Int) + (b : Int) > 9223372036854775807) := by omega
  have h2 : ¬ ((a : Int) + (b : Int) < -9223372036854775808) := by omega
  simp [h1, h2]

/-! ### Part 2: `filter_exact_freq` & `filter_exact_has` nil / out-of-range `n_cols` fast-paths -/

private theorem n_cols_guard_true {α : Type} (es : Filter_Exact_Set)
    (hbad : es.n_cols.toInt ≤ 0 ∨ es.n_cols.toInt > 8) (k : OdinBool → Result α) :
    ((if (some es).isNone = true then pure true
      else (do pure ((← derefMut (some es)).n_cols <= (0 : I64)))) >>= fun x =>
     (if x = true then pure true
      else (do pure ((← derefMut (some es)).n_cols > (8 : I64)))) >>= k) =
    k true := by
  have h0 : (0 : I64).toInt = 0 := by decide
  have h8 : (8 : I64).toInt = 8 := by decide
  have hle0 : (es.n_cols <= (0 : I64)) ↔ es.n_cols.toInt ≤ 0 := by simp [Int64.le_iff_toInt_le, h0]
  have hgt8 : (es.n_cols > (8 : I64)) ↔ es.n_cols.toInt > 8 := by simp [Int64.lt_iff_toInt_lt, h8]
  rcases hbad with h | h
  · simp [derefMut, hle0.mpr h, result_bind_ok, result_pure]
  · by_cases hle : es.n_cols <= (0 : I64)
    · simp [derefMut, hle, result_bind_ok, result_pure]
    · simp [derefMut, hle, hgt8.mpr h, result_bind_ok, result_pure]

private theorem n_cols_guard_false {α : Type} (es : Filter_Exact_Set)
    (hlo : 1 ≤ es.n_cols.toInt) (hhi : es.n_cols.toInt ≤ 8) (k : OdinBool → Result α) :
    ((if (some es).isNone = true then pure true
      else (do pure ((← derefMut (some es)).n_cols <= (0 : I64)))) >>= fun x =>
     (if x = true then pure true
      else (do pure ((← derefMut (some es)).n_cols > (8 : I64)))) >>= k) =
    k false := by
  have h0 : (0 : I64).toInt = 0 := by decide
  have h8 : (8 : I64).toInt = 8 := by decide
  have hle0 : ¬ (es.n_cols <= (0 : I64)) := by intro h; have := Int64.le_iff_toInt_le.mp h; omega
  have hgt8 : ¬ (es.n_cols > (8 : I64)) := by intro h; have := Int64.lt_iff_toInt_lt.mp h; omega
  simp [derefMut, hle0, hgt8, result_bind_ok, result_pure]

/-- Nil and invalid `n_cols` (`≤ 0` or `> 8`) fast-paths for `filter_exact_freq` and `filter_exact_has`. -/
theorem filter_exact_freq_nil_and_empty (fuel : Nat) (es : Filter_Exact_Set) (h : U64) :
    filter_exact_freq fuel none h = .ok (Int64.ofInt i64MaxInt, false) ∧
    filter_exact_has fuel none h = .ok true ∧
    ((es.n_cols.toInt ≤ 0 ∨ es.n_cols.toInt > 8) →
      filter_exact_freq fuel (some es) h = .ok (Int64.ofInt i64MaxInt, false) ∧
      filter_exact_has fuel (some es) h = .ok true) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold filter_exact_freq; rfl
  · unfold filter_exact_has filter_exact_freq; rfl
  · intro hbad
    have hf : filter_exact_freq fuel (some es) h = .ok (Int64.ofInt i64MaxInt, false) := by
      unfold filter_exact_freq
      rw [n_cols_guard_true es hbad]
      rfl
    refine ⟨hf, ?_⟩
    unfold filter_exact_has
    rw [hf]
    rfl

/-! ### Part 3: `pk_ht` exact bounded linear-probe lookup, universal termination & completeness -/

private theorem pow2_le_of_lt64 (k : Nat) (hk : 2 ^ k < 2 ^ 64) : k ≤ 64 := by
  by_cases hle : k ≤ 64
  · exact hle
  · have : 64 ≤ k := by omega
    have : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) this
    omega

private theorem pow2_and_sub_one (x k : Nat) (hk : 2 ^ k < 2 ^ 64) :
    (UInt64.ofNat x &&& UInt64.ofNat (2 ^ k - 1)).toNat = x % 2 ^ k := by
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 64)]
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have hdiv : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (pow2_le_of_lt64 k hk)
  exact Nat.mod_mod_of_dvd x hdiv

private theorem u64_and_mask_eq_mod (x : U64) (k : Nat) (hk : 2 ^ k < 2 ^ 64) :
    (x &&& UInt64.ofNat (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hx : x = UInt64.ofNat x.toNat := by simp
  have heq : (x &&& UInt64.ofNat (2 ^ k - 1)).toNat =
      (UInt64.ofNat x.toNat &&& UInt64.ofNat (2 ^ k - 1)).toNat := by
    rw [← hx]
  rw [heq]
  exact pow2_and_sub_one x.toNat k hk

private theorem pow2_and_sub_one_i64_eq_zero (k : Nat) (hk : ((2 ^ k : Nat) : Int) ≤ i64MaxInt) :
    ((Int64.ofInt ((2 ^ k : Nat) : Int) &&& (Int64.ofInt ((2 ^ k : Nat) : Int) - (1 : I64))) != (0 : I64)) = false := by
  have hk_lt : 2 ^ k < 2 ^ 64 := by unfold i64MaxInt at hk; omega
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsub : Int64.ofInt ((2 ^ k : Nat) : Int) - (1 : I64) = Int64.ofInt ((2 ^ k - 1 : Nat) : Int) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_sub, int64_toInt_ofInt_nat (2 ^ k) hk, int64_toInt_ofInt_nat (2 ^ k - 1) (by omega)]
    have h1 : (1 : I64).toInt = 1 := by decide
    rw [h1, Int.bmod_eq_of_le (by unfold i64MaxInt at hk; omega) (by unfold i64MaxInt at hk; omega)]
    omega
  have hzero : (Int64.ofInt ((2 ^ k : Nat) : Int) &&& Int64.ofInt ((2 ^ k - 1 : Nat) : Int)) = (0 : I64) := by
    apply Int64.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp only [Int64.toBitVec_and, BitVec.toNat_and, Int64.toBitVec_ofInt]
    have h1 : (BitVec.ofInt 64 ((2 ^ k : Nat) : Int)).toNat = 2 ^ k := by
      rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt]
    have h2 : (BitVec.ofInt 64 ((2 ^ k - 1 : Nat) : Int)).toNat = 2 ^ k - 1 := by
      rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 64)]
    have h0bv : (0 : I64).toBitVec.toNat = 0 := by decide
    rw [h1, h2, h0bv, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  rw [hsub, hzero]; decide

private theorem pkHt_rangeLoop_eq (es : Filter_Exact_Set) (h : U64) (k : Nat)
    (hk_eq : es.pk_ht.size = 2 ^ k) (hk_lt : 2 ^ k < 2 ^ 64)
    (cap n_ht : I64) (bounded : OdinBool) :
    ∀ (rem : Nat) (idx : Int) (slot : U64),
      slot.toNat < es.pk_ht.size →
      rangeLoopNat idx rem (bounded, cap, UInt64.ofNat (2 ^ k - 1), n_ht, slot)
        (fun (__idx_4 : I64) (__bst_5 : OdinBool × I64 × U64 × I64 × U64) => do
          let (__bst_5_bounded, __bst_5_cap, __bst_5_mask, __bst_5_n_ht, __bst_5_slot) := __bst_5
          let mut bounded : OdinBool := __bst_5_bounded
          let mut cap : I64 := __bst_5_cap
          let mut mask : U64 := __bst_5_mask
          let mut n_ht : I64 := __bst_5_n_ht
          let mut slot : U64 := __bst_5_slot
          let __init_6 : U64 := (← sliceGetU64 es.pk_ht slot)
          let mut v : U64 := __init_6
          if (v == (0 : U64)) then do
            return LoopStep.ret ((0 : I64), true)
          if (v == h) then do
            return LoopStep.ret (Int64.ofInt i64MaxInt, false)
          let __asgn_7 : U64 := ((slot + (1 : U64)) &&& mask)
          slot := __asgn_7
          return LoopStep.cont (bounded, cap, mask, n_ht, slot)) =
      match pkHtProbe es.pk_ht h slot.toNat rem with
      | some true => .ok (.ret (Int64.ofInt i64MaxInt, false))
      | some false => .ok (.ret ((0 : I64), true))
      | none => .ok (.done (bounded, cap, UInt64.ofNat (2 ^ k - 1), n_ht,
          (UInt64.ofNat (slot.toNat + rem)) &&& UInt64.ofNat (2 ^ k - 1))) := by
  intro rem
  induction rem with
  | zero =>
    intro idx slot hslot
    unfold rangeLoopNat pkHtProbe
    have hslot_eq : ((UInt64.ofNat (slot.toNat + 0)) &&& UInt64.ofNat (2 ^ k - 1)) = slot := by
      apply UInt64.toNat_inj.mp
      rw [Nat.add_zero, pow2_and_sub_one slot.toNat k hk_lt, ← hk_eq, Nat.mod_eq_of_lt hslot]
    rw [hslot_eq]
  | succ r ih =>
    intro idx slot hslot
    unfold rangeLoopNat pkHtProbe
    simp only [hslot, ↓reduceDIte]
    rw [sliceGetU64_ok es.pk_ht slot hslot]
    simp only [result_bind_ok]
    by_cases hv0 : (es.pk_ht[slot.toNat]'hslot == (0 : U64)) = true
    · simp only [hv0, ↓reduceIte, result_bind_ok, result_pure]
    · simp only [hv0, Bool.false_eq_true, ↓reduceIte]
      by_cases hvh : (es.pk_ht[slot.toNat]'hslot == h) = true
      · simp only [hvh, ↓reduceIte, result_bind_ok, result_pure]
      · simp only [hvh, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
        let nextSlot : U64 := (slot + (1 : U64)) &&& UInt64.ofNat (2 ^ k - 1)
        have hnext_to : nextSlot.toNat = (slot.toNat + 1) % es.pk_ht.size := by
          dsimp only [nextSlot]
          rw [u64_and_mask_eq_mod (slot + (1 : U64)) k hk_lt, UInt64.toNat_add]
          have h1 : (1 : U64).toNat = 1 := by decide
          rw [h1, hk_eq]
          have hdiv : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (pow2_le_of_lt64 k hk_lt)
          exact Nat.mod_mod_of_dvd (slot.toNat + 1) hdiv
        have hnext_lt : nextSlot.toNat < es.pk_ht.size := by
          rw [hnext_to]; exact Nat.mod_lt _ (by omega)
        have hih := ih (idx + 1) nextSlot hnext_lt
        rw [hnext_to] at hih
        dsimp only [nextSlot] at hih
        erw [hih]
        have hfin : (UInt64.ofNat ((slot.toNat + 1) % es.pk_ht.size + r) &&& UInt64.ofNat (2 ^ k - 1)) =
            (UInt64.ofNat (slot.toNat + (r + 1)) &&& UInt64.ofNat (2 ^ k - 1)) := by
          apply UInt64.toNat_inj.mp
          rw [pow2_and_sub_one _ k hk_lt, pow2_and_sub_one _ k hk_lt, ← hk_eq]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 r]
        rw [hfin]

private theorem pkHtProbe_true_implies_mem (ht : OdinSlice U64) (h : U64) :
    ∀ (steps slot : Nat), pkHtProbe ht h slot steps = some true →
      ∃ idx, ∃ hidx : idx < ht.size, ht[idx]'hidx = h := by
  intro steps
  induction steps with
  | zero => intro _ heq; unfold pkHtProbe at heq; contradiction
  | succ s ih =>
    intro slot heq
    unfold pkHtProbe at heq
    by_cases hlt : slot < ht.size
    · simp only [hlt, ↓reduceDIte] at heq
      by_cases hv0 : (ht[slot]'hlt == (0 : U64)) = true
      · simp [hv0] at heq
      · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at heq
        by_cases hvh : (ht[slot]'hlt == h) = true
        · exact ⟨slot, hlt, beq_iff_eq.mp hvh⟩
        · simp only [hvh, Bool.false_eq_true, ↓reduceIte] at heq
          exact ih ((slot + 1) % ht.size) heq
    · simp only [hlt, ↓reduceDIte] at heq; contradiction

private theorem pkHtProbe_mem_implies_true (ht : OdinSlice U64) (h : U64)
    (hsz : 0 < ht.size) (hne0 : h ≠ (0 : U64)) :
    ∀ (steps slot idx : Nat) (hidx : idx < ht.size),
      slot < ht.size → ht[idx]'hidx = h →
      (idx + ht.size - slot) % ht.size < steps →
      (∀ d : Nat, d < (idx + ht.size - slot) % ht.size →
        ∃ hp : (slot + d) % ht.size < ht.size, ht[(slot + d) % ht.size]'hp ≠ (0 : U64)) →
      pkHtProbe ht h slot steps = some true := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ hlt _; omega
  | succ s ih =>
    intro slot idx hidx hslot hval hdist hnozero
    unfold pkHtProbe
    simp only [hslot, ↓reduceDIte]
    by_cases hsi : slot = idx
    · subst hsi
      have hv0 : (ht[slot]'hslot == (0 : U64)) = false :=
        Bool.eq_false_iff.mpr (fun heq => hne0 (by rw [← hval, beq_iff_eq.mp heq]))
      have hvh : (ht[slot]'hslot == h) = true := beq_iff_eq.mpr hval
      simp [hv0, hvh]
    · have hdist_pos : 0 < (idx + ht.size - slot) % ht.size := by
        by_cases h1 : slot < idx
        · have : idx + ht.size - slot = (idx - slot) + ht.size := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have ⟨hp0, hne0_slot⟩ := hnozero 0 hdist_pos
      have hv0 : (ht[slot]'hslot == (0 : U64)) = false := by
        apply Bool.eq_false_iff.mpr
        intro heq
        apply hne0_slot
        have hEq : ht[(slot + 0) % ht.size]'hp0 = ht[slot]'hslot := by
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot]
        rw [hEq]; exact beq_iff_eq.mp heq
      simp only [hv0, Bool.false_eq_true, ↓reduceIte]
      by_cases hvh : (ht[slot]'hslot == h) = true
      · simp [hvh]
      · simp only [hvh, Bool.false_eq_true, ↓reduceIte]
        have hnext_lt : (slot + 1) % ht.size < ht.size := Nat.mod_lt _ hsz
        have hdist_step : (idx + ht.size - (slot + 1) % ht.size) % ht.size + 1 =
            (idx + ht.size - slot) % ht.size := by
          by_cases hs1 : slot + 1 < ht.size
          · rw [Nat.mod_eq_of_lt hs1]
            by_cases h1 : slot < idx
            · have ha : (idx + ht.size - slot) % ht.size = idx - slot := by
                have : idx + ht.size - slot = (idx - slot) + ht.size := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hb : (idx + ht.size - (slot + 1)) % ht.size = idx - (slot + 1) := by
                have : idx + ht.size - (slot + 1) = (idx - (slot + 1)) + ht.size := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
            · have ha : (idx + ht.size - slot) % ht.size = idx + ht.size - slot := Nat.mod_eq_of_lt (by omega)
              have hb : (idx + ht.size - (slot + 1)) % ht.size = idx + ht.size - (slot + 1) := Nat.mod_eq_of_lt (by omega)
              omega
          · have hlast : slot + 1 = ht.size := by omega
            rw [hlast, Nat.mod_self]
            have ha : (idx + ht.size - slot) % ht.size = idx + 1 := by
              have : idx + ht.size - slot = idx + 1 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have hb : (idx + ht.size - 0) % ht.size = idx := by
              rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
            omega
        apply ih ((slot + 1) % ht.size) idx hidx hnext_lt hval (by omega)
        intro d hd
        have ⟨hp', hne'⟩ := hnozero (d + 1) (by omega)
        have hmod : ((slot + 1) % ht.size + d) % ht.size = (slot + (d + 1)) % ht.size := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 d]
        exact ⟨by rw [hmod]; exact hp', by
          have : ht[((slot + 1) % ht.size + d) % ht.size]'(by rw [hmod]; exact hp') =
              ht[(slot + (d + 1)) % ht.size]'hp' := by simp [hmod]
          rw [this]; exact hne'⟩

/-- Exact linear-probe lookup, **fuel-free** guaranteed termination (even on FULL tables with no `0` slot!),
zero UB, and membership soundness/completeness of the `pk_ht` fast-path in `filter_exact_freq` and `filter_exact_has`. -/
theorem filter_exact_freq_pk_ht_exact_and_terminates
    (fuel : Nat) (es : Filter_Exact_Set) (h : U64)
    (hnc_lo : 1 ≤ es.n_cols.toInt) (hnc_hi : es.n_cols.toInt ≤ 8) (hpk : ValidPkHt es.pk_ht) :
    (h = (0 : U64) →
      filter_exact_freq fuel (some es) h =
        .ok (if es.pk_has_zero then Int64.ofInt i64MaxInt else (0 : I64), !es.pk_has_zero) ∧
      filter_exact_has fuel (some es) h = .ok es.pk_has_zero) ∧
    (h ≠ (0 : U64) →
      filter_exact_freq fuel (some es) h =
        (if pkHtContains es.pk_ht h then .ok (Int64.ofInt i64MaxInt, false) else .ok ((0 : I64), true)) ∧
      filter_exact_has fuel (some es) h = .ok (pkHtContains es.pk_ht h) ∧
      (PkHtWellPlaced es.pk_ht →
        (pkHtContains es.pk_ht h = true ↔ ∃ idx, ∃ hidx : idx < es.pk_ht.size, es.pk_ht[idx]'hidx = h))) := by
  rcases hpk with ⟨hpos, hmax, ⟨k, hk_eq⟩⟩
  have hnc_f := @n_cols_guard_false (I64 × OdinBool) es hnc_lo hnc_hi
  have hlen := sliceLen_ok es.pk_ht hmax
  have hlen_gt0 : Int64.ofInt (es.pk_ht.size : Int) > (0 : I64) := by
    apply Int64.lt_iff_toInt_lt.mpr
    rw [int64_toInt_ofInt_nat es.pk_ht.size hmax]
    have h0 : (0 : I64).toInt = 0 := by decide
    omega
  have hpow_ok : ((Int64.ofInt (es.pk_ht.size : Int) &&& (Int64.ofInt (es.pk_ht.size : Int) - (1 : I64))) != (0 : I64)) = false := by
    rw [hk_eq]
    exact pow2_and_sub_one_i64_eq_zero k (by rw [← hk_eq]; exact hmax)
  constructor
  · intro h0
    subst h0
    have hf : filter_exact_freq fuel (some es) (0 : U64) =
        .ok (if es.pk_has_zero then Int64.ofInt i64MaxInt else (0 : I64), !es.pk_has_zero) := by
      unfold filter_exact_freq
      rw [hnc_f]
      simp only [derefMut, hlen, hlen_gt0, hpow_ok, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, result_bind_ok, result_pure]
    refine ⟨hf, ?_⟩
    unfold filter_exact_has
    rw [hf]
    cases es.pk_has_zero <;> rfl
  · intro hne0
    have hne0_f : (h == (0 : U64)) = false :=
      Bool.eq_false_iff.mpr (fun heq => hne0 (beq_iff_eq.mp heq))
    have hk_lt : 2 ^ k < 2 ^ 64 := by
      have : i64MaxInt = 9223372036854775807 := by decide
      omega
    have hsub : Int64.ofInt (es.pk_ht.size : Int) - (1 : I64) = Int64.ofInt ((2 ^ k - 1 : Nat) : Int) := by
      apply Int64.toInt_inj.mp
      rw [Int64.toInt_sub, int64_toInt_ofInt_nat es.pk_ht.size hmax,
          int64_toInt_ofInt_nat (2 ^ k - 1) (by omega)]
      have h1 : (1 : I64).toInt = 1 := by decide
      have hsz : (Int64.size : Int) = 2 ^ 64 := rfl
      rw [h1, Int.bmod_eq_of_le (by rw [hsz]; unfold i64MaxInt at hmax; omega) (by rw [hsz]; unfold i64MaxInt at hmax; omega)]
      omega
    have hmask : i64ToU64 (Int64.ofInt (es.pk_ht.size : Int) - (1 : I64)) = UInt64.ofNat (2 ^ k - 1) := by
      rw [hsub]
      exact i64ToU64_ofInt_nat (2 ^ k - 1) (by omega)
    let initSlot : U64 := h &&& UInt64.ofNat (2 ^ k - 1)
    have hinit_to : initSlot.toNat = h.toNat % es.pk_ht.size := by
      dsimp only [initSlot]
      rw [u64_and_mask_eq_mod h k hk_lt, hk_eq]
    have hinit_lt : initSlot.toNat < es.pk_ht.size := by
      rw [hinit_to]; exact Nat.mod_lt _ hpos
    have h0to : (0 : I64).toInt = 0 := by decide
    have hsz_to := int64_toInt_ofInt_nat es.pk_ht.size hmax
    have hf : filter_exact_freq fuel (some es) h =
        if pkHtContains es.pk_ht h then .ok (Int64.ofInt i64MaxInt, false) else .ok ((0 : I64), true) := by
      unfold filter_exact_freq
      rw [hnc_f]
      simp only [derefMut, hlen, hlen_gt0, hpow_ok, Bool.false_eq_true, ↓reduceIte,
        hne0_f, result_bind_ok]
      rw [hmask, rangeLoop_eq_nat _ _ _ _ (by rw [h0to, hsz_to]; omega), h0to, hsz_to, Int.sub_zero, Int.toNat_natCast]
      rw [pkHt_rangeLoop_eq es h k hk_eq hk_lt (0 : I64) (Int64.ofInt (es.pk_ht.size : Int)) false es.pk_ht.size 0 initSlot hinit_lt]
      unfold pkHtContains
      rw [hinit_to]
      cases pkHtProbe es.pk_ht h (h.toNat % es.pk_ht.size) es.pk_ht.size with
      | none => rfl
      | some b => cases b <;> rfl
    refine ⟨hf, ?_, ?_⟩
    · unfold filter_exact_has
      rw [hf]
      cases pkHtContains es.pk_ht h <;> rfl
    · intro hwp
      constructor
      · intro htrue
        unfold pkHtContains at htrue
        cases hp : pkHtProbe es.pk_ht h (h.toNat % es.pk_ht.size) es.pk_ht.size with
        | none => rw [hp] at htrue; cases htrue
        | some b =>
          rw [hp] at htrue
          cases b
          · cases htrue
          · exact pkHtProbe_true_implies_mem es.pk_ht h es.pk_ht.size (h.toNat % es.pk_ht.size) hp
      · rintro ⟨idx, hidx, hval⟩
        have htrue : pkHtProbe es.pk_ht h (h.toNat % es.pk_ht.size) es.pk_ht.size = some true := by
          apply pkHtProbe_mem_implies_true es.pk_ht h hpos hne0 es.pk_ht.size
            (h.toNat % es.pk_ht.size) idx hidx (Nat.mod_lt _ hpos) hval (Nat.mod_lt _ hpos)
          intro d hd
          have := hwp idx hidx (by rw [hval]; exact hne0) d (by rw [hval]; exact hd)
          simpa [hval] using this
        unfold pkHtContains; rw [htrue]; rfl

/-! ### Part 4: 4-row 65,536-bit `tail_mask` bijectivity, zero-FN & quick-reject -/

private theorem tailBucket_lt (h : U64) (r : Nat) : tailBucket h r < 4096 := by
  unfold tailBucket
  have h4095 : (4095 : U64).toNat = 4095 := by decide
  have hland : ∀ x : U64, (x &&& (4095 : U64)).toNat < 4096 := by
    intro x
    rw [UInt64.toNat_and, h4095, show (4095 : Nat) = 2 ^ 12 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by omega)
  cases r with
  | zero => exact hland _
  | succ r => cases r with
    | zero => exact hland _
    | succ r => cases r with
      | zero => exact hland _
      | succ _ => exact hland _

private theorem tailBit_lt (h : U64) (r : Nat) : tailBit h r < 16 := by
  unfold tailBit
  have h15 : (15 : U64).toNat = 15 := by decide
  have hland : ∀ x : U64, (x &&& (15 : U64)).toNat < 16 := by
    intro x
    rw [UInt64.toNat_and, h15, show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by omega)
  cases r with
  | zero => exact hland _
  | succ r => cases r with
    | zero => exact hland _
    | succ r => cases r with
      | zero => exact hland _
      | succ _ => exact hland _

private theorem tailCoords_reconstruct (h : U64) :
    h.toNat =
      tailBucket h 3 + 2 ^ 12 * tailBit h 3 +
      2 ^ 16 * (tailBucket h 2 + 2 ^ 12 * tailBit h 2) +
      2 ^ 32 * (tailBucket h 1 + 2 ^ 12 * tailBit h 1) +
      2 ^ 48 * (tailBucket h 0 + 2 ^ 12 * tailBit h 0) := by
  have hslice : ∀ (s : Nat) (hs : s < 64),
      ((h >>> UInt64.ofNat s) &&& (4095 : U64)).toNat = (h.toNat / 2 ^ s) % 2 ^ 12 := by
    intro s hs
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
    have h4095 : (4095 : U64).toNat = 2 ^ 12 - 1 := by decide
    have hsm : (UInt64.ofNat s).toNat % 64 = s := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt hs]
    rw [h4095, hsm, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have hbit : ∀ (s : Nat) (hs : s < 64),
      ((h >>> UInt64.ofNat s) &&& (15 : U64)).toNat = (h.toNat / 2 ^ s) % 2 ^ 4 := by
    intro s hs
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
    have h15 : (15 : U64).toNat = 2 ^ 4 - 1 := by decide
    have hsm : (UInt64.ofNat s).toNat % 64 = s := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt hs]
    rw [h15, hsm, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have hb3 : tailBucket h 3 = h.toNat % 2 ^ 12 := by
    change (h &&& (4095 : U64)).toNat = h.toNat % 2 ^ 12
    rw [UInt64.toNat_and, show (4095 : U64).toNat = 2 ^ 12 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have ht3 : tailBit h 3 = (h.toNat / 2 ^ 12) % 2 ^ 4 := hbit 12 (by omega)
  have hb2 : tailBucket h 2 = (h.toNat / 2 ^ 16) % 2 ^ 12 := hslice 16 (by omega)
  have ht2 : tailBit h 2 = (h.toNat / 2 ^ 28) % 2 ^ 4 := hbit 28 (by omega)
  have hb1 : tailBucket h 1 = (h.toNat / 2 ^ 32) % 2 ^ 12 := hslice 32 (by omega)
  have ht1 : tailBit h 1 = (h.toNat / 2 ^ 44) % 2 ^ 4 := hbit 44 (by omega)
  have hb0 : tailBucket h 0 = (h.toNat / 2 ^ 48) % 2 ^ 12 := hslice 48 (by omega)
  have ht0 : tailBit h 0 = (h.toNat / 2 ^ 60) % 2 ^ 4 := hbit 60 (by omega)
  rw [hb3, ht3, hb2, ht2, hb1, ht1, hb0, ht0]
  have hlt := h.toNat_lt
  omega

private theorem tailMaskRowHit_set_self (row : Vector U16 4096) (bkt bit : Nat)
    (hb : bkt < 4096) (hbit : bit < 16) :
    tailMaskRowHit (tailMaskSetRow row bkt bit) bkt bit = true := by
  unfold tailMaskRowHit tailMaskSetRow
  simp only [hb, ↓reduceDIte, Vector.getElem_set_self]
  have hmask_nz : ((1 : U16) <<< UInt16.ofNat bit) ≠ (0 : U16) := by
    intro heq
    have hto := congrArg UInt16.toNat heq
    rw [UInt16.toNat_shiftLeft] at hto
    have h1 : (1 : U16).toNat = 1 := by decide
    have h0 : (0 : U16).toNat = 0 := by decide
    have hbm : (UInt16.ofNat bit).toNat % 16 = bit := by
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega : bit < 2 ^ 16), Nat.mod_eq_of_lt hbit]
    rw [h1, h0, hbm, Nat.shiftLeft_eq, Nat.one_mul] at hto
    have hpow_pos : 0 < 2 ^ bit := Nat.two_pow_pos bit
    have hpow_lt : 2 ^ bit < 2 ^ 16 := Nat.pow_lt_pow_right (by omega) hbit
    rw [Nat.mod_eq_of_lt hpow_lt] at hto
    omega
  have hand : ((row[bkt]'hb ||| ((1 : U16) <<< UInt16.ofNat bit)) &&& ((1 : U16) <<< UInt16.ofNat bit)) =
      ((1 : U16) <<< UInt16.ofNat bit) := by
    apply UInt16.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases (row[bkt]'hb).toBitVec.getLsbD i <;>
    cases (((1 : U16) <<< UInt16.ofNat bit).toBitVec.getLsbD i) <;> rfl
  rw [hand]
  simp [hmask_nz]

private theorem tailMask_row_eval (tm : Vector (Vector U16 4096) 4) (r : Nat) (hr : r < 4)
    (bktExpr bitExpr : U64) (hbkt : bktExpr.toNat = tailBucket h r) (hbit : bitExpr.toNat = tailBit h r) :
    (do
      let row ← fixedGetI64 tm (Int64.ofInt (r : Int))
      let word ← fixedGetI64 row (u64ToI64 bktExpr)
      let sh ← u16Shl (1 : U16) (u64ToU16 bitExpr)
      pure ((word &&& sh) == (0 : U16))) =
    .ok (!tailMaskRowHit (tm[r]'hr) (tailBucket h r) (tailBit h r)) := by
  have hb_lt := tailBucket_lt h r
  have hbit_lt := tailBit_lt h r
  have hbit_u16 : (u64ToU16 bitExpr).toNat = tailBit h r := by
    unfold u64ToU16
    rw [UInt64.toNat_toUInt16, hbit, Nat.mod_eq_of_lt (by omega)]
  have hbit_u16_eq : u64ToU16 bitExpr = UInt16.ofNat (tailBit h r) := by
    apply UInt16.toNat_inj.mp
    rw [hbit_u16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [fixedGetI64_ofInt_ok tm r hr (by unfold i64MaxInt; omega)]
  simp only [result_bind_ok]
  rw [u64ToI64_of_lt bktExpr (by unfold i64MaxInt; omega), hbkt]
  rw [fixedGetI64_ofInt_ok (tm[r]'hr) (tailBucket h r) hb_lt (by unfold i64MaxInt; omega)]
  simp only [result_bind_ok]
  rw [u16Shl_ok (1 : U16) (u64ToU16 bitExpr) (by omega), hbit_u16_eq]
  simp only [result_bind_ok, result_pure]
  unfold tailMaskRowHit
  simp only [hb_lt, ↓reduceDIte, bne, Bool.not_not]

/-- Full 64-bit coordinate bijectivity, zero false negatives, monotonicity, and O(1) UB-free
quick-reject soundness of `tail_mask` in `filter_exact_freq` and `filter_exact_has`. -/
theorem tail_mask_bijective_and_zero_fn
    (h1 h2 : U64) (tm tm1 tm2 : Vector (Vector U16 4096) 4)
    (fuel : Nat) (es : Filter_Exact_Set) :
    (tailCoords h1 = tailCoords h2 ↔ h1 = h2) ∧
    tailMaskAccepts (tailMaskInsert tm h1) h1 = true ∧
    (TailMaskSubset tm1 tm2 → tailMaskAccepts tm1 h1 = true → tailMaskAccepts tm2 h1 = true) ∧
    (1 ≤ es.n_cols.toInt → es.n_cols.toInt ≤ 8 → es.pk_ht.size = 0 → es.has_tail_mask = true →
      tailMaskAccepts es.tail_mask h1 = false →
      filter_exact_freq fuel (some es) h1 = .ok ((0 : I64), true) ∧
      filter_exact_has fuel (some es) h1 = .ok false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro heq
      have h1r := tailCoords_reconstruct h1
      have h2r := tailCoords_reconstruct h2
      unfold tailCoords at heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨hb0, ht0⟩, ⟨hb1, ht1⟩, ⟨hb2, ht2⟩, ⟨hb3, ht3⟩⟩
      exact UInt64.toNat_inj.mp (by omega)
    · intro heq; subst heq; rfl
  · unfold tailMaskAccepts tailMaskInsert
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [tailMaskRowHit_set_self _ _ _ (tailBucket_lt h1 0) (tailBit_lt h1 0),
        tailMaskRowHit_set_self _ _ _ (tailBucket_lt h1 1) (tailBit_lt h1 1),
        tailMaskRowHit_set_self _ _ _ (tailBucket_lt h1 2) (tailBit_lt h1 2),
        tailMaskRowHit_set_self _ _ _ (tailBucket_lt h1 3) (tailBit_lt h1 3)]
    rfl
  · intro hsub hacc
    have hrow : ∀ r (hr : r < 4),
        tailMaskRowHit (tm1[r]'hr) (tailBucket h1 r) (tailBit h1 r) = true →
        tailMaskRowHit (tm2[r]'hr) (tailBucket h1 r) (tailBit h1 r) = true := by
      intro r hr hh
      unfold tailMaskRowHit at hh ⊢
      have hb := tailBucket_lt h1 r
      simp only [hb, ↓reduceDIte, bne_iff_ne, ne_eq] at hh ⊢
      intro hzero
      apply hh
      have hs := hsub r hr (tailBucket h1 r) hb
      rw [← hs]
      have hassoc : (((tm1[r]'hr)[tailBucket h1 r]'hb &&& (tm2[r]'hr)[tailBucket h1 r]'hb) &&&
          ((1 : U16) <<< UInt16.ofNat (tailBit h1 r))) =
          ((tm1[r]'hr)[tailBucket h1 r]'hb &&&
            ((tm2[r]'hr)[tailBucket h1 r]'hb &&& ((1 : U16) <<< UInt16.ofNat (tailBit h1 r)))) := by
        apply UInt16.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc]
      rw [hassoc, hzero]
      apply UInt16.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, UInt16.toBitVec_ofNat, BitVec.getLsbD_zero, Bool.and_false]
    unfold tailMaskAccepts at hacc ⊢
    simp only [Bool.and_eq_true] at hacc ⊢
    exact ⟨⟨⟨hrow 0 (by omega) hacc.1.1.1, hrow 1 (by omega) hacc.1.1.2⟩,
            hrow 2 (by omega) hacc.1.2⟩, hrow 3 (by omega) hacc.2⟩
  · intro hnc_lo hnc_hi hpk0 htm hrej
    have hnc_f := @n_cols_guard_false (I64 × OdinBool) es hnc_lo hnc_hi
    have hlen : sliceLen es.pk_ht = .ok (0 : I64) := by
      rw [sliceLen_ok es.pk_ht (by rw [hpk0]; unfold i64MaxInt; omega), hpk0]; rfl
    have hgt0 : ¬ ((0 : I64) > (0 : I64)) := by decide
    have h4095 : ((4096 : U64) - (1 : U64)) = (4095 : U64) := by decide
    have hshr48 : u64Shr h1 (48 : U64) = .ok (h1 >>> (48 : U64)) := u64Shr_ok h1 48 (by decide)
    have hshr60 : u64Shr h1 (60 : U64) = .ok (h1 >>> (60 : U64)) := u64Shr_ok h1 60 (by decide)
    have hshr32 : u64Shr h1 (32 : U64) = .ok (h1 >>> (32 : U64)) := u64Shr_ok h1 32 (by decide)
    have hshr44 : u64Shr h1 (44 : U64) = .ok (h1 >>> (44 : U64)) := u64Shr_ok h1 44 (by decide)
    have hshr16 : u64Shr h1 (16 : U64) = .ok (h1 >>> (16 : U64)) := u64Shr_ok h1 16 (by decide)
    have hshr28 : u64Shr h1 (28 : U64) = .ok (h1 >>> (28 : U64)) := u64Shr_ok h1 28 (by decide)
    have hshr12 : u64Shr h1 (12 : U64) = .ok (h1 >>> (12 : U64)) := u64Shr_ok h1 12 (by decide)
    have hr0 := tailMask_row_eval (h := h1) es.tail_mask 0 (by omega)
      ((h1 >>> (48 : U64)) &&& (4095 : U64)) ((h1 >>> (60 : U64)) &&& (15 : U64)) rfl rfl
    have hr1 := tailMask_row_eval (h := h1) es.tail_mask 1 (by omega)
      ((h1 >>> (32 : U64)) &&& (4095 : U64)) ((h1 >>> (44 : U64)) &&& (15 : U64)) rfl rfl
    have hr2 := tailMask_row_eval (h := h1) es.tail_mask 2 (by omega)
      ((h1 >>> (16 : U64)) &&& (4095 : U64)) ((h1 >>> (28 : U64)) &&& (15 : U64)) rfl rfl
    have hr3 := tailMask_row_eval (h := h1) es.tail_mask 3 (by omega)
      (h1 &&& (4095 : U64)) ((h1 >>> (12 : U64)) &&& (15 : U64)) rfl rfl
    have hevalRow : ∀ (r : Nat) (hr : r < 4) (bktE bitE : U64),
        bktE.toNat = tailBucket h1 r → bitE.toNat = tailBit h1 r →
        fixedGetI64 es.tail_mask (Int64.ofInt (r : Int)) = .ok (es.tail_mask[r]'hr) ∧
        fixedGetI64 (es.tail_mask[r]'hr) (u64ToI64 bktE) = .ok ((es.tail_mask[r]'hr)[tailBucket h1 r]'(tailBucket_lt h1 r)) ∧
        u16Shl (1 : U16) (u64ToU16 bitE) = .ok ((1 : U16) <<< UInt16.ofNat (tailBit h1 r)) := by
      intro r hr bktE bitE hb ht
      refine ⟨fixedGetI64_ofInt_ok es.tail_mask r hr (by unfold i64MaxInt; omega), ?_, ?_⟩
      · rw [u64ToI64_of_lt bktE (by have := tailBucket_lt h1 r; unfold i64MaxInt; omega), hb]
        exact fixedGetI64_ofInt_ok (es.tail_mask[r]'hr) (tailBucket h1 r) (tailBucket_lt h1 r) (by unfold i64MaxInt; omega)
      · have hbt : (u64ToU16 bitE).toNat = tailBit h1 r := by
          unfold u64ToU16; rw [UInt64.toNat_toUInt16, ht, Nat.mod_eq_of_lt (by have := tailBit_lt h1 r; omega)]
        have hbeq : u64ToU16 bitE = UInt16.ofNat (tailBit h1 r) := by
          apply UInt16.toNat_inj.mp; rw [hbt, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by have := tailBit_lt h1 r; omega)]
        rw [u16Shl_ok (1 : U16) (u64ToU16 bitE) (by have := tailBit_lt h1 r; omega), hbeq]
    have ⟨h0a, h0b, h0c⟩ := hevalRow 0 (by omega) ((h1 >>> 48) &&& 4095) ((h1 >>> 60) &&& 15) rfl rfl
    have ⟨h1a, h1b, h1c⟩ := hevalRow 1 (by omega) ((h1 >>> 32) &&& 4095) ((h1 >>> 44) &&& 15) rfl rfl
    have ⟨h2a, h2b, h2c⟩ := hevalRow 2 (by omega) ((h1 >>> 16) &&& 4095) ((h1 >>> 28) &&& 15) rfl rfl
    have ⟨h3a, h3b, h3c⟩ := hevalRow 3 (by omega) (h1 &&& 4095) ((h1 >>> 12) &&& 15) rfl rfl
    have hneg_eq : ∀ r (hr : r < 4),
        (((es.tail_mask[r]'hr)[tailBucket h1 r]'(tailBucket_lt h1 r) &&& ((1 : U16) <<< UInt16.ofNat (tailBit h1 r))) == (0 : U16)) =
        !tailMaskRowHit (es.tail_mask[r]'hr) (tailBucket h1 r) (tailBit h1 r) := by
      intro r hr
      unfold tailMaskRowHit
      simp only [tailBucket_lt h1 r, ↓reduceDIte, bne, Bool.not_not]
    have hf : filter_exact_freq fuel (some es) h1 = .ok ((0 : I64), true) := by
      unfold filter_exact_freq
      rw [hnc_f]
      simp only [Bool.false_eq_true, ↓reduceIte, derefMut,
        hlen, hgt0, htm, h4095, hshr48, hshr60, hshr32, hshr44, hshr16, hshr28, hshr12,
        show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) by decide,
        show (1 : I64) = Int64.ofInt ((1 : Nat) : Int) by decide,
        show (2 : I64) = Int64.ofInt ((2 : Nat) : Int) by decide,
        show (3 : I64) = Int64.ofInt ((3 : Nat) : Int) by decide,
        h0a, h0b, h0c, h1a, h1b, h1c, h2a, h2b, h2c, h3a, h3b, h3c,
        result_bind_ok, result_pure]
      rw [hneg_eq 0 (by omega), hneg_eq 1 (by omega), hneg_eq 2 (by omega), hneg_eq 3 (by omega)]
      unfold tailMaskAccepts at hrej
      cases hR0 : tailMaskRowHit es.tail_mask[0] (tailBucket h1 0) (tailBit h1 0) <;>
      cases hR1 : tailMaskRowHit es.tail_mask[1] (tailBucket h1 1) (tailBit h1 1) <;>
      cases hR2 : tailMaskRowHit es.tail_mask[2] (tailBucket h1 2) (tailBit h1 2) <;>
      cases hR3 : tailMaskRowHit es.tail_mask[3] (tailBucket h1 3) (tailBit h1 3) <;>
      simp_all
    refine ⟨hf, ?_⟩
    unfold filter_exact_has
    rw [hf]
    rfl

/-! ### Part 5: Binary search over sorted `exact_hashes`, no-sat `col_sum`, and exact conjunction -/

private theorem lowerBoundAux_spec (a : OdinSlice U64) (h : U64) :
    ∀ (rem idx : Nat), idx + rem = a.size →
      (∀ i, i < idx → ∀ (hi : i < a.size), a[i]'hi < h) →
      let lb := lowerBoundAux a h idx rem
      idx ≤ lb ∧ lb ≤ a.size ∧
      (∀ i, i < lb → ∀ (hi : i < a.size), a[i]'hi < h) ∧
      (∀ (hlb : lb < a.size), ¬ (a[lb]'hlb < h)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum hlt
    unfold lowerBoundAux
    refine ⟨by omega, by omega, hlt, ?_⟩
    intro hlb; omega
  | succ r ih =>
    intro idx hsum hlt
    unfold lowerBoundAux
    have hidx : idx < a.size := by omega
    simp only [hidx, ↓reduceDIte]
    by_cases hcur : a[idx]'hidx < h
    · simp only [hcur, ↓reduceIte]
      have ⟨h1, h2, h3, h4⟩ := ih (idx + 1) (by omega) (by
        intro i hi hia
        by_cases heq : i = idx
        · subst heq; exact hcur
        · exact hlt i (by omega) hia)
      exact ⟨by omega, h2, h3, h4⟩
    · simp only [hcur, ↓reduceIte]
      exact ⟨by omega, by omega, hlt, fun _ => not_false⟩

private theorem lowerBound_unique (a : OdinSlice U64) (h : U64) (_hs : SortedU64 a)
    (lo : Nat) (hlo_le : lo ≤ a.size)
    (hleft : ∀ i, i < lo → ∀ (hi : i < a.size), a[i]'hi < h)
    (hright : ∀ j, lo ≤ j → ∀ (hj : j < a.size), ¬ (a[j]'hj < h)) :
    lo = lowerBound a h := by
  have ⟨_, hlb_le, hlb_left, hlb_right⟩ := lowerBoundAux_spec a h a.size 0 (Nat.zero_add a.size) (by intro _ hi _; omega)
  change lo = lowerBoundAux a h 0 a.size
  apply Classical.byContradiction
  intro hne
  by_cases hlt : lo < lowerBoundAux a h 0 a.size
  · have h1 := hlb_left lo hlt (by omega)
    have h2 := hright lo (Nat.le_refl _) (by omega)
    exact h2 h1
  · have hgt : lowerBoundAux a h 0 a.size < lo := by omega
    have h1 := hleft (lowerBoundAux a h 0 a.size) hgt (by omega)
    have h2 := hlb_right (by omega)
    exact h2 h1

private theorem bsearch_whileLoop_exact {ρ : Type} (eh : OdinSlice U64) (h : U64)
    (hsz : (eh.size : Int) ≤ i64MaxInt) (hs : SortedU64 eh)
    (bi : I64) (bounded : OdinBool) (cap : I64) (col_sat : OdinBool) (col_sum : I64) (found : OdinBool) (n_ht : I64) :
    ∀ (f lo hi : Nat),
      lo ≤ hi → hi ≤ eh.size → hi - lo < 2 ^ f →
      (∀ i, i < lo → ∀ (hi_lt : i < eh.size), eh[i]'hi_lt < h) →
      (∀ j, hi ≤ j → ∀ (hj : j < eh.size), ¬ (eh[j]'hj < h)) →
      whileLoop (f + 1)
        (fun (__cst_25 : I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) => do
          let (_, _, _, _, _, _, _, __cst_25_hi, __cst_25_lo, _, _) := __cst_25
          pure (__cst_25_lo < __cst_25_hi))
        (fun (__bst_26 : I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) => (do
          let (__bst_26_bi, __bst_26_bounded, __bst_26_cap, __bst_26_col_sat, __bst_26_col_sum, __bst_26_eh, __bst_26_found, __bst_26_hi, __bst_26_lo, __bst_26_n, __bst_26_n_ht) := __bst_26
          let mut bi : I64 := __bst_26_bi
          let mut bounded : OdinBool := __bst_26_bounded
          let mut cap : I64 := __bst_26_cap
          let mut col_sat : OdinBool := __bst_26_col_sat
          let mut col_sum : I64 := __bst_26_col_sum
          let mut eh : OdinSlice U64 := __bst_26_eh
          let mut found : OdinBool := __bst_26_found
          let mut hi : I64 := __bst_26_hi
          let mut lo : I64 := __bst_26_lo
          let mut n : I64 := __bst_26_n
          let mut n_ht : I64 := __bst_26_n_ht
          let __init_27 : I64 := (lo + (← i64Div (hi - lo) (2 : I64)))
          let mut mid : I64 := __init_27
          if ((← sliceGet eh mid) < h) then do
            let __asgn_28 : I64 := (mid + (1 : I64))
            lo := __asgn_28
          else do
            let __asgn_29 : I64 := mid
            hi := __asgn_29
          return LoopStep.cont (bi, bounded, cap, col_sat, col_sum, eh, found, hi, lo, n, n_ht) :
            Result (LoopStep (I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) ρ)))
        (bi, bounded, cap, col_sat, col_sum, eh, found, Int64.ofInt (hi : Int), Int64.ofInt (lo : Int), Int64.ofInt (eh.size : Int), n_ht) =
      .ok (.done (bi, bounded, cap, col_sat, col_sum, eh, found,
        Int64.ofInt (lowerBound eh h : Int), Int64.ofInt (lowerBound eh h : Int), Int64.ofInt (eh.size : Int), n_ht)) := by
  intro f
  induction f with
  | zero =>
    intro lo hi hle hhi hpow hleft hright
    have heq : lo = hi := by omega
    subst heq
    have hlb : lo = lowerBound eh h := lowerBound_unique eh h hs lo hhi hleft hright
    rw [← hlb]
    unfold whileLoop
    have hnotlt : ¬ (Int64.ofInt (lo : Int) < Int64.ofInt (lo : Int)) := by
      intro hlt; have := Int64.lt_iff_toInt_lt.mp hlt; omega
    simp [hnotlt, result_bind_ok, result_pure]
  | succ f' ih =>
    intro lo hi hle hhi hpow hleft hright
    unfold whileLoop
    have hlo_to := int64_toInt_ofInt_nat lo (by omega)
    have hhi_to := int64_toInt_ofInt_nat hi (by omega)
    by_cases hlt : lo < hi
    · have hlt_i64 : Int64.ofInt (lo : Int) < Int64.ofInt (hi : Int) :=
        Int64.lt_iff_toInt_lt.mpr (by rw [hlo_to, hhi_to]; omega)
      simp only [hlt_i64, decide_true, Bool.not_true, Bool.false_eq_true, result_bind_ok, ↓reduceIte]
      have hsz64 : (Int64.size : Int) = 2 ^ 64 := rfl
      have hdiff : Int64.ofInt (hi : Int) - Int64.ofInt (lo : Int) = Int64.ofInt ((hi - lo : Nat) : Int) := by
        apply Int64.toInt_inj.mp
        rw [Int64.toInt_sub, hhi_to, hlo_to, int64_toInt_ofInt_nat (hi - lo) (by omega),
            Int.bmod_eq_of_le (by rw [hsz64]; unfold i64MaxInt at hsz; omega) (by rw [hsz64]; unfold i64MaxInt at hsz; omega)]
        omega
      rw [hdiff, i64Div_pos2 (hi - lo) (by omega)]
      simp only [result_bind_ok]
      let midNat : Nat := lo + (hi - lo) / 2
      have hmid_lt : midNat < hi := by dsimp only [midNat]; omega
      have hmid_le : lo ≤ midNat := by dsimp only [midNat]; omega
      have hmid_eq : Int64.ofInt (lo : Int) + Int64.ofInt (((hi - lo) / 2 : Nat) : Int) =
          Int64.ofInt (midNat : Int) := by
        apply Int64.toInt_inj.mp
        rw [Int64.toInt_add, hlo_to, int64_toInt_ofInt_nat ((hi - lo) / 2) (by omega),
            int64_toInt_ofInt_nat midNat (by omega),
            Int.bmod_eq_of_le (by rw [hsz64]; unfold i64MaxInt at hsz; omega) (by rw [hsz64]; unfold i64MaxInt at hsz; omega)]
        dsimp only [midNat]; omega
      rw [hmid_eq, sliceGet_ofInt_ok eh midNat (by omega) hsz]
      simp only [result_bind_ok]
      have hpow_succ : 2 ^ (f' + 1) = 2 * 2 ^ f' := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hcmp : eh[midNat]'(by omega) < h
      · simp only [hcmp, ↓reduceIte, result_bind_ok, result_pure]
        have hmid1 : Int64.ofInt (midNat : Int) + (1 : I64) = Int64.ofInt ((midNat + 1 : Nat) : Int) := by
          apply Int64.toInt_inj.mp
          rw [Int64.toInt_add, int64_toInt_ofInt_nat midNat (by omega),
              int64_toInt_ofInt_nat (midNat + 1) (by omega)]
          have h1 : (1 : I64).toInt = 1 := by decide
          rw [h1, Int.bmod_eq_of_le (by rw [hsz64]; unfold i64MaxInt at hsz; omega) (by rw [hsz64]; unfold i64MaxInt at hsz; omega)]
          omega
        rw [hmid1]
        apply ih (midNat + 1) hi (by omega) hhi (by dsimp only [midNat]; omega)
        · intro i hi_lt hi_sz
          have hle_mid : eh[i]'hi_sz ≤ eh[midNat]'(by omega) := hs i midNat hi_sz (by omega) (by omega)
          exact UInt64.lt_of_le_of_lt hle_mid hcmp
        · exact hright
      · simp only [hcmp, ↓reduceIte, result_bind_ok, result_pure]
        apply ih lo midNat hmid_le (by omega) (by dsimp only [midNat]; omega) hleft
        · intro j hj_ge hj_lt hlt_j
          have hle_j : eh[midNat]'(by omega) ≤ eh[j]'hj_lt := hs midNat j (by omega) hj_lt hj_ge
          exact hcmp (UInt64.lt_of_le_of_lt hle_j hlt_j)
    · have heq : lo = hi := by omega
      subst heq
      have hnotlt : ¬ (Int64.ofInt (lo : Int) < Int64.ofInt (lo : Int)) := by
        intro hlt'; have := Int64.lt_iff_toInt_lt.mp hlt'; omega
      have hlb : lo = lowerBound eh h := lowerBound_unique eh h hs lo hhi hleft hright
      rw [← hlb]
      simp [hnotlt, result_bind_ok, result_pure]

private theorem bandLookupSpec_freq_bound (band : Filter_Band_Cell) (h : U64) :
    (bandLookupSpec band h).2.1 ≤ 65534 := by
  unfold bandLookupSpec
  dsimp only
  by_cases hlo : lowerBound band.exact_hashes h < band.exact_hashes.size
  · simp only [hlo, ↓reduceDIte]
    by_cases heq : (band.exact_hashes[lowerBound band.exact_hashes h]'hlo == h) = true
    · simp only [heq, ↓reduceIte]
      by_cases hsz : band.exact_freqs.size = band.exact_hashes.size
      · simp only [hsz, ↓reduceDIte]
        by_cases hge : band.exact_freqs[lowerBound band.exact_hashes h]'(by omega) >= (65535 : U16)
        · simp only [hge, ↓reduceIte]; omega
        · simp only [hge, ↓reduceIte]
          have : ¬ ((65535 : U16).toNat ≤ (band.exact_freqs[lowerBound band.exact_hashes h]'(by omega)).toNat) :=
            fun hge' => hge (UInt16.le_iff_toNat_le.mpr hge')
          have h65 : (65535 : U16).toNat = 65535 := by decide
          omega
      · simp only [hsz, ↓reduceDIte]; omega
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [hlo, ↓reduceDIte]; omega

private theorem colLookupAux_step_bound (sk : Filter_Band_Sketch) (matched : Vector U8 32)
    (h : U64) (mi r : Nat) (found sat : Bool) (sum : Nat)
    (bl : Bool × Nat × Bool) (hfb : bl.2.1 ≤ 65534)
    (ih : ∀ f' s' st', (colLookupAux sk matched h (mi + 1) r f' s' st').2.1 ≤ s' + r * 65534) :
    (let (bf, bv, bsat) := bl
     if bf then
       colLookupAux sk matched h (mi + 1) r true (if bsat then sum else sum + bv) (sat || bsat)
     else
       colLookupAux sk matched h (mi + 1) r found sum sat).2.1 ≤ sum + (r + 1) * 65534 := by
  rcases bl with ⟨bf, bv, bsat⟩
  dsimp only at hfb ⊢
  cases bf
  · exact Nat.le_trans (ih found sum sat) (by omega)
  · cases bsat
    · exact Nat.le_trans (ih true (sum + bv) (sat || false)) (by omega)
    · exact Nat.le_trans (ih true sum (sat || true)) (by omega)

private theorem colLookupAux_sum_bound (sk : Filter_Band_Sketch) (matched : Vector U8 32) (h : U64) :
    ∀ (rem mi : Nat) (found : Bool) (sum : Nat) (sat : Bool),
      (colLookupAux sk matched h mi rem found sum sat).2.1 ≤ sum + rem * 65534 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; unfold colLookupAux; dsimp only; omega
  | succ r ih =>
    intro mi found sum sat
    unfold colLookupAux
    by_cases hmi : mi < 32
    · simp only [hmi, ↓reduceDIte]
      by_cases hbi : (matched[mi]'hmi).toNat < sk.bands.size
      · simp only [hbi, ↓reduceDIte]
        exact colLookupAux_step_bound sk matched h mi r found sat sum
          (bandLookupSpec (sk.bands[(matched[mi]'hmi).toNat]'hbi) h)
          (bandLookupSpec_freq_bound (sk.bands[(matched[mi]'hmi).toNat]'hbi) h)
          (fun f' s' st' => ih (mi + 1) f' s' st')
      · simp only [hbi, ↓reduceDIte]; omega
    · simp only [hmi, ↓reduceDIte]; omega

private theorem colLookupSpec_sum_bound (col : Filter_Band_Exact_Col) (h : U64) :
    (colLookupSpec col h).2.1 ≤ col.nm.toNat * 65534 ∧
    (colLookupSpec col h).2.1 ≤ 255 * 65534 := by
  have hnm : col.nm.toNat ≤ 255 := by have := col.nm.toNat_lt; omega
  unfold colLookupSpec
  cases hsk : col.sk with
  | none => dsimp only; omega
  | some sk =>
    dsimp only
    have h1 := colLookupAux_sum_bound sk col.matched h col.nm.toNat 0 false 0 false
    omega

private theorem rangeLoop_inner_col_eq (fuel : Nat) (col : Filter_Band_Exact_Col)
    (sk : Filter_Band_Sketch) (h : U64) (hfuel : 64 ≤ fuel)
    (hnm : col.nm.toNat ≤ 32) (hsk : col.sk = some sk)
    (hbands_sz : (sk.bands.size : Int) ≤ i64MaxInt)
    (hvalid : ∀ (mi : Nat) (_ : mi < col.nm.toNat) (hmi32 : mi < 32),
      let bi := (col.matched[mi]'hmi32).toNat
      ∃ hbi : bi < sk.bands.size,
        let b := sk.bands[bi]'hbi
        (b.exact_hashes.size : Int) ≤ i64MaxInt ∧
        (b.exact_freqs.size : Int) ≤ i64MaxInt ∧
        SortedU64 b.exact_hashes)
    (bounded : OdinBool) (cap n_ht : I64) :
    ∀ (rem mi : Nat) (found : OdinBool) (colSum : Nat) (colSat : OdinBool),
      mi + rem = col.nm.toNat →
      colSum ≤ mi * 65534 →
      rangeLoopNat (mi : Int) rem (bounded, cap, colSat, Int64.ofInt (colSum : Int), found, n_ht)
        (fun (mi_i : I64) (__bst_18 : OdinBool × I64 × OdinBool × I64 × OdinBool × I64) => (do
          let (__bst_18_bounded, __bst_18_cap, __bst_18_col_sat, __bst_18_col_sum, __bst_18_found, __bst_18_n_ht) := __bst_18
          let mut bounded : OdinBool := __bst_18_bounded
          let mut cap : I64 := __bst_18_cap
          let mut col_sat : OdinBool := __bst_18_col_sat
          let mut col_sum : I64 := __bst_18_col_sum
          let mut found : OdinBool := __bst_18_found
          let mut n_ht : I64 := __bst_18_n_ht
          let __init_19 : I64 := (u8ToI64 (← fixedGetI64 col.matched mi_i))
          let mut bi : I64 := __init_19
          if (bi >= (← sliceLen ((← derefMut col.sk).bands))) then do
            return LoopStep.ret ((Int64.ofInt i64MaxInt), false)
          let __roaddr_20 : Filter_Band_Cell := (← sliceGet ((← derefMut col.sk).bands) bi)
          let band : Option Filter_Band_Cell := some __roaddr_20
          let __init_21 : OdinSlice U64 := (← derefMut band).exact_hashes
          let mut eh : OdinSlice U64 := __init_21
          let __init_22 : I64 := (← sliceLen eh)
          let mut n : I64 := __init_22
          if (← (if (← (if (n == (0 : I64)) then pure true else (do pure (h < (← sliceGet eh (0 : I64)))))) then pure true else (do pure (h > (← sliceGet eh (n - (1 : I64))))))) then do
            return LoopStep.cont (bounded, cap, col_sat, col_sum, found, n_ht)
          let __init_23 : I64 := (0 : I64)
          let __init_24 : I64 := n
          let mut lo : I64 := __init_23
          let mut hi : I64 := __init_24
          match ← whileLoop fuel
            (fun (__cst_25 : I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) => do
              let (__cst_25_bi, __cst_25_bounded, __cst_25_cap, __cst_25_col_sat, __cst_25_col_sum, __cst_25_eh, __cst_25_found, __cst_25_hi, __cst_25_lo, __cst_25_n, __cst_25_n_ht) := __cst_25
              let _ := __cst_25_bi
              let _ := __cst_25_bounded
              let _ := __cst_25_cap
              let _ := __cst_25_col_sat
              let _ := __cst_25_col_sum
              let _ := __cst_25_eh
              let _ := __cst_25_found
              let hi : I64 := __cst_25_hi
              let lo : I64 := __cst_25_lo
              let _ := __cst_25_n
              let _ := __cst_25_n_ht
              pure (lo < hi))
            (fun (__bst_26 : I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) => do
              let (__bst_26_bi, __bst_26_bounded, __bst_26_cap, __bst_26_col_sat, __bst_26_col_sum, __bst_26_eh, __bst_26_found, __bst_26_hi, __bst_26_lo, __bst_26_n, __bst_26_n_ht) := __bst_26
              let mut bi : I64 := __bst_26_bi
              let mut bounded : OdinBool := __bst_26_bounded
              let mut cap : I64 := __bst_26_cap
              let mut col_sat : OdinBool := __bst_26_col_sat
              let mut col_sum : I64 := __bst_26_col_sum
              let mut eh : OdinSlice U64 := __bst_26_eh
              let mut found : OdinBool := __bst_26_found
              let mut hi : I64 := __bst_26_hi
              let mut lo : I64 := __bst_26_lo
              let mut n : I64 := __bst_26_n
              let mut n_ht : I64 := __bst_26_n_ht
              let __init_27 : I64 := (lo + (← i64Div (hi - lo) (2 : I64)))
              let mut mid : I64 := __init_27
              if ((← sliceGet eh mid) < h) then do
                let __asgn_28 : I64 := (mid + (1 : I64))
                lo := __asgn_28
              else do
                let __asgn_29 : I64 := mid
                hi := __asgn_29
              return LoopStep.cont (bi, bounded, cap, col_sat, col_sum, eh, found, hi, lo, n, n_ht))
            (bi, bounded, cap, col_sat, col_sum, eh, found, hi, lo, n, n_ht) with
          | .ret __lret_30 => return LoopStep.ret __lret_30
          | .done __ldone_31 => do
            let (__ldone_31_bi, __ldone_31_bounded, __ldone_31_cap, __ldone_31_col_sat, __ldone_31_col_sum, __ldone_31_eh, __ldone_31_found, __ldone_31_hi, __ldone_31_lo, __ldone_31_n, __ldone_31_n_ht) := __ldone_31
            bi := __ldone_31_bi
            bounded := __ldone_31_bounded
            cap := __ldone_31_cap
            col_sat := __ldone_31_col_sat
            col_sum := __ldone_31_col_sum
            eh := __ldone_31_eh
            found := __ldone_31_found
            hi := __ldone_31_hi
            lo := __ldone_31_lo
            n := __ldone_31_n
            n_ht := __ldone_31_n_ht
          if (← (if (lo < n) then (do pure ((← sliceGet eh lo) == h)) else pure false)) then do
            let __asgn_32 : OdinBool := true
            found := __asgn_32
            if ((← sliceLen (← derefMut band).exact_freqs) == n) then do
              let __init_33 : U16 := (← sliceGet (← derefMut band).exact_freqs lo)
              let mut v : U16 := __init_33
              if (v >= (65535 : U16)) then do
                let __asgn_34 : OdinBool := true
                col_sat := __asgn_34
              else do
                let __asgn_35 : I64 := (← uop_sat_add col_sum (u16ToI64 v))
                col_sum := __asgn_35
            else do
              let __asgn_36 : OdinBool := true
              col_sat := __asgn_36
          return LoopStep.cont (bounded, cap, col_sat, col_sum, found, n_ht) :
            Result (LoopStep (OdinBool × I64 × OdinBool × I64 × OdinBool × I64) (I64 × OdinBool)))) =
      let res := colLookupAux sk col.matched h mi rem found colSum colSat
      (.ok (.done (bounded, cap, res.2.2, Int64.ofInt (res.2.1 : Int), res.1, n_ht)) :
        Result (LoopOut (OdinBool × I64 × OdinBool × I64 × OdinBool × I64) (I64 × OdinBool))) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _; unfold rangeLoopNat colLookupAux; rfl
  | succ r ih =>
    intro mi found colSum colSat hsum hcsum
    have hmi_lt : mi < col.nm.toNat := by omega
    have hmi32 : mi < 32 := by omega
    rcases hvalid mi hmi_lt hmi32 with ⟨hbi, heh_sz, hef_sz, hsorted⟩
    let band := sk.bands[(col.matched[mi]'hmi32).toNat]'hbi
    have heh_sz' : (band.exact_hashes.size : Int) ≤ i64MaxInt := heh_sz
    have hef_sz' : (band.exact_freqs.size : Int) ≤ i64MaxInt := hef_sz
    have hsorted' : SortedU64 band.exact_hashes := hsorted
    unfold colLookupAux
    simp only [hmi32, hbi, ↓reduceDIte]
    have hstep_done :
        ((do
          let __init_19 : I64 := (u8ToI64 (← fixedGetI64 col.matched (Int64.ofInt (mi : Int))))
          let mut bi : I64 := __init_19
          if (bi >= (← sliceLen ((← derefMut col.sk).bands))) then do
            return LoopStep.ret ((Int64.ofInt i64MaxInt), false)
          let __roaddr_20 : Filter_Band_Cell := (← sliceGet ((← derefMut col.sk).bands) bi)
          let band' : Option Filter_Band_Cell := some __roaddr_20
          let __init_21 : OdinSlice U64 := (← derefMut band').exact_hashes
          let mut eh' : OdinSlice U64 := __init_21
          let __init_22 : I64 := (← sliceLen eh')
          let mut n : I64 := __init_22
          if (← (if (← (if (n == (0 : I64)) then pure true else (do pure (h < (← sliceGet eh' (0 : I64)))))) then pure true else (do pure (h > (← sliceGet eh' (n - (1 : I64))))))) then do
            return LoopStep.cont (bounded, cap, colSat, Int64.ofInt (colSum : Int), found, n_ht)
          let __init_23 : I64 := (0 : I64)
          let __init_24 : I64 := n
          let mut lo : I64 := __init_23
          let mut hi : I64 := __init_24
          match ← whileLoop fuel
            (fun (__cst_25 : I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) => do
              let (_, _, _, _, _, _, _, __cst_25_hi, __cst_25_lo, _, _) := __cst_25
              pure (__cst_25_lo < __cst_25_hi))
            (fun (__bst_26 : I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) => do
              let (__bst_26_bi, __bst_26_bounded, __bst_26_cap, __bst_26_col_sat, __bst_26_col_sum, __bst_26_eh, __bst_26_found, __bst_26_hi, __bst_26_lo, __bst_26_n, __bst_26_n_ht) := __bst_26
              let mut bi : I64 := __bst_26_bi
              let mut bounded : OdinBool := __bst_26_bounded
              let mut cap : I64 := __bst_26_cap
              let mut col_sat : OdinBool := __bst_26_col_sat
              let mut col_sum : I64 := __bst_26_col_sum
              let mut eh : OdinSlice U64 := __bst_26_eh
              let mut found : OdinBool := __bst_26_found
              let mut hi : I64 := __bst_26_hi
              let mut lo : I64 := __bst_26_lo
              let mut n : I64 := __bst_26_n
              let mut n_ht : I64 := __bst_26_n_ht
              let __init_27 : I64 := (lo + (← i64Div (hi - lo) (2 : I64)))
              let mut mid : I64 := __init_27
              if ((← sliceGet eh mid) < h) then do
                let __asgn_28 : I64 := (mid + (1 : I64))
                lo := __asgn_28
              else do
                let __asgn_29 : I64 := mid
                hi := __asgn_29
              return LoopStep.cont (bi, bounded, cap, col_sat, col_sum, eh, found, hi, lo, n, n_ht))
            (bi, bounded, cap, colSat, Int64.ofInt (colSum : Int), eh', found, hi, lo, n, n_ht) with
          | .ret __lret_30 => return LoopStep.ret __lret_30
          | .done __ldone_31 => do
            let (__ldone_31_bi, __ldone_31_bounded, __ldone_31_cap, __ldone_31_col_sat, __ldone_31_col_sum, __ldone_31_eh, __ldone_31_found, __ldone_31_hi, __ldone_31_lo, __ldone_31_n, __ldone_31_n_ht) := __ldone_31
            bi := __ldone_31_bi
            let mut bounded' : OdinBool := __ldone_31_bounded
            let mut cap' : I64 := __ldone_31_cap
            let mut col_sat' : OdinBool := __ldone_31_col_sat
            let mut col_sum' : I64 := __ldone_31_col_sum
            eh' := __ldone_31_eh
            let mut found' : OdinBool := __ldone_31_found
            hi := __ldone_31_hi
            lo := __ldone_31_lo
            n := __ldone_31_n
            let mut n_ht' : I64 := __ldone_31_n_ht
            if (← (if (lo < n) then (do pure ((← sliceGet eh' lo) == h)) else pure false)) then do
              let __asgn_32 : OdinBool := true
              found' := __asgn_32
              if ((← sliceLen (← derefMut band').exact_freqs) == n) then do
                let __init_33 : U16 := (← sliceGet (← derefMut band').exact_freqs lo)
                let mut v : U16 := __init_33
                if (v >= (65535 : U16)) then do
                  let __asgn_34 : OdinBool := true
                  col_sat' := __asgn_34
                else do
                  let __asgn_35 : I64 := (← uop_sat_add col_sum' (u16ToI64 v))
                  col_sum' := __asgn_35
              else do
                let __asgn_36 : OdinBool := true
                col_sat' := __asgn_36
            return LoopStep.cont (bounded', cap', col_sat', col_sum', found', n_ht')) :
          Result (LoopStep (OdinBool × I64 × OdinBool × I64 × OdinBool × I64) (I64 × OdinBool))) =
        let (bf, bv, bsat) := bandLookupSpec band h
        .ok (.cont (bounded, cap, if bf then (colSat || bsat) else colSat,
          Int64.ofInt ((if bf then (if bsat then colSum else colSum + bv) else colSum : Nat) : Int),
          if bf then true else found, n_ht)) := by
      simp only [hsk, derefMut, result_bind_ok]
      rw [fixedGetI64_ofInt_ok col.matched mi hmi32 (by unfold i64MaxInt; omega)]
      simp only [result_bind_ok, u8ToI64_eq]
      rw [sliceLen_ok sk.bands hbands_sz]
      simp only [result_bind_ok]
      have hbi_not_ge : ¬ (Int64.ofInt ((col.matched[mi]'hmi32).toNat : Int) >= Int64.ofInt (sk.bands.size : Int)) := by
        intro hge
        have hle := Int64.le_iff_toInt_le.mp hge
        rw [int64_toInt_ofInt_nat sk.bands.size hbands_sz, int64_toInt_ofInt_nat _ (by omega)] at hle
        omega
      simp only [hbi_not_ge, ↓reduceIte]
      rw [sliceGet_ofInt_ok sk.bands (col.matched[mi]'hmi32).toNat hbi hbands_sz]
      simp only [result_bind_ok, derefMut]
      change (do
        let __init_21 : OdinSlice U64 := band.exact_hashes
        let mut eh' : OdinSlice U64 := __init_21
        let __init_22 : I64 := (← sliceLen eh')
        let mut n : I64 := __init_22
        if (← (if (← (if (n == (0 : I64)) then pure true else (do pure (h < (← sliceGet eh' (0 : I64)))))) then pure true else (do pure (h > (← sliceGet eh' (n - (1 : I64))))))) then do
          return LoopStep.cont (bounded, cap, colSat, Int64.ofInt (colSum : Int), found, n_ht)
        let __init_23 : I64 := (0 : I64)
        let __init_24 : I64 := n
        let mut lo : I64 := __init_23
        let mut hi : I64 := __init_24
        match ← whileLoop fuel
          (fun (__cst_25 : I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) => do
            let (_, _, _, _, _, _, _, __cst_25_hi, __cst_25_lo, _, _) := __cst_25
            pure (__cst_25_lo < __cst_25_hi))
          (fun (__bst_26 : I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) => do
            let (__bst_26_bi, __bst_26_bounded, __bst_26_cap, __bst_26_col_sat, __bst_26_col_sum, __bst_26_eh, __bst_26_found, __bst_26_hi, __bst_26_lo, __bst_26_n, __bst_26_n_ht) := __bst_26
            let mut bi : I64 := __bst_26_bi
            let mut bounded : OdinBool := __bst_26_bounded
            let mut cap : I64 := __bst_26_cap
            let mut col_sat : OdinBool := __bst_26_col_sat
            let mut col_sum : I64 := __bst_26_col_sum
            let mut eh : OdinSlice U64 := __bst_26_eh
            let mut found : OdinBool := __bst_26_found
            let mut hi : I64 := __bst_26_hi
            let mut lo : I64 := __bst_26_lo
            let mut n : I64 := __bst_26_n
            let mut n_ht : I64 := __bst_26_n_ht
            let __init_27 : I64 := (lo + (← i64Div (hi - lo) (2 : I64)))
            let mut mid : I64 := __init_27
            if ((← sliceGet eh mid) < h) then do
              let __asgn_28 : I64 := (mid + (1 : I64))
              lo := __asgn_28
            else do
              let __asgn_29 : I64 := mid
              hi := __asgn_29
            return LoopStep.cont (bi, bounded, cap, col_sat, col_sum, eh, found, hi, lo, n, n_ht))
          (Int64.ofInt ((col.matched[mi]'hmi32).toNat : Int), bounded, cap, colSat, Int64.ofInt (colSum : Int), eh', found, hi, lo, n, n_ht) with
        | .ret __lret_30 => return LoopStep.ret __lret_30
        | .done __ldone_31 => do
          let (_, __ldone_31_bounded, __ldone_31_cap, __ldone_31_col_sat, __ldone_31_col_sum, __ldone_31_eh, __ldone_31_found, __ldone_31_hi, __ldone_31_lo, __ldone_31_n, __ldone_31_n_ht) := __ldone_31
          let mut bounded' : OdinBool := __ldone_31_bounded
          let mut cap' : I64 := __ldone_31_cap
          let mut col_sat' : OdinBool := __ldone_31_col_sat
          let mut col_sum' : I64 := __ldone_31_col_sum
          eh' := __ldone_31_eh
          let mut found' : OdinBool := __ldone_31_found
          hi := __ldone_31_hi
          lo := __ldone_31_lo
          n := __ldone_31_n
          let mut n_ht' : I64 := __ldone_31_n_ht
          if (← (if (lo < n) then (do pure ((← sliceGet eh' lo) == h)) else pure false)) then do
            let __asgn_32 : OdinBool := true
            found' := __asgn_32
            if ((← sliceLen band.exact_freqs) == n) then do
              let __init_33 : U16 := (← sliceGet band.exact_freqs lo)
              let mut v : U16 := __init_33
              if (v >= (65535 : U16)) then do
                let __asgn_34 : OdinBool := true
                col_sat' := __asgn_34
              else do
                let __asgn_35 : I64 := (← uop_sat_add col_sum' (u16ToI64 v))
                col_sum' := __asgn_35
            else do
              let __asgn_36 : OdinBool := true
              col_sat' := __asgn_36
          return LoopStep.cont (bounded', cap', col_sat', col_sum', found', n_ht') :
            Result (LoopStep (OdinBool × I64 × OdinBool × I64 × OdinBool × I64) (I64 × OdinBool))) = _
      dsimp only
      rw [sliceLen_ok band.exact_hashes heh_sz']
      simp only [result_bind_ok]
      by_cases h0 : band.exact_hashes.size = 0
      · have heq0 : (Int64.ofInt (band.exact_hashes.size : Int) == (0 : I64)) = true := by rw [h0]; rfl
        have hspec : bandLookupSpec band h = (false, 0, false) := by
          unfold bandLookupSpec; simp [h0]
        simp [heq0, hspec, result_bind_ok, result_pure]
      · have hpos : 0 < band.exact_hashes.size := by omega
        have hne0 : (Int64.ofInt (band.exact_hashes.size : Int) == (0 : I64)) = false := by
          apply Bool.eq_false_iff.mpr
          intro heq
          have hto := congrArg Int64.toInt (beq_iff_eq.mp heq)
          rw [int64_toInt_ofInt_nat band.exact_hashes.size heh_sz'] at hto
          have h0to : (0 : I64).toInt = 0 := by decide
          omega
        have hget0 : sliceGet band.exact_hashes (0 : I64) = .ok (band.exact_hashes[0]'hpos) := by
          rw [show (0 : I64) = Int64.ofInt 0 by decide]
          exact sliceGet_ofInt_ok band.exact_hashes 0 hpos heh_sz'
        have hsub1 : Int64.ofInt (band.exact_hashes.size : Int) - (1 : I64) =
            Int64.ofInt ((band.exact_hashes.size - 1 : Nat) : Int) := by
          apply Int64.toInt_inj.mp
          rw [Int64.toInt_sub, int64_toInt_ofInt_nat band.exact_hashes.size heh_sz',
              int64_toInt_ofInt_nat (band.exact_hashes.size - 1) (by omega)]
          have h1 : (1 : I64).toInt = 1 := by decide
          have hsz' : (Int64.size : Int) = 2 ^ 64 := rfl
          rw [h1, Int.bmod_eq_of_le (by rw [hsz']; unfold i64MaxInt at heh_sz'; omega) (by rw [hsz']; unfold i64MaxInt at heh_sz'; omega)]
          omega
        have hgetlast : sliceGet band.exact_hashes (Int64.ofInt (band.exact_hashes.size : Int) - (1 : I64)) =
            .ok (band.exact_hashes[band.exact_hashes.size - 1]'(by omega)) := by
          rw [hsub1]
          exact sliceGet_ofInt_ok band.exact_hashes (band.exact_hashes.size - 1) (by omega) heh_sz'
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, hget0, hgetlast, result_bind_ok]
        by_cases hlt0 : h < band.exact_hashes[0]'hpos
        · have hlb0 : lowerBound band.exact_hashes h = 0 := by
            symm; apply lowerBound_unique band.exact_hashes h hsorted' 0 (by omega) (by intro _ hi _; omega)
            intro j _ hj hltj
            have hle := hsorted' 0 j hpos hj (by omega)
            exact absurd (UInt64.lt_of_le_of_lt hle hltj) (by
              intro h'; exact absurd (UInt64.lt_trans h' hlt0) (UInt64.lt_irrefl _))
          have hneq : (band.exact_hashes[0]'hpos == h) = false :=
            Bool.eq_false_iff.mpr (fun heq => by rw [beq_iff_eq.mp heq] at hlt0; exact UInt64.lt_irrefl h hlt0)
          have hspec : bandLookupSpec band h = (false, 0, false) := by
            unfold bandLookupSpec; simp [hlb0, hpos, hneq]
          simp [hlt0, hspec, result_bind_ok, result_pure]
        · by_cases hgtlast : h > band.exact_hashes[band.exact_hashes.size - 1]'(by omega)
          · have hlb_end : lowerBound band.exact_hashes h = band.exact_hashes.size := by
              symm; apply lowerBound_unique band.exact_hashes h hsorted' band.exact_hashes.size (Nat.le_refl _)
              · intro i hi hi_sz
                have hle := hsorted' i (band.exact_hashes.size - 1) hi_sz (by omega) (by omega)
                exact UInt64.lt_of_le_of_lt hle hgtlast
              · intro j hj1 hj2; omega
            have hspec : bandLookupSpec band h = (false, 0, false) := by
              unfold bandLookupSpec; simp [hlb_end]
            simp [hlt0, hgtlast, hspec, result_bind_ok, result_pure]
          · simp only [hlt0, hgtlast, decide_false, Bool.false_eq_true, ↓reduceIte,
              show (pure false : Result OdinBool) = .ok false from rfl, result_bind_ok]
            have hpow : band.exact_hashes.size - 0 < 2 ^ (fuel - 1) := by
              have h63 : 2 ^ 63 ≤ 2 ^ (fuel - 1) := Nat.pow_le_pow_right (by omega) (by omega)
              have hmax : i64MaxInt = 9223372036854775807 := by decide
              have h263 : 2 ^ 63 = 9223372036854775808 := by decide
              omega
            have hfuel_eq : fuel = (fuel - 1) + 1 := by omega
            have hbs := bsearch_whileLoop_exact (ρ := I64 × OdinBool) band.exact_hashes h heh_sz' hsorted'
              (Int64.ofInt ((col.matched[mi]'hmi32).toNat : Int)) bounded cap colSat (Int64.ofInt (colSum : Int)) found n_ht
              (fuel - 1) 0 band.exact_hashes.size (by omega) (Nat.le_refl _) hpow
              (by intro _ hi _; omega) (by intro _ hj1 hj2; omega)
            rw [← hfuel_eq] at hbs
            rw [show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) by decide]
            erw [hbs]
            simp only [result_bind_ok]
            have ⟨_, hlb_le, _, _⟩ := lowerBoundAux_spec band.exact_hashes h band.exact_hashes.size 0
              (Nat.zero_add band.exact_hashes.size) (by intro _ hi _; omega)
            have hlb_le' : lowerBound band.exact_hashes h ≤ band.exact_hashes.size := hlb_le
            have hlb_to := int64_toInt_ofInt_nat (lowerBound band.exact_hashes h) (by omega)
            have hsz_to := int64_toInt_ofInt_nat band.exact_hashes.size heh_sz'
            have hlb_lt_iff : (Int64.ofInt (lowerBound band.exact_hashes h : Int) < Int64.ofInt (band.exact_hashes.size : Int)) ↔
                lowerBound band.exact_hashes h < band.exact_hashes.size := by
              rw [Int64.lt_iff_toInt_lt, hlb_to, hsz_to]; omega
            unfold bandLookupSpec
            by_cases hlb_lt : lowerBound band.exact_hashes h < band.exact_hashes.size
            · have hlt_i : Int64.ofInt (lowerBound band.exact_hashes h : Int) < Int64.ofInt (band.exact_hashes.size : Int) := hlb_lt_iff.mpr hlb_lt
              simp only [hlt_i, decide_true, ↓reduceIte, hlb_lt, ↓reduceDIte]
              rw [sliceGet_ofInt_ok band.exact_hashes (lowerBound band.exact_hashes h) hlb_lt heh_sz']
              simp only [result_bind_ok, result_pure]
              by_cases heq_h : (band.exact_hashes[lowerBound band.exact_hashes h]'hlb_lt == h) = true
              · simp only [heq_h, ↓reduceIte]
                rw [sliceLen_ok band.exact_freqs hef_sz']
                simp only [result_bind_ok]
                have hsz_eq_iff : (Int64.ofInt (band.exact_freqs.size : Int) == Int64.ofInt (band.exact_hashes.size : Int)) = true ↔
                    band.exact_freqs.size = band.exact_hashes.size := by
                  rw [beq_iff_eq]
                  constructor
                  · intro heq
                    have hto := congrArg Int64.toInt heq
                    rw [int64_toInt_ofInt_nat band.exact_freqs.size hef_sz', hsz_to] at hto
                    omega
                  · intro heq; rw [heq]
                by_cases hf_eq : band.exact_freqs.size = band.exact_hashes.size
                · have hbeq_t : (Int64.ofInt (band.exact_freqs.size : Int) == Int64.ofInt (band.exact_hashes.size : Int)) = true :=
                    hsz_eq_iff.mpr hf_eq
                  simp only [hbeq_t, ↓reduceIte, hf_eq, ↓reduceDIte]
                  rw [sliceGet_ofInt_ok band.exact_freqs (lowerBound band.exact_hashes h) (by omega) hef_sz']
                  simp only [result_bind_ok]
                  by_cases hvsat : band.exact_freqs[lowerBound band.exact_hashes h]'(by omega) >= (65535 : U16)
                  · simp only [hvsat, beq_self_eq_true, ↓reduceIte, Bool.or_true, result_pure]
                  · simp only [hvsat, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
                    have hv_lt : (band.exact_freqs[lowerBound band.exact_hashes h]'(by omega)).toNat ≤ 65534 := by
                      have h65 : (65535 : U16).toNat = 65535 := by decide
                      have : ¬ ((65535 : U16).toNat ≤ (band.exact_freqs[lowerBound band.exact_hashes h]'(by omega)).toNat) :=
                        fun hge => hvsat (UInt16.le_iff_toNat_le.mpr hge)
                      omega
                    rw [u16ToI64_eq _, uop_sat_add_nat_no_sat colSum _ (by unfold i64MaxInt; omega)]
                    simp only [result_bind_ok, result_pure]
                · have hbeq_f : (Int64.ofInt (band.exact_freqs.size : Int) == Int64.ofInt (band.exact_hashes.size : Int)) = false :=
                    Bool.eq_false_iff.mpr (fun ht => hf_eq (hsz_eq_iff.mp ht))
                  simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte, hf_eq, ↓reduceDIte, Bool.or_true]
              · simp only [heq_h, Bool.false_eq_true, ↓reduceIte]
            · have hlt_f : ¬ (Int64.ofInt (lowerBound band.exact_hashes h : Int) < Int64.ofInt (band.exact_hashes.size : Int)) :=
                fun ht => hlb_lt (hlb_lt_iff.mp ht)
              simp only [hlt_f, Bool.false_eq_true, ↓reduceIte, hlb_lt, ↓reduceDIte, result_bind_ok, result_pure]
    rw [rangeLoopNat_step_cont _ _ _ _ _ hstep_done]
    have hfb := bandLookupSpec_freq_bound band h
    have hcast : ((mi : Int) + 1) = ((mi + 1 : Nat) : Int) := by omega
    rw [hcast]
    have hfinish : ∀ (body : I64 → (OdinBool × I64 × OdinBool × I64 × OdinBool × I64) →
          Result (LoopStep (OdinBool × I64 × OdinBool × I64 × OdinBool × I64) (I64 × OdinBool)))
        (hih : ∀ (f' : OdinBool) (s' : Nat) (st' : OdinBool), s' ≤ (mi + 1) * 65534 →
          rangeLoopNat ((mi + 1 : Nat) : Int) r (bounded, cap, st', Int64.ofInt (s' : Int), f', n_ht) body =
            let res := colLookupAux sk col.matched h (mi + 1) r f' s' st'
            .ok (.done (bounded, cap, res.2.2, Int64.ofInt (res.2.1 : Int), res.1, n_ht)))
        (bl : Bool × Nat × Bool), bl.2.1 ≤ 65534 →
        rangeLoopNat ((mi + 1 : Nat) : Int) r
          (bounded, cap, if bl.1 then (colSat || bl.2.2) else colSat,
           Int64.ofInt ((if bl.1 then (if bl.2.2 then colSum else colSum + bl.2.1) else colSum : Nat) : Int),
           if bl.1 then true else found, n_ht) body =
        let res :=
          let (bf, bv, bsat) := bl
          if bf then
            colLookupAux sk col.matched h (mi + 1) r true (if bsat then colSum else colSum + bv) (colSat || bsat)
          else
            colLookupAux sk col.matched h (mi + 1) r found colSum colSat
        .ok (.done (bounded, cap, res.2.2, Int64.ofInt (res.2.1 : Int), res.1, n_ht)) := by
      intro body hih
      rintro ⟨bf, bv, bsat⟩ hbv
      cases bf
      · exact hih found colSum colSat (Nat.le_trans hcsum (Nat.mul_le_mul_right 65534 (Nat.le_succ mi)))
      · cases bsat
        · exact hih true (colSum + bv) (colSat || false) (by rw [Nat.succ_mul]; exact Nat.add_le_add hcsum hbv)
        · exact hih true colSum (colSat || true) (Nat.le_trans hcsum (Nat.mul_le_mul_right 65534 (Nat.le_succ mi)))
    exact hfinish _ (fun f' s' st' hs' => ih (mi + 1) f' s' st' (by omega) hs') (bandLookupSpec band h) hfb

private theorem exactColsSpecAux_missing_col (cols : Vector Filter_Band_Exact_Col 8) (h : U64) :
    ∀ (rem ci : Nat) (cap : Int) (bounded : Bool),
      ci + rem ≤ 8 →
      (∃ j, ci ≤ j ∧ j < ci + rem ∧ ∃ hj : j < 8, (colLookupSpec (cols[j]'hj) h).1 = false) →
      exactColsSpecAux cols h ci rem cap bounded = (0, true) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ ⟨_, _, _, _, _⟩; omega
  | succ r ih =>
    intro ci cap bounded hle ⟨j, hge, hlt, hj, hmiss⟩
    unfold exactColsSpecAux
    have hci : ci < 8 := by omega
    simp only [hci, ↓reduceDIte]
    by_cases hcur : (colLookupSpec (cols[ci]'hci) h).1 = false
    · simp [hcur]
    · have hne : j ≠ ci := by intro heq; subst heq; exact hcur hmiss
      have ht : (colLookupSpec (cols[ci]'hci) h).1 = true := by
        cases h0 : (colLookupSpec (cols[ci]'hci) h).1 <;> simp_all
      simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ih (ci + 1) _ true (by omega) ⟨j, by omega, by omega, hj, hmiss⟩
      · exact ih (ci + 1) cap bounded (by omega) ⟨j, by omega, by omega, hj, hmiss⟩

private theorem exactColsSpecAux_min_bound (cols : Vector Filter_Band_Exact_Col 8) (h : U64) :
    ∀ (rem ci : Nat) (cap : Int) (bounded : Bool),
      ci + rem ≤ 8 →
      (∀ j, ci ≤ j → j < ci + rem → ∀ hj : j < 8, (colLookupSpec (cols[j]'hj) h).1 = true) →
      (exactColsSpecAux cols h ci rem cap bounded).1 ≤ cap ∧
      (∀ j, ci ≤ j → j < ci + rem → ∀ hj : j < 8,
        (colLookupSpec (cols[j]'hj) h).2.2 = false →
        (exactColsSpecAux cols h ci rem cap bounded).1 ≤ ((colLookupSpec (cols[j]'hj) h).2.1 : Int)) ∧
      ((bounded = true ∨ ∃ j, ci ≤ j ∧ j < ci + rem ∧ ∃ hj : j < 8,
          (colLookupSpec (cols[j]'hj) h).2.2 = false ∧ ((colLookupSpec (cols[j]'hj) h).2.1 : Int) < cap) →
        (exactColsSpecAux cols h ci rem cap bounded).2 = true) := by
  intro rem
  induction rem with
  | zero =>
    intro ci cap bounded _ _
    unfold exactColsSpecAux
    refine ⟨Int.le_refl _, fun _ _ _ _ _ => by omega, ?_⟩
    rintro (hb | ⟨_, _, _, _, _⟩)
    · exact hb
    · omega
  | succ r ih =>
    intro ci cap bounded hle hall
    unfold exactColsSpecAux
    have hci : ci < 8 := by omega
    have hfound := hall ci (Nat.le_refl _) (by omega) hci
    simp only [hci, ↓reduceDIte, hfound, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hall' : ∀ j, ci + 1 ≤ j → j < ci + 1 + r → ∀ hj : j < 8, (colLookupSpec (cols[j]'hj) h).1 = true :=
      fun j h1 h2 hj => hall j (by omega) (by omega) hj
    by_cases hupd : (!(colLookupSpec (cols[ci]'hci) h).2.2 && decide (((colLookupSpec (cols[ci]'hci) h).2.1 : Int) < cap)) = true
    · simp only [hupd, ↓reduceIte]
      have hupd' : (colLookupSpec (cols[ci]'hci) h).2.2 = false ∧ ((colLookupSpec (cols[ci]'hci) h).2.1 : Int) < cap := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hupd; exact hupd
      have ⟨h1, h2, h3⟩ := ih (ci + 1) ((colLookupSpec (cols[ci]'hci) h).2.1 : Int) true (by omega) hall'
      refine ⟨Int.le_trans h1 (Int.le_of_lt hupd'.2), ?_, fun _ => h3 (Or.inl rfl)⟩
      intro j hge hlt hj hns
      by_cases heq : j = ci
      · subst heq; exact h1
      · exact h2 j (by omega) (by omega) hj hns
    · simp only [hupd, Bool.false_eq_true, ↓reduceIte]
      have ⟨h1, h2, h3⟩ := ih (ci + 1) cap bounded (by omega) hall'
      refine ⟨h1, ?_, ?_⟩
      · intro j hge hlt hj hns
        by_cases heq : j = ci
        · subst heq
          have hge_cap : cap ≤ ((colLookupSpec (cols[j]'hj) h).2.1 : Int) := by
            apply Classical.byContradiction
            intro hlt_c
            have : (!(colLookupSpec (cols[j]'hj) h).2.2 && decide (((colLookupSpec (cols[j]'hj) h).2.1 : Int) < cap)) = true := by
              simp [hns]; omega
            exact hupd this
          omega
        · exact h2 j (by omega) (by omega) hj hns
      · rintro (hb | ⟨j, hge, hlt, hj, hns, hlt_c⟩)
        · exact h3 (Or.inl hb)
        · by_cases heq : j = ci
          · subst heq
            have : (!(colLookupSpec (cols[j]'hj) h).2.2 && decide (((colLookupSpec (cols[j]'hj) h).2.1 : Int) < cap)) = true := by
              simp [hns]; omega
            exact absurd this hupd
          · exact h3 (Or.inr ⟨j, by omega, by omega, hj, hns, hlt_c⟩)

/-- Exactness, UB-freedom, no-saturation of `col_sum`, and conjunction soundness of
`filter_exact_freq` and `filter_exact_has` on all well-formed `Filter_Exact_Set` inputs. -/
theorem filter_exact_freq_and_has_exact_and_no_sat
    (fuel : Nat) (es : Filter_Exact_Set) (h : U64)
    (hvalid : ValidExactSet es) (hpk0 : es.pk_ht.size = 0)
    (htm : !es.has_tail_mask ∨ tailMaskAccepts es.tail_mask h = true)
    (hfuel : 64 ≤ fuel) :
    filter_exact_freq fuel (some es) h =
      .ok (Int64.ofInt (exactColsSpec es h).1, (exactColsSpec es h).2) ∧
    filter_exact_has fuel (some es) h =
      .ok (!(exactColsSpec es h).2 || (exactColsSpec es h).1 > 0) ∧
    (∀ (ci : Nat) (_ : ci < es.n_cols.toInt.toNat) (hci8 : ci < 8),
      (colLookupSpec (es.cols[ci]'hci8) h).2.1 ≤ 255 * 65534 ∧
      ((colLookupSpec (es.cols[ci]'hci8) h).2.1 : Int) < i64MaxInt) ∧
    ((∃ ci, ci < es.n_cols.toInt.toNat ∧ ∃ hci8 : ci < 8, (colLookupSpec (es.cols[ci]'hci8) h).1 = false) →
      exactColsSpec es h = (0, true)) ∧
    ((∀ ci, ci < es.n_cols.toInt.toNat → ∀ hci8 : ci < 8, (colLookupSpec (es.cols[ci]'hci8) h).1 = true) →
      (∀ ci, ci < es.n_cols.toInt.toNat → ∀ hci8 : ci < 8,
        (colLookupSpec (es.cols[ci]'hci8) h).2.2 = false →
        (exactColsSpec es h).1 ≤ ((colLookupSpec (es.cols[ci]'hci8) h).2.1 : Int)) ∧
      ((∃ ci, ci < es.n_cols.toInt.toNat ∧ ∃ hci8 : ci < 8, (colLookupSpec (es.cols[ci]'hci8) h).2.2 = false) →
        (exactColsSpec es h).2 = true)) := by
  classical
  rcases hvalid with ⟨hnc_lo, hnc_hi, _, hcols_valid⟩
  have hnc_f := @n_cols_guard_false (I64 × OdinBool) es hnc_lo hnc_hi
  have hlen0 : sliceLen es.pk_ht = .ok (0 : I64) := by
    rw [sliceLen_ok es.pk_ht (by rw [hpk0]; unfold i64MaxInt; omega), hpk0]; rfl
  have hgt0 : ¬ ((0 : I64) > (0 : I64)) := by decide
  have houter :
      ∀ (rem ci : Nat) (cap : Int) (bounded : OdinBool),
        ci + rem = es.n_cols.toInt.toNat →
        0 ≤ cap → cap ≤ i64MaxInt →
        rangeLoopNat (ci : Int) rem (bounded, Int64.ofInt cap, (0 : I64))
          (fun (ci_i : I64) (__bst_12 : OdinBool × I64 × I64) => (do
            let (__bst_12_bounded, __bst_12_cap, __bst_12_n_ht) := __bst_12
            let mut bounded : OdinBool := __bst_12_bounded
            let mut cap : I64 := __bst_12_cap
            let mut n_ht : I64 := __bst_12_n_ht
            let __roaddr_13 : Filter_Band_Exact_Col := (← fixedGetI64 es.cols ci_i)
            let col : Option Filter_Band_Exact_Col := some __roaddr_13
            if (← (if ((← derefMut col).sk).isNone then pure true else (do pure (u8ToI64 (← derefMut col).nm > (32 : I64))))) then do
              return LoopStep.ret ((Int64.ofInt i64MaxInt), false)
            let mut found : OdinBool := false
            let mut col_sum : I64 := (0 : I64)
            let mut col_sat : OdinBool := false
            match ← rangeLoop (0 : I64) (u8ToI64 (← derefMut col).nm) (bounded, cap, col_sat, col_sum, found, n_ht)
              (fun (mi : I64) (__bst_18 : OdinBool × I64 × OdinBool × I64 × OdinBool × I64) => do
                let (__bst_18_bounded, __bst_18_cap, __bst_18_col_sat, __bst_18_col_sum, __bst_18_found, __bst_18_n_ht) := __bst_18
                let mut bounded : OdinBool := __bst_18_bounded
                let mut cap : I64 := __bst_18_cap
                let mut col_sat : OdinBool := __bst_18_col_sat
                let mut col_sum : I64 := __bst_18_col_sum
                let mut found : OdinBool := __bst_18_found
                let mut n_ht : I64 := __bst_18_n_ht
                let __init_19 : I64 := (u8ToI64 (← fixedGetI64 ((← derefMut col).matched) mi))
                let mut bi : I64 := __init_19
                if (bi >= (← sliceLen ((← derefMut ((← derefMut col).sk)).bands))) then do
                  return LoopStep.ret ((Int64.ofInt i64MaxInt), false)
                let __roaddr_20 : Filter_Band_Cell := (← sliceGet ((← derefMut ((← derefMut col).sk)).bands) bi)
                let band : Option Filter_Band_Cell := some __roaddr_20
                let __init_21 : OdinSlice U64 := (← derefMut band).exact_hashes
                let mut eh : OdinSlice U64 := __init_21
                let __init_22 : I64 := (← sliceLen eh)
                let mut n : I64 := __init_22
                if (← (if (← (if (n == (0 : I64)) then pure true else (do pure (h < (← sliceGet eh (0 : I64)))))) then pure true else (do pure (h > (← sliceGet eh (n - (1 : I64))))))) then do
                  return LoopStep.cont (bounded, cap, col_sat, col_sum, found, n_ht)
                let __init_23 : I64 := (0 : I64)
                let __init_24 : I64 := n
                let mut lo : I64 := __init_23
                let mut hi : I64 := __init_24
                match ← whileLoop fuel
                  (fun (__cst_25 : I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) => do
                    let (_, _, _, _, _, _, _, __cst_25_hi, __cst_25_lo, _, _) := __cst_25
                    pure (__cst_25_lo < __cst_25_hi))
                  (fun (__bst_26 : I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) => do
                    let (__bst_26_bi, __bst_26_bounded, __bst_26_cap, __bst_26_col_sat, __bst_26_col_sum, __bst_26_eh, __bst_26_found, __bst_26_hi, __bst_26_lo, __bst_26_n, __bst_26_n_ht) := __bst_26
                    let mut bi : I64 := __bst_26_bi
                    let mut bounded : OdinBool := __bst_26_bounded
                    let mut cap : I64 := __bst_26_cap
                    let mut col_sat : OdinBool := __bst_26_col_sat
                    let mut col_sum : I64 := __bst_26_col_sum
                    let mut eh : OdinSlice U64 := __bst_26_eh
                    let mut found : OdinBool := __bst_26_found
                    let mut hi : I64 := __bst_26_hi
                    let mut lo : I64 := __bst_26_lo
                    let mut n : I64 := __bst_26_n
                    let mut n_ht : I64 := __bst_26_n_ht
                    let __init_27 : I64 := (lo + (← i64Div (hi - lo) (2 : I64)))
                    let mut mid : I64 := __init_27
                    if ((← sliceGet eh mid) < h) then do
                      let __asgn_28 : I64 := (mid + (1 : I64))
                      lo := __asgn_28
                    else do
                      let __asgn_29 : I64 := mid
                      hi := __asgn_29
                    return LoopStep.cont (bi, bounded, cap, col_sat, col_sum, eh, found, hi, lo, n, n_ht))
                  (bi, bounded, cap, col_sat, col_sum, eh, found, hi, lo, n, n_ht) with
                | .ret __lret_30 => return LoopStep.ret __lret_30
                | .done __ldone_31 => do
                  let (__ldone_31_bi, __ldone_31_bounded, __ldone_31_cap, __ldone_31_col_sat, __ldone_31_col_sum, __ldone_31_eh, __ldone_31_found, __ldone_31_hi, __ldone_31_lo, __ldone_31_n, __ldone_31_n_ht) := __ldone_31
                  bi := __ldone_31_bi
                  bounded := __ldone_31_bounded
                  cap := __ldone_31_cap
                  col_sat := __ldone_31_col_sat
                  col_sum := __ldone_31_col_sum
                  eh := __ldone_31_eh
                  found := __ldone_31_found
                  hi := __ldone_31_hi
                  lo := __ldone_31_lo
                  n := __ldone_31_n
                  n_ht := __ldone_31_n_ht
                if (← (if (lo < n) then (do pure ((← sliceGet eh lo) == h)) else pure false)) then do
                  let __asgn_32 : OdinBool := true
                  found := __asgn_32
                  if ((← sliceLen (← derefMut band).exact_freqs) == n) then do
                    let __init_33 : U16 := (← sliceGet (← derefMut band).exact_freqs lo)
                    let mut v : U16 := __init_33
                    if (v >= (65535 : U16)) then do
                      let __asgn_34 : OdinBool := true
                      col_sat := __asgn_34
                    else do
                      let __asgn_35 : I64 := (← uop_sat_add col_sum (u16ToI64 v))
                      col_sum := __asgn_35
                  else do
                    let __asgn_36 : OdinBool := true
                    col_sat := __asgn_36
                return LoopStep.cont (bounded, cap, col_sat, col_sum, found, n_ht)) with
            | .ret __lret_37 => return LoopStep.ret __lret_37
            | .done __ldone_38 => do
              let (__ldone_38_bounded, __ldone_38_cap, __ldone_38_col_sat, __ldone_38_col_sum, __ldone_38_found, __ldone_38_n_ht) := __ldone_38
              bounded := __ldone_38_bounded
              cap := __ldone_38_cap
              col_sat := __ldone_38_col_sat
              col_sum := __ldone_38_col_sum
              found := __ldone_38_found
              n_ht := __ldone_38_n_ht
            if (!(found)) then do
              return LoopStep.ret ((0 : I64), true)
            if ((!(col_sat)) && (col_sum < cap)) then do
              let __asgn_39 : I64 := col_sum
              cap := __asgn_39
              let __asgn_40 : OdinBool := true
              bounded := __asgn_40
            return LoopStep.cont (bounded, cap, n_ht) :
              Result (LoopStep (OdinBool × I64 × I64) (I64 × OdinBool)))) =
        let res := exactColsSpecAux es.cols h ci rem cap bounded
        if (∀ j, ci ≤ j → j < ci + rem → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true) then
          (.ok (.done (res.2, Int64.ofInt res.1, (0 : I64))) : Result (LoopOut (OdinBool × I64 × I64) (I64 × OdinBool)))
        else
          (.ok (.ret ((0 : I64), true)) : Result (LoopOut (OdinBool × I64 × I64) (I64 × OdinBool))) := by
    intro rem
    induction rem with
    | zero =>
      intro ci cap bounded _ _ _
      unfold rangeLoopNat exactColsSpecAux
      have hall : ∀ j, ci ≤ j → j < ci + 0 → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true :=
        fun _ _ _ _ => by omega
      exact (if_pos hall).symm
    | succ r ih =>
      intro ci cap bounded hsum hcap_nn hcap_le
      have hci_lt : ci < es.n_cols.toInt.toNat := by omega
      have hci8 : ci < 8 := by omega
      rcases hcols_valid ci hci_lt hci8 with ⟨hnm, sk, hsk, hbands_sz, hcol_v⟩
      unfold rangeLoopNat
      rw [fixedGetI64_ofInt_ok es.cols ci hci8 (by unfold i64MaxInt; omega)]
      simp only [result_bind_ok]
      have hderef_col : derefMut (some (es.cols[ci]'hci8)) = .ok (es.cols[ci]'hci8) := rfl
      simp only [hderef_col, result_bind_ok]
      have h0to : (0 : I64).toInt = 0 := by decide
      have h32to : (32 : I64).toInt = 32 := by decide
      have hnm_to : (u8ToI64 (es.cols[ci]'hci8).nm).toInt = ((es.cols[ci]'hci8).nm.toNat : Int) := by
        rw [u8ToI64_eq, int64_toInt_ofInt_nat _ (by unfold i64MaxInt; omega)]
      have hnm_not_gt32 : ¬ (u8ToI64 (es.cols[ci]'hci8).nm > (32 : I64)) := by
        intro hgt; have := Int64.lt_iff_toInt_lt.mp hgt; omega
      have hsk_none : ((es.cols[ci]'hci8).sk).isNone = false := by rw [hsk]; rfl
      simp only [hsk_none, hnm_not_gt32, decide_false, Bool.false_eq_true, ↓reduceIte,
        show (pure false : Result OdinBool) = .ok false from rfl, result_bind_ok]
      have hinner_res :
          rangeLoop (0 : I64) (u8ToI64 (es.cols[ci]'hci8).nm) (bounded, Int64.ofInt cap, false, (0 : I64), false, (0 : I64))
            (fun (mi : I64) (__bst_18 : OdinBool × I64 × OdinBool × I64 × OdinBool × I64) => (do
              let (__bst_18_bounded, __bst_18_cap, __bst_18_col_sat, __bst_18_col_sum, __bst_18_found, __bst_18_n_ht) := __bst_18
              let mut bounded : OdinBool := __bst_18_bounded
              let mut cap : I64 := __bst_18_cap
              let mut col_sat : OdinBool := __bst_18_col_sat
              let mut col_sum : I64 := __bst_18_col_sum
              let mut found : OdinBool := __bst_18_found
              let mut n_ht : I64 := __bst_18_n_ht
              let __init_19 : I64 := (u8ToI64 (← fixedGetI64 (es.cols[ci]'hci8).matched mi))
              let mut bi : I64 := __init_19
              if (bi >= (← sliceLen ((← derefMut (es.cols[ci]'hci8).sk).bands))) then do
                return LoopStep.ret ((Int64.ofInt i64MaxInt), false)
              let __roaddr_20 : Filter_Band_Cell := (← sliceGet ((← derefMut (es.cols[ci]'hci8).sk).bands) bi)
              let band : Option Filter_Band_Cell := some __roaddr_20
              let __init_21 : OdinSlice U64 := (← derefMut band).exact_hashes
              let mut eh : OdinSlice U64 := __init_21
              let __init_22 : I64 := (← sliceLen eh)
              let mut n : I64 := __init_22
              if (← (if (← (if (n == (0 : I64)) then pure true else (do pure (h < (← sliceGet eh (0 : I64)))))) then pure true else (do pure (h > (← sliceGet eh (n - (1 : I64))))))) then do
                return LoopStep.cont (bounded, cap, col_sat, col_sum, found, n_ht)
              let __init_23 : I64 := (0 : I64)
              let __init_24 : I64 := n
              let mut lo : I64 := __init_23
              let mut hi : I64 := __init_24
              match ← whileLoop fuel
                (fun (__cst_25 : I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) => do
                  let (_, _, _, _, _, _, _, __cst_25_hi, __cst_25_lo, _, _) := __cst_25
                  pure (__cst_25_lo < __cst_25_hi))
                (fun (__bst_26 : I64 × OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64 × I64) => do
                  let (__bst_26_bi, __bst_26_bounded, __bst_26_cap, __bst_26_col_sat, __bst_26_col_sum, __bst_26_eh, __bst_26_found, __bst_26_hi, __bst_26_lo, __bst_26_n, __bst_26_n_ht) := __bst_26
                  let mut bi : I64 := __bst_26_bi
                  let mut bounded : OdinBool := __bst_26_bounded
                  let mut cap : I64 := __bst_26_cap
                  let mut col_sat : OdinBool := __bst_26_col_sat
                  let mut col_sum : I64 := __bst_26_col_sum
                  let mut eh : OdinSlice U64 := __bst_26_eh
                  let mut found : OdinBool := __bst_26_found
                  let mut hi : I64 := __bst_26_hi
                  let mut lo : I64 := __bst_26_lo
                  let mut n : I64 := __bst_26_n
                  let mut n_ht : I64 := __bst_26_n_ht
                  let __init_27 : I64 := (lo + (← i64Div (hi - lo) (2 : I64)))
                  let mut mid : I64 := __init_27
                  if ((← sliceGet eh mid) < h) then do
                    let __asgn_28 : I64 := (mid + (1 : I64))
                    lo := __asgn_28
                  else do
                    let __asgn_29 : I64 := mid
                    hi := __asgn_29
                  return LoopStep.cont (bi, bounded, cap, col_sat, col_sum, eh, found, hi, lo, n, n_ht))
                (bi, bounded, cap, col_sat, col_sum, eh, found, hi, lo, n, n_ht) with
              | .ret __lret_30 => return LoopStep.ret __lret_30
              | .done __ldone_31 => do
                let (__ldone_31_bi, __ldone_31_bounded, __ldone_31_cap, __ldone_31_col_sat, __ldone_31_col_sum, __ldone_31_eh, __ldone_31_found, __ldone_31_hi, __ldone_31_lo, __ldone_31_n, __ldone_31_n_ht) := __ldone_31
                bi := __ldone_31_bi
                bounded := __ldone_31_bounded
                cap := __ldone_31_cap
                col_sat := __ldone_31_col_sat
                col_sum := __ldone_31_col_sum
                eh := __ldone_31_eh
                found := __ldone_31_found
                hi := __ldone_31_hi
                lo := __ldone_31_lo
                n := __ldone_31_n
                n_ht := __ldone_31_n_ht
              if (← (if (lo < n) then (do pure ((← sliceGet eh lo) == h)) else pure false)) then do
                let __asgn_32 : OdinBool := true
                found := __asgn_32
                if ((← sliceLen (← derefMut band).exact_freqs) == n) then do
                  let __init_33 : U16 := (← sliceGet (← derefMut band).exact_freqs lo)
                  let mut v : U16 := __init_33
                  if (v >= (65535 : U16)) then do
                    let __asgn_34 : OdinBool := true
                    col_sat := __asgn_34
                  else do
                    let __asgn_35 : I64 := (← uop_sat_add col_sum (u16ToI64 v))
                    col_sum := __asgn_35
                else do
                  let __asgn_36 : OdinBool := true
                  col_sat := __asgn_36
              return LoopStep.cont (bounded, cap, col_sat, col_sum, found, n_ht) :
                Result (LoopStep (OdinBool × I64 × OdinBool × I64 × OdinBool × I64) (I64 × OdinBool)))) =
            let res := colLookupSpec (es.cols[ci]'hci8) h
            .ok (.done (bounded, Int64.ofInt cap, res.2.2, Int64.ofInt (res.2.1 : Int), res.1, (0 : I64))) := by
        have hrhs : colLookupSpec (es.cols[ci]'hci8) h =
            colLookupAux sk (es.cols[ci]'hci8).matched h 0 (es.cols[ci]'hci8).nm.toNat false 0 false := by
          unfold colLookupSpec; rw [hsk]
        rw [hrhs]
        by_cases hnm0 : (es.cols[ci]'hci8).nm.toNat = 0
        · rw [rangeLoop_eq_done _ _ _ _ (by rw [h0to, hnm_to]; omega)]
          simp [hnm0, colLookupAux]
        · rw [rangeLoop_eq_nat _ _ _ _ (by rw [h0to, hnm_to]; omega)]
          rw [h0to, hnm_to, Int.sub_zero, Int.toNat_natCast]
          have h0c : (0 : Int) = ((0 : Nat) : Int) := rfl
          rw [h0c, show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) by decide]
          exact rangeLoop_inner_col_eq fuel (es.cols[ci]'hci8) sk h hfuel hnm hsk hbands_sz hcol_v
            bounded (Int64.ofInt cap) (0 : I64) (es.cols[ci]'hci8).nm.toNat 0 false 0 false (by omega) (by omega)
      dsimp only at hinner_res
      erw [hinner_res]
      simp only [result_bind_ok]
      let cres := colLookupSpec (es.cols[ci]'hci8) h
      have hcsum_le := (colLookupSpec_sum_bound (es.cols[ci]'hci8) h).2
      have hcsum_to := int64_toInt_ofInt_nat cres.2.1 (by dsimp only [cres]; unfold i64MaxInt; omega)
      have hcap_to := int64_toInt_ofInt_inRange cap (by unfold i64MinInt; omega) hcap_le
      by_cases hfound : cres.1 = false
      · have hnotall : ¬ (∀ j, ci ≤ j → j < ci + (r + 1) → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true) := by
          intro hall; exact absurd (hall ci (Nat.le_refl _) (by omega) hci8) (by dsimp only [cres] at hfound; rw [hfound]; decide)
        rw [if_neg hnotall]
        dsimp only [cres] at hfound
        simp only [hfound, Bool.not_false, ↓reduceIte, result_bind_ok, result_pure]
      · have hfound_t : (colLookupSpec (es.cols[ci]'hci8) h).1 = true :=
          match h0 : (colLookupSpec (es.cols[ci]'hci8) h).1 with
          | true => rfl
          | false => absurd h0 hfound
        simp only [hfound_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hlt_iff : decide (Int64.ofInt ((colLookupSpec (es.cols[ci]'hci8) h).2.1 : Int) < Int64.ofInt cap) =
            decide (((colLookupSpec (es.cols[ci]'hci8) h).2.1 : Int) < cap) := by
          apply Bool.eq_iff_iff.mpr
          dsimp only [cres] at hcsum_to
          simp only [decide_eq_true_eq, Int64.lt_iff_toInt_lt, hcsum_to, hcap_to]
        rw [hlt_iff]
        have hcast : ((ci : Int) + 1) = ((ci + 1 : Nat) : Int) := by omega
        unfold exactColsSpecAux
        simp only [hci8, ↓reduceDIte, show (colLookupSpec (es.cols[ci]'hci8) h).1 = true from hfound_t,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hall_iff :
            (∀ j, ci ≤ j → j < ci + (r + 1) → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true) ↔
            (∀ j, ci + 1 ≤ j → j < ci + 1 + r → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true) := by
          constructor
          · intro hall j h1 h2 hj; exact hall j (by omega) (by omega) hj
          · intro hall j h1 h2 hj
            by_cases heq : j = ci
            · subst heq; exact hfound_t
            · exact hall j (by omega) (by omega) hj
        by_cases hupd : (!(colLookupSpec (es.cols[ci]'hci8) h).2.2 &&
            decide (((colLookupSpec (es.cols[ci]'hci8) h).2.1 : Int) < cap)) = true
        · simp only [hupd, ↓reduceIte, result_bind_ok, result_pure]
          rw [hcast]
          have hrec := ih (ci + 1) ((colLookupSpec (es.cols[ci]'hci8) h).2.1 : Int) true (by omega) (by omega)
            (by unfold i64MaxInt; exact Int.ofNat_le.mpr (Nat.le_trans hcsum_le (by decide)))
          refine Eq.trans hrec ?_
          by_cases ha : ∀ j, ci + 1 ≤ j → j < ci + 1 + r → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true
          · have ha' := hall_iff.mpr ha
            rw [if_pos ha, if_pos ha']
          · have ha' : ¬ (∀ j, ci ≤ j → j < ci + (r + 1) → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true) :=
              fun h' => ha (hall_iff.mp h')
            rw [if_neg ha, if_neg ha']
        · simp only [hupd, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
          rw [hcast]
          have hrec := ih (ci + 1) cap bounded (by omega) hcap_nn hcap_le
          refine Eq.trans hrec ?_
          by_cases ha : ∀ j, ci + 1 ≤ j → j < ci + 1 + r → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true
          · have ha' := hall_iff.mpr ha
            rw [if_pos ha, if_pos ha']
          · have ha' : ¬ (∀ j, ci ≤ j → j < ci + (r + 1) → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true) :=
              fun h' => ha (hall_iff.mp h')
            rw [if_neg ha, if_neg ha']
  have hf_eq : filter_exact_freq fuel (some es) h =
      .ok (Int64.ofInt (exactColsSpec es h).1, (exactColsSpec es h).2) := by
    unfold filter_exact_freq
    rw [hnc_f]
    have hdes : derefMut (some es) = .ok es := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hdes, hlen0, hgt0, result_bind_ok]
    have htm_branch :
        ∀ (k : Result (I64 × OdinBool)),
          (if es.has_tail_mask = true then do
            if (((← fixedGetI64 (← fixedGetI64 es.tail_mask (0 : I64)) (u64ToI64 ((← u64Shr h (48 : U64)) &&& ((4096 : U64) - (1 : U64))))) &&& (← u16Shl (1 : U16) (u64ToU16 ((← u64Shr h (60 : U64)) &&& (15 : U64))))) == (0 : U16)) then
              return ((0 : I64), true)
            if (((← fixedGetI64 (← fixedGetI64 es.tail_mask (1 : I64)) (u64ToI64 ((← u64Shr h (32 : U64)) &&& ((4096 : U64) - (1 : U64))))) &&& (← u16Shl (1 : U16) (u64ToU16 ((← u64Shr h (44 : U64)) &&& (15 : U64))))) == (0 : U16)) then
              return ((0 : I64), true)
            if (((← fixedGetI64 (← fixedGetI64 es.tail_mask (2 : I64)) (u64ToI64 ((← u64Shr h (16 : U64)) &&& ((4096 : U64) - (1 : U64))))) &&& (← u16Shl (1 : U16) (u64ToU16 ((← u64Shr h (28 : U64)) &&& (15 : U64))))) == (0 : U16)) then
              return ((0 : I64), true)
            if (((← fixedGetI64 (← fixedGetI64 es.tail_mask (3 : I64)) (u64ToI64 (h &&& ((4096 : U64) - (1 : U64))))) &&& (← u16Shl (1 : U16) (u64ToU16 ((← u64Shr h (12 : U64)) &&& (15 : U64))))) == (0 : U16)) then
              return ((0 : I64), true)
            k
          else k) = k := by
      intro k
      rcases htm with hfalse | hacc
      · simp only [Bool.not_eq_true'] at hfalse; simp [hfalse]
      · cases hflag : es.has_tail_mask
        · rfl
        · simp only [↓reduceIte, show ((4096 : U64) - (1 : U64)) = (4095 : U64) by decide,
            u64Shr_ok h 48 (by decide), u64Shr_ok h 60 (by decide),
            u64Shr_ok h 32 (by decide), u64Shr_ok h 44 (by decide),
            u64Shr_ok h 16 (by decide), u64Shr_ok h 28 (by decide),
            u64Shr_ok h 12 (by decide), result_bind_ok]
          have hrow_ok : ∀ (r : Nat) (hr : r < 4) (bktE bitE : U64),
              bktE.toNat = tailBucket h r → bitE.toNat = tailBit h r →
              tailMaskRowHit (es.tail_mask[r]'hr) (tailBucket h r) (tailBit h r) = true →
              fixedGetI64 es.tail_mask (Int64.ofInt (r : Int)) = .ok (es.tail_mask[r]'hr) ∧
              fixedGetI64 (es.tail_mask[r]'hr) (u64ToI64 bktE) = .ok ((es.tail_mask[r]'hr)[tailBucket h r]'(tailBucket_lt h r)) ∧
              u16Shl (1 : U16) (u64ToU16 bitE) = .ok ((1 : U16) <<< UInt16.ofNat (tailBit h r)) ∧
              (((es.tail_mask[r]'hr)[tailBucket h r]'(tailBucket_lt h r) &&& ((1 : U16) <<< UInt16.ofNat (tailBit h r))) == (0 : U16)) = false := by
            intro r hr bktE bitE hb ht hhit
            refine ⟨fixedGetI64_ofInt_ok es.tail_mask r hr (by unfold i64MaxInt; omega), ?_, ?_, ?_⟩
            · rw [u64ToI64_of_lt bktE (by have := tailBucket_lt h r; unfold i64MaxInt; omega), hb]
              exact fixedGetI64_ofInt_ok (es.tail_mask[r]'hr) (tailBucket h r) (tailBucket_lt h r) (by unfold i64MaxInt; omega)
            · have hbt : (u64ToU16 bitE).toNat = tailBit h r := by
                unfold u64ToU16; rw [UInt64.toNat_toUInt16, ht, Nat.mod_eq_of_lt (by have := tailBit_lt h r; omega)]
              have hbeq : u64ToU16 bitE = UInt16.ofNat (tailBit h r) := by
                apply UInt16.toNat_inj.mp; rw [hbt, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by have := tailBit_lt h r; omega)]
              rw [u16Shl_ok (1 : U16) (u64ToU16 bitE) (by have := tailBit_lt h r; omega), hbeq]
            · unfold tailMaskRowHit at hhit
              simp only [tailBucket_lt h r, ↓reduceDIte] at hhit
              unfold bne at hhit
              cases h0 : (((es.tail_mask[r]'hr)[tailBucket h r]'(tailBucket_lt h r) &&& ((1 : U16) <<< UInt16.ofNat (tailBit h r))) == (0 : U16))
              · rfl
              · rw [h0] at hhit; cases hhit
          unfold tailMaskAccepts at hacc
          simp only [Bool.and_eq_true] at hacc
          have ⟨h0a, h0b, h0c, h0d⟩ := hrow_ok 0 (by omega) ((h >>> 48) &&& 4095) ((h >>> 60) &&& 15) rfl rfl hacc.1.1.1
          have ⟨h1a, h1b, h1c, h1d⟩ := hrow_ok 1 (by omega) ((h >>> 32) &&& 4095) ((h >>> 44) &&& 15) rfl rfl hacc.1.1.2
          have ⟨h2a, h2b, h2c, h2d⟩ := hrow_ok 2 (by omega) ((h >>> 16) &&& 4095) ((h >>> 28) &&& 15) rfl rfl hacc.1.2
          have ⟨h3a, h3b, h3c, h3d⟩ := hrow_ok 3 (by omega) (h &&& 4095) ((h >>> 12) &&& 15) rfl rfl hacc.2
          simp only [show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) by decide,
            show (1 : I64) = Int64.ofInt ((1 : Nat) : Int) by decide,
            show (2 : I64) = Int64.ofInt ((2 : Nat) : Int) by decide,
            show (3 : I64) = Int64.ofInt ((3 : Nat) : Int) by decide,
            h0a, h0b, h0c, h0d, h1a, h1b, h1c, h1d, h2a, h2b, h2c, h2d, h3a, h3b, h3c, h3d,
            Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
    rw [htm_branch]
    have h0to : (0 : I64).toInt = 0 := by decide
    rw [rangeLoop_eq_nat _ _ _ _ (by rw [h0to]; omega)]
    rw [h0to, Int.sub_zero]
    have h0c : (0 : Int) = ((0 : Nat) : Int) := rfl
    have houter' := houter es.n_cols.toInt.toNat 0 i64MaxInt false (by omega) (by unfold i64MaxInt; omega) (Int.le_refl _)
    rw [h0c]
    erw [houter']
    unfold exactColsSpec
    by_cases hall : ∀ j, 0 ≤ j → j < 0 + es.n_cols.toInt.toNat → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true
    · rw [if_pos hall]; simp only [result_bind_ok, result_pure]
    · rw [if_neg hall]; simp only [result_bind_ok, result_pure]
      have hmiss : ∃ j, 0 ≤ j ∧ j < 0 + es.n_cols.toInt.toNat ∧ ∃ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = false := by
        apply Classical.byContradiction
        intro hnone
        apply hall
        intro j h1 h2 hj
        cases h0 : (colLookupSpec (es.cols[j]'hj) h).1
        · exact absurd ⟨j, h1, h2, hj, h0⟩ hnone
        · rfl
      rw [exactColsSpecAux_missing_col es.cols h es.n_cols.toInt.toNat 0 i64MaxInt false (by omega) hmiss]
      rfl
  refine ⟨hf_eq, ?_, ?_, ?_, ?_⟩
  · unfold filter_exact_has
    rw [hf_eq]
    simp only [result_bind_ok, result_pure]
    have hres_range : 0 ≤ (exactColsSpec es h).1 ∧ (exactColsSpec es h).1 ≤ i64MaxInt := by
      unfold exactColsSpec
      by_cases hall : ∀ j, 0 ≤ j → j < 0 + es.n_cols.toInt.toNat → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true
      · have hbounds : ∀ (rem ci : Nat) (cap : Int) (bounded : Bool),
            ci + rem ≤ 8 → 0 ≤ cap → cap ≤ i64MaxInt →
            0 ≤ (exactColsSpecAux es.cols h ci rem cap bounded).1 ∧
            (exactColsSpecAux es.cols h ci rem cap bounded).1 ≤ i64MaxInt := by
          intro rem
          induction rem with
          | zero => intro _ _ _ _ h1 h2; exact ⟨h1, h2⟩
          | succ r ih =>
            intro ci cap bounded hle h1 h2
            unfold exactColsSpecAux
            have hci : ci < 8 := by omega
            simp only [hci, ↓reduceDIte]
            split
            · unfold i64MaxInt; omega
            · split
              · have hcs := (colLookupSpec_sum_bound (es.cols[ci]'hci) h).2
                exact ih (ci + 1) _ true (by omega) (by omega)
                  (by unfold i64MaxInt; exact Int.ofNat_le.mpr (Nat.le_trans hcs (by decide)))
              · exact ih (ci + 1) cap bounded (by omega) h1 h2
        exact hbounds es.n_cols.toInt.toNat 0 i64MaxInt false (by omega) (by unfold i64MaxInt; omega) (Int.le_refl _)
      · have hmiss : ∃ j, 0 ≤ j ∧ j < 0 + es.n_cols.toInt.toNat ∧ ∃ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = false := by
          apply Classical.byContradiction
          intro hnone
          apply hall
          intro j h1 h2 hj
          cases h0 : (colLookupSpec (es.cols[j]'hj) h).1
          · exact absurd ⟨j, h1, h2, hj, h0⟩ hnone
          · rfl
        rw [exactColsSpecAux_missing_col es.cols h es.n_cols.toInt.toNat 0 i64MaxInt false (by omega) hmiss]
        unfold i64MaxInt; omega
    have hgt : decide (Int64.ofInt (exactColsSpec es h).1 > (0 : I64)) = decide ((exactColsSpec es h).1 > 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, GT.gt, Int64.lt_iff_toInt_lt]
      rw [int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hres_range.2]
      have h0to : (0 : I64).toInt = 0 := by decide
      omega
    rw [hgt]
  · intro ci _ hci8
    have hle := (colLookupSpec_sum_bound (es.cols[ci]'hci8) h).2
    exact ⟨hle, by unfold i64MaxInt; omega⟩
  · rintro ⟨ci, hci, hci8, hmiss⟩
    unfold exactColsSpec
    exact exactColsSpecAux_missing_col es.cols h es.n_cols.toInt.toNat 0 i64MaxInt false (by omega)
      ⟨ci, by omega, by omega, hci8, hmiss⟩
  · intro hall
    have hall' : ∀ j, 0 ≤ j → j < 0 + es.n_cols.toInt.toNat → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true :=
      fun j _ h2 hj => hall j (by omega) hj
    have ⟨_, hmin, hbdd⟩ := exactColsSpecAux_min_bound es.cols h es.n_cols.toInt.toNat 0 i64MaxInt false (by omega) hall'
    unfold exactColsSpec
    refine ⟨fun ci hci hci8 hns => hmin ci (by omega) (by omega) hci8 hns, ?_⟩
    rintro ⟨ci, hci, hci8, hns⟩
    have hcs := (colLookupSpec_sum_bound (es.cols[ci]'hci8) h).2
    exact hbdd (Or.inr ⟨ci, by omega, by omega, hci8, hns, by unfold i64MaxInt; omega⟩)

/-! ### Part 6: `filter_exact_min_support` exactness & global optimality -/

private theorem colSupportAux_add (sk : Filter_Band_Sketch) (matched : Vector U8 32) :
    ∀ (rem mi acc : Nat),
      colSupportAux sk matched mi rem acc = acc + colSupportAux sk matched mi rem 0 := by
  intro rem
  induction rem with
  | zero => intro _ _; unfold colSupportAux; omega
  | succ r ih =>
    intro mi acc
    unfold colSupportAux
    split
    · dsimp only
      split
      · rw [ih (mi + 1) (acc + _), ih (mi + 1) (0 + _)]
        omega
      · omega
    · omega

private theorem colSupportSat_bounds (col : Filter_Band_Exact_Col) :
    0 ≤ colSupportSat col ∧ colSupportSat col ≤ i64MaxInt := by
  unfold colSupportSat i64MaxInt; omega

private theorem satAddInt_min_nat (a b : Nat) :
    satAddInt (min (a : Int) i64MaxInt) (b : Int) = min ((a + b : Nat) : Int) i64MaxInt := by
  unfold satAddInt i64MaxInt i64MinInt
  split
  · omega
  · split <;> omega

private theorem minSupportSpecAux_opt (cols : Vector Filter_Band_Exact_Col 8) :
    ∀ (rem ci : Nat) (bestIdx bestSum : Int),
      ci + rem ≤ 8 →
      ((bestIdx = -1 ∧ bestSum = i64MaxInt) ∨ (0 ≤ bestIdx ∧ bestIdx < (ci : Int))) →
      0 ≤ bestSum → bestSum ≤ i64MaxInt →
      (minSupportSpecAux cols ci rem bestIdx bestSum).2 ≤ bestSum ∧
      (∀ j, ci ≤ j → j < ci + rem → ∀ hj : j < 8,
        (minSupportSpecAux cols ci rem bestIdx bestSum).2 ≤ colSupportSat (cols[j]'hj)) ∧
      ((0 ≤ bestIdx ∨ rem > 0) →
        0 ≤ (minSupportSpecAux cols ci rem bestIdx bestSum).1 ∧
        (minSupportSpecAux cols ci rem bestIdx bestSum).1 < ((ci + rem : Nat) : Int)) := by
  intro rem
  induction rem with
  | zero =>
    intro ci bestIdx bestSum _ hinv _ _
    unfold minSupportSpecAux
    refine ⟨Int.le_refl _, fun _ _ _ _ => by omega, ?_⟩
    rintro (h0 | hgt)
    · rcases hinv with ⟨rfl, _⟩ | ⟨hbi0, hbi1⟩
      · omega
      · omega
    · omega
  | succ r ih =>
    intro ci bestIdx bestSum hle hinv hbs0 hbsMax
    unfold minSupportSpecAux
    have hci : ci < 8 := by omega
    simp only [hci, ↓reduceDIte]
    have ⟨hs0, hsMax⟩ := colSupportSat_bounds (cols[ci]'hci)
    by_cases hbetter : bestIdx < 0 ∨ colSupportSat (cols[ci]'hci) < bestSum
    · simp only [hbetter, ↓reduceIte]
      have hs_le : colSupportSat (cols[ci]'hci) ≤ bestSum := by
        rcases hbetter with hneg | hlt
        · rcases hinv with ⟨_, rfl⟩ | ⟨hbi0, _⟩
          · exact hsMax
          · omega
        · omega
      have ⟨h1, h2, h3⟩ := ih (ci + 1) (ci : Int) (colSupportSat (cols[ci]'hci)) (by omega)
        (Or.inr ⟨by omega, by omega⟩) hs0 hsMax
      refine ⟨Int.le_trans h1 hs_le, ?_, fun _ => ?_⟩
      · intro j hge hltj hj
        by_cases heq : j = ci
        · subst heq; exact h1
        · exact h2 j (by omega) (by omega) hj
      · have := h3 (Or.inl (by omega))
        omega
    · simp only [hbetter, ↓reduceIte]
      have hbi_ge0 : 0 ≤ bestIdx := by omega
      have hinv' : (bestIdx = -1 ∧ bestSum = i64MaxInt) ∨ (0 ≤ bestIdx ∧ bestIdx < ((ci + 1 : Nat) : Int)) := by
        rcases hinv with ⟨rfl, _⟩ | ⟨hbi0, hbi1⟩
        · omega
        · exact Or.inr ⟨hbi0, by omega⟩
      have ⟨h1, h2, h3⟩ := ih (ci + 1) bestIdx bestSum (by omega) hinv' hbs0 hbsMax
      refine ⟨h1, ?_, fun _ => ?_⟩
      · intro j hge hltj hj
        by_cases heq : j = ci
        · subst heq; omega
        · exact h2 j (by omega) (by omega) hj
      · have := h3 (Or.inl hbi_ge0)
        omega

/-- Exact specification, UB-freedom, valid index bounds, and global saturating optimality of
`filter_exact_min_support` on all well-formed `Filter_Exact_Set` inputs (no overflow precondition). -/
theorem filter_exact_min_support_exact_and_bounds (es : Filter_Exact_Set) :
    filter_exact_min_support none = .ok ((-1 : I64), Int64.ofInt i64MaxInt) ∧
    ((es.n_cols.toInt ≤ 0 ∨ es.n_cols.toInt > 8) →
      filter_exact_min_support (some es) = .ok ((-1 : I64), Int64.ofInt i64MaxInt)) ∧
    (ValidExactSet es →
      filter_exact_min_support (some es) =
        .ok (Int64.ofInt (minSupportSpec es).1, Int64.ofInt (minSupportSpec es).2) ∧
      0 ≤ (minSupportSpec es).1 ∧ (minSupportSpec es).1 < es.n_cols.toInt ∧
      ∀ (ci : Nat) (_ : ci < es.n_cols.toInt.toNat) (hci8 : ci < 8),
        (minSupportSpec es).2 ≤ colSupportSat (es.cols[ci]'hci8)) := by
  refine ⟨by unfold filter_exact_min_support; rfl, ?_, ?_⟩
  · intro hbad
    unfold filter_exact_min_support
    rw [n_cols_guard_true es hbad]
    rfl
  · intro hvalid
    classical
    rcases hvalid with ⟨hnc_lo, hnc_hi, _, hcols_valid⟩
    have hnc_f := @n_cols_guard_false (I64 × I64) es hnc_lo hnc_hi
    have hinner : ∀ (col : Filter_Band_Exact_Col) (sk : Filter_Band_Sketch)
        (hnm : col.nm.toNat ≤ 32) (hsk : col.sk = some sk)
        (hbands_sz : (sk.bands.size : Int) ≤ i64MaxInt)
        (hcv : ∀ (mi : Nat) (_ : mi < col.nm.toNat) (hmi32 : mi < 32),
          let bi := (col.matched[mi]'hmi32).toNat
          ∃ hbi : bi < sk.bands.size,
            let b := sk.bands[bi]'hbi
            (b.exact_hashes.size : Int) ≤ i64MaxInt ∧
            (b.exact_freqs.size : Int) ≤ i64MaxInt ∧
            SortedU64 b.exact_hashes)
        (cidx th : I64) (rem mi acc : Nat),
        mi + rem = col.nm.toNat →
        rangeLoopNat (mi : Int) rem (cidx, Int64.ofInt (min (acc : Int) i64MaxInt), th)
          (fun (mi_i : I64) (__bst_50 : I64 × I64 × I64) => (do
            let (__bst_50_col_idx, __bst_50_s, __bst_50_total_hashes) := __bst_50
            let mut col_idx : I64 := __bst_50_col_idx
            let mut s : I64 := __bst_50_s
            let mut total_hashes : I64 := __bst_50_total_hashes
            let __init_51 : I64 := (u8ToI64 (← fixedGetI64 col.matched mi_i))
            let mut bi : I64 := __init_51
            if (bi >= (← sliceLen ((← derefMut col.sk).bands))) then do
              return LoopStep.ret ((-((1 : I64))), (Int64.ofInt i64MaxInt))
            let __asgn_52 : I64 := (← uop_sat_add s (← sliceLen ((← sliceGet ((← derefMut col.sk).bands) bi)).exact_hashes))
            s := __asgn_52
            return LoopStep.cont (col_idx, s, total_hashes) :
              Result (LoopStep (I64 × I64 × I64) (I64 × I64)))) =
        (.ok (.done (cidx, Int64.ofInt (min (colSupportAux sk col.matched mi rem acc : Int) i64MaxInt), th)) :
          Result (LoopOut (I64 × I64 × I64) (I64 × I64))) := by
      intro col sk hnm hsk hbands_sz hcv cidx th rem
      induction rem with
      | zero => intro _ _ _; unfold rangeLoopNat colSupportAux; rfl
      | succ r ih =>
        intro mi acc hsum
        have hmi_lt : mi < col.nm.toNat := by omega
        have hmi32 : mi < 32 := by omega
        rcases hcv mi hmi_lt hmi32 with ⟨hbi, heh_sz, _, _⟩
        unfold colSupportAux
        simp only [hmi32, hbi, ↓reduceDIte]
        have hstep :
            ((do
              let __init_51 : I64 := (u8ToI64 (← fixedGetI64 col.matched (Int64.ofInt (mi : Int))))
              let mut bi : I64 := __init_51
              if (bi >= (← sliceLen ((← derefMut col.sk).bands))) then do
                return LoopStep.ret ((-((1 : I64))), (Int64.ofInt i64MaxInt))
              let __asgn_52 : I64 := (← uop_sat_add (Int64.ofInt (min (acc : Int) i64MaxInt))
                (← sliceLen ((← sliceGet ((← derefMut col.sk).bands) bi)).exact_hashes))
              return LoopStep.cont (cidx, __asgn_52, th)) :
              Result (LoopStep (I64 × I64 × I64) (I64 × I64))) =
            .ok (.cont (cidx, Int64.ofInt (min ((acc + (sk.bands[(col.matched[mi]'hmi32).toNat]'hbi).exact_hashes.size : Nat) : Int) i64MaxInt), th)) := by
          simp only [hsk, derefMut, result_bind_ok]
          rw [fixedGetI64_ofInt_ok col.matched mi hmi32 (by unfold i64MaxInt; omega)]
          simp only [result_bind_ok, u8ToI64_eq]
          rw [sliceLen_ok sk.bands hbands_sz]
          simp only [result_bind_ok]
          have hbi_not_ge : ¬ (Int64.ofInt ((col.matched[mi]'hmi32).toNat : Int) >= Int64.ofInt (sk.bands.size : Int)) := by
            intro hge
            have hle := Int64.le_iff_toInt_le.mp hge
            rw [int64_toInt_ofInt_nat sk.bands.size hbands_sz, int64_toInt_ofInt_nat _ (by omega)] at hle
            omega
          simp only [hbi_not_ge, ↓reduceIte]
          rw [sliceGet_ofInt_ok sk.bands (col.matched[mi]'hmi32).toNat hbi hbands_sz]
          simp only [result_bind_ok]
          rw [sliceLen_ok (sk.bands[(col.matched[mi]'hmi32).toNat]'hbi).exact_hashes heh_sz]
          simp only [result_bind_ok]
          rw [(uop_sat_add_exact_and_bounds _ _).1,
              int64_toInt_ofInt_inRange (min (acc : Int) i64MaxInt) (by unfold i64MinInt i64MaxInt; omega) (by omega),
              int64_toInt_ofInt_nat _ heh_sz,
              satAddInt_min_nat]
          rfl
        rw [rangeLoopNat_step_cont _ _ _ _ _ hstep, show ((mi : Int) + 1) = ((mi + 1 : Nat) : Int) by omega]
        exact ih (mi + 1) (acc + (sk.bands[(col.matched[mi]'hmi32).toNat]'hbi).exact_hashes.size) (by omega)
    have houter : ∀ (rem ci : Nat) (bestIdx bestSum : Int),
        ci + rem = es.n_cols.toInt.toNat →
        (-1 : Int) ≤ bestIdx → bestIdx ≤ 8 →
        0 ≤ bestSum → bestSum ≤ i64MaxInt →
        rangeLoopNat (ci : Int) rem (Int64.ofInt bestIdx, Int64.ofInt bestSum)
          (fun (ci_i : I64) (__bst_46 : I64 × I64) => (do
            let (__bst_46_col_idx, __bst_46_total_hashes) := __bst_46
            let mut col_idx : I64 := __bst_46_col_idx
            let mut total_hashes : I64 := __bst_46_total_hashes
            let __roaddr_47 : Filter_Band_Exact_Col := (← fixedGetI64 es.cols ci_i)
            let col : Option Filter_Band_Exact_Col := some __roaddr_47
            if (← (if ((← derefMut col).sk).isNone then pure true else (do pure (u8ToI64 (← derefMut col).nm > (32 : I64))))) then do
              return LoopStep.ret ((-((1 : I64))), (Int64.ofInt i64MaxInt))
            let __init_48 : I64 := (0 : I64)
            let mut s : I64 := __init_48
            match ← rangeLoop (0 : I64) (u8ToI64 (← derefMut col).nm) (col_idx, s, total_hashes)
              (fun (mi : I64) (__bst_50 : I64 × I64 × I64) => do
                let (__bst_50_col_idx, __bst_50_s, __bst_50_total_hashes) := __bst_50
                let mut col_idx : I64 := __bst_50_col_idx
                let mut s : I64 := __bst_50_s
                let mut total_hashes : I64 := __bst_50_total_hashes
                let __init_51 : I64 := (u8ToI64 (← fixedGetI64 ((← derefMut col).matched) mi))
                let mut bi : I64 := __init_51
                if (bi >= (← sliceLen ((← derefMut ((← derefMut col).sk)).bands))) then do
                  return LoopStep.ret ((-((1 : I64))), (Int64.ofInt i64MaxInt))
                let __asgn_52 : I64 := (← uop_sat_add s (← sliceLen ((← sliceGet ((← derefMut ((← derefMut col).sk)).bands) bi)).exact_hashes))
                s := __asgn_52
                return LoopStep.cont (col_idx, s, total_hashes)) with
            | .ret __lret_53 => return LoopStep.ret __lret_53
            | .done __ldone_54 => do
              let (__ldone_54_col_idx, __ldone_54_s, __ldone_54_total_hashes) := __ldone_54
              col_idx := __ldone_54_col_idx
              s := __ldone_54_s
              total_hashes := __ldone_54_total_hashes
            if ((col_idx < (0 : I64)) || (s < total_hashes)) then do
              let __asgn_55 : I64 := s
              total_hashes := __asgn_55
              let __asgn_56 : I64 := ci_i
              col_idx := __asgn_56
            return LoopStep.cont (col_idx, total_hashes) :
              Result (LoopStep (I64 × I64) (I64 × I64)))) =
        let res := minSupportSpecAux es.cols ci rem bestIdx bestSum
        (.ok (.done (Int64.ofInt res.1, Int64.ofInt res.2)) :
          Result (LoopOut (I64 × I64) (I64 × I64))) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ _ _ _ _; unfold rangeLoopNat minSupportSpecAux; rfl
      | succ r ih =>
        intro ci bestIdx bestSum hsum hbi1 hbi2 hbs1 hbs2
        have hci_lt : ci < es.n_cols.toInt.toNat := by omega
        have hci8 : ci < 8 := by omega
        rcases hcols_valid ci hci_lt hci8 with ⟨hnm, sk, hsk, hbands_sz, hcv⟩
        unfold rangeLoopNat minSupportSpecAux
        simp only [hci8, ↓reduceDIte]
        rw [fixedGetI64_ofInt_ok es.cols ci hci8 (by unfold i64MaxInt; omega)]
        simp only [result_bind_ok]
        have hderef_col : derefMut (some (es.cols[ci]'hci8)) = .ok (es.cols[ci]'hci8) := rfl
        simp only [hderef_col, result_bind_ok]
        have h0to : (0 : I64).toInt = 0 := by decide
        have h32to : (32 : I64).toInt = 32 := by decide
        have hnm_to : (u8ToI64 (es.cols[ci]'hci8).nm).toInt = ((es.cols[ci]'hci8).nm.toNat : Int) := by
          rw [u8ToI64_eq, int64_toInt_ofInt_nat _ (by unfold i64MaxInt; omega)]
        have hnm_not_gt32 : ¬ (u8ToI64 (es.cols[ci]'hci8).nm > (32 : I64)) := by
          intro hgt; have := Int64.lt_iff_toInt_lt.mp hgt; omega
        have hsk_none : ((es.cols[ci]'hci8).sk).isNone = false := by rw [hsk]; rfl
        simp only [hsk_none, hnm_not_gt32, decide_false, Bool.false_eq_true, ↓reduceIte,
          show (pure false : Result OdinBool) = .ok false from rfl, result_bind_ok]
        have hcol_loop :
            rangeLoop (0 : I64) (u8ToI64 (es.cols[ci]'hci8).nm) (Int64.ofInt bestIdx, (0 : I64), Int64.ofInt bestSum)
              (fun (mi : I64) (__bst_50 : I64 × I64 × I64) => (do
                let (__bst_50_col_idx, __bst_50_s, __bst_50_total_hashes) := __bst_50
                let mut col_idx : I64 := __bst_50_col_idx
                let mut s : I64 := __bst_50_s
                let mut total_hashes : I64 := __bst_50_total_hashes
                let __init_51 : I64 := (u8ToI64 (← fixedGetI64 (es.cols[ci]'hci8).matched mi))
                let mut bi : I64 := __init_51
                if (bi >= (← sliceLen ((← derefMut (es.cols[ci]'hci8).sk).bands))) then do
                  return LoopStep.ret ((-((1 : I64))), (Int64.ofInt i64MaxInt))
                let __asgn_52 : I64 := (← uop_sat_add s (← sliceLen ((← sliceGet ((← derefMut (es.cols[ci]'hci8).sk).bands) bi)).exact_hashes))
                s := __asgn_52
                return LoopStep.cont (col_idx, s, total_hashes) :
                  Result (LoopStep (I64 × I64 × I64) (I64 × I64)))) =
              .ok (.done (Int64.ofInt bestIdx, Int64.ofInt (colSupportSat (es.cols[ci]'hci8)), Int64.ofInt bestSum)) := by
          have hrhs : colSupportSat (es.cols[ci]'hci8) =
              min (colSupportAux sk (es.cols[ci]'hci8).matched 0 (es.cols[ci]'hci8).nm.toNat 0 : Int) i64MaxInt := by
            unfold colSupportSat colSupportSpec; rw [hsk]
          rw [hrhs]
          by_cases hnm0 : (es.cols[ci]'hci8).nm.toNat = 0
          · rw [rangeLoop_eq_done _ _ _ _ (by rw [h0to, hnm_to]; omega)]
            simp only [hnm0, colSupportAux, Int.ofNat_zero]
            have hmin0 : min (0 : Int) i64MaxInt = 0 := by unfold i64MaxInt; omega
            rw [hmin0]; rfl
          · rw [rangeLoop_eq_nat _ _ _ _ (by rw [h0to, hnm_to]; omega)]
            rw [h0to, hnm_to, Int.sub_zero, Int.toNat_natCast]
            have h0c : (0 : Int) = ((0 : Nat) : Int) := rfl
            have hmin0 : (0 : I64) = Int64.ofInt (min ((0 : Nat) : Int) i64MaxInt) := by
              have : min ((0 : Nat) : Int) i64MaxInt = 0 := by unfold i64MaxInt; omega
              rw [this]; decide
            rw [h0c, hmin0]
            exact hinner (es.cols[ci]'hci8) sk hnm hsk hbands_sz hcv (Int64.ofInt bestIdx) (Int64.ofInt bestSum)
              (es.cols[ci]'hci8).nm.toNat 0 0 (by omega)
        dsimp only at hcol_loop
        erw [hcol_loop]
        simp only [result_bind_ok]
        have ⟨hcs0, hcsMax⟩ := colSupportSat_bounds (es.cols[ci]'hci8)
        have hcs_to := int64_toInt_ofInt_inRange (colSupportSat (es.cols[ci]'hci8)) (by unfold i64MinInt; omega) hcsMax
        have hbs_to := int64_toInt_ofInt_inRange bestSum (by unfold i64MinInt; omega) hbs2
        have hbi_to := int64_toInt_ofInt_inRange bestIdx (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
        have hcond_iff : (decide (Int64.ofInt bestIdx < (0 : I64)) ||
            decide (Int64.ofInt (colSupportSat (es.cols[ci]'hci8)) < Int64.ofInt bestSum)) = true ↔
            (bestIdx < 0 ∨ colSupportSat (es.cols[ci]'hci8) < bestSum) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Int64.lt_iff_toInt_lt, hbi_to, h0to, hcs_to, hbs_to]
        rw [show ((ci : Int) + 1) = ((ci + 1 : Nat) : Int) by omega]
        by_cases hupd : bestIdx < 0 ∨ colSupportSat (es.cols[ci]'hci8) < bestSum
        · have hupd_t := hcond_iff.mpr hupd
          simp only [hupd_t, hupd, ↓reduceIte, result_bind_ok, result_pure]
          exact ih (ci + 1) (ci : Int) (colSupportSat (es.cols[ci]'hci8)) (by omega) (by omega) (by omega) hcs0 hcsMax
        · have hupd_f : (decide (Int64.ofInt bestIdx < (0 : I64)) ||
              decide (Int64.ofInt (colSupportSat (es.cols[ci]'hci8)) < Int64.ofInt bestSum)) = false :=
            Bool.eq_false_iff.mpr (fun ht => hupd (hcond_iff.mp ht))
          simp only [hupd_f, Bool.false_eq_true, hupd, ↓reduceIte, result_bind_ok, result_pure]
          exact ih (ci + 1) bestIdx bestSum (by omega) hbi1 hbi2 hbs1 hbs2
    have hms_eq : filter_exact_min_support (some es) =
        .ok (Int64.ofInt (minSupportSpec es).1, Int64.ofInt (minSupportSpec es).2) := by
      unfold filter_exact_min_support
      rw [hnc_f]
      have hdes : derefMut (some es) = .ok es := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hdes, result_bind_ok]
      have h0to : (0 : I64).toInt = 0 := by decide
      rw [rangeLoop_eq_nat _ _ _ _ (by rw [h0to]; omega)]
      rw [h0to, Int.sub_zero]
      have h0c : (0 : Int) = ((0 : Nat) : Int) := rfl
      rw [h0c, show (-((1 : I64))) = Int64.ofInt (-1 : Int) by decide]
      have houter' := houter es.n_cols.toInt.toNat 0 (-1) i64MaxInt (by omega) (by omega) (by omega) (by unfold i64MaxInt; omega) (Int.le_refl _)
      erw [houter']
      rfl
    have ⟨_, hmin, hlo⟩ := minSupportSpecAux_opt es.cols es.n_cols.toInt.toNat 0 (-1) i64MaxInt
      (by omega) (Or.inl ⟨rfl, rfl⟩) (by unfold i64MaxInt; omega) (Int.le_refl _)
    have ⟨hlo', hhi'⟩ := hlo (Or.inr (by omega))
    unfold minSupportSpec at hms_eq ⊢
    exact ⟨hms_eq, hlo', by omega, fun ci hci hci8 => hmin ci (by omega) (by omega) hci8⟩

/-! ### Part 7: Machine-proven Stage 31 post-fix safety, termination, and soundness theorems -/

/-- **Post-fix Safety (F1b, F3a, F3b, F3c):**
After validating `1 ≤ n_cols ≤ 8`, `col.sk != nil`, `col.nm ≤ 32`, and `bi < len(col.sk.bands)`,
all four formerly-UB witnesses (`bugNColsOOBSet`, `bugNmOOBSet`, `bugNilSkSet`, `bugBandIdxOOBSet`)
fail closed cleanly in BOTH `filter_exact_freq` (returning `(max(i64), false)`) and
`filter_exact_min_support` (returning `(-1, max(i64))`) with zero UB. -/
theorem filter_exact_oob_and_nil_safe_fix :
    filter_exact_freq 8 (some bugNColsOOBSet) (7 : U64) = .ok (Int64.ofInt i64MaxInt, false) ∧
    filter_exact_min_support (some bugNColsOOBSet) = .ok ((-1 : I64), Int64.ofInt i64MaxInt) ∧
    filter_exact_freq 8 (some bugNmOOBSet) (7 : U64) = .ok (Int64.ofInt i64MaxInt, false) ∧
    filter_exact_min_support (some bugNmOOBSet) = .ok ((-1 : I64), Int64.ofInt i64MaxInt) ∧
    filter_exact_freq 8 (some bugNilSkSet) (7 : U64) = .ok (Int64.ofInt i64MaxInt, false) ∧
    filter_exact_min_support (some bugNilSkSet) = .ok ((-1 : I64), Int64.ofInt i64MaxInt) ∧
    filter_exact_freq 8 (some bugBandIdxOOBSet) (7 : U64) = .ok (Int64.ofInt i64MaxInt, false) ∧
    filter_exact_min_support (some bugBandIdxOOBSet) = .ok ((-1 : I64), Int64.ofInt i64MaxInt) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Post-fix Safety (F1a — negative and out-of-range `n_cols`):**
For ANY `es` with `es.n_cols ≤ 0 ∨ es.n_cols > 8` (including `bugNegNColsSet` with `n_cols = -1`
and `has_tail_mask = true`), `filter_exact_freq` fails closed with `(max(i64), false)`,
`filter_exact_has` returns `true` (never a false negative), and `filter_exact_min_support`
returns `(-1, max(i64))`. -/
theorem filter_exact_neg_ncols_safe_fix (fuel : Nat) (es : Filter_Exact_Set) (h : U64) :
    ((es.n_cols.toInt ≤ 0 ∨ es.n_cols.toInt > 8) →
      filter_exact_freq fuel (some es) h = .ok (Int64.ofInt i64MaxInt, false) ∧
      filter_exact_has fuel (some es) h = .ok true ∧
      filter_exact_min_support (some es) = .ok ((-1 : I64), Int64.ofInt i64MaxInt)) ∧
    filter_exact_freq fuel (some bugNegNColsSet) h = .ok (Int64.ofInt i64MaxInt, false) ∧
    filter_exact_has fuel (some bugNegNColsSet) h = .ok true := by
  have hgen : (es.n_cols.toInt ≤ 0 ∨ es.n_cols.toInt > 8) →
      filter_exact_freq fuel (some es) h = .ok (Int64.ofInt i64MaxInt, false) ∧
      filter_exact_has fuel (some es) h = .ok true ∧
      filter_exact_min_support (some es) = .ok ((-1 : I64), Int64.ofInt i64MaxInt) := by
    intro hbad
    have h1 := (filter_exact_freq_nil_and_empty fuel es h).2.2 hbad
    have h2 := (filter_exact_min_support_exact_and_bounds es).2.1 hbad
    exact ⟨h1.1, h1.2, h2⟩
  have hneg := (filter_exact_freq_nil_and_empty fuel bugNegNColsSet h).2.2 (by
    left; change (-1 : I64).toInt ≤ 0; decide)
  exact ⟨hgen, hneg.1, hneg.2⟩

/-- **Post-fix Termination & Safety (F2a, F2b, F2c — full and non-power-of-2 `pk_ht`):**
- Full power-of-2 `pk_ht = #[1, 2]` (`bugFullPkHtSet`) terminates in `2` probes (for ANY `fuel`,
  even `fuel = 0`!) returning `(0, true)` on absent `h = 3` and `(max(i64), false)` on present `h = 1`.
- Non-power-of-2 `pk_ht` (`bugNonPow2LoopPkHtSet`, `bugNonPow2MissPkHtSet`, and universally ANY
  `es` with `1 ≤ n_cols ≤ 8`, `0 < pk_ht.size ≤ i64MaxInt`, and `(n_ht & (n_ht - 1)) != 0`)
  never loops and never false-negatives: it fails closed with `(max(i64), false)` (`has = true`). -/
theorem filter_exact_pk_ht_full_and_nonpow2_safe_fix (fuel : Nat) (es : Filter_Exact_Set) (h : U64) :
    filter_exact_freq fuel (some bugFullPkHtSet) (3 : U64) = .ok ((0 : I64), true) ∧
    filter_exact_freq fuel (some bugFullPkHtSet) (1 : U64) = .ok (Int64.ofInt i64MaxInt, false) ∧
    filter_exact_freq fuel (some bugNonPow2LoopPkHtSet) (4 : U64) = .ok (Int64.ofInt i64MaxInt, false) ∧
    filter_exact_freq fuel (some bugNonPow2MissPkHtSet) (1 : U64) = .ok (Int64.ofInt i64MaxInt, false) ∧
    filter_exact_has fuel (some bugNonPow2MissPkHtSet) (1 : U64) = .ok true ∧
    (1 ≤ es.n_cols.toInt → es.n_cols.toInt ≤ 8 →
      0 < es.pk_ht.size → (es.pk_ht.size : Int) ≤ i64MaxInt →
      (Int64.ofInt (es.pk_ht.size : Int) &&& (Int64.ofInt (es.pk_ht.size : Int) - (1 : I64))) ≠ (0 : I64) →
      filter_exact_freq fuel (some es) h = .ok (Int64.ofInt i64MaxInt, false) ∧
      filter_exact_has fuel (some es) h = .ok true) := by
  have hgen : ∀ (es' : Filter_Exact_Set) (h' : U64),
      1 ≤ es'.n_cols.toInt → es'.n_cols.toInt ≤ 8 →
      0 < es'.pk_ht.size → (es'.pk_ht.size : Int) ≤ i64MaxInt →
      (Int64.ofInt (es'.pk_ht.size : Int) &&& (Int64.ofInt (es'.pk_ht.size : Int) - (1 : I64))) ≠ (0 : I64) →
      filter_exact_freq fuel (some es') h' = .ok (Int64.ofInt i64MaxInt, false) ∧
      filter_exact_has fuel (some es') h' = .ok true := by
    intro es' h' hnc_lo hnc_hi hpos hmax hnpow2
    have hf : filter_exact_freq fuel (some es') h' = .ok (Int64.ofInt i64MaxInt, false) := by
      unfold filter_exact_freq
      rw [n_cols_guard_false es' hnc_lo hnc_hi]
      have hdes : derefMut (some es') = .ok es' := rfl
      have hlen : sliceLen es'.pk_ht = .ok (Int64.ofInt (es'.pk_ht.size : Int)) := sliceLen_ok es'.pk_ht hmax
      have hgt0 : Int64.ofInt (es'.pk_ht.size : Int) > (0 : I64) := by
        rw [gt_iff_lt, Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat es'.pk_ht.size hmax]
        have h0to : (0 : I64).toInt = 0 := by decide
        omega
      have hne0 : ((Int64.ofInt (es'.pk_ht.size : Int) &&& (Int64.ofInt (es'.pk_ht.size : Int) - (1 : I64))) != (0 : I64)) = true :=
        bne_iff_ne.mpr hnpow2
      simp only [Bool.false_eq_true, ↓reduceIte, hdes, hlen, hgt0, hne0, result_bind_ok, result_pure]
    refine ⟨hf, ?_⟩
    unfold filter_exact_has
    rw [hf]
    rfl
  have hfull_valid : ValidPkHt bugFullPkHtSet.pk_ht :=
    ⟨by decide, by unfold i64MaxInt; decide, ⟨1, by decide⟩⟩
  have hfull3 : filter_exact_freq fuel (some bugFullPkHtSet) (3 : U64) = .ok ((0 : I64), true) := by
    have h1 := ((filter_exact_freq_pk_ht_exact_and_terminates fuel bugFullPkHtSet (3 : U64)
      (by change (1 : Int) ≤ (1 : I64).toInt; decide) (by change (1 : I64).toInt ≤ 8; decide)
      hfull_valid).2 (by decide)).1
    have hnot : pkHtContains bugFullPkHtSet.pk_ht (3 : U64) = false := by decide
    rw [hnot] at h1; exact h1
  have hfull1 : filter_exact_freq fuel (some bugFullPkHtSet) (1 : U64) = .ok (Int64.ofInt i64MaxInt, false) := by
    have h1 := ((filter_exact_freq_pk_ht_exact_and_terminates fuel bugFullPkHtSet (1 : U64)
      (by change (1 : Int) ≤ (1 : I64).toInt; decide) (by change (1 : I64).toInt ≤ 8; decide)
      hfull_valid).2 (by decide)).1
    have hhas : pkHtContains bugFullPkHtSet.pk_ht (1 : U64) = true := by decide
    rw [hhas] at h1; exact h1
  have hnp1 : filter_exact_freq fuel (some bugNonPow2LoopPkHtSet) (4 : U64) = .ok (Int64.ofInt i64MaxInt, false) :=
    (hgen bugNonPow2LoopPkHtSet (4 : U64)
      (by change (1 : Int) ≤ (1 : I64).toInt; decide) (by change (1 : I64).toInt ≤ 8; decide)
      (by decide) (by unfold i64MaxInt; decide) (by decide)).1
  have hnp2_both := hgen bugNonPow2MissPkHtSet (1 : U64)
      (by change (1 : Int) ≤ (1 : I64).toInt; decide) (by change (1 : I64).toInt ≤ 8; decide)
      (by decide) (by unfold i64MaxInt; decide) (by decide)
  exact ⟨hfull3, hfull1, hnp1, hnp2_both.1, hnp2_both.2, hgen es h⟩

/-- **Post-fix Soundness (F4a & F4b — saturating support sum & `max(int)` first-column selection):**
- (F4a) On `bugWrapSet h1 hBig` (column 0 has `1` hash; column 1 has `2 × 2^62 = 2^63` hashes),
  `uop_sat_add` saturates column 1 at `i64MaxInt` instead of wrapping to `i64MinInt`, so
  `filter_exact_min_support` selects column `0` with support `1`!
- (F4b) On `bugMaxSet hMax` (single column 0 with `i64MaxInt` hashes), `col_idx < 0 || s < total_hashes`
  selects column `0` unconditionally instead of returning `-1`! -/
theorem filter_exact_min_support_saturating_and_max_int_fix
    (h1 hBig hMax : OdinSlice U64)
    (hh1 : h1.size = 1)
    (hhBig : hBig.size = 4611686018427387904)
    (hhMax : hMax.size = i64MaxInt.toNat) :
    filter_exact_min_support (some (bugWrapSet h1 hBig)) = .ok ((0 : I64), (1 : I64)) ∧
    filter_exact_min_support (some (bugMaxSet hMax)) = .ok ((0 : I64), Int64.ofInt i64MaxInt) := by
  let colSmall : Filter_Band_Exact_Col :=
    { sk := some { bands := #[{ exact_hashes := h1 }] },
      matched := Vector.replicate 32 (0 : U8), nm := (1 : U8) }
  let colHuge : Filter_Band_Exact_Col :=
    { sk := some { bands := #[{ exact_hashes := hBig }] },
      matched := Vector.replicate 32 (0 : U8), nm := (2 : U8) }
  let esWrap : Filter_Exact_Set := bugWrapSet h1 hBig
  let colMax : Filter_Band_Exact_Col :=
    { sk := some { bands := #[{ exact_hashes := hMax }] },
      matched := Vector.replicate 32 (0 : U8), nm := (1 : U8) }
  let esMax : Filter_Exact_Set := bugMaxSet hMax
  change filter_exact_min_support (some esWrap) = _ ∧ filter_exact_min_support (some esMax) = _
  have hl1 : sliceLen h1 = .ok (1 : I64) := by
    rw [sliceLen_ok h1 (by rw [hh1]; unfold i64MaxInt; omega), hh1]; rfl
  have hlBig : sliceLen hBig = .ok (Int64.ofInt 4611686018427387904) := by
    rw [sliceLen_ok hBig (by rw [hhBig]; unfold i64MaxInt; omega), hhBig]; rfl
  have hlMax : sliceLen hMax = .ok (Int64.ofInt i64MaxInt) := by
    rw [sliceLen_ok hMax (by rw [hhMax]; unfold i64MaxInt; omega), hhMax]; rfl
  have h0n : (0 : Int) = ((0 : Nat) : Int) := rfl
  have h1n : (1 : Int) = ((1 : Nat) : Int) := rfl
  have hlen1 : sliceLen (#[{ exact_hashes := h1 }] : OdinSlice Filter_Band_Cell) = .ok (1 : I64) := by
    rw [sliceLen_ok _ (by simp [i64MaxInt])]; rfl
  have hlenBig : sliceLen (#[{ exact_hashes := hBig }] : OdinSlice Filter_Band_Cell) = .ok (1 : I64) := by
    rw [sliceLen_ok _ (by simp [i64MaxInt])]; rfl
  have hlenMax : sliceLen (#[{ exact_hashes := hMax }] : OdinSlice Filter_Band_Cell) = .ok (1 : I64) := by
    rw [sliceLen_ok _ (by simp [i64MaxInt])]; rfl
  have hsg_sm : sliceGet (#[{ exact_hashes := h1 }] : OdinSlice Filter_Band_Cell) (0 : I64) =
      .ok { exact_hashes := h1 } := by
    rw [show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) by decide]
    exact sliceGet_ofInt_ok _ 0 (by simp) (by simp [i64MaxInt])
  have hsg_hg : sliceGet (#[{ exact_hashes := hBig }] : OdinSlice Filter_Band_Cell) (0 : I64) =
      .ok { exact_hashes := hBig } := by
    rw [show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) by decide]
    exact sliceGet_ofInt_ok _ 0 (by simp) (by simp [i64MaxInt])
  have hsg_max : sliceGet (#[{ exact_hashes := hMax }] : OdinSlice Filter_Band_Cell) (0 : I64) =
      .ok { exact_hashes := hMax } := by
    rw [show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) by decide]
    exact sliceGet_ofInt_ok _ 0 (by simp) (by simp [i64MaxInt])
  constructor
  · have hfg0 : fixedGetI64 esWrap.cols (Int64.ofInt 0) = .ok colSmall := by
      rw [h0n, fixedGetI64_ofInt_ok esWrap.cols 0 (by omega) (by unfold i64MaxInt; omega)]
      simp [esWrap, bugWrapSet, colSmall, colHuge]
    have hfg1 : fixedGetI64 esWrap.cols (Int64.ofInt 1) = .ok colHuge := by
      rw [h1n, fixedGetI64_ofInt_ok esWrap.cols 1 (by omega) (by unfold i64MaxInt; omega)]
      simp [esWrap, bugWrapSet, colSmall, colHuge]
    have hsm_m0 : fixedGetI64 colSmall.matched (Int64.ofInt 0) = .ok (0 : U8) := by
      rw [h0n, fixedGetI64_ofInt_ok colSmall.matched 0 (by omega) (by unfold i64MaxInt; omega)]
      simp [colSmall]
    have hhg_m0 : fixedGetI64 colHuge.matched (Int64.ofInt 0) = .ok (0 : U8) := by
      rw [h0n, fixedGetI64_ofInt_ok colHuge.matched 0 (by omega) (by unfold i64MaxInt; omega)]
      simp [colHuge]
    have hhg_m1 : fixedGetI64 colHuge.matched (Int64.ofInt 1) = .ok (0 : U8) := by
      rw [h1n, fixedGetI64_ofInt_ok colHuge.matched 1 (by omega) (by unfold i64MaxInt; omega)]
      simp [colHuge]
    have hnc_f := @n_cols_guard_false (I64 × I64) esWrap (by change (1 : Int) ≤ (2 : I64).toInt; decide) (by change (2 : I64).toInt ≤ 8; decide)
    have hnc_w : esWrap.n_cols = (2 : I64) := rfl
    have hnm_sm : u8ToI64 colSmall.nm = (1 : I64) := by dsimp only [colSmall]; decide
    have hnm_hg : u8ToI64 colHuge.nm = (2 : I64) := by dsimp only [colHuge]; decide
    have hsat1 : uop_sat_add (0 : I64) (1 : I64) = .ok (1 : I64) := by decide
    have hsatBig1 : uop_sat_add (0 : I64) (Int64.ofInt 4611686018427387904) =
        .ok (Int64.ofInt 4611686018427387904) := by decide
    have hsatBig2 : uop_sat_add (Int64.ofInt 4611686018427387904) (Int64.ofInt 4611686018427387904) =
        .ok (Int64.ofInt i64MaxInt) := by decide
    unfold filter_exact_min_support
    rw [hnc_f]
    simp only [Bool.false_eq_true, ↓reduceIte, derefMut, hnc_w, result_bind_ok]
    unfold rangeLoop
    simp only [show (0 : I64).toInt = 0 by decide, show (2 : I64).toInt = 2 by decide,
      show (0 : Int) < 2 by omega, ↓reduceIte, Int.sub_zero,
      show ((2 : Int).toNat) = 2 by decide]
    unfold rangeLoopNat
    simp only [hfg0, derefMut, result_bind_ok, result_pure, hnm_sm,
      show colSmall.sk = some { bands := #[{ exact_hashes := h1 }] } from rfl,
      Option.isNone_some, show ¬ ((1 : I64) > (32 : I64)) by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
      show (0 : I64).toInt = 0 by decide, show (1 : I64).toInt = 1 by decide,
      show (0 : Int) < 1 by omega, Int.sub_zero, show ((1 : Int).toNat) = 1 by decide,
      show ((0 : Int) + 1) = 1 by omega]
    unfold rangeLoopNat
    simp only [hsm_m0, show u8ToI64 (0 : U8) = (0 : I64) by decide, hlen1,
      show ¬ ((0 : I64) >= (1 : I64)) by decide, hsg_sm, hl1, hsat1,
      result_bind_ok, result_pure,
      show (-((1 : I64)) < (0 : I64)) by decide, decide_true, Bool.true_or, ↓reduceIte,
      hfg1, derefMut, hnm_hg,
      show colHuge.sk = some { bands := #[{ exact_hashes := hBig }] } from rfl,
      Option.isNone_some, show ¬ ((2 : I64) > (32 : I64)) by decide, decide_false, Bool.false_eq_true,
      show (0 : I64).toInt = 0 by decide, show (2 : I64).toInt = 2 by decide,
      show (0 : Int) < 2 by omega, Int.sub_zero, show ((2 : Int).toNat) = 2 by decide,
      show ((0 : Int) + 1) = 1 by omega]
    unfold rangeLoopNat
    simp only [hhg_m0, show u8ToI64 (0 : U8) = (0 : I64) by decide, hlenBig,
      show ¬ ((0 : I64) >= (1 : I64)) by decide, ↓reduceIte, hsg_hg, hlBig, hsatBig1,
      result_bind_ok, result_pure, show ((0 : Int) + 1) = 1 by omega, show ((1 : Int) + 1) = 2 by omega]
    unfold rangeLoopNat
    simp only [hhg_m1, show u8ToI64 (0 : U8) = (0 : I64) by decide, hlenBig,
      show ¬ ((0 : I64) >= (1 : I64)) by decide, ↓reduceIte, hsg_hg, hlBig, hsatBig2,
      result_bind_ok, result_pure,
      show ¬ (Int64.ofInt 0 < (0 : I64)) by decide,
      show ¬ (Int64.ofInt i64MaxInt < (1 : I64)) by decide,
      decide_false, Bool.false_or, Bool.false_eq_true]
    unfold rangeLoopNat
    simp only [result_bind_ok, result_pure,
      show ¬ (Int64.ofInt 0 < (0 : I64)) by decide,
      show ¬ (Int64.ofInt i64MaxInt < (1 : I64)) by decide,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rfl
  · have hfg0 : fixedGetI64 esMax.cols (Int64.ofInt 0) = .ok colMax := by
      rw [h0n, fixedGetI64_ofInt_ok esMax.cols 0 (by omega) (by unfold i64MaxInt; omega)]
      simp [esMax, bugMaxSet, colMax]
    have hm0 : fixedGetI64 colMax.matched (Int64.ofInt 0) = .ok (0 : U8) := by
      rw [h0n, fixedGetI64_ofInt_ok colMax.matched 0 (by omega) (by unfold i64MaxInt; omega)]
      simp [colMax]
    have hnc_f := @n_cols_guard_false (I64 × I64) esMax (by change (1 : Int) ≤ (1 : I64).toInt; decide) (by change (1 : I64).toInt ≤ 8; decide)
    have hnc_m : esMax.n_cols = (1 : I64) := rfl
    have hnm_m : u8ToI64 colMax.nm = (1 : I64) := by dsimp only [colMax]; decide
    have hsatMax : uop_sat_add (0 : I64) (Int64.ofInt i64MaxInt) = .ok (Int64.ofInt i64MaxInt) := by decide
    unfold filter_exact_min_support
    rw [hnc_f]
    simp only [Bool.false_eq_true, ↓reduceIte, derefMut, hnc_m, result_bind_ok]
    unfold rangeLoop
    simp only [show (0 : I64).toInt = 0 by decide, show (1 : I64).toInt = 1 by decide,
      show (0 : Int) < 1 by omega, ↓reduceIte, Int.sub_zero,
      show ((1 : Int).toNat) = 1 by decide]
    unfold rangeLoopNat
    simp only [hfg0, derefMut, result_bind_ok, result_pure, hnm_m,
      show colMax.sk = some { bands := #[{ exact_hashes := hMax }] } from rfl,
      Option.isNone_some, show ¬ ((1 : I64) > (32 : I64)) by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
      show (0 : I64).toInt = 0 by decide, show (1 : I64).toInt = 1 by decide,
      show (0 : Int) < 1 by omega, Int.sub_zero, show ((1 : Int).toNat) = 1 by decide,
      show ((0 : Int) + 1) = 1 by omega]
    unfold rangeLoopNat
    simp only [hm0, show u8ToI64 (0 : U8) = (0 : I64) by decide, hlenMax,
      show ¬ ((0 : I64) >= (1 : I64)) by decide, hsg_max, hlMax, hsatMax,
      result_bind_ok, result_pure,
      show (-((1 : I64)) < (0 : I64)) by decide, decide_true, Bool.true_or, ↓reduceIte]
    unfold rangeLoopNat
    simp only [result_bind_ok, result_pure,
      show (-((1 : I64)) < (0 : I64)) by decide, decide_true, Bool.true_or, ↓reduceIte]
    rfl

end TinyQueryVerified.Stage30FilterBandProof
