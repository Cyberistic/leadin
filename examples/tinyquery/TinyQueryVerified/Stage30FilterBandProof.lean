import TinyQueryVerified.Stage30FilterBandSpec

open LeadinTrusted
open TinyQueryVerified.Stage30FilterBandCaptured
open TinyQueryVerified.Stage30FilterBandSpec

namespace TinyQueryVerified.Stage30FilterBandProof

/-! ## Formal Proofs for Unmodified `tinybound/filter_band.odin`

Verifies all 4 captured procedures:
- `uop_sat_add`
- `filter_exact_freq`
- `filter_exact_min_support`
- `filter_exact_has`

Includes both positive soundness/termination/exactness theorems and machine-proven
counterexamples to real UB, non-termination, overflow, and false-negative bugs
in unmodified `tinyquery/tinybound/filter_band.odin`.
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

/-! ### Part 2: `filter_exact_freq` & `filter_exact_has` nil/empty fast-paths -/

/-- Nil and zero-column fast-paths for `filter_exact_freq` and `filter_exact_has`. -/
theorem filter_exact_freq_nil_and_empty (fuel : Nat) (es : Filter_Exact_Set) (h : U64) :
    filter_exact_freq fuel none h = .ok (Int64.ofInt i64MaxInt, false) ∧
    filter_exact_has fuel none h = .ok true ∧
    (es.n_cols = (0 : I64) →
      filter_exact_freq fuel (some es) h = .ok (Int64.ofInt i64MaxInt, false) ∧
      filter_exact_has fuel (some es) h = .ok true) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold filter_exact_freq; rfl
  · unfold filter_exact_has filter_exact_freq; rfl
  · intro h0
    have hf : filter_exact_freq fuel (some es) h = .ok (Int64.ofInt i64MaxInt, false) := by
      unfold filter_exact_freq
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut, h0, beq_self_eq_true,
        result_bind_ok, result_pure]
    refine ⟨hf, ?_⟩
    unfold filter_exact_has
    rw [hf]
    rfl

/-! ### Part 3: `pk_ht` exact linear-probe lookup, termination & completeness -/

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

private theorem pkHtProbe_some_of_zero (ht : OdinSlice U64) (h : U64) (hsz : 0 < ht.size) :
    ∀ (steps slot z : Nat), slot < ht.size → (hz : z < ht.size) → ht[z]'hz = (0 : U64) →
      (z + ht.size - slot) % ht.size < steps →
      ∃ b : Bool, pkHtProbe ht h slot steps = some b := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ hlt; omega
  | succ s ih =>
    intro slot z hslot hz hzero hdist
    unfold pkHtProbe
    simp only [hslot, ↓reduceDIte]
    by_cases hv0 : (ht[slot]'hslot == (0 : U64)) = true
    · exact ⟨false, by simp [hv0]⟩
    · simp only [hv0, Bool.false_eq_true, ↓reduceIte]
      by_cases hvh : (ht[slot]'hslot == h) = true
      · exact ⟨true, by simp [hvh]⟩
      · simp only [hvh, Bool.false_eq_true, ↓reduceIte]
        have hne : slot ≠ z := by
          intro heq; subst heq; exact hv0 (by simp [hzero])
        have hnext_lt : (slot + 1) % ht.size < ht.size := Nat.mod_lt _ hsz
        have hdist' : (z + ht.size - (slot + 1) % ht.size) % ht.size < s := by
          by_cases hs1 : slot + 1 < ht.size
          · rw [Nat.mod_eq_of_lt hs1]
            by_cases hzs : slot < z
            · have h1 : (z + ht.size - slot) % ht.size = z - slot := by
                have : z + ht.size - slot = (z - slot) + ht.size := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have h2 : (z + ht.size - (slot + 1)) % ht.size = z - (slot + 1) := by
                have : z + ht.size - (slot + 1) = (z - (slot + 1)) + ht.size := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
            · have h1 : (z + ht.size - slot) % ht.size = z + ht.size - slot :=
                Nat.mod_eq_of_lt (by omega)
              have h2 : (z + ht.size - (slot + 1)) % ht.size = z + ht.size - (slot + 1) :=
                Nat.mod_eq_of_lt (by omega)
              omega
          · have hlast : slot + 1 = ht.size := by omega
            rw [hlast, Nat.mod_self]
            have h1 : (z + ht.size - slot) % ht.size = z + 1 := by
              have : z + ht.size - slot = z + 1 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have h2 : (z + ht.size - 0) % ht.size = z := by
              rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
            omega
        exact ih ((slot + 1) % ht.size) z hnext_lt hz hzero hdist'

private theorem pkHtProbe_mono_fuel (ht : OdinSlice U64) (h : U64) :
    ∀ (steps1 steps2 slot : Nat) (b : Bool),
      steps1 ≤ steps2 → pkHtProbe ht h slot steps1 = some b →
      pkHtProbe ht h slot steps2 = some b := by
  intro steps1
  induction steps1 with
  | zero => intro _ _ _ _ heq; unfold pkHtProbe at heq; contradiction
  | succ s1 ih =>
    intro steps2 slot b hle heq
    cases steps2 with
    | zero => omega
    | succ s2 =>
      unfold pkHtProbe at heq ⊢
      by_cases hlt : slot < ht.size
      · simp only [hlt, ↓reduceDIte] at heq ⊢
        by_cases hv0 : (ht[slot]'hlt == (0 : U64)) = true
        · simp only [hv0, ↓reduceIte] at heq ⊢; exact heq
        · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at heq ⊢
          by_cases hvh : (ht[slot]'hlt == h) = true
          · simp only [hvh, ↓reduceIte] at heq ⊢; exact heq
          · simp only [hvh, Bool.false_eq_true, ↓reduceIte] at heq ⊢
            exact ih s2 ((slot + 1) % ht.size) b (by omega) heq
      · simp only [hlt, ↓reduceDIte] at heq; contradiction

private theorem pkHt_whileLoop_eq (es : Filter_Exact_Set) (h : U64) (k : Nat)
    (hk_eq : es.pk_ht.size = 2 ^ k) (hk_lt : 2 ^ k < 2 ^ 64)
    (cap : I64) (bounded : OdinBool) :
    ∀ (fuel : Nat) (slot : U64) (b : Bool),
      slot.toNat < es.pk_ht.size →
      pkHtProbe es.pk_ht h slot.toNat fuel = some b →
      whileLoop fuel
        (fun (__cst_3 : OdinBool × I64 × U64 × U64) => do
          let (__cst_3_bounded, __cst_3_cap, __cst_3_mask, __cst_3_slot) := __cst_3
          let _ := __cst_3_bounded
          let _ := __cst_3_cap
          let _ := __cst_3_mask
          let _ := __cst_3_slot
          pure true)
        (fun (__bst_4 : OdinBool × I64 × U64 × U64) => do
          let (__bst_4_bounded, __bst_4_cap, __bst_4_mask, __bst_4_slot) := __bst_4
          let mut bounded : OdinBool := __bst_4_bounded
          let mut cap : I64 := __bst_4_cap
          let mut mask : U64 := __bst_4_mask
          let mut slot : U64 := __bst_4_slot
          let __init_5 : U64 := (← sliceGetU64 es.pk_ht slot)
          let mut v : U64 := __init_5
          if (v == (0 : U64)) then do
            return LoopStep.ret ((0 : I64), true)
          if (v == h) then do
            return LoopStep.ret (Int64.ofInt i64MaxInt, false)
          let __asgn_6 : U64 := ((slot + (1 : U64)) &&& mask)
          slot := __asgn_6
          return LoopStep.cont (bounded, cap, mask, slot))
        (bounded, cap, UInt64.ofNat (2 ^ k - 1), slot) =
      .ok (.ret (if b then (Int64.ofInt i64MaxInt, false) else ((0 : I64), true))) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hprobe; unfold pkHtProbe at hprobe; contradiction
  | succ f ih =>
    intro slot b hslot hprobe
    unfold pkHtProbe at hprobe
    simp only [hslot, ↓reduceDIte] at hprobe
    unfold whileLoop
    simp only [result_pure, result_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [sliceGetU64_ok es.pk_ht slot hslot]
    simp only [result_bind_ok]
    by_cases hv0 : (es.pk_ht[slot.toNat]'hslot == (0 : U64)) = true
    · simp only [hv0, ↓reduceIte, Option.some.injEq] at hprobe
      subst hprobe
      simp only [hv0, ↓reduceIte, Bool.false_eq_true, result_bind_ok, result_pure]
    · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at hprobe ⊢
      by_cases hvh : (es.pk_ht[slot.toNat]'hslot == h) = true
      · simp only [hvh, ↓reduceIte, Option.some.injEq] at hprobe
        subst hprobe
        simp only [hvh, ↓reduceIte, result_bind_ok, result_pure]
      · simp only [hvh, Bool.false_eq_true, ↓reduceIte] at hprobe ⊢
        simp only [result_bind_ok, result_pure]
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
        rw [← hnext_to] at hprobe
        exact ih nextSlot b hnext_lt hprobe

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
      have hslot_mod : (slot + 0) % ht.size = slot := by rw [Nat.add_zero, Nat.mod_eq_of_lt hslot]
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

/-- Exact linear-probe lookup, guaranteed termination, zero UB, and membership soundness/completeness
of the `pk_ht` fast-path in `filter_exact_freq` and `filter_exact_has`. -/
theorem filter_exact_freq_pk_ht_exact_and_terminates
    (fuel : Nat) (es : Filter_Exact_Set) (h : U64)
    (hnc : es.n_cols ≠ (0 : I64)) (hpk : ValidPkHt es.pk_ht) (hfuel : es.pk_ht.size ≤ fuel) :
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
  rcases hpk with ⟨hpos, hmax, ⟨k, hk_eq⟩, ⟨z, hz, hzero⟩⟩
  have hnc_f : (es.n_cols == (0 : I64)) = false :=
    Bool.eq_false_iff.mpr (fun heq => hnc (beq_iff_eq.mp heq))
  have hlen := sliceLen_ok es.pk_ht hmax
  have hlen_gt0 : Int64.ofInt (es.pk_ht.size : Int) > (0 : I64) := by
    apply Int64.lt_iff_toInt_lt.mpr
    rw [int64_toInt_ofInt_nat es.pk_ht.size hmax]
    have h0 : (0 : I64).toInt = 0 := by decide
    omega
  constructor
  · intro h0
    subst h0
    have hf : filter_exact_freq fuel (some es) (0 : U64) =
        .ok (if es.pk_has_zero then Int64.ofInt i64MaxInt else (0 : I64), !es.pk_has_zero) := by
      unfold filter_exact_freq
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut, hnc_f,
        hlen, hlen_gt0, beq_self_eq_true, result_bind_ok, result_pure]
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
    have ⟨b, hb_sz⟩ := pkHtProbe_some_of_zero es.pk_ht h hpos es.pk_ht.size (h.toNat % es.pk_ht.size) z
      (Nat.mod_lt _ hpos) hz hzero (Nat.mod_lt _ hpos)
    have hb_fuel : pkHtProbe es.pk_ht h initSlot.toNat fuel = some b := by
      rw [hinit_to]
      exact pkHtProbe_mono_fuel es.pk_ht h es.pk_ht.size fuel _ b hfuel hb_sz
    have hcont : pkHtContains es.pk_ht h = b := by
      unfold pkHtContains; rw [hb_sz]; rfl
    have hf : filter_exact_freq fuel (some es) h =
        if pkHtContains es.pk_ht h then .ok (Int64.ofInt i64MaxInt, false) else .ok ((0 : I64), true) := by
      unfold filter_exact_freq
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut, hnc_f,
        hlen, hlen_gt0, hne0_f, result_bind_ok]
      rw [hmask, pkHt_whileLoop_eq es h k hk_eq hk_lt (0 : I64) false fuel initSlot b hinit_lt hb_fuel, hcont]
      cases b <;> rfl
    refine ⟨hf, ?_, ?_⟩
    · unfold filter_exact_has
      rw [hf]
      cases pkHtContains es.pk_ht h <;> rfl
    · intro hwp
      constructor
      · intro htrue
        rw [hcont] at htrue; subst htrue
        exact pkHtProbe_true_implies_mem es.pk_ht h es.pk_ht.size (h.toNat % es.pk_ht.size) hb_sz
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
    (es.n_cols ≠ (0 : I64) → es.pk_ht.size = 0 → es.has_tail_mask = true →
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
  · intro hnc hpk0 htm hrej
    have hnc_f : (es.n_cols == (0 : I64)) = false :=
      Bool.eq_false_iff.mpr (fun heq => hnc (beq_iff_eq.mp heq))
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
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut, hnc_f,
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
    (bounded : OdinBool) (cap : I64) (col_sat : OdinBool) (col_sum : I64) (found : OdinBool) :
    ∀ (f lo hi : Nat),
      lo ≤ hi → hi ≤ eh.size → hi - lo < 2 ^ f →
      (∀ i, i < lo → ∀ (hi_lt : i < eh.size), eh[i]'hi_lt < h) →
      (∀ j, hi ≤ j → ∀ (hj : j < eh.size), ¬ (eh[j]'hj < h)) →
      whileLoop (f + 1)
        (fun (__cst_23 : OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64) => do
          let (_, _, _, _, _, _, __cst_23_hi, __cst_23_lo, _) := __cst_23
          pure (__cst_23_lo < __cst_23_hi))
        (fun (__bst_24 : OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64) => (do
          let (__bst_24_bounded, __bst_24_cap, __bst_24_col_sat, __bst_24_col_sum, __bst_24_eh, __bst_24_found, __bst_24_hi, __bst_24_lo, __bst_24_n) := __bst_24
          let mut bounded : OdinBool := __bst_24_bounded
          let mut cap : I64 := __bst_24_cap
          let mut col_sat : OdinBool := __bst_24_col_sat
          let mut col_sum : I64 := __bst_24_col_sum
          let mut eh : OdinSlice U64 := __bst_24_eh
          let mut found : OdinBool := __bst_24_found
          let mut hi : I64 := __bst_24_hi
          let mut lo : I64 := __bst_24_lo
          let mut n : I64 := __bst_24_n
          let __init_25 : I64 := (lo + (← i64Div (hi - lo) (2 : I64)))
          let mut mid : I64 := __init_25
          if ((← sliceGet eh mid) < h) then do
            let __asgn_26 : I64 := (mid + (1 : I64))
            lo := __asgn_26
          else do
            let __asgn_27 : I64 := mid
            hi := __asgn_27
          return LoopStep.cont (bounded, cap, col_sat, col_sum, eh, found, hi, lo, n) :
            Result (LoopStep (OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64) ρ)))
        (bounded, cap, col_sat, col_sum, eh, found, Int64.ofInt (hi : Int), Int64.ofInt (lo : Int), Int64.ofInt (eh.size : Int)) =
      .ok (.done (bounded, cap, col_sat, col_sum, eh, found,
        Int64.ofInt (lowerBound eh h : Int), Int64.ofInt (lowerBound eh h : Int), Int64.ofInt (eh.size : Int))) := by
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
    (_hbands_sz : (sk.bands.size : Int) ≤ i64MaxInt)
    (hvalid : ∀ (mi : Nat) (_ : mi < col.nm.toNat) (hmi32 : mi < 32),
      let bi := (col.matched[mi]'hmi32).toNat
      ∃ hbi : bi < sk.bands.size,
        let b := sk.bands[bi]'hbi
        (b.exact_hashes.size : Int) ≤ i64MaxInt ∧
        (b.exact_freqs.size : Int) ≤ i64MaxInt ∧
        SortedU64 b.exact_hashes)
    (bounded : OdinBool) (cap : I64) :
    ∀ (rem mi : Nat) (found : OdinBool) (colSum : Nat) (colSat : OdinBool),
      mi + rem = col.nm.toNat →
      colSum ≤ mi * 65534 →
      rangeLoopNat (mi : Int) rem (bounded, cap, colSat, Int64.ofInt (colSum : Int), found)
        (fun (mi_i : I64) (__bst_17 : OdinBool × I64 × OdinBool × I64 × OdinBool) => (do
          let (__bst_17_bounded, __bst_17_cap, __bst_17_col_sat, __bst_17_col_sum, __bst_17_found) := __bst_17
          let mut bounded : OdinBool := __bst_17_bounded
          let mut cap : I64 := __bst_17_cap
          let mut col_sat : OdinBool := __bst_17_col_sat
          let mut col_sum : I64 := __bst_17_col_sum
          let mut found : OdinBool := __bst_17_found
          let __roaddr_18 : Filter_Band_Cell := (← sliceGetU64 ((← derefMut col.sk).bands) (u8ToU64 (← fixedGetI64 col.matched mi_i)))
          let band : Option Filter_Band_Cell := some __roaddr_18
          let __init_19 : OdinSlice U64 := (← derefMut band).exact_hashes
          let mut eh : OdinSlice U64 := __init_19
          let __init_20 : I64 := (← sliceLen eh)
          let mut n : I64 := __init_20
          if (← (if (← (if (n == (0 : I64)) then pure true else (do pure (h < (← sliceGet eh (0 : I64)))))) then pure true else (do pure (h > (← sliceGet eh (n - (1 : I64))))))) then do
            return LoopStep.cont (bounded, cap, col_sat, col_sum, found)
          let __init_21 : I64 := (0 : I64)
          let __init_22 : I64 := n
          let mut lo : I64 := __init_21
          let mut hi : I64 := __init_22
          match ← whileLoop fuel
            (fun (__cst_23 : OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64) => do
              let (__cst_23_bounded, __cst_23_cap, __cst_23_col_sat, __cst_23_col_sum, __cst_23_eh, __cst_23_found, __cst_23_hi, __cst_23_lo, __cst_23_n) := __cst_23
              let bounded : OdinBool := __cst_23_bounded
              let cap : I64 := __cst_23_cap
              let col_sat : OdinBool := __cst_23_col_sat
              let col_sum : I64 := __cst_23_col_sum
              let eh : OdinSlice U64 := __cst_23_eh
              let found : OdinBool := __cst_23_found
              let hi : I64 := __cst_23_hi
              let lo : I64 := __cst_23_lo
              let n : I64 := __cst_23_n
              pure (lo < hi))
            (fun (__bst_24 : OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64) => do
              let (__bst_24_bounded, __bst_24_cap, __bst_24_col_sat, __bst_24_col_sum, __bst_24_eh, __bst_24_found, __bst_24_hi, __bst_24_lo, __bst_24_n) := __bst_24
              let mut bounded : OdinBool := __bst_24_bounded
              let mut cap : I64 := __bst_24_cap
              let mut col_sat : OdinBool := __bst_24_col_sat
              let mut col_sum : I64 := __bst_24_col_sum
              let mut eh : OdinSlice U64 := __bst_24_eh
              let mut found : OdinBool := __bst_24_found
              let mut hi : I64 := __bst_24_hi
              let mut lo : I64 := __bst_24_lo
              let mut n : I64 := __bst_24_n
              let __init_25 : I64 := (lo + (← i64Div (hi - lo) (2 : I64)))
              let mut mid : I64 := __init_25
              if ((← sliceGet eh mid) < h) then do
                let __asgn_26 : I64 := (mid + (1 : I64))
                lo := __asgn_26
              else do
                let __asgn_27 : I64 := mid
                hi := __asgn_27
              return LoopStep.cont (bounded, cap, col_sat, col_sum, eh, found, hi, lo, n))
            (bounded, cap, col_sat, col_sum, eh, found, hi, lo, n) with
          | .ret __lret_28 => return LoopStep.ret __lret_28
          | .done __ldone_29 => do
            let (__ldone_29_bounded, __ldone_29_cap, __ldone_29_col_sat, __ldone_29_col_sum, __ldone_29_eh, __ldone_29_found, __ldone_29_hi, __ldone_29_lo, __ldone_29_n) := __ldone_29
            bounded := __ldone_29_bounded
            cap := __ldone_29_cap
            col_sat := __ldone_29_col_sat
            col_sum := __ldone_29_col_sum
            eh := __ldone_29_eh
            found := __ldone_29_found
            hi := __ldone_29_hi
            lo := __ldone_29_lo
            n := __ldone_29_n
          if (← (if (lo < n) then (do pure ((← sliceGet eh lo) == h)) else pure false)) then do
            let __asgn_30 : OdinBool := true
            found := __asgn_30
            if ((← sliceLen (← derefMut band).exact_freqs) == n) then do
              let __init_31 : U16 := (← sliceGet (← derefMut band).exact_freqs lo)
              let mut v : U16 := __init_31
              if (v >= (65535 : U16)) then do
                let __asgn_32 : OdinBool := true
                col_sat := __asgn_32
              else do
                let __asgn_33 : I64 := (← uop_sat_add col_sum (u16ToI64 v))
                col_sum := __asgn_33
            else do
              let __asgn_34 : OdinBool := true
              col_sat := __asgn_34
          return LoopStep.cont (bounded, cap, col_sat, col_sum, found) :
            Result (LoopStep (OdinBool × I64 × OdinBool × I64 × OdinBool) (I64 × OdinBool)))) =
      let res := colLookupAux sk col.matched h mi rem found colSum colSat
      (.ok (.done (bounded, cap, res.2.2, Int64.ofInt (res.2.1 : Int), res.1)) :
        Result (LoopOut (OdinBool × I64 × OdinBool × I64 × OdinBool) (I64 × OdinBool))) := by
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
          let __roaddr_18 : Filter_Band_Cell := (← sliceGetU64 ((← derefMut col.sk).bands) (u8ToU64 (← fixedGetI64 col.matched (Int64.ofInt (mi : Int)))))
          let band' : Option Filter_Band_Cell := some __roaddr_18
          let __init_19 : OdinSlice U64 := (← derefMut band').exact_hashes
          let mut eh' : OdinSlice U64 := __init_19
          let __init_20 : I64 := (← sliceLen eh')
          let mut n : I64 := __init_20
          if (← (if (← (if (n == (0 : I64)) then pure true else (do pure (h < (← sliceGet eh' (0 : I64)))))) then pure true else (do pure (h > (← sliceGet eh' (n - (1 : I64))))))) then do
            return LoopStep.cont (bounded, cap, colSat, Int64.ofInt (colSum : Int), found)
          let __init_21 : I64 := (0 : I64)
          let __init_22 : I64 := n
          let mut lo : I64 := __init_21
          let mut hi : I64 := __init_22
          match ← whileLoop fuel
            (fun (__cst_23 : OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64) => do
              let (__cst_23_bounded, __cst_23_cap, __cst_23_col_sat, __cst_23_col_sum, __cst_23_eh, __cst_23_found, __cst_23_hi, __cst_23_lo, __cst_23_n) := __cst_23
              let _ := __cst_23_bounded
              let _ := __cst_23_cap
              let _ := __cst_23_col_sat
              let _ := __cst_23_col_sum
              let _ := __cst_23_eh
              let _ := __cst_23_found
              let hi : I64 := __cst_23_hi
              let lo : I64 := __cst_23_lo
              let _ := __cst_23_n
              pure (lo < hi))
            (fun (__bst_24 : OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64) => do
              let (__bst_24_bounded, __bst_24_cap, __bst_24_col_sat, __bst_24_col_sum, __bst_24_eh, __bst_24_found, __bst_24_hi, __bst_24_lo, __bst_24_n) := __bst_24
              let mut bounded : OdinBool := __bst_24_bounded
              let mut cap : I64 := __bst_24_cap
              let mut col_sat : OdinBool := __bst_24_col_sat
              let mut col_sum : I64 := __bst_24_col_sum
              let mut eh : OdinSlice U64 := __bst_24_eh
              let mut found : OdinBool := __bst_24_found
              let mut hi : I64 := __bst_24_hi
              let mut lo : I64 := __bst_24_lo
              let mut n : I64 := __bst_24_n
              let __init_25 : I64 := (lo + (← i64Div (hi - lo) (2 : I64)))
              let mut mid : I64 := __init_25
              if ((← sliceGet eh mid) < h) then do
                let __asgn_26 : I64 := (mid + (1 : I64))
                lo := __asgn_26
              else do
                let __asgn_27 : I64 := mid
                hi := __asgn_27
              return LoopStep.cont (bounded, cap, col_sat, col_sum, eh, found, hi, lo, n))
            (bounded, cap, colSat, Int64.ofInt (colSum : Int), eh', found, hi, lo, n) with
          | .ret __lret_28 => return LoopStep.ret __lret_28
          | .done __ldone_29 => do
            let (__ldone_29_bounded, __ldone_29_cap, __ldone_29_col_sat, __ldone_29_col_sum, __ldone_29_eh, __ldone_29_found, __ldone_29_hi, __ldone_29_lo, __ldone_29_n) := __ldone_29
            let mut bounded' : OdinBool := __ldone_29_bounded
            let mut cap' : I64 := __ldone_29_cap
            let mut col_sat' : OdinBool := __ldone_29_col_sat
            let mut col_sum' : I64 := __ldone_29_col_sum
            eh' := __ldone_29_eh
            let mut found' : OdinBool := __ldone_29_found
            hi := __ldone_29_hi
            lo := __ldone_29_lo
            n := __ldone_29_n
            if (← (if (lo < n) then (do pure ((← sliceGet eh' lo) == h)) else pure false)) then do
              let __asgn_30 : OdinBool := true
              found' := __asgn_30
              if ((← sliceLen (← derefMut band').exact_freqs) == n) then do
                let __init_31 : U16 := (← sliceGet (← derefMut band').exact_freqs lo)
                let mut v : U16 := __init_31
                if (v >= (65535 : U16)) then do
                  let __asgn_32 : OdinBool := true
                  col_sat' := __asgn_32
                else do
                  let __asgn_33 : I64 := (← uop_sat_add col_sum' (u16ToI64 v))
                  col_sum' := __asgn_33
              else do
                let __asgn_34 : OdinBool := true
                col_sat' := __asgn_34
            return LoopStep.cont (bounded', cap', col_sat', col_sum', found')) :
          Result (LoopStep (OdinBool × I64 × OdinBool × I64 × OdinBool) (I64 × OdinBool))) =
        let (bf, bv, bsat) := bandLookupSpec band h
        .ok (.cont (bounded, cap, if bf then (colSat || bsat) else colSat,
          Int64.ofInt ((if bf then (if bsat then colSum else colSum + bv) else colSum : Nat) : Int),
          if bf then true else found)) := by
      simp only [hsk, derefMut, result_bind_ok]
      rw [fixedGetI64_ofInt_ok col.matched mi hmi32 (by unfold i64MaxInt; omega)]
      simp only [result_bind_ok]
      rw [sliceGetU64_ok sk.bands (u8ToU64 (col.matched[mi]'hmi32)) (by rw [u8ToU64_toNat]; exact hbi)]
      have hband_eq : sk.bands[(u8ToU64 (col.matched[mi]'hmi32)).toNat]'(by rw [u8ToU64_toNat]; exact hbi) = band := by
        dsimp only [band]; simp [u8ToU64_toNat]
      rw [hband_eq]
      simp only [result_bind_ok, derefMut]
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
              bounded cap colSat (Int64.ofInt (colSum : Int)) found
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
    have hfinish : ∀ (body : I64 → (OdinBool × I64 × OdinBool × I64 × OdinBool) →
          Result (LoopStep (OdinBool × I64 × OdinBool × I64 × OdinBool) (I64 × OdinBool)))
        (hih : ∀ (f' : OdinBool) (s' : Nat) (st' : OdinBool), s' ≤ (mi + 1) * 65534 →
          rangeLoopNat ((mi + 1 : Nat) : Int) r (bounded, cap, st', Int64.ofInt (s' : Int), f') body =
            let res := colLookupAux sk col.matched h (mi + 1) r f' s' st'
            .ok (.done (bounded, cap, res.2.2, Int64.ofInt (res.2.1 : Int), res.1)))
        (bl : Bool × Nat × Bool), bl.2.1 ≤ 65534 →
        rangeLoopNat ((mi + 1 : Nat) : Int) r
          (bounded, cap, if bl.1 then (colSat || bl.2.2) else colSat,
           Int64.ofInt ((if bl.1 then (if bl.2.2 then colSum else colSum + bl.2.1) else colSum : Nat) : Int),
           if bl.1 then true else found) body =
        let res :=
          let (bf, bv, bsat) := bl
          if bf then
            colLookupAux sk col.matched h (mi + 1) r true (if bsat then colSum else colSum + bv) (colSat || bsat)
          else
            colLookupAux sk col.matched h (mi + 1) r found colSum colSat
        .ok (.done (bounded, cap, res.2.2, Int64.ofInt (res.2.1 : Int), res.1)) := by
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
  have hnc_ne0 : (es.n_cols == (0 : I64)) = false := by
    apply Bool.eq_false_iff.mpr
    intro heq
    have hto := congrArg Int64.toInt (beq_iff_eq.mp heq)
    have h0to : (0 : I64).toInt = 0 := by decide
    omega
  have hlen0 : sliceLen es.pk_ht = .ok (0 : I64) := by
    rw [sliceLen_ok es.pk_ht (by rw [hpk0]; unfold i64MaxInt; omega), hpk0]; rfl
  have hgt0 : ¬ ((0 : I64) > (0 : I64)) := by decide
  have houter :
      ∀ (rem ci : Nat) (cap : Int) (bounded : OdinBool),
        ci + rem = es.n_cols.toInt.toNat →
        0 ≤ cap → cap ≤ i64MaxInt →
        rangeLoopNat (ci : Int) rem (bounded, Int64.ofInt cap)
          (fun (ci_i : I64) (__bst_11 : OdinBool × I64) => (do
            let (__bst_11_bounded, __bst_11_cap) := __bst_11
            let mut bounded : OdinBool := __bst_11_bounded
            let mut cap : I64 := __bst_11_cap
            let __roaddr_12 : Filter_Band_Exact_Col := (← fixedGetI64 es.cols ci_i)
            let col : Option Filter_Band_Exact_Col := some __roaddr_12
            let mut found : OdinBool := false
            let mut col_sum : I64 := (0 : I64)
            let mut col_sat : OdinBool := false
            match ← rangeLoop (0 : I64) (u8ToI64 (← derefMut col).nm) (bounded, cap, col_sat, col_sum, found)
              (fun (mi : I64) (__bst_17 : OdinBool × I64 × OdinBool × I64 × OdinBool) => do
                let (__bst_17_bounded, __bst_17_cap, __bst_17_col_sat, __bst_17_col_sum, __bst_17_found) := __bst_17
                let mut bounded : OdinBool := __bst_17_bounded
                let mut cap : I64 := __bst_17_cap
                let mut col_sat : OdinBool := __bst_17_col_sat
                let mut col_sum : I64 := __bst_17_col_sum
                let mut found : OdinBool := __bst_17_found
                let __roaddr_18 : Filter_Band_Cell := (← sliceGetU64 ((← derefMut ((← derefMut col).sk)).bands) (u8ToU64 (← fixedGetI64 ((← derefMut col).matched) mi)))
                let band : Option Filter_Band_Cell := some __roaddr_18
                let __init_19 : OdinSlice U64 := (← derefMut band).exact_hashes
                let mut eh : OdinSlice U64 := __init_19
                let __init_20 : I64 := (← sliceLen eh)
                let mut n : I64 := __init_20
                if (← (if (← (if (n == (0 : I64)) then pure true else (do pure (h < (← sliceGet eh (0 : I64)))))) then pure true else (do pure (h > (← sliceGet eh (n - (1 : I64))))))) then do
                  return LoopStep.cont (bounded, cap, col_sat, col_sum, found)
                let __init_21 : I64 := (0 : I64)
                let __init_22 : I64 := n
                let mut lo : I64 := __init_21
                let mut hi : I64 := __init_22
                match ← whileLoop fuel
                  (fun (__cst_23 : OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64) => do
                    let (_, _, _, _, _, _, __cst_23_hi, __cst_23_lo, _) := __cst_23
                    pure (__cst_23_lo < __cst_23_hi))
                  (fun (__bst_24 : OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64) => do
                    let (__bst_24_bounded, __bst_24_cap, __bst_24_col_sat, __bst_24_col_sum, __bst_24_eh, __bst_24_found, __bst_24_hi, __bst_24_lo, __bst_24_n) := __bst_24
                    let mut bounded : OdinBool := __bst_24_bounded
                    let mut cap : I64 := __bst_24_cap
                    let mut col_sat : OdinBool := __bst_24_col_sat
                    let mut col_sum : I64 := __bst_24_col_sum
                    let mut eh : OdinSlice U64 := __bst_24_eh
                    let mut found : OdinBool := __bst_24_found
                    let mut hi : I64 := __bst_24_hi
                    let mut lo : I64 := __bst_24_lo
                    let mut n : I64 := __bst_24_n
                    let __init_25 : I64 := (lo + (← i64Div (hi - lo) (2 : I64)))
                    let mut mid : I64 := __init_25
                    if ((← sliceGet eh mid) < h) then do
                      let __asgn_26 : I64 := (mid + (1 : I64))
                      lo := __asgn_26
                    else do
                      let __asgn_27 : I64 := mid
                      hi := __asgn_27
                    return LoopStep.cont (bounded, cap, col_sat, col_sum, eh, found, hi, lo, n))
                  (bounded, cap, col_sat, col_sum, eh, found, hi, lo, n) with
                | .ret __lret_28 => return LoopStep.ret __lret_28
                | .done __ldone_29 => do
                  let (__ldone_29_bounded, __ldone_29_cap, __ldone_29_col_sat, __ldone_29_col_sum, __ldone_29_eh, __ldone_29_found, __ldone_29_hi, __ldone_29_lo, __ldone_29_n) := __ldone_29
                  bounded := __ldone_29_bounded
                  cap := __ldone_29_cap
                  col_sat := __ldone_29_col_sat
                  col_sum := __ldone_29_col_sum
                  eh := __ldone_29_eh
                  found := __ldone_29_found
                  hi := __ldone_29_hi
                  lo := __ldone_29_lo
                  n := __ldone_29_n
                if (← (if (lo < n) then (do pure ((← sliceGet eh lo) == h)) else pure false)) then do
                  let __asgn_30 : OdinBool := true
                  found := __asgn_30
                  if ((← sliceLen (← derefMut band).exact_freqs) == n) then do
                    let __init_31 : U16 := (← sliceGet (← derefMut band).exact_freqs lo)
                    let mut v : U16 := __init_31
                    if (v >= (65535 : U16)) then do
                      let __asgn_32 : OdinBool := true
                      col_sat := __asgn_32
                    else do
                      let __asgn_33 : I64 := (← uop_sat_add col_sum (u16ToI64 v))
                      col_sum := __asgn_33
                  else do
                    let __asgn_34 : OdinBool := true
                    col_sat := __asgn_34
                return LoopStep.cont (bounded, cap, col_sat, col_sum, found)) with
            | .ret __lret_35 => return LoopStep.ret __lret_35
            | .done __ldone_36 => do
              let (__ldone_36_bounded, __ldone_36_cap, __ldone_36_col_sat, __ldone_36_col_sum, __ldone_36_found) := __ldone_36
              bounded := __ldone_36_bounded
              cap := __ldone_36_cap
              col_sat := __ldone_36_col_sat
              col_sum := __ldone_36_col_sum
              found := __ldone_36_found
            if (!(found)) then do
              return LoopStep.ret ((0 : I64), true)
            if ((!(col_sat)) && (col_sum < cap)) then do
              let __asgn_37 : I64 := col_sum
              cap := __asgn_37
              let __asgn_38 : OdinBool := true
              bounded := __asgn_38
            return LoopStep.cont (bounded, cap) :
              Result (LoopStep (OdinBool × I64) (I64 × OdinBool)))) =
        let res := exactColsSpecAux es.cols h ci rem cap bounded
        if (∀ j, ci ≤ j → j < ci + rem → ∀ hj : j < 8, (colLookupSpec (es.cols[j]'hj) h).1 = true) then
          (.ok (.done (res.2, Int64.ofInt res.1)) : Result (LoopOut (OdinBool × I64) (I64 × OdinBool)))
        else
          (.ok (.ret ((0 : I64), true)) : Result (LoopOut (OdinBool × I64) (I64 × OdinBool))) := by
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
      rw [hderef_col]
      simp only [result_bind_ok]
      have h0to : (0 : I64).toInt = 0 := by decide
      have hnm_to : (u8ToI64 (es.cols[ci]'hci8).nm).toInt = ((es.cols[ci]'hci8).nm.toNat : Int) := by
        rw [u8ToI64_eq, int64_toInt_ofInt_nat _ (by unfold i64MaxInt; omega)]
      have hinner_res :
          rangeLoop (0 : I64) (u8ToI64 (es.cols[ci]'hci8).nm) (bounded, Int64.ofInt cap, false, (0 : I64), false)
            (fun (mi : I64) (__bst_17 : OdinBool × I64 × OdinBool × I64 × OdinBool) => (do
              let (__bst_17_bounded, __bst_17_cap, __bst_17_col_sat, __bst_17_col_sum, __bst_17_found) := __bst_17
              let mut bounded : OdinBool := __bst_17_bounded
              let mut cap : I64 := __bst_17_cap
              let mut col_sat : OdinBool := __bst_17_col_sat
              let mut col_sum : I64 := __bst_17_col_sum
              let mut found : OdinBool := __bst_17_found
              let __roaddr_18 : Filter_Band_Cell := (← sliceGetU64 ((← derefMut (es.cols[ci]'hci8).sk).bands) (u8ToU64 (← fixedGetI64 (es.cols[ci]'hci8).matched mi)))
              let band : Option Filter_Band_Cell := some __roaddr_18
              let __init_19 : OdinSlice U64 := (← derefMut band).exact_hashes
              let mut eh : OdinSlice U64 := __init_19
              let __init_20 : I64 := (← sliceLen eh)
              let mut n : I64 := __init_20
              if (← (if (← (if (n == (0 : I64)) then pure true else (do pure (h < (← sliceGet eh (0 : I64)))))) then pure true else (do pure (h > (← sliceGet eh (n - (1 : I64))))))) then do
                return LoopStep.cont (bounded, cap, col_sat, col_sum, found)
              let __init_21 : I64 := (0 : I64)
              let __init_22 : I64 := n
              let mut lo : I64 := __init_21
              let mut hi : I64 := __init_22
              match ← whileLoop fuel
                (fun (__cst_23 : OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64) => do
                  let (_, _, _, _, _, _, __cst_23_hi, __cst_23_lo, _) := __cst_23
                  pure (__cst_23_lo < __cst_23_hi))
                (fun (__bst_24 : OdinBool × I64 × OdinBool × I64 × OdinSlice U64 × OdinBool × I64 × I64 × I64) => do
                  let (__bst_24_bounded, __bst_24_cap, __bst_24_col_sat, __bst_24_col_sum, __bst_24_eh, __bst_24_found, __bst_24_hi, __bst_24_lo, __bst_24_n) := __bst_24
                  let mut bounded : OdinBool := __bst_24_bounded
                  let mut cap : I64 := __bst_24_cap
                  let mut col_sat : OdinBool := __bst_24_col_sat
                  let mut col_sum : I64 := __bst_24_col_sum
                  let mut eh : OdinSlice U64 := __bst_24_eh
                  let mut found : OdinBool := __bst_24_found
                  let mut hi : I64 := __bst_24_hi
                  let mut lo : I64 := __bst_24_lo
                  let mut n : I64 := __bst_24_n
                  let __init_25 : I64 := (lo + (← i64Div (hi - lo) (2 : I64)))
                  let mut mid : I64 := __init_25
                  if ((← sliceGet eh mid) < h) then do
                    let __asgn_26 : I64 := (mid + (1 : I64))
                    lo := __asgn_26
                  else do
                    let __asgn_27 : I64 := mid
                    hi := __asgn_27
                  return LoopStep.cont (bounded, cap, col_sat, col_sum, eh, found, hi, lo, n))
                (bounded, cap, col_sat, col_sum, eh, found, hi, lo, n) with
              | .ret __lret_28 => return LoopStep.ret __lret_28
              | .done __ldone_29 => do
                let (__ldone_29_bounded, __ldone_29_cap, __ldone_29_col_sat, __ldone_29_col_sum, __ldone_29_eh, __ldone_29_found, __ldone_29_hi, __ldone_29_lo, __ldone_29_n) := __ldone_29
                bounded := __ldone_29_bounded
                cap := __ldone_29_cap
                col_sat := __ldone_29_col_sat
                col_sum := __ldone_29_col_sum
                eh := __ldone_29_eh
                found := __ldone_29_found
                hi := __ldone_29_hi
                lo := __ldone_29_lo
                n := __ldone_29_n
              if (← (if (lo < n) then (do pure ((← sliceGet eh lo) == h)) else pure false)) then do
                let __asgn_30 : OdinBool := true
                found := __asgn_30
                if ((← sliceLen (← derefMut band).exact_freqs) == n) then do
                  let __init_31 : U16 := (← sliceGet (← derefMut band).exact_freqs lo)
                  let mut v : U16 := __init_31
                  if (v >= (65535 : U16)) then do
                    let __asgn_32 : OdinBool := true
                    col_sat := __asgn_32
                  else do
                    let __asgn_33 : I64 := (← uop_sat_add col_sum (u16ToI64 v))
                    col_sum := __asgn_33
                else do
                  let __asgn_34 : OdinBool := true
                  col_sat := __asgn_34
              return LoopStep.cont (bounded, cap, col_sat, col_sum, found) :
                Result (LoopStep (OdinBool × I64 × OdinBool × I64 × OdinBool) (I64 × OdinBool)))) =
            let res := colLookupSpec (es.cols[ci]'hci8) h
            .ok (.done (bounded, Int64.ofInt cap, res.2.2, Int64.ofInt (res.2.1 : Int), res.1)) := by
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
            bounded (Int64.ofInt cap) (es.cols[ci]'hci8).nm.toNat 0 false 0 false (by omega) (by omega)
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
    have hdes : derefMut (some es) = .ok es := rfl
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hdes, hnc_ne0,
      hlen0, hgt0, result_bind_ok]
    rw [show (pure false : Result OdinBool) = .ok false from rfl]
    simp only [result_bind_ok, Bool.false_eq_true, ↓reduceIte]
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

private theorem minSupportSpecAux_opt (cols : Vector Filter_Band_Exact_Col 8) :
    ∀ (rem ci : Nat) (bestIdx bestSum : Int),
      ci + rem ≤ 8 →
      bestIdx < (ci : Int) →
      (bestIdx = -1 ∨ (0 ≤ bestIdx ∧ bestIdx < (ci : Int))) →
      (∀ j, ci ≤ j → j < ci + rem → ∀ hj : j < 8, (colSupportSpec (cols[j]'hj) : Int) < i64MaxInt) →
      (minSupportSpecAux cols ci rem bestIdx bestSum).2 ≤ bestSum ∧
      (∀ j, ci ≤ j → j < ci + rem → ∀ hj : j < 8,
        (minSupportSpecAux cols ci rem bestIdx bestSum).2 ≤ (colSupportSpec (cols[j]'hj) : Int)) ∧
      ((rem > 0 ∧ bestSum = i64MaxInt) →
        0 ≤ (minSupportSpecAux cols ci rem bestIdx bestSum).1 ∧
        (minSupportSpecAux cols ci rem bestIdx bestSum).1 < ((ci + rem : Nat) : Int)) := by
  intro rem
  induction rem with
  | zero =>
    intro ci bestIdx bestSum _ _ _ _
    unfold minSupportSpecAux
    exact ⟨Int.le_refl _, fun _ _ _ _ => by omega, fun ⟨h, _⟩ => by omega⟩
  | succ r ih =>
    intro ci bestIdx bestSum hle hlt hinv hall
    unfold minSupportSpecAux
    have hci : ci < 8 := by omega
    simp only [hci, ↓reduceDIte]
    have hall' : ∀ j, ci + 1 ≤ j → j < ci + 1 + r → ∀ hj : j < 8, (colSupportSpec (cols[j]'hj) : Int) < i64MaxInt :=
      fun j h1 h2 hj => hall j (by omega) (by omega) hj
    by_cases hbetter : (colSupportSpec (cols[ci]'hci) : Int) < bestSum
    · simp only [hbetter, ↓reduceIte]
      have ⟨h1, h2, _⟩ := ih (ci + 1) (ci : Int) (colSupportSpec (cols[ci]'hci) : Int) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) hall'
      have hidx_range : ∀ (rem' ci' : Nat) (bi bs : Int),
          ci' + rem' ≤ 8 → 0 ≤ bi → bi < (ci' : Int) →
          0 ≤ (minSupportSpecAux cols ci' rem' bi bs).1 ∧
          (minSupportSpecAux cols ci' rem' bi bs).1 < ((ci' + rem' : Nat) : Int) := by
        intro rem'
        induction rem' with
        | zero => intro _ _ _ _ h0 hlt'; unfold minSupportSpecAux; omega
        | succ r' ih' =>
          intro ci' bi bs hle' h0 hlt'
          unfold minSupportSpecAux
          have hci' : ci' < 8 := by omega
          simp only [hci', ↓reduceDIte]
          split
          · have := ih' (ci' + 1) (ci' : Int) (colSupportSpec (cols[ci']'hci') : Int) (by omega) (by omega) (by omega); omega
          · have := ih' (ci' + 1) bi bs (by omega) h0 (by omega); omega
      refine ⟨by omega, ?_, fun _ => ?_⟩
      · intro j hge hltj hj
        by_cases heq : j = ci
        · subst heq; exact h1
        · exact h2 j (by omega) (by omega) hj
      · have := hidx_range r (ci + 1) (ci : Int) (colSupportSpec (cols[ci]'hci) : Int) (by omega) (by omega) (by omega)
        omega
    · simp only [hbetter, ↓reduceIte]
      have hinv' : bestIdx = -1 ∨ (0 ≤ bestIdx ∧ bestIdx < ((ci + 1 : Nat) : Int)) := by
        rcases hinv with rfl | ⟨hbi0, hbi1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hbi0, by omega⟩
      have ⟨h1, h2, _⟩ := ih (ci + 1) bestIdx bestSum (by omega) (by omega) hinv' hall'
      refine ⟨h1, ?_, ?_⟩
      · intro j hge hltj hj
        by_cases heq : j = ci
        · subst heq; omega
        · exact h2 j (by omega) (by omega) hj
      · intro ⟨_, hmax⟩
        have hcur := hall ci (Nat.le_refl _) (by omega) hci
        omega

/-- Exact specification, UB-freedom, valid index bounds, and global optimality of
`filter_exact_min_support` on all well-formed non-overflowing `Filter_Exact_Set` inputs. -/
theorem filter_exact_min_support_exact_and_bounds (es : Filter_Exact_Set) :
    filter_exact_min_support none = .ok ((-1 : I64), Int64.ofInt i64MaxInt) ∧
    (es.n_cols = (0 : I64) →
      filter_exact_min_support (some es) = .ok ((-1 : I64), Int64.ofInt i64MaxInt)) ∧
    (ValidExactSet es →
      (∀ (ci : Nat) (_ : ci < es.n_cols.toInt.toNat) (hci8 : ci < 8),
        (colSupportSpec (es.cols[ci]'hci8) : Int) < i64MaxInt) →
      filter_exact_min_support (some es) =
        .ok (Int64.ofInt (minSupportSpec es).1, Int64.ofInt (minSupportSpec es).2) ∧
      0 ≤ (minSupportSpec es).1 ∧ (minSupportSpec es).1 < es.n_cols.toInt ∧
      ∀ (ci : Nat) (_ : ci < es.n_cols.toInt.toNat) (hci8 : ci < 8),
        (minSupportSpec es).2 ≤ (colSupportSpec (es.cols[ci]'hci8) : Int)) := by
  refine ⟨by unfold filter_exact_min_support; rfl, ?_, ?_⟩
  · intro h0; unfold filter_exact_min_support
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut, h0, beq_self_eq_true,
      result_bind_ok, result_pure]
  · intro hvalid hno_ovf
    classical
  rcases hvalid with ⟨hnc_lo, hnc_hi, _, hcols_valid⟩
    have hnc_ne0 : (es.n_cols == (0 : I64)) = false := by
      apply Bool.eq_false_iff.mpr
      intro heq
      have hto := congrArg Int64.toInt (beq_iff_eq.mp heq)
      have h0to : (0 : I64).toInt = 0 := by decide
      omega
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
        (colSupportAux sk col.matched mi rem acc : Int) < i64MaxInt →
        rangeLoopNat (mi : Int) rem (cidx, Int64.ofInt (acc : Int), th)
          (fun (mi_i : I64) (__bst_48 : I64 × I64 × I64) => (do
            let (__bst_48_col_idx, __bst_48_s, __bst_48_total_hashes) := __bst_48
            let __asgn_49 : I64 := (← sliceLen ((← sliceGetU64 ((← derefMut col.sk).bands) (u8ToU64 (← fixedGetI64 col.matched mi_i)))).exact_hashes)
            return LoopStep.cont (__bst_48_col_idx, __bst_48_s + __asgn_49, __bst_48_total_hashes) :
              Result (LoopStep (I64 × I64 × I64) (I64 × I64)))) =
        (.ok (.done (cidx, Int64.ofInt (colSupportAux sk col.matched mi rem acc : Int), th)) :
          Result (LoopOut (I64 × I64 × I64) (I64 × I64))) := by
      intro col sk hnm hsk hbands_sz hcv cidx th rem
      induction rem with
      | zero => intro _ _ _ _; unfold rangeLoopNat colSupportAux; rfl
      | succ r ih =>
        intro mi acc hsum hlt_max
        have hmi_lt : mi < col.nm.toNat := by omega
        have hmi32 : mi < 32 := by omega
        rcases hcv mi hmi_lt hmi32 with ⟨hbi, heh_sz, _, _⟩
        unfold colSupportAux at hlt_max ⊢
        simp only [hmi32, hbi, ↓reduceDIte] at hlt_max ⊢
        have hsub_le : acc + (sk.bands[(col.matched[mi]'hmi32).toNat]'hbi).exact_hashes.size ≤
            colSupportAux sk col.matched (mi + 1) r (acc + (sk.bands[(col.matched[mi]'hmi32).toNat]'hbi).exact_hashes.size) := by
          rw [colSupportAux_add]; omega
        have hadd : Int64.ofInt (acc : Int) + Int64.ofInt ((sk.bands[(col.matched[mi]'hmi32).toNat]'hbi).exact_hashes.size : Int) =
            Int64.ofInt ((acc + (sk.bands[(col.matched[mi]'hmi32).toNat]'hbi).exact_hashes.size : Nat) : Int) := by
          apply Int64.toInt_inj.mp
          rw [Int64.toInt_add, int64_toInt_ofInt_nat acc (by omega),
              int64_toInt_ofInt_nat _ heh_sz,
              int64_toInt_ofInt_nat (acc + _) (by omega)]
          have hsz' : (Int64.size : Int) = 2 ^ 64 := rfl
          rw [Int.bmod_eq_of_le (by rw [hsz']; unfold i64MaxInt at hlt_max; omega) (by rw [hsz']; unfold i64MaxInt at hlt_max; omega)]
          omega
        have hstep :
            ((do
              let __asgn_49 : I64 := (← sliceLen ((← sliceGetU64 ((← derefMut col.sk).bands) (u8ToU64 (← fixedGetI64 col.matched (Int64.ofInt (mi : Int)))))).exact_hashes)
              return LoopStep.cont (cidx, Int64.ofInt (acc : Int) + __asgn_49, th)) :
              Result (LoopStep (I64 × I64 × I64) (I64 × I64))) =
            .ok (.cont (cidx, Int64.ofInt ((acc + (sk.bands[(col.matched[mi]'hmi32).toNat]'hbi).exact_hashes.size : Nat) : Int), th)) := by
          simp only [hsk, derefMut, result_bind_ok]
          rw [fixedGetI64_ofInt_ok col.matched mi hmi32 (by unfold i64MaxInt; omega)]
          simp only [result_bind_ok]
          rw [sliceGetU64_ok sk.bands (u8ToU64 (col.matched[mi]'hmi32)) (by rw [u8ToU64_toNat]; exact hbi)]
          have hband_eq : sk.bands[(u8ToU64 (col.matched[mi]'hmi32)).toNat]'(by rw [u8ToU64_toNat]; exact hbi) =
              sk.bands[(col.matched[mi]'hmi32).toNat]'hbi := by simp [u8ToU64_toNat]
          rw [hband_eq]
          simp only [result_bind_ok]
          rw [sliceLen_ok (sk.bands[(col.matched[mi]'hmi32).toNat]'hbi).exact_hashes heh_sz]
          simp only [result_bind_ok, result_pure, hadd]
        rw [rangeLoopNat_step_cont _ _ _ _ _ hstep, show ((mi : Int) + 1) = ((mi + 1 : Nat) : Int) by omega]
        exact ih (mi + 1) (acc + (sk.bands[(col.matched[mi]'hmi32).toNat]'hbi).exact_hashes.size) (by omega) hlt_max
    have houter : ∀ (rem ci : Nat) (bestIdx bestSum : Int),
        ci + rem = es.n_cols.toInt.toNat →
        (-1 : Int) ≤ bestIdx → bestIdx ≤ 8 →
        0 ≤ bestSum → bestSum ≤ i64MaxInt →
        rangeLoopNat (ci : Int) rem (Int64.ofInt bestIdx, Int64.ofInt bestSum)
          (fun (ci_i : I64) (__bst_44 : I64 × I64) => (do
            let (__bst_44_col_idx, __bst_44_total_hashes) := __bst_44
            let mut col_idx : I64 := __bst_44_col_idx
            let mut total_hashes : I64 := __bst_44_total_hashes
            let __roaddr_45 : Filter_Band_Exact_Col := (← fixedGetI64 es.cols ci_i)
            let col : Option Filter_Band_Exact_Col := some __roaddr_45
            let mut s : I64 := (0 : I64)
            match ← rangeLoop (0 : I64) (u8ToI64 (← derefMut col).nm) (col_idx, s, total_hashes)
              (fun (mi : I64) (__bst_48 : I64 × I64 × I64) => do
                let (__bst_48_col_idx, __bst_48_s, __bst_48_total_hashes) := __bst_48
                let __asgn_49 : I64 := (← sliceLen ((← sliceGetU64 ((← derefMut ((← derefMut col).sk)).bands) (u8ToU64 (← fixedGetI64 ((← derefMut col).matched) mi)))).exact_hashes)
                return LoopStep.cont (__bst_48_col_idx, __bst_48_s + __asgn_49, __bst_48_total_hashes)) with
            | .ret __lret_51 => return LoopStep.ret __lret_51
            | .done __ldone_52 => do
              let (__ldone_52_col_idx, __ldone_52_s, __ldone_52_total_hashes) := __ldone_52
              col_idx := __ldone_52_col_idx
              s := __ldone_52_s
              total_hashes := __ldone_52_total_hashes
            if (s < total_hashes) then do
              total_hashes := s
              col_idx := ci_i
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
        have hcs_lt := hno_ovf ci hci_lt hci8
        unfold rangeLoopNat minSupportSpecAux
        simp only [hci8, ↓reduceDIte]
        rw [fixedGetI64_ofInt_ok es.cols ci hci8 (by unfold i64MaxInt; omega)]
        simp only [result_bind_ok]
        have hderef_col : derefMut (some (es.cols[ci]'hci8)) = .ok (es.cols[ci]'hci8) := rfl
        rw [hderef_col]
        simp only [result_bind_ok]
        have h0to : (0 : I64).toInt = 0 := by decide
        have hnm_to : (u8ToI64 (es.cols[ci]'hci8).nm).toInt = ((es.cols[ci]'hci8).nm.toNat : Int) := by
          rw [u8ToI64_eq, int64_toInt_ofInt_nat _ (by unfold i64MaxInt; omega)]
        have hcol_loop :
            rangeLoop (0 : I64) (u8ToI64 (es.cols[ci]'hci8).nm) (Int64.ofInt bestIdx, (0 : I64), Int64.ofInt bestSum)
              (fun (mi : I64) (__bst_48 : I64 × I64 × I64) => (do
                let (__bst_48_col_idx, __bst_48_s, __bst_48_total_hashes) := __bst_48
                let __asgn_49 : I64 := (← sliceLen ((← sliceGetU64 ((← derefMut (es.cols[ci]'hci8).sk).bands) (u8ToU64 (← fixedGetI64 (es.cols[ci]'hci8).matched mi)))).exact_hashes)
                return LoopStep.cont (__bst_48_col_idx, __bst_48_s + __asgn_49, __bst_48_total_hashes) :
                  Result (LoopStep (I64 × I64 × I64) (I64 × I64)))) =
              .ok (.done (Int64.ofInt bestIdx, Int64.ofInt (colSupportSpec (es.cols[ci]'hci8) : Int), Int64.ofInt bestSum)) := by
          have hrhs : colSupportSpec (es.cols[ci]'hci8) =
              colSupportAux sk (es.cols[ci]'hci8).matched 0 (es.cols[ci]'hci8).nm.toNat 0 := by
            unfold colSupportSpec; rw [hsk]
          rw [hrhs]
          by_cases hnm0 : (es.cols[ci]'hci8).nm.toNat = 0
          · rw [rangeLoop_eq_done _ _ _ _ (by rw [h0to, hnm_to]; omega)]
            simp [hnm0, colSupportAux]
          · rw [rangeLoop_eq_nat _ _ _ _ (by rw [h0to, hnm_to]; omega)]
            rw [h0to, hnm_to, Int.sub_zero, Int.toNat_natCast]
            have h0c : (0 : Int) = ((0 : Nat) : Int) := rfl
            rw [h0c, show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) by decide]
            have hcs_lt' : (colSupportAux sk (es.cols[ci]'hci8).matched 0 (es.cols[ci]'hci8).nm.toNat 0 : Int) < i64MaxInt := by
              unfold colSupportSpec at hcs_lt; rw [hsk] at hcs_lt; exact hcs_lt
            exact hinner (es.cols[ci]'hci8) sk hnm hsk hbands_sz hcv (Int64.ofInt bestIdx) (Int64.ofInt bestSum)
              (es.cols[ci]'hci8).nm.toNat 0 0 (by omega) hcs_lt'
        dsimp only at hcol_loop
        erw [hcol_loop]
        simp only [result_bind_ok]
        have hcs_to := int64_toInt_ofInt_nat (colSupportSpec (es.cols[ci]'hci8)) (by omega)
        have hbs_to := int64_toInt_ofInt_inRange bestSum (by unfold i64MinInt; omega) hbs2
        have hcmp_iff : (Int64.ofInt (colSupportSpec (es.cols[ci]'hci8) : Int) < Int64.ofInt bestSum) ↔
            (colSupportSpec (es.cols[ci]'hci8) : Int) < bestSum := by
          rw [Int64.lt_iff_toInt_lt, hcs_to, hbs_to]
        rw [show ((ci : Int) + 1) = ((ci + 1 : Nat) : Int) by omega]
        by_cases hlt : (colSupportSpec (es.cols[ci]'hci8) : Int) < bestSum
        · have hlt_i := hcmp_iff.mpr hlt
          simp only [hlt_i, hlt, ↓reduceIte, result_bind_ok, result_pure]
          exact ih (ci + 1) (ci : Int) (colSupportSpec (es.cols[ci]'hci8) : Int) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have hlt_f : ¬ (Int64.ofInt (colSupportSpec (es.cols[ci]'hci8) : Int) < Int64.ofInt bestSum) :=
            fun ht => hlt (hcmp_iff.mp ht)
          simp only [hlt_f, hlt, ↓reduceIte, result_bind_ok, result_pure]
          exact ih (ci + 1) bestIdx bestSum (by omega) hbi1 hbi2 hbs1 hbs2
    have hms_eq : filter_exact_min_support (some es) =
        .ok (Int64.ofInt (minSupportSpec es).1, Int64.ofInt (minSupportSpec es).2) := by
      unfold filter_exact_min_support
      have hdes : derefMut (some es) = .ok es := rfl
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hdes, hnc_ne0, result_bind_ok]
      rw [show (pure false : Result OdinBool) = .ok false from rfl]
      simp only [result_bind_ok, Bool.false_eq_true, ↓reduceIte]
      have h0to : (0 : I64).toInt = 0 := by decide
      rw [rangeLoop_eq_nat _ _ _ _ (by rw [h0to]; omega)]
      rw [h0to, Int.sub_zero]
      have h0c : (0 : Int) = ((0 : Nat) : Int) := rfl
      rw [h0c, show (-((1 : I64))) = Int64.ofInt (-1 : Int) by decide]
      have houter' := houter es.n_cols.toInt.toNat 0 (-1) i64MaxInt (by omega) (by omega) (by omega) (by unfold i64MaxInt; omega) (Int.le_refl _)
      erw [houter']
      rfl
    have ⟨_, hmin, hlo⟩ := minSupportSpecAux_opt es.cols es.n_cols.toInt.toNat 0 (-1) i64MaxInt
      (by omega) (by omega) (Or.inl rfl) (fun j _ h2 hj => hno_ovf j (by omega) hj)
    have ⟨hlo', hhi'⟩ := hlo ⟨by omega, rfl⟩
    unfold minSupportSpec at hms_eq ⊢
    exact ⟨hms_eq, hlo', by omega, fun ci hci hci8 => hmin ci (by omega) (by omega) hci8⟩

/-! ### Part 7: Machine-proven real bugs in unmodified `tinybound/filter_band.odin` -/

/-- **Machine-proven Bugs F1b, F3a, F3b, F3c (OOB & nil-deref UB):**
In unmodified `tinybound/filter_band.odin`, neither `filter_exact_freq` nor
`filter_exact_min_support` validates `n_cols ≤ 8`, `col.nm ≤ 32`, `col.sk != nil`,
or `col.matched[mi] < len(col.sk.bands)`, causing immediate runtime UB on all 4 paths. -/
theorem filter_exact_oob_and_nil_ub_bugs :
    filter_exact_freq 8 (some bugNColsOOBSet) (7 : U64) = .ub "fixed array index out of bounds (i64)" ∧
    filter_exact_min_support (some bugNColsOOBSet) = .ub "fixed array index out of bounds (i64)" ∧
    filter_exact_freq 8 (some bugNmOOBSet) (7 : U64) = .ub "fixed array index out of bounds (i64)" ∧
    filter_exact_min_support (some bugNmOOBSet) = .ub "fixed array index out of bounds (i64)" ∧
    filter_exact_freq 8 (some bugNilSkSet) (7 : U64) = .ub "nil pointer dereference" ∧
    filter_exact_min_support (some bugNilSkSet) = .ub "nil pointer dereference" ∧
    filter_exact_freq 8 (some bugBandIdxOOBSet) (7 : U64) = .ub "slice index out of bounds (u64)" ∧
    filter_exact_min_support (some bugBandIdxOOBSet) = .ub "slice index out of bounds (u64)" := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Machine-proven Bugs F1a & F5 (negative `n_cols` guard bypass & unsorted `exact_hashes` FN):**
- (F1a) `filter_exact_freq` checks `es.n_cols == 0` instead of `es.n_cols <= 0`; for `n_cols = -1`,
  it falls through into `pk_ht` / `tail_mask` and erroneously returns `(0, true)` (`filter_exact_has = false`)
  for EVERY hash `h` instead of `(i64Max, false)` (`true`).
- (F5) When `exact_hashes` is unsorted (`#[20, 10]`), the range guard `h < eh[0]` skips `h = 10`
  and returns `(0, true)` (false negative even though `10 ∈ exact_hashes`). -/
theorem filter_exact_neg_ncols_and_unsorted_bugs (fuel : Nat) (h : U64) :
    filter_exact_freq fuel (some bugNegNColsSet) h = .ok ((0 : I64), true) ∧
    filter_exact_has fuel (some bugNegNColsSet) h = .ok false ∧
    filter_exact_freq 8 (some bugUnsortedBandSet) (10 : U64) = .ok ((0 : I64), true) ∧
    filter_exact_has 8 (some bugUnsortedBandSet) (10 : U64) = .ok false := by
  have hneg : filter_exact_freq fuel (some bugNegNColsSet) h = .ok ((0 : I64), true) ∧
      filter_exact_has fuel (some bugNegNColsSet) h = .ok false := by
    have htm_zero : tailMaskAccepts bugNegNColsSet.tail_mask h = false := by
      unfold tailMaskAccepts tailMaskRowHit bugNegNColsSet
      have hb0 := tailBucket_lt h 0
      simp only [hb0, ↓reduceDIte, Vector.getElem_replicate]
      have : ((0 : U16) &&& ((1 : U16) <<< UInt16.ofNat (tailBit h 0))) = (0 : U16) := by
        apply UInt16.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, UInt16.toBitVec_ofNat, BitVec.getLsbD_zero, Bool.false_and]
      simp [this]
    exact (tail_mask_bijective_and_zero_fn h h bugNegNColsSet.tail_mask bugNegNColsSet.tail_mask
      bugNegNColsSet.tail_mask fuel bugNegNColsSet).2.2.2
      (by decide) rfl rfl htm_zero
  exact ⟨hneg.1, hneg.2, by decide, by decide⟩

/-- **Machine-proven Bugs F2a, F2b, F2c (`pk_ht` infinite loop & non-power-of-2 false negative):**
In `filter_exact_freq:67-76`, the open-addressing `for {}` loop lacks both an iteration cap and
a power-of-2 length invariant:
- (F2a) Full `pk_ht = #[1, 2]` with `h = 3` diverges (`.ub "while loop fuel exhausted"`) for EVERY `fuel`.
- (F2b) Non-power-of-2 `pk_ht = #[99, 0, 0]` (`len = 3`, `mask = 2`) with `h = 4` oscillates at
  `slot = 0` (`(0 + 1) & 2 = 0`) and diverges for EVERY `fuel` despite having two empty slots!
- (F2c) Non-power-of-2 `pk_ht = #[0, 1, 0]` (`len = 3`, `mask = 2`) with `h = 1` hashes to `1 & 2 = 0`,
  hits `0`, and returns `(0, true)` (`filter_exact_has = false`) — a false negative even though `1` is at index 1! -/
theorem filter_exact_pk_ht_nonterm_and_nonpow2_bugs (fuel : Nat) :
    filter_exact_freq fuel (some bugFullPkHtSet) (3 : U64) = .ub "loop fuel exhausted" ∧
    filter_exact_freq fuel (some bugNonPow2LoopPkHtSet) (4 : U64) = .ub "loop fuel exhausted" ∧
    (1 ≤ fuel →
      filter_exact_freq fuel (some bugNonPow2MissPkHtSet) (1 : U64) = .ok ((0 : I64), true) ∧
      filter_exact_has fuel (some bugNonPow2MissPkHtSet) (1 : U64) = .ok false) := by
  refine ⟨?_, ?_, ?_⟩
  · have hloop : ∀ (f : Nat) (slot : U64),
        (slot = (0 : U64) ∨ slot = (1 : U64)) →
        whileLoop f
          (fun (__cst_3 : OdinBool × I64 × U64 × U64) => do
            let (__cst_3_bounded, __cst_3_cap, __cst_3_mask, __cst_3_slot) := __cst_3
            let _ := __cst_3_bounded
            let _ := __cst_3_cap
            let _ := __cst_3_mask
            let _ := __cst_3_slot
            pure true)
          (fun (__bst_4 : OdinBool × I64 × U64 × U64) => (do
            let (__bst_4_bounded, __bst_4_cap, __bst_4_mask, __bst_4_slot) := __bst_4
            let mut bounded : OdinBool := __bst_4_bounded
            let mut cap : I64 := __bst_4_cap
            let mut mask : U64 := __bst_4_mask
            let mut slot : U64 := __bst_4_slot
            let __init_5 : U64 := (← sliceGetU64 bugFullPkHtSet.pk_ht slot)
            let mut v : U64 := __init_5
            if (v == (0 : U64)) then do
              return LoopStep.ret ((0 : I64), true)
            if (v == (3 : U64)) then do
              return LoopStep.ret (Int64.ofInt i64MaxInt, false)
            let __asgn_6 : U64 := ((slot + (1 : U64)) &&& mask)
            slot := __asgn_6
            return LoopStep.cont (bounded, cap, mask, slot) :
              Result (LoopStep (OdinBool × I64 × U64 × U64) (I64 × OdinBool))))
          (false, (0 : I64), (1 : U64), slot) = .ub "loop fuel exhausted" := by
      intro f
      induction f with
      | zero => intro _ _; unfold whileLoop; rfl
      | succ f' ih =>
        intro slot hs
        unfold whileLoop
        rcases hs with rfl | rfl
        · exact ih (1 : U64) (Or.inr rfl)
        · exact ih (0 : U64) (Or.inl rfl)
    unfold filter_exact_freq
    have hlen2 : sliceLen bugFullPkHtSet.pk_ht = .ok (2 : I64) := by decide
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut,
      show (bugFullPkHtSet.n_cols == (0 : I64)) = false by decide,
      hlen2, show ((2 : I64) > (0 : I64)) = true by decide,
      show ((3 : U64) == (0 : U64)) = false by decide,
      show i64ToU64 ((2 : I64) - (1 : I64)) = (1 : U64) by decide,
      show ((3 : U64) &&& (1 : U64)) = (1 : U64) by decide,
      result_bind_ok]
    rw [hloop fuel (1 : U64) (Or.inr rfl)]
    rfl
  · have hloop : ∀ (f : Nat),
        whileLoop f
          (fun (__cst_3 : OdinBool × I64 × U64 × U64) => do
            let (__cst_3_bounded, __cst_3_cap, __cst_3_mask, __cst_3_slot) := __cst_3
            let _ := __cst_3_bounded
            let _ := __cst_3_cap
            let _ := __cst_3_mask
            let _ := __cst_3_slot
            pure true)
          (fun (__bst_4 : OdinBool × I64 × U64 × U64) => (do
            let (__bst_4_bounded, __bst_4_cap, __bst_4_mask, __bst_4_slot) := __bst_4
            let mut bounded : OdinBool := __bst_4_bounded
            let mut cap : I64 := __bst_4_cap
            let mut mask : U64 := __bst_4_mask
            let mut slot : U64 := __bst_4_slot
            let __init_5 : U64 := (← sliceGetU64 bugNonPow2LoopPkHtSet.pk_ht slot)
            let mut v : U64 := __init_5
            if (v == (0 : U64)) then do
              return LoopStep.ret ((0 : I64), true)
            if (v == (4 : U64)) then do
              return LoopStep.ret (Int64.ofInt i64MaxInt, false)
            let __asgn_6 : U64 := ((slot + (1 : U64)) &&& mask)
            slot := __asgn_6
            return LoopStep.cont (bounded, cap, mask, slot) :
              Result (LoopStep (OdinBool × I64 × U64 × U64) (I64 × OdinBool))))
          (false, (0 : I64), (2 : U64), (0 : U64)) = .ub "loop fuel exhausted" := by
      intro f
      induction f with
      | zero => unfold whileLoop; rfl
      | succ f' ih => unfold whileLoop; exact ih
    unfold filter_exact_freq
    have hlen3 : sliceLen bugNonPow2LoopPkHtSet.pk_ht = .ok (3 : I64) := by decide
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut,
      show (bugNonPow2LoopPkHtSet.n_cols == (0 : I64)) = false by decide,
      hlen3, show ((3 : I64) > (0 : I64)) = true by decide,
      show ((4 : U64) == (0 : U64)) = false by decide,
      show i64ToU64 ((3 : I64) - (1 : I64)) = (2 : U64) by decide,
      show ((4 : U64) &&& (2 : U64)) = (0 : U64) by decide,
      result_bind_ok]
    rw [hloop fuel]
    rfl
  · intro hf1
    cases fuel with
    | zero => omega
    | succ f' =>
      have hf : filter_exact_freq (f' + 1) (some bugNonPow2MissPkHtSet) (1 : U64) = .ok ((0 : I64), true) := by
        unfold filter_exact_freq
        have hlen3 : sliceLen bugNonPow2MissPkHtSet.pk_ht = .ok (3 : I64) := by decide
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut,
          show (bugNonPow2MissPkHtSet.n_cols == (0 : I64)) = false by decide,
          hlen3, show ((3 : I64) > (0 : I64)) = true by decide,
          show ((1 : U64) == (0 : U64)) = false by decide,
          show i64ToU64 ((3 : I64) - (1 : I64)) = (2 : U64) by decide,
          show ((1 : U64) &&& (2 : U64)) = (0 : U64) by decide,
          result_bind_ok]
        unfold whileLoop
        rfl
      refine ⟨hf, ?_⟩
      unfold filter_exact_has
      rw [hf]
      rfl

/-- **Machine-proven Bugs F4a & F4b (`filter_exact_min_support` signed `i64` overflow & `max(int)` sentinel collision):**
- (F4a) `s += len(...)` uses wrapping `i64` addition: when column 0 has support `1` and column 1 has
  2 bands each of size `2^62` (total `2^63` hashes!), `s` wraps to `-2^63 = i64Min < 1`, causing
  `filter_exact_min_support` to select the HUGE column 1 (`2^63` hashes) over column 0 (`1` hash)!
- (F4b) When column 0 has support `i64Max`, `s < total_hashes` evaluates `i64Max < i64Max = false`,
  returning invalid `col_idx = -1` despite `n_cols = 1`! -/
theorem filter_exact_min_support_overflow_and_max_int_bugs
    (h1 hBig hMax : OdinSlice U64)
    (hh1 : h1.size = 1)
    (hhBig : hBig.size = 4611686018427387904)
    (hhMax : hMax.size = i64MaxInt.toNat) :
    filter_exact_min_support (some (bugWrapSet h1 hBig)) = .ok ((1 : I64), Int64.ofInt i64MinInt) ∧
    filter_exact_min_support (some (bugMaxSet hMax)) = .ok ((-1 : I64), Int64.ofInt i64MaxInt) := by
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
  have h0u : (u8ToU64 (0 : U8)).toNat = 0 := by decide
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
    have hsg_sm : sliceGetU64 (#[{ exact_hashes := h1 }] : OdinSlice Filter_Band_Cell) (u8ToU64 (0 : U8)) =
        .ok { exact_hashes := h1 } := by
      rw [sliceGetU64_ok _ _ (by rw [h0u]; simp)]; simp [h0u]
    have hsg_hg : sliceGetU64 (#[{ exact_hashes := hBig }] : OdinSlice Filter_Band_Cell) (u8ToU64 (0 : U8)) =
        .ok { exact_hashes := hBig } := by
      rw [sliceGetU64_ok _ _ (by rw [h0u]; simp)]; simp [h0u]
    have hnc_w : esWrap.n_cols = (2 : I64) := rfl
    have hnm_sm : u8ToI64 colSmall.nm = (1 : I64) := by dsimp only [colSmall]; decide
    have hnm_hg : u8ToI64 colHuge.nm = (2 : I64) := by dsimp only [colHuge]; decide
    unfold filter_exact_min_support rangeLoop
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut, hnc_w,
      show ((2 : I64) == (0 : I64)) = false by decide,
      show (0 : I64).toInt = 0 by decide, show (2 : I64).toInt = 2 by decide,
      show (0 : Int) < 2 by omega, Int.sub_zero,
      show ((2 : Int).toNat) = 2 by decide,
      result_bind_ok, result_pure]
    unfold rangeLoopNat
    simp only [hfg0, derefMut, result_bind_ok, result_pure, hnm_sm,
      show (0 : I64).toInt = 0 by decide, show (1 : I64).toInt = 1 by decide,
      show (0 : Int) < 1 by omega, Int.sub_zero,
      show ((1 : Int).toNat) = 1 by decide,
      hsm_m0, show colSmall.sk = some { bands := #[{ exact_hashes := h1 }] } from rfl,
      hsg_sm, hl1, show ((0 : Int) + 1) = 1 by omega]
    unfold rangeLoopNat
    simp only [result_bind_ok, result_pure,
      show ((0 : I64) + (1 : I64)) < Int64.ofInt i64MaxInt by decide, ↓reduceIte,
      hfg1, derefMut, hnm_hg,
      show (0 : I64).toInt = 0 by decide, show (2 : I64).toInt = 2 by decide,
      show (0 : Int) < 2 by omega, Int.sub_zero,
      show ((2 : Int).toNat) = 2 by decide,
      hhg_m0, show colHuge.sk = some { bands := #[{ exact_hashes := hBig }] } from rfl,
      hsg_hg, hlBig, show ((0 : Int) + 1) = 1 by omega]
    unfold rangeLoopNat
    simp only [hhg_m1, hsg_hg, hlBig, result_bind_ok, result_pure,
      show ((1 : Int) + 1) = 2 by omega]
    unfold rangeLoopNat
    have hwrap : ((0 : I64) + Int64.ofInt 4611686018427387904) + Int64.ofInt 4611686018427387904 =
        Int64.ofInt i64MinInt := by decide
    have hlt1 : ((0 : I64) + (1 : I64)) < Int64.ofInt i64MaxInt := by decide
    have hlt2 : Int64.ofInt i64MinInt < ((0 : I64) + (1 : I64)) := by decide
    simp only [show ((0 : Int) + 1) = 1 by omega, hsm_m0, hhg_m0, hhg_m1, hsg_sm, hsg_hg, hl1, hlBig, hwrap, hlt1, hlt2, ↓reduceIte, result_bind_ok, result_pure]
    unfold rangeLoopNat
    simp only [result_bind_ok, result_pure, hwrap, hlt2, ↓reduceIte]
    rfl
  · have hfg0 : fixedGetI64 esMax.cols (Int64.ofInt 0) = .ok colMax := by
      rw [h0n, fixedGetI64_ofInt_ok esMax.cols 0 (by omega) (by unfold i64MaxInt; omega)]
      simp [esMax, bugMaxSet, colMax]
    have hm0 : fixedGetI64 colMax.matched (Int64.ofInt 0) = .ok (0 : U8) := by
      rw [h0n, fixedGetI64_ofInt_ok colMax.matched 0 (by omega) (by unfold i64MaxInt; omega)]
      simp [colMax]
    have hsg : sliceGetU64 (#[{ exact_hashes := hMax }] : OdinSlice Filter_Band_Cell) (u8ToU64 (0 : U8)) =
        .ok { exact_hashes := hMax } := by
      rw [sliceGetU64_ok _ _ (by rw [h0u]; simp)]; simp [h0u]
    have hnc_m : esMax.n_cols = (1 : I64) := rfl
    have hnm_m : u8ToI64 colMax.nm = (1 : I64) := by dsimp only [colMax]; decide
    unfold filter_exact_min_support rangeLoop
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut, hnc_m,
      show ((1 : I64) == (0 : I64)) = false by decide,
      show (0 : I64).toInt = 0 by decide, show (1 : I64).toInt = 1 by decide,
      show (0 : Int) < 1 by omega, Int.sub_zero,
      show ((1 : Int).toNat) = 1 by decide,
      result_bind_ok, result_pure]
    unfold rangeLoopNat
    simp only [hfg0, derefMut, result_bind_ok, result_pure, hnm_m,
      show (0 : I64).toInt = 0 by decide, show (1 : I64).toInt = 1 by decide,
      show (0 : Int) < 1 by omega, Int.sub_zero,
      show ((1 : Int).toNat) = 1 by decide,
      hm0, show colMax.sk = some { bands := #[{ exact_hashes := hMax }] } from rfl,
      hsg, hlMax, show ((0 : Int) + 1) = 1 by omega]
    unfold rangeLoopNat
    have hnotlt : ¬ (((0 : I64) + Int64.ofInt i64MaxInt) < Int64.ofInt i64MaxInt) := by decide
    simp only [hm0, hsg, hlMax, result_bind_ok, result_pure, hnotlt, ↓reduceIte]
    rfl

end TinyQueryVerified.Stage30FilterBandProof
