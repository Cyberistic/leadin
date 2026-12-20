import LeadinTrusted.Semantics
import TinyQueryVerified.Stage30AmbiCaptured
import TinyQueryVerified.Stage30AmbiSpec

open LeadinTrusted
open TinyQueryVerified.Stage30AmbiCaptured
open TinyQueryVerified.Stage30AmbiSpec

namespace TinyQueryVerified.Stage30AmbiProof

/-! ### Low-level `I64` / saturating arithmetic / slice / vector helpers -/

private theorem result_pure {α : Type} (x : α) : (pure x : Result α) = .ok x := rfl
private theorem result_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

private theorem int64_toInt_ofInt_inRange (x : Int)
    (hlo : i64MinInt ≤ x) (hhi : x ≤ i64MaxInt) :
    (Int64.ofInt x).toInt = x := by
  rw [Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 2 ^ 64 := rfl
  unfold i64MinInt at hlo
  unfold i64MaxInt at hhi
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int64_toInt_ofInt_nat (n : Nat) (hn : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) :=
  int64_toInt_ofInt_inRange (n : Int) (by unfold i64MinInt; omega) hn

private theorem int64_ofInt_toInt (x : I64) : Int64.ofInt x.toInt = x :=
  Int64.ofInt_toInt x

private theorem i64_toInt_le_max (x : I64) : x.toInt ≤ i64MaxInt := by
  have := x.toInt_lt; unfold i64MaxInt; omega

private theorem i64_toInt_ge_min (x : I64) : i64MinInt ≤ x.toInt := by
  have := x.le_toInt; unfold i64MinInt; omega

private theorem i64Max_toInt : (Int64.ofInt i64MaxInt).toInt = i64MaxInt :=
  int64_toInt_ofInt_inRange i64MaxInt (by unfold i64MinInt i64MaxInt; omega) (Int.le_refl _)

private theorem int_min_le_min {a1 a2 b1 b2 : Int} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    min a1 b1 ≤ min a2 b2 := by omega

private theorem int_le_min {c a b : Int} (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ min a b := by omega

private theorem ite_bool_chain5 (a b c d e : Bool) :
    (if (if (if (if a = true then b else false) = true then c else false) = true then d else false) = true then e else false) =
    (a && b && c && d && e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem ite_bool_chain6 (a b c d e f : Bool) :
    (if (if (if (if (if a = true then b else false) = true then c else false) = true then d else false) = true then e else false) = true then f else false) =
    (a && b && c && d && e && f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem monad_chain6 (a b c d e f : Bool) (fc fd fe ff : Result Bool)
    (hc : fc = .ok c) (hd : fd = .ok d) (he : fe = .ok e) (hf : ff = .ok f) :
    (do
      let x0 ← if a = true then pure b else pure false
      let x1 ← if x0 = true then fc else pure false
      let x2 ← if x1 = true then fd else pure false
      let x3 ← if x2 = true then fe else pure false
      if x3 = true then ff else pure false) =
    .ok (a && b && c && d && e && f) := by
  subst hc hd he hf
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem bool_or4_rev (a b c d : Bool) :
    (d || (c || (b || (a || false)))) = (a || b || c || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem rangeLoop_0_3_cont {σ ρ : Type} {s0 s1 s2 s3 : σ}
    {body : I64 → σ → Result (LoopStep σ ρ)}
    (h0 : body (0 : I64) s0 = .ok (.cont s1))
    (h1 : body (1 : I64) s1 = .ok (.cont s2))
    (h2 : body (2 : I64) s2 = .ok (.cont s3)) :
    rangeLoop (0 : I64) (3 : I64) s0 body = .ok (.done s3) := by
  unfold rangeLoop
  have h0i : (0 : I64).toInt = 0 := by decide
  have h3i : (3 : I64).toInt = 3 := by decide
  simp only [h0i, h3i, show (0 : Int) < 3 by omega, ↓reduceIte,
    show ((3 : Int) - 0).toNat = 3 by decide]
  unfold rangeLoopNat; rw [show Int64.ofInt 0 = (0 : I64) by decide, h0]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1) = (1 : I64) by decide, h1]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1 + 1) = (2 : I64) by decide, h2]; simp only [result_bind_ok]
  rfl

private theorem rangeLoop_0_3_ret0 {σ ρ : Type} {s0 : σ} {r : ρ}
    {body : I64 → σ → Result (LoopStep σ ρ)}
    (h0 : body (0 : I64) s0 = .ok (.ret r)) :
    rangeLoop (0 : I64) (3 : I64) s0 body = .ok (.ret r) := by
  unfold rangeLoop
  have h0i : (0 : I64).toInt = 0 := by decide
  have h3i : (3 : I64).toInt = 3 := by decide
  simp only [h0i, h3i, show (0 : Int) < 3 by omega, ↓reduceIte,
    show ((3 : Int) - 0).toNat = 3 by decide]
  unfold rangeLoopNat; rw [show Int64.ofInt 0 = (0 : I64) by decide, h0]; rfl

private theorem rangeLoop_0_3_ret1 {σ ρ : Type} {s0 s1 : σ} {r : ρ}
    {body : I64 → σ → Result (LoopStep σ ρ)}
    (h0 : body (0 : I64) s0 = .ok (.cont s1))
    (h1 : body (1 : I64) s1 = .ok (.ret r)) :
    rangeLoop (0 : I64) (3 : I64) s0 body = .ok (.ret r) := by
  unfold rangeLoop
  have h0i : (0 : I64).toInt = 0 := by decide
  have h3i : (3 : I64).toInt = 3 := by decide
  simp only [h0i, h3i, show (0 : Int) < 3 by omega, ↓reduceIte,
    show ((3 : Int) - 0).toNat = 3 by decide]
  unfold rangeLoopNat; rw [show Int64.ofInt 0 = (0 : I64) by decide, h0]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1) = (1 : I64) by decide, h1]; rfl

private theorem rangeLoop_0_3_ret2 {σ ρ : Type} {s0 s1 s2 : σ} {r : ρ}
    {body : I64 → σ → Result (LoopStep σ ρ)}
    (h0 : body (0 : I64) s0 = .ok (.cont s1))
    (h1 : body (1 : I64) s1 = .ok (.cont s2))
    (h2 : body (2 : I64) s2 = .ok (.ret r)) :
    rangeLoop (0 : I64) (3 : I64) s0 body = .ok (.ret r) := by
  unfold rangeLoop
  have h0i : (0 : I64).toInt = 0 := by decide
  have h3i : (3 : I64).toInt = 3 := by decide
  simp only [h0i, h3i, show (0 : Int) < 3 by omega, ↓reduceIte,
    show ((3 : Int) - 0).toNat = 3 by decide]
  unfold rangeLoopNat; rw [show Int64.ofInt 0 = (0 : I64) by decide, h0]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1) = (1 : I64) by decide, h1]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1 + 1) = (2 : I64) by decide, h2]; rfl

private theorem rangeLoop_0_4_cont {σ ρ : Type} {s0 s1 s2 s3 s4 : σ}
    {body : I64 → σ → Result (LoopStep σ ρ)}
    (h0 : body (0 : I64) s0 = .ok (.cont s1))
    (h1 : body (1 : I64) s1 = .ok (.cont s2))
    (h2 : body (2 : I64) s2 = .ok (.cont s3))
    (h3 : body (3 : I64) s3 = .ok (.cont s4)) :
    rangeLoop (0 : I64) (4 : I64) s0 body = .ok (.done s4) := by
  unfold rangeLoop
  have h0i : (0 : I64).toInt = 0 := by decide
  have h4i : (4 : I64).toInt = 4 := by decide
  simp only [h0i, h4i, show (0 : Int) < 4 by omega, ↓reduceIte,
    show ((4 : Int) - 0).toNat = 4 by decide]
  unfold rangeLoopNat; rw [show Int64.ofInt 0 = (0 : I64) by decide, h0]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1) = (1 : I64) by decide, h1]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1 + 1) = (2 : I64) by decide, h2]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1 + 1 + 1) = (3 : I64) by decide, h3]; simp only [result_bind_ok]
  rfl

private theorem rangeLoop_0_4_ret0 {σ ρ : Type} {s0 : σ} {r : ρ}
    {body : I64 → σ → Result (LoopStep σ ρ)}
    (h0 : body (0 : I64) s0 = .ok (.ret r)) :
    rangeLoop (0 : I64) (4 : I64) s0 body = .ok (.ret r) := by
  unfold rangeLoop
  have h0i : (0 : I64).toInt = 0 := by decide
  have h4i : (4 : I64).toInt = 4 := by decide
  simp only [h0i, h4i, show (0 : Int) < 4 by omega, ↓reduceIte,
    show ((4 : Int) - 0).toNat = 4 by decide]
  unfold rangeLoopNat; rw [show Int64.ofInt 0 = (0 : I64) by decide, h0]; rfl

private theorem rangeLoop_0_4_ret1 {σ ρ : Type} {s0 s1 : σ} {r : ρ}
    {body : I64 → σ → Result (LoopStep σ ρ)}
    (h0 : body (0 : I64) s0 = .ok (.cont s1))
    (h1 : body (1 : I64) s1 = .ok (.ret r)) :
    rangeLoop (0 : I64) (4 : I64) s0 body = .ok (.ret r) := by
  unfold rangeLoop
  have h0i : (0 : I64).toInt = 0 := by decide
  have h4i : (4 : I64).toInt = 4 := by decide
  simp only [h0i, h4i, show (0 : Int) < 4 by omega, ↓reduceIte,
    show ((4 : Int) - 0).toNat = 4 by decide]
  unfold rangeLoopNat; rw [show Int64.ofInt 0 = (0 : I64) by decide, h0]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1) = (1 : I64) by decide, h1]; rfl

private theorem rangeLoop_0_4_ret2 {σ ρ : Type} {s0 s1 s2 : σ} {r : ρ}
    {body : I64 → σ → Result (LoopStep σ ρ)}
    (h0 : body (0 : I64) s0 = .ok (.cont s1))
    (h1 : body (1 : I64) s1 = .ok (.cont s2))
    (h2 : body (2 : I64) s2 = .ok (.ret r)) :
    rangeLoop (0 : I64) (4 : I64) s0 body = .ok (.ret r) := by
  unfold rangeLoop
  have h0i : (0 : I64).toInt = 0 := by decide
  have h4i : (4 : I64).toInt = 4 := by decide
  simp only [h0i, h4i, show (0 : Int) < 4 by omega, ↓reduceIte,
    show ((4 : Int) - 0).toNat = 4 by decide]
  unfold rangeLoopNat; rw [show Int64.ofInt 0 = (0 : I64) by decide, h0]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1) = (1 : I64) by decide, h1]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1 + 1) = (2 : I64) by decide, h2]; rfl

private theorem rangeLoop_0_4_ret3 {σ ρ : Type} {s0 s1 s2 s3 : σ} {r : ρ}
    {body : I64 → σ → Result (LoopStep σ ρ)}
    (h0 : body (0 : I64) s0 = .ok (.cont s1))
    (h1 : body (1 : I64) s1 = .ok (.cont s2))
    (h2 : body (2 : I64) s2 = .ok (.cont s3))
    (h3 : body (3 : I64) s3 = .ok (.ret r)) :
    rangeLoop (0 : I64) (4 : I64) s0 body = .ok (.ret r) := by
  unfold rangeLoop
  have h0i : (0 : I64).toInt = 0 := by decide
  have h4i : (4 : I64).toInt = 4 := by decide
  simp only [h0i, h4i, show (0 : Int) < 4 by omega, ↓reduceIte,
    show ((4 : Int) - 0).toNat = 4 by decide]
  unfold rangeLoopNat; rw [show Int64.ofInt 0 = (0 : I64) by decide, h0]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1) = (1 : I64) by decide, h1]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1 + 1) = (2 : I64) by decide, h2]; simp only [result_bind_ok]
  unfold rangeLoopNat; rw [show Int64.ofInt (0 + 1 + 1 + 1) = (3 : I64) by decide, h3]; rfl

private theorem rangeLoop_0_4_ub0 {σ ρ : Type} {s0 : σ} {msg : String}
    {body : I64 → σ → Result (LoopStep σ ρ)}
    (h0 : body (0 : I64) s0 = .ub msg) :
    rangeLoop (0 : I64) (4 : I64) s0 body = .ub msg := by
  unfold rangeLoop
  have h0i : (0 : I64).toInt = 0 := by decide
  have h4i : (4 : I64).toInt = 4 := by decide
  simp only [h0i, h4i, show (0 : Int) < 4 by omega, ↓reduceIte,
    show ((4 : Int) - 0).toNat = 4 by decide]
  unfold rangeLoopNat; rw [show Int64.ofInt 0 = (0 : I64) by decide, h0]; rfl

private theorem sliceLen_ok {α : Type} (s : Array α) (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt s.size) := by
  unfold sliceLen
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp [hnot]

private theorem sliceGet_ofInt_ok {α : Type} (s : Array α) (i : Nat)
    (hi : i < s.size) (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt (i : Int)) = .ok (s[i]'hi) := by
  unfold sliceGet
  rw [int64_toInt_ofInt_nat i (by omega)]
  have hneg : ¬ ((i : Int) < 0) := by omega
  simp [hneg, hi]

private theorem fixedGetI64_ofInt_ok {α : Type} {n : Nat} (v : Vector α n) (i : Nat)
    (hi : i < n) (hn : (n : Int) ≤ i64MaxInt) :
    fixedGetI64 v (Int64.ofInt (i : Int)) = .ok (v[i]'hi) := by
  unfold fixedGetI64
  rw [int64_toInt_ofInt_nat i (by omega)]
  have hneg : ¬ ((i : Int) < 0) := by omega
  simp [hneg, hi]

private theorem fixedSetI64_ofInt_ok {α : Type} {n : Nat} (v : Vector α n) (i : Nat)
    (val : α) (hi : i < n) (hn : (n : Int) ≤ i64MaxInt) :
    fixedSetI64 v (Int64.ofInt (i : Int)) val = .ok (v.set i val hi) := by
  unfold fixedSetI64
  rw [int64_toInt_ofInt_nat i (by omega)]
  have hneg : ¬ ((i : Int) < 0) := by omega
  simp [hneg, hi]

private theorem seen4_fixedGet_ok (d0 d1 d2 d3 : I64)
    (h0 : ¬ (d0.toInt < 0 ∨ d0.toInt > 3)) (h1 : ¬ (d1.toInt < 0 ∨ d1.toInt > 3))
    (h2 : ¬ (d2.toInt < 0 ∨ d2.toInt > 3)) (h3 : ¬ (d3.toInt < 0 ∨ d3.toInt > 3))
    (k : Nat) (hk : k < 4) :
    let v := ((((Vector.replicate 4 false).set d0.toInt.toNat true (by omega)).set
        d1.toInt.toNat true (by omega)).set
        d2.toInt.toNat true (by omega)).set
        d3.toInt.toNat true (by omega)
    fixedGetI64 v (Int64.ofInt (k : Int)) =
      .ok (d0 == Int64.ofInt (k : Int) || d1 == Int64.ofInt (k : Int) ||
           d2 == Int64.ofInt (k : Int) || d3 == Int64.ofInt (k : Int)) := by
  intro v
  have h4le : ((4 : Nat) : Int) ≤ i64MaxInt := by decide
  rw [fixedGetI64_ofInt_ok v k hk h4le]
  have hvec4_set : ∀ (w : Vector Bool 4) (i j : Nat) (hi : i < 4) (hj : j < 4),
      (w.set i true hi)[j]'hj = (decide (i = j) || w[j]'hj) := by
    intro w i j hi hj
    by_cases hij : i = j
    · subst hij; simp [Vector.getElem_set_self]
    · simp [Vector.getElem_set_ne hi hj hij, hij]
  have hdec : ∀ (x : I64) (hx : ¬ (x.toInt < 0 ∨ x.toInt > 3)),
      decide (x.toInt.toNat = k) = (x == Int64.ofInt (k : Int)) := by
    intro x hx
    have hkto := int64_toInt_ofInt_nat k (by omega)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro heq; exact Int64.toInt_inj.mp (by rw [hkto]; omega)
    · intro heq; rw [heq, hkto]; omega
  dsimp only [v]
  rw [hvec4_set, hvec4_set, hvec4_set, hvec4_set, Vector.getElem_replicate,
      hdec _ h3, hdec _ h2, hdec _ h1, hdec _ h0, bool_or4_rev]

private theorem satAddInt_bounds {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ satAddInt a b ∧ satAddInt a b ≤ i64MaxInt := by
  unfold satAddInt i64MaxInt
  split <;> omega

private theorem satMulInt_bounds {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ satMulInt a b ∧ satMulInt a b ≤ i64MaxInt := by
  unfold satMulInt
  have hmul : 0 ≤ a * b := Int.mul_nonneg ha hb
  split
  · unfold i64MaxInt; omega
  · omega

private theorem satAddInt_comm (a b : Int) : satAddInt a b = satAddInt b a := by
  unfold satAddInt
  by_cases h1 : a + b > i64MaxInt <;> by_cases h2 : b + a > i64MaxInt <;> simp [h1, h2] <;> omega

private theorem satAddInt_assoc {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    satAddInt (satAddInt a b) c = satAddInt a (satAddInt b c) := by
  unfold satAddInt i64MaxInt
  split <;> split <;> split <;> omega

private theorem satAddInt_zero_left {a : Int} (ha0 : 0 ≤ a) (ham : a ≤ i64MaxInt) :
    satAddInt 0 a = a := by
  unfold satAddInt; split <;> omega

private theorem satAddInt_mono {a1 a2 b1 b2 : Int} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    satAddInt a1 b1 ≤ satAddInt a2 b2 := by
  unfold satAddInt
  split <;> split <;> omega

private theorem satMulInt_mono {a1 a2 b1 b2 : Int}
    (_ha0 : 0 ≤ a1) (hb0 : 0 ≤ b1) (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    satMulInt a1 b1 ≤ satMulInt a2 b2 := by
  unfold satMulInt
  have h1 : a1 * b1 ≤ a2 * b1 := Int.mul_le_mul_of_nonneg_right ha hb0
  have h2 : a2 * b1 ≤ a2 * b2 := Int.mul_le_mul_of_nonneg_left hb (by omega)
  have hmul : a1 * b1 ≤ a2 * b2 := Int.le_trans h1 h2
  split <;> split <;> omega

private theorem uop_sat_add_nonneg (a b : I64) (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    uop_sat_add a b = .ok (Int64.ofInt (satAddInt a.toInt b.toInt)) := by
  unfold uop_sat_add i64SaturatingAdd satAddInt
  have hmin : ¬ (a.toInt + b.toInt < i64MinInt) := by unfold i64MinInt; omega
  by_cases hmax : a.toInt + b.toInt > i64MaxInt
  · simp [hmax, result_bind_ok, result_pure]
  · simp [hmax, hmin, result_bind_ok, result_pure]

private theorem uop_sat_mul_nonneg (a b : I64) (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    uop_sat_mul a b = .ok (Int64.ofInt (satMulInt a.toInt b.toInt)) := by
  unfold uop_sat_mul i64OverflowMul satMulInt
  have hmul : 0 ≤ a.toInt * b.toInt := Int.mul_nonneg ha hb
  have hmin : ¬ (a.toInt * b.toInt < i64MinInt) := by unfold i64MinInt; omega
  by_cases hmax : a.toInt * b.toInt > i64MaxInt
  · simp [hmax, result_bind_ok, result_pure]
  · simp [hmax, hmin, result_bind_ok, result_pure]

private theorem odinMaxI64_one (x : I64) :
    odinMaxI64 x (1 : I64) = Int64.ofInt (max x.toInt 1) := by
  unfold odinMaxI64
  have h1 : (1 : I64).toInt = 1 := by decide
  have hx := i64_toInt_le_max x
  have hxn := i64_toInt_ge_min x
  apply Int64.toInt_inj.mp
  by_cases h : x ≥ (1 : I64)
  · have hge : x.toInt ≥ 1 := by
      have := (Int64.le_iff_toInt_le).mp h
      omega
    simp only [h, ↓reduceIte]
    rw [int64_toInt_ofInt_inRange (max x.toInt 1) (by omega) (by omega)]
    omega
  · have hlt : x.toInt < 1 := by
      have hnot : ¬ ((1 : I64).toInt ≤ x.toInt) := fun hge => h (Int64.le_iff_toInt_le.mpr hge)
      omega
    simp only [h, ↓reduceIte, h1]
    rw [int64_toInt_ofInt_inRange (max x.toInt 1) (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
    omega

private theorem odinMinI64_eq (a b : I64) :
    odinMinI64 a b = Int64.ofInt (min a.toInt b.toInt) := by
  unfold odinMinI64
  have ha1 := i64_toInt_ge_min a; have ha2 := i64_toInt_le_max a
  have hb1 := i64_toInt_ge_min b; have hb2 := i64_toInt_le_max b
  apply Int64.toInt_inj.mp
  by_cases h : a ≤ b
  · have hle : a.toInt ≤ b.toInt := Int64.le_iff_toInt_le.mp h
    simp only [h, ↓reduceIte]
    rw [int64_toInt_ofInt_inRange (min a.toInt b.toInt) (by omega) (by omega)]
    omega
  · have hgt : b.toInt < a.toInt := by
      have hnot : ¬ (a.toInt ≤ b.toInt) := fun hle => h (Int64.le_iff_toInt_le.mpr hle)
      omega
    simp only [h, ↓reduceIte]
    rw [int64_toInt_ofInt_inRange (min a.toInt b.toInt) (by omega) (by omega)]
    omega

/-! ### Part 1: `verify_cover_cert` exactness, bounds safety, soundness iff & float bug proofs -/

private theorem u32Shl_one_of_lt16 (v : Nat) (hv : v < 16) :
    u32Shl (1 : U32) (u64ToU32 (i64ToU64 (Int64.ofInt (v : Int)))) =
      .ok ((1 : U32) <<< UInt32.ofNat v) := by
  match v, hv with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
  | 8, _ => decide | 9, _ => decide | 10, _ => decide | 11, _ => decide
  | 12, _ => decide | 13, _ => decide | 14, _ => decide | 15, _ => decide
  | _ + 16, hv => exact absurd hv (by omega)

private theorem inner_vertex_loop_eq (we : OdinFloat64) (mask : U32) (nv : Nat) (hnv : nv ≤ 16)
    (body : I64 → Vector OdinFloat64 16 → Result (LoopStep (Vector OdinFloat64 16) OdinBool))
    (hstep : ∀ (v : Nat) (hv : v < 16) (cov : Vector OdinFloat64 16),
      body (Int64.ofInt (v : Int)) cov =
        .ok (.cont (if maskCoversVertex mask v then cov.set v ((cov[v]'hv) + we) hv else cov))) :
    ∀ rem (v : Nat) (cov : Vector OdinFloat64 16), v + rem = nv →
      rangeLoopNat (v : Int) rem cov body = .ok (.done (coverAddEdgeAux we mask v cov rem)) := by
  intro rem
  induction rem with
  | zero =>
    intro v cov _; simp [rangeLoopNat, coverAddEdgeAux]
  | succ k ih =>
    intro v cov hsum
    have hv : v < 16 := by omega
    unfold rangeLoopNat coverAddEdgeAux
    simp only [hv, ↓reduceDIte]
    rw [hstep v hv cov]
    simp only [result_bind_ok]
    have hcast : ((v : Int) + 1) = ((v + 1 : Nat) : Int) := by omega
    rw [hcast]
    exact ih (v + 1) _ (by omega)

private theorem outer_edge_loop_eq (w : OdinSlice OdinFloat64) (inc_mask : OdinSlice U32)
    (nv m : Nat) (hnv : nv ≤ 16) (hw : m ≤ w.size) (hi : m ≤ inc_mask.size)
    (body : I64 → Vector OdinFloat64 16 → Result (LoopStep (Vector OdinFloat64 16) OdinBool))
    (hstep : ∀ (e : Nat) (he1 : e < w.size) (he2 : e < inc_mask.size) (cov : Vector OdinFloat64 16),
      body (Int64.ofInt (e : Int)) cov =
        if !validWeight (w[e]'he1) then .ok (.ret false)
        else .ok (.cont (coverAddEdgeAux (w[e]'he1) (inc_mask[e]'he2) 0 cov nv))) :
    ∀ rem (e : Nat) (cov : Vector OdinFloat64 16), e + rem = m →
      rangeLoopNat (e : Int) rem cov body =
        match coverEdgeLoop w inc_mask nv e cov rem with
        | none => .ok (.ret false)
        | some cov' => .ok (.done cov') := by
  intro rem
  induction rem with
  | zero =>
    intro e cov _; simp [rangeLoopNat, coverEdgeLoop]
  | succ k ih =>
    intro e cov hsum
    have he1 : e < w.size := by omega
    have he2 : e < inc_mask.size := by omega
    unfold rangeLoopNat coverEdgeLoop
    simp only [he1, he2, and_self, ↓reduceDIte]
    rw [hstep e he1 he2 cov]
    cases hv : validWeight (w[e]'he1)
    · simp [result_bind_ok, result_pure]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_bind_ok]
      have hcast : ((e : Int) + 1) = ((e + 1 : Nat) : Int) := by omega
      rw [hcast]
      exact ih (e + 1) _ (by omega)

private theorem check_vertex_loop_eq (dw : OdinSlice OdinFloat64) (cov : Vector OdinFloat64 16)
    (nv : Nat) (hnv : nv ≤ 16) (hdw : nv ≤ dw.size)
    (body : I64 → Vector OdinFloat64 16 → Result (LoopStep (Vector OdinFloat64 16) OdinBool))
    (hstep : ∀ (v : Nat) (hv1 : v < dw.size) (hv2 : v < 16),
      body (Int64.ofInt (v : Int)) cov =
        if !validWeight (dw[v]'hv1) then .ok (.ret false)
        else if !finiteFloat (cov[v]'hv2) || !finiteFloat ((cov[v]'hv2) + (dw[v]'hv1)) ||
                ((cov[v]'hv2) + (dw[v]'hv1) < (1.0 : OdinFloat64)) then .ok (.ret false)
        else .ok (.cont cov)) :
    ∀ rem (v : Nat), v + rem = nv →
      rangeLoopNat (v : Int) rem cov body =
        if coverCheckLoop dw cov v rem then .ok (.done cov) else .ok (.ret false) := by
  intro rem
  induction rem with
  | zero =>
    intro v _; simp [rangeLoopNat, coverCheckLoop]
  | succ k ih =>
    intro v hsum
    have hv1 : v < dw.size := by omega
    have hv2 : v < 16 := by omega
    unfold rangeLoopNat coverCheckLoop
    simp only [hv1, hv2, and_self, ↓reduceDIte]
    rw [hstep v hv1 hv2]
    cases hvw : validWeight (dw[v]'hv1)
    · simp [result_bind_ok, result_pure]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hbad : (!finiteFloat (cov[v]'hv2) || !finiteFloat ((cov[v]'hv2) + (dw[v]'hv1)) ||
          decide ((cov[v]'hv2) + (dw[v]'hv1) < (1.0 : OdinFloat64))) = true
      · simp [hbad, result_bind_ok, result_pure]
      · simp only [hbad, ↓reduceIte, result_bind_ok]
        have hcast : ((v : Int) + 1) = ((v + 1 : Nat) : Int) := by omega
        rw [hcast]
        exact ih (v + 1) (by omega)

/-- Exact specification & universal UB-freedom of `ambi.odin:verify_cover_cert`.
Every slice index `w[e]`, `dw[v]`, `inc_mask[e]`, fixed-array access `cov[v]`,
and bit shift `u32(1) << uint(v)` (`v < nv ≤ 16 < 32`) is provably UB-free. -/
theorem verify_cover_cert_exact_and_bounds_safe
    (w dw : OdinSlice OdinFloat64) (inc_mask : OdinSlice U32) (nv m : I64)
    (hw : (w.size : Int) ≤ i64MaxInt) (hdw : (dw.size : Int) ≤ i64MaxInt)
    (hi : (inc_mask.size : Int) ≤ i64MaxInt) :
    verify_cover_cert w dw inc_mask nv m = .ok (verifyCoverCertSpec w dw inc_mask nv m) := by
  unfold verify_cover_cert verifyCoverCertSpec
  have h0 : (0 : I64).toInt = 0 := by decide
  have h16 : (16 : I64).toInt = 16 := by decide
  have hle0_nv : (nv <= (0 : I64)) ↔ nv.toInt ≤ 0 := by simp [Int64.le_iff_toInt_le, h0]
  have hgt16_nv : (nv > (16 : I64)) ↔ nv.toInt > 16 := by simp [Int64.lt_iff_toInt_lt, h16]
  have hle0_m : (m <= (0 : I64)) ↔ m.toInt ≤ 0 := by simp [Int64.le_iff_toInt_le, h0]
  by_cases hdim1 : nv.toInt ≤ 0 ∨ nv.toInt > 16 ∨ m.toInt ≤ 0
  · have hcond : (decide (nv <= (0 : I64)) || decide (nv > (16 : I64)) || decide (m <= (0 : I64))) = true := by
      rcases hdim1 with h | h | h
      · simp [hle0_nv.mpr h]
      · simp [hgt16_nv.mpr h]
      · simp [hle0_m.mpr h]
    have hspec : nv.toInt ≤ 0 ∨ nv.toInt > 16 ∨ m.toInt ≤ 0 ∨
        (w.size : Int) < m.toInt ∨ (dw.size : Int) < nv.toInt ∨ (inc_mask.size : Int) < m.toInt := by omega
    simp [hcond, hspec, result_bind_ok, result_pure]
  · have hnv_pos : 0 < nv.toInt := by omega
    have hnv_le : nv.toInt ≤ 16 := by omega
    have hm_pos : 0 < m.toInt := by omega
    have hcond1 : (decide (nv <= (0 : I64)) || decide (nv > (16 : I64)) || decide (m <= (0 : I64))) = false := by
      have h1 : decide (nv <= (0 : I64)) = false := decide_eq_false (fun h => by have := hle0_nv.mp h; omega)
      have h2 : decide (nv > (16 : I64)) = false := decide_eq_false (fun h => by have := hgt16_nv.mp h; omega)
      have h3 : decide (m <= (0 : I64)) = false := decide_eq_false (fun h => by have := hle0_m.mp h; omega)
      simp [h1, h2, h3]
    simp only [hcond1, Bool.false_eq_true, ↓reduceIte, sliceLen_ok w hw, sliceLen_ok dw hdw,
      sliceLen_ok inc_mask hi, result_bind_ok, result_pure]
    have hw_to := int64_toInt_ofInt_nat w.size hw
    have hdw_to := int64_toInt_ofInt_nat dw.size hdw
    have hi_to := int64_toInt_ofInt_nat inc_mask.size hi
    have hlt_w : (Int64.ofInt (w.size : Int) < m) ↔ (w.size : Int) < m.toInt := by
      simp [Int64.lt_iff_toInt_lt, hw_to]
    have hlt_dw : (Int64.ofInt (dw.size : Int) < nv) ↔ (dw.size : Int) < nv.toInt := by
      simp [Int64.lt_iff_toInt_lt, hdw_to]
    have hlt_i : (Int64.ofInt (inc_mask.size : Int) < m) ↔ (inc_mask.size : Int) < m.toInt := by
      simp [Int64.lt_iff_toInt_lt, hi_to]
    by_cases hshort : (w.size : Int) < m.toInt ∨ (dw.size : Int) < nv.toInt ∨ (inc_mask.size : Int) < m.toInt
    · have hspec : nv.toInt ≤ 0 ∨ nv.toInt > 16 ∨ m.toInt ≤ 0 ∨
          (w.size : Int) < m.toInt ∨ (dw.size : Int) < nv.toInt ∨ (inc_mask.size : Int) < m.toInt := by omega
      simp only [hspec, ↓reduceIte]
      rcases hshort with h | h | h
      · have : decide (Int64.ofInt (w.size : Int) < m) = true := decide_eq_true (hlt_w.mpr h)
        simp [this, result_bind_ok, result_pure]
      · by_cases h1 : Int64.ofInt (w.size : Int) < m
        · simp [h1, result_bind_ok, result_pure]
        · have : decide (Int64.ofInt (dw.size : Int) < nv) = true := decide_eq_true (hlt_dw.mpr h)
          simp [h1, this, result_bind_ok, result_pure]
      · by_cases h1 : Int64.ofInt (w.size : Int) < m
        · simp [h1, result_bind_ok, result_pure]
        · by_cases h2 : Int64.ofInt (dw.size : Int) < nv
          · simp [h1, h2, result_bind_ok, result_pure]
          · have : decide (Int64.ofInt (inc_mask.size : Int) < m) = true := decide_eq_true (hlt_i.mpr h)
            simp [h1, h2, this, result_bind_ok, result_pure]
    · have hspec_not : ¬ (nv.toInt ≤ 0 ∨ nv.toInt > 16 ∨ m.toInt ≤ 0 ∨
          (w.size : Int) < m.toInt ∨ (dw.size : Int) < nv.toInt ∨ (inc_mask.size : Int) < m.toInt) := by omega
      have h1 : ¬ (Int64.ofInt (w.size : Int) < m) := fun h => hshort (Or.inl (hlt_w.mp h))
      have h2 : ¬ (Int64.ofInt (dw.size : Int) < nv) := fun h => hshort (Or.inr (Or.inl (hlt_dw.mp h)))
      have h3 : ¬ (Int64.ofInt (inc_mask.size : Int) < m) := fun h => hshort (Or.inr (Or.inr (hlt_i.mp h)))
      simp only [h1, h2, h3, hspec_not, ↓reduceIte, decide_false, result_bind_ok, result_pure]
      have hnv_nat : nv.toInt.toNat ≤ 16 := by omega
      have hm_w : m.toInt.toNat ≤ w.size := by omega
      have hm_i : m.toInt.toNat ≤ inc_mask.size := by omega
      have hnv_dw : nv.toInt.toNat ≤ dw.size := by omega
      have hm_diff : (m.toInt - (0 : Int)).toNat = m.toInt.toNat := by omega
      have hnv_diff : (nv.toInt - (0 : Int)).toNat = nv.toInt.toNat := by omega
      have houter :
          ∀ body,
            (∀ (e : Nat) (he1 : e < w.size) (he2 : e < inc_mask.size) (cov : Vector OdinFloat64 16),
              body (Int64.ofInt (e : Int)) cov =
                if !validWeight (w[e]'he1) then .ok (.ret false)
                else .ok (.cont (coverAddEdgeAux (w[e]'he1) (inc_mask[e]'he2) 0 cov nv.toInt.toNat))) →
            rangeLoop (0 : I64) m (Vector.replicate 16 (0.0 : OdinFloat64)) body =
              match coverEdgeLoop w inc_mask nv.toInt.toNat 0 (Vector.replicate 16 (0.0 : OdinFloat64)) m.toInt.toNat with
              | none => .ok (.ret false)
              | some cov' => .ok (.done cov') := by
        intro body hstep
        unfold rangeLoop
        simp only [h0, hm_pos, ↓reduceIte, hm_diff]
        exact outer_edge_loop_eq w inc_mask nv.toInt.toNat m.toInt.toNat hnv_nat hm_w hm_i body hstep m.toInt.toNat 0 _ (by omega)
      rw [houter _ (by
        intro e he1 he2 cov
        rw [sliceGet_ofInt_ok w e he1 hw]
        unfold validWeight
        simp only [result_bind_ok, result_pure]
        cases hnan : odinFloatIsNaN (w[e]'he1)
        · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
          cases hinf : odinFloatIsInf (w[e]'he1) (0 : I64)
          · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
            by_cases hneg : w[e]'he1 < (0.0 : OdinFloat64)
            · simp [hneg, result_pure]
            · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                Bool.and_true, Bool.not_true]
              unfold rangeLoop
              simp only [h0, hnv_pos, ↓reduceIte, hnv_diff]
              have h0cast : (0 : Int) = ((0 : Nat) : Int) := rfl
              rw [h0cast, inner_vertex_loop_eq (w[e]'he1) (inc_mask[e]'he2) nv.toInt.toNat hnv_nat
                _
                (by
                  intro v hv cov'
                  rw [sliceGet_ofInt_ok inc_mask e he2 hi, u32Shl_one_of_lt16 v hv]
                  simp only [result_bind_ok, result_pure]
                  unfold maskCoversVertex
                  by_cases hbit : ((inc_mask[e]'he2 &&& (1 : U32) <<< UInt32.ofNat v) != (0 : U32)) = true
                  · simp only [hbit, ↓reduceIte, result_bind_ok, result_pure]
                    rw [fixedGetI64_ofInt_ok cov' v hv (by unfold i64MaxInt; omega)]
                    simp only [result_bind_ok, result_pure]
                    rw [fixedSetI64_ofInt_ok cov' v ((cov'[v]'hv) + (w[e]'he1)) hv (by unfold i64MaxInt; omega)]
                    rfl
                  · simp [hbit]) nv.toInt.toNat 0 cov (by omega)]
              rfl
          · simp [result_bind_ok, result_pure]
        · simp [result_bind_ok, result_pure])]
      cases hce : coverEdgeLoop w inc_mask nv.toInt.toNat 0 (Vector.replicate 16 (0.0 : OdinFloat64)) m.toInt.toNat with
      | none => rfl
      | some cov =>
        simp only [result_bind_ok, result_pure]
        have hcheck :
            ∀ body,
              (∀ (v : Nat) (hv1 : v < dw.size) (hv2 : v < 16),
                body (Int64.ofInt (v : Int)) cov =
                  if !validWeight (dw[v]'hv1) then .ok (.ret false)
                  else if !finiteFloat (cov[v]'hv2) || !finiteFloat ((cov[v]'hv2) + (dw[v]'hv1)) ||
                          ((cov[v]'hv2) + (dw[v]'hv1) < (1.0 : OdinFloat64)) then .ok (.ret false)
                  else .ok (.cont cov)) →
              rangeLoop (0 : I64) nv cov body =
                if coverCheckLoop dw cov 0 nv.toInt.toNat then .ok (.done cov) else .ok (.ret false) := by
          intro body hstep
          unfold rangeLoop
          simp only [h0, hnv_pos, ↓reduceIte, hnv_diff]
          exact check_vertex_loop_eq dw cov nv.toInt.toNat hnv_nat hnv_dw body hstep nv.toInt.toNat 0 (by omega)
        rw [hcheck _ (by
          intro v hv1 hv2
          rw [sliceGet_ofInt_ok dw v hv1 hdw]
          simp only [result_bind_ok, result_pure]
          unfold validWeight finiteFloat
          cases hnan : odinFloatIsNaN (dw[v]'hv1)
          · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
            cases hinf : odinFloatIsInf (dw[v]'hv1) (0 : I64)
            · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
              by_cases hneg : dw[v]'hv1 < (0.0 : OdinFloat64)
              · simp [hneg, result_pure]
              · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  Bool.and_true, Bool.not_true]
                rw [fixedGetI64_ofInt_ok cov v hv2 (by unfold i64MaxInt; omega)]
                simp only [result_bind_ok, result_pure]
                cases odinFloatIsNaN (cov[v]'hv2) <;>
                cases odinFloatIsInf (cov[v]'hv2) (0 : I64) <;>
                cases odinFloatIsNaN ((cov[v]'hv2) + (dw[v]'hv1)) <;>
                cases odinFloatIsInf ((cov[v]'hv2) + (dw[v]'hv1)) (0 : I64) <;>
                simp [result_bind_ok, result_pure]
            · simp [result_bind_ok, result_pure]
          · simp [result_bind_ok, result_pure])]
        cases coverCheckLoop dw cov 0 nv.toInt.toNat <;> rfl

/-- `verify_cover_cert` rejects all invalid dimension / slice-length inputs without UB. -/
theorem verify_cover_cert_invalid_dims_false
    (w dw : OdinSlice OdinFloat64) (inc_mask : OdinSlice U32) (nv m : I64)
    (hw : (w.size : Int) ≤ i64MaxInt) (hdw : (dw.size : Int) ≤ i64MaxInt)
    (hi : (inc_mask.size : Int) ≤ i64MaxInt)
    (hbad : nv.toInt ≤ 0 ∨ nv.toInt > 16 ∨ m.toInt ≤ 0 ∨
            (w.size : Int) < m.toInt ∨ (dw.size : Int) < nv.toInt ∨ (inc_mask.size : Int) < m.toInt) :
    verify_cover_cert w dw inc_mask nv m = .ok false := by
  rw [verify_cover_cert_exact_and_bounds_safe w dw inc_mask nv m hw hdw hi]
  unfold verifyCoverCertSpec
  simp [hbad]

private theorem coverAddEdgeAux_get (we : OdinFloat64) (mask : U32) :
    ∀ rem start (cov : Vector OdinFloat64 16) (j : Nat) (hj : j < 16),
      (coverAddEdgeAux we mask start cov rem)[j]'hj =
        if start ≤ j ∧ j < start + rem ∧ maskCoversVertex mask j then
          (cov[j]'hj) + we
        else cov[j]'hj := by
  intro rem
  induction rem with
  | zero =>
    intro start cov j hj
    have hnot : ¬ (start ≤ j ∧ j < start + 0 ∧ maskCoversVertex mask j = true) := by omega
    simp only [coverAddEdgeAux, hnot, ↓reduceIte]
  | succ k ih =>
    intro start cov j hj
    unfold coverAddEdgeAux
    rw [ih (start + 1) _ j hj]
    by_cases hjs : j = start
    · subst hjs
      have h1 : ¬ (j + 1 ≤ j ∧ j < j + 1 + k ∧ maskCoversVertex mask j) := by omega
      simp only [h1, ↓reduceIte, hj, ↓reduceDIte]
      by_cases hm : maskCoversVertex mask j
      · have h2 : j ≤ j ∧ j < j + (k + 1) ∧ maskCoversVertex mask j := ⟨Nat.le_refl _, by omega, hm⟩
        simp [hm, h2]
      · have h2 : ¬ (j ≤ j ∧ j < j + (k + 1) ∧ maskCoversVertex mask j) := by simp [hm]
        simp [hm, h2]
    · by_cases hs16 : start < 16
      · simp only [hs16, ↓reduceDIte]
        have hget : (if maskCoversVertex mask start then cov.set start ((cov[start]'hs16) + we) hs16 else cov)[j]'hj = cov[j]'hj := by
          split
          · exact Vector.getElem_set_ne hs16 hj (by omega)
          · rfl
        rw [hget]
        have heq : (start + 1 ≤ j ∧ j < start + 1 + k ∧ maskCoversVertex mask j = true) ↔
            (start ≤ j ∧ j < start + (k + 1) ∧ maskCoversVertex mask j = true) := by
          constructor <;> intro ⟨a, b, c⟩ <;> exact ⟨by omega, by omega, c⟩
        by_cases hcond : start + 1 ≤ j ∧ j < start + 1 + k ∧ maskCoversVertex mask j = true
        · simp [hcond, heq.mp hcond]
        · have hcond' : ¬ (start ≤ j ∧ j < start + (k + 1) ∧ maskCoversVertex mask j = true) := fun h => hcond (heq.mpr h)
          simp [hcond, hcond']
      · simp only [hs16, ↓reduceDIte]
        have heq : (start + 1 ≤ j ∧ j < start + 1 + k ∧ maskCoversVertex mask j = true) ↔
            (start ≤ j ∧ j < start + (k + 1) ∧ maskCoversVertex mask j = true) := by
          constructor <;> intro ⟨a, b, c⟩ <;> exact ⟨by omega, by omega, c⟩
        by_cases hcond : start + 1 ≤ j ∧ j < start + 1 + k ∧ maskCoversVertex mask j = true
        · simp [hcond, heq.mp hcond]
        · have hcond' : ¬ (start ≤ j ∧ j < start + (k + 1) ∧ maskCoversVertex mask j = true) := fun h => hcond (heq.mpr h)
          simp [hcond, hcond']

private theorem coverEdgeLoop_some_props (w : OdinSlice OdinFloat64) (inc_mask : OdinSlice U32)
    (nv : Nat) (hnv : nv ≤ 16) :
    ∀ rem e (cov cov' : Vector OdinFloat64 16)
      (hw : e + rem ≤ w.size) (hi : e + rem ≤ inc_mask.size),
      (∀ (v : Nat) (hv : v < nv), cov[v]'(by omega) = coverSumVertex w inc_mask v e) →
      coverEdgeLoop w inc_mask nv e cov rem = some cov' →
      (∀ k (hk : e ≤ k ∧ k < e + rem), validWeight (w[k]'(by omega)) = true) ∧
      (∀ (v : Nat) (hv : v < nv), cov'[v]'(by omega) = coverSumVertex w inc_mask v (e + rem)) := by
  intro rem
  induction rem with
  | zero =>
    intro e cov cov' _ _ hinv hsome
    simp only [coverEdgeLoop, Option.some.injEq] at hsome
    subst hsome
    exact ⟨fun k hk => by omega, by simpa using hinv⟩
  | succ k ih =>
    intro e cov cov' hw hi hinv hsome
    have he1 : e < w.size := by omega
    have he2 : e < inc_mask.size := by omega
    unfold coverEdgeLoop at hsome
    simp only [he1, he2, and_self, ↓reduceDIte] at hsome
    cases hvw : validWeight (w[e]'he1)
    · simp [hvw] at hsome
    · simp only [hvw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsome
      have hinv' : ∀ (v : Nat) (hv : v < nv),
          (coverAddEdgeAux (w[e]'he1) (inc_mask[e]'he2) 0 cov nv)[v]'(by omega) =
            coverSumVertex w inc_mask v (e + 1) := by
        intro v hv
        rw [coverAddEdgeAux_get]
        unfold coverSumVertex
        simp only [he1, he2, and_self, ↓reduceDIte, Nat.zero_le, Nat.zero_add, hv, true_and]
        rw [hinv v hv]
      have ⟨hall, hget⟩ := ih (e + 1) _ cov' (by omega) (by omega) hinv' hsome
      have hadd : e + 1 + k = e + (k + 1) := by omega
      constructor
      · intro j hj
        by_cases hje : j = e
        · subst hje; exact hvw
        · exact hall j ⟨by omega, by omega⟩
      · intro v hv
        rw [← hadd]
        exact hget v hv

private theorem coverEdgeLoop_of_valid (w : OdinSlice OdinFloat64) (inc_mask : OdinSlice U32)
    (nv : Nat) (hnv : nv ≤ 16) :
    ∀ rem e (cov : Vector OdinFloat64 16)
      (hw : e + rem ≤ w.size) (hi : e + rem ≤ inc_mask.size),
      (∀ k (hk : e ≤ k ∧ k < e + rem), validWeight (w[k]'(by omega)) = true) →
      ∃ cov', coverEdgeLoop w inc_mask nv e cov rem = some cov' := by
  intro rem
  induction rem with
  | zero =>
    intro e cov _ _ _; exact ⟨cov, rfl⟩
  | succ k ih =>
    intro e cov hw hi hall
    have he1 : e < w.size := by omega
    have he2 : e < inc_mask.size := by omega
    unfold coverEdgeLoop
    simp only [he1, he2, and_self, ↓reduceDIte, hall e ⟨Nat.le_refl _, by omega⟩,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ih (e + 1) _ (by omega) (by omega) (fun j hj => hall j ⟨by omega, by omega⟩)

private theorem coverCheckLoop_iff (dw : OdinSlice OdinFloat64) (cov : Vector OdinFloat64 16) :
    ∀ rem start (hdw : start + rem ≤ dw.size) (h16 : start + rem ≤ 16),
      (coverCheckLoop dw cov start rem = true ↔
        ∀ v (hv : start ≤ v ∧ v < start + rem),
          validWeight (dw[v]'(by omega)) = true ∧
          finiteFloat (cov[v]'(by omega)) = true ∧
          finiteFloat ((cov[v]'(by omega)) + (dw[v]'(by omega))) = true ∧
          ¬ ((cov[v]'(by omega)) + (dw[v]'(by omega)) < (1.0 : OdinFloat64))) := by
  intro rem
  induction rem with
  | zero =>
    intro start _ _
    simp only [coverCheckLoop, true_iff]
    intro v hv; omega
  | succ k ih =>
    intro start hdw h16
    have hs1 : start < dw.size := by omega
    have hs2 : start < 16 := by omega
    unfold coverCheckLoop
    simp only [hs1, hs2, and_self, ↓reduceDIte]
    cases hvw : validWeight (dw[start]'hs1)
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hall
      have := (hall start ⟨Nat.le_refl _, by omega⟩).1
      rw [hvw] at this; cases this
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hfc : finiteFloat (cov[start]'hs2)
      · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        have := (hall start ⟨Nat.le_refl _, by omega⟩).2.1
        rw [hfc] at this; cases this
      · cases hft : finiteFloat ((cov[start]'hs2) + (dw[start]'hs1))
        · simp only [Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true, false_iff]
          intro hall
          have := (hall start ⟨Nat.le_refl _, by omega⟩).2.2.1
          rw [hft] at this; cases this
        · by_cases hlt : (cov[start]'hs2) + (dw[start]'hs1) < (1.0 : OdinFloat64)
          · simp only [hlt, Bool.not_true, Bool.false_or, decide_true, ↓reduceIte, Bool.false_eq_true, false_iff]
            intro hall
            exact (hall start ⟨Nat.le_refl _, by omega⟩).2.2.2 hlt
          · simp only [hlt, Bool.not_true, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [ih (start + 1) (by omega) (by omega)]
            constructor
            · intro hall v hv
              by_cases hvs : v = start
              · subst hvs; exact ⟨hvw, hfc, hft, hlt⟩
              · exact hall v ⟨by omega, by omega⟩
            · intro hall v hv
              exact hall v ⟨by omega, by omega⟩

/-- Full soundness iff for `verify_cover_cert` under valid dimensions:
accepts iff every edge weight `w[e]` (`0 ≤ e < m`) is valid (non-NaN, finite, `≥ 0`),
every degree weight `dw[v]` (`0 ≤ v < nv`) is valid, and every vertex `v < nv` has finite
accumulated `cov[v]`, finite `cov[v] + dw[v]`, and `¬ (cov[v] + dw[v] < 1.0)`. -/
theorem verify_cover_cert_soundness_iff
    (w dw : OdinSlice OdinFloat64) (inc_mask : OdinSlice U32) (nv m : I64)
    (hw : (w.size : Int) ≤ i64MaxInt) (hdw : (dw.size : Int) ≤ i64MaxInt)
    (hi : (inc_mask.size : Int) ≤ i64MaxInt)
    (hnv_lo : 0 < nv.toInt) (hnv_hi : nv.toInt ≤ 16) (hm_lo : 0 < m.toInt)
    (hw_m : m.toInt ≤ (w.size : Int)) (hdw_nv : nv.toInt ≤ (dw.size : Int))
    (hi_m : m.toInt ≤ (inc_mask.size : Int)) :
    verify_cover_cert w dw inc_mask nv m = .ok true ↔
      (∀ (e : Nat) (he : e < w.size), e < m.toInt.toNat → validWeight (w[e]'he) = true) ∧
      (∀ (v : Nat) (hv : v < dw.size), v < nv.toInt.toNat →
        validWeight (dw[v]'hv) = true ∧
        finiteFloat (coverSumVertex w inc_mask v m.toInt.toNat) = true ∧
        finiteFloat (coverSumVertex w inc_mask v m.toInt.toNat + (dw[v]'hv)) = true ∧
        ¬ (coverSumVertex w inc_mask v m.toInt.toNat + (dw[v]'hv) < (1.0 : OdinFloat64))) := by
  rw [verify_cover_cert_exact_and_bounds_safe w dw inc_mask nv m hw hdw hi]
  unfold verifyCoverCertSpec
  have hnotbad : ¬ (nv.toInt ≤ 0 ∨ nv.toInt > 16 ∨ m.toInt ≤ 0 ∨
      (w.size : Int) < m.toInt ∨ (dw.size : Int) < nv.toInt ∨ (inc_mask.size : Int) < m.toInt) := by omega
  simp only [hnotbad, ↓reduceIte, Result.ok.injEq]
  have hbase : ∀ (v : Nat) (hv : v < nv.toInt.toNat),
      (Vector.replicate 16 (0.0 : OdinFloat64))[v]'(by omega) = coverSumVertex w inc_mask v 0 := by
    intro v hv; simp [coverSumVertex]
  cases hce : coverEdgeLoop w inc_mask nv.toInt.toNat 0 (Vector.replicate 16 (0.0 : OdinFloat64)) m.toInt.toNat with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    intro ⟨hw_ok, _⟩
    obtain ⟨cov', hcov'⟩ := coverEdgeLoop_of_valid w inc_mask nv.toInt.toNat (by omega)
      m.toInt.toNat 0 (Vector.replicate 16 (0.0 : OdinFloat64)) (by omega) (by omega)
      (fun k hk => hw_ok k (by omega) (by omega))
    rw [hce] at hcov'; cases hcov'
  | some cov =>
    have ⟨hall_w, hget_cov⟩ := coverEdgeLoop_some_props w inc_mask nv.toInt.toNat (by omega)
      m.toInt.toNat 0 _ cov (by omega) (by omega) hbase hce
    simp only [Nat.zero_add] at hall_w hget_cov
    rw [coverCheckLoop_iff dw cov nv.toInt.toNat 0 (by omega) (by omega)]
    simp only [Nat.zero_le, Nat.zero_add, true_and]
    constructor
    · intro hchk
      refine ⟨fun e he hlt => hall_w e ⟨Nat.zero_le _, hlt⟩, fun v hv hlt => ?_⟩
      have ⟨hd, hfc, hft, hc⟩ := hchk v hlt
      rw [hget_cov v hlt] at hfc hft hc
      exact ⟨hd, hfc, hft, hc⟩
    · intro ⟨_, hchk⟩ v hlt
      have ⟨hd, hfc, hft, hc⟩ := hchk v (by omega) hlt
      rw [hget_cov v hlt]
      exact ⟨hd, hfc, hft, hc⟩

/-- **Post-fix safety for A4 (`verify_cover_cert`)**:
Whenever accumulated `cov[v]` OR `cov[v] + dw[v]` overflows to `±Inf` or becomes `NaN`
at ANY vertex `v < nv`, `verify_cover_cert` unconditionally rejects the certificate (`.ok false`). -/
theorem verify_cover_cert_rejects_inf_and_nan_accum_fix
    (w dw : OdinSlice OdinFloat64) (inc_mask : OdinSlice U32) (nv m : I64)
    (hw : (w.size : Int) ≤ i64MaxInt) (hdw : (dw.size : Int) ≤ i64MaxInt)
    (hi : (inc_mask.size : Int) ≤ i64MaxInt)
    (v : Nat) (hv_dw : v < dw.size) (hv_nv : v < nv.toInt.toNat)
    (hbad_acc :
      odinFloatIsNaN (coverSumVertex w inc_mask v m.toInt.toNat) = true ∨
      odinFloatIsInf (coverSumVertex w inc_mask v m.toInt.toNat) (0 : I64) = true ∨
      odinFloatIsNaN (coverSumVertex w inc_mask v m.toInt.toNat + (dw[v]'hv_dw)) = true ∨
      odinFloatIsInf (coverSumVertex w inc_mask v m.toInt.toNat + (dw[v]'hv_dw)) (0 : I64) = true) :
    verify_cover_cert w dw inc_mask nv m = .ok false := by
  by_cases hdim : nv.toInt ≤ 0 ∨ nv.toInt > 16 ∨ m.toInt ≤ 0 ∨
      (w.size : Int) < m.toInt ∨ (dw.size : Int) < nv.toInt ∨ (inc_mask.size : Int) < m.toInt
  · exact verify_cover_cert_invalid_dims_false w dw inc_mask nv m hw hdw hi hdim
  · rw [verify_cover_cert_exact_and_bounds_safe w dw inc_mask nv m hw hdw hi]
    cases hb : verifyCoverCertSpec w dw inc_mask nv m
    · rfl
    · exfalso
      have htrue : verify_cover_cert w dw inc_mask nv m = .ok true := by
        rw [verify_cover_cert_exact_and_bounds_safe w dw inc_mask nv m hw hdw hi, hb]
      have ⟨_, hverts⟩ := (verify_cover_cert_soundness_iff w dw inc_mask nv m hw hdw hi
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp htrue
      have ⟨_, hfc, hft, _⟩ := hverts v hv_dw hv_nv
      unfold finiteFloat at hfc hft
      rcases hbad_acc with h | h | h | h
      · rw [h] at hfc; simp at hfc
      · rw [h] at hfc; simp at hfc
      · rw [h] at hft; simp at hft
      · rw [h] at hft; simp at hft

/-! ### Part 2: `ambi_quad_moment` & `ambi_cubic_moment` -/

/-- Exact dispatch of `ambi_quad_moment` and `ambi_cubic_moment`, plus nil-deref UB on `none`. -/
theorem ambi_quad_and_cubic_moment_exact (ap : Ambi_Edge_Profile) (ov iv : I64) :
    ambi_quad_moment (some ap) ov iv = .ok (quadMomentSpec ap ov iv, some ap) ∧
    ambi_cubic_moment (some ap) ov iv = .ok (cubicMomentSpec ap ov iv, some ap) ∧
    ambi_quad_moment none (2 : I64) (0 : I64) = .ub "nil pointer dereference" ∧
    ambi_cubic_moment none (3 : I64) (0 : I64) = .ub "nil pointer dereference" := by
  refine ⟨?_, ?_, by unfold ambi_quad_moment derefMut; rfl, by unfold ambi_cubic_moment derefMut; rfl⟩
  · unfold ambi_quad_moment quadMomentSpec derefMut
    by_cases h20 : (ov == (2 : I64) && iv == (0 : I64)) = true
    · simp only [h20, ↓reduceIte, result_bind_ok, result_pure]
      cases ap.has_self_loops <;> rfl
    · simp only [h20, ↓reduceIte]
      by_cases h11 : (ov == (1 : I64) && iv == (1 : I64)) = true
      · simp [h11, result_bind_ok, result_pure]
      · simp only [h11, ↓reduceIte]
        by_cases h02 : (ov == (0 : I64) && iv == (2 : I64)) = true
        · simp only [h02, ↓reduceIte, result_bind_ok, result_pure]
          cases ap.has_self_loops <;> rfl
        · simp [h02, result_pure]
  · unfold ambi_cubic_moment cubicMomentSpec derefMut
    by_cases h30 : (ov == (3 : I64) && iv == (0 : I64)) = true
    · simp only [h30, ↓reduceIte, result_bind_ok, result_pure]
      cases ap.has_self_loops <;> rfl
    · simp only [h30, ↓reduceIte]
      by_cases h21 : (ov == (2 : I64) && iv == (1 : I64)) = true
      · simp only [h21, ↓reduceIte, result_bind_ok, result_pure]
        cases ap.has_self_loops <;> rfl
      · simp only [h21, ↓reduceIte]
        by_cases h12 : (ov == (1 : I64) && iv == (2 : I64)) = true
        · simp only [h12, ↓reduceIte, result_bind_ok, result_pure]
          cases ap.has_self_loops <;> rfl
        · simp only [h12, ↓reduceIte]
          by_cases h03 : (ov == (0 : I64) && iv == (3 : I64)) = true
          · simp only [h03, ↓reduceIte, result_bind_ok, result_pure]
            cases ap.has_self_loops <;> rfl
          · simp [h03, result_pure]

private theorem quadMomentSpec_nonneg (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (ov iv : I64) : 0 ≤ (quadMomentSpec ap ov iv).toInt := by
  unfold quadMomentSpec
  rcases hap with ⟨hs20, hs11, hs02, hs20f, hs02f, _⟩
  split
  · cases ap.has_self_loops <;> simp [hs20, hs20f]
  · split
    · exact hs11
    · split
      · cases ap.has_self_loops <;> simp [hs02, hs02f]
      · rw [i64Max_toInt]; unfold i64MaxInt; omega

private theorem cubicMomentSpec_nonneg (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (ov iv : I64) : 0 ≤ (cubicMomentSpec ap ov iv).toInt := by
  unfold cubicMomentSpec
  rcases hap with ⟨_, _, _, _, _, _, hs30, hs21, hs12, hs03, hs30f, hs21f, hs12f, hs03f, _⟩
  split
  · cases ap.has_self_loops <;> simp [hs30, hs30f]
  · split
    · cases ap.has_self_loops <;> simp [hs21, hs21f]
    · split
      · cases ap.has_self_loops <;> simp [hs12, hs12f]
      · split
        · cases ap.has_self_loops <;> simp [hs03, hs03f]
        · rw [i64Max_toInt]; unfold i64MaxInt; omega

private theorem quadMomentSpec_mono {a b : Ambi_Edge_Profile} (hle : AmbiProfileLe a b)
    (ov iv : I64) : (quadMomentSpec a ov iv).toInt ≤ (quadMomentSpec b ov iv).toInt := by
  unfold quadMomentSpec
  rcases hle with ⟨hsl, _, _, hs20, hs11, hs02, hs20f, hs02f, _⟩
  rw [hsl]
  split
  · cases b.has_self_loops <;> simp [hs20, hs20f]
  · split
    · exact hs11
    · split
      · cases b.has_self_loops <;> simp [hs02, hs02f]
      · exact Int.le_refl _

private theorem cubicMomentSpec_mono {a b : Ambi_Edge_Profile} (hle : AmbiProfileLe a b)
    (ov iv : I64) : (cubicMomentSpec a ov iv).toInt ≤ (cubicMomentSpec b ov iv).toInt := by
  unfold cubicMomentSpec
  rcases hle with ⟨hsl, _, _, _, _, _, _, _, _, hs30, hs21, hs12, hs03, hs30f, hs21f, hs12f, hs03f, _⟩
  rw [hsl]
  split
  · cases b.has_self_loops <;> simp [hs30, hs30f]
  · split
    · cases b.has_self_loops <;> simp [hs21, hs21f]
    · split
      · cases b.has_self_loops <;> simp [hs12, hs12f]
      · split
        · cases b.has_self_loops <;> simp [hs03, hs03f]
        · exact Int.le_refl _

/-! ### Part 3: `ambi_triangle_bound` exactness, permutation invariance & monotonicity -/

private theorem outDeg3_valid_cases (x : I64) (h : ¬ (x.toInt < 0 ∨ x.toInt > 2)) :
    x = (0 : I64) ∨ x = (1 : I64) ∨ x = (2 : I64) := by
  have hx : x.toInt = 0 ∨ x.toInt = 1 ∨ x.toInt = 2 := by omega
  rcases hx with h0 | h1 | h2
  · left; exact Int64.toInt_inj.mp (by rw [h0]; decide)
  · right; left; exact Int64.toInt_inj.mp (by rw [h1]; decide)
  · right; right; exact Int64.toInt_inj.mp (by rw [h2]; decide)

private theorem outDeg4_valid_cases (x : I64) (h : ¬ (x.toInt < 0 ∨ x.toInt > 3)) :
    x = (0 : I64) ∨ x = (1 : I64) ∨ x = (2 : I64) ∨ x = (3 : I64) := by
  have hx : x.toInt = 0 ∨ x.toInt = 1 ∨ x.toInt = 2 ∨ x.toInt = 3 := by omega
  rcases hx with h0 | h1 | h2 | h3
  · left; exact Int64.toInt_inj.mp (by rw [h0]; decide)
  · right; left; exact Int64.toInt_inj.mp (by rw [h1]; decide)
  · right; right; left; exact Int64.toInt_inj.mp (by rw [h2]; decide)
  · right; right; right; exact Int64.toInt_inj.mp (by rw [h3]; decide)

private theorem i64_out_of_range_0_2 (x : I64) :
    ((x < (0 : I64)) || (x > (2 : I64))) = true ↔ (x.toInt < 0 ∨ x.toInt > 2) := by
  have h0 : (0 : I64).toInt = 0 := by decide
  have h2 : (2 : I64).toInt = 2 := by decide
  simp [Int64.lt_iff_toInt_lt, h0, h2]

private theorem i64_out_of_range_0_3 (x : I64) :
    ((x < (0 : I64)) || (x > (3 : I64))) = true ↔ (x.toInt < 0 ∨ x.toInt > 3) := by
  have h0 : (0 : I64).toInt = 0 := by decide
  have h3 : (3 : I64).toInt = 3 := by decide
  simp [Int64.lt_iff_toInt_lt, h0, h3]

private theorem ambi_triangle_post_loop_exact (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (out_deg : Vector I64 3) (has0 has1 has2 : Bool) (sumVal : Int) (hsum_nn : 0 ≤ sumVal) (hsum_le : sumVal ≤ i64MaxInt) :
    ((do
      let __init_34 : I64 := (odinMaxI64 (((← derefMut (some ap))).pmax) ((1 : I64)))
      let mut pm : I64 := __init_34
      let __init_36 : I64 := (← uop_sat_mul (pm) (Int64.ofInt sumVal))
      let mut cap : I64 := __init_36
      if (((← derefMut (some ap))).pmax > (1 : I64)) then do
        if (← (if (← (if ((← fixedGetI64 (out_deg) ((0 : I64))) == (1 : I64)) then (do pure (((← fixedGetI64 (out_deg) ((1 : I64))) == (1 : I64)))) else pure false)) then (do pure (((← fixedGetI64 (out_deg) ((2 : I64))) == (1 : I64)))) else pure false)) then do
          let __init_37 : I64 := (← uop_sat_add (Int64.ofInt sumVal) ((← uop_sat_mul (pm) ((← uop_sat_mul ((3 : I64)) ((← fixedGetI64 ((← fixedGetI64 (((← derefMut (some ap))).dup_d) ((1 : I64)))) ((0 : I64)))))))))
          let mut peel : I64 := __init_37
          if (peel < cap) then do
            let __asgn_38 : I64 := peel
            cap := __asgn_38
        else do
          if ((has0 && has1) && has2) then do
            let __init_39 : I64 := (← uop_sat_add ((← fixedGetI64 ((← fixedGetI64 (((← derefMut (some ap))).dup_d) ((1 : I64)))) ((1 : I64)))) ((← uop_sat_add ((← fixedGetI64 ((← fixedGetI64 (((← derefMut (some ap))).dup_d) ((0 : I64)))) ((1 : I64)))) ((← fixedGetI64 ((← fixedGetI64 (((← derefMut (some ap))).dup_d) ((0 : I64)))) ((0 : I64)))))))
            let mut exc : I64 := __init_39
            let __init_40 : I64 := (← uop_sat_add (Int64.ofInt sumVal) ((← uop_sat_mul (pm) (exc))))
            let mut __peel_41 : I64 := __init_40
            if (__peel_41 < cap) then do
              let __asgn_42 : I64 := __peel_41
              cap := __asgn_42
      if ((((← (if (((← derefMut (some ap))).pmax == (1 : I64)) then (do pure (((← derefMut (some ap))).is_antisym)) else pure false)) && has0) && has1) && has2) then do
        if (((← derefMut (some ap))).c2_sum < cap) then do
          let __asgn_43 : I64 := ((← derefMut (some ap))).c2_sum
          cap := __asgn_43
      return (cap, some ap)) : Result (I64 × Option Ambi_Edge_Profile)) =
    .ok (Int64.ofInt (
      let cap0 := satMulInt (effPmax ap) sumVal
      let cap1 :=
        if ap.pmax.toInt > 1 then
          if (out_deg[0] == 1 && out_deg[1] == 1 && out_deg[2] == 1) = true then
            min cap0 (satAddInt sumVal (satMulInt (effPmax ap) (satMulInt 3 ((ap.dup_d[1]'(by omega))[0]'(by omega)).toInt)))
          else if (has0 && has1 && has2) = true then
            min cap0 (satAddInt sumVal (satMulInt (effPmax ap) (satAddInt ((ap.dup_d[1]'(by omega))[1]'(by omega)).toInt
              (satAddInt ((ap.dup_d[0]'(by omega))[1]'(by omega)).toInt ((ap.dup_d[0]'(by omega))[0]'(by omega)).toInt))))
          else cap0
        else cap0
      if (ap.pmax == 1 && ap.is_antisym && has0 && has1 && has2) = true then
        min ap.c2_sum.toInt cap1
      else cap1), some ap) := by
  have hfg0 : fixedGetI64 out_deg (0 : I64) = .ok out_deg[0] := fixedGetI64_ofInt_ok out_deg 0 (by omega) (by unfold i64MaxInt; omega)
  have hfg1 : fixedGetI64 out_deg (1 : I64) = .ok out_deg[1] := fixedGetI64_ofInt_ok out_deg 1 (by omega) (by unfold i64MaxInt; omega)
  have hfg2 : fixedGetI64 out_deg (2 : I64) = .ok out_deg[2] := fixedGetI64_ofInt_ok out_deg 2 (by omega) (by unfold i64MaxInt; omega)
  have hpm_nn : 0 ≤ effPmax ap := by unfold effPmax; omega
  have hpm_le : effPmax ap ≤ i64MaxInt := by unfold effPmax; have := i64_toInt_le_max ap.pmax; unfold i64MaxInt at *; omega
  have hpm_to : (Int64.ofInt (effPmax ap)).toInt = effPmax ap :=
    int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hpm_le
  have hsum_to := int64_toInt_ofInt_inRange sumVal (by unfold i64MinInt; omega) hsum_le
  have hd10_nn : 0 ≤ ((ap.dup_d[1]'(by omega))[0]'(by omega)).toInt := hap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 0 (by omega) (by omega)
  have hd11_nn : 0 ≤ ((ap.dup_d[1]'(by omega))[1]'(by omega)).toInt := hap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 1 (by omega) (by omega)
  have hd01_nn : 0 ≤ ((ap.dup_d[0]'(by omega))[1]'(by omega)).toInt := hap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 1 (by omega) (by omega)
  have hd00_nn : 0 ≤ ((ap.dup_d[0]'(by omega))[0]'(by omega)).toInt := hap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 (by omega) (by omega)
  have hfg_d0 : fixedGetI64 ap.dup_d (0 : I64) = .ok (ap.dup_d[0]'(by omega)) :=
    fixedGetI64_ofInt_ok ap.dup_d 0 (by omega) (by unfold i64MaxInt; omega)
  have hfg_d1 : fixedGetI64 ap.dup_d (1 : I64) = .ok (ap.dup_d[1]'(by omega)) :=
    fixedGetI64_ofInt_ok ap.dup_d 1 (by omega) (by unfold i64MaxInt; omega)
  have hfg_d00 : fixedGetI64 (ap.dup_d[0]'(by omega)) (0 : I64) = .ok ((ap.dup_d[0]'(by omega))[0]'(by omega)) :=
    fixedGetI64_ofInt_ok (ap.dup_d[0]'(by omega)) 0 (by omega) (by unfold i64MaxInt; omega)
  have hfg_d01 : fixedGetI64 (ap.dup_d[0]'(by omega)) (1 : I64) = .ok ((ap.dup_d[0]'(by omega))[1]'(by omega)) :=
    fixedGetI64_ofInt_ok (ap.dup_d[0]'(by omega)) 1 (by omega) (by unfold i64MaxInt; omega)
  have hfg_d10 : fixedGetI64 (ap.dup_d[1]'(by omega)) (0 : I64) = .ok ((ap.dup_d[1]'(by omega))[0]'(by omega)) :=
    fixedGetI64_ofInt_ok (ap.dup_d[1]'(by omega)) 0 (by omega) (by unfold i64MaxInt; omega)
  have hfg_d11 : fixedGetI64 (ap.dup_d[1]'(by omega)) (1 : I64) = .ok ((ap.dup_d[1]'(by omega))[1]'(by omega)) :=
    fixedGetI64_ofInt_ok (ap.dup_d[1]'(by omega)) 1 (by omega) (by unfold i64MaxInt; omega)
  have hgt1_iff : (ap.pmax > (1 : I64)) ↔ ap.pmax.toInt > 1 := by
    have h1 : (1 : I64).toInt = 1 := by decide
    rw [gt_iff_lt, gt_iff_lt, Int64.lt_iff_toInt_lt, h1]
  have ⟨hcap_nn, hcap_le⟩ := satMulInt_bounds hpm_nn hsum_nn
  have hcap_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hcap_le
  have hderef : derefMut (some ap) = .ok ap := rfl
  simp only [hderef, odinMaxI64_one, result_bind_ok, result_pure]
  rw [show max ap.pmax.toInt 1 = effPmax ap from rfl]
  rw [uop_sat_mul_nonneg _ _ (by rw [hpm_to]; exact hpm_nn) (by rw [hsum_to]; exact hsum_nn), hpm_to, hsum_to]
  simp only [result_bind_ok, result_pure]
  by_cases hgt1 : ap.pmax.toInt > 1
  · have hgt1_i := hgt1_iff.mpr hgt1
    have hne1 : (ap.pmax == (1 : I64)) = false := Bool.eq_false_iff.mpr fun h => by
      have h1eq := congrArg Int64.toInt (beq_iff_eq.mp h)
      have h1 : (1 : I64).toInt = 1 := by decide
      omega
    have h3to : (3 : I64).toInt = 3 := by decide
    have hb_dir : ∀ (k : Bool → Result (I64 × Option Ambi_Edge_Profile)),
        ((if (out_deg[0] == 1) = true then Result.ok (out_deg[1] == 1) else Result.ok false) >>= fun x =>
         (if x = true then Result.ok (out_deg[2] == 1) else Result.ok false) >>= k) =
        k (out_deg[0] == 1 && out_deg[1] == 1 && out_deg[2] == 1) := by
      intro k; cases out_deg[0] == 1 <;> cases out_deg[1] == 1 <;> rfl
    simp only [hgt1_i, hgt1, ↓reduceIte, hfg0, hfg1, hfg2, result_bind_ok, result_pure, hne1,
      Bool.false_eq_true, Bool.false_and]
    rw [hb_dir]
    cases (out_deg[0] == 1 && out_deg[1] == 1 && out_deg[2] == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
      cases (has0 && has1 && has2)
      · simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
      · simp only [↓reduceIte, hfg_d0, hfg_d1, hfg_d00, hfg_d01, hfg_d11, result_bind_ok]
        have ⟨he01_nn, he01_le⟩ := satAddInt_bounds hd01_nn hd00_nn
        have he01_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) he01_le
        have ⟨he_nn, he_le⟩ := satAddInt_bounds hd11_nn he01_nn
        have he_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) he_le
        have ⟨hpe_nn, hpe_le⟩ := satMulInt_bounds hpm_nn he_nn
        have hpe_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hpe_le
        have ⟨hp_nn, hp_le⟩ := satAddInt_bounds hsum_nn hpe_nn
        have hp_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hp_le
        rw [uop_sat_add_nonneg _ _ hd01_nn hd00_nn]; simp only [result_bind_ok]
        rw [uop_sat_add_nonneg _ _ hd11_nn (by rw [he01_to]; exact he01_nn), he01_to]; simp only [result_bind_ok]
        rw [uop_sat_mul_nonneg _ _ (by rw [hpm_to]; exact hpm_nn) (by rw [he_to]; exact he_nn), hpm_to, he_to]; simp only [result_bind_ok]
        rw [uop_sat_add_nonneg _ _ (by rw [hsum_to]; exact hsum_nn) (by rw [hpe_to]; exact hpe_nn), hsum_to, hpe_to]; simp only [result_bind_ok]
        by_cases hlt : Int64.ofInt (satAddInt sumVal (satMulInt (effPmax ap) (satAddInt ((ap.dup_d[1]'(by omega))[1]'(by omega)).toInt (satAddInt ((ap.dup_d[0]'(by omega))[1]'(by omega)).toInt ((ap.dup_d[0]'(by omega))[0]'(by omega)).toInt)))) <
            Int64.ofInt (satMulInt (effPmax ap) sumVal)
        · have hlti := Int64.lt_iff_toInt_lt.mp hlt; rw [hp_to, hcap_to] at hlti
          simp only [hlt, ↓reduceIte, result_bind_ok, result_pure, Result.ok.injEq, Prod.mk.injEq, and_true]; congr 1; omega
        · have hgei : ¬ (satAddInt sumVal (satMulInt (effPmax ap) (satAddInt ((ap.dup_d[1]'(by omega))[1]'(by omega)).toInt (satAddInt ((ap.dup_d[0]'(by omega))[1]'(by omega)).toInt ((ap.dup_d[0]'(by omega))[0]'(by omega)).toInt))) <
              satMulInt (effPmax ap) sumVal) :=
            fun h' => hlt (Int64.lt_iff_toInt_lt.mpr (by rw [hp_to, hcap_to]; exact h'))
          simp only [hlt, ↓reduceIte, result_bind_ok, result_pure, Result.ok.injEq, Prod.mk.injEq, and_true]; congr 1; omega
    · simp only [↓reduceIte, hfg_d1, hfg_d10, result_bind_ok]
      have ⟨h3d_nn, h3d_le⟩ := satMulInt_bounds (show (0 : Int) ≤ 3 by omega) hd10_nn
      have h3d_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) h3d_le
      have ⟨hpe_nn, hpe_le⟩ := satMulInt_bounds hpm_nn h3d_nn
      have hpe_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hpe_le
      have ⟨hp_nn, hp_le⟩ := satAddInt_bounds hsum_nn hpe_nn
      have hp_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hp_le
      rw [uop_sat_mul_nonneg 3 _ (by rw [h3to]; omega) hd10_nn, h3to]; simp only [result_bind_ok]
      rw [uop_sat_mul_nonneg _ _ (by rw [hpm_to]; exact hpm_nn) (by rw [h3d_to]; exact h3d_nn), hpm_to, h3d_to]; simp only [result_bind_ok]
      rw [uop_sat_add_nonneg _ _ (by rw [hsum_to]; exact hsum_nn) (by rw [hpe_to]; exact hpe_nn), hsum_to, hpe_to]; simp only [result_bind_ok]
      by_cases hlt : Int64.ofInt (satAddInt sumVal (satMulInt (effPmax ap) (satMulInt 3 ((ap.dup_d[1]'(by omega))[0]'(by omega)).toInt))) <
          Int64.ofInt (satMulInt (effPmax ap) sumVal)
      · have hlti := Int64.lt_iff_toInt_lt.mp hlt; rw [hp_to, hcap_to] at hlti
        simp only [hlt, ↓reduceIte, result_bind_ok, result_pure, Result.ok.injEq, Prod.mk.injEq, and_true]; congr 1; omega
      · have hgei : ¬ (satAddInt sumVal (satMulInt (effPmax ap) (satMulInt 3 ((ap.dup_d[1]'(by omega))[0]'(by omega)).toInt)) <
            satMulInt (effPmax ap) sumVal) :=
          fun h' => hlt (Int64.lt_iff_toInt_lt.mpr (by rw [hp_to, hcap_to]; exact h'))
        simp only [hlt, ↓reduceIte, result_bind_ok, result_pure, Result.ok.injEq, Prod.mk.injEq, and_true]; congr 1; omega
  · have hgt1_f : ¬ (ap.pmax > (1 : I64)) := fun h => hgt1 (hgt1_iff.mp h)
    simp only [hgt1_f, hgt1, ↓reduceIte, result_bind_ok, result_pure]
    cases hpm1 : (ap.pmax == (1 : I64))
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, result_bind_ok]
    · simp only [↓reduceIte, Bool.true_and, result_bind_ok]
      cases (ap.is_antisym && has0 && has1 && has2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        by_cases hc2 : ap.c2_sum < Int64.ofInt (satMulInt (effPmax ap) sumVal)
        · have hc2i : ap.c2_sum.toInt < satMulInt (effPmax ap) sumVal := by
            have := Int64.lt_iff_toInt_lt.mp hc2; rwa [hcap_to] at this
          simp only [hc2, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_true]
          rw [show min ap.c2_sum.toInt (satMulInt (effPmax ap) sumVal) = ap.c2_sum.toInt by omega, int64_ofInt_toInt]
        · have hc2i : ¬ (ap.c2_sum.toInt < satMulInt (effPmax ap) sumVal) := by
            intro hlt; apply hc2; exact Int64.lt_iff_toInt_lt.mpr (by rwa [hcap_to])
          simp only [hc2, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_true]
          rw [show min ap.c2_sum.toInt (satMulInt (effPmax ap) sumVal) = satMulInt (effPmax ap) sumVal by omega]

private theorem ambi_tri_loop_step_ok (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (out_deg : Vector I64 3) (v d : I64) (h0 h1 h2 : Bool) (sum : I64)
    (hfg : fixedGetI64 out_deg v = .ok d) (hd : ¬ (d.toInt < 0 ∨ d.toInt > 2)) (hsnn : 0 ≤ sum.toInt) :
    (fun (v : I64) (__bst_23 : Option Ambi_Edge_Profile × OdinBool × OdinBool × OdinBool × I64) => (do
      let (__bst_23_ap, __bst_23_has0, __bst_23_has1, __bst_23_has2, __bst_23_sum) := __bst_23
      let mut ap : Option Ambi_Edge_Profile := __bst_23_ap
      let mut has0 : OdinBool := __bst_23_has0
      let mut has1 : OdinBool := __bst_23_has1
      let mut has2 : OdinBool := __bst_23_has2
      let mut sum : I64 := __bst_23_sum
      let __init_24 : I64 := (← fixedGetI64 out_deg v)
      let mut ov : I64 := __init_24
      if ((ov < (0 : I64)) || (ov > (2 : I64))) then do
        return LoopStep.ret ((Int64.ofInt i64MaxInt), ap)
      if (ov == (0 : I64)) then do
        let __asgn_25 : OdinBool := true
        has0 := __asgn_25
      else do
        if (ov == (1 : I64)) then do
          let __asgn_26 : OdinBool := true
          has1 := __asgn_26
        else do
          let __asgn_27 : OdinBool := true
          has2 := __asgn_27
      let __marg_28 : I64 := sum
      let __mcall_29 := (← ambi_quad_moment ap ov ((2 : I64) - ov))
      ap := __mcall_29.2
      let __marg_30 : I64 := __mcall_29.1
      let __asgn_31 : I64 := (← uop_sat_add __marg_28 __marg_30)
      sum := __asgn_31
      return LoopStep.cont (ap, has0, has1, has2, sum)
      : Result (LoopStep (Option Ambi_Edge_Profile × OdinBool × OdinBool × OdinBool × I64) (I64 × Option Ambi_Edge_Profile))))
      v (some ap, h0, h1, h2, sum) =
    .ok (.cont (some ap, h0 || (d == 0), h1 || (d == 1), h2 || (d == 2),
      Int64.ofInt (satAddInt sum.toInt (quadMomentSpec ap d ((2 : I64) - d)).toInt))) := by
  have hb : (decide (d < (0 : I64)) || decide (d > (2 : I64))) = false :=
    Bool.eq_false_iff.mpr (fun h => hd ((i64_out_of_range_0_2 _).mp h))
  have hq_nn := quadMomentSpec_nonneg ap hap d ((2 : I64) - d)
  dsimp only
  rw [hfg]; simp only [hb, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
  rcases outDeg3_valid_cases d hd with rfl | rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte,
      show ((0 : I64) == (1 : I64)) = false by decide,
      show ((0 : I64) == (2 : I64)) = false by decide, Bool.or_true, Bool.or_false,
      (ambi_quad_and_cubic_moment_exact ap (0 : I64) ((2 : I64) - (0 : I64))).1,
      uop_sat_add_nonneg sum _ hsnn hq_nn, result_bind_ok, result_pure]
  · simp only [beq_self_eq_true, ↓reduceIte,
      show ((1 : I64) == (0 : I64)) = false by decide,
      show ((1 : I64) == (2 : I64)) = false by decide, Bool.false_eq_true, Bool.or_true, Bool.or_false,
      (ambi_quad_and_cubic_moment_exact ap (1 : I64) ((2 : I64) - (1 : I64))).1,
      uop_sat_add_nonneg sum _ hsnn hq_nn, result_bind_ok, result_pure]
  · simp only [beq_self_eq_true, ↓reduceIte,
      show ((2 : I64) == (0 : I64)) = false by decide,
      show ((2 : I64) == (1 : I64)) = false by decide, Bool.false_eq_true, Bool.or_true, Bool.or_false,
      (ambi_quad_and_cubic_moment_exact ap (2 : I64) ((2 : I64) - (2 : I64))).1,
      uop_sat_add_nonneg sum _ hsnn hq_nn, result_bind_ok, result_pure]

private theorem ambi_tri_loop_step_bad (ap : Ambi_Edge_Profile)
    (out_deg : Vector I64 3) (v d : I64) (h0 h1 h2 : Bool) (sum : I64)
    (hfg : fixedGetI64 out_deg v = .ok d) (hd : d.toInt < 0 ∨ d.toInt > 2) :
    (fun (v : I64) (__bst_23 : Option Ambi_Edge_Profile × OdinBool × OdinBool × OdinBool × I64) => (do
      let (__bst_23_ap, __bst_23_has0, __bst_23_has1, __bst_23_has2, __bst_23_sum) := __bst_23
      let mut ap : Option Ambi_Edge_Profile := __bst_23_ap
      let mut has0 : OdinBool := __bst_23_has0
      let mut has1 : OdinBool := __bst_23_has1
      let mut has2 : OdinBool := __bst_23_has2
      let mut sum : I64 := __bst_23_sum
      let __init_24 : I64 := (← fixedGetI64 out_deg v)
      let mut ov : I64 := __init_24
      if ((ov < (0 : I64)) || (ov > (2 : I64))) then do
        return LoopStep.ret ((Int64.ofInt i64MaxInt), ap)
      if (ov == (0 : I64)) then do
        let __asgn_25 : OdinBool := true
        has0 := __asgn_25
      else do
        if (ov == (1 : I64)) then do
          let __asgn_26 : OdinBool := true
          has1 := __asgn_26
        else do
          let __asgn_27 : OdinBool := true
          has2 := __asgn_27
      let __marg_28 : I64 := sum
      let __mcall_29 := (← ambi_quad_moment ap ov ((2 : I64) - ov))
      ap := __mcall_29.2
      let __marg_30 : I64 := __mcall_29.1
      let __asgn_31 : I64 := (← uop_sat_add __marg_28 __marg_30)
      sum := __asgn_31
      return LoopStep.cont (ap, has0, has1, has2, sum)
      : Result (LoopStep (Option Ambi_Edge_Profile × OdinBool × OdinBool × OdinBool × I64) (I64 × Option Ambi_Edge_Profile))))
      v (some ap, h0, h1, h2, sum) =
    .ok (.ret (Int64.ofInt i64MaxInt, some ap)) := by
  have hb : (decide (d < (0 : I64)) || decide (d > (2 : I64))) = true := (i64_out_of_range_0_2 _).mpr hd
  dsimp only
  rw [hfg]; simp only [hb, ↓reduceIte, result_bind_ok, result_pure]

private theorem tri_deg_sum_branch (ap : Ambi_Edge_Profile) (out_deg : Vector I64 3)
    (hd0 : ¬ (out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 2))
    (hd1 : ¬ (out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 2))
    (hd2 : ¬ (out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 2))
    (k : Result (I64 × Option Ambi_Edge_Profile)) (v : Int)
    (hk : k = .ok (Int64.ofInt v, some ap)) :
    ((do
      if ((((← fixedGetI64 out_deg (0 : I64)) + (← fixedGetI64 out_deg (1 : I64))) +
            (← fixedGetI64 out_deg (2 : I64))) != (3 : I64)) then do
        return ((Int64.ofInt i64MaxInt), some ap)
      k) : Result (I64 × Option Ambi_Edge_Profile)) =
    .ok (Int64.ofInt (
      if out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 2 ∨ out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 2 ∨
         out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 2 ∨
         out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt ≠ 3 then
        i64MaxInt
      else v), some ap) := by
  have hfg0 : fixedGetI64 out_deg (0 : I64) = .ok out_deg[0] := fixedGetI64_ofInt_ok out_deg 0 (by omega) (by unfold i64MaxInt; omega)
  have hfg1 : fixedGetI64 out_deg (1 : I64) = .ok out_deg[1] := fixedGetI64_ofInt_ok out_deg 1 (by omega) (by unfold i64MaxInt; omega)
  have hfg2 : fixedGetI64 out_deg (2 : I64) = .ok out_deg[2] := fixedGetI64_ofInt_ok out_deg 2 (by omega) (by unfold i64MaxInt; omega)
  rw [hfg0, result_bind_ok, hfg1, result_bind_ok, hfg2, result_bind_ok]
  have hsum_deg_to : ((out_deg[0] + out_deg[1]) + out_deg[2]).toInt =
      out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt := by
    have h01 : (out_deg[0] + out_deg[1]).toInt = out_deg[0].toInt + out_deg[1].toInt := by
      rw [Int64.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [Int64.toInt_add, h01]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have h3_to : (3 : I64).toInt = 3 := by decide
  have hne3_iff : (((out_deg[0] + out_deg[1]) + out_deg[2]) != (3 : I64)) = true ↔
      out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt ≠ 3 := by
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro hne heq; apply hne; exact Int64.toInt_inj.mp (by rw [hsum_deg_to, h3_to, heq])
    · intro hne heq; apply hne; have := congrArg Int64.toInt heq; rw [hsum_deg_to, h3_to] at this; exact this
  by_cases hsum3 : out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt ≠ 3
  · have hdisj : out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 2 ∨ out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 2 ∨
        out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 2 ∨
        out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt ≠ 3 := by omega
    rw [hne3_iff.mpr hsum3]; simp only [hdisj, ↓reduceIte]; rfl
  · have hne3_f : (((out_deg[0] + out_deg[1]) + out_deg[2]) != (3 : I64)) = false :=
      Bool.eq_false_iff.mpr (fun h => hsum3 (hne3_iff.mp h))
    have hndisj : ¬ (out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 2 ∨ out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 2 ∨
        out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 2 ∨
        out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt ≠ 3) := by omega
    rw [hne3_f]; simp only [Bool.false_eq_true, hndisj, ↓reduceIte]; exact hk

/-- Exact closed-form specification & nil-safety for `ambi.odin:ambi_triangle_bound`. -/
theorem ambi_triangle_bound_exact_and_nil (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (out_deg : Vector I64 3) :
    ambi_triangle_bound none out_deg = .ok (Int64.ofInt i64MaxInt, none) ∧
    ambi_triangle_bound (some ap) out_deg = .ok (Int64.ofInt (ambiTriangleBoundSpec ap out_deg), some ap) := by
  refine ⟨by rfl, ?_⟩
  unfold ambi_triangle_bound ambiTriangleBoundSpec
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  have hfg0 : fixedGetI64 out_deg (0 : I64) = .ok out_deg[0] := fixedGetI64_ofInt_ok out_deg 0 (by omega) (by unfold i64MaxInt; omega)
  have hfg1 : fixedGetI64 out_deg (1 : I64) = .ok out_deg[1] := fixedGetI64_ofInt_ok out_deg 1 (by omega) (by unfold i64MaxInt; omega)
  have hfg2 : fixedGetI64 out_deg (2 : I64) = .ok out_deg[2] := fixedGetI64_ofInt_ok out_deg 2 (by omega) (by unfold i64MaxInt; omega)
  have hstep_ok := ambi_tri_loop_step_ok ap hap out_deg
  have hstep_bad := ambi_tri_loop_step_bad ap out_deg
  by_cases hd0 : out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 2
  · rw [rangeLoop_0_3_ret0 (hstep_bad 0 out_deg[0] false false false 0 hfg0 hd0)]
    have hdisj : out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 2 ∨ out_deg[1].toInt < 0 ∨
        out_deg[1].toInt > 2 ∨ out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 2 ∨
        out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt ≠ 3 := by omega
    simp only [hdisj, ↓reduceIte, result_bind_ok, result_pure]
  · have hq0_nn := quadMomentSpec_nonneg ap hap out_deg[0] ((2 : I64) - out_deg[0])
    have hq0_le := i64_toInt_le_max (quadMomentSpec ap out_deg[0] ((2 : I64) - out_deg[0]))
    have h0_to : (0 : I64).toInt = 0 := by decide
    have hs0 : satAddInt (0 : I64).toInt (quadMomentSpec ap out_deg[0] ((2 : I64) - out_deg[0])).toInt =
        (quadMomentSpec ap out_deg[0] ((2 : I64) - out_deg[0])).toInt := by
      rw [h0_to, satAddInt_zero_left hq0_nn hq0_le]
    have hloop0 := hstep_ok 0 out_deg[0] false false false 0 hfg0 hd0 (by omega)
    rw [hs0, int64_ofInt_toInt] at hloop0
    by_cases hd1 : out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 2
    · rw [rangeLoop_0_3_ret1 hloop0 (hstep_bad 1 out_deg[1] _ _ _ _ hfg1 hd1)]
      have hdisj : out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 2 ∨ out_deg[1].toInt < 0 ∨
          out_deg[1].toInt > 2 ∨ out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 2 ∨
          out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt ≠ 3 := by omega
      simp only [hdisj, ↓reduceIte, result_bind_ok, result_pure]
    · have hq1_nn := quadMomentSpec_nonneg ap hap out_deg[1] ((2 : I64) - out_deg[1])
      have ⟨hs01_nn, hs01_le⟩ := satAddInt_bounds hq0_nn hq1_nn
      have hs01_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hs01_le
      have hloop1 := hstep_ok 1 out_deg[1] (false || (out_deg[0] == 0)) (false || (out_deg[0] == 1))
        (false || (out_deg[0] == 2)) (quadMomentSpec ap out_deg[0] ((2 : I64) - out_deg[0])) hfg1 hd1 hq0_nn
      by_cases hd2 : out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 2
      · rw [rangeLoop_0_3_ret2 hloop0 hloop1 (hstep_bad 2 out_deg[2] _ _ _ _ hfg2 hd2)]
        have hdisj : out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 2 ∨ out_deg[1].toInt < 0 ∨
            out_deg[1].toInt > 2 ∨ out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 2 ∨
            out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt ≠ 3 := by omega
        simp only [hdisj, ↓reduceIte, result_bind_ok, result_pure]
      · have hq2_nn := quadMomentSpec_nonneg ap hap out_deg[2] ((2 : I64) - out_deg[2])
        have hloop2 := hstep_ok 2 out_deg[2]
          ((false || (out_deg[0] == 0)) || (out_deg[1] == 0))
          ((false || (out_deg[0] == 1)) || (out_deg[1] == 1))
          ((false || (out_deg[0] == 2)) || (out_deg[1] == 2))
          (Int64.ofInt (satAddInt (quadMomentSpec ap out_deg[0] ((2 : I64) - out_deg[0])).toInt
            (quadMomentSpec ap out_deg[1] ((2 : I64) - out_deg[1])).toInt))
          hfg2 hd2 (by rw [hs01_to]; exact hs01_nn)
        rw [hs01_to] at hloop2
        rw [rangeLoop_0_3_cont hloop0 hloop1 hloop2, result_bind_ok]
        simp only [Bool.false_or]
        have ⟨hsum_nn, hsum_le⟩ := satAddInt_bounds hs01_nn hq2_nn
        have hpost := ambi_triangle_post_loop_exact ap hap out_deg
          ((out_deg[0] == 0) || (out_deg[1] == 0) || (out_deg[2] == 0))
          ((out_deg[0] == 1) || (out_deg[1] == 1) || (out_deg[2] == 1))
          ((out_deg[0] == 2) || (out_deg[1] == 2) || (out_deg[2] == 2))
          _ hsum_nn hsum_le
        rw [tri_deg_sum_branch ap out_deg hd0 hd1 hd2 _ _ hpost]
        simp only [Bool.and_assoc]

/-- Permutation invariance of `ambi.odin:ambi_triangle_bound`: swapping any two vertices
(which generates all of $S_3$) leaves the triangle bound identically unchanged on any
non-negative `Ambi_Edge_Profile`. -/
theorem ambi_triangle_bound_permutation_invariant (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (a b c : I64) :
    ambi_triangle_bound (some ap) #v[a, b, c] = ambi_triangle_bound (some ap) #v[b, a, c] ∧
    ambi_triangle_bound (some ap) #v[a, b, c] = ambi_triangle_bound (some ap) #v[a, c, b] := by
  have h1 := (ambi_triangle_bound_exact_and_nil ap hap #v[a, b, c]).2
  have h2 := (ambi_triangle_bound_exact_and_nil ap hap #v[b, a, c]).2
  have h3 := (ambi_triangle_bound_exact_and_nil ap hap #v[a, c, b]).2
  rw [h1, h2, h3]
  have ha := quadMomentSpec_nonneg ap hap a (2 - a)
  have hb := quadMomentSpec_nonneg ap hap b (2 - b)
  have hc := quadMomentSpec_nonneg ap hap c (2 - c)
  constructor
  · congr 2; unfold ambiTriangleBoundSpec
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    have hdisj : (a.toInt < 0 ∨ a.toInt > 2 ∨ b.toInt < 0 ∨ b.toInt > 2 ∨ c.toInt < 0 ∨ c.toInt > 2 ∨ a.toInt + b.toInt + c.toInt ≠ 3) ↔
        (b.toInt < 0 ∨ b.toInt > 2 ∨ a.toInt < 0 ∨ a.toInt > 2 ∨ c.toInt < 0 ∨ c.toInt > 2 ∨ b.toInt + a.toInt + c.toInt ≠ 3) := by omega
    by_cases hbad : a.toInt < 0 ∨ a.toInt > 2 ∨ b.toInt < 0 ∨ b.toInt > 2 ∨ c.toInt < 0 ∨ c.toInt > 2 ∨ a.toInt + b.toInt + c.toInt ≠ 3
    · simp [hbad, hdisj.mp hbad]
    · have hbad2 : ¬ (b.toInt < 0 ∨ b.toInt > 2 ∨ a.toInt < 0 ∨ a.toInt > 2 ∨ c.toInt < 0 ∨ c.toInt > 2 ∨ b.toInt + a.toInt + c.toInt ≠ 3) :=
        fun h => hbad (hdisj.mpr h)
      simp only [hbad, hbad2, ↓reduceIte]
      rw [satAddInt_comm (quadMomentSpec ap a (2 - a)).toInt (quadMomentSpec ap b (2 - b)).toInt]
      have ho0 : (a == 0 || b == 0 || c == 0) = (b == 0 || a == 0 || c == 0) := by cases a == 0 <;> cases b == 0 <;> rfl
      have ho1 : (a == 1 || b == 1 || c == 1) = (b == 1 || a == 1 || c == 1) := by cases a == 1 <;> cases b == 1 <;> rfl
      have ho2 : (a == 2 || b == 2 || c == 2) = (b == 2 || a == 2 || c == 2) := by cases a == 2 <;> cases b == 2 <;> rfl
      have hdir : (a == 1 && b == 1 && c == 1) = (b == 1 && a == 1 && c == 1) := by cases a == 1 <;> cases b == 1 <;> rfl
      simp only [ho0, ho1, ho2, hdir]
      rfl
  · congr 2; unfold ambiTriangleBoundSpec
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    have hdisj : (a.toInt < 0 ∨ a.toInt > 2 ∨ b.toInt < 0 ∨ b.toInt > 2 ∨ c.toInt < 0 ∨ c.toInt > 2 ∨ a.toInt + b.toInt + c.toInt ≠ 3) ↔
        (a.toInt < 0 ∨ a.toInt > 2 ∨ c.toInt < 0 ∨ c.toInt > 2 ∨ b.toInt < 0 ∨ b.toInt > 2 ∨ a.toInt + c.toInt + b.toInt ≠ 3) := by omega
    by_cases hbad : a.toInt < 0 ∨ a.toInt > 2 ∨ b.toInt < 0 ∨ b.toInt > 2 ∨ c.toInt < 0 ∨ c.toInt > 2 ∨ a.toInt + b.toInt + c.toInt ≠ 3
    · simp [hbad, hdisj.mp hbad]
    · have hbad2 : ¬ (a.toInt < 0 ∨ a.toInt > 2 ∨ c.toInt < 0 ∨ c.toInt > 2 ∨ b.toInt < 0 ∨ b.toInt > 2 ∨ a.toInt + c.toInt + b.toInt ≠ 3) :=
        fun h => hbad (hdisj.mpr h)
      simp only [hbad, hbad2, ↓reduceIte]
      have hsum : satAddInt (satAddInt (quadMomentSpec ap a (2 - a)).toInt (quadMomentSpec ap b (2 - b)).toInt) (quadMomentSpec ap c (2 - c)).toInt =
          satAddInt (satAddInt (quadMomentSpec ap a (2 - a)).toInt (quadMomentSpec ap c (2 - c)).toInt) (quadMomentSpec ap b (2 - b)).toInt := by
        rw [satAddInt_assoc ha hb hc, satAddInt_comm (quadMomentSpec ap b (2 - b)).toInt (quadMomentSpec ap c (2 - c)).toInt, ← satAddInt_assoc ha hc hb]
      rw [hsum]
      have ho0 : (a == 0 || b == 0 || c == 0) = (a == 0 || c == 0 || b == 0) := by cases a == 0 <;> cases b == 0 <;> cases c == 0 <;> rfl
      have ho1 : (a == 1 || b == 1 || c == 1) = (a == 1 || c == 1 || b == 1) := by cases a == 1 <;> cases b == 1 <;> cases c == 1 <;> rfl
      have ho2 : (a == 2 || b == 2 || c == 2) = (a == 2 || c == 2 || b == 2) := by cases a == 2 <;> cases b == 2 <;> cases c == 2 <;> rfl
      have hdir : (a == 1 && b == 1 && c == 1) = (a == 1 && c == 1 && b == 1) := by cases a == 1 <;> cases b == 1 <;> cases c == 1 <;> rfl
      simp only [ho0, ho1, ho2, hdir]
      rfl

/-- Non-negativity, pointwise monotonicity, peeling tightening, and `c2_sum` tightening of `ambi_triangle_bound`. -/
theorem ambi_triangle_bound_nonneg_monotone_and_c2_cap
    (a b : Ambi_Edge_Profile) (ha : NonNegAmbiProfile a) (hle : AmbiProfileLe a b)
    (out_deg : Vector I64 3) :
    0 ≤ ambiTriangleBoundSpec a out_deg ∧
    ambiTriangleBoundSpec a out_deg ≤ i64MaxInt ∧
    ambiTriangleBoundSpec a out_deg ≤ ambiTriangleBoundSpec b out_deg ∧
    (a.pmax = 1 → a.is_antisym = true → out_deg = #v[2, 1, 0] →
      ambiTriangleBoundSpec a out_deg ≤ a.c2_sum.toInt) := by
  have hq0a := quadMomentSpec_nonneg a ha out_deg[0] ((2 : I64) - out_deg[0])
  have hq1a := quadMomentSpec_nonneg a ha out_deg[1] ((2 : I64) - out_deg[1])
  have hq2a := quadMomentSpec_nonneg a ha out_deg[2] ((2 : I64) - out_deg[2])
  have ⟨hs01a, _⟩ := satAddInt_bounds hq0a hq1a
  have ⟨hsuma, _⟩ := satAddInt_bounds hs01a hq2a
  have hpma : 0 ≤ effPmax a := by unfold effPmax; omega
  have ⟨hcapa0, hcapam⟩ := satMulInt_bounds hpma hsuma
  have hc2a : 0 ≤ a.c2_sum.toInt := ha.2.2.2.2.2.1
  have hc2am : a.c2_sum.toInt ≤ i64MaxInt := i64_toInt_le_max a.c2_sum
  have hd10a := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 0 (by omega) (by omega)
  have hd11a := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 1 (by omega) (by omega)
  have hd01a := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 1 (by omega) (by omega)
  have hd00a := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 (by omega) (by omega)
  have ⟨h3da, _⟩ := satMulInt_bounds (show (0 : Int) ≤ 3 by omega) hd10a
  have ⟨hpm3da, _⟩ := satMulInt_bounds hpma h3da
  have ⟨hpdir0, hpdirm⟩ := satAddInt_bounds hsuma hpm3da
  have ⟨he01a, _⟩ := satAddInt_bounds hd01a hd00a
  have ⟨heffa, _⟩ := satAddInt_bounds hd11a he01a
  have ⟨hpmeffa, _⟩ := satMulInt_bounds hpma heffa
  have ⟨hpff0, hpffm⟩ := satAddInt_bounds hsuma hpmeffa
  have hcap_bounds : ∀ (c p1 p2 c2 : Int) (P : Prop) [Decidable P] (b2 b3 b4 : Bool),
      0 ≤ c → c ≤ i64MaxInt → 0 ≤ p1 → p1 ≤ i64MaxInt → 0 ≤ p2 → p2 ≤ i64MaxInt → 0 ≤ c2 → c2 ≤ i64MaxInt →
      let cap1 := if P then (if b2 = true then min c p1 else if b3 = true then min c p2 else c) else c
      let res := if b4 = true then min c2 cap1 else cap1
      0 ≤ res ∧ res ≤ i64MaxInt := by
    intro c p1 p2 c2 P _ b2 b3 b4 hc0 hcm hp10 hp1m hp20 hp2m hc20 hc2m
    by_cases hP : P <;> cases b2 <;> cases b3 <;> cases b4 <;> simp only [hP, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hcap_mono : ∀ (cA cB p1A p1B p2A p2B c2A c2B : Int) (P : Prop) [Decidable P] (b2 b3 b4 : Bool),
      cA ≤ cB → p1A ≤ p1B → p2A ≤ p2B → c2A ≤ c2B →
      (let cap1A := if P then (if b2 = true then min cA p1A else if b3 = true then min cA p2A else cA) else cA
       if b4 = true then min c2A cap1A else cap1A) ≤
      (let cap1B := if P then (if b2 = true then min cB p1B else if b3 = true then min cB p2B else cB) else cB
       if b4 = true then min c2B cap1B else cap1B) := by
    intro cA cB p1A p1B p2A p2B c2A c2B P _ b2 b3 b4 hc hp1 hp2 hc2
    by_cases hP : P <;> cases b2 <;> cases b3 <;> cases b4 <;> simp only [hP, ↓reduceIte, Bool.false_eq_true] <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ambiTriangleBoundSpec; dsimp only
    split
    · unfold i64MaxInt; omega
    · exact (hcap_bounds _ _ _ _ (a.pmax.toInt > 1) _ _ _ hcapa0 hcapam hpdir0 hpdirm hpff0 hpffm hc2a hc2am).1
  · unfold ambiTriangleBoundSpec; dsimp only
    split
    · exact Int.le_refl _
    · exact (hcap_bounds _ _ _ _ (a.pmax.toInt > 1) _ _ _ hcapa0 hcapam hpdir0 hpdirm hpff0 hpffm hc2a hc2am).2
  · unfold ambiTriangleBoundSpec; dsimp only
    have hpmeq : effPmax a = effPmax b := by unfold effPmax; rw [hle.2.2.1]
    have hq0le := quadMomentSpec_mono hle out_deg[0] ((2 : I64) - out_deg[0])
    have hq1le := quadMomentSpec_mono hle out_deg[1] ((2 : I64) - out_deg[1])
    have hq2le := quadMomentSpec_mono hle out_deg[2] ((2 : I64) - out_deg[2])
    have hsumle := satAddInt_mono (satAddInt_mono hq0le hq1le) hq2le
    have hc2le : a.c2_sum.toInt ≤ b.c2_sum.toInt := hle.2.2.2.2.2.2.2.2.1
    have hd10le := hle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 0 (by omega) (by omega)
    have hd11le := hle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 1 (by omega) (by omega)
    have hd01le := hle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 1 (by omega) (by omega)
    have hd00le := hle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 (by omega) (by omega)
    split
    · exact Int.le_refl _
    · rw [hle.2.2.1, hle.2.1]
      have hcaple := satMulInt_mono hpma hsuma (by rw [hpmeq]; exact Int.le_refl _) hsumle
      have hpdirle := satAddInt_mono hsumle (satMulInt_mono hpma h3da (by rw [hpmeq]; exact Int.le_refl _)
        (satMulInt_mono (by omega) hd10a (Int.le_refl _) hd10le))
      have hpffle := satAddInt_mono hsumle (satMulInt_mono hpma heffa (by rw [hpmeq]; exact Int.le_refl _)
        (satAddInt_mono hd11le (satAddInt_mono hd01le hd00le)))
      exact hcap_mono _ _ _ _ _ _ _ _ (b.pmax.toInt > 1) _ _ _ hcaple hpdirle hpffle hc2le
  · intro hp1 hasym hdeg
    subst hdeg
    unfold ambiTriangleBoundSpec
    simp [hp1, hasym]
    omega

/-! ### Part 4: `ambi_k4_bound` exactness, non-negativity, monotonicity & `c3_sum` cap -/

private theorem cond_k4_chain {α : Type} (p a b0 b1 b2 b3 : Bool) (k : Bool → Result α) :
    ((if p = true then Result.ok a else Result.ok false) >>= fun x1 =>
     (if x1 = true then Result.ok b0 else Result.ok false) >>= fun x2 =>
     (if x2 = true then Result.ok b1 else Result.ok false) >>= fun x3 =>
     (if x3 = true then Result.ok b2 else Result.ok false) >>= fun x4 =>
     (if x4 = true then Result.ok b3 else Result.ok false) >>= k) =
    k (p && a && b0 && b1 && b2 && b3) := by
  cases p <;> cases a <;> cases b0 <;> cases b1 <;> cases b2 <;> rfl

private theorem cond_k4_peel_chain {α : Type} (P : Prop) [Decidable P] (b0 b1 b2 b3 : Bool) (k : Bool → Result α) :
    ((if P then Result.ok b0 else Result.ok false) >>= fun x1 =>
     (if x1 = true then Result.ok b1 else Result.ok false) >>= fun x2 =>
     (if x2 = true then Result.ok b2 else Result.ok false) >>= fun x3 =>
     (if x3 = true then Result.ok b3 else Result.ok false) >>= k) =
    k (decide P && b0 && b1 && b2 && b3) := by
  by_cases hP : P <;> simp only [hP, decide_true, decide_false, ↓reduceIte] <;>
    cases b0 <;> cases b1 <;> cases b2 <;> rfl

private theorem sort3Desc_eq_max_mid_min (x y z : Int) :
    let r := sort3Desc x y z
    r.1 = max (max x y) z ∧
    r.2.2 = min (min x y) z ∧
    r.1 + r.2.1 + r.2.2 = x + y + z ∧
    r.2.1 = max (min x y) (min (max x y) z) := by
  unfold sort3Desc
  dsimp only
  split <;> dsimp only <;> split <;> dsimp only <;> (try split) <;> (try dsimp only) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem sort3Desc_props (x y z : Int) :
    let r := sort3Desc x y z
    r.1 ≥ r.2.1 ∧ r.2.1 ≥ r.2.2 ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2) ∧
    (∀ x' y' z', x ≤ x' → y ≤ y' → z ≤ z' →
      let r' := sort3Desc x' y' z'
      r.1 ≤ r'.1 ∧ r.2.1 ≤ r'.2.1 ∧ r.2.2 ≤ r'.2.2) := by
  have h1 := sort3Desc_eq_max_mid_min x y z
  refine ⟨by omega, by omega, fun hx hy hz => by omega, fun x' y' z' hx hy hz => ?_⟩
  have h2 := sort3Desc_eq_max_mid_min x' y' z'
  omega

private theorem k4RoleExc_bounds (pm pm2 pm3 x y z : Int)
    (hpm : 0 ≤ pm) (hpm2 : 0 ≤ pm2) (hpm3 : 0 ≤ pm3)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ k4RoleExc pm pm2 pm3 x y z ∧ k4RoleExc pm pm2 pm3 x y z ≤ i64MaxInt := by
  unfold k4RoleExc
  have ⟨_, _, hnn, _⟩ := sort3Desc_props x y z
  have ⟨hr0, hr1, hr2⟩ := hnn hx hy hz
  have ⟨h0, _⟩ := satMulInt_bounds hpm hr0
  have ⟨h1, _⟩ := satMulInt_bounds hpm2 hr1
  have ⟨h2, _⟩ := satMulInt_bounds hpm3 hr2
  have ⟨h12, _⟩ := satAddInt_bounds h1 h2
  exact satAddInt_bounds h0 h12

private theorem k4RoleExc_mono (pm pm2 pm3 x y z x' y' z' : Int)
    (hpm : 0 ≤ pm) (hpm2 : 0 ≤ pm2) (hpm3 : 0 ≤ pm3)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hle_x : x ≤ x') (hle_y : y ≤ y') (hle_z : z ≤ z') :
    k4RoleExc pm pm2 pm3 x y z ≤ k4RoleExc pm pm2 pm3 x' y' z' := by
  unfold k4RoleExc
  have ⟨_, _, hnn, hmono⟩ := sort3Desc_props x y z
  have ⟨hr0, hr1, hr2⟩ := hnn hx hy hz
  have ⟨hm0, hm1, hm2⟩ := hmono x' y' z' hle_x hle_y hle_z
  exact satAddInt_mono
    (satMulInt_mono hpm hr0 (Int.le_refl _) hm0)
    (satAddInt_mono
      (satMulInt_mono hpm2 hr1 (Int.le_refl _) hm1)
      (satMulInt_mono hpm3 hr2 (Int.le_refl _) hm2))

private theorem k4DupExcSpec_bounds (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap) :
    0 ≤ k4DupExcSpec ap ∧ k4DupExcSpec ap ≤ i64MaxInt := by
  unfold k4DupExcSpec
  have hpm : 0 ≤ effPmax ap := by unfold effPmax; omega
  have ⟨hpm2, _⟩ := satMulInt_bounds hpm hpm
  have ⟨hpm3, _⟩ := satMulInt_bounds hpm2 hpm
  have hu := hap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ⟨he0, _⟩ := satAddInt_bounds (Int.le_refl 0) (k4RoleExc_bounds _ _ _ _ _ _ hpm hpm2 hpm3 (hu 1 1 0 (by omega) (by omega) (by omega)) (hu 1 1 0 (by omega) (by omega) (by omega)) (hu 1 1 0 (by omega) (by omega) (by omega))).1
  have ⟨he1, _⟩ := satAddInt_bounds he0 (k4RoleExc_bounds _ _ _ _ _ _ hpm hpm2 hpm3 (hu 0 1 0 (by omega) (by omega) (by omega)) (hu 0 1 0 (by omega) (by omega) (by omega)) (hu 1 1 1 (by omega) (by omega) (by omega))).1
  have ⟨he2, _⟩ := satAddInt_bounds he1 (k4RoleExc_bounds _ _ _ _ _ _ hpm hpm2 hpm3 (hu 0 0 0 (by omega) (by omega) (by omega)) (hu 0 1 1 (by omega) (by omega) (by omega)) (hu 0 1 1 (by omega) (by omega) (by omega))).1
  exact satAddInt_bounds he2 (k4RoleExc_bounds _ _ _ _ _ _ hpm hpm2 hpm3 (hu 0 0 1 (by omega) (by omega) (by omega)) (hu 0 0 1 (by omega) (by omega) (by omega)) (hu 0 0 1 (by omega) (by omega) (by omega))).1

private theorem k4DupExcSpec_mono (a b : Ambi_Edge_Profile) (ha : NonNegAmbiProfile a) (hle : AmbiProfileLe a b) :
    k4DupExcSpec a ≤ k4DupExcSpec b := by
  unfold k4DupExcSpec
  have hpmeq : effPmax a = effPmax b := by unfold effPmax; rw [hle.2.2.1]
  rw [← hpmeq]
  have hpm : 0 ≤ effPmax a := by unfold effPmax; omega
  have ⟨hpm2, _⟩ := satMulInt_bounds hpm hpm
  have ⟨hpm3, _⟩ := satMulInt_bounds hpm2 hpm
  have hu := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hule := hle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hm0 := k4RoleExc_mono _ _ _ _ _ _ _ _ _ hpm hpm2 hpm3
    (hu 1 1 0 (by omega) (by omega) (by omega)) (hu 1 1 0 (by omega) (by omega) (by omega)) (hu 1 1 0 (by omega) (by omega) (by omega))
    (hule 1 1 0 (by omega) (by omega) (by omega)) (hule 1 1 0 (by omega) (by omega) (by omega)) (hule 1 1 0 (by omega) (by omega) (by omega))
  have hm1 := k4RoleExc_mono _ _ _ _ _ _ _ _ _ hpm hpm2 hpm3
    (hu 0 1 0 (by omega) (by omega) (by omega)) (hu 0 1 0 (by omega) (by omega) (by omega)) (hu 1 1 1 (by omega) (by omega) (by omega))
    (hule 0 1 0 (by omega) (by omega) (by omega)) (hule 0 1 0 (by omega) (by omega) (by omega)) (hule 1 1 1 (by omega) (by omega) (by omega))
  have hm2 := k4RoleExc_mono _ _ _ _ _ _ _ _ _ hpm hpm2 hpm3
    (hu 0 0 0 (by omega) (by omega) (by omega)) (hu 0 1 1 (by omega) (by omega) (by omega)) (hu 0 1 1 (by omega) (by omega) (by omega))
    (hule 0 0 0 (by omega) (by omega) (by omega)) (hule 0 1 1 (by omega) (by omega) (by omega)) (hule 0 1 1 (by omega) (by omega) (by omega))
  have hm3 := k4RoleExc_mono _ _ _ _ _ _ _ _ _ hpm hpm2 hpm3
    (hu 0 0 1 (by omega) (by omega) (by omega)) (hu 0 0 1 (by omega) (by omega) (by omega)) (hu 0 0 1 (by omega) (by omega) (by omega))
    (hule 0 0 1 (by omega) (by omega) (by omega)) (hule 0 0 1 (by omega) (by omega) (by omega)) (hule 0 0 1 (by omega) (by omega) (by omega))
  exact satAddInt_mono (satAddInt_mono (satAddInt_mono (satAddInt_mono (Int.le_refl 0) hm0) hm1) hm2) hm3

private theorem sliceLoop_3_cont {α σ ρ : Type} {a0 a1 a2 : α} {s0 s1 s2 s3 : σ}
    {body : α → Int64 → σ → Result (LoopStep σ ρ)}
    (h0 : body a0 (0 : I64) s0 = .ok (.cont s1))
    (h1 : body a1 (1 : I64) s1 = .ok (.cont s2))
    (h2 : body a2 (2 : I64) s2 = .ok (.cont s3)) :
    sliceLoop (#v[a0, a1, a2] : Vector α 3).toArray s0 body = .ok (.done s3) := by
  have hle : ¬ (((3 : Nat) : Int) > i64MaxInt) := by unfold i64MaxInt; omega
  have hsz : (#[a0, a1, a2] : Array α).size = 3 := rfl
  have hlt0 : 0 < (#[a0, a1, a2] : Array α).size := by simp
  have hlt1 : 1 < (#[a0, a1, a2] : Array α).size := by simp
  have hlt2 : 2 < (#[a0, a1, a2] : Array α).size := by simp
  have hnlt3 : ¬ (3 < (#[a0, a1, a2] : Array α).size) := by simp
  change sliceLoop (#[a0, a1, a2] : Array α) s0 body = .ok (.done s3)
  unfold sliceLoop; rw [hsz]; simp only [hle, ↓reduceIte]
  unfold sliceLoopAux; simp only [hlt0, ↓reduceDIte]
  rw [show (#[a0, a1, a2] : Array α)[0]'hlt0 = a0 from rfl,
      show Int64.ofInt ((0 : Nat) : Int) = (0 : I64) by decide, h0, result_bind_ok]
  unfold sliceLoopAux; simp only [hlt1, ↓reduceDIte]
  rw [show (#[a0, a1, a2] : Array α)[1]'hlt1 = a1 from rfl,
      show Int64.ofInt ((1 : Nat) : Int) = (1 : I64) by decide, h1, result_bind_ok]
  unfold sliceLoopAux; simp only [hlt2, ↓reduceDIte]
  rw [show (#[a0, a1, a2] : Array α)[2]'hlt2 = a2 from rfl,
      show Int64.ofInt ((2 : Nat) : Int) = (2 : I64) by decide, h2, result_bind_ok]
  unfold sliceLoopAux; simp only [hnlt3, ↓reduceDIte]

private theorem k4_sort3_add_eq {β : Type} (pm pm2 pm3 acc x y z : I64) (k : I64 → Result β)
    (hpm : 0 ≤ pm.toInt) (hpm2 : 0 ≤ pm2.toInt) (hpm3 : 0 ≤ pm3.toInt)
    (hacc : 0 ≤ acc.toInt) (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) (hz : 0 ≤ z.toInt) :
    ((do
      let mut raw : Vector I64 3 := #v[x, y, z]
      if ((← fixedGetI64 raw (0 : I64)) < (← fixedGetI64 raw (1 : I64))) then do
        let __asgn_89 : I64 := (← fixedGetI64 raw (1 : I64))
        let __asgn_90 : I64 := (← fixedGetI64 raw (0 : I64))
        let __set_92 : Vector I64 3 := (← fixedSetI64 raw (0 : I64) __asgn_89)
        raw := __set_92
        let __set_94 : Vector I64 3 := (← fixedSetI64 raw (1 : I64) __asgn_90)
        raw := __set_94
      if ((← fixedGetI64 raw (1 : I64)) < (← fixedGetI64 raw (2 : I64))) then do
        let __asgn_95 : I64 := (← fixedGetI64 raw (2 : I64))
        let __asgn_96 : I64 := (← fixedGetI64 raw (1 : I64))
        let __set_98 : Vector I64 3 := (← fixedSetI64 raw (1 : I64) __asgn_95)
        raw := __set_98
        let __set_100 : Vector I64 3 := (← fixedSetI64 raw (2 : I64) __asgn_96)
        raw := __set_100
      if ((← fixedGetI64 raw (0 : I64)) < (← fixedGetI64 raw (1 : I64))) then do
        let __asgn_101 : I64 := (← fixedGetI64 raw (1 : I64))
        let __asgn_102 : I64 := (← fixedGetI64 raw (0 : I64))
        let __set_104 : Vector I64 3 := (← fixedSetI64 raw (0 : I64) __asgn_101)
        raw := __set_104
        let __set_106 : Vector I64 3 := (← fixedSetI64 raw (1 : I64) __asgn_102)
        raw := __set_106
      let __asgn_107 : I64 := (← uop_sat_add acc (← uop_sat_add (← uop_sat_mul pm (← fixedGetI64 raw (0 : I64)))
        (← uop_sat_add (← uop_sat_mul pm2 (← fixedGetI64 raw (1 : I64)))
                       (← uop_sat_mul pm3 (← fixedGetI64 raw (2 : I64))))))
      k __asgn_107) : Result β) =
    k (Int64.ofInt (satAddInt acc.toInt (k4RoleExc pm.toInt pm2.toInt pm3.toInt x.toInt y.toInt z.toInt))) := by
  have hg0 : ∀ a b c : I64, fixedGetI64 (#v[a, b, c] : Vector I64 3) (0 : I64) = .ok a := fun a b c => by
    unfold fixedGetI64; simp [show (0 : I64).toInt = 0 by decide]
  have hg1 : ∀ a b c : I64, fixedGetI64 (#v[a, b, c] : Vector I64 3) (1 : I64) = .ok b := fun a b c => by
    unfold fixedGetI64; simp [show (1 : I64).toInt = 1 by decide]
  have hg2 : ∀ a b c : I64, fixedGetI64 (#v[a, b, c] : Vector I64 3) (2 : I64) = .ok c := fun a b c => by
    unfold fixedGetI64; simp [show (2 : I64).toInt = 2 by decide]
  have hs0 : ∀ a b c v : I64, fixedSetI64 (#v[a, b, c] : Vector I64 3) (0 : I64) v = .ok #v[v, b, c] := fun a b c v => by
    unfold fixedSetI64; simp [show (0 : I64).toInt = 0 by decide]
  have hs1 : ∀ a b c v : I64, fixedSetI64 (#v[a, b, c] : Vector I64 3) (1 : I64) v = .ok #v[a, v, c] := fun a b c v => by
    unfold fixedSetI64; simp [show (1 : I64).toInt = 1 by decide]
  have hs2 : ∀ a b c v : I64, fixedSetI64 (#v[a, b, c] : Vector I64 3) (2 : I64) v = .ok #v[a, b, v] := fun a b c v => by
    unfold fixedSetI64; simp [show (2 : I64).toInt = 2 by decide]
  have hsum : ∀ r0 r1 r2 : I64, 0 ≤ r0.toInt → 0 ≤ r1.toInt → 0 ≤ r2.toInt →
      (do
        let m0 ← uop_sat_mul pm r0
        let m1 ← uop_sat_mul pm2 r1
        let m2 ← uop_sat_mul pm3 r2
        let s12 ← uop_sat_add m1 m2
        let s012 ← uop_sat_add m0 s12
        let res ← uop_sat_add acc s012
        k res) =
      k (Int64.ofInt (satAddInt acc.toInt
        (satAddInt (satMulInt pm.toInt r0.toInt)
          (satAddInt (satMulInt pm2.toInt r1.toInt) (satMulInt pm3.toInt r2.toInt))))) := by
    intro r0 r1 r2 h0 h1 h2
    have ⟨hm0, hm0_le⟩ := satMulInt_bounds hpm h0
    have ⟨hm1, hm1_le⟩ := satMulInt_bounds hpm2 h1
    have ⟨hm2, hm2_le⟩ := satMulInt_bounds hpm3 h2
    have hm0_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hm0_le
    have hm1_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hm1_le
    have hm2_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hm2_le
    have ⟨hs12, hs12_le⟩ := satAddInt_bounds hm1 hm2
    have hs12_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hs12_le
    have ⟨hs012, hs012_le⟩ := satAddInt_bounds hm0 hs12
    have hs012_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hs012_le
    rw [uop_sat_mul_nonneg pm r0 hpm h0, uop_sat_mul_nonneg pm2 r1 hpm2 h1, uop_sat_mul_nonneg pm3 r2 hpm3 h2]
    simp only [result_bind_ok]
    rw [uop_sat_add_nonneg _ _ (by rw [hm1_to]; exact hm1) (by rw [hm2_to]; exact hm2), hm1_to, hm2_to]
    simp only [result_bind_ok]
    rw [uop_sat_add_nonneg _ _ (by rw [hm0_to]; exact hm0) (by rw [hs12_to]; exact hs12), hm0_to, hs12_to]
    simp only [result_bind_ok]
    rw [uop_sat_add_nonneg acc _ hacc (by rw [hs012_to]; exact hs012), hs012_to]
    simp only [result_bind_ok]
  have hstep_eval : ∀ r0 r1 r2 : I64, 0 ≤ r0.toInt → 0 ≤ r1.toInt → 0 ≤ r2.toInt →
      (do
        let a0 ← fixedGetI64 (#v[r0, r1, r2] : Vector I64 3) (0 : I64)
        let m0 ← uop_sat_mul pm a0
        let a1 ← fixedGetI64 (#v[r0, r1, r2] : Vector I64 3) (1 : I64)
        let m1 ← uop_sat_mul pm2 a1
        let a2 ← fixedGetI64 (#v[r0, r1, r2] : Vector I64 3) (2 : I64)
        let m2 ← uop_sat_mul pm3 a2
        let s12 ← uop_sat_add m1 m2
        let s012 ← uop_sat_add m0 s12
        let res ← uop_sat_add acc s012
        k res) =
      k (Int64.ofInt (satAddInt acc.toInt
        (satAddInt (satMulInt pm.toInt r0.toInt)
          (satAddInt (satMulInt pm2.toInt r1.toInt) (satMulInt pm3.toInt r2.toInt))))) := by
    intro r0 r1 r2 h0 h1 h2
    simp only [hg0, hg1, hg2, result_bind_ok]
    exact hsum r0 r1 r2 h0 h1 h2
  unfold k4RoleExc sort3Desc
  simp only [hg0, hg1, hg2, result_bind_ok]
  by_cases hxy : x < y
  · have hxy_i : x.toInt < y.toInt := Int64.lt_iff_toInt_lt.mp hxy
    simp only [hxy, hxy_i, ↓reduceIte, hs0, hs1, hg0, hg1, hg2, result_bind_ok]
    by_cases hxz : x < z
    · have hxz_i : x.toInt < z.toInt := Int64.lt_iff_toInt_lt.mp hxz
      simp only [hxz, hxz_i, ↓reduceIte, hs1, hs2, hg0, hg1, hg2, result_bind_ok]
      by_cases hyz : y < z
      · have hyz_i : y.toInt < z.toInt := Int64.lt_iff_toInt_lt.mp hyz
        simp only [hyz, hyz_i, ↓reduceIte, hs0, hs1, result_bind_ok]
        exact hstep_eval z y x hz hy hx
      · have hyz_i : ¬ (y.toInt < z.toInt) := fun h => hyz (Int64.lt_iff_toInt_lt.mpr h)
        simp only [hyz, hyz_i, ↓reduceIte, result_bind_ok]
        exact hstep_eval y z x hy hz hx
    · have hxz_i : ¬ (x.toInt < z.toInt) := fun h => hxz (Int64.lt_iff_toInt_lt.mpr h)
      have hyx : ¬ (y < x) := fun h => by have := Int64.lt_iff_toInt_lt.mp h; omega
      have hyx_i : ¬ (y.toInt < x.toInt) := by omega
      simp only [hxz, hxz_i, hyx, hyx_i, ↓reduceIte, result_bind_ok]
      exact hstep_eval y x z hy hx hz
  · have hxy_i : ¬ (x.toInt < y.toInt) := fun h => hxy (Int64.lt_iff_toInt_lt.mpr h)
    simp only [hxy, hxy_i, ↓reduceIte, hg0, hg1, hg2, result_bind_ok]
    by_cases hyz : y < z
    · have hyz_i : y.toInt < z.toInt := Int64.lt_iff_toInt_lt.mp hyz
      simp only [hyz, hyz_i, ↓reduceIte, hs1, hs2, hg0, hg1, hg2, result_bind_ok]
      by_cases hxz : x < z
      · have hxz_i : x.toInt < z.toInt := Int64.lt_iff_toInt_lt.mp hxz
        simp only [hxz, hxz_i, ↓reduceIte, hs0, hs1, result_bind_ok]
        exact hstep_eval z x y hz hx hy
      · have hxz_i : ¬ (x.toInt < z.toInt) := fun h => hxz (Int64.lt_iff_toInt_lt.mpr h)
        simp only [hxz, hxz_i, ↓reduceIte, result_bind_ok]
        exact hstep_eval x z y hx hz hy
    · have hyz_i : ¬ (y.toInt < z.toInt) := fun h => hyz (Int64.lt_iff_toInt_lt.mpr h)
      simp only [hyz, hyz_i, hxy, hxy_i, ↓reduceIte, result_bind_ok]
      exact hstep_eval x y z hx hy hz

private theorem k4_peel_step_eq (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (cap pm pm2 pm3 sum : I64) (seen : Vector OdinBool 4)
    (hpm : 0 ≤ pm.toInt) (hpm2 : 0 ≤ pm2.toInt) (hpm3 : 0 ≤ pm3.toInt)
    (a_i : I64) (p0 q0 t0 p1 q1 t1 p2 q2 t2 : Nat)
    (hp0 : p0 < 2) (hq0 : q0 < 2) (ht0 : t0 < 2)
    (hp1 : p1 < 2) (hq1 : q1 < 2) (ht1 : t1 < 2)
    (hp2 : p2 < 2) (hq2 : q2 < 2) (ht2 : t2 < 2)
    (ha_case : (a_i = 0 ∧ p0 = 1 ∧ q0 = 1 ∧ t0 = 0 ∧ p1 = 1 ∧ q1 = 1 ∧ t1 = 0 ∧ p2 = 1 ∧ q2 = 1 ∧ t2 = 0) ∨
               (a_i = 1 ∧ p0 = 0 ∧ q0 = 1 ∧ t0 = 0 ∧ p1 = 0 ∧ q1 = 1 ∧ t1 = 0 ∧ p2 = 1 ∧ q2 = 1 ∧ t2 = 1) ∨
               (a_i = 2 ∧ p0 = 0 ∧ q0 = 0 ∧ t0 = 0 ∧ p1 = 0 ∧ q1 = 1 ∧ t1 = 1 ∧ p2 = 0 ∧ q2 = 1 ∧ t2 = 1) ∨
               (a_i = 3 ∧ p0 = 0 ∧ q0 = 0 ∧ t0 = 1 ∧ p1 = 0 ∧ q1 = 0 ∧ t1 = 1 ∧ p2 = 0 ∧ q2 = 0 ∧ t2 = 1))
    (acc : I64) (hacc : 0 ≤ acc.toInt) :
    (fun (a : I64) (__bst_63 : Option Ambi_Edge_Profile × I64 × I64 × I64 × I64 × I64 × Vector OdinBool 4 × I64) => (do
      let (__bst_63_ap, __bst_63_cap, __bst_63_dup_exc, __bst_63_pm, __bst_63_pm2, __bst_63_pm3, __bst_63_seen, __bst_63_sum) := __bst_63
      let mut ap : Option Ambi_Edge_Profile := __bst_63_ap
      let mut cap : I64 := __bst_63_cap
      let mut dup_exc : I64 := __bst_63_dup_exc
      let mut pm : I64 := __bst_63_pm
      let mut pm2 : I64 := __bst_63_pm2
      let mut pm3 : I64 := __bst_63_pm3
      let mut seen : Vector OdinBool 4 := __bst_63_seen
      let mut sum : I64 := __bst_63_sum
      let mut others : Vector I64 3 := Vector.replicate 3 (0 : I64)
      let mut oi : I64 := (0 : I64)
      match ← rangeLoop (0 : I64) (4 : I64) (ap, cap, dup_exc, oi, others, pm, pm2, pm3, seen, sum)
        (fun (v : I64) (__bst_66 : Option Ambi_Edge_Profile × I64 × I64 × I64 × Vector I64 3 × I64 × I64 × I64 × Vector OdinBool 4 × I64) => do
          let (__bst_66_ap, __bst_66_cap, __bst_66_dup_exc, __bst_66_oi, __bst_66_others, __bst_66_pm, __bst_66_pm2, __bst_66_pm3, __bst_66_seen, __bst_66_sum) := __bst_66
          let mut ap : Option Ambi_Edge_Profile := __bst_66_ap
          let mut cap : I64 := __bst_66_cap
          let mut dup_exc : I64 := __bst_66_dup_exc
          let mut oi : I64 := __bst_66_oi
          let mut others : Vector I64 3 := __bst_66_others
          let mut pm : I64 := __bst_66_pm
          let mut pm2 : I64 := __bst_66_pm2
          let mut pm3 : I64 := __bst_66_pm3
          let mut seen : Vector OdinBool 4 := __bst_66_seen
          let mut sum : I64 := __bst_66_sum
          if (v != a) then do
            let __set_69 : Vector I64 3 := (← fixedSetI64 others oi v)
            others := __set_69
            oi := oi + (1 : I64)
          return LoopStep.cont (ap, cap, dup_exc, oi, others, pm, pm2, pm3, seen, sum)) with
      | .ret __lret_72 => return LoopStep.ret __lret_72
      | .done __ldone_73 => do
        let (__ldone_73_ap, __ldone_73_cap, __ldone_73_dup_exc, __ldone_73_oi, __ldone_73_others, __ldone_73_pm, __ldone_73_pm2, __ldone_73_pm3, __ldone_73_seen, __ldone_73_sum) := __ldone_73
        ap := __ldone_73_ap; cap := __ldone_73_cap; dup_exc := __ldone_73_dup_exc; oi := __ldone_73_oi
        others := __ldone_73_others; pm := __ldone_73_pm; pm2 := __ldone_73_pm2; pm3 := __ldone_73_pm3
        seen := __ldone_73_seen; sum := __ldone_73_sum
      let mut triples : Vector (Vector I64 3) 3 :=
        #v[#v[(← fixedGetI64 others (0 : I64)), (← fixedGetI64 others (1 : I64)), (← fixedGetI64 others (2 : I64))],
           #v[(← fixedGetI64 others (0 : I64)), (← fixedGetI64 others (2 : I64)), (← fixedGetI64 others (1 : I64))],
           #v[(← fixedGetI64 others (1 : I64)), (← fixedGetI64 others (2 : I64)), (← fixedGetI64 others (0 : I64))]]
      let mut raw : Vector I64 3 := Vector.replicate 3 (0 : I64)
      match ← sliceLoop triples.toArray (ap, cap, dup_exc, oi, others, pm, pm2, pm3, raw, seen, sum, triples)
        (fun (tr : Vector I64 3) (k : I64) (__bst_77 : Option Ambi_Edge_Profile × I64 × I64 × I64 × Vector I64 3 × I64 × I64 × I64 × Vector I64 3 × Vector OdinBool 4 × I64 × Vector (Vector I64 3) 3) => do
          let (__bst_77_ap, __bst_77_cap, __bst_77_dup_exc, __bst_77_oi, __bst_77_others, __bst_77_pm, __bst_77_pm2, __bst_77_pm3, __bst_77_raw, __bst_77_seen, __bst_77_sum, __bst_77_triples) := __bst_77
          let mut ap : Option Ambi_Edge_Profile := __bst_77_ap
          let mut cap : I64 := __bst_77_cap
          let mut dup_exc : I64 := __bst_77_dup_exc
          let mut oi : I64 := __bst_77_oi
          let mut others : Vector I64 3 := __bst_77_others
          let mut pm : I64 := __bst_77_pm
          let mut pm2 : I64 := __bst_77_pm2
          let mut pm3 : I64 := __bst_77_pm3
          let mut raw : Vector I64 3 := __bst_77_raw
          let mut seen : Vector OdinBool 4 := __bst_77_seen
          let mut sum : I64 := __bst_77_sum
          let mut triples : Vector (Vector I64 3) 3 := __bst_77_triples
          let x : I64 := (← fixedGetI64 tr (0 : I64))
          let y : I64 := (← fixedGetI64 tr (1 : I64))
          let z : I64 := (← fixedGetI64 tr (2 : I64))
          let p : I64 := (if x < a then (0 : I64) else (1 : I64))
          let q : I64 := (if y < a then (0 : I64) else (1 : I64))
          let t : I64 := (if a < z then (0 : I64) else (1 : I64))
          let __asgn_84 : I64 := (← fixedGetI64 (← fixedGetI64 (← fixedGetI64 (← derefMut ap).dup_u p) q) t)
          let __set_86 : Vector I64 3 := (← fixedSetI64 raw k __asgn_84)
          raw := __set_86
          return LoopStep.cont (ap, cap, dup_exc, oi, others, pm, pm2, pm3, raw, seen, sum, triples)) with
      | .ret __lret_87 => return LoopStep.ret __lret_87
      | .done __ldone_88 => do
        let (__ldone_88_ap, __ldone_88_cap, __ldone_88_dup_exc, __ldone_88_oi, __ldone_88_others, __ldone_88_pm, __ldone_88_pm2, __ldone_88_pm3, __ldone_88_raw, __ldone_88_seen, __ldone_88_sum, __ldone_88_triples) := __ldone_88
        ap := __ldone_88_ap; cap := __ldone_88_cap; dup_exc := __ldone_88_dup_exc; oi := __ldone_88_oi
        others := __ldone_88_others; pm := __ldone_88_pm; pm2 := __ldone_88_pm2; pm3 := __ldone_88_pm3
        raw := __ldone_88_raw; seen := __ldone_88_seen; sum := __ldone_88_sum; triples := __ldone_88_triples
      if ((← fixedGetI64 raw (0 : I64)) < (← fixedGetI64 raw (1 : I64))) then do
        let __asgn_89 : I64 := (← fixedGetI64 raw (1 : I64))
        let __asgn_90 : I64 := (← fixedGetI64 raw (0 : I64))
        let __set_92 : Vector I64 3 := (← fixedSetI64 raw (0 : I64) __asgn_89)
        raw := __set_92
        let __set_94 : Vector I64 3 := (← fixedSetI64 raw (1 : I64) __asgn_90)
        raw := __set_94
      if ((← fixedGetI64 raw (1 : I64)) < (← fixedGetI64 raw (2 : I64))) then do
        let __asgn_95 : I64 := (← fixedGetI64 raw (2 : I64))
        let __asgn_96 : I64 := (← fixedGetI64 raw (1 : I64))
        let __set_98 : Vector I64 3 := (← fixedSetI64 raw (1 : I64) __asgn_95)
        raw := __set_98
        let __set_100 : Vector I64 3 := (← fixedSetI64 raw (2 : I64) __asgn_96)
        raw := __set_100
      if ((← fixedGetI64 raw (0 : I64)) < (← fixedGetI64 raw (1 : I64))) then do
        let __asgn_101 : I64 := (← fixedGetI64 raw (1 : I64))
        let __asgn_102 : I64 := (← fixedGetI64 raw (0 : I64))
        let __set_104 : Vector I64 3 := (← fixedSetI64 raw (0 : I64) __asgn_101)
        raw := __set_104
        let __set_106 : Vector I64 3 := (← fixedSetI64 raw (1 : I64) __asgn_102)
        raw := __set_106
      let __asgn_107 : I64 := (← uop_sat_add dup_exc (← uop_sat_add (← uop_sat_mul pm (← fixedGetI64 raw (0 : I64))) (← uop_sat_add (← uop_sat_mul pm2 (← fixedGetI64 raw (1 : I64))) (← uop_sat_mul pm3 (← fixedGetI64 raw (2 : I64))))))
      dup_exc := __asgn_107
      return LoopStep.cont (ap, cap, dup_exc, pm, pm2, pm3, seen, sum)
      : Result (LoopStep (Option Ambi_Edge_Profile × I64 × I64 × I64 × I64 × I64 × Vector OdinBool 4 × I64) (I64 × Option Ambi_Edge_Profile))))
      a_i (some ap, cap, acc, pm, pm2, pm3, seen, sum) =
    .ok (.cont (some ap, cap, Int64.ofInt (satAddInt acc.toInt
      (k4RoleExc pm.toInt pm2.toInt pm3.toInt
        (((ap.dup_u[p0]'hp0)[q0]'hq0)[t0]'ht0).toInt
        (((ap.dup_u[p1]'hp1)[q1]'hq1)[t1]'ht1).toInt
        (((ap.dup_u[p2]'hp2)[q2]'hq2)[t2]'ht2).toInt)), pm, pm2, pm3, seen, sum)) := by
  have hu := hap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hg0 : ∀ a b c : I64, fixedGetI64 (#v[a, b, c] : Vector I64 3) (0 : I64) = .ok a := fun a b c => by
    unfold fixedGetI64; simp [show (0 : I64).toInt = 0 by decide]
  have hg1 : ∀ a b c : I64, fixedGetI64 (#v[a, b, c] : Vector I64 3) (1 : I64) = .ok b := fun a b c => by
    unfold fixedGetI64; simp [show (1 : I64).toInt = 1 by decide]
  have hg2 : ∀ a b c : I64, fixedGetI64 (#v[a, b, c] : Vector I64 3) (2 : I64) = .ok c := fun a b c => by
    unfold fixedGetI64; simp [show (2 : I64).toInt = 2 by decide]
  have hs0 : ∀ a b c v : I64, fixedSetI64 (#v[a, b, c] : Vector I64 3) (0 : I64) v = .ok #v[v, b, c] := fun a b c v => by
    unfold fixedSetI64; simp [show (0 : I64).toInt = 0 by decide]
  have hs1 : ∀ a b c v : I64, fixedSetI64 (#v[a, b, c] : Vector I64 3) (1 : I64) v = .ok #v[a, v, c] := fun a b c v => by
    unfold fixedSetI64; simp [show (1 : I64).toInt = 1 by decide]
  have hs2 : ∀ a b c v : I64, fixedSetI64 (#v[a, b, c] : Vector I64 3) (2 : I64) v = .ok #v[a, b, v] := fun a b c v => by
    unfold fixedSetI64; simp [show (2 : I64).toInt = 2 by decide]
  have hrep0 : (Vector.replicate 3 (0 : I64)) = #v[(0 : I64), (0 : I64), (0 : I64)] := rfl
  have hfinish : ∀ (r0 r1 r2 : I64), 0 ≤ r0.toInt → 0 ≤ r1.toInt → 0 ≤ r2.toInt →
      ((do
        let mut raw : Vector I64 3 := #v[r0, r1, r2]
        if ((← fixedGetI64 raw (0 : I64)) < (← fixedGetI64 raw (1 : I64))) then do
          let __asgn_89 : I64 := (← fixedGetI64 raw (1 : I64))
          let __asgn_90 : I64 := (← fixedGetI64 raw (0 : I64))
          let __set_92 : Vector I64 3 := (← fixedSetI64 raw (0 : I64) __asgn_89)
          raw := __set_92
          let __set_94 : Vector I64 3 := (← fixedSetI64 raw (1 : I64) __asgn_90)
          raw := __set_94
        if ((← fixedGetI64 raw (1 : I64)) < (← fixedGetI64 raw (2 : I64))) then do
          let __asgn_95 : I64 := (← fixedGetI64 raw (2 : I64))
          let __asgn_96 : I64 := (← fixedGetI64 raw (1 : I64))
          let __set_98 : Vector I64 3 := (← fixedSetI64 raw (1 : I64) __asgn_95)
          raw := __set_98
          let __set_100 : Vector I64 3 := (← fixedSetI64 raw (2 : I64) __asgn_96)
          raw := __set_100
        if ((← fixedGetI64 raw (0 : I64)) < (← fixedGetI64 raw (1 : I64))) then do
          let __asgn_101 : I64 := (← fixedGetI64 raw (1 : I64))
          let __asgn_102 : I64 := (← fixedGetI64 raw (0 : I64))
          let __set_104 : Vector I64 3 := (← fixedSetI64 raw (0 : I64) __asgn_101)
          raw := __set_104
          let __set_106 : Vector I64 3 := (← fixedSetI64 raw (1 : I64) __asgn_102)
          raw := __set_106
        let __asgn_107 : I64 := (← uop_sat_add acc (← uop_sat_add (← uop_sat_mul pm (← fixedGetI64 raw (0 : I64))) (← uop_sat_add (← uop_sat_mul pm2 (← fixedGetI64 raw (1 : I64))) (← uop_sat_mul pm3 (← fixedGetI64 raw (2 : I64))))))
        return LoopStep.cont (some ap, cap, __asgn_107, pm, pm2, pm3, seen, sum)) :
        Result (LoopStep (Option Ambi_Edge_Profile × I64 × I64 × I64 × I64 × I64 × Vector OdinBool 4 × I64) (I64 × Option Ambi_Edge_Profile))) =
      .ok (.cont (some ap, cap, Int64.ofInt (satAddInt acc.toInt (k4RoleExc pm.toInt pm2.toInt pm3.toInt r0.toInt r1.toInt r2.toInt)), pm, pm2, pm3, seen, sum)) := by
    intro r0 r1 r2 h0 h1 h2
    exact k4_sort3_add_eq pm pm2 pm3 acc r0 r1 r2
      (fun x => pure (LoopStep.cont (some ap, cap, x, pm, pm2, pm3, seen, sum)))
      hpm hpm2 hpm3 hacc h0 h1 h2
  have hgu000 : fixedGetI64 (ap.dup_u[0]'(by omega)) (0 : I64) = .ok ((ap.dup_u[0]'(by omega))[0]'(by omega)) := fixedGetI64_ofInt_ok _ 0 (by omega) (by unfold i64MaxInt; omega)
  have hgu010 : fixedGetI64 (ap.dup_u[0]'(by omega)) (1 : I64) = .ok ((ap.dup_u[0]'(by omega))[1]'(by omega)) := fixedGetI64_ofInt_ok _ 1 (by omega) (by unfold i64MaxInt; omega)
  have hgu110 : fixedGetI64 (ap.dup_u[1]'(by omega)) (1 : I64) = .ok ((ap.dup_u[1]'(by omega))[1]'(by omega)) := fixedGetI64_ofInt_ok _ 1 (by omega) (by unfold i64MaxInt; omega)
  have hgu_top0 : fixedGetI64 ap.dup_u (0 : I64) = .ok (ap.dup_u[0]'(by omega)) := fixedGetI64_ofInt_ok _ 0 (by omega) (by unfold i64MaxInt; omega)
  have hgu_top1 : fixedGetI64 ap.dup_u (1 : I64) = .ok (ap.dup_u[1]'(by omega)) := fixedGetI64_ofInt_ok _ 1 (by omega) (by unfold i64MaxInt; omega)
  have hgu_000 : fixedGetI64 ((ap.dup_u[0]'(by omega))[0]'(by omega)) (0 : I64) = .ok (((ap.dup_u[0]'(by omega))[0]'(by omega))[0]'(by omega)) := fixedGetI64_ofInt_ok _ 0 (by omega) (by unfold i64MaxInt; omega)
  have hgu_001 : fixedGetI64 ((ap.dup_u[0]'(by omega))[0]'(by omega)) (1 : I64) = .ok (((ap.dup_u[0]'(by omega))[0]'(by omega))[1]'(by omega)) := fixedGetI64_ofInt_ok _ 1 (by omega) (by unfold i64MaxInt; omega)
  have hgu_010 : fixedGetI64 ((ap.dup_u[0]'(by omega))[1]'(by omega)) (0 : I64) = .ok (((ap.dup_u[0]'(by omega))[1]'(by omega))[0]'(by omega)) := fixedGetI64_ofInt_ok _ 0 (by omega) (by unfold i64MaxInt; omega)
  have hgu_011 : fixedGetI64 ((ap.dup_u[0]'(by omega))[1]'(by omega)) (1 : I64) = .ok (((ap.dup_u[0]'(by omega))[1]'(by omega))[1]'(by omega)) := fixedGetI64_ofInt_ok _ 1 (by omega) (by unfold i64MaxInt; omega)
  have hgu_110 : fixedGetI64 ((ap.dup_u[1]'(by omega))[1]'(by omega)) (0 : I64) = .ok (((ap.dup_u[1]'(by omega))[1]'(by omega))[0]'(by omega)) := fixedGetI64_ofInt_ok _ 0 (by omega) (by unfold i64MaxInt; omega)
  have hgu_111 : fixedGetI64 ((ap.dup_u[1]'(by omega))[1]'(by omega)) (1 : I64) = .ok (((ap.dup_u[1]'(by omega))[1]'(by omega))[1]'(by omega)) := fixedGetI64_ofInt_ok _ 1 (by omega) (by unfold i64MaxInt; omega)
  have hne_00 : ((0 : I64) != (0 : I64)) = false := by decide
  have hne_11 : ((1 : I64) != (1 : I64)) = false := by decide
  have hne_22 : ((2 : I64) != (2 : I64)) = false := by decide
  have hne_33 : ((3 : I64) != (3 : I64)) = false := by decide
  have hne_01 : ((0 : I64) != (1 : I64)) = true := by decide
  have hne_02 : ((0 : I64) != (2 : I64)) = true := by decide
  have hne_03 : ((0 : I64) != (3 : I64)) = true := by decide
  have hne_10 : ((1 : I64) != (0 : I64)) = true := by decide
  have hne_12 : ((1 : I64) != (2 : I64)) = true := by decide
  have hne_13 : ((1 : I64) != (3 : I64)) = true := by decide
  have hne_20 : ((2 : I64) != (0 : I64)) = true := by decide
  have hne_21 : ((2 : I64) != (1 : I64)) = true := by decide
  have hne_23 : ((2 : I64) != (3 : I64)) = true := by decide
  have hne_30 : ((3 : I64) != (0 : I64)) = true := by decide
  have hne_31 : ((3 : I64) != (1 : I64)) = true := by decide
  have hne_32 : ((3 : I64) != (2 : I64)) = true := by decide
  have hadd01 : (0 : I64) + (1 : I64) = (1 : I64) := by decide
  have hadd11 : (1 : I64) + (1 : I64) = (2 : I64) := by decide
  have hadd21 : (2 : I64) + (1 : I64) = (3 : I64) := by decide
  have hlt01 : ((0 : I64) < (1 : I64)) := by decide
  have hlt02 : ((0 : I64) < (2 : I64)) := by decide
  have hlt03 : ((0 : I64) < (3 : I64)) := by decide
  have hlt12 : ((1 : I64) < (2 : I64)) := by decide
  have hlt13 : ((1 : I64) < (3 : I64)) := by decide
  have hlt23 : ((2 : I64) < (3 : I64)) := by decide
  have hnlt10 : ¬ ((1 : I64) < (0 : I64)) := by decide
  have hnlt20 : ¬ ((2 : I64) < (0 : I64)) := by decide
  have hnlt30 : ¬ ((3 : I64) < (0 : I64)) := by decide
  have hnlt21 : ¬ ((2 : I64) < (1 : I64)) := by decide
  have hnlt31 : ¬ ((3 : I64) < (1 : I64)) := by decide
  have hnlt32 : ¬ ((3 : I64) < (2 : I64)) := by decide
  rcases ha_case with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [hrep0, rangeLoop_0_4_cont
      (by dsimp only; simp only [hne_00, Bool.false_eq_true, ↓reduceIte, result_pure]; rfl)
      (by dsimp only; simp only [hne_10, ↓reduceIte, hs0, hadd01, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hne_20, ↓reduceIte, hs1, hadd11, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hne_30, ↓reduceIte, hs2, hadd21, result_bind_ok, result_pure]; rfl)]
    simp only [hg0, hg1, hg2, result_bind_ok]
    rw [sliceLoop_3_cont
      (by dsimp only; simp only [hg0, hg1, hg2, hnlt10, hnlt20, hlt03, ↓reduceIte, derefMut, hgu_top1, hgu110, hgu_110, hs0, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hg0, hg1, hg2, hnlt10, hnlt30, hlt02, ↓reduceIte, derefMut, hgu_top1, hgu110, hgu_110, hs1, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hg0, hg1, hg2, hnlt20, hnlt30, hlt01, ↓reduceIte, derefMut, hgu_top1, hgu110, hgu_110, hs2, result_bind_ok, result_pure]; rfl)]
    simp only [result_bind_ok]
    exact hfinish _ _ _ (hu 1 1 0 (by omega) (by omega) (by omega)) (hu 1 1 0 (by omega) (by omega) (by omega)) (hu 1 1 0 (by omega) (by omega) (by omega))
  · dsimp only
    rw [hrep0, rangeLoop_0_4_cont
      (by dsimp only; simp only [hne_01, ↓reduceIte, hs0, hadd01, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hne_11, Bool.false_eq_true, ↓reduceIte, result_pure]; rfl)
      (by dsimp only; simp only [hne_21, ↓reduceIte, hs1, hadd11, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hne_31, ↓reduceIte, hs2, hadd21, result_bind_ok, result_pure]; rfl)]
    simp only [hg0, hg1, hg2, result_bind_ok]
    rw [sliceLoop_3_cont
      (by dsimp only; simp only [hg0, hg1, hg2, hlt01, hnlt21, hlt13, ↓reduceIte, derefMut, hgu_top0, hgu010, hgu_010, hs0, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hg0, hg1, hg2, hlt01, hnlt31, hlt12, ↓reduceIte, derefMut, hgu_top0, hgu010, hgu_010, hs1, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hg0, hg1, hg2, hnlt21, hnlt31, hnlt10, ↓reduceIte, derefMut, hgu_top1, hgu110, hgu_111, hs2, result_bind_ok, result_pure]; rfl)]
    simp only [result_bind_ok]
    exact hfinish _ _ _ (hu 0 1 0 (by omega) (by omega) (by omega)) (hu 0 1 0 (by omega) (by omega) (by omega)) (hu 1 1 1 (by omega) (by omega) (by omega))
  · dsimp only
    rw [hrep0, rangeLoop_0_4_cont
      (by dsimp only; simp only [hne_02, ↓reduceIte, hs0, hadd01, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hne_12, ↓reduceIte, hs1, hadd11, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hne_22, Bool.false_eq_true, ↓reduceIte, result_pure]; rfl)
      (by dsimp only; simp only [hne_32, ↓reduceIte, hs2, hadd21, result_bind_ok, result_pure]; rfl)]
    simp only [hg0, hg1, hg2, result_bind_ok]
    rw [sliceLoop_3_cont
      (by dsimp only; simp only [hg0, hg1, hg2, hlt02, hlt12, hlt23, ↓reduceIte, derefMut, hgu_top0, hgu000, hgu_000, hs0, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hg0, hg1, hg2, hlt02, hnlt32, hnlt21, ↓reduceIte, derefMut, hgu_top0, hgu010, hgu_011, hs1, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hg0, hg1, hg2, hlt12, hnlt32, hnlt20, ↓reduceIte, derefMut, hgu_top0, hgu010, hgu_011, hs2, result_bind_ok, result_pure]; rfl)]
    simp only [result_bind_ok]
    exact hfinish _ _ _ (hu 0 0 0 (by omega) (by omega) (by omega)) (hu 0 1 1 (by omega) (by omega) (by omega)) (hu 0 1 1 (by omega) (by omega) (by omega))
  · dsimp only
    rw [hrep0, rangeLoop_0_4_cont
      (by dsimp only; simp only [hne_03, ↓reduceIte, hs0, hadd01, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hne_13, ↓reduceIte, hs1, hadd11, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hne_23, ↓reduceIte, hs2, hadd21, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hne_33, Bool.false_eq_true, ↓reduceIte, result_pure]; rfl)]
    simp only [hg0, hg1, hg2, result_bind_ok]
    rw [sliceLoop_3_cont
      (by dsimp only; simp only [hg0, hg1, hg2, hlt03, hlt13, hnlt32, ↓reduceIte, derefMut, hgu_top0, hgu000, hgu_001, hs0, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hg0, hg1, hg2, hlt03, hlt23, hnlt31, ↓reduceIte, derefMut, hgu_top0, hgu000, hgu_001, hs1, result_bind_ok, result_pure]; rfl)
      (by dsimp only; simp only [hg0, hg1, hg2, hlt13, hlt23, hnlt30, ↓reduceIte, derefMut, hgu_top0, hgu000, hgu_001, hs2, result_bind_ok, result_pure]; rfl)]
    simp only [result_bind_ok]
    exact hfinish _ _ _ (hu 0 0 1 (by omega) (by omega) (by omega)) (hu 0 0 1 (by omega) (by omega) (by omega)) (hu 0 0 1 (by omega) (by omega) (by omega))

private theorem k4_peel_loop_exact (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (cap sum : I64) (seen : Vector OdinBool 4) :
    let pm := Int64.ofInt (effPmax ap)
    let pm2 := Int64.ofInt (satMulInt (effPmax ap) (effPmax ap))
    let pm3 := Int64.ofInt (satMulInt (satMulInt (effPmax ap) (effPmax ap)) (effPmax ap))
    rangeLoop ((0 : I64)) ((4 : I64)) (some ap, cap, (0 : I64), pm, pm2, pm3, seen, sum)
      (fun (a : I64) (__bst_63 : ((Option Ambi_Edge_Profile) × I64 × I64 × I64 × I64 × I64 × (Vector OdinBool 4) × I64)) => (do
        let (__bst_63_ap, __bst_63_cap, __bst_63_dup_exc, __bst_63_pm, __bst_63_pm2, __bst_63_pm3, __bst_63_seen, __bst_63_sum) := __bst_63
        let mut ap : (Option Ambi_Edge_Profile) := __bst_63_ap
        let mut cap : I64 := __bst_63_cap
        let mut dup_exc : I64 := __bst_63_dup_exc
        let mut pm : I64 := __bst_63_pm
        let mut pm2 : I64 := __bst_63_pm2
        let mut pm3 : I64 := __bst_63_pm3
        let mut seen : (Vector OdinBool 4) := __bst_63_seen
        let mut sum : I64 := __bst_63_sum
        let mut others : (Vector I64 3) := (Vector.replicate 3 (0 : I64))
        let __init_64 : I64 := (0 : I64)
        let mut oi : I64 := __init_64
        match ← rangeLoop ((0 : I64)) ((4 : I64)) (ap, cap, dup_exc, oi, others, pm, pm2, pm3, seen, sum)
          (fun (v : I64) (__bst_66 : ((Option Ambi_Edge_Profile) × I64 × I64 × I64 × (Vector I64 3) × I64 × I64 × I64 × (Vector OdinBool 4) × I64)) => do
            let (__bst_66_ap, __bst_66_cap, __bst_66_dup_exc, __bst_66_oi, __bst_66_others, __bst_66_pm, __bst_66_pm2, __bst_66_pm3, __bst_66_seen, __bst_66_sum) := __bst_66
            let mut ap : (Option Ambi_Edge_Profile) := __bst_66_ap
            let mut cap : I64 := __bst_66_cap
            let mut dup_exc : I64 := __bst_66_dup_exc
            let mut oi : I64 := __bst_66_oi
            let mut others : (Vector I64 3) := __bst_66_others
            let mut pm : I64 := __bst_66_pm
            let mut pm2 : I64 := __bst_66_pm2
            let mut pm3 : I64 := __bst_66_pm3
            let mut seen : (Vector OdinBool 4) := __bst_66_seen
            let mut sum : I64 := __bst_66_sum
            if (v != a) then do
              let __asgn_67 : I64 := v
              let __idx_68 : I64 := oi
              let __set_69 : (Vector I64 3) := (← fixedSetI64 (others) (__idx_68) (__asgn_67))
              others := __set_69
              oi := oi + ((1 : I64))
            return LoopStep.cont (ap, cap, dup_exc, oi, others, pm, pm2, pm3, seen, sum)) with
        | .ret __lret_72 => return LoopStep.ret __lret_72
        | .done __ldone_73 => do
          let (__ldone_73_ap, __ldone_73_cap, __ldone_73_dup_exc, __ldone_73_oi, __ldone_73_others, __ldone_73_pm, __ldone_73_pm2, __ldone_73_pm3, __ldone_73_seen, __ldone_73_sum) := __ldone_73
          ap := __ldone_73_ap; cap := __ldone_73_cap; dup_exc := __ldone_73_dup_exc; oi := __ldone_73_oi
          others := __ldone_73_others; pm := __ldone_73_pm; pm2 := __ldone_73_pm2; pm3 := __ldone_73_pm3
          seen := __ldone_73_seen; sum := __ldone_73_sum
        let __init_74 : (Vector (Vector I64 3) 3) := #v[#v[(← fixedGetI64 (others) ((0 : I64))), (← fixedGetI64 (others) ((1 : I64))), (← fixedGetI64 (others) ((2 : I64)))], #v[(← fixedGetI64 (others) ((0 : I64))), (← fixedGetI64 (others) ((2 : I64))), (← fixedGetI64 (others) ((1 : I64)))], #v[(← fixedGetI64 (others) ((1 : I64))), (← fixedGetI64 (others) ((2 : I64))), (← fixedGetI64 (others) ((0 : I64)))]]
        let mut triples : (Vector (Vector I64 3) 3) := __init_74
        let mut raw : (Vector I64 3) := (Vector.replicate 3 (0 : I64))
        match ← sliceLoop (triples).toArray (ap, cap, dup_exc, oi, others, pm, pm2, pm3, raw, seen, sum, triples)
          (fun (tr : (Vector I64 3)) (k : I64) (__bst_77 : ((Option Ambi_Edge_Profile) × I64 × I64 × I64 × (Vector I64 3) × I64 × I64 × I64 × (Vector I64 3) × (Vector OdinBool 4) × I64 × (Vector (Vector I64 3) 3))) => do
            let (__bst_77_ap, __bst_77_cap, __bst_77_dup_exc, __bst_77_oi, __bst_77_others, __bst_77_pm, __bst_77_pm2, __bst_77_pm3, __bst_77_raw, __bst_77_seen, __bst_77_sum, __bst_77_triples) := __bst_77
            let mut ap : (Option Ambi_Edge_Profile) := __bst_77_ap
            let mut cap : I64 := __bst_77_cap
            let mut dup_exc : I64 := __bst_77_dup_exc
            let mut oi : I64 := __bst_77_oi
            let mut others : (Vector I64 3) := __bst_77_others
            let mut pm : I64 := __bst_77_pm
            let mut pm2 : I64 := __bst_77_pm2
            let mut pm3 : I64 := __bst_77_pm3
            let mut raw : (Vector I64 3) := __bst_77_raw
            let mut seen : (Vector OdinBool 4) := __bst_77_seen
            let mut sum : I64 := __bst_77_sum
            let mut triples : (Vector (Vector I64 3) 3) := __bst_77_triples
            let __init_78 : I64 := (← fixedGetI64 (tr) ((0 : I64)))
            let mut x : I64 := __init_78
            let __init_79 : I64 := (← fixedGetI64 (tr) ((1 : I64)))
            let mut y : I64 := __init_79
            let __init_80 : I64 := (← fixedGetI64 (tr) ((2 : I64)))
            let mut z : I64 := __init_80
            let __init_81 : I64 := (if (x < a) then (0 : I64) else (1 : I64))
            let mut p : I64 := __init_81
            let __init_82 : I64 := (if (y < a) then (0 : I64) else (1 : I64))
            let mut q : I64 := __init_82
            let __init_83 : I64 := (if (a < z) then (0 : I64) else (1 : I64))
            let mut t : I64 := __init_83
            let __asgn_84 : I64 := (← fixedGetI64 ((← fixedGetI64 ((← fixedGetI64 (((← derefMut (ap))).dup_u) (p))) (q))) (t))
            let __idx_85 : I64 := k
            let __set_86 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_85) (__asgn_84))
            raw := __set_86
            return LoopStep.cont (ap, cap, dup_exc, oi, others, pm, pm2, pm3, raw, seen, sum, triples)) with
        | .ret __lret_87 => return LoopStep.ret __lret_87
        | .done __ldone_88 => do
          let (__ldone_88_ap, __ldone_88_cap, __ldone_88_dup_exc, __ldone_88_oi, __ldone_88_others, __ldone_88_pm, __ldone_88_pm2, __ldone_88_pm3, __ldone_88_raw, __ldone_88_seen, __ldone_88_sum, __ldone_88_triples) := __ldone_88
          ap := __ldone_88_ap; cap := __ldone_88_cap; dup_exc := __ldone_88_dup_exc; oi := __ldone_88_oi
          others := __ldone_88_others; pm := __ldone_88_pm; pm2 := __ldone_88_pm2; pm3 := __ldone_88_pm3
          raw := __ldone_88_raw; seen := __ldone_88_seen; sum := __ldone_88_sum; triples := __ldone_88_triples
        if ((← fixedGetI64 (raw) ((0 : I64))) < (← fixedGetI64 (raw) ((1 : I64)))) then do
          let __asgn_89 : I64 := (← fixedGetI64 (raw) ((1 : I64)))
          let __asgn_90 : I64 := (← fixedGetI64 (raw) ((0 : I64)))
          let __idx_91 : I64 := (0 : I64)
          let __set_92 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_91) (__asgn_89))
          raw := __set_92
          let __idx_93 : I64 := (1 : I64)
          let __set_94 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_93) (__asgn_90))
          raw := __set_94
        if ((← fixedGetI64 (raw) ((1 : I64))) < (← fixedGetI64 (raw) ((2 : I64)))) then do
          let __asgn_95 : I64 := (← fixedGetI64 (raw) ((2 : I64)))
          let __asgn_96 : I64 := (← fixedGetI64 (raw) ((1 : I64)))
          let __idx_97 : I64 := (1 : I64)
          let __set_98 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_97) (__asgn_95))
          raw := __set_98
          let __idx_99 : I64 := (2 : I64)
          let __set_100 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_99) (__asgn_96))
          raw := __set_100
        if ((← fixedGetI64 (raw) ((0 : I64))) < (← fixedGetI64 (raw) ((1 : I64)))) then do
          let __asgn_101 : I64 := (← fixedGetI64 (raw) ((1 : I64)))
          let __asgn_102 : I64 := (← fixedGetI64 (raw) ((0 : I64)))
          let __idx_103 : I64 := (0 : I64)
          let __set_104 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_103) (__asgn_101))
          raw := __set_104
          let __idx_105 : I64 := (1 : I64)
          let __set_106 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_105) (__asgn_102))
          raw := __set_106
        let __asgn_107 : I64 := (← uop_sat_add (dup_exc) ((← uop_sat_add ((← uop_sat_mul (pm) ((← fixedGetI64 (raw) ((0 : I64)))))) ((← uop_sat_add ((← uop_sat_mul (pm2) ((← fixedGetI64 (raw) ((1 : I64)))))) ((← uop_sat_mul (pm3) ((← fixedGetI64 (raw) ((2 : I64)))))))))))
        dup_exc := __asgn_107
        return LoopStep.cont (ap, cap, dup_exc, pm, pm2, pm3, seen, sum)
        : Result (LoopStep (Option Ambi_Edge_Profile × I64 × I64 × I64 × I64 × I64 × Vector OdinBool 4 × I64) (I64 × Option Ambi_Edge_Profile)))) =
    .ok (.done (some ap, cap, Int64.ofInt (k4DupExcSpec ap), pm, pm2, pm3, seen, sum)) := by
  intro pm pm2 pm3
  have hpm_nn : 0 ≤ effPmax ap := by unfold effPmax; omega
  have hpm_le : effPmax ap ≤ i64MaxInt := by unfold effPmax; have := i64_toInt_le_max ap.pmax; unfold i64MaxInt at *; omega
  have hpm_to : pm.toInt = effPmax ap := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hpm_le
  have ⟨hpm2_nn, hpm2_le⟩ := satMulInt_bounds hpm_nn hpm_nn
  have hpm2_to : pm2.toInt = satMulInt (effPmax ap) (effPmax ap) := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hpm2_le
  have ⟨hpm3_nn, hpm3_le⟩ := satMulInt_bounds hpm2_nn hpm_nn
  have hpm3_to : pm3.toInt = satMulInt (satMulInt (effPmax ap) (effPmax ap)) (effPmax ap) := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hpm3_le
  have hu := hap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h0to : (0 : I64).toInt = 0 := by decide
  have ⟨he0_nn, he0_le⟩ := satAddInt_bounds (Int.le_refl 0)
    (k4RoleExc_bounds _ _ _ _ _ _ hpm_nn hpm2_nn hpm3_nn
      (hu 1 1 0 (by omega) (by omega) (by omega)) (hu 1 1 0 (by omega) (by omega) (by omega)) (hu 1 1 0 (by omega) (by omega) (by omega))).1
  have he0_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) he0_le
  have ⟨he1_nn, he1_le⟩ := satAddInt_bounds he0_nn
    (k4RoleExc_bounds _ _ _ _ _ _ hpm_nn hpm2_nn hpm3_nn
      (hu 0 1 0 (by omega) (by omega) (by omega)) (hu 0 1 0 (by omega) (by omega) (by omega)) (hu 1 1 1 (by omega) (by omega) (by omega))).1
  have he1_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) he1_le
  have ⟨he2_nn, he2_le⟩ := satAddInt_bounds he1_nn
    (k4RoleExc_bounds _ _ _ _ _ _ hpm_nn hpm2_nn hpm3_nn
      (hu 0 0 0 (by omega) (by omega) (by omega)) (hu 0 1 1 (by omega) (by omega) (by omega)) (hu 0 1 1 (by omega) (by omega) (by omega))).1
  have he2_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) he2_le
  have hstep0 := k4_peel_step_eq ap hap cap pm pm2 pm3 sum seen
    (by rw [hpm_to]; exact hpm_nn) (by rw [hpm2_to]; exact hpm2_nn) (by rw [hpm3_to]; exact hpm3_nn)
    0 1 1 0 1 1 0 1 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) 0 (by omega)
  rw [h0to, hpm_to, hpm2_to, hpm3_to] at hstep0
  have hstep1 := k4_peel_step_eq ap hap cap pm pm2 pm3 sum seen
    (by rw [hpm_to]; exact hpm_nn) (by rw [hpm2_to]; exact hpm2_nn) (by rw [hpm3_to]; exact hpm3_nn)
    1 0 1 0 0 1 0 1 1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) _ (by rw [he0_to]; exact he0_nn)
  rw [he0_to, hpm_to, hpm2_to, hpm3_to] at hstep1
  have hstep2 := k4_peel_step_eq ap hap cap pm pm2 pm3 sum seen
    (by rw [hpm_to]; exact hpm_nn) (by rw [hpm2_to]; exact hpm2_nn) (by rw [hpm3_to]; exact hpm3_nn)
    2 0 0 0 0 1 1 0 1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))) _ (by rw [he1_to]; exact he1_nn)
  rw [he1_to, hpm_to, hpm2_to, hpm3_to] at hstep2
  have hstep3 := k4_peel_step_eq ap hap cap pm pm2 pm3 sum seen
    (by rw [hpm_to]; exact hpm_nn) (by rw [hpm2_to]; exact hpm2_nn) (by rw [hpm3_to]; exact hpm3_nn)
    3 0 0 1 0 0 1 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))) _ (by rw [he2_to]; exact he2_nn)
  rw [he2_to, hpm_to, hpm2_to, hpm3_to] at hstep3
  rw [rangeLoop_0_4_cont hstep0 hstep1 hstep2 hstep3]
  rfl

private theorem k4_c3_cap_step (ap : Ambi_Edge_Profile) (capVal : Int)
    (hcap_to : (Int64.ofInt capVal).toInt = capVal) (b0 b1 b2 b3 : Bool) :
    ((if (ap.pmax == (1 : I64)) = true then Result.ok ap.is_antisym else Result.ok false) >>= fun x0 =>
     (if x0 = true then Result.ok b0 else Result.ok false) >>= fun x1 =>
     (if x1 = true then Result.ok b1 else Result.ok false) >>= fun x2 =>
     (if x2 = true then Result.ok b2 else Result.ok false) >>= fun x3 =>
     (if x3 = true then Result.ok b3 else Result.ok false) >>= fun x4 =>
     if x4 = true then
       if ap.c3_sum < Int64.ofInt capVal then Result.ok (ap.c3_sum, some ap)
       else Result.ok (Int64.ofInt capVal, some ap)
     else Result.ok (Int64.ofInt capVal, some ap)) =
    .ok (Int64.ofInt (if (ap.pmax == 1 && ap.is_antisym && (b0 && b1 && b2 && b3)) = true then
      min ap.c3_sum.toInt capVal else capVal), some ap) := by
  rw [cond_k4_chain]
  have hba : (ap.pmax == 1 && ap.is_antisym && b0 && b1 && b2 && b3) =
      (ap.pmax == 1 && ap.is_antisym && (b0 && b1 && b2 && b3)) := by
    cases ap.pmax == 1 <;> cases ap.is_antisym <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  rw [hba]
  cases (ap.pmax == 1 && ap.is_antisym && (b0 && b1 && b2 && b3))
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    by_cases hc3 : ap.c3_sum < Int64.ofInt capVal
    · have hc3i : ap.c3_sum.toInt < capVal := by
        have := Int64.lt_iff_toInt_lt.mp hc3; rwa [hcap_to] at this
      simp only [hc3, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_true]
      rw [show min ap.c3_sum.toInt capVal = ap.c3_sum.toInt by omega, int64_ofInt_toInt]
    · have hc3i : ¬ (ap.c3_sum.toInt < capVal) := by
        intro hlt; apply hc3; exact Int64.lt_iff_toInt_lt.mpr (by rwa [hcap_to])
      simp only [hc3, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_true]
      rw [show min ap.c3_sum.toInt capVal = capVal by omega]

private theorem ambi_k4_post_loop_exact (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (out_deg : Vector I64 4) (sVal : Int) (hsum_nn : 0 ≤ sVal) (hsum_le : sVal ≤ i64MaxInt)
    (hd0 : ¬ (out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 3))
    (hd1 : ¬ (out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 3))
    (hd2 : ¬ (out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 3))
    (hd3 : ¬ (out_deg[3].toInt < 0 ∨ out_deg[3].toInt > 3)) :
    let seen : Vector OdinBool 4 :=
      (((Vector.replicate 4 false).set out_deg[0].toInt.toNat true (by omega)).set
        out_deg[1].toInt.toNat true (by omega)).set
        out_deg[2].toInt.toNat true (by omega) |>.set
        out_deg[3].toInt.toNat true (by omega)
    ((do
      let mut ap_m : Option Ambi_Edge_Profile := some ap
      let mut seen : Vector OdinBool 4 := seen
      let mut sum : I64 := Int64.ofInt sVal
      let __init_57 : I64 := (odinMaxI64 (((← derefMut (ap_m))).pmax) ((1 : I64)))
      let mut pm : I64 := __init_57
      let __init_58 : I64 := (← uop_sat_mul (pm) (pm))
      let mut pm2 : I64 := __init_58
      let __init_59 : I64 := (← uop_sat_mul (pm2) (pm))
      let mut pm3 : I64 := __init_59
      let __init_60 : I64 := (← uop_sat_mul (pm3) (sum))
      let mut cap : I64 := __init_60
      if (← (if (← (if (← (if (← (if (((← derefMut (ap_m))).pmax > (1 : I64)) then (do pure ((← fixedGetI64 (seen) ((0 : I64))))) else pure false)) then (do pure ((← fixedGetI64 (seen) ((1 : I64))))) else pure false)) then (do pure ((← fixedGetI64 (seen) ((2 : I64))))) else pure false)) then (do pure ((← fixedGetI64 (seen) ((3 : I64))))) else pure false)) then do
        let __init_61 : I64 := (0 : I64)
        let mut dup_exc : I64 := __init_61
        match ← rangeLoop ((0 : I64)) ((4 : I64)) (ap_m, cap, dup_exc, pm, pm2, pm3, seen, sum)
          (fun (a : I64) (__bst_63 : ((Option Ambi_Edge_Profile) × I64 × I64 × I64 × I64 × I64 × (Vector OdinBool 4) × I64)) => do
            let (__bst_63_ap, __bst_63_cap, __bst_63_dup_exc, __bst_63_pm, __bst_63_pm2, __bst_63_pm3, __bst_63_seen, __bst_63_sum) := __bst_63
            let mut ap : (Option Ambi_Edge_Profile) := __bst_63_ap
            let mut cap : I64 := __bst_63_cap
            let mut dup_exc : I64 := __bst_63_dup_exc
            let mut pm : I64 := __bst_63_pm
            let mut pm2 : I64 := __bst_63_pm2
            let mut pm3 : I64 := __bst_63_pm3
            let mut seen : (Vector OdinBool 4) := __bst_63_seen
            let mut sum : I64 := __bst_63_sum
            let mut others : (Vector I64 3) := (Vector.replicate 3 (0 : I64))
            let __init_64 : I64 := (0 : I64)
            let mut oi : I64 := __init_64
            match ← rangeLoop ((0 : I64)) ((4 : I64)) (ap, cap, dup_exc, oi, others, pm, pm2, pm3, seen, sum)
              (fun (v : I64) (__bst_66 : ((Option Ambi_Edge_Profile) × I64 × I64 × I64 × (Vector I64 3) × I64 × I64 × I64 × (Vector OdinBool 4) × I64)) => do
                let (__bst_66_ap, __bst_66_cap, __bst_66_dup_exc, __bst_66_oi, __bst_66_others, __bst_66_pm, __bst_66_pm2, __bst_66_pm3, __bst_66_seen, __bst_66_sum) := __bst_66
                let mut ap : (Option Ambi_Edge_Profile) := __bst_66_ap
                let mut cap : I64 := __bst_66_cap
                let mut dup_exc : I64 := __bst_66_dup_exc
                let mut oi : I64 := __bst_66_oi
                let mut others : (Vector I64 3) := __bst_66_others
                let mut pm : I64 := __bst_66_pm
                let mut pm2 : I64 := __bst_66_pm2
                let mut pm3 : I64 := __bst_66_pm3
                let mut seen : (Vector OdinBool 4) := __bst_66_seen
                let mut sum : I64 := __bst_66_sum
                if (v != a) then do
                  let __asgn_67 : I64 := v
                  let __idx_68 : I64 := oi
                  let __set_69 : (Vector I64 3) := (← fixedSetI64 (others) (__idx_68) (__asgn_67))
                  others := __set_69
                  let __asgn_70 : I64 := (1 : I64)
                  let __upd_71 : I64 := (oi + __asgn_70)
                  oi := __upd_71
                return LoopStep.cont (ap, cap, dup_exc, oi, others, pm, pm2, pm3, seen, sum)
              ) with
            | .ret __lret_72 => return LoopStep.ret __lret_72
            | .done __ldone_73 => do
              let (__ldone_73_ap, __ldone_73_cap, __ldone_73_dup_exc, __ldone_73_oi, __ldone_73_others, __ldone_73_pm, __ldone_73_pm2, __ldone_73_pm3, __ldone_73_seen, __ldone_73_sum) := __ldone_73
              ap := __ldone_73_ap
              cap := __ldone_73_cap
              dup_exc := __ldone_73_dup_exc
              oi := __ldone_73_oi
              others := __ldone_73_others
              pm := __ldone_73_pm
              pm2 := __ldone_73_pm2
              pm3 := __ldone_73_pm3
              seen := __ldone_73_seen
              sum := __ldone_73_sum
            let __init_74 : (Vector (Vector I64 3) 3) := #v[#v[(← fixedGetI64 (others) ((0 : I64))), (← fixedGetI64 (others) ((1 : I64))), (← fixedGetI64 (others) ((2 : I64)))], #v[(← fixedGetI64 (others) ((0 : I64))), (← fixedGetI64 (others) ((2 : I64))), (← fixedGetI64 (others) ((1 : I64)))], #v[(← fixedGetI64 (others) ((1 : I64))), (← fixedGetI64 (others) ((2 : I64))), (← fixedGetI64 (others) ((0 : I64)))]]
            let mut triples : (Vector (Vector I64 3) 3) := __init_74
            let mut raw : (Vector I64 3) := (Vector.replicate 3 (0 : I64))
            match ← sliceLoop ((triples).toArray) (ap, cap, dup_exc, oi, others, pm, pm2, pm3, raw, seen, sum, triples)
              (fun (tr : (Vector I64 3)) (k : I64) (__bst_77 : ((Option Ambi_Edge_Profile) × I64 × I64 × I64 × (Vector I64 3) × I64 × I64 × I64 × (Vector I64 3) × (Vector OdinBool 4) × I64 × (Vector (Vector I64 3) 3))) => do
                let (__bst_77_ap, __bst_77_cap, __bst_77_dup_exc, __bst_77_oi, __bst_77_others, __bst_77_pm, __bst_77_pm2, __bst_77_pm3, __bst_77_raw, __bst_77_seen, __bst_77_sum, __bst_77_triples) := __bst_77
                let mut ap : (Option Ambi_Edge_Profile) := __bst_77_ap
                let mut cap : I64 := __bst_77_cap
                let mut dup_exc : I64 := __bst_77_dup_exc
                let mut oi : I64 := __bst_77_oi
                let mut others : (Vector I64 3) := __bst_77_others
                let mut pm : I64 := __bst_77_pm
                let mut pm2 : I64 := __bst_77_pm2
                let mut pm3 : I64 := __bst_77_pm3
                let mut raw : (Vector I64 3) := __bst_77_raw
                let mut seen : (Vector OdinBool 4) := __bst_77_seen
                let mut sum : I64 := __bst_77_sum
                let mut triples : (Vector (Vector I64 3) 3) := __bst_77_triples
                let __init_78 : I64 := (← fixedGetI64 (tr) ((0 : I64)))
                let __init_79 : I64 := (← fixedGetI64 (tr) ((1 : I64)))
                let __init_80 : I64 := (← fixedGetI64 (tr) ((2 : I64)))
                let mut x : I64 := __init_78
                let mut y : I64 := __init_79
                let mut z : I64 := __init_80
                let __init_81 : I64 := (if (x < a) then (0 : I64) else (1 : I64))
                let mut p : I64 := __init_81
                let __init_82 : I64 := (if (y < a) then (0 : I64) else (1 : I64))
                let mut q : I64 := __init_82
                let __init_83 : I64 := (if (a < z) then (0 : I64) else (1 : I64))
                let mut t : I64 := __init_83
                let __asgn_84 : I64 := (← fixedGetI64 ((← fixedGetI64 ((← fixedGetI64 (((← derefMut (ap))).dup_u) (p))) (q))) (t))
                let __idx_85 : I64 := k
                let __set_86 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_85) (__asgn_84))
                raw := __set_86
                return LoopStep.cont (ap, cap, dup_exc, oi, others, pm, pm2, pm3, raw, seen, sum, triples)
              ) with
            | .ret __lret_87 => return LoopStep.ret __lret_87
            | .done __ldone_88 => do
              let (__ldone_88_ap, __ldone_88_cap, __ldone_88_dup_exc, __ldone_88_oi, __ldone_88_others, __ldone_88_pm, __ldone_88_pm2, __ldone_88_pm3, __ldone_88_raw, __ldone_88_seen, __ldone_88_sum, __ldone_88_triples) := __ldone_88
              ap := __ldone_88_ap
              cap := __ldone_88_cap
              dup_exc := __ldone_88_dup_exc
              oi := __ldone_88_oi
              others := __ldone_88_others
              pm := __ldone_88_pm
              pm2 := __ldone_88_pm2
              pm3 := __ldone_88_pm3
              raw := __ldone_88_raw
              seen := __ldone_88_seen
              sum := __ldone_88_sum
              triples := __ldone_88_triples
            if ((← fixedGetI64 (raw) ((0 : I64))) < (← fixedGetI64 (raw) ((1 : I64)))) then do
              let __asgn_89 : I64 := (← fixedGetI64 (raw) ((1 : I64)))
              let __asgn_90 : I64 := (← fixedGetI64 (raw) ((0 : I64)))
              let __idx_91 : I64 := (0 : I64)
              let __set_92 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_91) (__asgn_89))
              raw := __set_92
              let __idx_93 : I64 := (1 : I64)
              let __set_94 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_93) (__asgn_90))
              raw := __set_94
            if ((← fixedGetI64 (raw) ((1 : I64))) < (← fixedGetI64 (raw) ((2 : I64)))) then do
              let __asgn_95 : I64 := (← fixedGetI64 (raw) ((2 : I64)))
              let __asgn_96 : I64 := (← fixedGetI64 (raw) ((1 : I64)))
              let __idx_97 : I64 := (1 : I64)
              let __set_98 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_97) (__asgn_95))
              raw := __set_98
              let __idx_99 : I64 := (2 : I64)
              let __set_100 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_99) (__asgn_96))
              raw := __set_100
            if ((← fixedGetI64 (raw) ((0 : I64))) < (← fixedGetI64 (raw) ((1 : I64)))) then do
              let __asgn_101 : I64 := (← fixedGetI64 (raw) ((1 : I64)))
              let __asgn_102 : I64 := (← fixedGetI64 (raw) ((0 : I64)))
              let __idx_103 : I64 := (0 : I64)
              let __set_104 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_103) (__asgn_101))
              raw := __set_104
              let __idx_105 : I64 := (1 : I64)
              let __set_106 : (Vector I64 3) := (← fixedSetI64 (raw) (__idx_105) (__asgn_102))
              raw := __set_106
            let __asgn_107 : I64 := (← uop_sat_add (dup_exc) ((← uop_sat_add ((← uop_sat_mul (pm) ((← fixedGetI64 (raw) ((0 : I64)))))) ((← uop_sat_add ((← uop_sat_mul (pm2) ((← fixedGetI64 (raw) ((1 : I64)))))) ((← uop_sat_mul (pm3) ((← fixedGetI64 (raw) ((2 : I64)))))))))))
            dup_exc := __asgn_107
            return LoopStep.cont (ap, cap, dup_exc, pm, pm2, pm3, seen, sum)
          ) with
        | .ret __lret_108 => return __lret_108
        | .done __ldone_109 => do
          let (__ldone_109_ap, __ldone_109_cap, __ldone_109_dup_exc, __ldone_109_pm, __ldone_109_pm2, __ldone_109_pm3, __ldone_109_seen, __ldone_109_sum) := __ldone_109
          ap_m := __ldone_109_ap
          cap := __ldone_109_cap
          dup_exc := __ldone_109_dup_exc
          pm := __ldone_109_pm
          pm2 := __ldone_109_pm2
          pm3 := __ldone_109_pm3
          seen := __ldone_109_seen
          sum := __ldone_109_sum
        let __init_110 : I64 := (← uop_sat_add (sum) (dup_exc))
        let mut peel : I64 := __init_110
        if (peel < cap) then do
          let __asgn_111 : I64 := peel
          cap := __asgn_111
      if (← (if (← (if (← (if (← (if (← (if (((← derefMut (ap_m))).pmax == (1 : I64)) then (do pure (((← derefMut (ap_m))).is_antisym)) else pure false)) then (do pure ((← fixedGetI64 (seen) ((0 : I64))))) else pure false)) then (do pure ((← fixedGetI64 (seen) ((1 : I64))))) else pure false)) then (do pure ((← fixedGetI64 (seen) ((2 : I64))))) else pure false)) then (do pure ((← fixedGetI64 (seen) ((3 : I64))))) else pure false)) then do
        if (((← derefMut (ap_m))).c3_sum < cap) then do
          let __asgn_112 : I64 := ((← derefMut (ap_m))).c3_sum
          cap := __asgn_112
      return (cap, ap_m)) : Result (I64 × Option Ambi_Edge_Profile)) =
    .ok (Int64.ofInt (
      let pm := effPmax ap
      let pm3 := satMulInt (satMulInt pm pm) pm
      let cap0 := satMulInt pm3 sVal
      let isStrict :=
        (out_deg[0] == 0 || out_deg[1] == 0 || out_deg[2] == 0 || out_deg[3] == 0) &&
        (out_deg[0] == 1 || out_deg[1] == 1 || out_deg[2] == 1 || out_deg[3] == 1) &&
        (out_deg[0] == 2 || out_deg[1] == 2 || out_deg[2] == 2 || out_deg[3] == 2) &&
        (out_deg[0] == 3 || out_deg[1] == 3 || out_deg[2] == 3 || out_deg[3] == 3)
      let cap1 :=
        if ap.pmax.toInt > 1 ∧ isStrict = true then min cap0 (satAddInt sVal (k4DupExcSpec ap))
        else cap0
      if (ap.pmax == 1 && ap.is_antisym && isStrict) = true then min ap.c3_sum.toInt cap1
      else cap1), some ap) := by
  intro seen
  have hpm_nn : 0 ≤ effPmax ap := by unfold effPmax; omega
  have hpm_le : effPmax ap ≤ i64MaxInt := by unfold effPmax; have := i64_toInt_le_max ap.pmax; unfold i64MaxInt at *; omega
  have hpm_to : (Int64.ofInt (effPmax ap)).toInt = effPmax ap :=
    int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hpm_le
  have ⟨hpm2_nn, hpm2_le⟩ := satMulInt_bounds hpm_nn hpm_nn
  have hpm2_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hpm2_le
  have ⟨hpm3_nn, hpm3_le⟩ := satMulInt_bounds hpm2_nn hpm_nn
  have hpm3_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hpm3_le
  have hsum_to : (Int64.ofInt sVal).toInt = sVal :=
    int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hsum_le
  have ⟨hcap_nn, hcap_le⟩ := satMulInt_bounds hpm3_nn hsum_nn
  have hcap_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hcap_le
  have hderef : derefMut (some ap) = .ok ap := rfl
  simp only [hderef, odinMaxI64_one, result_bind_ok, result_pure]
  rw [show max ap.pmax.toInt 1 = effPmax ap from rfl]
  rw [uop_sat_mul_nonneg _ _ (by rw [hpm_to]; exact hpm_nn) (by rw [hpm_to]; exact hpm_nn), hpm_to]
  simp only [result_bind_ok]
  rw [uop_sat_mul_nonneg _ _ (by rw [hpm2_to]; exact hpm2_nn) (by rw [hpm_to]; exact hpm_nn), hpm2_to, hpm_to]
  simp only [result_bind_ok]
  rw [uop_sat_mul_nonneg _ _ (by rw [hpm3_to]; exact hpm3_nn) (by rw [hsum_to]; exact hsum_nn), hpm3_to, hsum_to]
  simp only [result_bind_ok]
  have hs0 := seen4_fixedGet_ok out_deg[0] out_deg[1] out_deg[2] out_deg[3] hd0 hd1 hd2 hd3 0 (by decide)
  have hs1 := seen4_fixedGet_ok out_deg[0] out_deg[1] out_deg[2] out_deg[3] hd0 hd1 hd2 hd3 1 (by decide)
  have hs2 := seen4_fixedGet_ok out_deg[0] out_deg[1] out_deg[2] out_deg[3] hd0 hd1 hd2 hd3 2 (by decide)
  have hs3 := seen4_fixedGet_ok out_deg[0] out_deg[1] out_deg[2] out_deg[3] hd0 hd1 hd2 hd3 3 (by decide)
  rw [show Int64.ofInt ((0 : Nat) : Int) = (0 : I64) by decide] at hs0
  rw [show Int64.ofInt ((1 : Nat) : Int) = (1 : I64) by decide] at hs1
  rw [show Int64.ofInt ((2 : Nat) : Int) = (2 : I64) by decide] at hs2
  rw [show Int64.ofInt ((3 : Nat) : Int) = (3 : I64) by decide] at hs3
  have hseen : seen = ((((Vector.replicate 4 false).set out_deg[0].toInt.toNat true (by omega)).set
      out_deg[1].toInt.toNat true (by omega)).set
      out_deg[2].toInt.toNat true (by omega)).set
      out_deg[3].toInt.toNat true (by omega) := rfl
  have hgt1_iff : (ap.pmax > (1 : I64)) ↔ ap.pmax.toInt > 1 := by
    have h1 : (1 : I64).toInt = 1 := by decide
    rw [gt_iff_lt, gt_iff_lt, Int64.lt_iff_toInt_lt, h1]
  rw [hseen, hs0, hs1, hs2, hs3, cond_k4_peel_chain]
  generalize hstrict_eq : ((out_deg[0] == 0 || out_deg[1] == 0 || out_deg[2] == 0 || out_deg[3] == 0) &&
      (out_deg[0] == 1 || out_deg[1] == 1 || out_deg[2] == 1 || out_deg[3] == 1) &&
      (out_deg[0] == 2 || out_deg[1] == 2 || out_deg[2] == 2 || out_deg[3] == 2) &&
      (out_deg[0] == 3 || out_deg[1] == 3 || out_deg[2] == 3 || out_deg[3] == 3)) = isStrict
  have hpeel_bool : (decide (ap.pmax > (1 : I64)) &&
      (out_deg[0] == 0 || out_deg[1] == 0 || out_deg[2] == 0 || out_deg[3] == 0) &&
      (out_deg[0] == 1 || out_deg[1] == 1 || out_deg[2] == 1 || out_deg[3] == 1) &&
      (out_deg[0] == 2 || out_deg[1] == 2 || out_deg[2] == 2 || out_deg[3] == 2) &&
      (out_deg[0] == 3 || out_deg[1] == 3 || out_deg[2] == 3 || out_deg[3] == 3)) =
      (decide (ap.pmax > (1 : I64)) && isStrict) := by
    rw [← hstrict_eq]; cases decide (ap.pmax > (1 : I64)) <;> simp
  rw [hpeel_bool]
  by_cases hpeel : ap.pmax.toInt > 1 ∧ isStrict = true
  · have hgt1_t : decide (ap.pmax > (1 : I64)) = true := decide_eq_true (hgt1_iff.mpr hpeel.1)
    have hne1 : (ap.pmax == (1 : I64)) = false := Bool.eq_false_iff.mpr fun h => by
      have h1eq := congrArg Int64.toInt (beq_iff_eq.mp h)
      have h1 : (1 : I64).toInt = 1 := by decide
      omega
    simp only [hpeel, hgt1_t, Bool.and_self, ↓reduceIte]
    have hloop := k4_peel_loop_exact ap hap
      (Int64.ofInt (satMulInt (satMulInt (satMulInt (effPmax ap) (effPmax ap)) (effPmax ap)) sVal))
      (Int64.ofInt sVal) seen
    simp only [result_pure] at hloop
    rw [← hseen, hloop]
    simp only [result_bind_ok]
    have ⟨hde_nn, hde_le⟩ := k4DupExcSpec_bounds ap hap
    have hde_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hde_le
    rw [uop_sat_add_nonneg _ _ (by rw [hsum_to]; exact hsum_nn) (by rw [hde_to]; exact hde_nn), hsum_to, hde_to]
    simp only [result_bind_ok]
    have ⟨hp_nn, hp_le⟩ := satAddInt_bounds hsum_nn hde_nn
    have hp_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hp_le
    by_cases hlt : Int64.ofInt (satAddInt sVal (k4DupExcSpec ap)) <
        Int64.ofInt (satMulInt (satMulInt (satMulInt (effPmax ap) (effPmax ap)) (effPmax ap)) sVal)
    · have hlti := Int64.lt_iff_toInt_lt.mp hlt; rw [hp_to, hcap_to] at hlti
      simp only [hlt, hderef, hseen, hs0, hs1, hs2, hs3, cond_k4_chain, hne1, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, result_bind_ok, Result.ok.injEq, Prod.mk.injEq, and_true]
      congr 1; omega
    · have hgei : ¬ (satAddInt sVal (k4DupExcSpec ap) <
          satMulInt (satMulInt (satMulInt (effPmax ap) (effPmax ap)) (effPmax ap)) sVal) :=
        fun h' => hlt (Int64.lt_iff_toInt_lt.mpr (by rw [hp_to, hcap_to]; exact h'))
      simp only [hlt, hderef, hseen, hs0, hs1, hs2, hs3, cond_k4_chain, hne1, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, result_bind_ok, Result.ok.injEq, Prod.mk.injEq, and_true]
      congr 1; omega
  · have hpf : (decide (ap.pmax > (1 : I64)) && isStrict) = false := by
      apply Bool.eq_false_iff.mpr
      intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hpeel ⟨hgt1_iff.mp h.1, h.2⟩
    simp only [hpeel, hpf, Bool.false_eq_true, ↓reduceIte]
    rw [k4_c3_cap_step ap _ hcap_to, hstrict_eq]

private theorem k4_deg_sum_branch (ap : Ambi_Edge_Profile) (out_deg : Vector I64 4)
    (hd0 : ¬ (out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 3))
    (hd1 : ¬ (out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 3))
    (hd2 : ¬ (out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 3))
    (hd3 : ¬ (out_deg[3].toInt < 0 ∨ out_deg[3].toInt > 3))
    (k : Result (I64 × Option Ambi_Edge_Profile)) (v : Int)
    (hk : k = .ok (Int64.ofInt v, some ap)) :
    ((do
      if (((((← fixedGetI64 out_deg (0 : I64)) + (← fixedGetI64 out_deg (1 : I64))) +
            (← fixedGetI64 out_deg (2 : I64))) + (← fixedGetI64 out_deg (3 : I64))) != (6 : I64)) then do
        return ((Int64.ofInt i64MaxInt), some ap)
      k) : Result (I64 × Option Ambi_Edge_Profile)) =
    .ok (Int64.ofInt (
      if out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 3 ∨ out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 3 ∨
         out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 3 ∨ out_deg[3].toInt < 0 ∨ out_deg[3].toInt > 3 ∨
         out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt + out_deg[3].toInt ≠ 6 then
        i64MaxInt
      else v), some ap) := by
  have hfg0 : fixedGetI64 out_deg (0 : I64) = .ok out_deg[0] := fixedGetI64_ofInt_ok out_deg 0 (by omega) (by unfold i64MaxInt; omega)
  have hfg1 : fixedGetI64 out_deg (1 : I64) = .ok out_deg[1] := fixedGetI64_ofInt_ok out_deg 1 (by omega) (by unfold i64MaxInt; omega)
  have hfg2 : fixedGetI64 out_deg (2 : I64) = .ok out_deg[2] := fixedGetI64_ofInt_ok out_deg 2 (by omega) (by unfold i64MaxInt; omega)
  have hfg3 : fixedGetI64 out_deg (3 : I64) = .ok out_deg[3] := fixedGetI64_ofInt_ok out_deg 3 (by omega) (by unfold i64MaxInt; omega)
  rw [hfg0, result_bind_ok, hfg1, result_bind_ok, hfg2, result_bind_ok, hfg3, result_bind_ok]
  have hsum_deg_to : (((out_deg[0] + out_deg[1]) + out_deg[2]) + out_deg[3]).toInt =
      out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt + out_deg[3].toInt := by
    have h01 : (out_deg[0] + out_deg[1]).toInt = out_deg[0].toInt + out_deg[1].toInt := by
      rw [Int64.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)
    have h012 : ((out_deg[0] + out_deg[1]) + out_deg[2]).toInt =
        out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt := by
      rw [Int64.toInt_add, h01]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [Int64.toInt_add, h012]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have h6_to : (6 : I64).toInt = 6 := by decide
  have hne6_iff : ((((out_deg[0] + out_deg[1]) + out_deg[2]) + out_deg[3]) != (6 : I64)) = true ↔
      out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt + out_deg[3].toInt ≠ 6 := by
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro hne heq; apply hne; exact Int64.toInt_inj.mp (by rw [hsum_deg_to, h6_to, heq])
    · intro hne heq; apply hne; have := congrArg Int64.toInt heq; rw [hsum_deg_to, h6_to] at this; exact this
  by_cases hsum6 : out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt + out_deg[3].toInt ≠ 6
  · have hdisj : out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 3 ∨ out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 3 ∨
        out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 3 ∨ out_deg[3].toInt < 0 ∨ out_deg[3].toInt > 3 ∨
        out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt + out_deg[3].toInt ≠ 6 := by omega
    rw [hne6_iff.mpr hsum6]; simp only [hdisj, ↓reduceIte]; rfl
  · have hne6_f : ((((out_deg[0] + out_deg[1]) + out_deg[2]) + out_deg[3]) != (6 : I64)) = false :=
      Bool.eq_false_iff.mpr (fun h => hsum6 (hne6_iff.mp h))
    have hndisj : ¬ (out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 3 ∨ out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 3 ∨
        out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 3 ∨ out_deg[3].toInt < 0 ∨ out_deg[3].toInt > 3 ∨
        out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt + out_deg[3].toInt ≠ 6) := by omega
    rw [hne6_f]; simp only [Bool.false_eq_true, hndisj, ↓reduceIte]; exact hk

/-- Exact closed-form specification & nil-safety for `ambi.odin:ambi_k4_bound`. -/
theorem ambi_k4_bound_exact_and_nil (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (out_deg : Vector I64 4) :
    ambi_k4_bound none out_deg = .ok (Int64.ofInt i64MaxInt, none) ∧
    ambi_k4_bound (some ap) out_deg = .ok (Int64.ofInt (ambiK4BoundSpec ap out_deg), some ap) := by
  refine ⟨by rfl, ?_⟩
  unfold ambi_k4_bound ambiK4BoundSpec
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  have hfg0 : fixedGetI64 out_deg (0 : I64) = .ok out_deg[0] := fixedGetI64_ofInt_ok out_deg 0 (by omega) (by unfold i64MaxInt; omega)
  have hfg1 : fixedGetI64 out_deg (1 : I64) = .ok out_deg[1] := fixedGetI64_ofInt_ok out_deg 1 (by omega) (by unfold i64MaxInt; omega)
  have hfg2 : fixedGetI64 out_deg (2 : I64) = .ok out_deg[2] := fixedGetI64_ofInt_ok out_deg 2 (by omega) (by unfold i64MaxInt; omega)
  have hfg3 : fixedGetI64 out_deg (3 : I64) = .ok out_deg[3] := fixedGetI64_ofInt_ok out_deg 3 (by omega) (by unfold i64MaxInt; omega)
  have hset_ok : ∀ (v : Vector OdinBool 4) (x : I64) (hx : ¬ (x.toInt < 0 ∨ x.toInt > 3)),
      fixedSetI64 v x true = .ok (v.set x.toInt.toNat true (by omega)) := by
    intro v x hx
    unfold fixedSetI64
    have hneg : ¬ (x.toInt < 0) := by omega
    have hlt : x.toInt.toNat < 4 := by omega
    simp only [hneg, ↓reduceIte, hlt, ↓reduceDIte]
  have hstep_ok : ∀ (v : I64) (d : I64) (seen : Vector OdinBool 4) (sum : I64)
      (hfg : fixedGetI64 out_deg v = .ok d) (hd : ¬ (d.toInt < 0 ∨ d.toInt > 3)) (hsnn : 0 ≤ sum.toInt),
      (fun (v : I64) (__bst_39 : Option Ambi_Edge_Profile × Vector OdinBool 4 × I64) => do
        let (__bst_39_ap, __bst_39_seen, __bst_39_sum) := __bst_39
        let mut ap : Option Ambi_Edge_Profile := __bst_39_ap
        let mut seen : Vector OdinBool 4 := __bst_39_seen
        let mut sum : I64 := __bst_39_sum
        let __init_40 : I64 := (← fixedGetI64 out_deg v)
        let mut ov : I64 := __init_40
        if ((ov < (0 : I64)) || (ov > (3 : I64))) then do
          return LoopStep.ret ((Int64.ofInt i64MaxInt), ap)
        let __asgn_41 : OdinBool := true
        let __idx_42 : I64 := ov
        let __set_43 : Vector OdinBool 4 := (← fixedSetI64 seen __idx_42 __asgn_41)
        seen := __set_43
        let __marg_44 : I64 := sum
        let __mcall_45 := (← ambi_cubic_moment ap ov ((3 : I64) - ov))
        ap := __mcall_45.2
        let __marg_46 : I64 := __mcall_45.1
        let __asgn_47 : I64 := (← uop_sat_add __marg_44 __marg_46)
        sum := __asgn_47
        return LoopStep.cont (ap, seen, sum)) v (some ap, seen, sum) =
      .ok (.cont (some ap, seen.set d.toInt.toNat true (by omega),
        Int64.ofInt (satAddInt sum.toInt (cubicMomentSpec ap d ((3 : I64) - d)).toInt))) := by
    intro v d seen sum hfg hd hsnn
    have hb : (decide (d < (0 : I64)) || decide (d > (3 : I64))) = false :=
      Bool.eq_false_iff.mpr (fun h => hd ((i64_out_of_range_0_3 _).mp h))
    have hc_nn := cubicMomentSpec_nonneg ap hap d ((3 : I64) - d)
    dsimp only
    rw [hfg]; simp only [hb, Bool.false_eq_true, ↓reduceIte, hset_ok seen d hd,
      (ambi_quad_and_cubic_moment_exact ap d ((3 : I64) - d)).2.1,
      uop_sat_add_nonneg sum _ hsnn hc_nn, result_bind_ok, result_pure]
  have hstep_bad : ∀ (v : I64) (d : I64) (seen : Vector OdinBool 4) (sum : I64)
      (hfg : fixedGetI64 out_deg v = .ok d) (hd : d.toInt < 0 ∨ d.toInt > 3),
      (fun (v : I64) (__bst_39 : Option Ambi_Edge_Profile × Vector OdinBool 4 × I64) => do
        let (__bst_39_ap, __bst_39_seen, __bst_39_sum) := __bst_39
        let mut ap : Option Ambi_Edge_Profile := __bst_39_ap
        let mut seen : Vector OdinBool 4 := __bst_39_seen
        let mut sum : I64 := __bst_39_sum
        let __init_40 : I64 := (← fixedGetI64 out_deg v)
        let mut ov : I64 := __init_40
        if ((ov < (0 : I64)) || (ov > (3 : I64))) then do
          return LoopStep.ret ((Int64.ofInt i64MaxInt), ap)
        let __asgn_41 : OdinBool := true
        let __idx_42 : I64 := ov
        let __set_43 : Vector OdinBool 4 := (← fixedSetI64 seen __idx_42 __asgn_41)
        seen := __set_43
        let __marg_44 : I64 := sum
        let __mcall_45 := (← ambi_cubic_moment ap ov ((3 : I64) - ov))
        ap := __mcall_45.2
        let __marg_46 : I64 := __mcall_45.1
        let __asgn_47 : I64 := (← uop_sat_add __marg_44 __marg_46)
        sum := __asgn_47
        return LoopStep.cont (ap, seen, sum)) v (some ap, seen, sum) =
      .ok (.ret (Int64.ofInt i64MaxInt, some ap)) := by
    intro v d seen sum hfg hd
    have hb : (decide (d < (0 : I64)) || decide (d > (3 : I64))) = true := (i64_out_of_range_0_3 _).mpr hd
    dsimp only
    rw [hfg]; simp only [hb, ↓reduceIte, result_bind_ok, result_pure]
  by_cases hd0 : out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 3
  · rw [rangeLoop_0_4_ret0 (hstep_bad 0 out_deg[0] _ 0 hfg0 hd0)]
    have hdisj : out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 3 ∨ out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 3 ∨
        out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 3 ∨ out_deg[3].toInt < 0 ∨ out_deg[3].toInt > 3 ∨
        out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt + out_deg[3].toInt ≠ 6 := by omega
    simp only [hdisj, ↓reduceIte, result_bind_ok, result_pure]
  · have hc0_nn := cubicMomentSpec_nonneg ap hap out_deg[0] ((3 : I64) - out_deg[0])
    have hc0_le := i64_toInt_le_max (cubicMomentSpec ap out_deg[0] ((3 : I64) - out_deg[0]))
    have h0_to : (0 : I64).toInt = 0 := by decide
    have hs0 : satAddInt (0 : I64).toInt (cubicMomentSpec ap out_deg[0] ((3 : I64) - out_deg[0])).toInt =
        (cubicMomentSpec ap out_deg[0] ((3 : I64) - out_deg[0])).toInt := by
      rw [h0_to, satAddInt_zero_left hc0_nn hc0_le]
    have hloop0 := hstep_ok 0 out_deg[0] (Vector.replicate 4 false) 0 hfg0 hd0 (by omega)
    rw [hs0, int64_ofInt_toInt] at hloop0
    by_cases hd1 : out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 3
    · rw [rangeLoop_0_4_ret1 hloop0 (hstep_bad 1 out_deg[1] _ _ hfg1 hd1)]
      have hdisj : out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 3 ∨ out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 3 ∨
          out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 3 ∨ out_deg[3].toInt < 0 ∨ out_deg[3].toInt > 3 ∨
          out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt + out_deg[3].toInt ≠ 6 := by omega
      simp only [hdisj, ↓reduceIte, result_bind_ok, result_pure]
    · have hc1_nn := cubicMomentSpec_nonneg ap hap out_deg[1] ((3 : I64) - out_deg[1])
      have ⟨hs01_nn, hs01_le⟩ := satAddInt_bounds hc0_nn hc1_nn
      have hs01_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hs01_le
      let seen1 := (Vector.replicate 4 false).set out_deg[0].toInt.toNat true (by omega)
      have hloop1 := hstep_ok 1 out_deg[1] seen1 (cubicMomentSpec ap out_deg[0] ((3 : I64) - out_deg[0])) hfg1 hd1 hc0_nn
      by_cases hd2 : out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 3
      · rw [rangeLoop_0_4_ret2 hloop0 hloop1 (hstep_bad 2 out_deg[2] _ _ hfg2 hd2)]
        have hdisj : out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 3 ∨ out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 3 ∨
            out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 3 ∨ out_deg[3].toInt < 0 ∨ out_deg[3].toInt > 3 ∨
            out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt + out_deg[3].toInt ≠ 6 := by omega
        simp only [hdisj, ↓reduceIte, result_bind_ok, result_pure]
      · have hc2_nn := cubicMomentSpec_nonneg ap hap out_deg[2] ((3 : I64) - out_deg[2])
        have ⟨hs012_nn, hs012_le⟩ := satAddInt_bounds hs01_nn hc2_nn
        have hs012_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hs012_le
        let seen2 := seen1.set out_deg[1].toInt.toNat true (by omega)
        have hloop2 := hstep_ok 2 out_deg[2] seen2 _ hfg2 hd2 (by rw [hs01_to]; exact hs01_nn)
        rw [hs01_to] at hloop2
        by_cases hd3 : out_deg[3].toInt < 0 ∨ out_deg[3].toInt > 3
        · rw [rangeLoop_0_4_ret3 hloop0 hloop1 hloop2 (hstep_bad 3 out_deg[3] _ _ hfg3 hd3)]
          have hdisj : out_deg[0].toInt < 0 ∨ out_deg[0].toInt > 3 ∨ out_deg[1].toInt < 0 ∨ out_deg[1].toInt > 3 ∨
              out_deg[2].toInt < 0 ∨ out_deg[2].toInt > 3 ∨ out_deg[3].toInt < 0 ∨ out_deg[3].toInt > 3 ∨
              out_deg[0].toInt + out_deg[1].toInt + out_deg[2].toInt + out_deg[3].toInt ≠ 6 := by omega
          simp only [hdisj, ↓reduceIte, result_bind_ok, result_pure]
        · have hc3_nn := cubicMomentSpec_nonneg ap hap out_deg[3] ((3 : I64) - out_deg[3])
          let seen3 := seen2.set out_deg[2].toInt.toNat true (by omega)
          have hloop3 := hstep_ok 3 out_deg[3] seen3 _ hfg3 hd3 (by rw [hs012_to]; exact hs012_nn)
          rw [hs012_to] at hloop3
          rw [rangeLoop_0_4_cont hloop0 hloop1 hloop2 hloop3]
          have ⟨hsum_nn, hsum_le⟩ := satAddInt_bounds hs012_nn hc3_nn
          exact k4_deg_sum_branch ap out_deg hd0 hd1 hd2 hd3 _ _
            (ambi_k4_post_loop_exact ap hap out_deg _ hsum_nn hsum_le hd0 hd1 hd2 hd3)

/-- Non-negativity, pointwise monotonicity, 3-comparator sorting network soundness, peeling tightening,
and `c3_sum` tightening of `ambi_k4_bound`. -/
theorem ambi_k4_bound_nonneg_monotone_and_c3_cap
    (a b : Ambi_Edge_Profile) (ha : NonNegAmbiProfile a) (hle : AmbiProfileLe a b)
    (out_deg : Vector I64 4) :
    0 ≤ ambiK4BoundSpec a out_deg ∧
    ambiK4BoundSpec a out_deg ≤ i64MaxInt ∧
    ambiK4BoundSpec a out_deg ≤ ambiK4BoundSpec b out_deg ∧
    (a.pmax = 1 → a.is_antisym = true → out_deg = #v[3, 2, 1, 0] →
      ambiK4BoundSpec a out_deg ≤ a.c3_sum.toInt) ∧
    (∀ x y z : Int, (sort3Desc x y z).1 ≥ (sort3Desc x y z).2.1 ∧ (sort3Desc x y z).2.1 ≥ (sort3Desc x y z).2.2) := by
  have hc0a := cubicMomentSpec_nonneg a ha out_deg[0] ((3 : I64) - out_deg[0])
  have hc1a := cubicMomentSpec_nonneg a ha out_deg[1] ((3 : I64) - out_deg[1])
  have hc2a := cubicMomentSpec_nonneg a ha out_deg[2] ((3 : I64) - out_deg[2])
  have hc3a := cubicMomentSpec_nonneg a ha out_deg[3] ((3 : I64) - out_deg[3])
  have ⟨hs01a, _⟩ := satAddInt_bounds hc0a hc1a
  have ⟨hs012a, _⟩ := satAddInt_bounds hs01a hc2a
  have ⟨hsuma, _⟩ := satAddInt_bounds hs012a hc3a
  have hpma : 0 ≤ effPmax a := by unfold effPmax; omega
  have ⟨hpm2a, _⟩ := satMulInt_bounds hpma hpma
  have ⟨hpm3a, _⟩ := satMulInt_bounds hpm2a hpma
  have ⟨hcapa0, hcapam⟩ := satMulInt_bounds hpm3a hsuma
  have ⟨hdea0, _⟩ := k4DupExcSpec_bounds a ha
  have ⟨hpeela0, hpeelam⟩ := satAddInt_bounds hsuma hdea0
  have hc3_nn : 0 ≤ a.c3_sum.toInt := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc3_m : a.c3_sum.toInt ≤ i64MaxInt := i64_toInt_le_max a.c3_sum
  refine ⟨?_, ?_, ?_, ?_, fun x y z => ⟨(sort3Desc_props x y z).1, (sort3Desc_props x y z).2.1⟩⟩
  · unfold ambiK4BoundSpec; dsimp only
    split
    · unfold i64MaxInt; omega
    · split <;> (split <;> omega)
  · unfold ambiK4BoundSpec; dsimp only
    split
    · exact Int.le_refl _
    · split <;> (split <;> omega)
  · unfold ambiK4BoundSpec; dsimp only
    have hpmeq : effPmax a = effPmax b := by unfold effPmax; rw [hle.2.2.1]
    have hc0le := cubicMomentSpec_mono hle out_deg[0] ((3 : I64) - out_deg[0])
    have hc1le := cubicMomentSpec_mono hle out_deg[1] ((3 : I64) - out_deg[1])
    have hc2le := cubicMomentSpec_mono hle out_deg[2] ((3 : I64) - out_deg[2])
    have hc3le := cubicMomentSpec_mono hle out_deg[3] ((3 : I64) - out_deg[3])
    have hsumle := satAddInt_mono (satAddInt_mono (satAddInt_mono hc0le hc1le) hc2le) hc3le
    have hc3le : a.c3_sum.toInt ≤ b.c3_sum.toInt := hle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdele := k4DupExcSpec_mono a b ha hle
    have hpeelle := satAddInt_mono hsumle hdele
    split
    · exact Int.le_refl _
    · rw [hle.2.2.1, hle.2.1]
      generalize hsumA : satAddInt (satAddInt (satAddInt (cubicMomentSpec a out_deg[0] ((3 : I64) - out_deg[0])).toInt
          (cubicMomentSpec a out_deg[1] ((3 : I64) - out_deg[1])).toInt)
          (cubicMomentSpec a out_deg[2] ((3 : I64) - out_deg[2])).toInt)
          (cubicMomentSpec a out_deg[3] ((3 : I64) - out_deg[3])).toInt = sumA at hsuma hsumle hpeelle ⊢
      generalize hsumB : satAddInt (satAddInt (satAddInt (cubicMomentSpec b out_deg[0] ((3 : I64) - out_deg[0])).toInt
          (cubicMomentSpec b out_deg[1] ((3 : I64) - out_deg[1])).toInt)
          (cubicMomentSpec b out_deg[2] ((3 : I64) - out_deg[2])).toInt)
          (cubicMomentSpec b out_deg[3] ((3 : I64) - out_deg[3])).toInt = sumB at hsumle hpeelle ⊢
      have hcaple : satMulInt (satMulInt (satMulInt (effPmax a) (effPmax a)) (effPmax a)) sumA ≤
          satMulInt (satMulInt (satMulInt (effPmax b) (effPmax b)) (effPmax b)) sumB :=
        satMulInt_mono hpm3a hsuma (by rw [hpmeq]; exact Int.le_refl _) hsumle
      generalize hcapA : satMulInt (satMulInt (satMulInt (effPmax a) (effPmax a)) (effPmax a)) sumA = capA at hcaple ⊢
      generalize hcapB : satMulInt (satMulInt (satMulInt (effPmax b) (effPmax b)) (effPmax b)) sumB = capB at hcaple ⊢
      generalize hpeelA : satAddInt sumA (k4DupExcSpec a) = peelA at hpeelle ⊢
      generalize hpeelB : satAddInt sumB (k4DupExcSpec b) = peelB at hpeelle ⊢
      generalize hstrict : ((out_deg[0] == 0 || out_deg[1] == 0 || out_deg[2] == 0 || out_deg[3] == 0) &&
          (out_deg[0] == 1 || out_deg[1] == 1 || out_deg[2] == 1 || out_deg[3] == 1) &&
          (out_deg[0] == 2 || out_deg[1] == 2 || out_deg[2] == 2 || out_deg[3] == 2) &&
          (out_deg[0] == 3 || out_deg[1] == 3 || out_deg[2] == 3 || out_deg[3] == 3)) = isStrict
      have hcap1le :
          (if b.pmax.toInt > 1 ∧ isStrict = true then min capA peelA else capA) ≤
          (if b.pmax.toInt > 1 ∧ isStrict = true then min capB peelB else capB) := by
        split
        · exact int_min_le_min hcaple hpeelle
        · exact hcaple
      split
      · exact int_min_le_min hc3le hcap1le
      · exact hcap1le
  · intro hp1 hasym hdeg
    subst hdeg
    unfold ambiK4BoundSpec
    simp [hp1, hasym]
    omega

/-! ### Part 5: `ambi_c4_rot_bound` & `ambi_c4_bound` exactness, cyclic invariance & monotonicity -/

private theorem c4Sub1At_nonneg (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (p q r : Nat) : 0 ≤ c4Sub1At ap p q r := by
  unfold c4Sub1At
  split
  · split
    · split
      · exact hap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p q r ‹_› ‹_› ‹_›
      · exact Int.le_refl _
    · exact Int.le_refl _
  · exact Int.le_refl _

private theorem c4Case2At_nonneg (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (p q s2 s3 : Nat) : 0 ≤ c4Case2At ap p q s2 s3 := by
  unfold c4Case2At
  split
  · split
    · split
      · split
        · exact hap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p q s2 s3 ‹_› ‹_› ‹_› ‹_›
        · exact Int.le_refl _
      · exact Int.le_refl _
    · exact Int.le_refl _
  · exact Int.le_refl _

private theorem ambiC4RotBoundSpec_nonneg (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (s0 s1 s2 s3 : I64) :
    0 ≤ ambiC4RotBoundSpec ap s0 s1 s2 s3 ∧ ambiC4RotBoundSpec ap s0 s1 s2 s3 ≤ i64MaxInt := by
  unfold ambiC4RotBoundSpec
  have h1 := c4Sub1At_nonneg ap hap (flipBit (dirBit s0)) (flipBit (dirBit s3)) (dirBit s1)
  have h2 := c4Sub1At_nonneg ap hap (dirBit s3) (dirBit s0) (flipBit (dirBit s2))
  have h3 := c4Case2At_nonneg ap hap (flipBit (dirBit s0)) (flipBit (dirBit s3)) (dirBit s1) (dirBit s2)
  have h4 := c4Case2At_nonneg ap hap (dirBit s3) (dirBit s0) (flipBit (dirBit s2)) (flipBit (dirBit s1))
  have ⟨h12_nn, _⟩ := satAddInt_bounds h1 h2
  exact satAddInt_bounds h12_nn (int_le_min h3 h4)

private theorem fixedGetI64_bin {α : Type} (v : Vector α 2) (x : I64) (hx : x = 0 ∨ x = 1) :
    fixedGetI64 v x = .ok (v[dirBit x]'(by unfold dirBit; rcases hx with rfl | rfl <;> decide)) := by
  rcases hx with rfl | rfl
  · unfold fixedGetI64 dirBit; simp [show (0 : I64).toInt = 0 by decide]
  · unfold fixedGetI64 dirBit; simp [show (1 : I64).toInt = 1 by decide]

private theorem fixedGetI64_flip_bin {α : Type} (v : Vector α 2) (x : I64) (hx : x = 0 ∨ x = 1) :
    fixedGetI64 v ((1 : I64) - x) = .ok (v[flipBit (dirBit x)]'(by unfold flipBit dirBit; rcases hx with rfl | rfl <;> decide)) := by
  rcases hx with rfl | rfl
  · unfold fixedGetI64 flipBit dirBit; simp [show ((1 : I64) - (0 : I64)).toInt = 1 by decide]
  · unfold fixedGetI64 flipBit dirBit; simp [show ((1 : I64) - (1 : I64)).toInt = 0 by decide]

private theorem c4_dir_check_loop_valid (ap : Option Ambi_Edge_Profile) (s : Vector I64 4)
    (hs : ValidDirVec s) :
    rangeLoop (0 : I64) (4 : I64) ap
      (fun (i : I64) (__bst : Option Ambi_Edge_Profile) => do
        let mut ap : Option Ambi_Edge_Profile := __bst
        if (← (if ((← fixedGetI64 s i) != (0 : I64)) then (do pure ((← fixedGetI64 s i) != (1 : I64))) else pure false)) then do
          return LoopStep.ret ((Int64.ofInt i64MaxInt), ap)
        return LoopStep.cont ap) =
    .ok (.done ap) := by
  have hg0 : fixedGetI64 s (0 : I64) = .ok s[0] := fixedGetI64_ofInt_ok s 0 (by omega) (by unfold i64MaxInt; omega)
  have hg1 : fixedGetI64 s (1 : I64) = .ok s[1] := fixedGetI64_ofInt_ok s 1 (by omega) (by unfold i64MaxInt; omega)
  have hg2 : fixedGetI64 s (2 : I64) = .ok s[2] := fixedGetI64_ofInt_ok s 2 (by omega) (by unfold i64MaxInt; omega)
  have hg3 : fixedGetI64 s (3 : I64) = .ok s[3] := fixedGetI64_ofInt_ok s 3 (by omega) (by unfold i64MaxInt; omega)
  have hstep : ∀ (i d : I64), fixedGetI64 s i = .ok d → (d = 0 ∨ d = 1) →
      (fun (i : I64) (__bst : Option Ambi_Edge_Profile) => (do
        let mut ap : Option Ambi_Edge_Profile := __bst
        if (← (if ((← fixedGetI64 s i) != (0 : I64)) then (do pure ((← fixedGetI64 s i) != (1 : I64))) else pure false)) then do
          return LoopStep.ret ((Int64.ofInt i64MaxInt), ap)
        return LoopStep.cont ap : Result (LoopStep (Option Ambi_Edge_Profile) (I64 × Option Ambi_Edge_Profile)))) i ap =
      .ok (.cont ap) := by
    intro i d hfg hd
    dsimp only
    rw [hfg]
    rcases hd with rfl | rfl <;> simp [result_bind_ok, result_pure]
  exact rangeLoop_0_4_cont (hstep 0 s[0] hg0 hs.1) (hstep 1 s[1] hg1 hs.2.1)
    (hstep 2 s[2] hg2 hs.2.2.1) (hstep 3 s[3] hg3 hs.2.2.2)

private theorem c4_dir_check_loop_invalid (ap : Option Ambi_Edge_Profile) (s : Vector I64 4)
    (hbad : ¬ ValidDirVec s) :
    rangeLoop (0 : I64) (4 : I64) ap
      (fun (i : I64) (__bst : Option Ambi_Edge_Profile) => do
        let mut ap : Option Ambi_Edge_Profile := __bst
        if (← (if ((← fixedGetI64 s i) != (0 : I64)) then (do pure ((← fixedGetI64 s i) != (1 : I64))) else pure false)) then do
          return LoopStep.ret ((Int64.ofInt i64MaxInt), ap)
        return LoopStep.cont ap) =
    .ok (.ret (Int64.ofInt i64MaxInt, ap)) := by
  have hg0 : fixedGetI64 s (0 : I64) = .ok s[0] := fixedGetI64_ofInt_ok s 0 (by omega) (by unfold i64MaxInt; omega)
  have hg1 : fixedGetI64 s (1 : I64) = .ok s[1] := fixedGetI64_ofInt_ok s 1 (by omega) (by unfold i64MaxInt; omega)
  have hg2 : fixedGetI64 s (2 : I64) = .ok s[2] := fixedGetI64_ofInt_ok s 2 (by omega) (by unfold i64MaxInt; omega)
  have hg3 : fixedGetI64 s (3 : I64) = .ok s[3] := fixedGetI64_ofInt_ok s 3 (by omega) (by unfold i64MaxInt; omega)
  have hok : ∀ (i d : I64), fixedGetI64 s i = .ok d → (d = 0 ∨ d = 1) →
      (fun (i : I64) (__bst : Option Ambi_Edge_Profile) => (do
        let mut ap : Option Ambi_Edge_Profile := __bst
        if (← (if ((← fixedGetI64 s i) != (0 : I64)) then (do pure ((← fixedGetI64 s i) != (1 : I64))) else pure false)) then do
          return LoopStep.ret ((Int64.ofInt i64MaxInt), ap)
        return LoopStep.cont ap : Result (LoopStep (Option Ambi_Edge_Profile) (I64 × Option Ambi_Edge_Profile)))) i ap =
      .ok (.cont ap) := by
    intro i d hfg hd; dsimp only; rw [hfg]; rcases hd with rfl | rfl <;> simp [result_bind_ok, result_pure]
  have hret : ∀ (i d : I64), fixedGetI64 s i = .ok d → ¬ (d = 0 ∨ d = 1) →
      (fun (i : I64) (__bst : Option Ambi_Edge_Profile) => (do
        let mut ap : Option Ambi_Edge_Profile := __bst
        if (← (if ((← fixedGetI64 s i) != (0 : I64)) then (do pure ((← fixedGetI64 s i) != (1 : I64))) else pure false)) then do
          return LoopStep.ret ((Int64.ofInt i64MaxInt), ap)
        return LoopStep.cont ap : Result (LoopStep (Option Ambi_Edge_Profile) (I64 × Option Ambi_Edge_Profile)))) i ap =
      .ok (.ret (Int64.ofInt i64MaxInt, ap)) := by
    intro i d hfg hd
    have h0 : (d != (0 : I64)) = true := bne_iff_ne.mpr (fun h => hd (Or.inl h))
    have h1 : (d != (1 : I64)) = true := bne_iff_ne.mpr (fun h => hd (Or.inr h))
    dsimp only; rw [hfg]; simp only [h0, h1, ↓reduceIte, result_bind_ok, result_pure]
  by_cases h0 : s[0] = 0 ∨ s[0] = 1
  · by_cases h1 : s[1] = 0 ∨ s[1] = 1
    · by_cases h2 : s[2] = 0 ∨ s[2] = 1
      · have h3 : ¬ (s[3] = 0 ∨ s[3] = 1) := fun h3 => hbad ⟨h0, h1, h2, h3⟩
        exact rangeLoop_0_4_ret3 (hok 0 s[0] hg0 h0) (hok 1 s[1] hg1 h1) (hok 2 s[2] hg2 h2) (hret 3 s[3] hg3 h3)
      · exact rangeLoop_0_4_ret2 (hok 0 s[0] hg0 h0) (hok 1 s[1] hg1 h1) (hret 2 s[2] hg2 h2)
    · exact rangeLoop_0_4_ret1 (hok 0 s[0] hg0 h0) (hret 1 s[1] hg1 h1)
  · exact rangeLoop_0_4_ret0 (hret 0 s[0] hg0 h0)

private theorem ambi_c4_rot_bound_exact_aux (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (s0 s1 s2 s3 : I64) (h0 : s0 = 0 ∨ s0 = 1) (h1 : s1 = 0 ∨ s1 = 1)
    (h2 : s2 = 0 ∨ s2 = 1) (h3 : s3 = 0 ∨ s3 = 1) :
    ambi_c4_rot_bound (some ap) #v[s0, s1, s2, s3] =
      .ok (Int64.ofInt (ambiC4RotBoundSpec ap s0 s1 s2 s3), some ap) := by
  unfold ambi_c4_rot_bound ambiC4RotBoundSpec
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  rw [c4_dir_check_loop_valid (some ap) #v[s0, s1, s2, s3] ⟨h0, h1, h2, h3⟩]
  simp only [result_bind_ok]
  have hg0 : fixedGetI64 (#v[s0, s1, s2, s3] : Vector I64 4) (0 : I64) = .ok s0 :=
    fixedGetI64_ofInt_ok _ 0 (by omega) (by unfold i64MaxInt; omega)
  have hg1 : fixedGetI64 (#v[s0, s1, s2, s3] : Vector I64 4) (1 : I64) = .ok s1 :=
    fixedGetI64_ofInt_ok _ 1 (by omega) (by unfold i64MaxInt; omega)
  have hg2 : fixedGetI64 (#v[s0, s1, s2, s3] : Vector I64 4) (2 : I64) = .ok s2 :=
    fixedGetI64_ofInt_ok _ 2 (by omega) (by unfold i64MaxInt; omega)
  have hg3 : fixedGetI64 (#v[s0, s1, s2, s3] : Vector I64 4) (3 : I64) = .ok s3 :=
    fixedGetI64_ofInt_ok _ 3 (by omega) (by unfold i64MaxInt; omega)
  simp only [hg0, hg1, hg2, hg3, derefMut, result_bind_ok, result_pure]
  rw [fixedGetI64_flip_bin ap.c4_sub1 s0 h0]; simp only [result_bind_ok]
  rw [fixedGetI64_flip_bin _ s3 h3]; simp only [result_bind_ok]
  rw [fixedGetI64_bin _ s1 h1]; simp only [result_bind_ok]
  rw [fixedGetI64_bin ap.c4_sub1 s3 h3]; simp only [result_bind_ok]
  rw [fixedGetI64_bin _ s0 h0]; simp only [result_bind_ok]
  rw [fixedGetI64_flip_bin _ s2 h2]; simp only [result_bind_ok]
  rw [fixedGetI64_flip_bin ap.c4_case2 s0 h0]; simp only [result_bind_ok]
  rw [fixedGetI64_flip_bin _ s3 h3]; simp only [result_bind_ok]
  rw [fixedGetI64_bin _ s1 h1]; simp only [result_bind_ok]
  rw [fixedGetI64_bin _ s2 h2]; simp only [result_bind_ok]
  rw [fixedGetI64_bin ap.c4_case2 s3 h3]; simp only [result_bind_ok]
  rw [fixedGetI64_bin _ s0 h0]; simp only [result_bind_ok]
  rw [fixedGetI64_flip_bin _ s2 h2]; simp only [result_bind_ok]
  rw [fixedGetI64_flip_bin _ s1 h1]; simp only [result_bind_ok, result_pure, odinMinI64_eq]
  have hp1 : flipBit (dirBit s0) < 2 := by unfold flipBit dirBit; rcases h0 with rfl | rfl <;> decide
  have hq1 : flipBit (dirBit s3) < 2 := by unfold flipBit dirBit; rcases h3 with rfl | rfl <;> decide
  have hb1 : dirBit s1 < 2 := by unfold dirBit; rcases h1 with rfl | rfl <;> decide
  have hb2 : dirBit s2 < 2 := by unfold dirBit; rcases h2 with rfl | rfl <;> decide
  have hp4 : dirBit s3 < 2 := by unfold dirBit; rcases h3 with rfl | rfl <;> decide
  have hq4 : dirBit s0 < 2 := by unfold dirBit; rcases h0 with rfl | rfl <;> decide
  have hr3 : flipBit (dirBit s2) < 2 := by unfold flipBit dirBit; rcases h2 with rfl | rfl <;> decide
  have hr2 : flipBit (dirBit s1) < 2 := by unfold flipBit dirBit; rcases h1 with rfl | rfl <;> decide
  have hsub1a_eq : (((ap.c4_sub1[flipBit (dirBit s0)]'hp1)[flipBit (dirBit s3)]'hq1)[dirBit s1]'hb1).toInt =
      c4Sub1At ap (flipBit (dirBit s0)) (flipBit (dirBit s3)) (dirBit s1) := by
    unfold c4Sub1At; simp [hp1, hq1, hb1]
  have hsub1b_eq : (((ap.c4_sub1[dirBit s3]'hp4)[dirBit s0]'hq4)[flipBit (dirBit s2)]'hr3).toInt =
      c4Sub1At ap (dirBit s3) (dirBit s0) (flipBit (dirBit s2)) := by
    unfold c4Sub1At; simp [hp4, hq4, hr3]
  have hc2b_eq : ((((ap.c4_case2[flipBit (dirBit s0)]'hp1)[flipBit (dirBit s3)]'hq1)[dirBit s1]'hb1)[dirBit s2]'hb2).toInt =
      c4Case2At ap (flipBit (dirBit s0)) (flipBit (dirBit s3)) (dirBit s1) (dirBit s2) := by
    unfold c4Case2At; simp [hp1, hq1, hb1, hb2]
  have hc2d_eq : ((((ap.c4_case2[dirBit s3]'hp4)[dirBit s0]'hq4)[flipBit (dirBit s2)]'hr3)[flipBit (dirBit s1)]'hr2).toInt =
      c4Case2At ap (dirBit s3) (dirBit s0) (flipBit (dirBit s2)) (flipBit (dirBit s1)) := by
    unfold c4Case2At; simp [hp4, hq4, hr3, hr2]
  have hnn_a := c4Sub1At_nonneg ap hap (flipBit (dirBit s0)) (flipBit (dirBit s3)) (dirBit s1)
  have hnn_b := c4Sub1At_nonneg ap hap (dirBit s3) (dirBit s0) (flipBit (dirBit s2))
  have hnn_c := c4Case2At_nonneg ap hap (flipBit (dirBit s0)) (flipBit (dirBit s3)) (dirBit s1) (dirBit s2)
  have hnn_d := c4Case2At_nonneg ap hap (dirBit s3) (dirBit s0) (flipBit (dirBit s2)) (flipBit (dirBit s1))
  rw [uop_sat_add_nonneg _ _ (by rwa [hsub1a_eq]) (by rwa [hsub1b_eq]), hsub1a_eq, hsub1b_eq, hc2b_eq, hc2d_eq]
  simp only [result_bind_ok, result_pure]
  have ⟨hsab_nn, hsab_le⟩ := satAddInt_bounds hnn_a hnn_b
  have hsab_to : (Int64.ofInt (satAddInt (c4Sub1At ap (flipBit (dirBit s0)) (flipBit (dirBit s3)) (dirBit s1))
      (c4Sub1At ap (dirBit s3) (dirBit s0) (flipBit (dirBit s2))))).toInt =
      satAddInt (c4Sub1At ap (flipBit (dirBit s0)) (flipBit (dirBit s3)) (dirBit s1))
        (c4Sub1At ap (dirBit s3) (dirBit s0) (flipBit (dirBit s2))) :=
    int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hsab_le
  have hmin_nn : 0 ≤ min (c4Case2At ap (flipBit (dirBit s0)) (flipBit (dirBit s3)) (dirBit s1) (dirBit s2))
      (c4Case2At ap (dirBit s3) (dirBit s0) (flipBit (dirBit s2)) (flipBit (dirBit s1))) := int_le_min hnn_c hnn_d
  have hmin_le : min (c4Case2At ap (flipBit (dirBit s0)) (flipBit (dirBit s3)) (dirBit s1) (dirBit s2))
      (c4Case2At ap (dirBit s3) (dirBit s0) (flipBit (dirBit s2)) (flipBit (dirBit s1))) ≤ i64MaxInt := by
    have := i64_toInt_le_max ((((ap.c4_case2[flipBit (dirBit s0)]'hp1)[flipBit (dirBit s3)]'hq1)[dirBit s1]'hb1)[dirBit s2]'hb2)
    rw [hc2b_eq] at this; omega
  have hmin_to : (Int64.ofInt (min (c4Case2At ap (flipBit (dirBit s0)) (flipBit (dirBit s3)) (dirBit s1) (dirBit s2))
      (c4Case2At ap (dirBit s3) (dirBit s0) (flipBit (dirBit s2)) (flipBit (dirBit s1))))).toInt =
      min (c4Case2At ap (flipBit (dirBit s0)) (flipBit (dirBit s3)) (dirBit s1) (dirBit s2))
        (c4Case2At ap (dirBit s3) (dirBit s0) (flipBit (dirBit s2)) (flipBit (dirBit s1))) :=
    int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hmin_le
  rw [uop_sat_add_nonneg _ _ (by rw [hsab_to]; exact hsab_nn) (by rw [hmin_to]; exact hmin_nn), hsab_to, hmin_to]
  rfl

/-- Exact closed-form specification, nil-safety, and cyclic-shift invariance of `ambi_c4_bound`
on all valid binary direction vectors `s ∈ {0, 1}⁴` and non-negative profiles. -/
theorem ambi_c4_bound_exact_and_cyclic_invariant
    (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap)
    (s : Vector I64 4) (hs : ValidDirVec s) :
    ambi_c4_bound none s = .ok (Int64.ofInt i64MaxInt, none) ∧
    ambi_c4_bound (some ap) s = .ok (Int64.ofInt (ambiC4BoundSpec ap s), some ap) ∧
    ambi_c4_bound (some ap) (rotDirVec4 s) = ambi_c4_bound (some ap) s := by
  have hexact : ∀ (v : Vector I64 4), ValidDirVec v →
      ambi_c4_bound (some ap) v = .ok (Int64.ofInt (ambiC4BoundSpec ap v), some ap) := by
    intro v ⟨hv0, hv1, hv2, hv3⟩
    unfold ambi_c4_bound ambiC4BoundSpec
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rw [c4_dir_check_loop_valid (some ap) v ⟨hv0, hv1, hv2, hv3⟩]
    simp only [result_bind_ok]
    have hg0 : fixedGetI64 v (0 : I64) = .ok v[0] := fixedGetI64_ofInt_ok v 0 (by omega) (by unfold i64MaxInt; omega)
    have hg1 : fixedGetI64 v (1 : I64) = .ok v[1] := fixedGetI64_ofInt_ok v 1 (by omega) (by unfold i64MaxInt; omega)
    have hg2 : fixedGetI64 v (2 : I64) = .ok v[2] := fixedGetI64_ofInt_ok v 2 (by omega) (by unfold i64MaxInt; omega)
    have hg3 : fixedGetI64 v (3 : I64) = .ok v[3] := fixedGetI64_ofInt_ok v 3 (by omega) (by unfold i64MaxInt; omega)
    have ⟨hr0_nn, hr0_le⟩ := ambiC4RotBoundSpec_nonneg ap hap v[0] v[1] v[2] v[3]
    have ⟨hr1_nn, hr1_le⟩ := ambiC4RotBoundSpec_nonneg ap hap v[1] v[2] v[3] v[0]
    have ⟨hr2_nn, hr2_le⟩ := ambiC4RotBoundSpec_nonneg ap hap v[2] v[3] v[0] v[1]
    have ⟨hr3_nn, hr3_le⟩ := ambiC4RotBoundSpec_nonneg ap hap v[3] v[0] v[1] v[2]
    have hr0_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hr0_le
    have hr1_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hr1_le
    have hr2_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hr2_le
    have hr3_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hr3_le
    have h0_to : (0 : I64).toInt = 0 := by decide
    have ⟨hs01_nn, hs01_le⟩ := satAddInt_bounds hr0_nn hr1_nn
    have hs01_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hs01_le
    have ⟨hs012_nn, hs012_le⟩ := satAddInt_bounds hs01_nn hr2_nn
    have hs012_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hs012_le
    have hstep : ∀ (r a b c d acc : I64),
        fixedGetI64 v r = .ok a →
        fixedGetI64 v ((r + 1) &&& 3) = .ok b →
        fixedGetI64 v ((r + 2) &&& 3) = .ok c →
        fixedGetI64 v ((r + 3) &&& 3) = .ok d →
        (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) → (d = 0 ∨ d = 1) →
        0 ≤ acc.toInt →
        (fun (rot : I64) (__bst_66 : Option Ambi_Edge_Profile × I64) => (do
          let (__bst_66_ap, __bst_66_tot) := __bst_66
          let mut ap : Option Ambi_Edge_Profile := __bst_66_ap
          let mut tot : I64 := __bst_66_tot
          let __init_67 : Vector I64 4 := #v[(← fixedGetI64 v rot), (← fixedGetI64 v ((rot + (1 : I64)) &&& (3 : I64))), (← fixedGetI64 v ((rot + (2 : I64)) &&& (3 : I64))), (← fixedGetI64 v ((rot + (3 : I64)) &&& (3 : I64)))]
          let mut rs : Vector I64 4 := __init_67
          let __marg_68 : I64 := tot
          let __mcall_69 := (← ambi_c4_rot_bound ap rs)
          ap := __mcall_69.2
          let __marg_70 : I64 := __mcall_69.1
          let __asgn_71 : I64 := (← uop_sat_add __marg_68 __marg_70)
          tot := __asgn_71
          return LoopStep.cont (ap, tot) : Result (LoopStep (Option Ambi_Edge_Profile × I64) (I64 × Option Ambi_Edge_Profile)))) r (some ap, acc) =
        (.ok (.cont (some ap, Int64.ofInt (satAddInt acc.toInt (ambiC4RotBoundSpec ap a b c d)))) :
          Result (LoopStep (Option Ambi_Edge_Profile × I64) (I64 × Option Ambi_Edge_Profile))) := by
      intro r a b c d acc hfa hfb hfc hfd ha hb hc hd hacc
      have ⟨hr_nn, hr_le⟩ := ambiC4RotBoundSpec_nonneg ap hap a b c d
      have hr_to := int64_toInt_ofInt_inRange _ (by unfold i64MinInt; omega) hr_le
      dsimp only
      rw [hfa, hfb, hfc, hfd]
      simp only [result_bind_ok]
      rw [ambi_c4_rot_bound_exact_aux ap hap a b c d ha hb hc hd]
      simp only [result_bind_ok]
      rw [uop_sat_add_nonneg acc _ hacc (by rw [hr_to]; exact hr_nn), hr_to]
      rfl
    have hc0 : (((0 : I64) + 1) &&& 3) = 1 ∧ (((0 : I64) + 2) &&& 3) = 2 ∧ (((0 : I64) + 3) &&& 3) = 3 := by decide
    have hc1 : (((1 : I64) + 1) &&& 3) = 2 ∧ (((1 : I64) + 2) &&& 3) = 3 ∧ (((1 : I64) + 3) &&& 3) = 0 := by decide
    have hc2 : (((2 : I64) + 1) &&& 3) = 3 ∧ (((2 : I64) + 2) &&& 3) = 0 ∧ (((2 : I64) + 3) &&& 3) = 1 := by decide
    have hc3 : (((3 : I64) + 1) &&& 3) = 0 ∧ (((3 : I64) + 2) &&& 3) = 1 ∧ (((3 : I64) + 3) &&& 3) = 2 := by decide
    have hloop0 := hstep 0 v[0] v[1] v[2] v[3] 0 hg0 (by rw [hc0.1]; exact hg1) (by rw [hc0.2.1]; exact hg2) (by rw [hc0.2.2]; exact hg3) hv0 hv1 hv2 hv3 (by omega)
    rw [h0_to, satAddInt_zero_left hr0_nn hr0_le] at hloop0
    have hloop1 := hstep 1 v[1] v[2] v[3] v[0] _ hg1 (by rw [hc1.1]; exact hg2) (by rw [hc1.2.1]; exact hg3) (by rw [hc1.2.2]; exact hg0) hv1 hv2 hv3 hv0 (by rw [hr0_to]; exact hr0_nn)
    rw [hr0_to] at hloop1
    have hloop2 := hstep 2 v[2] v[3] v[0] v[1] _ hg2 (by rw [hc2.1]; exact hg3) (by rw [hc2.2.1]; exact hg0) (by rw [hc2.2.2]; exact hg1) hv2 hv3 hv0 hv1 (by rw [hs01_to]; exact hs01_nn)
    rw [hs01_to] at hloop2
    have hloop3 := hstep 3 v[3] v[0] v[1] v[2] _ hg3 (by rw [hc3.1]; exact hg0) (by rw [hc3.2.1]; exact hg1) (by rw [hc3.2.2]; exact hg2) hv3 hv0 hv1 hv2 (by rw [hs012_to]; exact hs012_nn)
    rw [hs012_to] at hloop3
    rw [rangeLoop_0_4_cont hloop0 hloop1 hloop2 hloop3]
    simp only [result_bind_ok, result_pure]
  refine ⟨by unfold ambi_c4_bound; rfl, hexact s hs, ?_⟩
  have hs' : ValidDirVec #v[s[1], s[2], s[3], s[0]] := ⟨hs.2.1, hs.2.2.1, hs.2.2.2, hs.1⟩
  have hcyc : ambiC4BoundSpec ap #v[s[1], s[2], s[3], s[0]] = ambiC4BoundSpec ap s := by
    unfold ambiC4BoundSpec
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    have ⟨hr0, _⟩ := ambiC4RotBoundSpec_nonneg ap hap s[0] s[1] s[2] s[3]
    have ⟨hr1, _⟩ := ambiC4RotBoundSpec_nonneg ap hap s[1] s[2] s[3] s[0]
    have ⟨hr2, _⟩ := ambiC4RotBoundSpec_nonneg ap hap s[2] s[3] s[0] s[1]
    have ⟨hr3, _⟩ := ambiC4RotBoundSpec_nonneg ap hap s[3] s[0] s[1] s[2]
    have ⟨hr12, _⟩ := satAddInt_bounds hr1 hr2
    rw [satAddInt_comm (satAddInt (satAddInt (ambiC4RotBoundSpec ap s[1] s[2] s[3] s[0]) (ambiC4RotBoundSpec ap s[2] s[3] s[0] s[1])) (ambiC4RotBoundSpec ap s[3] s[0] s[1] s[2])) _,
        ← satAddInt_assoc hr0 hr12 hr3, ← satAddInt_assoc hr0 hr1 hr2]
  unfold rotDirVec4
  rw [hexact _ hs', hexact s hs, hcyc]

/-! ### Part 6: `ambi_tri_pair_bound` exactness & symmetry -/

/-- Exact UB-free specification and role-symmetry of `ambi.odin:ambi_tri_pair_bound`. -/
theorem ambi_tri_pair_bound_exact_and_symmetric
    (ap : Option Ambi_Edge_Profile) (r1 r2 : I64) :
    ambi_tri_pair_bound ap r1 r2 = .ok (ambiTriPairBoundSpec ap r1 r2, ap) ∧
    (∀ p, ap = some p →
      (∀ (i j : Nat) (hi : i < 4) (hj : j < 4), (p.tri_pair[i]'hi)[j]'hj = (p.tri_pair[j]'hj)[i]'hi) →
      ambi_tri_pair_bound (some p) r1 r2 = ambi_tri_pair_bound (some p) r2 r1) := by
  have hex : ∀ (q : Option Ambi_Edge_Profile) (a b : I64),
      ambi_tri_pair_bound q a b = .ok (ambiTriPairBoundSpec q a b, q) := by
    intro q a b
    unfold ambi_tri_pair_bound ambiTriPairBoundSpec
    have h0 : (0 : I64).toInt = 0 := by decide
    have h4 : (4 : I64).toInt = 4 := by decide
    cases q with
    | none => simp [result_pure]
    | some p =>
      simp only [Option.isNone_some, Bool.false_or]
      have ha_lt : (a < (0 : I64)) ↔ a.toInt < 0 := by simp [Int64.lt_iff_toInt_lt, h0]
      have ha_ge : (a >= (4 : I64)) ↔ 4 ≤ a.toInt := by simp [Int64.le_iff_toInt_le, h4]
      have hb_lt : (b < (0 : I64)) ↔ b.toInt < 0 := by simp [Int64.lt_iff_toInt_lt, h0]
      have hb_ge : (b >= (4 : I64)) ↔ 4 ≤ b.toInt := by simp [Int64.le_iff_toInt_le, h4]
      by_cases h1 : 0 ≤ a.toInt ∧ a.toInt < 4
      · by_cases h2 : 0 ≤ b.toInt ∧ b.toInt < 4
        · have hf1 : decide (a < (0 : I64)) = false := decide_eq_false (fun h => by have := ha_lt.mp h; omega)
          have hf2 : decide (a >= (4 : I64)) = false := decide_eq_false (fun h => by have := ha_ge.mp h; omega)
          have hf3 : decide (b < (0 : I64)) = false := decide_eq_false (fun h => by have := hb_lt.mp h; omega)
          have hf4 : decide (b >= (4 : I64)) = false := decide_eq_false (fun h => by have := hb_ge.mp h; omega)
          have hna : ¬ (a.toInt < 0) := by omega
          have hnb : ¬ (b.toInt < 0) := by omega
          have hta : a.toInt.toNat < 4 := by omega
          have htb : b.toInt.toNat < 4 := by omega
          have hfa : fixedGetI64 p.tri_pair a = .ok (p.tri_pair[a.toInt.toNat]'hta) := by
            unfold fixedGetI64; simp only [hna, ↓reduceIte, hta, ↓reduceDIte]
          have hfb : fixedGetI64 (p.tri_pair[a.toInt.toNat]'hta) b = .ok ((p.tri_pair[a.toInt.toNat]'hta)[b.toInt.toNat]'htb) := by
            unfold fixedGetI64; simp only [hnb, ↓reduceIte, htb, ↓reduceDIte]
          have hcond_f : ((((false || decide (a < (0 : I64))) || decide (a >= (4 : I64))) || decide (b < (0 : I64))) || decide (b >= (4 : I64))) = false := by
            simp [hf1, hf2, hf3, hf4]
          simp only [hf1, hf2, hf3, hf4, Bool.false_or, Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte,
            derefMut, hfa, hfb, result_bind_ok, result_pure]
          rfl
        · have hbad : (decide (a < (0 : I64)) || decide (a >= (4 : I64)) || decide (b < (0 : I64)) || decide (b >= (4 : I64))) = true := by
            by_cases hb0 : b.toInt < 0
            · simp [hb_lt.mpr hb0]
            · simp [hb_ge.mpr (by omega)]
          simp [hbad, h1, h2, result_pure]
      · have hbad : (decide (a < (0 : I64)) || decide (a >= (4 : I64)) || decide (b < (0 : I64)) || decide (b >= (4 : I64))) = true := by
          by_cases ha0 : a.toInt < 0
          · simp [ha_lt.mpr ha0]
          · simp [ha_ge.mpr (by omega)]
        simp [hbad, h1, result_pure]
  refine ⟨hex ap r1 r2, ?_⟩
  intro p _ hsym
  rw [hex (some p) r1 r2, hex (some p) r2 r1]
  unfold ambiTriPairBoundSpec
  by_cases h1 : 0 ≤ r1.toInt ∧ r1.toInt < 4 <;> by_cases h2 : 0 ≤ r2.toInt ∧ r2.toInt < 4
  · simp only [h1, h2, ↓reduceDIte, Result.ok.injEq, Prod.mk.injEq, and_true]
    exact hsym r1.toInt.toNat r2.toInt.toNat (by omega) (by omega)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-! ### Part 8: Post-fix safety proofs for A1/A2/A3 in patched `ambi.odin` -/

/-- **Post-fix safety for A1/A2 (`ambi_c4_rot_bound` & `ambi_c4_bound`)**:
Both `ambi_c4_rot_bound` and `ambi_c4_bound` handle `none` safely and validate `s[i] ∈ {0, 1}`
before indexing fixed arrays: for ANY `ap` and ANY invalid direction vector `s` (`¬ ValidDirVec s`),
both fail closed cleanly to `.ok (Int64.ofInt i64MaxInt, ap)` with ZERO OOB UB! -/
theorem ambi_c4_invalid_dir_safe_fix (ap : Option Ambi_Edge_Profile) (s : Vector I64 4) :
    ambi_c4_rot_bound none s = .ok (Int64.ofInt i64MaxInt, none) ∧
    (¬ ValidDirVec s →
      ambi_c4_rot_bound ap s = .ok (Int64.ofInt i64MaxInt, ap) ∧
      ambi_c4_bound ap s = .ok (Int64.ofInt i64MaxInt, ap)) := by
  refine ⟨by unfold ambi_c4_rot_bound; rfl, ?_⟩
  intro hbad
  cases ap with
  | none => exact ⟨by unfold ambi_c4_rot_bound; rfl, by unfold ambi_c4_bound; rfl⟩
  | some p =>
    constructor
    · unfold ambi_c4_rot_bound
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [c4_dir_check_loop_invalid (some p) s hbad]; rfl
    · unfold ambi_c4_bound
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [c4_dir_check_loop_invalid (some p) s hbad]; rfl

/-- **Post-fix safety for A3 (degree-sum conservation in `ambi_triangle_bound` & `ambi_k4_bound`)**:
1. For ANY non-negative profile `ap` and ANY `out_deg : Vector I64 3` violating
   `out_deg[0] + out_deg[1] + out_deg[2] = 3` (including impossible `#v[0, 0, 0]`),
   `ambi_triangle_bound (some ap) out_deg = .ok (Int64.ofInt i64MaxInt, some ap)`.
2. For ANY non-negative profile `ap` and ANY `out_deg : Vector I64 4` violating
   `out_deg[0] + out_deg[1] + out_deg[2] + out_deg[3] = 6` (including impossible `#v[0, 0, 0, 0]`),
   `ambi_k4_bound (some ap) out_deg = .ok (Int64.ofInt i64MaxInt, some ap)`. -/
theorem ambi_degree_sum_conservation_fix (ap : Ambi_Edge_Profile) (hap : NonNegAmbiProfile ap) :
    (∀ a b c : I64,
      a.toInt + b.toInt + c.toInt ≠ 3 →
      ambi_triangle_bound (some ap) #v[a, b, c] = .ok (Int64.ofInt i64MaxInt, some ap)) ∧
    (∀ a b c d : I64,
      a.toInt + b.toInt + c.toInt + d.toInt ≠ 6 →
      ambi_k4_bound (some ap) #v[a, b, c, d] = .ok (Int64.ofInt i64MaxInt, some ap)) ∧
    ambi_triangle_bound (some bugWitnessProfile) #v[0, 0, 0] =
      .ok (Int64.ofInt i64MaxInt, some bugWitnessProfile) ∧
    ambi_k4_bound (some bugWitnessProfile) #v[0, 0, 0, 0] =
      .ok (Int64.ofInt i64MaxInt, some bugWitnessProfile) := by
  have htri : ∀ p : Ambi_Edge_Profile, NonNegAmbiProfile p →
      ∀ a b c : I64,
        a.toInt + b.toInt + c.toInt ≠ 3 →
        ambi_triangle_bound (some p) #v[a, b, c] = .ok (Int64.ofInt i64MaxInt, some p) := by
    intro p hp a b c hne
    rw [(ambi_triangle_bound_exact_and_nil p hp #v[a, b, c]).2]
    unfold ambiTriangleBoundSpec
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    have hdisj : a.toInt < 0 ∨ a.toInt > 2 ∨ b.toInt < 0 ∨
        b.toInt > 2 ∨ c.toInt < 0 ∨ c.toInt > 2 ∨
        a.toInt + b.toInt + c.toInt ≠ 3 := by omega
    simp only [hdisj, ↓reduceIte]
  have hk4 : ∀ p : Ambi_Edge_Profile, NonNegAmbiProfile p →
      ∀ a b c d : I64,
        a.toInt + b.toInt + c.toInt + d.toInt ≠ 6 →
        ambi_k4_bound (some p) #v[a, b, c, d] = .ok (Int64.ofInt i64MaxInt, some p) := by
    intro p hp a b c d hne
    rw [(ambi_k4_bound_exact_and_nil p hp #v[a, b, c, d]).2]
    unfold ambiK4BoundSpec
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    have hdisj : a.toInt < 0 ∨ a.toInt > 3 ∨ b.toInt < 0 ∨ b.toInt > 3 ∨
        c.toInt < 0 ∨ c.toInt > 3 ∨ d.toInt < 0 ∨ d.toInt > 3 ∨
        a.toInt + b.toInt + c.toInt + d.toInt ≠ 6 := by omega
    simp only [hdisj, ↓reduceIte]
  have hnn : NonNegAmbiProfile bugWitnessProfile := by
    unfold NonNegAmbiProfile bugWitnessProfile
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
            by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
            by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q r hp hq hr; simp [Vector.getElem_replicate]
    · intro p q s2 s3 hp hq hs2 hs3; simp [Vector.getElem_replicate]
    · intro r1 r2 h1 h2; simp [Vector.getElem_replicate]
    · intro p q hp hq; simp [Vector.getElem_replicate]
    · intro p q t hp hq ht; simp [Vector.getElem_replicate]
  exact ⟨htri ap hap, hk4 ap hap,
    htri bugWitnessProfile hnn 0 0 0 (by decide),
    hk4 bugWitnessProfile hnn 0 0 0 0 (by decide)⟩

end TinyQueryVerified.Stage30AmbiProof
