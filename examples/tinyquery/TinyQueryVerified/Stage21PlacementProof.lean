import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21PlacementCaptured
import TinyQueryVerified.Stage21PlacementSpec

open LeadinTrusted
open TinyQueryVerified.Stage21PlacementCaptured
open TinyQueryVerified.Stage21PlacementSpec

namespace TinyQueryVerified.Stage21PlacementProof

private theorem i64_le_iff (a b : I64) : (a ≤ b) ↔ a.toInt ≤ b.toInt :=
  Int64.le_iff_toInt_le

private theorem decide_i64_le_eq (a b : I64) :
    decide (a ≤ b) = decide (a.toInt ≤ b.toInt) := by
  by_cases h : a.toInt ≤ b.toInt
  · have hle : a ≤ b := (i64_le_iff a b).mpr h
    simp [hle, h]
  · have hnle : ¬ (a ≤ b) := fun hc => h ((i64_le_iff a b).mp hc)
    simp [hnle, h]

/-- Universal exact specification and UB-freedom of `placement.odin:pulls`. -/
theorem pulls_exact (shape : OdinBool) (stated : I64) (budget : uop_Budget) :
    pulls shape stated budget = Result.ok (pullsSpec shape stated budget) := by
  cases shape
  · rfl
  · unfold pulls pullsSpec
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, pure]
    have h0 : (0 : I64).toInt = 0 := by decide
    have h1 : decide (budget.bytes ≤ (0 : I64)) = decide (budget.bytes.toInt ≤ 0) := by
      rw [decide_i64_le_eq, h0]
    have h2 : decide (stated ≤ budget.bytes) = decide (stated.toInt ≤ budget.bytes.toInt) :=
      decide_i64_le_eq stated budget.bytes
    change Result.ok (decide (budget.bytes ≤ (0 : I64)) || decide (stated ≤ budget.bytes)) = _
    rw [h1, h2]

/-- Propositional iff characterization of `pulls`. -/
theorem pulls_iff (shape : OdinBool) (stated : I64) (budget : uop_Budget) :
    pulls shape stated budget = Result.ok true ↔ pullsProp shape stated budget := by
  rw [pulls_exact]
  unfold pullsSpec pullsProp
  constructor
  · intro h
    have hb : (shape && (decide (budget.bytes.toInt ≤ 0) || decide (stated.toInt ≤ budget.bytes.toInt))) = true :=
      Result.ok.inj h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
    exact hb
  · intro h
    congr 1
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact h

/-- Plans whose shape does not consume columns are never pulled, for any stated peak or budget. -/
theorem pulls_false_shape (stated : I64) (budget : uop_Budget) :
    pulls false stated budget = Result.ok false := by
  rfl

/-- Zero or negative `budget.bytes` states no ceiling: `pulls` reduces directly to `shape`. -/
theorem pulls_unlimited_budget (shape : OdinBool) (stated : I64) (budget : uop_Budget)
    (hunlim : budget.bytes.toInt ≤ 0) :
    pulls shape stated budget = Result.ok shape := by
  rw [pulls_exact]
  unfold pullsSpec
  simp [hunlim]

/-- Exact positive-budget boundary: `stated = budget.bytes` pulls; `stated = budget.bytes + 1` pushes. -/
theorem pulls_positive_budget_boundary (stated : I64) (budget : uop_Budget)
    (hpos : 0 < budget.bytes.toInt) :
    (stated.toInt = budget.bytes.toInt → pulls true stated budget = Result.ok true) ∧
    (stated.toInt = budget.bytes.toInt + 1 → pulls true stated budget = Result.ok false) := by
  constructor
  · intro heq
    rw [pulls_iff]
    exact ⟨rfl, Or.inr (by omega)⟩
  · intro hgt
    rw [pulls_exact]
    unfold pullsSpec
    have h1 : ¬ (budget.bytes.toInt ≤ 0) := by omega
    have h2 : ¬ (stated.toInt ≤ budget.bytes.toInt) := by omega
    simp [h1, h2]

/-- Antitonicity in `stated`: lowering the stated memory peak never turns a pull into a push. -/
theorem pulls_antitone_stated (shape : OdinBool) (s1 s2 : I64) (budget : uop_Budget)
    (hle : s1.toInt ≤ s2.toInt)
    (hpull : pulls shape s2 budget = Result.ok true) :
    pulls shape s1 budget = Result.ok true := by
  rw [pulls_iff] at hpull ⊢
  rcases hpull with ⟨hshape, hunlim | hfit⟩
  · exact ⟨hshape, Or.inl hunlim⟩
  · exact ⟨hshape, Or.inr (by omega)⟩

/-- Monotonicity in positive `budget.bytes`: raising a positive memory budget never turns a pull into a push. -/
theorem pulls_monotone_positive_budget (shape : OdinBool) (stated : I64)
    (b1 b2 : uop_Budget)
    (hpos : 0 < b1.bytes.toInt)
    (hle : b1.bytes.toInt ≤ b2.bytes.toInt)
    (hpull : pulls shape stated b1 = Result.ok true) :
    pulls shape stated b2 = Result.ok true := by
  rw [pulls_iff] at hpull ⊢
  rcases hpull with ⟨hshape, hunlim | hfit⟩
  · omega
  · exact ⟨hshape, Or.inr (by omega)⟩

/-- `pulls` depends only on `budget.bytes` and is invariant to `budget.ops`. -/
theorem pulls_ops_independent (shape : OdinBool) (stated : I64) (bytes ops1 ops2 : I64) :
    pulls shape stated { bytes := bytes, ops := ops1 } =
    pulls shape stated { bytes := bytes, ops := ops2 } := by
  rw [pulls_exact, pulls_exact]
  rfl

/-- Subtle boundary behaviors of `pulls`:
    1. Non-monotone across `budget.bytes = 0` (`0` = unlimited pulls `stated = 2`, while `1` pushes).
    2. Negative `budget.bytes = -1` acts as unlimited even at `i64MaxInt`.
    3. Negative `stated = -1` (e.g. from caller signed overflow) bypasses any positive ceiling. -/
theorem pulls_boundary_edge_cases :
    pulls true (2 : I64) { bytes := (0 : I64), ops := (0 : I64) } = Result.ok true ∧
    pulls true (2 : I64) { bytes := (1 : I64), ops := (0 : I64) } = Result.ok false ∧
    pulls true (Int64.ofInt i64MaxInt) { bytes := (-1 : I64), ops := (0 : I64) } = Result.ok true ∧
    pulls true (-1 : I64) { bytes := (1 : I64), ops := (0 : I64) } = Result.ok true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

end TinyQueryVerified.Stage21PlacementProof
