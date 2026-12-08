import TinyQueryVerified.Stage1.EvalCmpCaptured
import TinyQueryVerified.Stage1.EvalCmpSpec
import LeadinTheory

namespace TinyQueryVerified.Stage1.EvalCmpProof

open LeadinTrusted
open TinyQueryVerified.Stage1.EvalCmpCaptured
open TinyQueryVerified.Stage1.EvalCmpSpec

private theorem cmp_ord_no_ub (ord : I64) (k : uop_Expr_Kind) :
    ∃ t : Tri,
      (let __sw_12 : uop_Expr_Kind := k
      if __sw_12 == uop_Expr_Kind.EQ then pure (if ord == 0 then Tri.TRUE else Tri.FALSE)
      else if __sw_12 == uop_Expr_Kind.NE then pure (if ord != 0 then Tri.TRUE else Tri.FALSE)
      else if __sw_12 == uop_Expr_Kind.LT then pure (if ord < 0 then Tri.TRUE else Tri.FALSE)
      else if __sw_12 == uop_Expr_Kind.GT then pure (if ord > 0 then Tri.TRUE else Tri.FALSE)
      else if __sw_12 == uop_Expr_Kind.LE then pure (if ord <= 0 then Tri.TRUE else Tri.FALSE)
      else if __sw_12 == uop_Expr_Kind.GE then pure (if ord >= 0 then Tri.TRUE else Tri.FALSE)
      else pure Tri.FALSE) = Result.ok t := by
  cases k <;> exact ⟨_, rfl⟩

theorem cmp_no_ub (l r : Cell) (k : uop_Expr_Kind) :
    ∃ t : Tri, cmp l r k = .ok t := by
  unfold cmp
  cases hl : l.kind <;> cases hr : r.kind <;>
    simp [hl, hr]
  · -- INT, INT
    by_cases h1 : l.i < r.i
    · simp only [h1, ↓reduceIte]; cases k <;> exact ⟨_, rfl⟩
    · by_cases h2 : l.i > r.i
      · simp only [h1, h2, ↓reduceIte]; cases k <;> exact ⟨_, rfl⟩
      · simp only [h1, h2, ↓reduceIte]; cases k <;> exact ⟨_, rfl⟩
  · -- INT, FLOAT
    by_cases hnan : odinFloatIsNaN (i64ToF64 l.i) = true ∨ odinFloatIsNaN r.f = true
    · simp only [hnan, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hnan, ↓reduceIte]
      by_cases h1 : i64ToF64 l.i < r.f
      · simp only [h1, ↓reduceIte]; cases k <;> exact ⟨_, rfl⟩
      · by_cases h2 : i64ToF64 l.i > r.f
        · simp only [h1, h2, ↓reduceIte]; cases k <;> exact ⟨_, rfl⟩
        · simp only [h1, h2, ↓reduceIte]; cases k <;> exact ⟨_, rfl⟩
  · -- FLOAT, INT
    by_cases hnan : odinFloatIsNaN l.f = true ∨ odinFloatIsNaN (i64ToF64 r.i) = true
    · simp only [hnan, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hnan, ↓reduceIte]
      by_cases h1 : l.f < i64ToF64 r.i
      · simp only [h1, ↓reduceIte]; cases k <;> exact ⟨_, rfl⟩
      · by_cases h2 : l.f > i64ToF64 r.i
        · simp only [h1, h2, ↓reduceIte]; cases k <;> exact ⟨_, rfl⟩
        · simp only [h1, h2, ↓reduceIte]; cases k <;> exact ⟨_, rfl⟩
  · -- FLOAT, FLOAT
    by_cases hnan : odinFloatIsNaN l.f = true ∨ odinFloatIsNaN r.f = true
    · simp only [hnan, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hnan, ↓reduceIte]
      by_cases h1 : l.f < r.f
      · simp only [h1, ↓reduceIte]; cases k <;> exact ⟨_, rfl⟩
      · by_cases h2 : l.f > r.f
        · simp only [h1, h2, ↓reduceIte]; cases k <;> exact ⟨_, rfl⟩
        · simp only [h1, h2, ↓reduceIte]; cases k <;> exact ⟨_, rfl⟩
  · -- BOOL, BOOL
    by_cases hk : k ≠ .EQ ∧ k ≠ .NE
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      cases k <;> exact ⟨_, rfl⟩
  · -- STRING, STRING
    cases k <;> exact ⟨_, rfl⟩

theorem cmp_null_left (r : Cell) (k : uop_Expr_Kind) :
    cmp nullCell r k = .ok .UNKNOWN := by
  unfold cmp nullCell
  simp

theorem cmp_null_right (l : Cell) (k : uop_Expr_Kind) :
    cmp l nullCell k = .ok .UNKNOWN := by
  unfold cmp nullCell
  cases l.kind <;> simp

private theorem int_lt_gt_trichotomy (a b : I64) :
    (a < b → ¬(a > b) ∧ a != b ∧ ¬(a == b) ∧ a ≤ b ∧ ¬(a ≥ b)) := by
  intro hlt
  have hlti : a.toInt < b.toInt := Int64.lt_iff_toInt_lt.mp hlt
  have h1 : ¬(a > b) := by
    intro hgt
    have := Int64.lt_iff_toInt_lt.mp hgt
    omega
  have h2 : (a == b) = false := by
    by_cases he : a = b
    · subst he; omega
    · simp [he]
  have h3 : (a != b) = true := by simp [bne, h2]
  have hneq : ¬((a == b) = true) := by simp [h2]
  have h4 : a ≤ b := Int64.le_iff_toInt_le.mpr (by omega)
  have h5 : ¬(a ≥ b) := by
    intro hge
    have := Int64.le_iff_toInt_le.mp hge
    omega
  exact ⟨h1, h3, hneq, h4, h5⟩

private theorem int_gt_trichotomy (a b : I64) :
    (a > b → ¬(a < b) ∧ a != b ∧ ¬(a == b) ∧ ¬(a ≤ b) ∧ a ≥ b) := by
  intro hgt
  have hgti : b.toInt < a.toInt := Int64.lt_iff_toInt_lt.mp hgt
  have h1 : ¬(a < b) := by
    intro hlt
    have := Int64.lt_iff_toInt_lt.mp hlt
    omega
  have h2 : (a == b) = false := by
    by_cases he : a = b
    · subst he; omega
    · simp [he]
  have h3 : (a != b) = true := by simp [bne, h2]
  have hneq : ¬((a == b) = true) := by simp [h2]
  have h4 : ¬(a ≤ b) := by
    intro hle
    have := Int64.le_iff_toInt_le.mp hle
    omega
  have h5 : a ≥ b := Int64.le_iff_toInt_le.mpr (by omega)
  exact ⟨h1, h3, hneq, h4, h5⟩

private theorem int_eq_of_not_lt_gt (a b : I64) (h1 : ¬(a < b)) (h2 : ¬(a > b)) :
    a = b := by
  have h1' : ¬(a.toInt < b.toInt) := fun h => h1 (Int64.lt_iff_toInt_lt.mpr h)
  have h2' : ¬(b.toInt < a.toInt) := fun h => h2 (Int64.lt_iff_toInt_lt.mpr h)
  exact Int64.toInt_inj.mp (by omega)

theorem cmp_int_matches_spec (a b : I64) (k : uop_Expr_Kind) :
    cmp (intCell a) (intCell b) k = .ok (expectedIntCmp a b k) := by
  unfold cmp intCell expectedIntCmp triOfBool
  by_cases hlt : a < b
  · obtain ⟨hngt, hne, hneq, hle, hnge⟩ := int_lt_gt_trichotomy a b hlt
    cases k <;> simp [hlt, hngt, hne, hneq, hle, hnge]
  · by_cases hgt : a > b
    · obtain ⟨hnlt, hne, hneq, hnle, hge⟩ := int_gt_trichotomy a b hgt
      cases k <;> simp [hnlt, hgt, hne, hneq, hnle, hge]
    · have hab := int_eq_of_not_lt_gt a b hlt hgt
      subst hab
      cases k <;> simp [hlt]

theorem cmp_int_eq (a b : I64) :
    cmp (intCell a) (intCell b) .EQ = .ok (triOfBool (a == b)) :=
  cmp_int_matches_spec a b .EQ

theorem cmp_int_ne (a b : I64) :
    cmp (intCell a) (intCell b) .NE = .ok (triOfBool (a != b)) :=
  cmp_int_matches_spec a b .NE

theorem cmp_int_lt (a b : I64) :
    cmp (intCell a) (intCell b) .LT = .ok (triOfBool (a < b)) :=
  cmp_int_matches_spec a b .LT

theorem cmp_int_gt (a b : I64) :
    cmp (intCell a) (intCell b) .GT = .ok (triOfBool (a > b)) :=
  cmp_int_matches_spec a b .GT

theorem cmp_int_le (a b : I64) :
    cmp (intCell a) (intCell b) .LE = .ok (triOfBool (a ≤ b)) :=
  cmp_int_matches_spec a b .LE

theorem cmp_int_ge (a b : I64) :
    cmp (intCell a) (intCell b) .GE = .ok (triOfBool (a ≥ b)) :=
  cmp_int_matches_spec a b .GE

theorem cmp_int_eq_comm (a b : I64) :
    cmp (intCell a) (intCell b) .EQ = cmp (intCell b) (intCell a) .EQ := by
  rw [cmp_int_eq, cmp_int_eq]
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : ¬(b = a) := fun h => hab h.symm
    have h1 : (a == b) = false := beq_false_of_ne hab
    have h2 : (b == a) = false := beq_false_of_ne hba
    simp [h1, h2]

theorem cmp_int_lt_gt_flip (a b : I64) :
    cmp (intCell a) (intCell b) .LT = cmp (intCell b) (intCell a) .GT := by
  rw [cmp_int_lt, cmp_int_gt]

theorem cmp_bool_eq (a b : OdinBool) :
    cmp (boolCell a) (boolCell b) .EQ = .ok (triOfBool (a == b)) := by
  cases a <;> cases b <;> rfl

theorem cmp_bool_ne (a b : OdinBool) :
    cmp (boolCell a) (boolCell b) .NE = .ok (triOfBool (a != b)) := by
  cases a <;> cases b <;> rfl

theorem cmp_bool_ord_false (a b : OdinBool) :
    cmp (boolCell a) (boolCell b) .LT = .ok .FALSE := by
  cases a <;> cases b <;> rfl

theorem cmp_int_bool_mismatch (a : I64) (b : OdinBool) (k : uop_Expr_Kind) :
    cmp (intCell a) (boolCell b) k = .ok .FALSE := by
  unfold cmp intCell boolCell
  simp

end TinyQueryVerified.Stage1.EvalCmpProof
