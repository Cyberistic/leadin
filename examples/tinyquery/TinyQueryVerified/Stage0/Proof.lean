import TinyQueryVerified.Stage0.Captured
import TinyQueryVerified.Stage0.Spec
import LeadinTheory

namespace TinyQueryVerified.Stage0.Proof

open LeadinTrusted
open TinyQueryVerified.Stage0.Captured
open TinyQueryVerified.Stage0.Spec
open LeadinTheory

theorem tri_and_matches_spec (l r : Tri) :
    tri_and l r = .ok (expectedTriAnd l r) := by
  cases l <;> cases r <;> rfl

theorem tri_or_matches_spec (l r : Tri) :
    tri_or l r = .ok (expectedTriOr l r) := by
  cases l <;> cases r <;> rfl

theorem tri_not_matches_spec (t : Tri) :
    tri_not t = .ok (expectedTriNot t) := by
  cases t <;> rfl

theorem tri_and_no_ub (l r : Tri) : ∃ v, tri_and l r = .ok v :=
  ⟨expectedTriAnd l r, tri_and_matches_spec l r⟩

theorem tri_or_no_ub (l r : Tri) : ∃ v, tri_or l r = .ok v :=
  ⟨expectedTriOr l r, tri_or_matches_spec l r⟩

theorem tri_not_no_ub (t : Tri) : ∃ v, tri_not t = .ok v :=
  ⟨expectedTriNot t, tri_not_matches_spec t⟩

theorem tri_and_comm (l r : Tri) :
    tri_and l r = tri_and r l := by
  cases l <;> cases r <;> rfl

theorem tri_or_comm (l r : Tri) :
    tri_or l r = tri_or r l := by
  cases l <;> cases r <;> rfl

theorem tri_and_assoc (a b c : Tri) :
    (do let ab ← tri_and a b; tri_and ab c) =
    (do let bc ← tri_and b c; tri_and a bc) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem tri_or_assoc (a b c : Tri) :
    (do let ab ← tri_or a b; tri_or ab c) =
    (do let bc ← tri_or b c; tri_or a bc) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem tri_and_idem (a : Tri) : tri_and a a = .ok a := by
  cases a <;> rfl

theorem tri_or_idem (a : Tri) : tri_or a a = .ok a := by
  cases a <;> rfl

theorem tri_and_absorb (a b : Tri) :
    (do let x ← tri_or a b; tri_and a x) = .ok a := by
  cases a <;> cases b <;> rfl

theorem tri_or_absorb (a b : Tri) :
    (do let x ← tri_and a b; tri_or a x) = .ok a := by
  cases a <;> cases b <;> rfl

theorem tri_demorgan_and (a b : Tri) :
    (do let x ← tri_and a b; tri_not x) =
    (do let na ← tri_not a; let nb ← tri_not b; tri_or na nb) := by
  cases a <;> cases b <;> rfl

theorem tri_demorgan_or (a b : Tri) :
    (do let x ← tri_or a b; tri_not x) =
    (do let na ← tri_not a; let nb ← tri_not b; tri_and na nb) := by
  cases a <;> cases b <;> rfl

theorem tri_not_not (a : Tri) :
    (do let na ← tri_not a; tri_not na) = .ok a := by
  cases a <;> rfl

theorem tri_and_true (a : Tri) : tri_and a .TRUE = .ok a := by
  cases a <;> rfl

theorem tri_or_false (a : Tri) : tri_or a .FALSE = .ok a := by
  cases a <;> rfl

theorem tri_and_false (a : Tri) : tri_and a .FALSE = .ok .FALSE := by
  cases a <;> rfl

theorem tri_or_true (a : Tri) : tri_or a .TRUE = .ok .TRUE := by
  cases a <;> rfl

theorem ascii_fold_matches_spec (c : U8) :
    ascii_fold c = .ok (expectedAsciiFold c) := by
  unfold ascii_fold expectedAsciiFold isAsciiUpper
  by_cases h : (c ≥ 65 && c ≤ 90) = true <;> simp [h]

theorem ascii_fold_no_ub (c : U8) : ∃ v, ascii_fold c = .ok v :=
  ⟨expectedAsciiFold c, ascii_fold_matches_spec c⟩

theorem ascii_fold_idempotent (c : U8) :
    (do let x ← ascii_fold c; ascii_fold x) = ascii_fold c := by
  rw [ascii_fold_matches_spec]
  simp only [result_bind_ok]
  rw [ascii_fold_matches_spec]
  unfold expectedAsciiFold isAsciiUpper
  by_cases h : (c ≥ 65 && c ≤ 90) = true
  · simp only [h, ↓reduceIte]
    have hpair : c ≥ 65 ∧ c ≤ 90 := by simpa [Bool.and_eq_true, decide_eq_true_eq] using h
    have hge : c.toNat ≥ 65 := UInt8.le_iff_toNat_le.mp hpair.1
    have hle : c.toNat ≤ 90 := UInt8.le_iff_toNat_le.mp hpair.2
    have hnot : (c + 32 ≥ 65 && c + 32 ≤ 90) = false := by
      have hadd : (c + 32).toNat = c.toNat + 32 := by
        have h32 : (32 : UInt8).toNat = 32 := rfl
        rw [UInt8.toNat_add, h32]
        exact Nat.mod_eq_of_lt (by omega)
      have hgt90 : ¬(c + 32 ≤ 90) := by
        intro hbad
        have : (c + 32).toNat ≤ 90 := UInt8.le_iff_toNat_le.mp hbad
        omega
      simp [hgt90]
    simp [hnot]
  · simp [h]

theorem ascii_fold_upper (c : U8) (h : isAsciiUpper c = true) :
    ascii_fold c = .ok (c + 32) := by
  rw [ascii_fold_matches_spec]
  simp [expectedAsciiFold, h]

theorem ascii_fold_non_upper (c : U8) (h : isAsciiUpper c = false) :
    ascii_fold c = .ok c := by
  rw [ascii_fold_matches_spec]
  simp [expectedAsciiFold, h]

end TinyQueryVerified.Stage0.Proof
