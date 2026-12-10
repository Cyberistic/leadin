import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import LeadinTrusted.OdinIR
import LeadinTrusted.IEEE754
import TinyQueryVerified.Stage7.IEEE754IRCaptured
import TinyQueryVerified.Stage7.IEEE754IRSpec

namespace TinyQueryVerified.Stage7.IEEE754IRProof

open LeadinTrusted
open TinyQueryVerified.Stage7.IEEE754IRCaptured
open TinyQueryVerified.Stage7.IEEE754IRSpec

private theorem u64Shr52 (bits : U64) :
    u64Shr bits (52 : U64) = .ok (bits >>> (52 : U64)) := by
  unfold u64Shr
  simp only [show ¬ ((52 : U64).toNat ≥ 64) by decide, ↓reduceIte]

private theorem eval_nanCond {env : IREnv} {h : SepHeap} {name : String}
    {x : U64} (hx : envLookup env name = some (.vU64 x)) :
    evalIRExpr env h
        (.binAndBool
          (.binEqU64
            (.binAndU64 (.binShrU64 (.var name) (.litU64 52)) (.litU64 2047))
            (.litU64 2047))
          (.binNeU64 (.binAndU64 (.var name) (.litU64 4503599627370495))
            (.litU64 0)))
      = .ok (.vBool ((((x >>> (52 : U64)) &&& (2047 : U64)) == (2047 : U64)) &&
          ((x &&& (4503599627370495 : U64)) != (0 : U64)))) := by
  cases hp : (((x >>> (52 : U64)) &&& (2047 : U64)) == (2047 : U64)) <;>
    cases hq : ((x &&& (4503599627370495 : U64)) != (0 : U64)) <;>
    simp [evalIRExpr, hx, u64Shr52, hp, hq]

private theorem eval_zeroCond {env : IREnv} {h : SepHeap}
    {nameA nameB : String} {x y : U64}
    (hx : envLookup env nameA = some (.vU64 x))
    (hy : envLookup env nameB = some (.vU64 y)) :
    evalIRExpr env h
        (.binAndBool
          (.binEqU64 (.binAndU64 (.var nameA) (.litU64 9223372036854775807))
            (.litU64 0))
          (.binEqU64 (.binAndU64 (.var nameB) (.litU64 9223372036854775807))
            (.litU64 0)))
      = .ok (.vBool (((x &&& (9223372036854775807 : U64)) == (0 : U64)) &&
          ((y &&& (9223372036854775807 : U64)) == (0 : U64)))) := by
  cases hp : ((x &&& (9223372036854775807 : U64)) == (0 : U64)) <;>
    cases hq : ((y &&& (9223372036854775807 : U64)) == (0 : U64)) <;>
    simp [evalIRExpr, hx, hy, hp, hq]

private theorem isNaN_expr (bits : U64) :
    ((((bits >>> (52 : U64)) &&& (2047 : U64)) == (2047 : U64)) &&
      ((bits &&& (4503599627370495 : U64)) != (0 : U64)))
      = (F64Bits.mk bits).isNaN := by
  unfold F64Bits.isNaN F64Bits.exp F64Bits.frac
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simpa using congrArg UInt64.toNat h1
    · intro hz
      apply h2
      apply UInt64.toNat_inj.mp
      simpa using hz
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · apply UInt64.toNat_inj.mp
      simpa using h1
    · intro hz
      apply h2
      simp [hz]

private theorem nat_mod63_iff (n : Nat) :
    n % 2 ^ 63 = 0 ↔ n % 2 ^ 52 = 0 ∧ (n >>> 52) % 2 ^ 11 = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem isZero_expr (bits : U64) :
    ((bits &&& (9223372036854775807 : U64)) == (0 : U64))
      = (F64Bits.mk bits).isZero := by
  unfold F64Bits.isZero F64Bits.exp F64Bits.frac
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, ← UInt64.toNat_inj,
    UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_zero,
    show (2047 : U64).toNat = 2 ^ 11 - 1 by decide,
    show (4503599627370495 : U64).toNat = 2 ^ 52 - 1 by decide,
    show (9223372036854775807 : U64).toNat = 2 ^ 63 - 1 by decide,
    show ((52 : U64).toNat) = 52 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  exact (nat_mod63_iff bits.toNat).trans and_comm

private theorem f64_ieee_eq_matches (a b : U64) :
    f64_ieee_eq a b = .ok ((F64Bits.mk a).ieeeEq (F64Bits.mk b)) := by
  unfold f64_ieee_eq F64Bits.ieeeEq
  simp only [result_bind_ok, u64Shr52, isNaN_expr, isZero_expr]
  cases ha : (F64Bits.mk a).isNaN <;> cases hb : (F64Bits.mk b).isNaN <;>
    cases hza : (F64Bits.mk a).isZero <;> cases hzb : (F64Bits.mk b).isZero <;>
    simp_all

theorem f64_is_nan_ir_correspondence :
    ∀ (bits : U64) (h : SepHeap),
      evalIRProc f64_is_nan_ir [.vU64 bits] h
        = liftBoolResult (f64_is_nan bits) h := by
  intro bits h
  cases h1 : (((bits >>> (52 : U64)) &&& (2047 : U64)) == (2047 : U64)) <;>
    simp [f64_is_nan_ir, f64_is_nan, liftBoolResult, evalIRProc, evalIRStmt,
      evalIRExpr, bindIRParams, envSet, envLookup, u64Shr52, h1]

theorem f64_is_zero_ir_correspondence :
    ∀ (bits : U64) (h : SepHeap),
      evalIRProc f64_is_zero_ir [.vU64 bits] h
        = liftBoolResult (f64_is_zero bits) h := by
  intro bits h
  simp [f64_is_zero_ir, f64_is_zero, liftBoolResult, evalIRProc, evalIRStmt,
    evalIRExpr, bindIRParams, envSet, envLookup]

theorem f64_neg_ir_correspondence :
    ∀ (bits : U64) (h : SepHeap),
      evalIRProc f64_neg_ir [.vU64 bits] h
        = liftU64Result (f64_neg bits) h := by
  intro bits h
  simp [f64_neg_ir, f64_neg, liftU64Result, evalIRProc, evalIRStmt,
    evalIRExpr, bindIRParams, envSet, envLookup]

private theorem f64_ieee_eq_ir_matches_aux (a b : U64) (h : SepHeap) :
    evalIRProc f64_ieee_eq_ir [.vU64 a, .vU64 b] h
      = .ok (.vBool ((F64Bits.mk a).ieeeEq (F64Bits.mk b)), h) := by
  have hlookA :
      envLookup [("b", .vU64 b), ("a", .vU64 a)] "a" = some (.vU64 a) := by
    simp [envLookup]
  have hlookB :
      envLookup [("b", .vU64 b), ("a", .vU64 a)] "b" = some (.vU64 b) := by
    simp [envLookup]
  have hcondA := eval_nanCond (env := [("b", .vU64 b), ("a", .vU64 a)])
    (h := h) (name := "a") (x := a) hlookA
  have hcondB := eval_nanCond (env := [("b", .vU64 b), ("a", .vU64 a)])
    (h := h) (name := "b") (x := b) hlookB
  have hcondZ := eval_zeroCond (env := [("b", .vU64 b), ("a", .vU64 a)])
    (h := h) (nameA := "a") (nameB := "b") (x := a) (y := b) hlookA hlookB
  rw [isNaN_expr a] at hcondA
  rw [isNaN_expr b] at hcondB
  rw [isZero_expr a, isZero_expr b] at hcondZ
  cases ha : (F64Bits.mk a).isNaN <;> cases hb : (F64Bits.mk b).isNaN <;>
    cases hza : (F64Bits.mk a).isZero <;>
    cases hzb : (F64Bits.mk b).isZero <;>
    simp [f64_ieee_eq_ir, evalIRProc, evalIRStmt, bindIRParams, envSet,
      F64Bits.ieeeEq, hcondA, hcondB, hcondZ, hlookA, hlookB,
      ha, hb, hza, hzb]

theorem f64_ieee_eq_ir_correspondence :
    ∀ (a b : U64) (h : SepHeap),
      evalIRProc f64_ieee_eq_ir [.vU64 a, .vU64 b] h
        = liftBoolResult (f64_ieee_eq a b) h := by
  intro a b h
  rw [f64_ieee_eq_ir_matches_aux]
  simp [liftBoolResult, f64_ieee_eq_matches]

theorem f64_ieee_eq_ir_matches_ieee754 :
    ∀ (a b : U64) (h : SepHeap),
      evalIRProc f64_ieee_eq_ir [.vU64 a, .vU64 b] h
        = .ok (.vBool ((F64Bits.mk a).ieeeEq (F64Bits.mk b)), h) := by
  intro a b h
  exact f64_ieee_eq_ir_matches_aux a b h

end TinyQueryVerified.Stage7.IEEE754IRProof
