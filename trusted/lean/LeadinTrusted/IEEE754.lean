import LeadinTrusted.Semantics

/-!
# LeadinTrusted.IEEE754

Bit-exact IEEE-754 binary64 model over raw `UInt64` bit patterns.
Classification (`isNaN`, `isInf`, `isZero`, `isFinite`), the exact
magnitude key, and the IEEE ordering/equality relations are defined
directly on bits, and the core IEEE-754 laws (NaN unordered and
unequal to everything, signed-zero equality, reflexivity away from
NaN, asymmetry/reflexivity failure of `<`, and negation flipping
order are proved outright.
-/

namespace LeadinTrusted

structure F64Bits where
  bits : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace F64Bits

def sign (x : F64Bits) : Bool :=
  ((x.bits >>> (63 : UInt64)) &&& (1 : UInt64)) != (0 : UInt64)

def exp (x : F64Bits) : Nat :=
  ((x.bits >>> (52 : UInt64)) &&& (0x7FF : UInt64)).toNat

def frac (x : F64Bits) : Nat :=
  (x.bits &&& (0x000FFFFFFFFFFFFF : UInt64)).toNat

def isNaN (x : F64Bits) : Bool :=
  x.exp == 2047 && x.frac != 0

def isInf (x : F64Bits) : Bool :=
  x.exp == 2047 && x.frac == 0

def isZero (x : F64Bits) : Bool :=
  x.exp == 0 && x.frac == 0

def isFinite (x : F64Bits) : Bool :=
  x.exp < 2047

def posZero : F64Bits := ⟨0⟩

def negZero : F64Bits := ⟨0x8000000000000000⟩

def posInf : F64Bits := ⟨0x7FF0000000000000⟩

def negInf : F64Bits := ⟨0xFFF0000000000000⟩

def qNaN : F64Bits := ⟨0x7FF8000000000000⟩

/-- Exact IEEE-754 ordering key: magnitude bits with the sign cleared. -/
def mag (x : F64Bits) : Nat :=
  (x.bits &&& (0x7FFFFFFFFFFFFFFF : UInt64)).toNat

def ieeeEq (a b : F64Bits) : Bool :=
  if a.isNaN || b.isNaN then false
  else if a.isZero && b.isZero then true
  else a.bits == b.bits

def ieeeLt (a b : F64Bits) : Bool :=
  if a.isNaN || b.isNaN then false
  else if a.isZero && b.isZero then false
  else match a.sign, b.sign with
    | true, false => true
    | false, true => false
    | false, false => a.mag < b.mag
    | true, true => b.mag < a.mag

def ieeeLe (a b : F64Bits) : Bool :=
  a.ieeeLt b || a.ieeeEq b

def neg (x : F64Bits) : F64Bits :=
  ⟨x.bits ^^^ (0x8000000000000000 : UInt64)⟩

theorem neg_exp (x : F64Bits) : x.neg.exp = x.exp := by
  have hsignLit : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  have hmask : (0x7FF : UInt64).toNat = 2 ^ 11 - 1 := by decide
  unfold exp neg
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_xor,
    hsignLit, hmask]
  show ((x.bits.toNat ^^^ 2 ^ 63) >>> 52) &&& (2 ^ 11 - 1)
      = (x.bits.toNat >>> 52) &&& (2 ^ 11 - 1)
  rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
  have h1 : (2 ^ 63 : Nat) >>> 52 = 2 ^ 11 := by decide
  have h2 : (2 ^ 11 : Nat) &&& (2 ^ 11 - 1) = 0 := by simp
  simp only [h1, h2, Nat.xor_zero]

theorem neg_frac (x : F64Bits) : x.neg.frac = x.frac := by
  have hsignLit : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  have hmask : (0x000FFFFFFFFFFFFF : UInt64).toNat = 2 ^ 52 - 1 := by decide
  unfold frac neg
  simp only [UInt64.toNat_and, UInt64.toNat_xor, hsignLit, hmask]
  show (x.bits.toNat ^^^ 2 ^ 63) &&& (2 ^ 52 - 1)
      = x.bits.toNat &&& (2 ^ 52 - 1)
  rw [Nat.and_xor_distrib_right]
  have h : (2 ^ 63 : Nat) &&& (2 ^ 52 - 1) = 0 := by simp
  rw [h, Nat.xor_zero]

theorem neg_mag (x : F64Bits) : x.neg.mag = x.mag := by
  have hsignLit : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  have hmask : (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 63 - 1 := by decide
  unfold mag neg
  simp only [UInt64.toNat_and, UInt64.toNat_xor, hsignLit, hmask]
  show (x.bits.toNat ^^^ 2 ^ 63) &&& (2 ^ 63 - 1)
      = x.bits.toNat &&& (2 ^ 63 - 1)
  rw [Nat.and_xor_distrib_right]
  have h : (2 ^ 63 : Nat) &&& (2 ^ 63 - 1) = 0 := by simp
  rw [h, Nat.xor_zero]

theorem neg_sign (x : F64Bits) : x.neg.sign = !(x.sign) := by
  have hsignLit : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  have hNat : (((x.bits ^^^ (0x8000000000000000 : UInt64)) >>> (63 : UInt64))
        &&& (1 : UInt64)).toNat
      = (((x.bits >>> (63 : UInt64)) &&& (1 : UInt64)).toNat) ^^^ 1 := by
    simp only [UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_shiftRight,
      hsignLit]
    show ((x.bits.toNat ^^^ 2 ^ 63) >>> 63) &&& 1
        = ((x.bits.toNat >>> 63) &&& 1) ^^^ 1
    rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
    have h1 : (2 ^ 63 : Nat) >>> 63 = 1 := by decide
    simp only [h1]
    simp
  have hs : ((x.bits >>> (63 : UInt64)) &&& (1 : UInt64)).toNat = 0
      ∨ ((x.bits >>> (63 : UInt64)) &&& (1 : UInt64)).toNat = 1 := by
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight]
    show (x.bits.toNat >>> 63) &&& 1 = 0 ∨ (x.bits.toNat >>> 63) &&& 1 = 1
    rw [Nat.and_one_is_mod]
    have hlt := Nat.mod_lt (x.bits.toNat >>> 63) (show 0 < 2 by decide)
    omega
  unfold sign neg
  by_cases h : ((x.bits >>> (63 : UInt64)) &&& (1 : UInt64)) = (0 : UInt64)
  · have hto : ((x.bits >>> (63 : UInt64)) &&& (1 : UInt64)).toNat = 0 := by
      rw [h]; rfl
    have hnegne : (((x.bits ^^^ (0x8000000000000000 : UInt64)) >>> (63 : UInt64))
          &&& (1 : UInt64)) ≠ (0 : UInt64) := by
      intro hz
      have hz2 := congrArg UInt64.toNat hz
      simp only [UInt64.toNat_zero] at hz2
      rw [hNat, hto] at hz2
      simp at hz2
    simp [h, hnegne]
  · have hto : ((x.bits >>> (63 : UInt64)) &&& (1 : UInt64)).toNat = 1 := by
      rcases hs with h0 | h1
      · exfalso; apply h
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_zero]
        exact h0
      · exact h1
    have hnegz : (((x.bits ^^^ (0x8000000000000000 : UInt64)) >>> (63 : UInt64))
          &&& (1 : UInt64)) = (0 : UInt64) := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_zero]
      rw [hNat, hto]
      simp
    simp [h, hnegz]

theorem neg_isNaN (x : F64Bits) : x.neg.isNaN = x.isNaN := by
  simp only [isNaN, neg_exp, neg_frac]

theorem neg_isZero (x : F64Bits) : x.neg.isZero = x.isZero := by
  simp only [isZero, neg_exp, neg_frac]

theorem qNaN_isNaN : qNaN.isNaN = true := by decide

theorem posZero_isZero : posZero.isZero = true := by decide

theorem negZero_isZero : negZero.isZero = true := by decide

theorem ieeeEq_posZero_negZero : posZero.ieeeEq negZero = true := by decide

theorem ieeeEq_nan_left (a b : F64Bits) (h : a.isNaN = true) :
    a.ieeeEq b = false := by
  simp [ieeeEq, h]

theorem ieeeEq_nan_right (a b : F64Bits) (h : b.isNaN = true) :
    a.ieeeEq b = false := by
  simp [ieeeEq, h]

theorem ieeeEq_symm (a b : F64Bits) : a.ieeeEq b = b.ieeeEq a := by
  have hbeq : (a.bits == b.bits) = (b.bits == a.bits) := by
    apply Bool.eq_iff_iff.mpr
    by_cases hbits : a.bits = b.bits
    · simp [hbits]
    · have hb : b.bits ≠ a.bits := fun hb => hbits hb.symm
      simp [beq_iff_eq, hbits, hb]
  cases ha : a.isNaN <;> cases hb : b.isNaN <;>
    cases hza : a.isZero <;> cases hzb : b.isZero <;>
    simp [ieeeEq, ha, hb, hza, hzb, hbeq]

theorem ieeeEq_refl_of_not_nan (a : F64Bits) (h : a.isNaN = false) :
    a.ieeeEq a = true := by
  cases hz : a.isZero <;> simp [ieeeEq, h, hz]

theorem ieeeLt_irrefl (a : F64Bits) : a.ieeeLt a = false := by
  cases hn : a.isNaN <;> cases hz : a.isZero <;> cases hs : a.sign <;>
    simp [ieeeLt, hn, hz, hs]

theorem ieeeLt_asymm (a b : F64Bits) (h : a.ieeeLt b = true) :
    b.ieeeLt a = false := by
  cases hna : a.isNaN <;> cases hnb : b.isNaN <;>
    cases hza : a.isZero <;> cases hzb : b.isZero <;>
    cases hsa : a.sign <;> cases hsb : b.sign <;>
    simp_all [ieeeLt] <;> omega

theorem ieeeLt_nan_left (a b : F64Bits) (h : a.isNaN = true) :
    a.ieeeLt b = false := by
  simp [ieeeLt, h]

theorem ieeeLt_nan_right (a b : F64Bits) (h : b.isNaN = true) :
    a.ieeeLt b = false := by
  simp [ieeeLt, h]

theorem neg_neg (x : F64Bits) : x.neg.neg = x := by
  obtain ⟨b⟩ := x
  have h : (b ^^^ (0x8000000000000000 : UInt64))^^^ (0x8000000000000000 : UInt64) = b := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_xor]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  simp [neg, h]

theorem neg_preserves_isNaN (x : F64Bits) : x.neg.isNaN = x.isNaN :=
  neg_isNaN x

theorem ieeeLt_neg_flip (a b : F64Bits) (ha : a.isNaN = false)
    (hb : b.isNaN = false) :
    a.neg.ieeeLt b.neg = b.ieeeLt a := by
  have hna : a.neg.isNaN = false := by rw [neg_isNaN]; exact ha
  have hnb : b.neg.isNaN = false := by rw [neg_isNaN]; exact hb
  cases hza : a.isZero <;> cases hzb : b.isZero <;>
    cases hsa : a.sign <;> cases hsb : b.sign <;>
    simp [ieeeLt, ha, hb, hna, hnb, hza, hzb, hsa, hsb, neg_sign, neg_isZero,
      neg_mag]

end F64Bits

end LeadinTrusted
