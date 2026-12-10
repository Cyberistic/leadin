import LeadinTrusted.Semantics
import ZkpVerified.PoseidonCaptured

namespace ZkpVerified.PoseidonSpec

open LeadinTrusted

/-- The BabyBear prime `P = 15 * 2^27 + 1 = 2013265921`. -/
def P : Nat := 2013265921

/-- A `U32` word is canonical (a field element) iff its value is `< P`. -/
def isCanon (x : U32) : Prop := x.toNat < P

/-- All four lanes of a state vector are canonical field elements. -/
def isCanon4 (v : Vector U32 4) : Prop :=
  isCanon v[0] ∧ isCanon v[1] ∧ isCanon v[2] ∧ isCanon v[3]

/-- Reference BabyBear addition: `(a + b) % P` on naturals. -/
def bbAddSpec (a b : Nat) : Nat := (a + b) % P

/-- Reference BabyBear subtraction: `(a + P - b % P) % P` on naturals. -/
def bbSubSpec (a b : Nat) : Nat := (a + P - b % P) % P

/-- Reference BabyBear multiplication: `(a * b) % P` on naturals. -/
def bbMulSpec (a b : Nat) : Nat := (a * b) % P

/-- First entry of the first row of the inverse MDS matrix over `F_P`.

The MDS matrix is the circulant matrix with first row `(2, 3, 1, 1)`
(determinant `-35` over `Q`). Its inverse over `Q` is the circulant matrix
with first row `(-4, 3, -11, 17) / 35`. Reducing that row modulo `P`
(giving `35⁻¹` modulo `P`) yields the constants below, satisfying
`M * M⁻¹ ≡ I (mod P)`. -/
def mdsInvC0 : Nat := 517696951

/-- Second entry of the first row of the inverse MDS matrix over `F_P`. -/
def mdsInvC1 : Nat := 115043767

/-- Third entry of the first row of the inverse MDS matrix over `F_P`. -/
def mdsInvC2 : Nat := 920350135

/-- Fourth entry of the first row of the inverse MDS matrix over `F_P`. -/
def mdsInvC3 : Nat := 1323003320

/-- Inverse of the 4×4 circulant MDS linear layer over `F_P`, defined with
the exact mod-`P` inverse coefficients `(mdsInvC0, mdsInvC1, mdsInvC2,
mdsInvC3)`: the inverse matrix is circulant with first row
`(mdsInvC0, mdsInvC1, mdsInvC2, mdsInvC3)`. -/
def mds4Inv (y : Vector U32 4) : Vector U32 4 :=
  #v[
    UInt32.ofNat ((mdsInvC0 * y[0].toNat + mdsInvC1 * y[1].toNat
      + mdsInvC2 * y[2].toNat + mdsInvC3 * y[3].toNat) % P),
    UInt32.ofNat ((mdsInvC3 * y[0].toNat + mdsInvC0 * y[1].toNat
      + mdsInvC1 * y[2].toNat + mdsInvC2 * y[3].toNat) % P),
    UInt32.ofNat ((mdsInvC2 * y[0].toNat + mdsInvC3 * y[1].toNat
      + mdsInvC0 * y[2].toNat + mdsInvC1 * y[3].toNat) % P),
    UInt32.ofNat ((mdsInvC1 * y[0].toNat + mdsInvC2 * y[1].toNat
      + mdsInvC3 * y[2].toNat + mdsInvC0 * y[3].toNat) % P)
  ]

end ZkpVerified.PoseidonSpec
