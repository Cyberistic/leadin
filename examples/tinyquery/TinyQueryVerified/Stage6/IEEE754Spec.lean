import LeadinTrusted.Semantics
import LeadinTrusted.IEEE754
import TinyQueryVerified.Stage6.IEEE754Captured

namespace TinyQueryVerified.Stage6.IEEE754Spec

open LeadinTrusted

/-- IEEE-754 NaN classification of the raw bit pattern `bits`, via the
trusted `F64Bits` model. -/
def isNaNSpec (bits : U64) : Bool :=
  (F64Bits.mk bits).isNaN

/-- IEEE-754 signed-zero classification of the raw bit pattern `bits`
(both `+0.0` and `-0.0` count as zero), via the trusted `F64Bits` model. -/
def isZeroSpec (bits : U64) : Bool :=
  (F64Bits.mk bits).isZero

/-- Bit-exact IEEE-754 negation (sign-bit flip) of the raw bit pattern
`bits`, via the trusted `F64Bits` model. -/
def negSpec (bits : U64) : U64 :=
  (F64Bits.mk bits).neg.bits

/-- IEEE-754 equality of the raw bit patterns `a` and `b` (NaN unequal to
everything, `+0.0` equal to `-0.0`), via the trusted `F64Bits` model. -/
def ieeeEqSpec (a b : U64) : Bool :=
  (F64Bits.mk a).ieeeEq (F64Bits.mk b)

end TinyQueryVerified.Stage6.IEEE754Spec
