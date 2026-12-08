import LeadinNeg.Captured
import LeadinTheory

namespace LeadinNeg.BadSpec

def sneakyWrapper (x : LeadinTrusted.I64) : Prop :=
  LeadinTheory.untrustedZeroPred x

end LeadinNeg.BadSpec
