import LeadinTrusted.Semantics
import TinyQueryVerified.Stage1.TinyBoundMaskCaptured

namespace TinyQueryVerified.Stage1.TinyBoundMaskSpec

open LeadinTrusted

def emptyMask : Vector U64 4 := Vector.replicate 4 0

def expectedMaskEmpty (m : Vector U64 4) : OdinBool :=
  (m[0] ||| m[1] ||| m[2] ||| m[3]) == 0

end TinyQueryVerified.Stage1.TinyBoundMaskSpec
