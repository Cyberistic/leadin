import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import LeadinTrusted.OdinIR
import TinyQueryVerified.Stage6.ScalarIRCaptured

namespace TinyQueryVerified.Stage6.ScalarIRSpec

open LeadinTrusted

/-- Lift a scalar `U64` result to an IR result, preserving the heap. -/
def liftU64Result (r : Result U64) (h : SepHeap) : Result (IRVal × SepHeap) :=
  do
    let v ← r
    pure (.vU64 v, h)

end TinyQueryVerified.Stage6.ScalarIRSpec
