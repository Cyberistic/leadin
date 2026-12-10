import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import LeadinTrusted.OdinIR
import TinyQueryVerified.Stage8.LikePrefixIRCaptured

namespace TinyQueryVerified.Stage8.LikePrefixIRSpec

open LeadinTrusted

def liftStrBoolResult (r : Result (OdinString × OdinBool)) (h : SepHeap) : Result (IRVal × SepHeap) := do let p ← r; pure (.vTuple (.vSlice p.1) (.vBool p.2), h)

end TinyQueryVerified.Stage8.LikePrefixIRSpec
