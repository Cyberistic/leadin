import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import LeadinTrusted.OdinIR
import LeadinTrusted.IEEE754
import TinyQueryVerified.Stage7.IEEE754IRCaptured

namespace TinyQueryVerified.Stage7.IEEE754IRSpec

open LeadinTrusted

/-- Lift a boolean result to an IR result, preserving the heap. -/
def liftBoolResult (r : Result OdinBool) (h : SepHeap) : Result (IRVal × SepHeap) :=
  do
    let b ← r
    pure (.vBool b, h)

/-- Lift a `U64` result to an IR result, preserving the heap. -/
def liftU64Result (r : Result U64) (h : SepHeap) : Result (IRVal × SepHeap) :=
  do
    let v ← r
    pure (.vU64 v, h)

end TinyQueryVerified.Stage7.IEEE754IRSpec
