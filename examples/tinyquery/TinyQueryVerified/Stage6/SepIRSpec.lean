import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import LeadinTrusted.OdinIR
import TinyQueryVerified.Stage6.SepIRCaptured

namespace TinyQueryVerified.Stage6.SepIRSpec

open LeadinTrusted

/-- Lift a pointer result to an IR result, preserving the heap. -/
def liftPtrResult (r : Result Ptr) (h : SepHeap) : Result (IRVal × SepHeap) :=
  do
    let p ← r
    pure (.vPtr p, h)

/-- Lift a scalar `U64` result to an IR result, preserving the heap. -/
def liftU64Result (r : Result U64) (h : SepHeap) : Result (IRVal × SepHeap) :=
  do
    let v ← r
    pure (.vU64 v, h)

/-- Lift a heap result to an IR result with a unit value. -/
def liftHeapResult (r : Result SepHeap) : Result (IRVal × SepHeap) :=
  do
    let h' ← r
    pure (.vUnit, h')

end TinyQueryVerified.Stage6.SepIRSpec
