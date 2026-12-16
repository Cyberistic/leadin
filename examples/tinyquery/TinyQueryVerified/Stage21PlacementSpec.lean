import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21PlacementCaptured

open LeadinTrusted
open TinyQueryVerified.Stage21PlacementCaptured

namespace TinyQueryVerified.Stage21PlacementSpec

/-- Pure mathematical specification of `placement.odin:pulls`:
    a plan pulls into the shared executor iff its graph shape consumes whole columns
    AND either no positive byte ceiling is set (`budget.bytes ≤ 0`) or the plan's
    stated peak fits within the byte ceiling (`stated ≤ budget.bytes`). -/
def pullsSpec (shape : OdinBool) (stated : I64) (budget : uop_Budget) : OdinBool :=
  shape && (decide (budget.bytes.toInt ≤ 0) || decide (stated.toInt ≤ budget.bytes.toInt))

/-- Propositional pull-placement contract. -/
def pullsProp (shape : OdinBool) (stated : I64) (budget : uop_Budget) : Prop :=
  shape = true ∧ (budget.bytes.toInt ≤ 0 ∨ stated.toInt ≤ budget.bytes.toInt)

end TinyQueryVerified.Stage21PlacementSpec
