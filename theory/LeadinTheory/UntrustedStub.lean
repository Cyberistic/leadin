import LeadinTrusted.Semantics

/-!
Untrusted theory helper definitions (adversarial test target — NEVER allowed
in verified theorem statements).
-/
namespace LeadinTheory

def untrustedZeroPred (x : LeadinTrusted.I64) : Prop := x = 0

end LeadinTheory
