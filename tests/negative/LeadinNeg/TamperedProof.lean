import LeadinNeg.Captured
import LeadinTheory

namespace LeadinNeg.TamperedProof

theorem id_tampered_type (x : LeadinTrusted.I64) :
    LeadinTheory.untrustedZeroPred x → LeadinNeg.Captured.id_i64 x = .ok x := by
  intro _
  rfl

end LeadinNeg.TamperedProof
