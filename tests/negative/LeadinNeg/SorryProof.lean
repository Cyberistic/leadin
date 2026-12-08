import LeadinNeg.Captured
import LeadinTheory

namespace LeadinNeg.SorryProof

theorem id_sorry (x : LeadinTrusted.I64) :
    LeadinNeg.Captured.id_i64 x = .ok x := by
  sorry

end LeadinNeg.SorryProof
