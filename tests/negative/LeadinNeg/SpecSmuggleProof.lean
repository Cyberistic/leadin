import LeadinNeg.Captured
import LeadinNeg.BadSpec

namespace LeadinNeg.SpecSmuggleProof

theorem id_smuggled_via_spec (x : LeadinTrusted.I64) :
    LeadinNeg.BadSpec.sneakyWrapper x → LeadinNeg.Captured.id_i64 x = .ok x := by
  intro _
  rfl

end LeadinNeg.SpecSmuggleProof
