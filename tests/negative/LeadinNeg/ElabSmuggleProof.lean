import LeadinNeg.Captured

namespace LeadinNeg.ElabSmuggleProof

#eval 1

theorem id_elab (x : LeadinTrusted.I64) :
    LeadinNeg.Captured.id_i64 x = .ok x := by
  unfold LeadinNeg.Captured.id_i64
  rfl

end LeadinNeg.ElabSmuggleProof
