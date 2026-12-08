import LeadinNeg.Captured

namespace LeadinNeg.ImplementedByProof

def fastId (x : LeadinTrusted.I64) : LeadinTrusted.I64 := x

@[implemented_by fastId]
def hookedId (x : LeadinTrusted.I64) : LeadinTrusted.I64 := x

theorem id_impl (x : LeadinTrusted.I64) :
    LeadinNeg.Captured.id_i64 x = .ok x := by
  unfold LeadinNeg.Captured.id_i64
  rfl

end LeadinNeg.ImplementedByProof
