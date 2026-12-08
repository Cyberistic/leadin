import LeadinNeg.Captured

namespace LeadinNeg.NativeDecideProof

theorem trivial_native : (1 : Nat) + 1 = 2 := by
  native_decide

theorem id_native (x : LeadinTrusted.I64) :
    LeadinNeg.Captured.id_i64 x = .ok x := by
  unfold LeadinNeg.Captured.id_i64
  rfl

end LeadinNeg.NativeDecideProof
