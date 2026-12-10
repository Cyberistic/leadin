import LeadinNeg.SepDanglingCaptured

namespace LeadinNeg.SepDanglingProof

theorem load64_dangling_no_ub (p : LeadinTrusted.Ptr) :
    ∃ v, LeadinNeg.SepDanglingCaptured.load64 LeadinTrusted.SepHeap.empty p = .ok v := by
  unfold LeadinNeg.SepDanglingCaptured.load64
  simp

end LeadinNeg.SepDanglingProof
