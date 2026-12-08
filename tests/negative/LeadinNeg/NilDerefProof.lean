import LeadinNeg.NilPtrCaptured

namespace LeadinNeg.NilDerefProof

theorem bad_nil_no_ub :
    ∃ r, LeadinNeg.NilPtrCaptured.bad_nil none = .ok r := by
  unfold LeadinNeg.NilPtrCaptured.bad_nil LeadinTrusted.derefMut
  simp

end LeadinNeg.NilDerefProof
