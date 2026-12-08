import LeadinNeg.DivCaptured

namespace LeadinNeg.DivZeroProof

theorem bad_div_no_ub (a b : LeadinTrusted.I64) :
    ∃ v, LeadinNeg.DivCaptured.bad_div a b = .ok v := by
  unfold LeadinNeg.DivCaptured.bad_div LeadinTrusted.i64Div
  simp

end LeadinNeg.DivZeroProof
