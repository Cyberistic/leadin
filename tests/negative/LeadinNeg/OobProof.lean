import LeadinNeg.OobCaptured

namespace LeadinNeg.OobProof

theorem bad_oob_no_ub (s : LeadinTrusted.OdinSlice LeadinTrusted.I64)
    (h : (s.size : Int) ≤ LeadinTrusted.i64MaxInt) :
    ∃ v, LeadinNeg.OobCaptured.bad_oob s = .ok v := by
  unfold LeadinNeg.OobCaptured.bad_oob
  simp

end LeadinNeg.OobProof
