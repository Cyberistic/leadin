import LeadinNeg.CopyOobCaptured

namespace LeadinNeg.CopyOobProof

theorem bad_copy_no_ub (dst src : LeadinTrusted.OdinSlice LeadinTrusted.U8)
    (h : (dst.size : Int) ≤ LeadinTrusted.i64MaxInt) :
    ∃ r, LeadinNeg.CopyOobCaptured.bad_copy dst src = .ok r := by
  unfold LeadinNeg.CopyOobCaptured.bad_copy
  simp

end LeadinNeg.CopyOobProof
