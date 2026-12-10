import LeadinNeg.SubsliceOobCaptured

namespace LeadinNeg.SubsliceOobProof

theorem bad_subslice_no_ub (s : LeadinTrusted.OdinSlice LeadinTrusted.U8)
    (h : (s.size : Int) ≤ LeadinTrusted.i64MaxInt) :
    ∃ r, LeadinNeg.SubsliceOobCaptured.bad_subslice s = .ok r := by
  unfold LeadinNeg.SubsliceOobCaptured.bad_subslice
  simp

end LeadinNeg.SubsliceOobProof
