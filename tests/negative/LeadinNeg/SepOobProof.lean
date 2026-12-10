import LeadinNeg.SepOobCaptured

namespace LeadinNeg.SepOobProof

theorem load64_oob_no_ub :
    ∃ v, LeadinNeg.SepOobCaptured.load64
      (LeadinTrusted.SepHeap.singleton 0 #[(1 : LeadinTrusted.U8), 2, 3])
      { alloc := 0, offset := 0 } = .ok v := by
  unfold LeadinNeg.SepOobCaptured.load64
  simp

end LeadinNeg.SepOobProof
