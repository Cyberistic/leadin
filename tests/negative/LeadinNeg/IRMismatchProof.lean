import LeadinTrusted.OdinIR
import LeadinNeg.IRMismatchCaptured

namespace LeadinNeg.IRMismatchProof

open LeadinTrusted

/-- Deliberately false IR-correspondence claim: `ptr_at_ir` adds `off`,
not `off + 1`. This file must fail to build. -/
theorem ptr_at_ir_wrong (p : Ptr) (off : I64) (h : SepHeap) :
    evalIRProc LeadinNeg.IRMismatchCaptured.ptr_at_ir
        [.vPtr p, .vI64 off] h
      = (do
          let r ← LeadinNeg.IRMismatchCaptured.ptr_at p (off + 1)
          pure (.vPtr r, h)) := by
  simp [LeadinNeg.IRMismatchCaptured.ptr_at_ir,
    LeadinNeg.IRMismatchCaptured.ptr_at]

end LeadinNeg.IRMismatchProof
