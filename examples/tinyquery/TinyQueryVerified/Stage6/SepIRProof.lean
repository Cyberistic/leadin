import TinyQueryVerified.Stage6.SepIRCaptured
import TinyQueryVerified.Stage6.SepIRSpec

namespace TinyQueryVerified.Stage6.SepIRProof

open LeadinTrusted
open TinyQueryVerified.Stage6.SepIRCaptured
open TinyQueryVerified.Stage6.SepIRSpec

theorem ptr_at_ir_correspondence :
    ∀ (p : Ptr) (off : I64) (h : SepHeap),
      evalIRProc ptr_at_ir [.vPtr p, .vI64 off] h = liftPtrResult (ptr_at p off) h := by
  intro p off h
  cases hadd : ptrAdd p off with
  | ok q =>
    simp [ptr_at_ir, ptr_at, liftPtrResult, evalIRProc, evalIRStmt, evalIRExpr,
      bindIRParams, envSet, envLookup, hadd]
  | ub m =>
    simp [ptr_at_ir, ptr_at, liftPtrResult, evalIRProc, evalIRStmt, evalIRExpr,
      bindIRParams, envSet, envLookup, hadd]

theorem load64_ir_correspondence :
    ∀ (h : SepHeap) (p : Ptr),
      evalIRProc load64_ir [.vPtr p] h = liftU64Result (load64 h p) h := by
  intro h p
  cases hread : readU64LE h p with
  | ok v =>
    simp [load64_ir, load64, liftU64Result, evalIRProc, evalIRStmt, evalIRExpr,
      bindIRParams, envSet, envLookup, hread]
  | ub m =>
    simp [load64_ir, load64, liftU64Result, evalIRProc, evalIRStmt, evalIRExpr,
      bindIRParams, envSet, envLookup, hread]

theorem store64_ir_correspondence :
    ∀ (h : SepHeap) (p : Ptr) (v : U64),
      evalIRProc store64_ir [.vPtr p, .vU64 v] h = liftHeapResult (store64 h p v) := by
  intro h p v
  cases hwrite : writeU64LE h p v with
  | ok h' =>
    simp [store64_ir, store64, liftHeapResult, evalIRProc, evalIRStmt, evalIRExpr,
      bindIRParams, envSet, envLookup, hwrite]
  | ub m =>
    simp [store64_ir, store64, liftHeapResult, evalIRProc, evalIRStmt, evalIRExpr,
      bindIRParams, envSet, envLookup, hwrite]

theorem move16_ir_correspondence :
    ∀ (h : SepHeap) (dp sp : Ptr) (di si : I64),
      evalIRProc move16_ir [.vPtr dp, .vPtr sp, .vI64 di, .vI64 si] h =
        liftHeapResult (move16 h dp sp di si) := by
  intro h dp sp di si
  cases hdp : ptrAdd dp di with
  | ub m =>
    simp [move16_ir, move16, store64, load64, ptr_at, liftHeapResult, evalIRProc,
      evalIRStmt, evalIRExpr, bindIRParams, envSet, envLookup, hdp]
  | ok dp' =>
    cases hsp : ptrAdd sp si with
    | ub m =>
      simp [move16_ir, move16, store64, load64, ptr_at, liftHeapResult, evalIRProc,
        evalIRStmt, evalIRExpr, bindIRParams, envSet, envLookup, hdp, hsp]
    | ok sp' =>
      cases hread1 : readU64LE h sp' with
      | ub m =>
        simp [move16_ir, move16, store64, load64, ptr_at, liftHeapResult, evalIRProc,
          evalIRStmt, evalIRExpr, bindIRParams, envSet, envLookup, hdp, hsp, hread1]
      | ok v1 =>
        cases hwrite1 : writeU64LE h dp' v1 with
        | ub m =>
          simp [move16_ir, move16, store64, load64, ptr_at, liftHeapResult, evalIRProc,
            evalIRStmt, evalIRExpr, bindIRParams, envSet, envLookup, hdp, hsp, hread1,
            hwrite1]
        | ok h1 =>
          cases hdp2 : ptrAdd dp (di + 8) with
          | ub m =>
            simp [move16_ir, move16, store64, load64, ptr_at, liftHeapResult, evalIRProc,
              evalIRStmt, evalIRExpr, bindIRParams, envSet, envLookup, hdp, hsp, hread1,
              hwrite1, hdp2]
          | ok dp2 =>
            cases hsp2 : ptrAdd sp (si + 8) with
            | ub m =>
              simp [move16_ir, move16, store64, load64, ptr_at, liftHeapResult, evalIRProc,
                evalIRStmt, evalIRExpr, bindIRParams, envSet, envLookup, hdp, hsp, hread1,
                hwrite1, hdp2, hsp2]
            | ok sp2 =>
              cases hread2 : readU64LE h1 sp2 with
              | ub m =>
                simp [move16_ir, move16, store64, load64, ptr_at, liftHeapResult, evalIRProc,
                  evalIRStmt, evalIRExpr, bindIRParams, envSet, envLookup, hdp, hsp, hread1,
                  hwrite1, hdp2, hsp2, hread2]
              | ok v2 =>
                cases hwrite2 : writeU64LE h1 dp2 v2 with
                | ub m =>
                  simp [move16_ir, move16, store64, load64, ptr_at, liftHeapResult, evalIRProc,
                    evalIRStmt, evalIRExpr, bindIRParams, envSet, envLookup, hdp, hsp, hread1,
                    hwrite1, hdp2, hsp2, hread2, hwrite2]
                | ok h2 =>
                  simp [move16_ir, move16, store64, load64, ptr_at, liftHeapResult, evalIRProc,
                    evalIRStmt, evalIRExpr, bindIRParams, envSet, envLookup, hdp, hsp, hread1,
                    hwrite1, hdp2, hsp2, hread2, hwrite2]

end TinyQueryVerified.Stage6.SepIRProof
