import TinyQueryVerified.Stage6.ScalarIRCaptured
import TinyQueryVerified.Stage6.ScalarIRSpec

namespace TinyQueryVerified.Stage6.ScalarIRProof

open LeadinTrusted
open TinyQueryVerified.Stage6.ScalarIRCaptured
open TinyQueryVerified.Stage6.ScalarIRSpec

theorem splitmix64_ir_correspondence :
    ∀ (x : U64) (h : SepHeap),
      evalIRProc splitmix64_ir [.vU64 x] h = liftU64Result (splitmix64 x) h := by
  intro x h
  simp [splitmix64_ir, splitmix64, liftU64Result, evalIRProc, evalIRStmt,
    evalIRExpr, bindIRParams, envSet, envLookup, u64Shr]

theorem hash_i64_key_ir_correspondence :
    ∀ (v : I64) (h : SepHeap),
      evalIRProc hash_i64_key_ir [.vI64 v] h = liftU64Result (hash_i64_key v) h := by
  intro v h
  simp [hash_i64_key_ir, hash_i64_key, splitmix64, liftU64Result, evalIRProc,
    evalIRStmt, evalIRExpr, bindIRParams, envSet, envLookup, u64Shr, i64ToU64]

theorem splitmix64_ir_no_ub :
    ∀ (x : U64) (h : SepHeap),
      ∃ r, evalIRProc splitmix64_ir [.vU64 x] h = .ok (.vU64 r, h) := by
  intro x h
  rw [splitmix64_ir_correspondence x h]
  simp [splitmix64, liftU64Result, u64Shr]

theorem hash_i64_key_ir_no_ub :
    ∀ (v : I64) (h : SepHeap),
      ∃ r, evalIRProc hash_i64_key_ir [.vI64 v] h = .ok (.vU64 r, h) := by
  intro v h
  rw [hash_i64_key_ir_correspondence v h]
  simp [hash_i64_key, splitmix64, liftU64Result, u64Shr]

end TinyQueryVerified.Stage6.ScalarIRProof
