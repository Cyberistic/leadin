import TinyQueryVerified.Stage1.TinyBoundProfileCaptured
import TinyQueryVerified.Stage1.TinyBoundProfileSpec
import LeadinTheory

namespace TinyQueryVerified.Stage1.TinyBoundProfileProof

open LeadinTrusted
open TinyQueryVerified.Stage1.TinyBoundProfileCaptured
open TinyQueryVerified.Stage1.TinyBoundProfileSpec

theorem splitmix64_matches_spec (x : U64) :
    splitmix64 x = .ok (expectedSplitmix64 x) := by
  unfold splitmix64 expectedSplitmix64 u64Shr
  rfl

theorem splitmix64_no_ub (x : U64) :
    ∃ h : U64, splitmix64 x = .ok h :=
  ⟨expectedSplitmix64 x, splitmix64_matches_spec x⟩

theorem hash_i64_key_no_ub (v : I64) :
    ∃ h : U64, hash_i64_key v = .ok h := by
  unfold hash_i64_key
  rw [splitmix64_matches_spec]
  exact ⟨_, rfl⟩

end TinyQueryVerified.Stage1.TinyBoundProfileProof
