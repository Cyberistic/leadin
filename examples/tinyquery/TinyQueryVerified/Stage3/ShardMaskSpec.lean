import LeadinTrusted.Semantics
import TinyQueryVerified.Stage3.ShardMaskCaptured

namespace TinyQueryVerified.Stage3.ShardMaskSpec

open LeadinTrusted

def shardMaskPopcount (m : Vector U64 4) : Nat :=
  (u64CountOnes m[0]).toNat + (u64CountOnes m[1]).toNat +
  (u64CountOnes m[2]).toNat + (u64CountOnes m[3]).toNat

end TinyQueryVerified.Stage3.ShardMaskSpec
