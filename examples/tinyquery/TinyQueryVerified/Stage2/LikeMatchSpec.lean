import LeadinTrusted.Semantics
import TinyQueryVerified.Stage2.LikeMatchCaptured

namespace TinyQueryVerified.Stage2.LikeMatchSpec

open LeadinTrusted
open TinyQueryVerified.Stage2.LikeMatchCaptured

def likeMatchMaxLen : Nat := 2 ^ 30

def likeMatchFuelBound (pattern s : OdinString) : Nat :=
  (s.size + 1) * ((s.size + 1) * (pattern.size + 1) + 2) + pattern.size + 2

def percentStr : OdinString := #[37]
def underscoreStr : OdinString := #[95]

end TinyQueryVerified.Stage2.LikeMatchSpec
