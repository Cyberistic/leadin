import LeadinTrusted.Semantics
import TinyQueryVerified.Stage1.TinyBoundProfileCaptured

namespace TinyQueryVerified.Stage1.TinyBoundProfileSpec

open LeadinTrusted
open TinyQueryVerified.Stage1.TinyBoundProfileCaptured

def expectedSplitmix64 (x : U64) : U64 :=
  let z0 := x + 0x9e3779b97f4a7c15
  let z1 := (z0 ^^^ (z0 >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  z2 ^^^ (z2 >>> 31)

end TinyQueryVerified.Stage1.TinyBoundProfileSpec
