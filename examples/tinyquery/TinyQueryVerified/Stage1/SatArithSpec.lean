import LeadinTrusted.Semantics
import TinyQueryVerified.Stage1.SatArithCaptured

namespace TinyQueryVerified.Stage1.SatArithSpec

open LeadinTrusted
open TinyQueryVerified.Stage1.SatArithCaptured

def clampI64 (x : Int) : I64 :=
  if x > i64MaxInt then Int64.ofInt i64MaxInt
  else if x < i64MinInt then Int64.ofInt i64MinInt
  else Int64.ofInt x

def expectedSatAdd (a b : I64) : I64 := clampI64 (a.toInt + b.toInt)

def expectedSatMul (a b : I64) : I64 :=
  let p := a.toInt * b.toInt
  if p > i64MaxInt || p < i64MinInt then Int64.ofInt i64MaxInt else Int64.ofInt p

end TinyQueryVerified.Stage1.SatArithSpec
