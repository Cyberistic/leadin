import LeadinTrusted.Semantics
import TinyQueryVerified.Stage25MorselSpanCaptured

open LeadinTrusted
open TinyQueryVerified.Stage25MorselSpanCaptured

namespace TinyQueryVerified.Stage25MorselSpanSpec

/-- Mathematical saturating inclusive span `|[base, top]| = min(top - base + 1, i64MaxInt)` (0 if `top < base`). -/
def satSpanMath (base top : Int) : Int :=
  if top < base then 0
  else min (top - base + 1) i64MaxInt

/-- Exact `I64` reference specification of `morsel.odin:sat_span`. -/
def satSpanSpec (base top : I64) : I64 :=
  Int64.ofInt (satSpanMath base.toInt top.toInt)

def wI64Min : I64 := Int64.ofInt i64MinInt
def wI64Max : I64 := Int64.ofInt i64MaxInt

end TinyQueryVerified.Stage25MorselSpanSpec
