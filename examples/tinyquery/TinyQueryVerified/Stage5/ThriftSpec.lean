import LeadinTrusted.Semantics
import TinyQueryVerified.Stage5.ThriftCaptured

namespace TinyQueryVerified.Stage5.ThriftSpec

open LeadinTrusted
open TinyQueryVerified.Stage5.ThriftCaptured

/-- A `CReader` is in a safe state when its buffer length fits in `i64`,
its byte position lies within the buffer, and its struct nesting depth is
at most the captured limit of 32. -/
def validReader (r : CReader) : Prop :=
  (r.data.size : Int) ≤ i64MaxInt ∧ 0 ≤ r.pos.toInt ∧
    r.pos.toInt ≤ (r.data.size : Int) ∧ 0 ≤ r.depth.toInt ∧
    r.depth.toInt ≤ 32

/-- Mathematical Thrift ZigZag decoding of an unsigned varint payload into
the integers: even `u = 2 * k` decode to `k`, odd `u = 2 * k + 1` decode to
`-(k + 1)`. -/
def thriftZigzagInt (u : U64) : Int :=
  if u.toNat % 2 = 0 then ((u.toNat / 2 : Nat) : Int)
  else -(((u.toNat / 2 : Nat) : Int) + 1)

end TinyQueryVerified.Stage5.ThriftSpec
