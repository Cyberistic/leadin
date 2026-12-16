import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21WcojCaptured

open LeadinTrusted
open TinyQueryVerified.Stage21WcojCaptured

namespace TinyQueryVerified.Stage21WcojSpec

/-- Exact AGM triangle bound `min(⌊√(r*s*t)⌋, r*s, r*t, s*t, i64MaxInt)` for positive inputs,
    and `0` whenever any input is non-positive. -/
def expectedAgmTriangleInt (r s t : Int) : Int :=
  if r ≤ 0 ∨ s ≤ 0 ∨ t ≤ 0 then 0
  else
    let root : Int := Int.ofNat (Nat.sqrt (r.toNat * s.toNat * t.toNat))
    min (min (min (min root (r * s)) (r * t)) (s * t)) i64MaxInt

/-- Well-formedness of a union-find `parent` slice: length fits in `i64` and every parent
    pointer is an in-bounds index `0 ≤ parent[i] < parent.size`. -/
def UFInBounds (parent : OdinSlice I64) : Prop :=
  (parent.size : Int) ≤ i64MaxInt ∧
  ∀ (i : Nat) (hi : i < parent.size),
    0 ≤ parent[i].toInt ∧ parent[i].toInt < parent.size

/-- Node `x` reaches root `r` in `parent` in exactly `d` parent-pointer steps. -/
def UFReachesRoot (parent : OdinSlice I64) : Nat → Nat → Nat → Prop
  | x, r, 0 =>
    x = r ∧ ∃ hr : r < parent.size, parent[r].toInt = r
  | x, r, d + 1 =>
    ∃ hx : x < parent.size,
      parent[x].toInt ≠ x ∧
      0 ≤ parent[x].toInt ∧
      UFReachesRoot parent parent[x].toInt.toNat r d

end TinyQueryVerified.Stage21WcojSpec
