import LeadinTrusted.Semantics
import TinyQueryVerified.Stage7.TopNCaptured

namespace TinyQueryVerified.Stage7.TopNSpec

open LeadinTrusted
open TinyQueryVerified.Stage7.TopNCaptured

/-- Lexicographic "is better" order on hits for `DESC = false`: smaller
`val` wins, then smaller `morsel`, then smaller `row`. -/
def Better (a b : Fast_Hit_i64) : Prop :=
  a.val.toInt < b.val.toInt ∨
    (a.val.toInt = b.val.toInt ∧ a.morsel.toInt < b.morsel.toInt) ∨
    (a.val.toInt = b.val.toInt ∧ a.morsel.toInt = b.morsel.toInt ∧
      a.row.toInt < b.row.toInt)

/-- Heap invariant for `fast_sift_up`: the heap length fits in `i64` and
the start index `i` lies inside the heap. -/
def ValidUpHeap (h : OdinSlice Fast_Hit_i64) (i : I64) : Prop :=
  (h.size : Int) ≤ i64MaxInt ∧ 0 ≤ i.toInt ∧ i.toInt < (h.size : Int)

/-- Heap invariant for `fast_sift_down`: `2 * size + 1` fits in `i64`, so
the child index `2 * i + 1` cannot overflow for any `i ≤ size`. -/
def ValidDownHeap (h : OdinSlice Fast_Hit_i64) : Prop :=
  (2 * (h.size : Int) + 1) ≤ i64MaxInt

end TinyQueryVerified.Stage7.TopNSpec
