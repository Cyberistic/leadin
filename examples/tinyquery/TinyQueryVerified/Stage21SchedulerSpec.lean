import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21SchedulerCaptured

open LeadinTrusted
open TinyQueryVerified.Stage21SchedulerCaptured

namespace TinyQueryVerified.Stage21SchedulerSpec

/-- Undirected edge predicate matching `scheduler.odin:51`:
    `(e[0] == ti && e[1] == tj) || (e[1] == ti && e[0] == tj)`. -/
def edgeConnects (e : Vector I64 2) (ti tj : I64) : Bool :=
  (e[0] == ti && e[1] == tj) || (e[1] == ti && e[0] == tj)

/-- Propositional Cartesian-cut connectedness: position `k` (`1 ≤ k < order.size`)
    has at least one undirected edge in `edges` to some earlier vertex `order[j]` (`j < k`). -/
def isConnectedToPrefix (order : OdinSlice I64) (edges : OdinSlice (Vector I64 2))
    (k : Nat) (hk : k < order.size) : Prop :=
  ∃ (ei : Nat) (hei : ei < edges.size) (j : Nat) (hj : j < k),
    edgeConnects (edges[ei]'hei) (order[k]'hk) (order[j]'(by omega)) = true

/-- Computable prefix-edge check for vertex `ti` against `order[0..prefixLen-1]`. -/
def edgeHitsPrefix (order : OdinSlice I64) (e : Vector I64 2) (ti : I64) (prefixLen : Nat) : Bool :=
  (order.extract 0 prefixLen).any (fun tj => edgeConnects e ti tj)

/-- Computable connectedness check: some edge in `edges` connects `ti` to `order[0..prefixLen-1]`. -/
def hasEdgeToPrefix (order : OdinSlice I64) (edges : OdinSlice (Vector I64 2))
    (prefixLen : Nat) (ti : I64) : Bool :=
  edges.any (fun e => edgeHitsPrefix order e ti prefixLen)

/-- Exact Cartesian-product cut count for steps `idx .. order.size - 1`
    (stepping `k = idx + 1` over `order[1:]`). -/
def crossCountFrom (order : OdinSlice I64) (edges : OdinSlice (Vector I64 2)) (idx : Nat) : Nat :=
  if h : idx + 1 < order.size then
    (if hasEdgeToPrefix order edges (idx + 1) (order[idx + 1]'h) then 0 else 1) +
      crossCountFrom order edges (idx + 1)
  else 0
termination_by order.size - idx

/-- Total Cartesian-product cut count for a join order `order` over undirected graph `edges`. -/
def crossCountNat (order : OdinSlice I64) (edges : OdinSlice (Vector I64 2)) : Nat :=
  crossCountFrom order edges 0

/-- Lexicographical comparison helper on `OdinSlice I64` starting at index `i`. -/
def lexBeforeAux (a b : OdinSlice I64) (i : Nat) : Bool :=
  if h : i < a.size ∧ i < b.size then
    if (a[i]'h.1) != (b[i]'h.2) then
      decide ((a[i]'h.1).toInt < (b[i]'h.2).toInt)
    else
      lexBeforeAux a b (i + 1)
  else
    decide (a.size < b.size)
termination_by min a.size b.size - i

/-- Exact lexicographical strict total order on `[]int` (`scheduler.odin:274-277`). -/
def lexBeforeSpec (a b : OdinSlice I64) : Bool :=
  lexBeforeAux a b 0

end TinyQueryVerified.Stage21SchedulerSpec
