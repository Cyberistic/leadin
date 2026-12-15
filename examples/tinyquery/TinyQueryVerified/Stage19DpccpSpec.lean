import LeadinTrusted.Semantics

open LeadinTrusted

namespace TinyQueryVerified.Stage19DpccpSpec

def dpccpMaxRels : Nat := 18

def rawNeighborsAux (adj : Vector U32 18) (s : U32) : Nat → U32
  | 0 => 0
  | i + 1 =>
    let prev := rawNeighborsAux adj s i
    if h : i < 18 then
      if ((s >>> UInt32.ofNat i) &&& 1) != 0 then prev ||| adj[i] else prev
    else prev

def rawNeighbors (adj : Vector U32 18) (s : U32) : U32 :=
  rawNeighborsAux adj s 18

/-- Exact Moerkotte-Neumann hypergraph neighborhood bitmask `N(S, X) = (⋃_{v ∈ S} adj[v]) \ X`. -/
def mnNeighbors (adj : Vector U32 18) (s x : U32) : U32 :=
  rawNeighbors adj s &&& ~~~x

/-- Bitmask subset predicate `a ⊆ b`. -/
def bitSubset (a b : U32) : Prop :=
  (a &&& ~~~b) = 0

def popcount32Aux (x : U32) : Nat → Nat
  | 0 => 0
  | n + 1 => (if (x &&& 1) != 0 then 1 else 0) + popcount32Aux (x >>> 1) n

def popcount32 (x : U32) : Nat :=
  popcount32Aux x 32

end TinyQueryVerified.Stage19DpccpSpec
