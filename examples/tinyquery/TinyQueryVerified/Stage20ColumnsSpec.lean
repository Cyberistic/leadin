import LeadinTrusted.Semantics
import TinyQueryVerified.Stage20ColumnsCaptured

open LeadinTrusted
open TinyQueryVerified.Stage20ColumnsCaptured

namespace TinyQueryVerified.Stage20ColumnsSpec

/-- Lattice rank of non-NULL `eval_Kind` values: `BOOL < INT < FLOAT < STRING`. -/
def kindRank : eval_Kind → Nat
  | .NULL   => 0
  | .BOOL   => 1
  | .INT    => 2
  | .FLOAT  => 3
  | .STRING => 4

/-- Reference join-semilattice specification of `columns.odin:widen_vector_kind`. -/
def expectedWidenKind (a b : eval_Kind) : eval_Kind × OdinBool :=
  if a == b then (a, true)
  else if a == .NULL || b == .NULL then (.NULL, false)
  else if kindRank a ≥ kindRank b then (a, true) else (b, true)

/-- Index of the last `'.'` (ASCII 46) byte strictly before `k`, or `none`. -/
def lastDotBefore (s : Array UInt8) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if h : k < s.size then
      if s[k] == (46 : UInt8) then some k
      else lastDotBefore s k
    else lastDotBefore s k

/-- Index of the last `'.'` byte in `s`, or `none`. -/
def lastDot (s : OdinString) : Option Nat :=
  lastDotBefore s s.size

/-- Reference specification of `eval.last_segment`: substring strictly after the last `'.'`,
    or `name` unchanged if no `'.'` occurs. -/
def expectedLastSegment (name : OdinString) : OdinString :=
  match lastDot name with
  | some idx => name.extract (idx + 1) name.size
  | none     => name

/-- Reference specification of `columns.odin:ref_reads`:
    empty `refs` reads every column; non-empty `refs` reads `name` iff some element matches
    either the full `name` or its `expectedLastSegment`. -/
def expectedRefReads (refs : OdinSlice OdinString) (name : OdinString) : Bool :=
  if refs.size == 0 then true
  else
    let short := expectedLastSegment name
    refs.toList.any (fun r => r == name || r == short)

/-- Helper ASCII byte literals for concrete golden vectors. -/
def strId       : OdinString := #[105, 100]                                     -- "id"
def strUsersId  : OdinString := #[117, 115, 101, 114, 115, 46, 105, 100]        -- "users.id"
def strOrdersId : OdinString := #[111, 114, 100, 101, 114, 115, 46, 105, 100]   -- "orders.id"
def strAB       : OdinString := #[97, 46, 98]                                   -- "a.b"
def strCAB      : OdinString := #[99, 46, 97, 46, 98]                           -- "c.a.b"
def strB        : OdinString := #[98]                                           -- "b"

end TinyQueryVerified.Stage20ColumnsSpec
