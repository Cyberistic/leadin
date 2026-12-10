/-
  BB5LeanSimMain -- compiled Lean 4 zipper simulation of the BB(5) Champion.

  Marxen & Buntrock (1989) 5-state 2-symbol Busy Beaver Champion:
    1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA
  Halts from the all-zero tape in exactly 47,176,870 steps leaving 4,098 ones.

  This is the exact compiled runtime of the Lean 4 `native_decide` zipper
  execution architecture (bi-infinite tape as a zipper: cells left of the
  head in reverse order, the current cell, cells right of the head in
  order), tail-recursed on fuel. It is the denominator-free yardstick for
  `benchmarks/bench_bb5_speed.sh`: how long the 47M-step simulation actually
  takes when Lean 4 compiles it to native code, versus Odin `-o:speed`,
  versus the pure-kernel macro-step proof of `BB5Verified.ChampionProof`.
-/

inductive State where
  | A
  | B
  | C
  | D
  | E
  | HALT
  deriving DecidableEq, Repr, Inhabited

inductive Dir where
  | L
  | R
  deriving DecidableEq, Repr, Inhabited

structure Transition where
  write : Bool
  dir : Dir
  next : State
  deriving DecidableEq, Repr, Inhabited

/-- The exact Marxen & Buntrock BB(5) Champion transition table. -/
def bb5_trans (st : State) (sym : Bool) : Transition :=
  match st, sym with
  | .A, false => { write := true, dir := .R, next := .B }
  | .A, true => { write := true, dir := .L, next := .C }
  | .B, false => { write := true, dir := .R, next := .C }
  | .B, true => { write := true, dir := .R, next := .B }
  | .C, false => { write := true, dir := .R, next := .D }
  | .C, true => { write := false, dir := .L, next := .E }
  | .D, false => { write := true, dir := .L, next := .A }
  | .D, true => { write := true, dir := .L, next := .D }
  | .E, false => { write := true, dir := .R, next := .HALT }
  | .E, true => { write := false, dir := .L, next := .A }
  | .HALT, s => { write := s, dir := .R, next := .HALT }

/--
  A Turing-machine configuration as a bi-infinite zipper tape:
  `left` holds the cells strictly left of the head in reverse order
  (head of the list is the cell immediately left of the head), `cur` is
  the cell under the head, and `right` holds the cells strictly right of
  the head in order (head of the list is immediately right).
  Unvisited cells beyond either list are implicitly `false`.
-/
structure Config where
  st : State
  left : List Bool
  cur : Bool
  right : List Bool
  deriving Repr, Inhabited

/-- Number of `true` cells on the whole bi-infinite tape. -/
def ones (c : Config) : Nat :=
  List.count true c.left + (if c.cur then 1 else 0) + List.count true c.right

/-- The blank-tape initial configuration: state A, head on a `false` cell. -/
def initial : Config :=
  { st := .A, left := [], cur := false, right := [] }

/-- One zipper move: write `tr.write` at the head, then step `tr.dir`. -/
def move (c : Config) (tr : Transition) : Config :=
  match tr.dir with
  | .R =>
      match c.right with
      | [] => { c with st := tr.next, left := tr.write :: c.left, cur := false, right := [] }
      | b :: bs =>
          { c with st := tr.next, left := tr.write :: c.left, cur := b, right := bs }
  | .L =>
      match c.left with
      | [] => { c with st := tr.next, left := [], cur := false, right := tr.write :: c.right }
      | b :: bs =>
          { c with st := tr.next, left := bs, cur := b, right := tr.write :: c.right }

/--
  Tail-recursive run on `fuel`, counting executed transitions in `steps`.
  Returns `some (steps, ones)` on reaching HALT, `none` if fuel runs out.
-/
def run : Nat → Nat → Config → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, steps, c =>
      if c.st == .HALT then
        some (steps, ones c)
      else
        run fuel (steps + 1) (move c (bb5_trans c.st c.cur))

def main : IO UInt32 := do
  match run 50_000_000 0 initial with
  | some (47176870, 4098) =>
      IO.println "LEAN_SIM OK steps=47176870 ones=4098"
      return 0
  | some (steps, onesCount) =>
      IO.eprintln s!"LEAN_SIM FAIL steps={steps} ones={onesCount}"
      return 1
  | none =>
      IO.eprintln "LEAN_SIM FAIL fuel exhausted (50_000_000)"
      return 1
