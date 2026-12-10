import LeadinTrusted.Semantics
import BB5Verified.ChampionCaptured

open BB5Verified.ChampionCaptured

namespace BB5Verified.ChampionSpec

structure Config where
  state : State
  left : List Bool
  head : Bool
  right : List Bool
  deriving DecidableEq, Repr

def moveLeft (left : List Bool) (w : Bool) (right : List Bool) :
    List Bool × Bool × List Bool :=
  match left with
  | [] => ([], false, w :: right)
  | l :: ls => (ls, l, w :: right)

def moveRight (left : List Bool) (w : Bool) (right : List Bool) :
    List Bool × Bool × List Bool :=
  match right with
  | [] => (w :: left, false, [])
  | r :: rs => (w :: left, r, rs)

def step (c : Config) : Option Config :=
  if c.state == State.HALT then none
  else
    match bb5_trans c.state c.head with
    | .ub _ => none
    | .ok tr =>
      let (l', h', r') := match tr.dir with
        | Dir.L => moveLeft c.left tr.write c.right
        | Dir.R => moveRight c.left tr.write c.right
      some { state := tr.next, left := l', head := h', right := r' }

inductive Steps : Config -> Nat -> Config -> Prop where
  | zero (c : Config) : Steps c 0 c
  | succ {c c' c'' : Config} {n : Nat} :
      step c = some c' -> Steps c' n c'' -> Steps c (n + 1) c''

def HaltsIn (c : Config) (k : Nat) (final : Config) : Prop :=
  Steps c k final ∧ final.state = State.HALT

def blankConfig : Config :=
  { state := State.A, left := [], head := false, right := [] }

def canonConfig (n : Nat) : Config :=
  { state := State.A, left := [], head := false, right := List.replicate n true }

def listOnes : List Bool -> Nat
  | [] => 0
  | true :: xs => listOnes xs + 1
  | false :: xs => listOnes xs

def tapeOnes (c : Config) : Nat :=
  listOnes c.left + (if c.head then 1 else 0) + listOnes c.right

end BB5Verified.ChampionSpec
