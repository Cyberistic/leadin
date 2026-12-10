import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap

/-!
# LeadinTrusted.OdinIR

Minimal, deep-embedded reference operational semantics for Odin ASTs.
`evalIRExpr` is an exact big-step expression evaluator and
`evalIRStmt` an exact big-step statement executor over `SepHeap`,
sharing the partial-operation conventions of `Semantics` and
`SepHeap`: every type mismatch, unbound variable, bad shift, and
invalid pointer access is an explicit `.ub` result, and
`binAndBool`/`binOrBool`/`ternary` short-circuit exactly as in Odin.
`evalIRProc` binds parameters, runs the body, and returns `vUnit`
when the body falls through without an explicit `ret`.
-/

namespace LeadinTrusted

inductive IRVal where
  | vUnit
  | vBool (b : OdinBool)
  | vU8 (v : U8)
  | vU16 (v : U16)
  | vI32 (v : I32)
  | vU32 (v : U32)
  | vI64 (v : I64)
  | vU64 (v : U64)
  | vPtr (p : Ptr)
  | vSlice (arr : Array U8)
  | vTuple (a b : IRVal)
  deriving DecidableEq, Repr, Inhabited

inductive IRExpr where
  | litBool (b : OdinBool)
  | litU8 (v : U8)
  | litI64 (v : I64)
  | litU64 (v : U64)
  | var (name : String)
  | unNot (e : IRExpr)
  | binAddU8 (a b : IRExpr)
  | binSubU8 (a b : IRExpr)
  | binAddI64 (a b : IRExpr)
  | binAddU64 (a b : IRExpr)
  | binMulU64 (a b : IRExpr)
  | binXorU64 (a b : IRExpr)
  | binShrU64 (a b : IRExpr)
  | binShlU64 (a b : IRExpr)
  | binAndU64 (a b : IRExpr)
  | binOrU64 (a b : IRExpr)
  | binEqU8 (a b : IRExpr)
  | binLeU8 (a b : IRExpr)
  | binGeU8 (a b : IRExpr)
  | binEqU64 (a b : IRExpr)
  | binNeU64 (a b : IRExpr)
  | binLtU64 (a b : IRExpr)
  | binAndBool (a b : IRExpr)
  | binOrBool (a b : IRExpr)
  | castI64ToU64 (e : IRExpr)
  | castU64ToI64 (e : IRExpr)
  | ternary (c t f : IRExpr)
  | ptrAdd (p off : IRExpr)
  | readU64LE (p : IRExpr)
  | readByte (p : IRExpr)
  | litBytes (arr : Array U8)
  | sliceLen (e : IRExpr)
  | sliceGet (s idx : IRExpr)
  | sliceSub (s lo hi : IRExpr)
  | binSubI64 (a b : IRExpr)
  | binLtI64 (a b : IRExpr)
  | binLeI64 (a b : IRExpr)
  | binGeI64 (a b : IRExpr)
  deriving DecidableEq, Repr

inductive IRStmt where
  | noop
  | seq (s1 s2 : IRStmt)
  | decl (name : String) (rhs : IRExpr)
  | assign (name : String) (rhs : IRExpr)
  | ifStmt (cond : IRExpr) (thn els : IRStmt)
  | ret (e : IRExpr)
  | retVoid
  | writeU64LE (p v : IRExpr)
  | writeByte (p v : IRExpr)
  | retTuple (a b : IRExpr)
  | rangeLoop (idxVar : String) (lo hi : IRExpr) (body : IRStmt)
  deriving DecidableEq, Repr

structure IRProc where
  name : String
  params : List String
  body : IRStmt
  deriving DecidableEq, Repr

abbrev IREnv := List (String × IRVal)

/-- First matching binding wins; `none` when unbound. -/
def envLookup (env : IREnv) (name : String) : Option IRVal :=
  match env with
  | [] => none
  | (n, v) :: rest => if n == name then some v else envLookup rest name

/-- Update the first existing binding in place, otherwise prepend. -/
def envSet (env : IREnv) (name : String) (v : IRVal) : IREnv :=
  match env with
  | [] => [(name, v)]
  | (n, old) :: rest =>
    if n == name then (n, v) :: rest else (n, old) :: envSet rest name v

inductive IRStep where
  | next (env : IREnv) (h : SepHeap)
  | returned (v : IRVal) (h : SepHeap)

def evalIRExpr (env : IREnv) (h : SepHeap) : IRExpr → Result IRVal
  | .litBool b => .ok (.vBool b)
  | .litU8 v => .ok (.vU8 v)
  | .litI64 v => .ok (.vI64 v)
  | .litU64 v => .ok (.vU64 v)
  | .var name =>
    match envLookup env name with
    | some v => .ok v
    | none => .ub ("unbound variable: " ++ name)
  | .unNot e => do
    match ← evalIRExpr env h e with
    | .vBool b => .ok (.vBool (!b))
    | _ => .ub "type mismatch in unNot"
  | .binAddU8 a b => do
    match ← evalIRExpr env h a with
    | .vU8 x =>
      match ← evalIRExpr env h b with
      | .vU8 y => .ok (.vU8 (x + y))
      | _ => .ub "type mismatch in binAddU8"
    | _ => .ub "type mismatch in binAddU8"
  | .binSubU8 a b => do
    match ← evalIRExpr env h a with
    | .vU8 x =>
      match ← evalIRExpr env h b with
      | .vU8 y => .ok (.vU8 (x - y))
      | _ => .ub "type mismatch in binSubU8"
    | _ => .ub "type mismatch in binSubU8"
  | .binAddI64 a b => do
    match ← evalIRExpr env h a with
    | .vI64 x =>
      match ← evalIRExpr env h b with
      | .vI64 y => .ok (.vI64 (x + y))
      | _ => .ub "type mismatch in binAddI64"
    | _ => .ub "type mismatch in binAddI64"
  | .binAddU64 a b => do
    match ← evalIRExpr env h a with
    | .vU64 x =>
      match ← evalIRExpr env h b with
      | .vU64 y => .ok (.vU64 (x + y))
      | _ => .ub "type mismatch in binAddU64"
    | _ => .ub "type mismatch in binAddU64"
  | .binMulU64 a b => do
    match ← evalIRExpr env h a with
    | .vU64 x =>
      match ← evalIRExpr env h b with
      | .vU64 y => .ok (.vU64 (x * y))
      | _ => .ub "type mismatch in binMulU64"
    | _ => .ub "type mismatch in binMulU64"
  | .binXorU64 a b => do
    match ← evalIRExpr env h a with
    | .vU64 x =>
      match ← evalIRExpr env h b with
      | .vU64 y => .ok (.vU64 (x ^^^ y))
      | _ => .ub "type mismatch in binXorU64"
    | _ => .ub "type mismatch in binXorU64"
  | .binShrU64 a b => do
    match ← evalIRExpr env h a with
    | .vU64 x =>
      match ← evalIRExpr env h b with
      | .vU64 y => do
        let shifted ← u64Shr x y
        .ok (.vU64 shifted)
      | _ => .ub "type mismatch in binShrU64"
    | _ => .ub "type mismatch in binShrU64"
  | .binShlU64 a b => do
    match ← evalIRExpr env h a with
    | .vU64 x =>
      match ← evalIRExpr env h b with
      | .vU64 y => do
        let shifted ← u64Shl x y
        .ok (.vU64 shifted)
      | _ => .ub "type mismatch in binShlU64"
    | _ => .ub "type mismatch in binShlU64"
  | .binAndU64 a b => do
    match ← evalIRExpr env h a with
    | .vU64 x =>
      match ← evalIRExpr env h b with
      | .vU64 y => .ok (.vU64 (x &&& y))
      | _ => .ub "type mismatch in binAndU64"
    | _ => .ub "type mismatch in binAndU64"
  | .binOrU64 a b => do
    match ← evalIRExpr env h a with
    | .vU64 x =>
      match ← evalIRExpr env h b with
      | .vU64 y => .ok (.vU64 (x ||| y))
      | _ => .ub "type mismatch in binOrU64"
    | _ => .ub "type mismatch in binOrU64"
  | .binEqU8 a b => do
    match ← evalIRExpr env h a with
    | .vU8 x =>
      match ← evalIRExpr env h b with
      | .vU8 y => .ok (.vBool (x == y))
      | _ => .ub "type mismatch in binEqU8"
    | _ => .ub "type mismatch in binEqU8"
  | .binLeU8 a b => do
    match ← evalIRExpr env h a with
    | .vU8 x =>
      match ← evalIRExpr env h b with
      | .vU8 y => .ok (.vBool (decide (x ≤ y)))
      | _ => .ub "type mismatch in binLeU8"
    | _ => .ub "type mismatch in binLeU8"
  | .binGeU8 a b => do
    match ← evalIRExpr env h a with
    | .vU8 x =>
      match ← evalIRExpr env h b with
      | .vU8 y => .ok (.vBool (decide (x ≥ y)))
      | _ => .ub "type mismatch in binGeU8"
    | _ => .ub "type mismatch in binGeU8"
  | .binEqU64 a b => do
    match ← evalIRExpr env h a with
    | .vU64 x =>
      match ← evalIRExpr env h b with
      | .vU64 y => .ok (.vBool (x == y))
      | _ => .ub "type mismatch in binEqU64"
    | _ => .ub "type mismatch in binEqU64"
  | .binNeU64 a b => do
    match ← evalIRExpr env h a with
    | .vU64 x =>
      match ← evalIRExpr env h b with
      | .vU64 y => .ok (.vBool (x != y))
      | _ => .ub "type mismatch in binNeU64"
    | _ => .ub "type mismatch in binNeU64"
  | .binLtU64 a b => do
    match ← evalIRExpr env h a with
    | .vU64 x =>
      match ← evalIRExpr env h b with
      | .vU64 y => .ok (.vBool (x < y))
      | _ => .ub "type mismatch in binLtU64"
    | _ => .ub "type mismatch in binLtU64"
  | .binAndBool a b => do
    match ← evalIRExpr env h a with
    | .vBool false => .ok (.vBool false)
    | .vBool true =>
      match ← evalIRExpr env h b with
      | .vBool y => .ok (.vBool y)
      | _ => .ub "type mismatch in binAndBool"
    | _ => .ub "type mismatch in binAndBool"
  | .binOrBool a b => do
    match ← evalIRExpr env h a with
    | .vBool true => .ok (.vBool true)
    | .vBool false =>
      match ← evalIRExpr env h b with
      | .vBool y => .ok (.vBool y)
      | _ => .ub "type mismatch in binOrBool"
    | _ => .ub "type mismatch in binOrBool"
  | .castI64ToU64 e => do
    match ← evalIRExpr env h e with
    | .vI64 x => .ok (.vU64 x.toUInt64)
    | _ => .ub "type mismatch in castI64ToU64"
  | .castU64ToI64 e => do
    match ← evalIRExpr env h e with
    | .vU64 x => .ok (.vI64 x.toInt64)
    | _ => .ub "type mismatch in castU64ToI64"
  | .ternary c t f => do
    match ← evalIRExpr env h c with
    | .vBool true => evalIRExpr env h t
    | .vBool false => evalIRExpr env h f
    | _ => .ub "type mismatch in ternary condition"
  | .ptrAdd p off => do
    match ← evalIRExpr env h p with
    | .vPtr ptr =>
      match ← evalIRExpr env h off with
      | .vI64 d => do
        let q ← ptrAdd ptr d
        .ok (.vPtr q)
      | _ => .ub "type mismatch in ptrAdd"
    | _ => .ub "type mismatch in ptrAdd"
  | .readU64LE p => do
    match ← evalIRExpr env h p with
    | .vPtr ptr => do
      let v ← readU64LE h ptr
      .ok (.vU64 v)
    | _ => .ub "type mismatch in readU64LE"
  | .readByte p => do
    match ← evalIRExpr env h p with
    | .vPtr ptr => do
      let v ← readByte h ptr
      .ok (.vU8 v)
    | _ => .ub "type mismatch in readByte"
  | .litBytes arr => .ok (.vSlice arr)
  | .sliceLen e => do
    match ← evalIRExpr env h e with
    | .vSlice arr => do
      let n ← sliceLen arr
      .ok (.vI64 n)
    | _ => .ub "type mismatch in sliceLen"
  | .sliceGet s idx => do
    match ← evalIRExpr env h s with
    | .vSlice arr =>
      match ← evalIRExpr env h idx with
      | .vI64 i => do
        let b ← sliceGet arr i
        .ok (.vU8 b)
      | _ => .ub "type mismatch in sliceGet"
    | _ => .ub "type mismatch in sliceGet"
  | .sliceSub s lo hi => do
    match ← evalIRExpr env h s with
    | .vSlice arr =>
      match ← evalIRExpr env h lo with
      | .vI64 l =>
        match ← evalIRExpr env h hi with
        | .vI64 r => do
          let sub ← sliceSub arr l r
          .ok (.vSlice sub)
        | _ => .ub "type mismatch in sliceSub"
      | _ => .ub "type mismatch in sliceSub"
    | _ => .ub "type mismatch in sliceSub"
  | .binSubI64 a b => do
    match ← evalIRExpr env h a with
    | .vI64 x =>
      match ← evalIRExpr env h b with
      | .vI64 y => .ok (.vI64 (x - y))
      | _ => .ub "type mismatch in binSubI64"
    | _ => .ub "type mismatch in binSubI64"
  | .binLtI64 a b => do
    match ← evalIRExpr env h a with
    | .vI64 x =>
      match ← evalIRExpr env h b with
      | .vI64 y => .ok (.vBool (x < y))
      | _ => .ub "type mismatch in binLtI64"
    | _ => .ub "type mismatch in binLtI64"
  | .binLeI64 a b => do
    match ← evalIRExpr env h a with
    | .vI64 x =>
      match ← evalIRExpr env h b with
      | .vI64 y => .ok (.vBool (x <= y))
      | _ => .ub "type mismatch in binLeI64"
    | _ => .ub "type mismatch in binLeI64"
  | .binGeI64 a b => do
    match ← evalIRExpr env h a with
    | .vI64 x =>
      match ← evalIRExpr env h b with
      | .vI64 y => .ok (.vBool (x >= y))
      | _ => .ub "type mismatch in binGeI64"
    | _ => .ub "type mismatch in binGeI64"

/-- Structural recursion for `rangeLoop`: run `stepBody` with `idxVar`
bound to `cur`, `rem` times, propagating an early `returned` step. -/
def evalIRRangeLoopNat (stepBody : IREnv → SepHeap → Result IRStep)
    (idxVar : String) (cur : Int) (rem : Nat) (env : IREnv) (h : SepHeap) :
    Result IRStep :=
  match rem with
  | 0 => .ok (.next env h)
  | k + 1 => do
    match ← stepBody (envSet env idxVar (.vI64 (Int64.ofInt cur))) h with
    | .returned v h' => .ok (.returned v h')
    | .next env' h' => evalIRRangeLoopNat stepBody idxVar (cur + 1) k env' h'

def evalIRStmt (env : IREnv) (h : SepHeap) : IRStmt → Result IRStep
  | .noop => .ok (.next env h)
  | .seq s1 s2 => do
    match ← evalIRStmt env h s1 with
    | .next env' h' => evalIRStmt env' h' s2
    | .returned v h' => .ok (.returned v h')
  | .decl name rhs => do
    let v ← evalIRExpr env h rhs
    .ok (.next (envSet env name v) h)
  | .assign name rhs => do
    let v ← evalIRExpr env h rhs
    .ok (.next (envSet env name v) h)
  | .ifStmt cond thn els => do
    match ← evalIRExpr env h cond with
    | .vBool true => evalIRStmt env h thn
    | .vBool false => evalIRStmt env h els
    | _ => .ub "type mismatch in ifStmt condition"
  | .ret e => do
    let v ← evalIRExpr env h e
    .ok (.returned v h)
  | .retVoid => .ok (.returned .vUnit h)
  | .writeU64LE p v => do
    match ← evalIRExpr env h p with
    | .vPtr ptr =>
      match ← evalIRExpr env h v with
      | .vU64 val => do
        let h' ← writeU64LE h ptr val
        .ok (.next env h')
      | _ => .ub "type mismatch in writeU64LE"
    | _ => .ub "type mismatch in writeU64LE"
  | .writeByte p v => do
    match ← evalIRExpr env h p with
    | .vPtr ptr =>
      match ← evalIRExpr env h v with
      | .vU8 val => do
        let h' ← writeByte h ptr val
        .ok (.next env h')
      | _ => .ub "type mismatch in writeByte"
    | _ => .ub "type mismatch in writeByte"
  | .retTuple a b => do
    let va ← evalIRExpr env h a
    let vb ← evalIRExpr env h b
    .ok (.returned (.vTuple va vb) h)
  | .rangeLoop idxVar lo hi body => do
    match ← evalIRExpr env h lo with
    | .vI64 l =>
      match ← evalIRExpr env h hi with
      | .vI64 r =>
        if l.toInt < r.toInt then
          evalIRRangeLoopNat (fun e hp => evalIRStmt e hp body) idxVar
            l.toInt (r.toInt - l.toInt).toNat env h
        else .ok (.next env h)
      | _ => .ub "type mismatch in rangeLoop"
    | _ => .ub "type mismatch in rangeLoop"

def bindIRParams : List String → List IRVal → Result IREnv
  | [], [] => .ok []
  | _ :: _, [] => .ub "argument count mismatch"
  | [], _ :: _ => .ub "argument count mismatch"
  | name :: names, v :: vs => do
    let env ← bindIRParams names vs
    .ok (envSet env name v)

def evalIRProc (p : IRProc) (args : List IRVal) (h : SepHeap) :
    Result (IRVal × SepHeap) := do
  let env ← bindIRParams p.params args
  match ← evalIRStmt env h p.body with
  | .returned v h' => .ok (v, h')
  | .next _ h' => .ok (.vUnit, h')

@[simp]
theorem result_bind_ok {α β : Type u} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x :=
  rfl

@[simp]
theorem result_bind_ub {α β : Type u} (m : String) (f : α → Result β) :
    (Result.ub m >>= f) = Result.ub m :=
  rfl

@[simp]
theorem result_pure_eq {α : Type u} (x : α) :
    (pure x : Result α) = Result.ok x :=
  rfl

@[simp]
theorem envLookup_nil (name : String) : envLookup [] name = none :=
  rfl

@[simp]
theorem envLookup_cons_eq {n name : String} {v : IRVal} {rest : IREnv}
    (h : n = name) : envLookup ((n, v) :: rest) name = some v := by
  simp [envLookup, h]

@[simp]
theorem envLookup_cons_ne {n name : String} {v : IRVal} {rest : IREnv}
    (h : n ≠ name) : envLookup ((n, v) :: rest) name = envLookup rest name := by
  simp [envLookup, h]

@[simp]
theorem envSet_nil (name : String) (v : IRVal) :
    envSet [] name v = [(name, v)] :=
  rfl

@[simp]
theorem envSet_cons_eq {n name : String} {old v : IRVal} {rest : IREnv}
    (h : n = name) : envSet ((n, old) :: rest) name v = (n, v) :: rest := by
  simp [envSet, h]

@[simp]
theorem envSet_cons_ne {n name : String} {old v : IRVal} {rest : IREnv}
    (h : n ≠ name) :
    envSet ((n, old) :: rest) name v = (n, old) :: envSet rest name v := by
  simp [envSet, h]

@[simp]
theorem envLookup_envSet (env : IREnv) (name : String) (v : IRVal) :
    envLookup (envSet env name v) name = some v := by
  induction env with
  | nil => simp [envSet]
  | cons head tail ih =>
    obtain ⟨n, old⟩ := head
    by_cases h : n = name <;> simp [envSet, h, ih]

theorem envLookup_envSet_of_ne {other name : String} (h : other ≠ name)
    (env : IREnv) (v : IRVal) :
    envLookup (envSet env name v) other = envLookup env other := by
  have hne : name ≠ other := fun hh => h hh.symm
  induction env with
  | nil => simp [envSet, envLookup, hne]
  | cons head tail ih =>
    obtain ⟨n, old⟩ := head
    by_cases h1 : n = name <;> by_cases h2 : n = other <;>
      simp [envSet, envLookup, h1, h2, h, hne, ih]

@[simp]
theorem evalIRExpr_litBool (env : IREnv) (h : SepHeap) (b : OdinBool) :
    evalIRExpr env h (.litBool b) = .ok (.vBool b) := by
  simp [evalIRExpr]

@[simp]
theorem evalIRExpr_litU8 (env : IREnv) (h : SepHeap) (v : U8) :
    evalIRExpr env h (.litU8 v) = .ok (.vU8 v) := by
  simp [evalIRExpr]

@[simp]
theorem evalIRExpr_litI64 (env : IREnv) (h : SepHeap) (v : I64) :
    evalIRExpr env h (.litI64 v) = .ok (.vI64 v) := by
  simp [evalIRExpr]

@[simp]
theorem evalIRExpr_litU64 (env : IREnv) (h : SepHeap) (v : U64) :
    evalIRExpr env h (.litU64 v) = .ok (.vU64 v) := by
  simp [evalIRExpr]

@[simp]
theorem evalIRExpr_var_some {env : IREnv} {h : SepHeap} {name : String}
    {v : IRVal} (hv : envLookup env name = some v) :
    evalIRExpr env h (.var name) = .ok v := by
  simp [evalIRExpr, hv]

@[simp]
theorem evalIRExpr_var_none {env : IREnv} {h : SepHeap} {name : String}
    (hv : envLookup env name = none) :
    evalIRExpr env h (.var name) = .ub ("unbound variable: " ++ name) := by
  simp [evalIRExpr, hv]

@[simp]
theorem evalIRExpr_unNot {env : IREnv} {h : SepHeap} {e : IRExpr} {b : OdinBool}
    (he : evalIRExpr env h e = .ok (.vBool b)) :
    evalIRExpr env h (.unNot e) = .ok (.vBool (!b)) := by
  simp [evalIRExpr, he]

@[simp]
theorem evalIRExpr_binAddU8 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U8} (ha : evalIRExpr env h a = .ok (.vU8 x))
    (hb : evalIRExpr env h b = .ok (.vU8 y)) :
    evalIRExpr env h (.binAddU8 a b) = .ok (.vU8 (x + y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binSubU8 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U8} (ha : evalIRExpr env h a = .ok (.vU8 x))
    (hb : evalIRExpr env h b = .ok (.vU8 y)) :
    evalIRExpr env h (.binSubU8 a b) = .ok (.vU8 (x - y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binAddI64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : I64} (ha : evalIRExpr env h a = .ok (.vI64 x))
    (hb : evalIRExpr env h b = .ok (.vI64 y)) :
    evalIRExpr env h (.binAddI64 a b) = .ok (.vI64 (x + y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binAddU64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U64} (ha : evalIRExpr env h a = .ok (.vU64 x))
    (hb : evalIRExpr env h b = .ok (.vU64 y)) :
    evalIRExpr env h (.binAddU64 a b) = .ok (.vU64 (x + y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binMulU64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U64} (ha : evalIRExpr env h a = .ok (.vU64 x))
    (hb : evalIRExpr env h b = .ok (.vU64 y)) :
    evalIRExpr env h (.binMulU64 a b) = .ok (.vU64 (x * y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binXorU64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U64} (ha : evalIRExpr env h a = .ok (.vU64 x))
    (hb : evalIRExpr env h b = .ok (.vU64 y)) :
    evalIRExpr env h (.binXorU64 a b) = .ok (.vU64 (x ^^^ y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binShrU64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y z : U64} (ha : evalIRExpr env h a = .ok (.vU64 x))
    (hb : evalIRExpr env h b = .ok (.vU64 y)) (hz : u64Shr x y = .ok z) :
    evalIRExpr env h (.binShrU64 a b) = .ok (.vU64 z) := by
  simp [evalIRExpr, ha, hb, hz]

@[simp]
theorem evalIRExpr_binShlU64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y z : U64} (ha : evalIRExpr env h a = .ok (.vU64 x))
    (hb : evalIRExpr env h b = .ok (.vU64 y)) (hz : u64Shl x y = .ok z) :
    evalIRExpr env h (.binShlU64 a b) = .ok (.vU64 z) := by
  simp [evalIRExpr, ha, hb, hz]

@[simp]
theorem evalIRExpr_binAndU64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U64} (ha : evalIRExpr env h a = .ok (.vU64 x))
    (hb : evalIRExpr env h b = .ok (.vU64 y)) :
    evalIRExpr env h (.binAndU64 a b) = .ok (.vU64 (x &&& y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binOrU64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U64} (ha : evalIRExpr env h a = .ok (.vU64 x))
    (hb : evalIRExpr env h b = .ok (.vU64 y)) :
    evalIRExpr env h (.binOrU64 a b) = .ok (.vU64 (x ||| y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binEqU8 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U8} (ha : evalIRExpr env h a = .ok (.vU8 x))
    (hb : evalIRExpr env h b = .ok (.vU8 y)) :
    evalIRExpr env h (.binEqU8 a b) = .ok (.vBool (x == y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binLeU8 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U8} (ha : evalIRExpr env h a = .ok (.vU8 x))
    (hb : evalIRExpr env h b = .ok (.vU8 y)) :
    evalIRExpr env h (.binLeU8 a b) = .ok (.vBool (decide (x ≤ y))) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binGeU8 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U8} (ha : evalIRExpr env h a = .ok (.vU8 x))
    (hb : evalIRExpr env h b = .ok (.vU8 y)) :
    evalIRExpr env h (.binGeU8 a b) = .ok (.vBool (decide (x ≥ y))) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binEqU64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U64} (ha : evalIRExpr env h a = .ok (.vU64 x))
    (hb : evalIRExpr env h b = .ok (.vU64 y)) :
    evalIRExpr env h (.binEqU64 a b) = .ok (.vBool (x == y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binNeU64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U64} (ha : evalIRExpr env h a = .ok (.vU64 x))
    (hb : evalIRExpr env h b = .ok (.vU64 y)) :
    evalIRExpr env h (.binNeU64 a b) = .ok (.vBool (x != y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binLtU64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : U64} (ha : evalIRExpr env h a = .ok (.vU64 x))
    (hb : evalIRExpr env h b = .ok (.vU64 y)) :
    evalIRExpr env h (.binLtU64 a b) = .ok (.vBool (x < y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binAndBool_false_left {env : IREnv} {h : SepHeap}
    {a b : IRExpr} (ha : evalIRExpr env h a = .ok (.vBool false)) :
    evalIRExpr env h (.binAndBool a b) = .ok (.vBool false) := by
  simp [evalIRExpr, ha]

@[simp]
theorem evalIRExpr_binAndBool_true_left {env : IREnv} {h : SepHeap}
    {a b : IRExpr} {y : OdinBool}
    (ha : evalIRExpr env h a = .ok (.vBool true))
    (hb : evalIRExpr env h b = .ok (.vBool y)) :
    evalIRExpr env h (.binAndBool a b) = .ok (.vBool y) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binOrBool_true_left {env : IREnv} {h : SepHeap}
    {a b : IRExpr} (ha : evalIRExpr env h a = .ok (.vBool true)) :
    evalIRExpr env h (.binOrBool a b) = .ok (.vBool true) := by
  simp [evalIRExpr, ha]

@[simp]
theorem evalIRExpr_binOrBool_false_left {env : IREnv} {h : SepHeap}
    {a b : IRExpr} {y : OdinBool}
    (ha : evalIRExpr env h a = .ok (.vBool false))
    (hb : evalIRExpr env h b = .ok (.vBool y)) :
    evalIRExpr env h (.binOrBool a b) = .ok (.vBool y) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_castI64ToU64 {env : IREnv} {h : SepHeap} {e : IRExpr}
    {x : I64} (he : evalIRExpr env h e = .ok (.vI64 x)) :
    evalIRExpr env h (.castI64ToU64 e) = .ok (.vU64 x.toUInt64) := by
  simp [evalIRExpr, he]

@[simp]
theorem evalIRExpr_castU64ToI64 {env : IREnv} {h : SepHeap} {e : IRExpr}
    {x : U64} (he : evalIRExpr env h e = .ok (.vU64 x)) :
    evalIRExpr env h (.castU64ToI64 e) = .ok (.vI64 x.toInt64) := by
  simp [evalIRExpr, he]

@[simp]
theorem evalIRExpr_ternary_true {env : IREnv} {h : SepHeap} {c t f : IRExpr}
    {v : IRVal} (hc : evalIRExpr env h c = .ok (.vBool true))
    (ht : evalIRExpr env h t = .ok v) :
    evalIRExpr env h (.ternary c t f) = .ok v := by
  simp [evalIRExpr, hc, ht]

@[simp]
theorem evalIRExpr_ternary_false {env : IREnv} {h : SepHeap} {c t f : IRExpr}
    {v : IRVal} (hc : evalIRExpr env h c = .ok (.vBool false))
    (hf : evalIRExpr env h f = .ok v) :
    evalIRExpr env h (.ternary c t f) = .ok v := by
  simp [evalIRExpr, hc, hf]

@[simp]
theorem evalIRExpr_ptrAdd {env : IREnv} {h : SepHeap} {p off : IRExpr}
    {ptr q : Ptr} {d : I64}
    (hp : evalIRExpr env h p = .ok (.vPtr ptr))
    (ho : evalIRExpr env h off = .ok (.vI64 d))
    (hadd : ptrAdd ptr d = .ok q) :
    evalIRExpr env h (.ptrAdd p off) = .ok (.vPtr q) := by
  simp [evalIRExpr, hp, ho, hadd]

@[simp]
theorem evalIRExpr_readU64LE {env : IREnv} {h : SepHeap} {p : IRExpr}
    {ptr : Ptr} {v : U64}
    (hp : evalIRExpr env h p = .ok (.vPtr ptr))
    (hr : readU64LE h ptr = .ok v) :
    evalIRExpr env h (.readU64LE p) = .ok (.vU64 v) := by
  simp [evalIRExpr, hp, hr]

@[simp]
theorem evalIRExpr_readByte {env : IREnv} {h : SepHeap} {p : IRExpr}
    {ptr : Ptr} {v : U8}
    (hp : evalIRExpr env h p = .ok (.vPtr ptr))
    (hr : readByte h ptr = .ok v) :
    evalIRExpr env h (.readByte p) = .ok (.vU8 v) := by
  simp [evalIRExpr, hp, hr]

@[simp]
theorem evalIRExpr_litBytes (env : IREnv) (h : SepHeap) (arr : Array U8) :
    evalIRExpr env h (.litBytes arr) = .ok (.vSlice arr) := by
  simp [evalIRExpr]

@[simp]
theorem evalIRExpr_sliceLen {env : IREnv} {h : SepHeap} {e : IRExpr}
    {arr : Array U8} {n : I64}
    (he : evalIRExpr env h e = .ok (.vSlice arr))
    (hn : sliceLen arr = .ok n) :
    evalIRExpr env h (.sliceLen e) = .ok (.vI64 n) := by
  simp [evalIRExpr, he, hn]

@[simp]
theorem evalIRExpr_sliceGet {env : IREnv} {h : SepHeap} {s idx : IRExpr}
    {arr : Array U8} {i : I64} {b : U8}
    (hs : evalIRExpr env h s = .ok (.vSlice arr))
    (hi : evalIRExpr env h idx = .ok (.vI64 i))
    (hb : sliceGet arr i = .ok b) :
    evalIRExpr env h (.sliceGet s idx) = .ok (.vU8 b) := by
  simp [evalIRExpr, hs, hi, hb]

@[simp]
theorem evalIRExpr_sliceSub {env : IREnv} {h : SepHeap} {s lo hi : IRExpr}
    {arr sub : Array U8} {l r : I64}
    (hs : evalIRExpr env h s = .ok (.vSlice arr))
    (hlo : evalIRExpr env h lo = .ok (.vI64 l))
    (hhi : evalIRExpr env h hi = .ok (.vI64 r))
    (hsub : sliceSub arr l r = .ok sub) :
    evalIRExpr env h (.sliceSub s lo hi) = .ok (.vSlice sub) := by
  simp [evalIRExpr, hs, hlo, hhi, hsub]

@[simp]
theorem evalIRExpr_binSubI64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : I64} (ha : evalIRExpr env h a = .ok (.vI64 x))
    (hb : evalIRExpr env h b = .ok (.vI64 y)) :
    evalIRExpr env h (.binSubI64 a b) = .ok (.vI64 (x - y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binLtI64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : I64} (ha : evalIRExpr env h a = .ok (.vI64 x))
    (hb : evalIRExpr env h b = .ok (.vI64 y)) :
    evalIRExpr env h (.binLtI64 a b) = .ok (.vBool (x < y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binLeI64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : I64} (ha : evalIRExpr env h a = .ok (.vI64 x))
    (hb : evalIRExpr env h b = .ok (.vI64 y)) :
    evalIRExpr env h (.binLeI64 a b) = .ok (.vBool (x <= y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRExpr_binGeI64 {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {x y : I64} (ha : evalIRExpr env h a = .ok (.vI64 x))
    (hb : evalIRExpr env h b = .ok (.vI64 y)) :
    evalIRExpr env h (.binGeI64 a b) = .ok (.vBool (x >= y)) := by
  simp [evalIRExpr, ha, hb]

@[simp]
theorem evalIRStmt_noop (env : IREnv) (h : SepHeap) :
    evalIRStmt env h .noop = .ok (.next env h) := by
  simp [evalIRStmt]

@[simp]
theorem evalIRStmt_seq_next {env env' : IREnv} {h h' : SepHeap}
    {s1 s2 : IRStmt} (h1 : evalIRStmt env h s1 = .ok (.next env' h')) :
    evalIRStmt env h (.seq s1 s2) = evalIRStmt env' h' s2 := by
  simp [evalIRStmt, h1]

@[simp]
theorem evalIRStmt_seq_returned {env : IREnv} {h h' : SepHeap}
    {s1 s2 : IRStmt} {v : IRVal}
    (h1 : evalIRStmt env h s1 = .ok (.returned v h')) :
    evalIRStmt env h (.seq s1 s2) = .ok (.returned v h') := by
  simp [evalIRStmt, h1]

@[simp]
theorem evalIRStmt_decl {env : IREnv} {h : SepHeap} {name : String}
    {rhs : IRExpr} {v : IRVal} (hr : evalIRExpr env h rhs = .ok v) :
    evalIRStmt env h (.decl name rhs) = .ok (.next (envSet env name v) h) := by
  simp [evalIRStmt, hr]

@[simp]
theorem evalIRStmt_assign {env : IREnv} {h : SepHeap} {name : String}
    {rhs : IRExpr} {v : IRVal} (hr : evalIRExpr env h rhs = .ok v) :
    evalIRStmt env h (.assign name rhs) = .ok (.next (envSet env name v) h) := by
  simp [evalIRStmt, hr]

@[simp]
theorem evalIRStmt_ifStmt_true {env : IREnv} {h : SepHeap}
    {cond : IRExpr} {thn els : IRStmt}
    (hc : evalIRExpr env h cond = .ok (.vBool true)) :
    evalIRStmt env h (.ifStmt cond thn els) = evalIRStmt env h thn := by
  simp [evalIRStmt, hc]

@[simp]
theorem evalIRStmt_ifStmt_false {env : IREnv} {h : SepHeap}
    {cond : IRExpr} {thn els : IRStmt}
    (hc : evalIRExpr env h cond = .ok (.vBool false)) :
    evalIRStmt env h (.ifStmt cond thn els) = evalIRStmt env h els := by
  simp [evalIRStmt, hc]

@[simp]
theorem evalIRStmt_ret {env : IREnv} {h : SepHeap} {e : IRExpr} {v : IRVal}
    (he : evalIRExpr env h e = .ok v) :
    evalIRStmt env h (.ret e) = .ok (.returned v h) := by
  simp [evalIRStmt, he]

@[simp]
theorem evalIRStmt_retVoid (env : IREnv) (h : SepHeap) :
    evalIRStmt env h .retVoid = .ok (.returned .vUnit h) := by
  simp [evalIRStmt]

@[simp]
theorem evalIRStmt_writeU64LE {env : IREnv} {h h' : SepHeap}
    {p v : IRExpr} {ptr : Ptr} {val : U64}
    (hp : evalIRExpr env h p = .ok (.vPtr ptr))
    (hv : evalIRExpr env h v = .ok (.vU64 val))
    (hw : writeU64LE h ptr val = .ok h') :
    evalIRStmt env h (.writeU64LE p v) = .ok (.next env h') := by
  simp [evalIRStmt, hp, hv, hw]

@[simp]
theorem evalIRStmt_writeByte {env : IREnv} {h h' : SepHeap}
    {p v : IRExpr} {ptr : Ptr} {val : U8}
    (hp : evalIRExpr env h p = .ok (.vPtr ptr))
    (hv : evalIRExpr env h v = .ok (.vU8 val))
    (hw : writeByte h ptr val = .ok h') :
    evalIRStmt env h (.writeByte p v) = .ok (.next env h') := by
  simp [evalIRStmt, hp, hv, hw]

@[simp]
theorem evalIRStmt_retTuple {env : IREnv} {h : SepHeap} {a b : IRExpr}
    {va vb : IRVal} (ha : evalIRExpr env h a = .ok va)
    (hb : evalIRExpr env h b = .ok vb) :
    evalIRStmt env h (.retTuple a b) = .ok (.returned (.vTuple va vb) h) := by
  simp [evalIRStmt, ha, hb]

@[simp]
theorem evalIRStmt_rangeLoop_lt {env : IREnv} {h : SepHeap}
    {idxVar : String} {lo hi : IRExpr} {body : IRStmt} {l r : I64}
    (hlo : evalIRExpr env h lo = .ok (.vI64 l))
    (hhi : evalIRExpr env h hi = .ok (.vI64 r))
    (hlt : l.toInt < r.toInt) :
    evalIRStmt env h (.rangeLoop idxVar lo hi body) =
      evalIRRangeLoopNat (fun e hp => evalIRStmt e hp body) idxVar
        l.toInt (r.toInt - l.toInt).toNat env h := by
  simp [evalIRStmt, hlo, hhi, hlt]

@[simp]
theorem evalIRStmt_rangeLoop_not_lt {env : IREnv} {h : SepHeap}
    {idxVar : String} {lo hi : IRExpr} {body : IRStmt} {l r : I64}
    (hlo : evalIRExpr env h lo = .ok (.vI64 l))
    (hhi : evalIRExpr env h hi = .ok (.vI64 r))
    (hlt : ¬ l.toInt < r.toInt) :
    evalIRStmt env h (.rangeLoop idxVar lo hi body) = .ok (.next env h) := by
  simp [evalIRStmt, hlo, hhi, hlt]

@[simp]
theorem evalIRRangeLoopNat_zero
    (stepBody : IREnv → SepHeap → Result IRStep)
    (idxVar : String) (cur : Int) (env : IREnv) (h : SepHeap) :
    evalIRRangeLoopNat stepBody idxVar cur 0 env h = .ok (.next env h) :=
  rfl

@[simp]
theorem evalIRRangeLoopNat_succ
    (stepBody : IREnv → SepHeap → Result IRStep)
    (idxVar : String) (cur : Int) (k : Nat) (env : IREnv) (h : SepHeap) :
    evalIRRangeLoopNat stepBody idxVar cur (k + 1) env h =
      (stepBody (envSet env idxVar (.vI64 (Int64.ofInt cur))) h >>= fun step =>
        match step with
        | .returned v h' => .ok (.returned v h')
        | .next env' h' =>
          evalIRRangeLoopNat stepBody idxVar (cur + 1) k env' h') :=
  rfl

@[simp]
theorem evalIRRangeLoopNat_succ_next
    {stepBody : IREnv → SepHeap → Result IRStep}
    {idxVar : String} {cur : Int} {k : Nat}
    {env env' : IREnv} {h h' : SepHeap}
    (hstep : stepBody (envSet env idxVar (.vI64 (Int64.ofInt cur))) h =
      .ok (.next env' h')) :
    evalIRRangeLoopNat stepBody idxVar cur (k + 1) env h =
      evalIRRangeLoopNat stepBody idxVar (cur + 1) k env' h' := by
  simp [evalIRRangeLoopNat, hstep]

@[simp]
theorem evalIRRangeLoopNat_succ_returned
    {stepBody : IREnv → SepHeap → Result IRStep}
    {idxVar : String} {cur : Int} {k : Nat}
    {env : IREnv} {h h' : SepHeap} {v : IRVal}
    (hstep : stepBody (envSet env idxVar (.vI64 (Int64.ofInt cur))) h =
      .ok (.returned v h')) :
    evalIRRangeLoopNat stepBody idxVar cur (k + 1) env h =
      .ok (.returned v h') := by
  simp [evalIRRangeLoopNat, hstep]

@[simp]
theorem bindIRParams_nil : bindIRParams [] [] = .ok [] :=
  rfl

@[simp]
theorem bindIRParams_cons {name : String} {names : List String}
    {v : IRVal} {vs : List IRVal} :
    bindIRParams (name :: names) (v :: vs)
      = (bindIRParams names vs >>= fun env => .ok (envSet env name v)) :=
  rfl

@[simp]
theorem bindIRParams_cons_nil {name : String} {names : List String} :
    bindIRParams (name :: names) [] = .ub "argument count mismatch" :=
  rfl

@[simp]
theorem bindIRParams_nil_cons {v : IRVal} {vs : List IRVal} :
    bindIRParams [] (v :: vs) = .ub "argument count mismatch" :=
  rfl

@[simp]
theorem evalIRProc_returned {p : IRProc} {args : List IRVal} {h h' : SepHeap}
    {env : IREnv} {v : IRVal}
    (hbind : bindIRParams p.params args = .ok env)
    (hbody : evalIRStmt env h p.body = .ok (.returned v h')) :
    evalIRProc p args h = .ok (v, h') := by
  simp [evalIRProc, hbind, hbody]

@[simp]
theorem evalIRProc_next {p : IRProc} {args : List IRVal} {h h' : SepHeap}
    {env env' : IREnv}
    (hbind : bindIRParams p.params args = .ok env)
    (hbody : evalIRStmt env h p.body = .ok (.next env' h')) :
    evalIRProc p args h = .ok (.vUnit, h') := by
  simp [evalIRProc, hbind, hbody]

end LeadinTrusted
