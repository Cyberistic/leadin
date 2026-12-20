/-!
# LeadinTrusted.Semantics

Minimal, auditable Odin abstract-machine semantics for `leadin'`.
Every partial or UB-capable Odin operation returns `Result α` so undefined
behavior (division by zero, out-of-range shift, out-of-bounds indexing, loop
non-termination) is explicit and impossible to silently ignore.
-/

namespace LeadinTrusted

inductive Result (α : Type u) where
  | ok (val : α)
  | ub (msg : String)
  deriving DecidableEq, Repr

instance : Monad Result where
  pure := Result.ok
  bind r f := match r with
    | .ok x => f x
    | .ub m => .ub m

abbrev U8 := UInt8
abbrev U16 := UInt16
abbrev U32 := UInt32
abbrev U64 := UInt64
abbrev I8 := Int8
abbrev I16 := Int16
abbrev I32 := Int32
abbrev I64 := Int64
abbrev OdinInt := Int64
abbrev OdinUint := UInt64
abbrev OdinFloat32 := UInt32
abbrev OdinFloat64 := Float
abbrev OdinBool := Bool
abbrev OdinSlice (α : Type u) := Array α
abbrev OdinString := Array UInt8

def i64MinInt : Int := -(2 ^ 63)
def i64MaxInt : Int := 2 ^ 63 - 1
def u32MaxNat : Nat := 2 ^ 32 - 1

def i64Div (a b : Int64) : Result Int64 :=
  if b == 0 then .ub "division by zero (i64)"
  else if a.toInt == i64MinInt && b.toInt == -1 then .ub "signed division overflow (i64)"
  else .ok (Int64.ofInt (a.toInt.tdiv b.toInt))

def i64Rem (a b : Int64) : Result Int64 :=
  if b == 0 then .ub "remainder by zero (i64)"
  else if a.toInt == i64MinInt && b.toInt == -1 then .ub "signed remainder overflow (i64)"
  else .ok (Int64.ofInt (a.toInt.tmod b.toInt))

def u64Div (a b : UInt64) : Result UInt64 :=
  if b == 0 then .ub "division by zero (u64)" else .ok (a / b)

def u64Rem (a b : UInt64) : Result UInt64 :=
  if b == 0 then .ub "remainder by zero (u64)" else .ok (a % b)

def u8Div (a b : UInt8) : Result UInt8 :=
  if b == 0 then .ub "division by zero (u8)" else .ok (a / b)

def u8Rem (a b : UInt8) : Result UInt8 :=
  if b == 0 then .ub "remainder by zero (u8)" else .ok (a % b)

def u16Div (a b : UInt16) : Result UInt16 :=
  if b == 0 then .ub "division by zero (u16)" else .ok (a / b)

def u16Rem (a b : UInt16) : Result UInt16 :=
  if b == 0 then .ub "remainder by zero (u16)" else .ok (a % b)

def i32Div (a b : Int32) : Result Int32 :=
  if b == 0 then .ub "division by zero (i32)"
  else if a.toInt == -(2 ^ 31) && b.toInt == -1 then .ub "signed division overflow (i32)"
  else .ok (Int32.ofInt (a.toInt.tdiv b.toInt))

def i32Rem (a b : Int32) : Result Int32 :=
  if b == 0 then .ub "remainder by zero (i32)"
  else if a.toInt == -(2 ^ 31) && b.toInt == -1 then .ub "signed remainder overflow (i32)"
  else .ok (Int32.ofInt (a.toInt.tmod b.toInt))

def u32Div (a b : UInt32) : Result UInt32 :=
  if b == 0 then .ub "division by zero (u32)" else .ok (a / b)

def u32Rem (a b : UInt32) : Result UInt32 :=
  if b == 0 then .ub "remainder by zero (u32)" else .ok (a % b)

def u64Shl (a b : UInt64) : Result UInt64 :=
  if b.toNat >= 64 then .ub "shift left >= 64 (u64)" else .ok (a <<< b)

def u64Shr (a b : UInt64) : Result UInt64 :=
  if b.toNat >= 64 then .ub "shift right >= 64 (u64)" else .ok (a >>> b)

def i64Shl (a b : Int64) : Result Int64 :=
  if b.toInt < 0 || b.toInt >= 64 then .ub "shift left out of range (i64)"
  else .ok (a <<< Int64.ofInt b.toInt)

def i64Shr (a b : Int64) : Result Int64 :=
  if b.toInt < 0 || b.toInt >= 64 then .ub "shift right out of range (i64)"
  else .ok (a >>> Int64.ofInt b.toInt)

def i32Shl (a b : Int32) : Result Int32 :=
  if b.toInt < 0 || b.toInt >= 32 then .ub "shift left out of range (i32)"
  else .ok (a <<< Int32.ofInt b.toInt)

def i32Shr (a b : Int32) : Result Int32 :=
  if b.toInt < 0 || b.toInt >= 32 then .ub "shift right out of range (i32)"
  else .ok (a >>> Int32.ofInt b.toInt)

def u8Shl (a b : UInt8) : Result UInt8 :=
  if b.toNat >= 8 then .ub "shift left >= 8 (u8)" else .ok (a <<< b)

def u8Shr (a b : UInt8) : Result UInt8 :=
  if b.toNat >= 8 then .ub "shift right >= 8 (u8)" else .ok (a >>> b)

def u16Shl (a b : UInt16) : Result UInt16 :=
  if b.toNat >= 16 then .ub "shift left >= 16 (u16)" else .ok (a <<< b)

def u16Shr (a b : UInt16) : Result UInt16 :=
  if b.toNat >= 16 then .ub "shift right >= 16 (u16)" else .ok (a >>> b)

def u32Shl (a b : UInt32) : Result UInt32 :=
  if b.toNat >= 32 then .ub "shift left >= 32 (u32)" else .ok (a <<< b)

def u32Shr (a b : UInt32) : Result UInt32 :=
  if b.toNat >= 32 then .ub "shift right >= 32 (u32)" else .ok (a >>> b)

def i64SaturatingAdd (a b : Int64) : Result Int64 :=
  let s := a.toInt + b.toInt
  if s > i64MaxInt then .ok (Int64.ofInt i64MaxInt)
  else if s < i64MinInt then .ok (Int64.ofInt i64MinInt)
  else .ok (Int64.ofInt s)

def i64OverflowAdd (a b : Int64) : Result (Int64 × Bool) :=
  let s := a.toInt + b.toInt
  let over := s > i64MaxInt || s < i64MinInt
  .ok (Int64.ofInt s, over)

def i64OverflowMul (a b : Int64) : Result (Int64 × Bool) :=
  let p := a.toInt * b.toInt
  let over := p > i64MaxInt || p < i64MinInt
  .ok (Int64.ofInt p, over)

def odinMinI64 (a b : Int64) : Int64 := if a <= b then a else b
def odinMaxI64 (a b : Int64) : Int64 := if a >= b then a else b

def odinClampI64 (x lo hi : Int64) : Int64 :=
  if x < lo then lo else if x > hi then hi else x

def odinAbsI64 (x : Int64) : Int64 := if x < 0 then -x else x

def odinFloatIsNaN (f : Float) : Bool := f.isNaN
def odinFloatCeil (f : Float) : Float := f.ceil

def i64ToF64 (x : Int64) : Float := Float.ofInt x.toInt
def u64ToF64 (x : UInt64) : Float := Float.ofNat x.toNat
def u64BitsToF64 (x : UInt64) : Float := Float.ofBits x
def f64ToU64Bits (x : Float) : UInt64 := Float.toBits x
def f64ToI64 (x : Float) : Int64 := Float.toInt64 x
def i64ToU64 (x : Int64) : UInt64 := x.toUInt64
def u64ToI64 (x : UInt64) : Int64 := x.toInt64
def i64ToU8 (x : Int64) : UInt8 := x.toUInt64.toUInt8
def u8ToI64 (x : UInt8) : Int64 := Int64.ofNat x.toNat
def u8ToU64 (x : UInt8) : UInt64 := x.toUInt64
def u64ToU8 (x : UInt64) : UInt8 := x.toUInt8
def i64ToI32 (x : Int64) : Int32 := x.toInt32
def i32ToI64 (x : Int32) : Int64 := x.toInt64
def i64ToU32 (x : Int64) : UInt32 := x.toUInt64.toUInt32
def u32ToI64 (x : UInt32) : Int64 := Int64.ofNat x.toNat
def u32ToU64 (x : UInt32) : UInt64 := x.toUInt64
def u64ToU32 (x : UInt64) : UInt32 := x.toUInt32
def u16ToU32 (x : UInt16) : UInt32 := x.toUInt32
def u16ToU64 (x : UInt16) : UInt64 := x.toUInt64
def u16ToI64 (x : UInt16) : Int64 := Int64.ofNat x.toNat
def u16ToU8 (x : UInt16) : UInt8 := x.toUInt8
def i64ToU16 (x : Int64) : UInt16 := x.toUInt64.toUInt16
def u32ToU16 (x : UInt32) : UInt16 := x.toUInt16
def u64ToU16 (x : UInt64) : UInt16 := x.toUInt16
def u8ToU16 (x : UInt8) : UInt16 := x.toUInt16
def u8ToU32 (x : UInt8) : UInt32 := x.toUInt32
def u32ToU8 (x : UInt32) : UInt8 := x.toUInt8
def i64ToI8 (x : Int64) : Int8 := x.toInt8
def i8ToU8 (x : Int8) : UInt8 := x.toUInt8
def i8ToI64 (x : Int8) : Int64 := x.toInt64
def i8ToU64 (x : Int8) : UInt64 := i64ToU64 (i8ToI64 x)
def u8ToI8 (x : UInt8) : Int8 := x.toInt8
def boolToI64 (b : Bool) : Int64 := if b then 1 else 0
def boolToU8 (b : Bool) : UInt8 := if b then 1 else 0
def boolToU64 (b : Bool) : UInt64 := if b then 1 else 0

def odinStringCompareAux (a b : Array UInt8) (i : Nat) : Int64 :=
  if h : i < a.size ∧ i < b.size then
    let ca := a[i]
    let cb := b[i]
    if ca < cb then -1
    else if ca > cb then 1
    else odinStringCompareAux a b (i + 1)
  else if a.size < b.size then -1
  else if a.size > b.size then 1
  else 0
termination_by min a.size b.size - i

def odinStringCompare (a b : Array UInt8) : Int64 :=
  odinStringCompareAux a b 0

def u64CountOnesAux (x : UInt64) : Nat → UInt64
  | 0 => 0
  | n + 1 => (if (x &&& 1) != 0 then (1 : UInt64) else 0) + u64CountOnesAux (x >>> 1) n

def u64CountOnes (x : UInt64) : UInt64 := u64CountOnesAux x 64

def u32RotateLeft (x : UInt32) (k : Int64) : UInt32 :=
  let s := UInt32.ofNat (Int.emod k.toInt 32).toNat
  if s == 0 then x else (x <<< s) ||| (x >>> ((32 : UInt32) - s))

def u64RotateLeft (x : UInt64) (k : Int64) : UInt64 :=
  let s := UInt64.ofNat (Int.emod k.toInt 64).toNat
  if s == 0 then x else (x <<< s) ||| (x >>> ((64 : UInt64) - s))

def sliceLen (s : Array α) : Result Int64 :=
  if (s.size : Int) > i64MaxInt then .ub "slice length overflows i64"
  else .ok (Int64.ofInt s.size)

def sliceGet (s : Array α) (idx : Int64) : Result α :=
  if h0 : idx.toInt < 0 then .ub "slice index negative"
  else
    let n := idx.toInt.toNat
    if h1 : n < s.size then .ok s[n]
    else .ub "slice index out of bounds"

def sliceGetU64 (s : Array α) (idx : UInt64) : Result α :=
  if h : idx.toNat < s.size then .ok s[idx.toNat]
  else .ub "slice index out of bounds (u64)"

def sliceSet (s : Array α) (idx : Int64) (val : α) : Result (Array α) :=
  if idx.toInt < 0 then .ub "slice index negative"
  else
    let n := idx.toInt.toNat
    if h : n < s.size then .ok (s.set n val h)
    else .ub "slice index out of bounds"

def sliceSetU64 (s : Array α) (idx : UInt64) (val : α) : Result (Array α) :=
  if h : idx.toNat < s.size then .ok (s.set idx.toNat val h)
  else .ub "slice index out of bounds (u64)"

def sliceSub (s : Array α) (lo hi : Int64) : Result (Array α) :=
  if lo.toInt < 0 then .ub "slice low index negative"
  else if lo.toInt > hi.toInt then .ub "slice low > high"
  else if hi.toInt.toNat > s.size then .ub "slice high index out of bounds"
  else .ok (s.extract lo.toInt.toNat hi.toInt.toNat)

def sliceCopyLoop (dst src : Array α) (dstOff srcOff rem : Nat) : Array α :=
  match rem with
  | 0 => dst
  | k + 1 =>
    if hd : dstOff < dst.size then
      if hs : srcOff < src.size then
        sliceCopyLoop (dst.set dstOff src[srcOff] hd) src (dstOff + 1) (srcOff + 1) k
      else dst
    else dst

def sliceCopyInto (dst : Array α) (lo hi : Int64) (src : Array α) : Result (Array α) :=
  if lo.toInt < 0 then .ub "slice low index negative"
  else if lo.toInt > hi.toInt then .ub "slice low > high"
  else if hi.toInt.toNat > dst.size then .ub "slice high index out of bounds"
  else
    let n := min (hi.toInt.toNat - lo.toInt.toNat) src.size
    .ok (sliceCopyLoop dst src lo.toInt.toNat 0 n)

def fixedGet {n : Nat} (a : Vector α n) (idx : UInt64) : Result α :=
  if h : idx.toNat < n then .ok a[idx.toNat]
  else .ub "fixed array index out of bounds (u64)"

def fixedGetI64 {n : Nat} (a : Vector α n) (idx : Int64) : Result α :=
  if idx.toInt < 0 then .ub "fixed array index negative"
  else
    let k := idx.toInt.toNat
    if h : k < n then .ok a[k]
    else .ub "fixed array index out of bounds (i64)"

def fixedSet {n : Nat} (a : Vector α n) (idx : UInt64) (val : α) : Result (Vector α n) :=
  if h : idx.toNat < n then .ok (a.set idx.toNat val h)
  else .ub "fixed array index out of bounds (u64)"

def fixedSetI64 {n : Nat} (a : Vector α n) (idx : Int64) (val : α) : Result (Vector α n) :=
  if idx.toInt < 0 then .ub "fixed array index negative"
  else
    let k := idx.toInt.toNat
    if h : k < n then .ok (a.set k val h)
    else .ub "fixed array index out of bounds (i64)"

def odinMakeSlice (n : Int64) (defaultVal : α) : Result (OdinSlice α) :=
  if n < (0 : Int64) then .ub "make: negative length"
  else .ok (Array.replicate n.toInt.toNat defaultVal)

def odinMakeDynSlice (n c : Int64) (defaultVal : α) : Result (OdinSlice α) :=
  if n < (0 : Int64) || c < n then .ub "make: invalid dynamic array length/capacity"
  else .ok (Array.replicate n.toInt.toNat defaultVal)

def odinInsertSorted {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: odinInsertSorted lt x ys

def odinSortList {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => odinInsertSorted lt x (odinSortList lt xs)

def odinSliceSort {α : Type} (lt : α → α → Bool) (s : OdinSlice α) : OdinSlice α :=
  (odinSortList lt s.toList).toArray

def arrayToFixed {α : Type} (n : Nat) (a : Array α) : Result (Vector α n) :=
  if h : a.size = n then .ok ⟨a, h⟩
  else .ub "fixed array slice writeback length mismatch"

def derefMut {α : Type u} (p : Option α) : Result α :=
  match p with
  | some v => .ok v
  | none => .ub "nil pointer dereference"

inductive LoopStep (σ ρ : Type) where
  | cont (s : σ)
  | brk (s : σ)
  | ret (r : ρ)
  deriving Repr

inductive LoopOut (σ ρ : Type) where
  | done (s : σ)
  | ret (r : ρ)
  deriving Repr

def rangeLoopNat (cur : Int) (rem : Nat) (s : σ)
    (body : Int64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  match rem with
  | 0 => .ok (.done s)
  | k + 1 => do
    match ← body (Int64.ofInt cur) s with
    | .cont s' => rangeLoopNat (cur + 1) k s' body
    | .brk s' => .ok (.done s')
    | .ret r => .ok (.ret r)

def rangeLoop (lo hi : Int64) (init : σ)
    (body : Int64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  if lo.toInt < hi.toInt then
    rangeLoopNat lo.toInt (hi.toInt - lo.toInt).toNat init body
  else
    .ok (.done init)

def rangeLoopIncl (lo hi : Int64) (init : σ)
    (body : Int64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  if lo.toInt <= hi.toInt then
    rangeLoopNat lo.toInt (hi.toInt - lo.toInt + 1).toNat init body
  else
    .ok (.done init)

def rangeLoopNatU64 (cur : Nat) (rem : Nat) (s : σ)
    (body : UInt64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  match rem with
  | 0 => .ok (.done s)
  | k + 1 => do
    match ← body (UInt64.ofNat cur) s with
    | .cont s' => rangeLoopNatU64 (cur + 1) k s' body
    | .brk s' => .ok (.done s')
    | .ret r => .ok (.ret r)

def rangeLoopU64 (lo hi : UInt64) (init : σ)
    (body : UInt64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  if lo.toNat < hi.toNat then
    rangeLoopNatU64 lo.toNat (hi.toNat - lo.toNat) init body
  else
    .ok (.done init)

def rangeLoopU64Incl (lo hi : UInt64) (init : σ)
    (body : UInt64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  if lo.toNat <= hi.toNat then
    rangeLoopNatU64 lo.toNat (hi.toNat - lo.toNat + 1) init body
  else
    .ok (.done init)

def rangeLoopNatU8 (cur : Nat) (rem : Nat) (s : σ)
    (body : UInt8 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  match rem with
  | 0 => .ok (.done s)
  | k + 1 => do
    match ← body (UInt8.ofNat cur) s with
    | .cont s' => rangeLoopNatU8 (cur + 1) k s' body
    | .brk s' => .ok (.done s')
    | .ret r => .ok (.ret r)

def rangeLoopU8 (lo hi : UInt8) (init : σ)
    (body : UInt8 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  if lo.toNat < hi.toNat then
    rangeLoopNatU8 lo.toNat (hi.toNat - lo.toNat) init body
  else
    .ok (.done init)

def rangeLoopU8Incl (lo hi : UInt8) (init : σ)
    (body : UInt8 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  if lo.toNat <= hi.toNat then
    rangeLoopNatU8 lo.toNat (hi.toNat - lo.toNat + 1) init body
  else
    .ok (.done init)

def sliceLoopAux (s : Array α) (idx : Nat) (st : σ)
    (body : α → Int64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  if h : idx < s.size then do
    match ← body s[idx] (Int64.ofInt idx) st with
    | .cont st' => sliceLoopAux s (idx + 1) st' body
    | .brk st' => .ok (.done st')
    | .ret r => .ok (.ret r)
  else
    .ok (.done st)
termination_by s.size - idx

def sliceLoop (s : Array α) (init : σ)
    (body : α → Int64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  if (s.size : Int) > i64MaxInt then .ub "slice length overflows i64"
  else sliceLoopAux s 0 init body

def whileLoop (fuel : Nat) (cond : σ → Result Bool)
    (body : σ → Result (LoopStep σ ρ)) (s : σ) : Result (LoopOut σ ρ) :=
  match fuel with
  | 0 => .ub "loop fuel exhausted"
  | fuel' + 1 => do
    if !(← cond s) then
      .ok (.done s)
    else
      match ← body s with
      | .cont s' => whileLoop fuel' cond body s'
      | .brk s' => .ok (.done s')
      | .ret r => .ok (.ret r)

def rangeLoopDownNat (cur : Int) (rem : Nat) (s : σ)
    (body : Int64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  match rem with
  | 0 => .ok (.done s)
  | k + 1 => do
    match ← body (Int64.ofInt cur) s with
    | .cont s' => rangeLoopDownNat (cur - 1) k s' body
    | .brk s' => .ok (.done s')
    | .ret r => .ok (.ret r)

def rangeLoopDown (hi lo : Int64) (init : σ)
    (body : Int64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  if lo.toInt ≤ hi.toInt then
    rangeLoopDownNat hi.toInt (hi.toInt - lo.toInt + 1).toNat init body
  else
    .ok (.done init)

def stepLoopNat (cur : Int) (step : Int) (rem : Nat) (s : σ)
    (body : Int64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  match rem with
  | 0 => .ok (.done s)
  | k + 1 => do
    match ← body (Int64.ofInt cur) s with
    | .cont s' => stepLoopNat (cur + step) step k s' body
    | .brk s' => .ok (.done s')
    | .ret r => .ok (.ret r)

def stepLoopLt (lo hi step : Int64) (init : σ)
    (body : Int64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  if step.toInt ≤ 0 then .ub "non-positive loop step"
  else if lo.toInt < hi.toInt then
    let rem := ((hi.toInt - lo.toInt - 1) / step.toInt + 1).toNat
    stepLoopNat lo.toInt step.toInt rem init body
  else
    .ok (.done init)

def stepLoopWindow (lo hi window step : Int64) (init : σ)
    (body : Int64 → σ → Result (LoopStep σ ρ)) : Result (LoopOut σ ρ) :=
  if step.toInt ≤ 0 then .ub "non-positive loop step"
  else if lo.toInt + window.toInt ≤ hi.toInt then
    let rem := ((hi.toInt - window.toInt - lo.toInt) / step.toInt + 1).toNat
    stepLoopNat lo.toInt step.toInt rem init body
  else
    .ok (.done init)

def sliceLoadU64LE (s : Array UInt8) (off : Int64) : Result UInt64 :=
  if off.toInt < 0 then .ub "slice index negative"
  else
    let n := off.toInt.toNat
    if h : n + 8 ≤ s.size then
      let b0 := s[n]'(by omega)
      let b1 := s[n + 1]'(by omega)
      let b2 := s[n + 2]'(by omega)
      let b3 := s[n + 3]'(by omega)
      let b4 := s[n + 4]'(by omega)
      let b5 := s[n + 5]'(by omega)
      let b6 := s[n + 6]'(by omega)
      let b7 := s[n + 7]'(by omega)
      .ok (UInt64.ofNat (
        b0.toNat +
        b1.toNat * 256 +
        b2.toNat * 65536 +
        b3.toNat * 16777216 +
        b4.toNat * 4294967296 +
        b5.toNat * 1099511627776 +
        b6.toNat * 281474976710656 +
        b7.toNat * 72057594037927936))
    else .ub "slice index out of bounds"

def u64MulHiLo (x y : UInt64) : UInt64 × UInt64 :=
  let p : Nat := x.toNat * y.toNat
  (UInt64.ofNat (p / 2 ^ 64), UInt64.ofNat (p % 2 ^ 64))

def u64AddCarry (x y carry : UInt64) : UInt64 × UInt64 :=
  let s1 : Nat := x.toNat + y.toNat
  let c1 : Bool := s1 >= 2 ^ 64
  let sum1 : UInt64 := UInt64.ofNat s1
  let s2 : Nat := sum1.toNat + carry.toNat
  let c2 : Bool := s2 >= 2 ^ 64
  (UInt64.ofNat s2, if c1 || c2 then 1 else 0)

def loadU32BE (b : Array UInt8) : Result UInt32 :=
  if h : 4 ≤ b.size then
    .ok ((b[0].toUInt32 <<< 24) ||| (b[1].toUInt32 <<< 16) ||| (b[2].toUInt32 <<< 8) ||| b[3].toUInt32)
  else
    .ub "unchecked_get_u32be: slice length < 4"

def sliceLoadU32LE (s : Array UInt8) (off : Int64) : Result UInt32 :=
  if off.toInt < 0 then .ub "slice index negative"
  else
    let n := off.toInt.toNat
    if h : n + 4 ≤ s.size then
      let b0 := s[n]'(by omega)
      let b1 := s[n + 1]'(by omega)
      let b2 := s[n + 2]'(by omega)
      let b3 := s[n + 3]'(by omega)
      .ok (UInt32.ofNat (
        b0.toNat +
        b1.toNat * 256 +
        b2.toNat * 65536 +
        b3.toNat * 16777216))
    else .ub "slice index out of bounds"

def sliceStoreU32LE (s : Array UInt8) (off : Int64) (v : UInt32) : Result (Array UInt8) :=
  if off.toInt < 0 then .ub "slice index negative"
  else
    let n := off.toInt.toNat
    if h : n + 4 ≤ s.size then
      let s0 := s.set n (v &&& 0xFF).toUInt8 (by omega)
      let s1 := s0.set (n + 1) ((v >>> 8) &&& 0xFF).toUInt8 (by simp [s0]; omega)
      let s2 := s1.set (n + 2) ((v >>> 16) &&& 0xFF).toUInt8 (by simp [s1, s0]; omega)
      let s3 := s2.set (n + 3) ((v >>> 24) &&& 0xFF).toUInt8 (by simp [s2, s1, s0]; omega)
      .ok s3
    else .ub "slice index out of bounds"

def sliceStoreU32BE (s : Array UInt8) (off : Int64) (v : UInt32) : Result (Array UInt8) :=
  if off.toInt < 0 then .ub "slice index negative"
  else
    let n := off.toInt.toNat
    if h : n + 4 ≤ s.size then
      let s0 := s.set n ((v >>> 24) &&& 0xFF).toUInt8 (by omega)
      let s1 := s0.set (n + 1) ((v >>> 16) &&& 0xFF).toUInt8 (by simp [s0]; omega)
      let s2 := s1.set (n + 2) ((v >>> 8) &&& 0xFF).toUInt8 (by simp [s1, s0]; omega)
      let s3 := s2.set (n + 3) (v &&& 0xFF).toUInt8 (by simp [s2, s1, s0]; omega)
      .ok s3
    else .ub "slice index out of bounds"

def sliceStoreU64LE (s : Array UInt8) (off : Int64) (v : UInt64) : Result (Array UInt8) :=
  if off.toInt < 0 then .ub "slice index negative"
  else
    let n := off.toInt.toNat
    if h : n + 8 ≤ s.size then
      let s0 := s.set n (v &&& 0xFF).toUInt8 (by omega)
      let s1 := s0.set (n + 1) ((v >>> 8) &&& 0xFF).toUInt8 (by simp [s0]; omega)
      let s2 := s1.set (n + 2) ((v >>> 16) &&& 0xFF).toUInt8 (by simp [s1, s0]; omega)
      let s3 := s2.set (n + 3) ((v >>> 24) &&& 0xFF).toUInt8 (by simp [s2, s1, s0]; omega)
      let s4 := s3.set (n + 4) ((v >>> 32) &&& 0xFF).toUInt8 (by simp [s3, s2, s1, s0]; omega)
      let s5 := s4.set (n + 5) ((v >>> 40) &&& 0xFF).toUInt8 (by simp [s4, s3, s2, s1, s0]; omega)
      let s6 := s5.set (n + 6) ((v >>> 48) &&& 0xFF).toUInt8 (by simp [s5, s4, s3, s2, s1, s0]; omega)
      let s7 := s6.set (n + 7) ((v >>> 56) &&& 0xFF).toUInt8 (by simp [s6, s5, s4, s3, s2, s1, s0]; omega)
      .ok s7
    else .ub "slice index out of bounds"

def sliceCompareCTAux (a b : Array UInt8) (ha : n ≤ a.size) (hb : n ≤ b.size) :
    (k : Nat) → k ≤ n → UInt8 → UInt8
  | 0, _, acc => acc
  | m + 1, hm, acc =>
    let idx := n - (m + 1)
    let x := a[idx]'(by omega)
    let y := b[idx]'(by omega)
    sliceCompareCTAux a b ha hb m (by omega) (acc ||| (x ^^^ y))

def sliceCompareCT (a b : Array UInt8) : Int64 :=
  if h : a.size = b.size then
    let diff := sliceCompareCTAux a b (Nat.le_refl a.size) (by omega) a.size (Nat.le_refl a.size) (0 : UInt8)
    if diff == (0 : UInt8) then (1 : Int64) else (0 : Int64)
  else (0 : Int64)

def u32CountTrailingZerosAux (x : UInt32) : Nat → UInt32
  | 0 => 0
  | n + 1 => if (x &&& 1) != 0 then 0 else (1 : UInt32) + u32CountTrailingZerosAux (x >>> 1) n

def u32CountTrailingZeros (x : UInt32) : UInt32 := u32CountTrailingZerosAux x 32

def u64CountTrailingZerosAux (x : UInt64) : Nat → UInt64
  | 0 => 0
  | n + 1 => if (x &&& 1) != 0 then 0 else (1 : UInt64) + u64CountTrailingZerosAux (x >>> 1) n

def u64CountTrailingZeros (x : UInt64) : UInt64 := u64CountTrailingZerosAux x 64

def u64ToLEBytes (v : UInt64) : Vector UInt8 8 :=
  #v[
    v.toUInt8,
    (v >>> 8).toUInt8,
    (v >>> 16).toUInt8,
    (v >>> 24).toUInt8,
    (v >>> 32).toUInt8,
    (v >>> 40).toUInt8,
    (v >>> 48).toUInt8,
    (v >>> 56).toUInt8
  ]

def odinStringIndexByteAux (s : Array UInt8) (c : UInt8) (i : Nat) : Int64 :=
  if h : i < s.size then
    if s[i] == c then Int64.ofNat i
    else odinStringIndexByteAux s c (i + 1)
  else -1
termination_by s.size - i

def odinStringIndexByte (s : Array UInt8) (c : UInt8) : Result Int64 :=
  if (s.size : Int) > i64MaxInt then .ub "string length overflows i64"
  else .ok (odinStringIndexByteAux s c 0)

structure I128 where
  toBitVec : BitVec 128
  deriving DecidableEq, Repr

def i128MinInt : Int := -(2 ^ 127)
def i128MaxInt : Int := 2 ^ 127 - 1

namespace I128
def ofInt (i : Int) : I128 := ⟨BitVec.ofInt 128 i⟩
def ofNat (n : Nat) : I128 := ⟨BitVec.ofNat 128 n⟩
def toInt (x : I128) : Int := x.toBitVec.toInt
end I128

instance : OfNat I128 n := ⟨I128.ofNat n⟩
instance : Add I128 := ⟨fun a b => ⟨a.toBitVec + b.toBitVec⟩⟩
instance : Sub I128 := ⟨fun a b => ⟨a.toBitVec - b.toBitVec⟩⟩
instance : Mul I128 := ⟨fun a b => ⟨a.toBitVec * b.toBitVec⟩⟩
instance : Neg I128 := ⟨fun a => ⟨-a.toBitVec⟩⟩
instance : AndOp I128 := ⟨fun a b => ⟨a.toBitVec &&& b.toBitVec⟩⟩
instance : OrOp I128 := ⟨fun a b => ⟨a.toBitVec ||| b.toBitVec⟩⟩
instance : XorOp I128 := ⟨fun a b => ⟨a.toBitVec ^^^ b.toBitVec⟩⟩
instance : Complement I128 := ⟨fun a => ⟨~~~a.toBitVec⟩⟩
instance : LT I128 := ⟨fun a b => a.toBitVec.slt b.toBitVec = true⟩
instance : LE I128 := ⟨fun a b => a.toBitVec.sle b.toBitVec = true⟩
instance (a b : I128) : Decidable (a < b) := inferInstanceAs (Decidable (a.toBitVec.slt b.toBitVec = true))
instance (a b : I128) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.toBitVec.sle b.toBitVec = true))

def i128Div (a b : I128) : Result I128 :=
  if b == (0 : I128) then .ub "division by zero (i128)"
  else if a.toInt == i128MinInt && b.toInt == -1 then .ub "signed division overflow (i128)"
  else .ok (I128.ofInt (a.toInt.tdiv b.toInt))

def i128Rem (a b : I128) : Result I128 :=
  if b == (0 : I128) then .ub "remainder by zero (i128)"
  else if a.toInt == i128MinInt && b.toInt == -1 then .ub "signed remainder overflow (i128)"
  else .ok (I128.ofInt (a.toInt.tmod b.toInt))

def i128Shl (a b : I128) : Result I128 :=
  if b.toInt < 0 || b.toInt >= 128 then .ub "shift left out of range (i128)"
  else .ok ⟨a.toBitVec <<< b.toInt.toNat⟩

def i128Shr (a b : I128) : Result I128 :=
  if b.toInt < 0 || b.toInt >= 128 then .ub "shift right out of range (i128)"
  else .ok ⟨a.toBitVec.sshiftRight b.toInt.toNat⟩

def i64ToI128 (x : Int64) : I128 := I128.ofInt x.toInt
def i128ToI64 (x : I128) : Int64 := Int64.ofInt x.toInt
def u64ToI128 (x : UInt64) : I128 := I128.ofNat x.toNat
def i128ToU64 (x : I128) : UInt64 := UInt64.ofNat x.toBitVec.toNat
def u8ToI128 (x : UInt8) : I128 := I128.ofNat x.toNat

-- Stage 19: pure core:strings, core:strconv, and core:time/datetime primitives.

def odinStringBuilderMakeLenCap (len cap : Int64) : Result OdinString :=
  if len.toInt < 0 || cap.toInt < 0 || len.toInt > cap.toInt then
    .ub "strings.builder_make_len_cap: invalid len/cap"
  else
    .ok (Array.replicate len.toInt.toNat (0 : UInt8))

def odinStringTrimRightAux (s cutset : Array UInt8) : Nat → Array UInt8
  | 0 => #[]
  | n + 1 =>
    if h : n < s.size then
      if cutset.contains s[n] then odinStringTrimRightAux s cutset n
      else s.extract 0 (n + 1)
    else s.extract 0 (n + 1)

def odinStringTrimRight (s cutset : OdinString) : Result OdinString :=
  if cutset.any (fun b => b >= (128 : UInt8)) then
    .ub "strings.trim_right: non-ASCII cutset unsupported"
  else
    .ok (odinStringTrimRightAux s cutset s.size)

def odinIsAsciiSpace (b : UInt8) : Bool :=
  b == (9 : UInt8) || b == (10 : UInt8) || b == (11 : UInt8) ||
  b == (12 : UInt8) || b == (13 : UInt8) || b == (32 : UInt8)

def odinIsSpace2 (b0 b1 : UInt8) : Bool :=
  b0 == (0xC2 : UInt8) && (b1 == (0x85 : UInt8) || b1 == (0xA0 : UInt8))

def odinIsSpace3 (b0 b1 b2 : UInt8) : Bool :=
  (b0 == (0xE1 : UInt8) && b1 == (0x9A : UInt8) && b2 == (0x80 : UInt8)) ||
  (b0 == (0xE2 : UInt8) && b1 == (0x80 : UInt8) &&
    ((b2 >= (0x80 : UInt8) && b2 <= (0x8A : UInt8)) ||
     b2 == (0xA8 : UInt8) || b2 == (0xA9 : UInt8) || b2 == (0xAF : UInt8))) ||
  (b0 == (0xE2 : UInt8) && b1 == (0x81 : UInt8) && b2 == (0x9F : UInt8)) ||
  (b0 == (0xE3 : UInt8) && b1 == (0x80 : UInt8) && b2 == (0x80 : UInt8))

def odinTrimLeftSpaceAux (s : Array UInt8) (i : Nat) : Nat → Nat
  | 0 => i
  | rem + 1 =>
    if h0 : i < s.size then
      let b0 := s[i]
      if odinIsAsciiSpace b0 then odinTrimLeftSpaceAux s (i + 1) rem
      else if h1 : i + 1 < s.size then
        if odinIsSpace2 b0 s[i + 1] then odinTrimLeftSpaceAux s (i + 2) (rem - 1)
        else if h2 : i + 2 < s.size then
          if odinIsSpace3 b0 s[i + 1] s[i + 2] then odinTrimLeftSpaceAux s (i + 3) (rem - 2)
          else i
        else i
      else i
    else i

def odinTrimRightSpaceAux (s : Array UInt8) (lo hi : Nat) : Nat → Nat
  | 0 => hi
  | rem + 1 =>
    if h0 : lo < hi ∧ hi ≤ s.size then
      let b := s[hi - 1]'(by omega)
      if odinIsAsciiSpace b then odinTrimRightSpaceAux s lo (hi - 1) rem
      else if h1 : lo + 2 ≤ hi then
        let b1 := s[hi - 2]'(by omega)
        if odinIsSpace2 b1 b then odinTrimRightSpaceAux s lo (hi - 2) (rem - 1)
        else if h2 : lo + 3 ≤ hi then
          let b2 := s[hi - 3]'(by omega)
          if odinIsSpace3 b2 b1 b then odinTrimRightSpaceAux s lo (hi - 3) (rem - 2)
          else hi
        else hi
      else hi
    else hi

def odinStringTrimSpace (s : OdinString) : OdinString :=
  let lo := odinTrimLeftSpaceAux s 0 s.size
  let hi := odinTrimRightSpaceAux s lo s.size (s.size - lo)
  s.extract lo hi

def odinAsciiToLower (b : UInt8) : UInt8 :=
  if b >= (65 : UInt8) && b <= (90 : UInt8) then b + (32 : UInt8) else b

def odinAsciiEqualFoldAux (u v : Array UInt8) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < u.size ∧ i < v.size then
      if odinAsciiToLower u[i] == odinAsciiToLower v[i] then
        odinAsciiEqualFoldAux u v (i + 1) rem
      else false
    else false

def odinStringEqualFold (u v : OdinString) : Result Bool :=
  if u.any (fun b => b >= (128 : UInt8)) || v.any (fun b => b >= (128 : UInt8)) then
    .ub "strings.equal_fold: non-ASCII input unsupported"
  else if u.size != v.size then
    .ok false
  else
    .ok (odinAsciiEqualFoldAux u v 0 u.size)

def odinDigitVal (b : UInt8) : Nat :=
  if b >= (48 : UInt8) && b <= (57 : UInt8) then (b - (48 : UInt8)).toNat
  else if b >= (97 : UInt8) && b <= (102 : UInt8) then (b - (97 : UInt8)).toNat + 10
  else if b >= (65 : UInt8) && b <= (70 : UInt8) then (b - (65 : UInt8)).toNat + 10
  else 255

def odinParseIntLoop (s : Array UInt8) (base : Int) (neg : Bool)
    (idx : Nat) (val : Int) (digits : Nat) : Nat → Int64 × Bool
  | 0 => (Int64.ofInt val, idx == s.size && digits > 0)
  | rem + 1 =>
    if h : idx < s.size then
      let b := s[idx]
      if b == (95 : UInt8) then
        odinParseIntLoop s base neg (idx + 1) val digits rem
      else
        let v : Int := (odinDigitVal b : Int)
        if v >= base then
          (Int64.ofInt val, false)
        else
          let next := if neg then val * base - v else val * base + v
          if next < i64MinInt || next > i64MaxInt then
            (Int64.ofInt val, false)
          else
            odinParseIntLoop s base neg (idx + 1) next (digits + 1) rem
    else
      (Int64.ofInt val, digits > 0)

def odinStrconvParseInt (s : OdinString) (base : Int64) : Result (Int64 × Bool) :=
  let b := base.toInt
  if b < 1 || b > 16 then
    .ub "strconv.parse_int: base out of range"
  else if s.size == 0 then
    .ok ((0 : Int64), false)
  else
    let (neg, start) : Bool × Nat :=
      if h : 1 < s.size then
        if s[0] == (45 : UInt8) then (true, 1)
        else if s[0] == (43 : UInt8) then (false, 1)
        else (false, 0)
      else (false, 0)
    .ok (odinParseIntLoop s b neg start 0 0 (s.size - start))

def odinDatetimeIsLeapYear (y : Int) : Bool :=
  (y.tmod 4 == 0) && ((y.tmod 100 != 0) || (y.tmod 400 == 0))

def odinDatetimeMonthDays (m : Int) : Int :=
  if m == 1 then 31
  else if m == 2 then 28
  else if m == 3 then 31
  else if m == 4 then 30
  else if m == 5 then 31
  else if m == 6 then 30
  else if m == 7 then 31
  else if m == 8 then 31
  else if m == 9 then 30
  else if m == 10 then 31
  else if m == 11 then 30
  else if m == 12 then 31
  else -1

def odinDatetimeComponentsToOrdinal (year month day : Int64) : Result (Int64 × Int64) :=
  let y := year.toInt
  let m := month.toInt
  let d := day.toInt
  if y < -25252734927766552 || y > 25252734927766552 then
    .ok ((0 : Int64), (1 : Int64))
  else if m < 1 || m > 12 then
    .ok ((0 : Int64), (2 : Int64))
  else
    let dim := if m == 2 && odinDatetimeIsLeapYear y then 29 else odinDatetimeMonthDays m
    if d < 1 || d > dim then
      .ok ((0 : Int64), (3 : Int64))
    else
      let y1 := y - 1
      let corr : Int :=
        if m <= 2 then 0
        else if odinDatetimeIsLeapYear y then -1
        else -2
      let ord : Int :=
        365 * y1
        + Int.fdiv y1 4
        - Int.fdiv y1 100
        + Int.fdiv y1 400
        + Int.fdiv (367 * m - 362) 12
        + corr
        + d
      .ok (Int64.ofInt ord, (0 : Int64))

def u32ToI32 (x : UInt32) : Int32 := x.toInt32
def i32ToU32 (x : Int32) : UInt32 := x.toUInt32

def sliceLoadU16LE (s : Array UInt8) (off : Int64) : Result UInt16 :=
  if off.toInt < 0 then .ub "slice index negative"
  else
    let n := off.toInt.toNat
    if h : n + 2 ≤ s.size then
      let b0 := s[n]'(by omega)
      let b1 := s[n + 1]'(by omega)
      .ok (UInt16.ofNat (b0.toNat + b1.toNat * 256))
    else .ub "slice index out of bounds"

def natClzAux (val : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    if (val >>> k) % 2 == 1 then acc
    else natClzAux val k (acc + 1)

def u8Clz (x : UInt8) : UInt8 :=
  UInt8.ofNat (natClzAux x.toNat 8 0)

def u32Clz (x : UInt32) : UInt32 :=
  UInt32.ofNat (natClzAux x.toNat 32 0)

def u64Clz (x : UInt64) : UInt64 :=
  UInt64.ofNat (natClzAux x.toNat 64 0)

def u32Log2 (x : UInt32) : UInt32 :=
  (31 : UInt32) - u32Clz x

def i16ToU16 (x : Int16) : UInt16 := x.toUInt16
def i16ToI64 (x : Int16) : Int64 := x.toInt64
def i64ToI16 (x : Int64) : Int16 := x.toInt16

def odinStringMatchAt (s sub : Array UInt8) (pos : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h1 : pos + k < s.size then
      if h2 : k < sub.size then
        if s[pos + k] == sub[k] then odinStringMatchAt s sub pos k else false
      else false
    else false

def odinStringLastIndexAux (s sub : Array UInt8) : Nat → Int64
  | 0 => -1
  | k + 1 =>
    if odinStringMatchAt s sub k sub.size then Int64.ofNat k
    else odinStringLastIndexAux s sub k

def odinStringLastIndex (s sub : OdinString) : Result I64 :=
  if (s.size : Int) > i64MaxInt then .ub "string length overflows i64"
  else if sub.size == 0 then .ok (Int64.ofNat s.size)
  else if sub.size > s.size then .ok (-1)
  else .ok (odinStringLastIndexAux s sub (s.size - sub.size + 1))

def odinStringIndexAux (s sub : Array UInt8) (i : Nat) : Nat → Int64
  | 0 => -1
  | rem + 1 =>
    if i + sub.size ≤ s.size then
      if odinStringMatchAt s sub i sub.size then Int64.ofNat i
      else odinStringIndexAux s sub (i + 1) rem
    else -1

def odinStringIndex (s sub : OdinString) : Result I64 :=
  if (s.size : Int) > i64MaxInt then .ub "string length overflows i64"
  else if sub.size == 0 then .ok 0
  else if sub.size > s.size then .ok (-1)
  else .ok (odinStringIndexAux s sub 0 (s.size - sub.size + 1))

def odinStringLastIndexByteAux (s : Array UInt8) (c : UInt8) : Nat → Int64
  | 0 => -1
  | n + 1 =>
    if h : n < s.size then
      if s[n]'h == c then Int64.ofNat n
      else odinStringLastIndexByteAux s c n
    else odinStringLastIndexByteAux s c n

def odinStringLastIndexByte (s : OdinString) (c : U8) : Result I64 :=
  if (s.size : Int) > i64MaxInt then .ub "string length overflows i64"
  else .ok (odinStringLastIndexByteAux s c s.size)

def u64ToI32 (x : UInt64) : Int32 := x.toUInt32.toInt32

def odinStringHasPrefix (s p : OdinString) : Bool :=
  s.size >= p.size && s.extract 0 p.size == p

def odinCStringLenAux (s : Array UInt8) (i : Nat) : Nat → Nat
  | 0 => i
  | rem + 1 =>
    if h : i < s.size then
      if s[i] == (0 : UInt8) then i else odinCStringLenAux s (i + 1) rem
    else i

def odinCStringToString (c : Option OdinString) : OdinString :=
  match c with
  | none => #[]
  | some bs => bs.extract 0 (odinCStringLenAux bs 0 bs.size)

def odinStringContainsAny (s chars : OdinString) : Result Bool :=
  if chars.any (fun b => b >= (128 : UInt8)) then
    .ub "strings.contains_any: non-ASCII chars unsupported"
  else
    .ok (s.any (fun b => chars.contains b))

def u64MaxNat : Nat := 18446744073709551615

def odinParseU64Loop (s : Array UInt8) (base : Nat)
    (idx : Nat) (val : Nat) (digits : Nat) : Nat → UInt64 × Bool
  | 0 => (UInt64.ofNat val, idx == s.size && digits > 0)
  | rem + 1 =>
    if h : idx < s.size then
      let b := s[idx]
      if b == (95 : UInt8) then
        odinParseU64Loop s base (idx + 1) val digits rem
      else
        let v := odinDigitVal b
        if v >= base then
          (UInt64.ofNat val, false)
        else
          let next := val * base + v
          if next > u64MaxNat then
            (UInt64.ofNat val, false)
          else
            odinParseU64Loop s base (idx + 1) next (digits + 1) rem
    else
      (UInt64.ofNat val, digits > 0)

def odinStrconvParseU64 (s : OdinString) (base : Int64) : Result (UInt64 × Bool) :=
  let b := base.toInt
  if b < 1 || b > 16 then
    .ub "strconv.parse_u64: base out of range"
  else if s.size == 0 then
    .ok ((0 : UInt64), false)
  else
    let start : Nat :=
      if h : 1 < s.size then
        if s[0] == (43 : UInt8) then 1 else 0
      else 0
    .ok (odinParseU64Loop s b.toNat start 0 0 (s.size - start))

def odinUtf8EncodeRune (r : Int32) : Vector UInt8 4 × Int64 :=
  let i0 : UInt32 := r.toUInt32
  let i : UInt32 :=
    if i0 > (0x10FFFF : UInt32) || ((0xD800 : UInt32) <= i0 && i0 <= (0xDFFF : UInt32)) then
      (0xFFFD : UInt32)
    else
      i0
  let mask : UInt8 := (0x3F : UInt8)
  if i <= (0x7F : UInt32) then
    (#v[i.toUInt8, (0 : UInt8), (0 : UInt8), (0 : UInt8)], (1 : Int64))
  else if i <= (0x7FF : UInt32) then
    (#v[(0xC0 : UInt8) ||| (i >>> (6 : UInt32)).toUInt8,
        (0x80 : UInt8) ||| (i.toUInt8 &&& mask),
        (0 : UInt8), (0 : UInt8)], (2 : Int64))
  else if i <= (0xFFFF : UInt32) then
    (#v[(0xE0 : UInt8) ||| (i >>> (12 : UInt32)).toUInt8,
        (0x80 : UInt8) ||| ((i >>> (6 : UInt32)).toUInt8 &&& mask),
        (0x80 : UInt8) ||| (i.toUInt8 &&& mask),
        (0 : UInt8)], (3 : Int64))
  else
    (#v[(0xF0 : UInt8) ||| (i >>> (18 : UInt32)).toUInt8,
        (0x80 : UInt8) ||| ((i >>> (12 : UInt32)).toUInt8 &&& mask),
        (0x80 : UInt8) ||| ((i >>> (6 : UInt32)).toUInt8 &&& mask),
        (0x80 : UInt8) ||| (i.toUInt8 &&& mask)], (4 : Int64))

def odinStringContains (s sub : OdinString) : Result Bool := do
  let idx ← odinStringIndex s sub
  pure (idx >= (0 : Int64))

def odinHexDecodeSequence (s : OdinString) : U8 × Bool :=
  let s' :=
    if h : 2 ≤ s.size then
      if s[0] == (48 : UInt8) && (s[1] == (120 : UInt8) || s[1] == (88 : UInt8)) then
        s.extract 2 s.size
      else s
    else s
  if h2 : s'.size = 2 then
    let hi := odinDigitVal (s'[0]'(by omega))
    let lo := odinDigitVal (s'[1]'(by omega))
    if hi < 16 && lo < 16 then
      (UInt8.ofNat (hi * 16 + lo), true)
    else ((0 : U8), false)
  else ((0 : U8), false)

def odinAsciiToUpper (b : UInt8) : UInt8 :=
  if b >= (97 : UInt8) && b <= (122 : UInt8) then b - (32 : UInt8) else b

def odinStringToUpper (s : OdinString) : Result OdinString :=
  if s.any (fun b => b >= (128 : UInt8)) then
    .ub "strings.to_upper: non-ASCII input unsupported"
  else
    .ok (s.map odinAsciiToUpper)

def odinStringToLower (s : OdinString) : Result OdinString :=
  if s.any (fun b => b >= (128 : UInt8)) then
    .ub "strings.to_lower: non-ASCII input unsupported"
  else
    .ok (s.map odinAsciiToLower)

def odinStringJoinLoop (a : OdinSlice OdinString) (sep : OdinString) (i : Nat) (acc : OdinString) : OdinString :=
  if h : i < a.size then
    odinStringJoinLoop a sep (i + 1) (acc ++ sep ++ a[i])
  else
    acc
termination_by a.size - i

def odinStringJoin (a : OdinSlice OdinString) (sep : OdinString) : Result OdinString :=
  if (a.size : Int) > i64MaxInt || (sep.size : Int) > i64MaxInt then
    .ub "strings.join: slice length overflows i64"
  else if h : a.size = 0 then
    .ok #[]
  else
    let res := odinStringJoinLoop a sep 1 (a[0]'(by omega))
    if (res.size : Int) > i64MaxInt then
      .ub "strings.join: result length overflows i64"
    else
      .ok res

def odinStringConcatenate (a : OdinSlice OdinString) : Result OdinString :=
  odinStringJoin a #[]

def odinStringSplitLoop (s sep : OdinString) (start cur : Nat) (acc : OdinSlice OdinString) : Nat → OdinSlice OdinString
  | 0 => acc.push (s.extract start s.size)
  | fuel + 1 =>
    if cur + sep.size > s.size then
      acc.push (s.extract start s.size)
    else if odinStringMatchAt s sep cur sep.size then
      odinStringSplitLoop s sep (cur + sep.size) (cur + sep.size) (acc.push (s.extract start cur)) fuel
    else
      odinStringSplitLoop s sep start (cur + 1) acc fuel

def odinStringSplit (s sep : OdinString) : Result (OdinSlice OdinString) :=
  if sep.size == 0 then .ub "strings.split: empty separator unsupported (fail-closed)"
  else .ok (odinStringSplitLoop s sep 0 0 #[] (s.size + 1))

-- Stage 21: unsigned 128-bit integer primitive (`u128`), mirroring `I128`.

structure U128 where
  toBitVec : BitVec 128
  deriving DecidableEq, Repr, Inhabited

def u128MaxNat : Nat := 2 ^ 128 - 1

namespace U128
def ofNat (n : Nat) : U128 := ⟨BitVec.ofNat 128 n⟩
def ofInt (i : Int) : U128 := ⟨BitVec.ofInt 128 i⟩
def toNat (x : U128) : Nat := x.toBitVec.toNat
end U128

instance : OfNat U128 n := ⟨U128.ofNat n⟩
instance : Add U128 := ⟨fun a b => ⟨a.toBitVec + b.toBitVec⟩⟩
instance : Sub U128 := ⟨fun a b => ⟨a.toBitVec - b.toBitVec⟩⟩
instance : Mul U128 := ⟨fun a b => ⟨a.toBitVec * b.toBitVec⟩⟩
instance : AndOp U128 := ⟨fun a b => ⟨a.toBitVec &&& b.toBitVec⟩⟩
instance : OrOp U128 := ⟨fun a b => ⟨a.toBitVec ||| b.toBitVec⟩⟩
instance : XorOp U128 := ⟨fun a b => ⟨a.toBitVec ^^^ b.toBitVec⟩⟩
instance : Complement U128 := ⟨fun a => ⟨~~~a.toBitVec⟩⟩
instance : LT U128 := ⟨fun a b => a.toBitVec.ult b.toBitVec = true⟩
instance : LE U128 := ⟨fun a b => a.toBitVec.ule b.toBitVec = true⟩
instance (a b : U128) : Decidable (a < b) := inferInstanceAs (Decidable (a.toBitVec.ult b.toBitVec = true))
instance (a b : U128) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.toBitVec.ule b.toBitVec = true))

def u128Div (a b : U128) : Result U128 :=
  if b == (0 : U128) then .ub "division by zero (u128)"
  else .ok (U128.ofNat (a.toNat / b.toNat))

def u128Rem (a b : U128) : Result U128 :=
  if b == (0 : U128) then .ub "remainder by zero (u128)"
  else .ok (U128.ofNat (a.toNat % b.toNat))

def u128Shl (a b : U128) : Result U128 :=
  if b.toNat >= 128 then .ub "shift left >= 128 (u128)"
  else .ok ⟨a.toBitVec <<< b.toNat⟩

def u128Shr (a b : U128) : Result U128 :=
  if b.toNat >= 128 then .ub "shift right >= 128 (u128)"
  else .ok ⟨a.toBitVec >>> b.toNat⟩

def i64ToU128 (x : Int64) : U128 := U128.ofInt x.toInt
def u128ToI64 (x : U128) : Int64 := Int64.ofInt (Int.ofNat x.toNat)
def u64ToU128 (x : UInt64) : U128 := U128.ofNat x.toNat
def u128ToU64 (x : U128) : UInt64 := UInt64.ofNat x.toNat

def u128ToU8 (x : U128) : UInt8 := UInt8.ofNat x.toNat
def i128ToU128 (x : I128) : U128 := ⟨x.toBitVec⟩
def u128ToI128 (x : U128) : I128 := ⟨x.toBitVec⟩
def u32ToU128 (x : UInt32) : U128 := U128.ofNat x.toNat
def u8ToU128 (x : UInt8) : U128 := U128.ofNat x.toNat

-- Stage 23: pure `strings.trim_right_space`, `strings.replace_all`, `strings.trim_left`,
-- and `slice.binary_search` over `[]string`.

def odinStringTrimRightSpace (s : OdinString) : OdinString :=
  let hi := odinTrimRightSpaceAux s 0 s.size s.size
  s.extract 0 hi

def odinStringReplaceAllLoop (s old new_ : Array UInt8) (i : Nat) (acc : Array UInt8) (changed : Bool) :
    Nat → Array UInt8 × Bool
  | 0 => (acc, changed)
  | rem + 1 =>
    if h : i < s.size then
      if i + old.size ≤ s.size && odinStringMatchAt s old i old.size then
        odinStringReplaceAllLoop s old new_ (i + old.size) (acc ++ new_) true rem
      else
        odinStringReplaceAllLoop s old new_ (i + 1) (acc.push (s[i]'h)) changed rem
    else
      (acc, changed)

def odinStringReplaceAll (s old new_ : OdinString) : Result (OdinString × Bool) :=
  if old.size == 0 then
    .ub "strings.replace_all: empty old substring unsupported"
  else if (s.size : Int) > i64MaxInt || (old.size : Int) > i64MaxInt || (new_.size : Int) > i64MaxInt then
    .ub "strings.replace_all: string length overflows i64"
  else if old == new_ then
    .ok (s, false)
  else
    let (res, changed) := odinStringReplaceAllLoop s old new_ 0 #[] false s.size
    if (res.size : Int) > i64MaxInt then
      .ub "strings.replace_all: result length overflows i64"
    else
      .ok (res, changed)

def odinStringTrimLeftAux (s cutset : Array UInt8) (i : Nat) : Nat → Array UInt8
  | 0 => s.extract i s.size
  | rem + 1 =>
    if h : i < s.size then
      if cutset.contains s[i] then odinStringTrimLeftAux s cutset (i + 1) rem
      else s.extract i s.size
    else #[]

def odinStringTrimLeft (s cutset : OdinString) : Result OdinString :=
  if cutset.any (fun b => b >= (128 : UInt8)) then
    .ub "strings.trim_left: non-ASCII cutset unsupported"
  else
    .ok (odinStringTrimLeftAux s cutset 0 s.size)

def odinBinarySearchStringLoop (arr : Array OdinString) (key : OdinString)
    (left right : Nat) : Nat → Int64 × Bool
  | 0 =>
    let found := if h : left < arr.size then odinStringCompare arr[left] key == (0 : Int64) else false
    (Int64.ofNat left, found)
  | fuel + 1 =>
    if left < right then
      let mid := (left + right) / 2
      if h : mid < arr.size then
        if odinStringCompare arr[mid] key < (0 : Int64) then
          odinBinarySearchStringLoop arr key (mid + 1) right fuel
        else
          odinBinarySearchStringLoop arr key left mid fuel
      else
        (Int64.ofNat left, false)
    else
      let found := if h : left < arr.size then odinStringCompare arr[left] key == (0 : Int64) else false
      (Int64.ofNat left, found)

def odinSliceBinarySearchString (arr : OdinSlice OdinString) (key : OdinString) : Result (I64 × OdinBool) :=
  if (arr.size : Int) > i64MaxInt then
    .ub "slice.binary_search: slice length overflows i64"
  else
    .ok (odinBinarySearchStringLoop arr key 0 arr.size arr.size)

-- Stage 24: exact signed 64-bit decimal ASCII formatting (`odinFormatI64`),
-- 16-char lowercase zero-padded `u64` hex formatting (`odinU64ToHexLower16`),
-- pure `strings.fields_iterator`, 1-arg `strconv.parse_u64` (base 0),
-- and `slice.linear_search`.

def odinFormatNatDigits (n : Nat) (acc : List UInt8) : Nat → List UInt8
  | 0 => acc
  | fuel + 1 =>
    let d : UInt8 := UInt8.ofNat (48 + n % 10)
    let q := n / 10
    if q == 0 then d :: acc
    else odinFormatNatDigits q (d :: acc) fuel

def odinFormatI64 (x : I64) : OdinString :=
  let v := x.toInt
  let digits := odinFormatNatDigits v.natAbs [] 20
  if v < 0 then
    ((45 : UInt8) :: digits).toArray
  else
    digits.toArray

def odinHexDigitLower (n : Nat) : UInt8 :=
  let d := n % 16
  if d < 10 then UInt8.ofNat (48 + d) else UInt8.ofNat (87 + d)

def odinU64ToHexLower16 (x : U64) : OdinString :=
  #[odinHexDigitLower (x >>> (60 : UInt64)).toNat,
    odinHexDigitLower (x >>> (56 : UInt64)).toNat,
    odinHexDigitLower (x >>> (52 : UInt64)).toNat,
    odinHexDigitLower (x >>> (48 : UInt64)).toNat,
    odinHexDigitLower (x >>> (44 : UInt64)).toNat,
    odinHexDigitLower (x >>> (40 : UInt64)).toNat,
    odinHexDigitLower (x >>> (36 : UInt64)).toNat,
    odinHexDigitLower (x >>> (32 : UInt64)).toNat,
    odinHexDigitLower (x >>> (28 : UInt64)).toNat,
    odinHexDigitLower (x >>> (24 : UInt64)).toNat,
    odinHexDigitLower (x >>> (20 : UInt64)).toNat,
    odinHexDigitLower (x >>> (16 : UInt64)).toNat,
    odinHexDigitLower (x >>> (12 : UInt64)).toNat,
    odinHexDigitLower (x >>> (8 : UInt64)).toNat,
    odinHexDigitLower (x >>> (4 : UInt64)).toNat,
    odinHexDigitLower x.toNat]

def odinScanNonSpaceAux (s : Array UInt8) (i : Nat) : Nat → Nat
  | 0 => i
  | rem + 1 =>
    if h0 : i < s.size then
      let b0 := s[i]
      if odinIsAsciiSpace b0 then i
      else if h1 : i + 1 < s.size then
        if odinIsSpace2 b0 s[i + 1] then i
        else if h2 : i + 2 < s.size then
          if odinIsSpace3 b0 s[i + 1] s[i + 2] then i
          else odinScanNonSpaceAux s (i + 1) rem
        else odinScanNonSpaceAux s (i + 1) rem
      else odinScanNonSpaceAux s (i + 1) rem
    else i

def odinStringFieldsIterator (s : OdinString) : OdinString × OdinBool × OdinString :=
  let start := odinTrimLeftSpaceAux s 0 s.size
  if start >= s.size then
    ((#[] : OdinString), false, s)
  else
    let finish := odinScanNonSpaceAux s start (s.size - start)
    (s.extract start finish, true, s.extract finish s.size)

def odinStrconvParseU64MaybePrefixed (s : OdinString) : Result (UInt64 × Bool) :=
  if s.size == 0 then
    .ok ((0 : UInt64), false)
  else
    let idx0 : Nat :=
      if h : 1 < s.size then
        if s[0] == (43 : UInt8) then 1 else 0
      else 0
    let (base, idx1) : Nat × Nat :=
      if h : idx0 + 2 < s.size then
        if s[idx0]'(by omega) == (48 : UInt8) then
          let p := s[idx0 + 1]'(by omega)
          if p == (98 : UInt8) then (2, idx0 + 2)
          else if p == (111 : UInt8) then (8, idx0 + 2)
          else if p == (100 : UInt8) then (10, idx0 + 2)
          else if p == (122 : UInt8) then (12, idx0 + 2)
          else if p == (120 : UInt8) then (16, idx0 + 2)
          else (10, idx0)
        else (10, idx0)
      else (10, idx0)
    .ok (odinParseU64Loop s base idx1 0 0 (s.size - idx1))

def odinLinearSearchLoop {α : Type} [BEq α] (s : Array α) (key : α) (i : Nat) : Nat → Int64 × Bool
  | 0 => ((-1 : Int64), false)
  | rem + 1 =>
    if h : i < s.size then
      if s[i] == key then (Int64.ofNat i, true)
      else odinLinearSearchLoop s key (i + 1) rem
    else ((-1 : Int64), false)

def odinSliceLinearSearch {α : Type} [BEq α] (s : OdinSlice α) (key : α) : Result (I64 × OdinBool) :=
  if (s.size : Int) > i64MaxInt then
    .ub "slice.linear_search: slice length overflows i64"
  else
    .ok (odinLinearSearchLoop s key 0 s.size)

-- Stage 27: `core:net.split_url` (core/net/url.odin:30-77) and
-- `core:encoding/entity.percent_decode` (core/encoding/entity/entity.odin:449-476).

def odinNetSplitUrl (url : OdinString) : Result (OdinString × OdinString × OdinString × Unit × OdinString) :=
  if (url.size : Int) > i64MaxInt then
    .ub "net.split_url: string length overflows i64"
  else
    let sep : OdinString := #[(58 : U8), (47 : U8), (47 : U8)]
    let i0 := if sep.size > url.size then (-1 : I64) else odinStringIndexAux url sep 0 (url.size - sep.size + 1)
    let (scheme, s1) :=
      if i0 >= (0 : I64) then
        let k := i0.toInt.toNat
        (url.extract 0 k, url.extract (k + 3) url.size)
      else
        ((#[] : OdinString), url)
    let i1 := odinStringIndexByteAux s1 (35 : U8) 0
    let (fragment, s2) :=
      if i1 >= (0 : I64) then
        let k := i1.toInt.toNat
        (s1.extract (k + 1) s1.size, s1.extract 0 k)
      else
        ((#[] : OdinString), s1)
    let i2 := odinStringIndexByteAux s2 (63 : U8) 0
    let s3 := if i2 >= (0 : I64) then s2.extract 0 i2.toInt.toNat else s2
    let i3 := odinStringIndexByteAux s3 (47 : U8) 0
    let (host, path) :=
      if i3 < (0 : I64) then
        (s3, (#[(47 : U8)] : OdinString))
      else
        let k := i3.toInt.toNat
        (s3.extract 0 k, s3.extract k s3.size)
    .ok (scheme, host, path, (), fragment)

def odinEntityPercentDecodeLoop (s : OdinString) (i : Nat) (acc : OdinString) (escaped : Bool) : Nat → OdinString × OdinBool × I64
  | 0 => if escaped then (acc, true, (0 : I64)) else (s, false, (0 : I64))
  | rem + 1 =>
    if h : i < s.size then
      if s[i] == (37 : U8) then
        let (v, ok) := odinHexDecodeSequence (s.extract (i + 1) (min (i + 3) s.size))
        if ok then
          odinEntityPercentDecodeLoop s (i + 3) (acc.push v) true rem
        else
          ((#[] : OdinString), false, (1 : I64))
      else
        odinEntityPercentDecodeLoop s (i + 1) (acc.push s[i]) escaped rem
    else
      if escaped then (acc, true, (0 : I64)) else (s, false, (0 : I64))

def odinEntityPercentDecode (s : OdinString) : Result (OdinString × OdinBool × I64) :=
  if (s.size : Int) > i64MaxInt - 2 then
    .ub "entity.percent_decode: string length overflows i64"
  else
    .ok (odinEntityPercentDecodeLoop s 0 #[] false s.size)

-- Stage 28: `core:strconv.parse_int` (1-arg, core/strconv/strconv.odin:193-257),
-- `core:math.{floor_div,floor_divmod}` (core/math/math.odin:1079-1117),
-- `core:time/datetime` pure types/procs (core/time/datetime/{constants,datetime,validation}.odin),
-- and `core:fmt` `%02d`/`%04d`/`%c` formatters.

def odinStrconvParseIntMaybePrefixed (s : OdinString) : Result (Int64 × Bool) :=
  if s.size == 0 then
    .ok ((0 : Int64), false)
  else
    let (neg, idx0) : Bool × Nat :=
      if h : 1 < s.size then
        if s[0] == (45 : UInt8) then (true, 1)
        else if s[0] == (43 : UInt8) then (false, 1)
        else (false, 0)
      else (false, 0)
    let (base, idx1) : Int × Nat :=
      if h : idx0 + 2 < s.size then
        if s[idx0]'(by omega) == (48 : UInt8) then
          let p := s[idx0 + 1]'(by omega)
          if p == (98 : UInt8) then (2, idx0 + 2)
          else if p == (111 : UInt8) then (8, idx0 + 2)
          else if p == (100 : UInt8) then (10, idx0 + 2)
          else if p == (122 : UInt8) then (12, idx0 + 2)
          else if p == (120 : UInt8) then (16, idx0 + 2)
          else (10, idx0)
        else (10, idx0)
      else (10, idx0)
    .ok (odinParseIntLoop s base neg idx1 0 0 (s.size - idx1))

def odinMathFloorDivmod (x y : I64) : Result (I64 × I64) :=
  if y == (0 : I64) then
    .ub "math.floor_divmod: division by zero"
  else if x.toInt == i64MinInt && y.toInt == -1 then
    .ub "math.floor_divmod: i64.min / -1 overflow"
  else
    let a := Int.tdiv x.toInt y.toInt
    let r := Int.tmod x.toInt y.toInt
    if (r > 0 && y.toInt < 0) || (r < 0 && y.toInt > 0) then
      .ok (Int64.ofInt (a - 1), Int64.ofInt (r + y.toInt))
    else
      .ok (Int64.ofInt a, Int64.ofInt r)

def odinMathFloorDiv (x y : I64) : Result I64 := do
  let (q, _) ← odinMathFloorDivmod x y
  return q

structure OdinDatetimeDate where
  year : I64 := (0 : I64)
  month : I8 := (0 : I8)
  day : I8 := (0 : I8)
  deriving DecidableEq, Repr, Inhabited

inductive OdinDatetimeTZDateKind where
  | No_Leap
  | Leap
  | Month_Week_Day
  deriving DecidableEq, Repr, Inhabited

structure OdinDatetimeTZTransitionDate where
  type : OdinDatetimeTZDateKind := OdinDatetimeTZDateKind.No_Leap
  month : U8 := (0 : U8)
  week : U8 := (0 : U8)
  day : U16 := (0 : U16)
  time : I64 := (0 : I64)
  deriving DecidableEq, Repr, Inhabited

structure OdinDatetimeTZRRule where
  has_dst : OdinBool := false
  std_name : OdinString := (#[] : OdinString)
  std_offset : I64 := (0 : I64)
  std_date : OdinDatetimeTZTransitionDate := default
  dst_name : OdinString := (#[] : OdinString)
  dst_offset : I64 := (0 : I64)
  dst_date : OdinDatetimeTZTransitionDate := default
  deriving DecidableEq, Repr, Inhabited

def odinDatetimeIsLeapYearI64 (y : I64) : OdinBool :=
  odinDatetimeIsLeapYear y.toInt

def odinDatetimeDayOfWeek (ord : I64) : I8 :=
  Int8.ofInt (Int.fmod ord.toInt 7)

def odinDatetimeLastDayOfMonth (year : I64) (month : I8) : Result (I8 × I64) :=
  let y := year.toInt
  let m := month.toInt
  if y < -25252734927766552 || y > 25252734927766552 then
    .ok ((0 : I8), (1 : I64))
  else if m < 1 || m > 12 then
    .ok ((0 : I8), (2 : I64))
  else
    let dim := if m == 2 && odinDatetimeIsLeapYear y then 29 else odinDatetimeMonthDays m
    .ok (Int8.ofInt dim, (0 : I64))

def odinDatetimeUnsafeDateToOrdinal (date : OdinDatetimeDate) : I64 :=
  let ym1 : I64 := date.year - (1 : I64)
  let m64 : I64 := i8ToI64 date.month
  let d64 : I64 := i8ToI64 date.day
  let ord0 : I64 :=
    (365 : I64) * ym1
    + Int64.ofInt (Int.fdiv ym1.toInt 4)
    - Int64.ofInt (Int.fdiv ym1.toInt 100)
    + Int64.ofInt (Int.fdiv ym1.toInt 400)
    + Int64.ofInt (Int.fdiv (((367 : I64) * m64 - (362 : I64)).toInt) 12)
  let corr : I64 :=
    if date.month <= (2 : I8) then (0 : I64)
    else if odinDatetimeIsLeapYear date.year.toInt then (-1 : I64)
    else (-2 : I64)
  ord0 + corr + d64

def odinDatetimeUnsafeOrdinalToDate (ordinal : I64) : OdinDatetimeDate :=
  let d0 : I64 := ordinal - (1 : I64)
  let n400 : I64 := Int64.ofInt (Int.fdiv d0.toInt 146097)
  let d1 : Int := Int.fmod d0.toInt 146097
  let n100 : I64 := Int64.ofInt (Int.fdiv d1 36524)
  let d2 : Int := Int.fmod d1 36524
  let n4 : I64 := Int64.ofInt (Int.fdiv d2 1461)
  let d3 : Int := Int.fmod d2 1461
  let n1 : I64 := Int64.ofInt (Int.fdiv d3 365)
  let yBase : I64 := (400 : I64) * n400 + (100 : I64) * n100 + (4 : I64) * n4 + n1
  let year : I64 := if n100 == (4 : I64) || n1 == (4 : I64) then yBase else yBase + (1 : I64)
  let jan1 : I64 := odinDatetimeUnsafeDateToOrdinal { year := year, month := (1 : I8), day := (1 : I8) }
  let mar1 : I64 := odinDatetimeUnsafeDateToOrdinal { year := year, month := (3 : I8), day := (1 : I8) }
  let priorDays : I64 := ordinal - jan1
  let corr : I64 :=
    if ordinal < mar1 then (0 : I64)
    else if odinDatetimeIsLeapYear year.toInt then (1 : I64)
    else (2 : I64)
  let month : I8 := i64ToI8 (Int64.ofInt (Int.fdiv (((12 : I64) * (priorDays + corr) + (373 : I64)).toInt) 367))
  let day : I8 := i64ToI8 (ordinal - odinDatetimeUnsafeDateToOrdinal { year := year, month := month, day := (1 : I8) } + (1 : I64))
  { year := year, month := month, day := day }

def odinFormatI64ZeroPad (w : Nat) (x : I64) : OdinString :=
  let v := x.toInt
  let digits := odinFormatNatDigits v.natAbs [] 20
  if v < 0 then
    let pad := if w > digits.length + 1 then List.replicate (w - (digits.length + 1)) (48 : UInt8) else []
    ((45 : UInt8) :: (pad ++ digits)).toArray
  else
    let pad := if w > digits.length then List.replicate (w - digits.length) (48 : UInt8) else []
    (pad ++ digits).toArray

def odinFormatCharU8 (b : U8) : OdinString :=
  if b < (128 : U8) then #[b]
  else #[UInt8.ofNat (0xC0 + b.toNat / 64), UInt8.ofNat (0x80 + b.toNat % 64)]

-- Stage 28 Track 3 minimal stdlib primitives:
-- 1. `math.is_inf(x, sign)` (`core/math/math.odin:1690-1699`) and
--    Odin IEEE-754 `minNum`/`maxNum` 2-arg `min`/`max` on `f64`.
def odinFloatIsInf (f : Float) (sign : Int64) : Bool :=
  if sign > (0 : Int64) then f.isInf && f > 0.0
  else if sign < (0 : Int64) then f.isInf && f < 0.0
  else f.isInf

def odinMinF64 (a b : Float) : Float :=
  if a.isNaN then b
  else if b.isNaN then a
  else if a < b then a
  else if b < a then b
  else if (a.toBits >>> (63 : UInt64)) == (1 : UInt64) then a else b

def odinMaxF64 (a b : Float) : Float :=
  if a.isNaN then b
  else if b.isNaN then a
  else if a > b then a
  else if b > a then b
  else if (a.toBits >>> (63 : UInt64)) == (0 : UInt64) then a else b

-- 2. Bit-exact IEEE-754 binary32 -> binary64 widening (`f64(f32)`).
def f32BitsToF64Bits (u : UInt32) : UInt64 :=
  let sign : UInt64 := (u >>> (31 : UInt32)).toUInt64 <<< (63 : UInt64)
  let exp  : UInt64 := ((u >>> (23 : UInt32)) &&& (0xFF : UInt32)).toUInt64
  let frac : UInt64 := (u &&& (0x7FFFFF : UInt32)).toUInt64
  if exp == (0 : UInt64) then
    if frac == (0 : UInt64) then sign
    else
      let lz : UInt64 := (u32Clz (u &&& (0x7FFFFF : UInt32))).toUInt64
      let shift : UInt64 := lz - (8 : UInt64)
      let normFrac : UInt64 := (frac <<< shift) &&& (0x7FFFFF : UInt64)
      let newExp : UInt64 := (897 : UInt64) - shift
      sign ||| (newExp <<< (52 : UInt64)) ||| (normFrac <<< (29 : UInt64))
  else if exp == (0xFF : UInt64) then
    if frac == (0 : UInt64) then sign ||| ((0x7FF : UInt64) <<< (52 : UInt64))
    else sign ||| ((0x7FF : UInt64) <<< (52 : UInt64)) ||| ((1 : UInt64) <<< (51 : UInt64)) ||| (frac <<< (29 : UInt64))
  else
    let newExp : UInt64 := exp + (896 : UInt64)
    sign ||| (newExp <<< (52 : UInt64)) ||| (frac <<< (29 : UInt64))

def f32ToF64 (u : OdinFloat32) : OdinFloat64 :=
  Float.ofBits (f32BitsToF64Bits u)

-- 3. `core:encoding/endian` checked little-endian put/get (`core/encoding/endian/endian.odin:70-163`).
def endianPutU32LE (b : OdinSlice U8) (v : U32) : OdinSlice U8 × OdinBool :=
  if h : 4 ≤ b.size then
    let b0 := b.set 0 (v &&& 0xFF).toUInt8 (by omega)
    let b1 := b0.set 1 ((v >>> 8) &&& 0xFF).toUInt8 (by simp [b0]; omega)
    let b2 := b1.set 2 ((v >>> 16) &&& 0xFF).toUInt8 (by simp [b1, b0]; omega)
    let b3 := b2.set 3 ((v >>> 24) &&& 0xFF).toUInt8 (by simp [b2, b1, b0]; omega)
    (b3, true)
  else (b, false)

def endianPutU64LE (b : OdinSlice U8) (v : U64) : OdinSlice U8 × OdinBool :=
  if h : 8 ≤ b.size then
    let b0 := b.set 0 (v &&& 0xFF).toUInt8 (by omega)
    let b1 := b0.set 1 ((v >>> 8) &&& 0xFF).toUInt8 (by simp [b0]; omega)
    let b2 := b1.set 2 ((v >>> 16) &&& 0xFF).toUInt8 (by simp [b1, b0]; omega)
    let b3 := b2.set 3 ((v >>> 24) &&& 0xFF).toUInt8 (by simp [b2, b1, b0]; omega)
    let b4 := b3.set 4 ((v >>> 32) &&& 0xFF).toUInt8 (by simp [b3, b2, b1, b0]; omega)
    let b5 := b4.set 5 ((v >>> 40) &&& 0xFF).toUInt8 (by simp [b4, b3, b2, b1, b0]; omega)
    let b6 := b5.set 6 ((v >>> 48) &&& 0xFF).toUInt8 (by simp [b5, b4, b3, b2, b1, b0]; omega)
    let b7 := b6.set 7 ((v >>> 56) &&& 0xFF).toUInt8 (by simp [b6, b5, b4, b3, b2, b1, b0]; omega)
    (b7, true)
  else (b, false)

def endianPutI32LE (b : OdinSlice U8) (v : I32) : OdinSlice U8 × OdinBool :=
  endianPutU32LE b v.toUInt32

def endianPutI64LE (b : OdinSlice U8) (v : I64) : OdinSlice U8 × OdinBool :=
  endianPutU64LE b v.toUInt64

def endianPutF64LE (b : OdinSlice U8) (v : OdinFloat64) : OdinSlice U8 × OdinBool :=
  endianPutU64LE b v.toBits

def endianGetU32LE (b : OdinSlice U8) : U32 × OdinBool :=
  if h : 4 ≤ b.size then
    let b0 := b[0]'(by omega)
    let b1 := b[1]'(by omega)
    let b2 := b[2]'(by omega)
    let b3 := b[3]'(by omega)
    (UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216), true)
  else ((0 : U32), false)

def endianGetU64LE (b : OdinSlice U8) : U64 × OdinBool :=
  if h : 8 ≤ b.size then
    let b0 := b[0]'(by omega)
    let b1 := b[1]'(by omega)
    let b2 := b[2]'(by omega)
    let b3 := b[3]'(by omega)
    let b4 := b[4]'(by omega)
    let b5 := b[5]'(by omega)
    let b6 := b[6]'(by omega)
    let b7 := b[7]'(by omega)
    (UInt64.ofNat (
      b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 +
      b4.toNat * 4294967296 + b5.toNat * 1099511627776 +
      b6.toNat * 281474976710656 + b7.toNat * 72057594037927936), true)
  else ((0 : U64), false)

def endianGetI32LE (b : OdinSlice U8) : I32 × OdinBool :=
  let (u, ok) := endianGetU32LE b
  (u.toInt32, ok)

def endianGetI64LE (b : OdinSlice U8) : I64 × OdinBool :=
  let (u, ok) := endianGetU64LE b
  (u.toInt64, ok)

def endianGetF32LE (b : OdinSlice U8) : OdinFloat32 × OdinBool :=
  endianGetU32LE b

def endianGetF64LE (b : OdinSlice U8) : OdinFloat64 × OdinBool :=
  let (u, ok) := endianGetU64LE b
  (Float.ofBits u, ok)

-- 4. `slice.reinterpret([]byte, []f32)` and byte-exact `copy(slice.reinterpret([]byte, out), src)`.
def sliceReinterpretF32ToBytesAux (v : OdinSlice OdinFloat32) (i : Nat) (acc : OdinSlice U8) : Nat → OdinSlice U8
  | 0 => acc
  | rem + 1 =>
    if h : i < v.size then
      let u := v[i]'h
      let acc' := (((acc.push (u &&& 0xFF).toUInt8).push ((u >>> 8) &&& 0xFF).toUInt8).push ((u >>> 16) &&& 0xFF).toUInt8).push ((u >>> 24) &&& 0xFF).toUInt8
      sliceReinterpretF32ToBytesAux v (i + 1) acc' rem
    else acc

def sliceReinterpretF32ToBytes (v : OdinSlice OdinFloat32) : OdinSlice U8 :=
  sliceReinterpretF32ToBytesAux v 0 #[] v.size

def sliceBytesToF32Aux (b : OdinSlice U8) (i : Nat) (acc : OdinSlice OdinFloat32) : Nat → OdinSlice OdinFloat32
  | 0 => acc
  | rem + 1 =>
    if h : 4 * i + 3 < b.size then
      let b0 := b[4 * i]'(by omega)
      let b1 := b[4 * i + 1]'(by omega)
      let b2 := b[4 * i + 2]'(by omega)
      let b3 := b[4 * i + 3]'(by omega)
      let u := UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)
      sliceBytesToF32Aux b (i + 1) (acc.push u) rem
    else acc

def sliceBytesToF32 (b : OdinSlice U8) : OdinSlice OdinFloat32 :=
  sliceBytesToF32Aux b 0 #[] (b.size / 4)

def sliceCopyIntoF32Reinterpret (out : OdinSlice OdinFloat32) (src : OdinSlice U8) : Result (OdinSlice OdinFloat32) := do
  let raw := sliceReinterpretF32ToBytes out
  let rawLen ← sliceLen raw
  let updated ← sliceCopyInto raw (0 : I64) rawLen src
  pure (sliceBytesToF32 updated)

end LeadinTrusted
