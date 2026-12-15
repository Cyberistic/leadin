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

def i64ToF64 (x : Int64) : Float := Float.ofInt x.toInt
def u64ToF64 (x : UInt64) : Float := Float.ofNat x.toNat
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

end LeadinTrusted
