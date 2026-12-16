import LeadinTrusted.Semantics
import TinyQueryVerified.Stage19CanonicalCaptured

open LeadinTrusted
open TinyQueryVerified.Stage19CanonicalCaptured

namespace TinyQueryVerified.Stage19CanonicalSpec

/-- Decimal magnitude cap used by `canonical.odin`: `2^100`. -/
def decimalLimitInt : Int := 2 ^ 100

/-- Reference exact decimal rescaling on non-negative `u` with scale delta `k`. -/
def expectedDecimalRescaleNonneg (u : Int) (k : Nat) : I128 × Bool :=
  let scaled := u * (10 : Int) ^ k
  if scaled ≤ decimalLimitInt then (I128.ofInt scaled, true) else (0, false)

/-- Reference exact signed decimal rescaling over ALL `u : I128`, `from_, to : I64`:
    - `from_ > to`: rejected `(0, false)`
    - `from_ = to`: identity `(I128.ofInt u, true)`
    - `from_ < to`: exact `u * 10^(to - from_)` iff `-2^100 ≤ u * 10^(to - from_) ≤ 2^100`, else `(0, false)`. -/
def expectedDecimalRescale (u from_ to : Int) : I128 × Bool :=
  if from_ > to then ((0 : I128), false)
  else if from_ == to then (I128.ofInt u, true)
  else
    let scaled := u * (10 : Int) ^ (to - from_).toNat
    if -decimalLimitInt ≤ scaled ∧ scaled ≤ decimalLimitInt then (I128.ofInt scaled, true)
    else ((0 : I128), false)

/-- Reference first byte index of `c` in `s` starting at `i` for `rem` steps, or `none`. -/
def findByteAux (s : Array U8) (c : U8) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < s.size then
      if s[i] == c then some i else findByteAux s c (i + 1) rem
    else none

def findByte (s : Array U8) (c : U8) : Option Nat :=
  findByteAux s c 0 s.size

/-- Strip trailing `'0'` bytes down to index `dot + 1`. -/
def stripZerosAux (s : Array U8) (dot : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 =>
    if h : dot + 1 < e + 1 ∧ e < s.size then
      if s[e] == (48 : U8) then stripZerosAux s dot e else e + 1
    else e + 1

/-- Reference specification for `canonical.odin:trim_decimal`. -/
def expectedTrimDecimal (s : OdinString) : OdinString :=
  match findByte s 46 with
  | none => s
  | some dot =>
    let e := stripZerosAux s dot s.size
    s.extract 0 (if e == dot + 1 then dot else e)

/-- Reference specification for `canonical.odin:less_side`. -/
def expectedLessSide (d : Expr_Kind) : Bool :=
  match d with
  | .LT => true
  | .LE => true
  | _ => false

/-- Concrete Stage 19 bug input for `canonical.odin`:
    `-340282366920938463463374607431` has `|u| < 2^100`; previously `decimal_rescale(u, 0, 9)`
    overflowed `i128` to `(+768211456, true)`, now safely rejected as `(0, false)`. -/
def rescaleBugInput : I128 :=
  I128.ofInt (-340282366920938463463374607431)

/-- Concrete Stage 19 bug input `-2^100` at `from=0, to=1`; previously bypassed the upper-only
    `2^100` guard, now safely rejected as `(0, false)`. -/
def rescaleNegBoundInput : I128 :=
  I128.ofInt (-(2 ^ 100))

end TinyQueryVerified.Stage19CanonicalSpec
