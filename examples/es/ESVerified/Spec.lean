import LeadinTrusted.Semantics
import LeadinTrusted.IEEE754
import ESVerified.Captured

/-!
# ESVerified.Spec

Pure mathematical ECMA-262 specifications for the Odin kernel in
`examples/es/es_core.odin`, built directly on `LeadinTrusted.IEEE754.F64Bits`
and exact integer / Unicode arithmetic.
-/

namespace ESVerified.Spec

open LeadinTrusted

/-- ECMA-262 §6.1.6.1.13 `Number::equal` (`===` on Numbers). -/
def numberEqualSpec (a b : U64) : Bool :=
  (F64Bits.mk a).ieeeEq (F64Bits.mk b)

/-- ECMA-262 §7.2.10 `SameValue` on Numbers (`Object.is`): all NaNs are equal
to each other, while `+0` and `-0` are distinct. -/
def sameValueSpec (a b : U64) : Bool :=
  let fa := F64Bits.mk a
  let fb := F64Bits.mk b
  if fa.isNaN && fb.isNaN then true
  else if fa.isNaN || fb.isNaN then false
  else a == b

/-- ECMA-262 §7.2.11 `SameValueZero` on Numbers (`Array.prototype.includes`,
`Map`, `Set`): all NaNs are equal to each other, and `+0` equals `-0`. -/
def sameValueZeroSpec (a b : U64) : Bool :=
  let fa := F64Bits.mk a
  let fb := F64Bits.mk b
  if fa.isNaN && fb.isNaN then true
  else if fa.isNaN || fb.isNaN then false
  else if fa.isZero && fb.isZero then true
  else a == b

/-- Exact mathematical truncation toward zero of an IEEE-754 binary64 number
(`truncate(ℝ(x))`), returning `0` for `NaN`, `+∞`, `-∞`, and `|x| < 1`. -/
def truncInt (x : F64Bits) : Int :=
  if x.exp < 1023 || x.exp == 2047 then
    0
  else
    let m : Nat := 2 ^ 52 + x.frac
    let mag : Nat :=
      if x.exp ≤ 1075 then
        m / 2 ^ (1075 - x.exp)
      else
        m * 2 ^ (x.exp - 1075)
    if x.sign then -(mag : Int) else (mag : Int)

/-- ECMA-262 §7.1.7 `ToUint32`: `truncate(x) mod 2^32` in `[0, 2^32 - 1]`. -/
def toUint32NatSpec (bits : U64) : Nat :=
  (truncInt (F64Bits.mk bits) % (2 ^ 32 : Int)).toNat

/-- ECMA-262 §7.1.6 `ToInt32`: signed representative of `ToUint32(x)` in
`[-2^31, 2^31 - 1]`. -/
def toInt32IntSpec (bits : U64) : Int :=
  let u := toUint32NatSpec bits
  if u ≥ 2 ^ 31 then (u : Int) - 2 ^ 32 else (u : Int)

/-- ECMA-262 §7.1.9 `ToUint16`: `truncate(x) mod 2^16` in `[0, 2^16 - 1]`. -/
def toUint16NatSpec (bits : U64) : Nat :=
  (truncInt (F64Bits.mk bits) % (2 ^ 16 : Int)).toNat

/-- ECMA-262 §7.1.8 `ToInt16`: signed representative of `ToUint16(x)` in
`[-2^15, 2^15 - 1]`. -/
def toInt16IntSpec (bits : U64) : Int :=
  let u := toUint16NatSpec bits
  if u ≥ 2 ^ 15 then (u : Int) - 2 ^ 16 else (u : Int)

/-- ECMA-262 §7.1.11 `ToUint8`: `truncate(x) mod 2^8` in `[0, 2^8 - 1]`. -/
def toUint8NatSpec (bits : U64) : Nat :=
  (truncInt (F64Bits.mk bits) % (2 ^ 8 : Int)).toNat

/-- ECMA-262 §7.1.10 `ToInt8`: signed representative of `ToUint8(x)` in
`[-2^7, 2^7 - 1]`. -/
def toInt8IntSpec (bits : U64) : Int :=
  let u := toUint8NatSpec bits
  if u ≥ 2 ^ 7 then (u : Int) - 2 ^ 8 else (u : Int)

/-- ECMA-262 §7.1.12 `ToUint8Clamp` in exact rational arithmetic over
`F64Bits`: NaN and `≤ 0` map to `0`, `≥ 255` (incl. `+∞`) maps to `255`,
and values in `(0, 255)` use exact round-to-nearest-ties-to-even. -/
def toUint8ClampSpec (bits : U64) : Nat :=
  let x := F64Bits.mk bits
  if x.isNaN || x.sign then
    0
  else if x.exp ≥ 1031 then
    255
  else if x.exp < 1022 then
    0
  else
    let num : Nat := 2 ^ 52 + x.frac
    let den : Nat := 2 ^ (1075 - x.exp)
    if num ≥ 255 * den then
      255
    else
      let f := num / den
      let r := num % den
      if 2 * r > den then f + 1
      else if 2 * r < den then f
      else if f % 2 == 1 then f + 1
      else f

/-- ECMA-262 shift count: `ToUint32(b) mod 32`. -/
def shiftCountSpec (b : U64) : Nat :=
  toUint32NatSpec b % 32

/-- ECMA-262 §6.1.6.1.17 `Number::leftShift`: signed 32-bit view of
`(ToUint32(a) * 2^(ToUint32(b) mod 32)) mod 2^32`. -/
def leftShiftSpec (a b : U64) : Int :=
  let u : Nat := (toUint32NatSpec a * 2 ^ shiftCountSpec b) % 2 ^ 32
  if u ≥ 2 ^ 31 then (u : Int) - 2 ^ 32 else (u : Int)

/-- ECMA-262 §6.1.6.1.18 `Number::signedRightShift`: exact floor division
`⌊ToInt32(a) / 2^(ToUint32(b) mod 32)⌋`. -/
def signedRightShiftSpec (a b : U64) : Int :=
  Int.fdiv (toInt32IntSpec a) (2 ^ shiftCountSpec b)

/-- ECMA-262 §6.1.6.1.19 `Number::unsignedRightShift`:
`⌊ToUint32(a) / 2^(ToUint32(b) mod 32)⌋`. -/
def unsignedRightShiftSpec (a b : U64) : Nat :=
  toUint32NatSpec a / 2 ^ shiftCountSpec b

/-- Signed 32-bit interpretation of a `Nat` in `[0, 2^32 - 1]`. -/
def natToInt32Spec (u : Nat) : Int :=
  let m : Nat := u % 2 ^ 32
  if m ≥ 2 ^ 31 then (m : Int) - 2 ^ 32 else (m : Int)

/-- ECMA-262 §6.1.6.1.20 `Number::bitwiseAND`. -/
def bitwiseAndSpec (a b : U64) : Int :=
  natToInt32Spec (toUint32NatSpec a &&& toUint32NatSpec b)

/-- ECMA-262 §6.1.6.1.21 `Number::bitwiseOR`. -/
def bitwiseOrSpec (a b : U64) : Int :=
  natToInt32Spec (toUint32NatSpec a ||| toUint32NatSpec b)

/-- ECMA-262 §6.1.6.1.22 `Number::bitwiseXOR`. -/
def bitwiseXorSpec (a b : U64) : Int :=
  natToInt32Spec (toUint32NatSpec a ^^^ toUint32NatSpec b)

/-- ECMA-262 §6.1.6.1.2 `Number::bitwiseNOT`. -/
def bitwiseNotSpec (a : U64) : Int :=
  natToInt32Spec (toUint32NatSpec a ^^^ (2 ^ 32 - 1))

/-- ECMA-262 §11.1.4 lead surrogate predicate (`0xD800 ≤ cu ≤ 0xDBFF`). -/
def isLeadSurrogateSpec (cu : U16) : Bool :=
  decide (0xD800 ≤ cu.toNat ∧ cu.toNat ≤ 0xDBFF)

/-- ECMA-262 §11.1.4 trail surrogate predicate (`0xDC00 ≤ cu ≤ 0xDFFF`). -/
def isTrailSurrogateSpec (cu : U16) : Bool :=
  decide (0xDC00 ≤ cu.toNat ∧ cu.toNat ≤ 0xDFFF)

/-- ECMA-262 §11.1.4 `UTF16SurrogatePairToCodePoint(lead, trail)`. -/
def utf16DecodeSpec (lead trail : U16) : Nat :=
  (lead.toNat - 0xD800) * 1024 + (trail.toNat - 0xDC00) + 0x10000

/-- Inverse lead surrogate encoder for supplementary code points `0x10000 ≤ cp ≤ 0x10FFFF`. -/
def utf16EncodeLead (cp : Nat) : U16 :=
  UInt16.ofNat (((cp - 0x10000) / 1024) + 0xD800)

/-- Inverse trail surrogate encoder for supplementary code points `0x10000 ≤ cp ≤ 0x10FFFF`. -/
def utf16EncodeTrail (cp : Nat) : U16 :=
  UInt16.ofNat (((cp - 0x10000) % 1024) + 0xDC00)

/-- ECMA-262 §11.1.4 `CodePointAt` / §22.1.3.3 `String.prototype.codePointAt`. -/
def utf16CodePointAtSpec (units : OdinSlice U16) (pos : I64) : U32 × Bool :=
  if h0 : pos.toInt < 0 then
    (0, false)
  else
    let i := pos.toInt.toNat
    if h1 : i < units.size then
      let first := units[i]
      if isLeadSurrogateSpec first then
        if h2 : i + 1 < units.size then
          let second := units[i + 1]
          if isTrailSurrogateSpec second then
            (UInt32.ofNat (utf16DecodeSpec first second), true)
          else
            (first.toUInt32, true)
        else
          (first.toUInt32, true)
      else
        (first.toUInt32, true)
    else
      (0, false)

end ESVerified.Spec
