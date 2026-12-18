import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28TimezonesCaptured

namespace TinyQueryVerified.Stage28TimezonesSpec

open LeadinTrusted
open TinyQueryVerified.Stage28TimezonesCaptured

/-! ## 1. Independent Gregorian Calendar Math (Howard Hinnant algorithm) -/

def isGregorianLeapYear (y : Int) : Bool :=
  (y % 4 == 0) && ((y % 100 != 0) || (y % 400 == 0))

def gregorianDaysInMonth (y m : Int) : Int :=
  if m == 2 then (if isGregorianLeapYear y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30
  else if m == 1 || m == 3 || m == 5 || m == 7 || m == 8 || m == 10 || m == 12 then 31
  else 0

def isValidGregorianDate (y m d : Int) : Prop :=
  1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ gregorianDaysInMonth y m

/-- Safe year range for `days_from_civil`: `ord - 719163` fits in `i64` without signed overflow.
(Note: Odin's `MIN_DATE.year = -25252734927766552` underflows `ord - 719163`.) -/
def safeCivilYear (y : Int) : Prop :=
  -25252734927764582 ≤ y ∧ y ≤ 25252734927766552

/-- Safe Unix day range for `civil_from_days`: `z + 719163 ≤ MAX_ORD`.
Every `z : I64` already satisfies `z.toInt + 719163 ≥ MIN_ORD` (`-2^63 + 719163 > -9223372036854775234`). -/
def safeCivilDay (z : Int) : Prop :=
  i64MinInt ≤ z ∧ z ≤ 9223372036854055706

/-- Independent Howard Hinnant `days_from_civil` (days since 1970-01-01).
Uses March-shifted years and 400-year eras (146097 days), independent of
Odin `core:time/datetime`'s Reingold-Dershowitz year-1 ordinal formula. -/
def hinnantDaysFromCivil (y m d : Int) : Int :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := Int.fdiv y' 400
  let yoe := y' - era * 400
  let m' := if m > 2 then m - 3 else m + 9
  let doy := Int.fdiv (153 * m' + 2) 5 + d - 1
  let doe := yoe * 365 + Int.fdiv yoe 4 - Int.fdiv yoe 100 + doy
  era * 146097 + doe - 719468

/-- Independent Howard Hinnant `civil_from_days` (inverse of `hinnantDaysFromCivil`). -/
def hinnantCivilFromDays (z : Int) : Int × Int × Int :=
  let z' := z + 719468
  let era := Int.fdiv z' 146097
  let doe := z' - era * 146097
  let yoe := Int.fdiv (doe - Int.fdiv doe 1460 + Int.fdiv doe 36524 - Int.fdiv doe 146096) 365
  let y0 := yoe + era * 400
  let doy := doe - (365 * yoe + Int.fdiv yoe 4 - Int.fdiv yoe 100)
  let mp := Int.fdiv (5 * doy + 2) 153
  let d := doy - Int.fdiv (153 * mp + 2) 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := if m ≤ 2 then y0 + 1 else y0
  (y, m, d)

/-- Lexicographic order on civil dates `(y, m, d)`. -/
def dateLt (a b : Int × Int × Int) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1) ∨ (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)

/-! ## 2. Decimal Digit Parsing (`parse_uint_digits`) -/

def isAsciiDigit (b : U8) : Bool :=
  (b >= (48 : U8)) && (b <= (57 : U8))

def allAsciiDigitsRange (s : OdinString) (lo hi : Nat) : Prop :=
  ∀ i (h : i < s.size), lo ≤ i → i < hi → isAsciiDigit (s[i]'h) = true

def parseDecNatAux (s : OdinString) (idx : Nat) (acc : Nat) : Nat → Nat
  | 0 => acc
  | rem + 1 =>
    if h : idx < s.size then
      parseDecNatAux s (idx + 1) (acc * 10 + (s[idx]'h - (48 : U8)).toNat) rem
    else acc

def parseDecNat (s : OdinString) (lo hi : Nat) : Nat :=
  parseDecNatAux s lo 0 (hi - lo)

/-! ## 3. ISO-8601 Formatting & Parsing Specs -/

def dec2 (b0 b1 : U8) : Int :=
  ((b0 - (48 : U8)).toNat * 10 + (b1 - (48 : U8)).toNat : Nat)

def dec4 (b0 b1 b2 b3 : U8) : Int :=
  ((b0 - (48 : U8)).toNat * 1000 + (b1 - (48 : U8)).toNat * 100 +
   (b2 - (48 : U8)).toNat * 10 + (b3 - (48 : U8)).toNat : Nat)

def dig (n : Nat) : U8 := UInt8.ofNat (48 + n % 10)

def fmt2Nat (n : Nat) : List U8 :=
  [dig (n / 10), dig n]

def fmt4Nat (n : Nat) : List U8 :=
  [dig (n / 1000), dig (n / 100), dig (n / 10), dig n]

/-- Exact 25-byte or 28-byte ISO-8601 output for `0 ≤ year ≤ 9999` and `|offset_sec| < 360000`. -/
def epochToIsoSpec (epochSec offsetSec : Int) : OdinString :=
  let localSec := epochSec + offsetSec
  let days := Int.fdiv localSec 86400
  let rem := (Int.fmod localSec 86400).toNat
  let (y, m, d) := hinnantCivilFromDays days
  let hh := rem / 3600
  let mm := (rem % 3600) / 60
  let ss := rem % 60
  let sign : U8 := if offsetSec < 0 then (45 : U8) else (43 : U8)
  let absOff := offsetSec.natAbs
  let oh := absOff / 3600
  let om := (absOff % 3600) / 60
  let osRem := absOff % 60
  let base : List U8 :=
    fmt4Nat y.toNat ++ [(45 : U8)] ++ fmt2Nat m.toNat ++ [(45 : U8)] ++ fmt2Nat d.toNat ++
    [(84 : U8)] ++ fmt2Nat hh ++ [(58 : U8)] ++ fmt2Nat mm ++ [(58 : U8)] ++ fmt2Nat ss ++
    [sign] ++ fmt2Nat oh ++ [(58 : U8)] ++ fmt2Nat om
  if osRem ≠ 0 then
    (base ++ [(58 : U8)] ++ fmt2Nat osRem).toArray
  else
    base.toArray

/-- Epoch seconds range whose local time lies in `0000-01-01T00:00:00 .. 9999-12-31T23:59:59`.
`hinnantDaysFromCivil 0 1 1 = -719528`, `hinnantDaysFromCivil 9999 12 31 = 2932896`. -/
def isFourDigitLocalEpoch (localSec : Int) : Prop :=
  -62167219200 ≤ localSec ∧ localSec ≤ 253402300799

/-- Standard whole-minute UTC offset range accepted by `parse_fixed_offset`: `[-14:00, +14:00]`. -/
def isValidWholeMinuteOffset (off : Int) : Prop :=
  -50400 ≤ off ∧ off ≤ 50400 ∧ off % 60 = 0

/-- Full fixed UTC offset range (including sub-minute LMT offsets): `[-14:00:00, +14:00:00]`. -/
def isValidFixedOffset (off : Int) : Prop :=
  -50400 ≤ off ∧ off ≤ 50400

/-- Helper to construct ASCII `OdinString` constants cleanly without string-literal overhead. -/
def asciiStr (s : String) : OdinString := s.toUTF8.data

/-! ## 4. Timezone Name Validation (`tz_validate_name`) -/

def isTzAllowedChar (ch : U8) : Bool :=
  ((ch >= (65 : U8)) && (ch <= (90 : U8))) ||
  ((ch >= (97 : U8)) && (ch <= (122 : U8))) ||
  ((ch >= (48 : U8)) && (ch <= (57 : U8))) ||
  (ch == (95 : U8)) || (ch == (45 : U8)) || (ch == (43 : U8)) || (ch == (46 : U8))

/-- Declarative security specification for a valid IANA timezone name. -/
def tzNameValidProp (name : OdinString) : Prop :=
  1 ≤ name.size ∧ name.size ≤ 128 ∧
  (∀ h0 : 0 < name.size, name[0]'h0 ≠ (47 : U8) ∧ name[0]'h0 ≠ (46 : U8)) ∧
  (∀ hlast : name.size - 1 < name.size, name[name.size - 1]'hlast ≠ (47 : U8)) ∧
  (∀ i (hi : i < name.size), name[i]'hi = (47 : U8) ∨ isTzAllowedChar (name[i]'hi) = true) ∧
  (∀ i (hi : i + 1 < name.size), ¬(name[i]'(by omega) = (47 : U8) ∧ name[i + 1]'hi = (47 : U8))) ∧
  (∀ i (hi : i + 1 < name.size), ¬(name[i]'(by omega) = (47 : U8) ∧ name[i + 1]'hi = (46 : U8))) ∧
  (∀ i (hi : i + 1 < name.size), ¬(name[i]'(by omega) = (46 : U8) ∧ name[i + 1]'hi = (46 : U8)))

/-! ## 5. POSIX DST / RRule Transition & Offset Specs -/

/-- Exact calendar day (1..dim) for POSIX `Mm.w.d` transition rule (`1 ≤ m ≤ 12`, `1 ≤ w ≤ 5`, `0 ≤ dow ≤ 6`). -/
def rruleMwdDay (y m w dow : Int) : Int :=
  let firstOrd := hinnantDaysFromCivil y m 1 + 719163
  let firstDow := Int.fmod firstOrd 7
  let delta := (dow - firstDow + 7) % 7
  let day0 := 1 + delta + (w - 1) * 7
  let dim := gregorianDaysInMonth y m
  if day0 > dim then day0 - 7 else day0

/-- Exact UTC transition epoch (as mathematical `Int`) for a POSIX `TZ_Transition_Date`. -/
def rruleTransitionUtcSpec (y : Int) (td : OdinDatetimeTZTransitionDate) (activeOff : Int) : Int :=
  let daysSinceEpoch : Int :=
    match td.type with
    | .Month_Week_Day =>
      hinnantDaysFromCivil y td.month.toNat (rruleMwdDay y td.month.toNat td.week.toNat td.day.toNat)
    | .No_Leap =>
      let d0 : Int := (td.day.toNat : Int) - 1
      let d := if isGregorianLeapYear y && td.day.toNat ≥ 60 then d0 + 1 else d0
      hinnantDaysFromCivil y 1 1 + d
    | .Leap =>
      hinnantDaysFromCivil y 1 1 + (td.day.toNat : Int)
  daysSinceEpoch * 86400 + td.time.toInt - activeOff

/-- Exact POSIX RRule UTC offset (as mathematical `Int`) at a given Unix `epoch`. -/
def tzRruleOffsetSpec (rrule : OdinDatetimeTZRRule) (epoch : Int) : Int :=
  if !rrule.has_dst then
    rrule.std_offset.toInt
  else
    let y := (hinnantCivilFromDays (Int.fdiv epoch 86400)).1
    let startUtc := rruleTransitionUtcSpec y rrule.std_date rrule.std_offset.toInt
    let endUtc := rruleTransitionUtcSpec y rrule.dst_date rrule.dst_offset.toInt
    let inDst :=
      if startUtc ≤ endUtc then
        (epoch ≥ startUtc) && (epoch < endUtc)
      else
        (epoch ≥ startUtc) || (epoch < endUtc)
    if inDst then rrule.dst_offset.toInt else rrule.std_offset.toInt

/-- Well-formedness of a POSIX `TZ_Transition_Date` (standard POSIX TZ grammar bounds). -/
def validTransitionDate (td : OdinDatetimeTZTransitionDate) : Prop :=
  -604800 ≤ td.time.toInt ∧ td.time.toInt ≤ 604800 ∧
  match td.type with
  | .Month_Week_Day => 1 ≤ td.month.toNat ∧ td.month.toNat ≤ 12 ∧ 1 ≤ td.week.toNat ∧ td.week.toNat ≤ 5 ∧ td.day.toNat ≤ 6
  | .No_Leap => 1 ≤ td.day.toNat ∧ td.day.toNat ≤ 365
  | .Leap => td.day.toNat ≤ 365

/-- Practical year bound for RRule UTC arithmetic (avoids `days * 86400` i64 overflow; covers ±100 billion years!). -/
def safeRruleYear (y : Int) : Prop :=
  -100000000000 ≤ y ∧ y ≤ 100000000000

/-- Real-world IANA POSIX rules from `BUILTIN_TZ_RULES` in `timezones.odin`. -/
def rruleAmericaNewYork : OdinDatetimeTZRRule :=
  { has_dst := true
  , std_name := asciiStr "EST"
  , std_offset := (-18000 : I64)
  , std_date := { type := .Month_Week_Day, month := (3 : U8), week := (2 : U8), day := (0 : U16), time := (7200 : I64) }
  , dst_name := asciiStr "EDT"
  , dst_offset := (-14400 : I64)
  , dst_date := { type := .Month_Week_Day, month := (11 : U8), week := (1 : U8), day := (0 : U16), time := (7200 : I64) }
  }

def rruleAustraliaSydney : OdinDatetimeTZRRule :=
  { has_dst := true
  , std_name := asciiStr "AEST"
  , std_offset := (36000 : I64)
  , std_date := { type := .Month_Week_Day, month := (10 : U8), week := (1 : U8), day := (0 : U16), time := (7200 : I64) }
  , dst_name := asciiStr "AEDT"
  , dst_offset := (39600 : I64)
  , dst_date := { type := .Month_Week_Day, month := (4 : U8), week := (1 : U8), day := (0 : U16), time := (10800 : I64) }
  }

def rruleAsiaKolkata : OdinDatetimeTZRRule :=
  { has_dst := false
  , std_name := asciiStr "IST"
  , std_offset := (19800 : I64)
  }

end TinyQueryVerified.Stage28TimezonesSpec
