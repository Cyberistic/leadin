import LeadinTrusted.Semantics
import TinyQueryVerified.Stage19Sigv4Captured

namespace TinyQueryVerified.Stage19Sigv4Spec

open LeadinTrusted
open TinyQueryVerified.Stage19Sigv4Captured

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

/-- Independent Howard Hinnant civil-days algorithm (days since 1970-01-01).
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

/-! ## 2. AWS SigV4 `YYYYMMDDTHHMMSSZ` Timestamp Specification -/

def isAmzDigit (b : U8) : Bool :=
  (b >= (48 : U8)) && (b <= (57 : U8))

def dec2 (b0 b1 : U8) : Int :=
  ((b0 - (48 : U8)).toNat * 10 + (b1 - (48 : U8)).toNat : Nat)

def dec4 (b0 b1 b2 b3 : U8) : Int :=
  ((b0 - (48 : U8)).toNat * 1000 + (b1 - (48 : U8)).toNat * 100 +
   (b2 - (48 : U8)).toNat * 10 + (b3 - (48 : U8)).toNat : Nat)

/-- Exact 16-byte AWS SigV4 timestamp format: `YYYYMMDDTHHMMSSZ` (all ASCII digits at non-T/Z slots). -/
def isAmzFormat (s : OdinString) : Prop :=
  ∃ h : s.size = 16,
    s[8]'(by omega) = (84 : U8) ∧
    s[15]'(by omega) = (90 : U8) ∧
    ∀ i (hi : i < 16), i ≠ 8 → i ≠ 15 → isAmzDigit (s[i]'(by omega)) = true

def amzYear (s : OdinString) (h : s.size = 16) : Int :=
  dec4 (s[0]'(by omega)) (s[1]'(by omega)) (s[2]'(by omega)) (s[3]'(by omega))

def amzMonth (s : OdinString) (h : s.size = 16) : Int :=
  dec2 (s[4]'(by omega)) (s[5]'(by omega))

def amzDay (s : OdinString) (h : s.size = 16) : Int :=
  dec2 (s[6]'(by omega)) (s[7]'(by omega))

def amzHour (s : OdinString) (h : s.size = 16) : Int :=
  dec2 (s[9]'(by omega)) (s[10]'(by omega))

def amzMin (s : OdinString) (h : s.size = 16) : Int :=
  dec2 (s[11]'(by omega)) (s[12]'(by omega))

def amzSec (s : OdinString) (h : s.size = 16) : Int :=
  dec2 (s[13]'(by omega)) (s[14]'(by omega))

/-- Syntactic range guard actually checked by `sigv4.parse_amz_unix`. -/
def isAmzSyntacticRange (s : OdinString) : Prop :=
  ∃ h : s.size = 16,
    s[8]'(by omega) = (84 : U8) ∧
    s[15]'(by omega) = (90 : U8) ∧
    (∀ i (hi : i < 16), i ≠ 8 → i ≠ 15 → isAmzDigit (s[i]'(by omega)) = true) ∧
    1 ≤ amzMonth s h ∧ amzMonth s h ≤ 12 ∧
    1 ≤ amzDay s h ∧ amzDay s h ≤ 31 ∧
    amzHour s h ≤ 23 ∧ amzMin s h ≤ 59 ∧ amzSec s h ≤ 60

/-- True Gregorian calendar validity for an AWS SigV4 timestamp. -/
def isAmzValidCalendar (s : OdinString) : Prop :=
  ∃ h : s.size = 16,
    s[8]'(by omega) = (84 : U8) ∧
    s[15]'(by omega) = (90 : U8) ∧
    (∀ i (hi : i < 16), i ≠ 8 → i ≠ 15 → isAmzDigit (s[i]'(by omega)) = true) ∧
    isValidGregorianDate (amzYear s h) (amzMonth s h) (amzDay s h) ∧
    amzHour s h ≤ 23 ∧ amzMin s h ≤ 59 ∧ amzSec s h ≤ 60

/-! ## 3. `trim_header_val` Specification -/

def collapseSpacesAux (t : OdinString) (i : Nat) (acc : OdinString) (sp : Bool) : Nat → OdinString
  | 0 => acc
  | rem + 1 =>
    if h : i < t.size then
      let c := t[i]'h
      if c == (32 : U8) || c == (9 : U8) then
        if !sp then collapseSpacesAux t (i + 1) (acc.push (32 : U8)) true rem
        else collapseSpacesAux t (i + 1) acc true rem
      else
        collapseSpacesAux t (i + 1) (acc.push c) false rem
    else acc

def collapseSpaces (t : OdinString) : OdinString :=
  collapseSpacesAux t 0 #[] false t.size

def trimHeaderValSpec (v : OdinString) : OdinString :=
  collapseSpaces (odinStringTrimSpace v)

/-! ## 4. `find_hdr` Specification -/

def isAsciiString (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), (s[i]'hi) < (128 : U8)

def asciiCaseEq (u v : OdinString) : Bool :=
  if u.size != v.size then false
  else odinAsciiEqualFoldAux u v 0 u.size

def findHdrAux (headers : OdinSlice Header) (want : OdinString) (i : Nat) : Nat → OdinString × Bool
  | 0 => (#[], false)
  | rem + 1 =>
    if h : i < headers.size then
      let hdr := headers[i]'h
      if asciiCaseEq (odinStringTrimSpace hdr.name) want then (hdr.value, true)
      else findHdrAux headers want (i + 1) rem
    else (#[], false)

def findHdrSpec (headers : OdinSlice Header) (want : OdinString) : OdinString × Bool :=
  findHdrAux headers want 0 headers.size

/-! ## 5. Concrete Golden & Bug Counterexample Test Vectors -/

-- "19700101T000000Z"
def vecEpoch : OdinString := #[49,57,55,48,48,49,48,49,84,48,48,48,48,48,48,90]
-- "19700101T235960Z" (leap second)
def vecLeapSec : OdinString := #[49,57,55,48,48,49,48,49,84,50,51,53,57,54,48,90]
-- "19700102T000000Z"
def vecDay2 : OdinString := #[49,57,55,48,48,49,48,50,84,48,48,48,48,48,48,90]
-- "20000229T123456Z" (divisible-by-400 leap day)
def vec2000Leap : OdinString := #[50,48,48,48,48,50,50,57,84,49,50,51,52,53,54,90]
-- "20240229T000000Z" (modern leap day)
def vec2024Leap : OdinString := #[50,48,50,52,48,50,50,57,84,48,48,48,48,48,48,90]
-- "00000101T000000Z" (min 4-digit year)
def vecYear0000 : OdinString := #[48,48,48,48,48,49,48,49,84,48,48,48,48,48,48,90]
-- "99991231T235959Z" (max 4-digit year)
def vecYear9999 : OdinString := #[57,57,57,57,49,50,51,49,84,50,51,53,57,53,57,90]
-- Bug counterexamples: invalid calendar dates silently accepted!
-- "19000229T000000Z" (1900 is NOT a leap year!)
def vec1900Feb29 : OdinString := #[49,57,48,48,48,50,50,57,84,48,48,48,48,48,48,90]
-- "20230229T000000Z" (2023 is NOT a leap year!)
def vec2023Feb29 : OdinString := #[50,48,50,51,48,50,50,57,84,48,48,48,48,48,48,90]
-- "20240431T000000Z" (April has 30 days!)
def vec2024Apr31 : OdinString := #[50,48,50,52,48,52,51,49,84,48,48,48,48,48,48,90]
-- Malformed inputs rejected as (0, false)
-- "20240101T240000Z" (hour 24)
def vecBadHour : OdinString := #[50,48,50,52,48,49,48,49,84,50,52,48,48,48,48,90]
-- "20241301T000000Z" (month 13)
def vecBadMonth : OdinString := #[50,48,50,52,49,51,48,49,84,48,48,48,48,48,48,90]
-- "20240101X000000Z" (bad separator)
def vecBadSep : OdinString := #[50,48,50,52,48,49,48,49,88,48,48,48,48,48,48,90]
-- "20240101T000000" (length 15)
def vecShort : OdinString := #[50,48,50,52,48,49,48,49,84,48,48,48,48,48,48]

-- Header trimming test vectors
-- "  foo \t\t  bar\t baz  "
def vecHdrValIn : OdinString := #[32,32,102,111,111,32,9,9,32,32,98,97,114,9,32,98,97,122,32,32]
-- "foo bar baz"
def vecHdrValOut : OdinString := #[102,111,111,32,98,97,114,32,98,97,122]
-- "   \t\r\n  "
def vecHdrSpaces : OdinString := #[32,32,32,9,13,10,32,32]

-- Header lookup test vectors
def vecHdrList : OdinSlice Header := #[
  { name := #[32,72,111,115,116,32], value := #[101,120,97,109,112,108,101] }, -- " Host " -> "example"
  { name := #[88,45,65,109,122,45,68,97,116,101], value := vec2024Leap }        -- "X-Amz-Date" -> "20240229T000000Z"
]
def vecWantHost : OdinString := #[104,111,115,116] -- "host"
def vecValHost : OdinString := #[101,120,97,109,112,108,101] -- "example"
def vecWantAmzDate : OdinString := #[120,45,97,109,122,45,100,97,116,101] -- "x-amz-date"
def vecWantMissing : OdinString := #[97,117,116,104] -- "auth"

end TinyQueryVerified.Stage19Sigv4Spec
