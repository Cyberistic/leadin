import LeadinTrusted.Semantics
import TinyQueryVerified.Stage19TemporalCaptured

namespace TinyQueryVerified.Stage19TemporalSpec

open LeadinTrusted

/-- Exact ASCII decimal digit predicate: `'0'` (48) .. `'9'` (57). -/
def isAsciiDigit (b : U8) : Bool :=
  (b >= (48 : U8)) && (b <= (57 : U8))

/-- Every byte in `s` is an ASCII decimal digit. -/
def allAsciiDigits (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), isAsciiDigit (s[i]'hi) = true

/-- Boolean counterpart of `allAsciiDigits`. -/
def allAsciiDigitsBool (s : OdinString) : Bool :=
  s.all isAsciiDigit

/-- Exact ISO-8601 `YYYY-MM-DD` syntactic shape checked by `temporal.is_date`. -/
def isDateSpec (s : OdinString) : Prop :=
  ∃ h : s.size = 10,
    isAsciiDigit (s[0]'(by omega)) = true ∧
    isAsciiDigit (s[1]'(by omega)) = true ∧
    isAsciiDigit (s[2]'(by omega)) = true ∧
    isAsciiDigit (s[3]'(by omega)) = true ∧
    s[4]'(by omega) = (45 : U8) ∧
    isAsciiDigit (s[5]'(by omega)) = true ∧
    isAsciiDigit (s[6]'(by omega)) = true ∧
    s[7]'(by omega) = (45 : U8) ∧
    isAsciiDigit (s[8]'(by omega)) = true ∧
    isAsciiDigit (s[9]'(by omega)) = true

/-- Decidable boolean predicate for `isDateSpec`. -/
def isDateBool (s : OdinString) : Bool :=
  if h : s.size = 10 then
    isAsciiDigit (s[0]'(by omega)) &&
    isAsciiDigit (s[1]'(by omega)) &&
    isAsciiDigit (s[2]'(by omega)) &&
    isAsciiDigit (s[3]'(by omega)) &&
    (s[4]'(by omega) == (45 : U8)) &&
    isAsciiDigit (s[5]'(by omega)) &&
    isAsciiDigit (s[6]'(by omega)) &&
    (s[7]'(by omega) == (45 : U8)) &&
    isAsciiDigit (s[8]'(by omega)) &&
    isAsciiDigit (s[9]'(by omega))
  else false

/-- Exact ISO-8601 `HH:MM:SS` syntactic shape checked by `temporal.is_time`. -/
def isTimeSpec (s : OdinString) : Prop :=
  ∃ h : s.size = 8,
    isAsciiDigit (s[0]'(by omega)) = true ∧
    isAsciiDigit (s[1]'(by omega)) = true ∧
    s[2]'(by omega) = (58 : U8) ∧
    isAsciiDigit (s[3]'(by omega)) = true ∧
    isAsciiDigit (s[4]'(by omega)) = true ∧
    s[5]'(by omega) = (58 : U8) ∧
    isAsciiDigit (s[6]'(by omega)) = true ∧
    isAsciiDigit (s[7]'(by omega)) = true

/-- Decidable boolean predicate for `isTimeSpec`. -/
def isTimeBool (s : OdinString) : Bool :=
  if h : s.size = 8 then
    isAsciiDigit (s[0]'(by omega)) &&
    isAsciiDigit (s[1]'(by omega)) &&
    (s[2]'(by omega) == (58 : U8)) &&
    isAsciiDigit (s[3]'(by omega)) &&
    isAsciiDigit (s[4]'(by omega)) &&
    (s[5]'(by omega) == (58 : U8)) &&
    isAsciiDigit (s[6]'(by omega)) &&
    isAsciiDigit (s[7]'(by omega))
  else false

/-- Exact 9 zero-offset UTC tail spellings accepted by `temporal.is_zero_offset`:
`""`, `"Z"`, `"z"`, `"+00"`, `"-00"`, `"+0000"`, `"-0000"`, `"+00:00"`, `"-00:00"`. -/
def isZeroOffsetSpec (tail : OdinString) : Prop :=
  tail = (#[] : OdinString) ∨
  tail = (#[(90 : U8)] : OdinString) ∨
  tail = (#[(122 : U8)] : OdinString) ∨
  tail = (#[(43 : U8), (48 : U8), (48 : U8)] : OdinString) ∨
  tail = (#[(45 : U8), (48 : U8), (48 : U8)] : OdinString) ∨
  tail = (#[(43 : U8), (48 : U8), (48 : U8), (48 : U8), (48 : U8)] : OdinString) ∨
  tail = (#[(45 : U8), (48 : U8), (48 : U8), (48 : U8), (48 : U8)] : OdinString) ∨
  tail = (#[(43 : U8), (48 : U8), (48 : U8), (58 : U8), (48 : U8), (48 : U8)] : OdinString) ∨
  tail = (#[(45 : U8), (48 : U8), (48 : U8), (58 : U8), (48 : U8), (48 : U8)] : OdinString)

/-- Decidable boolean predicate for `isZeroOffsetSpec`. -/
def isZeroOffsetBool (tail : OdinString) : Bool :=
  tail == (#[] : OdinString) ||
  tail == (#[(90 : U8)] : OdinString) ||
  tail == (#[(122 : U8)] : OdinString) ||
  tail == (#[(43 : U8), (48 : U8), (48 : U8)] : OdinString) ||
  tail == (#[(45 : U8), (48 : U8), (48 : U8)] : OdinString) ||
  tail == (#[(43 : U8), (48 : U8), (48 : U8), (48 : U8), (48 : U8)] : OdinString) ||
  tail == (#[(45 : U8), (48 : U8), (48 : U8), (48 : U8), (48 : U8)] : OdinString) ||
  tail == (#[(43 : U8), (48 : U8), (48 : U8), (58 : U8), (48 : U8), (48 : U8)] : OdinString) ||
  tail == (#[(45 : U8), (48 : U8), (48 : U8), (58 : U8), (48 : U8), (48 : U8)] : OdinString)

/-- Advance index `j` past contiguous ASCII digits in `s`. -/
def scanDigitsAux (s : OdinString) (j : Nat) : Nat → Nat
  | 0 => j
  | rem + 1 =>
    if h : j < s.size then
      if isAsciiDigit (s[j]'h) then scanDigitsAux s (j + 1) rem else j
    else j

/-- End index of the maximal ASCII digit run starting at `j`. -/
def scanDigitsFrom (s : OdinString) (j : Nat) : Nat :=
  scanDigitsAux s j (s.size - j)

/-- Strip trailing ASCII `'0'` (48) bytes from `s`. -/
def stripTrailingZerosAux (s : OdinString) : Nat → OdinString
  | 0 => #[]
  | n + 1 =>
    if h : n < s.size then
      if s[n]'h == (48 : U8) then stripTrailingZerosAux s n
      else s.extract 0 (n + 1)
    else s.extract 0 (n + 1)

def stripTrailingZeros (s : OdinString) : OdinString :=
  stripTrailingZerosAux s s.size

/-- Parse optional `.digits` fraction starting at byte 19.
Returns `(false, 19)` on a lone `'.'` with zero following digits;
otherwise `(true, fracEnd)` with `19 ≤ fracEnd ≤ text.size`. -/
def parseFracEnd (text : OdinString) : Bool × Nat :=
  if hgt : 19 < text.size then
    if text[19]'hgt == (46 : U8) then
      let j := scanDigitsFrom text 20
      if j == 20 then (false, 19) else (true, j)
    else (true, 19)
  else (true, 19)

/-- Recognizability predicate for `normalize_timestamp`:
`YYYY-MM-DD(' '|'T')HH:MM:SS[.<digits>][<zero-offset>]`. -/
def isRecognizedTimestampBool (text : OdinString) : Bool :=
  if h19 : text.size < 19 then false
  else if !isDateBool (text.extract 0 10) then false
  else
    let sep := text[10]'(by omega)
    if sep != (32 : U8) && sep != (84 : U8) then false
    else if !isTimeBool (text.extract 11 19) then false
    else
      let p := parseFracEnd text
      if !p.1 then false
      else if p.2 < text.size && !isZeroOffsetBool (text.extract p.2 text.size) then false
      else true

def isRecognizedTimestamp (text : OdinString) : Prop :=
  isRecognizedTimestampBool text = true

/-- Reference functional specification for `normalize_timestamp`. -/
def normalizeTimestampSpec (text : OdinString) : OdinString :=
  if h19 : text.size < 19 then text
  else if !isDateBool (text.extract 0 10) then text
  else
    let sep := text[10]'(by omega)
    if sep != (32 : U8) && sep != (84 : U8) then text
    else if !isTimeBool (text.extract 11 19) then text
    else
      let p := parseFracEnd text
      if !p.1 then text
      else if p.2 < text.size && !isZeroOffsetBool (text.extract p.2 text.size) then text
      else
        let base := ((#[] : OdinString) ++ text.extract 0 10).push (84 : U8) ++ text.extract 11 19
        let withFrac :=
          if p.2 > 19 then
            let frac := stripTrailingZeros (text.extract 20 p.2)
            if frac.size > 0 then (base.push (46 : U8)) ++ frac else base
          else base
        withFrac.push (90 : U8)

/-- Concrete golden test vectors for `normalize_timestamp`. -/
def vecSpaceNaive : OdinString :=
  -- "2024-02-29 12:34:56"
  #[50,48,50,52,45,48,50,45,50,57,32,49,50,58,51,52,58,53,54]

def vecCanon : OdinString :=
  -- "2024-02-29T12:34:56Z"
  #[50,48,50,52,45,48,50,45,50,57,84,49,50,58,51,52,58,53,54,90]

def vecFracOffset : OdinString :=
  -- "2024-02-29 12:34:56.123000+00:00"
  #[50,48,50,52,45,48,50,45,50,57,32,49,50,58,51,52,58,53,54,46,49,50,51,48,48,48,43,48,48,58,48,48]

def vecCanonFrac : OdinString :=
  -- "2024-02-29T12:34:56.123Z"
  #[50,48,50,52,45,48,50,45,50,57,84,49,50,58,51,52,58,53,54,46,49,50,51,90]

def vecFracAllZero : OdinString :=
  -- "2024-02-29T12:34:56.000000z"
  #[50,48,50,52,45,48,50,45,50,57,84,49,50,58,51,52,58,53,54,46,48,48,48,48,48,48,122]

def vecLoneDot : OdinString :=
  -- "2024-02-29 12:34:56."
  #[50,48,50,52,45,48,50,45,50,57,32,49,50,58,51,52,58,53,54,46]

def vecNonzeroOffset : OdinString :=
  -- "2024-02-29T12:34:56+02:00"
  #[50,48,50,52,45,48,50,45,50,57,84,49,50,58,51,52,58,53,54,43,48,50,58,48,48]

def vecInfinity : OdinString :=
  -- "infinity"
  #[105,110,102,105,110,105,116,121]

def vecSyntacticNonCalendar : OdinString :=
  -- "9999-99-99 99:99:99"
  #[57,57,57,57,45,57,57,45,57,57,32,57,57,58,57,57,58,57,57]

def vecSyntacticNonCalendarOut : OdinString :=
  -- "9999-99-99T99:99:99Z"
  #[57,57,57,57,45,57,57,45,57,57,84,57,57,58,57,57,58,57,57,90]

end TinyQueryVerified.Stage19TemporalSpec
