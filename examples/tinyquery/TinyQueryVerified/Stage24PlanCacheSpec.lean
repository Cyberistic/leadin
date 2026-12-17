import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24PlanCacheCaptured

open LeadinTrusted
open TinyQueryVerified.Stage24PlanCacheCaptured

namespace TinyQueryVerified.Stage24PlanCacheSpec

/-- Pure predicate: non-empty ASCII token containing no ASCII whitespace. -/
def isAsciiToken (t : OdinString) : Prop :=
  0 < t.size ∧ ∀ i (hi : i < t.size), t[i]'hi < (128 : U8) ∧ odinIsAsciiSpace (t[i]'hi) = false

/-- Pure predicate: string consists solely of ASCII whitespace bytes. -/
def isAsciiWhitespace (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), odinIsAsciiSpace (s[i]'hi) = true

/-- Decimal value of a byte string of ASCII digits `'0'..'9'`. -/
def decimalValAux (d : OdinString) (i acc : Nat) : Nat → Nat
  | 0 => acc
  | rem + 1 =>
    if h : i < d.size then
      decimalValAux d (i + 1) (acc * 10 + (d[i]'h - (48 : U8)).toNat) rem
    else acc

def decimalVal (d : OdinString) : Nat :=
  decimalValAux d 0 0 d.size

/-- Canonical decimal string representing `v : U64` (non-empty `'0'..'9'` digits,
    no sign, no radix prefix, no underscores, value equals `v.toNat`). -/
def isCanonicalDecimalStr (d : OdinString) (v : U64) : Prop :=
  0 < d.size ∧
  (∀ i (hi : i < d.size), (48 : U8) ≤ d[i]'hi ∧ d[i]'hi ≤ (57 : U8)) ∧
  decimalVal d = v.toNat

/-- Pure check that every byte in `s[i ..< i + rem]` is an ASCII decimal digit `'0'..'9'`. -/
def isAllAsciiDigitsAux (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h < (48 : U8) || s[i]'h > (57 : U8) then false
      else isAllAsciiDigitsAux s (i + 1) rem
    else true

/-- Pure strict base-10 `parse_decimal_u64` specification: non-empty ASCII `'0'..'9'` digits only,
    explicit base 10, zeroed output on any failure (no radix prefix, `+`, `_`, or overflow leak). -/
def parseDecimalU64Spec (s : OdinString) : U64 × Bool :=
  if s.size == 0 || !isAllAsciiDigitsAux s 0 s.size then ((0 : U64), false)
  else
    let (v, ok) := odinParseU64Loop s 10 0 0 0 s.size
    if ok then (v, true) else ((0 : U64), false)

/-- Reference specification of `plan_cache.odin:parse_table_hash` (strict base-10, zeroed on failure). -/
def parseTableHashSpec (rest : OdinString) : OdinString × U64 × Bool :=
  let (t, _, s1) := odinStringFieldsIterator rest
  let (hv, _, s2) := odinStringFieldsIterator s1
  let (_, extra, _) := odinStringFieldsIterator s2
  if (t == (#[] : OdinString)) || extra then (#[], (0 : U64), false)
  else
    let (v, vok) := parseDecimalU64Spec hv
    if !vok then (#[], (0 : U64), false)
    else (t, v, true)

/-- Reference specification of `plan_cache.odin:parse_flag_hash` (strict base-10, zeroed on failure). -/
def parseFlagHashSpec (rest : OdinString) : Bool × U64 × Bool :=
  let (f, _, s1) := odinStringFieldsIterator rest
  let (hv, _, s2) := odinStringFieldsIterator s1
  let (_, extra, _) := odinStringFieldsIterator s2
  let s0 : OdinString := #[(48 : U8)]
  let s1b : OdinString := #[(49 : U8)]
  if ((f != s0) && (f != s1b)) || extra then (false, (0 : U64), false)
  else
    let (v, vok) := parseDecimalU64Spec hv
    if !vok then (false, (0 : U64), false)
    else (f == s1b, v, true)

def sZero : OdinString := #[48]
def sOne : OdinString := #[49]
def sSpace : OdinString := #[32]
def sUsers : OdinString := #[117, 115, 101, 114, 115]
def sMy : OdinString := #[109, 121]
def wUsersHex : OdinString := #[117, 115, 101, 114, 115, 32, 48, 120, 49, 48]
def wUsersOct : OdinString := #[117, 115, 101, 114, 115, 32, 48, 111, 49, 48]
def wUsersBin : OdinString := #[117, 115, 101, 114, 115, 32, 48, 98, 49, 48, 49, 48]
def wUsersDoz : OdinString := #[117, 115, 101, 114, 115, 32, 48, 122, 49, 48]
def wUsersPlus : OdinString := #[117, 115, 101, 114, 115, 32, 43, 52, 50]
def wUsersUnderscore : OdinString := #[117, 115, 101, 114, 115, 32, 49, 95, 48, 48, 48]
def wUsersUpperHex : OdinString := #[117, 115, 101, 114, 115, 32, 48, 88, 49, 48]
def wFlagHex : OdinString := #[49, 32, 48, 120, 49, 48]
def wFlagUnderscore : OdinString := #[48, 32, 49, 95, 48, 48, 48]
def wSpacedTable : OdinString := #[109, 121, 32, 116, 97, 98, 108, 101, 32, 52, 50]
def wTableExtra : OdinString := #[117, 115, 101, 114, 115, 32, 52, 50, 32, 101, 120, 116, 114, 97]
def wFlagExtra : OdinString := #[49, 32, 52, 50, 32, 101, 120, 116, 114, 97]
def wFlagBad : OdinString := #[49, 32, 98, 97, 100]
def wFlagTwo : OdinString := #[50, 32, 52, 50]
def wUsersTab : OdinString := #[117, 115, 101, 114, 115, 9, 52, 50]
def wUsersCr : OdinString := #[117, 115, 101, 114, 115, 13, 52, 50]
def wUsersNbsp : OdinString := #[117, 115, 101, 114, 115, 194, 160, 52, 50]
def wUsersU64Max : OdinString := #[117, 115, 101, 114, 115, 32, 49, 56, 52, 52, 54, 55, 52, 52, 48, 55, 51, 55, 48, 57, 53, 53, 49, 54, 49, 53]
def wUsersU64Over : OdinString := #[117, 115, 101, 114, 115, 32, 49, 56, 52, 52, 54, 55, 52, 52, 48, 55, 51, 55, 48, 57, 53, 53, 49, 54, 49, 54]
def wUsersNeg : OdinString := #[117, 115, 101, 114, 115, 32, 45, 49]

end TinyQueryVerified.Stage24PlanCacheSpec
