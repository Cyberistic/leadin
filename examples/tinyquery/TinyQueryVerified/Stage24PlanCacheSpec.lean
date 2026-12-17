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

/-- Pure `parse_u64` (base 0 / maybe-prefixed) value & validity specification. -/
def parseU64MaybePrefixedSpec (s : OdinString) : U64 × Bool :=
  if s.size == 0 then ((0 : U64), false)
  else
    let idx0 : Nat :=
      if h : 1 < s.size then
        if s[0]' (by omega) == (43 : U8) then 1 else 0
      else 0
    let (base, idx1) : Nat × Nat :=
      if h : idx0 + 2 < s.size then
        if s[idx0]'(by omega) == (48 : U8) then
          let p := s[idx0 + 1]'(by omega)
          if p == (98 : U8) then (2, idx0 + 2)
          else if p == (111 : U8) then (8, idx0 + 2)
          else if p == (100 : U8) then (10, idx0 + 2)
          else if p == (122 : U8) then (12, idx0 + 2)
          else if p == (120 : U8) then (16, idx0 + 2)
          else (10, idx0)
        else (10, idx0)
      else (10, idx0)
    odinParseU64Loop s base idx1 0 0 (s.size - idx1)

/-- Reference specification of `plan_cache.odin:parse_table_hash`. -/
def parseTableHashSpec (rest : OdinString) : OdinString × U64 × Bool :=
  let (table, _, s1) := odinStringFieldsIterator rest
  let (hv, _, s2) := odinStringFieldsIterator s1
  let (_, extra, _) := odinStringFieldsIterator s2
  let (v, vok) := parseU64MaybePrefixedSpec hv
  (table, v, (table != (#[] : OdinString)) && vok && (!extra))

/-- Reference specification of `plan_cache.odin:parse_flag_hash`. -/
def parseFlagHashSpec (rest : OdinString) : Bool × U64 × Bool :=
  let (f, _, s1) := odinStringFieldsIterator rest
  let (hv, _, s2) := odinStringFieldsIterator s1
  let (_, extra, _) := odinStringFieldsIterator s2
  let (v, vok) := parseU64MaybePrefixedSpec hv
  let s0 : OdinString := #[(48 : U8)]
  let s1b : OdinString := #[(49 : U8)]
  (f == s1b, v, (f == s0 || f == s1b) && vok && (!extra))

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
