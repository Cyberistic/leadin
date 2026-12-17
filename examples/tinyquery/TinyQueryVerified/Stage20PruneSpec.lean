import LeadinTrusted.Semantics
import TinyQueryVerified.Stage20PruneCaptured

namespace TinyQueryVerified.Stage20PruneSpec

open LeadinTrusted

/-- Exact suffix-match specification for `core:strings.has_suffix`. -/
def hasSuffixSpec (s suffix : OdinString) : Bool :=
  if s.size ≥ suffix.size then
    s.extract (s.size - suffix.size) s.size == suffix
  else false

/-- Index of the last occurrence of byte `c` in `s`, if any. -/
def lastByteIndexAux (s : OdinString) (c : U8) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    if h : n < s.size then
      if s[n]'h == c then some n
      else lastByteIndexAux s c n
    else lastByteIndexAux s c n

def lastByteIndex (s : OdinString) (c : U8) : Option Nat :=
  lastByteIndexAux s c s.size

/-- True iff byte `c` does not appear anywhere in `s`. -/
def hasNoByte (s : OdinString) (c : U8) : Prop :=
  ∀ i (hi : i < s.size), s[i]'hi ≠ c

/-- Exact specification of `shape.last_segment`: substring after the last `'.'` (46), or `s`. -/
def lastSegmentSpec (s : OdinString) : OdinString :=
  match lastByteIndex s (46 : U8) with
  | some i => s.extract (i + 1) s.size
  | none => s

/-- Exact specification of `prune.name_matches`: equality of last dot-separated segments. -/
def nameMatchesSpec (a b : OdinString) : Bool :=
  lastSegmentSpec a == lastSegmentSpec b

/-- Every byte of `s` is 7-bit ASCII (`< 128`). -/
def isAsciiBytes (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), s[i]'hi < (128 : U8)

/-- ASCII uppercase mapping matching `strings.to_upper` on ASCII inputs. -/
def asciiUpperSpec (s : OdinString) : OdinString :=
  (s.toList.map odinAsciiToUpper).toArray

/-- Exact specification of `prune.order_key`: trim whitespace, strip one trailing
    case-insensitive `" NULLS FIRST"` or `" NULLS LAST"` (re-trimming), then strip
    one trailing case-insensitive `" DESC"` or `" ASC"` (re-trimming). -/
def orderKeySpec (s : OdinString) : OdinString :=
  let out0 := odinStringTrimSpace s
  let u0 := asciiUpperSpec out0
  let (out1, u1) :=
    if hasSuffixSpec u0 #[(32 : U8), 78, 85, 76, 76, 83, 32, 70, 73, 82, 83, 84] then
      let out' := odinStringTrimSpace (out0.extract 0 (out0.size - 12))
      (out', asciiUpperSpec out')
    else if hasSuffixSpec u0 #[(32 : U8), 78, 85, 76, 76, 83, 32, 76, 65, 83, 84] then
      let out' := odinStringTrimSpace (out0.extract 0 (out0.size - 11))
      (out', asciiUpperSpec out')
    else
      (out0, u0)
  if hasSuffixSpec u1 #[(32 : U8), 68, 69, 83, 67] then
    odinStringTrimSpace (out1.extract 0 (out1.size - 5))
  else if hasSuffixSpec u1 #[(32 : U8), 65, 83, 67] then
    odinStringTrimSpace (out1.extract 0 (out1.size - 4))
  else
    out1

/-- Exact specification of `prune.is_star`: `"*"` or ends with `".*"`. -/
def isStarSpec (c : OdinString) : Bool :=
  (c == #[(42 : U8)]) || hasSuffixSpec c #[(46 : U8), 42]

end TinyQueryVerified.Stage20PruneSpec
