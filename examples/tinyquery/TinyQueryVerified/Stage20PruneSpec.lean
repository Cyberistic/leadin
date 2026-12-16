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

/-- Exact specification of `prune.order_key`: strip one trailing `" DESC"` or `" ASC"`. -/
def orderKeySpec (s : OdinString) : OdinString :=
  if hasSuffixSpec s #[(32 : U8), 68, 69, 83, 67] then
    s.extract 0 (s.size - 5)
  else if hasSuffixSpec s #[(32 : U8), 65, 83, 67] then
    s.extract 0 (s.size - 4)
  else
    s

/-- Exact specification of `prune.is_star`: `"*"` or ends with `".*"`. -/
def isStarSpec (c : OdinString) : Bool :=
  (c == #[(42 : U8)]) || hasSuffixSpec c #[(46 : U8), 42]

end TinyQueryVerified.Stage20PruneSpec
