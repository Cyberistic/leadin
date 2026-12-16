import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21CapabilityCaptured

open LeadinTrusted
open TinyQueryVerified.Stage21CapabilityCaptured

namespace TinyQueryVerified.Stage21CapabilitySpec

/-- ASCII bytes of `"NULLS FIRST"`. -/
def nullsFirstBytes : OdinString :=
  #[78, 85, 76, 76, 83, 32, 70, 73, 82, 83, 84]

/-- ASCII bytes of `"NULLS LAST"`. -/
def nullsLastBytes : OdinString :=
  #[78, 85, 76, 76, 83, 32, 76, 65, 83, 84]

/-- Pure ASCII predicate: every byte is `< 128`. -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Pure ASCII uppercasing map. -/
def upperAscii (s : OdinString) : OdinString :=
  s.map odinAsciiToUpper

/-- Substring match at byte offset `pos`. -/
def hasSubAt (s sub : OdinString) (pos : Nat) : Prop :=
  ∃ hlen : pos + sub.size ≤ s.size,
    ∀ k (hk : k < sub.size), s[pos + k]'(by omega) = sub[k]'hk

/-- Existential substring containment specification. -/
def containsSubProp (s sub : OdinString) : Prop :=
  ∃ pos, hasSubAt s sub pos

/-- Single-column `NULLS FIRST` / `NULLS LAST` specification on ASCII uppercased text. -/
def colHasNullsOrderProp (c : OdinString) : Prop :=
  containsSubProp (upperAscii c) nullsFirstBytes ∨
  containsSubProp (upperAscii c) nullsLastBytes

/-- Existential specification of `capability.odin:has_nulls_order`. -/
def hasNullsOrderProp (cols : OdinSlice OdinString) : Prop :=
  ∃ (j : Nat) (hj : j < cols.size), colHasNullsOrderProp (cols[j]'hj)

/-- Computable single-column substring detector on ASCII uppercased bytes. -/
def containsSubBoolAux (s sub : OdinString) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if i + sub.size ≤ s.size then
      if odinStringMatchAt s sub i sub.size then true
      else containsSubBoolAux s sub (i + 1) rem
    else false

def containsSubBool (s sub : OdinString) : Bool :=
  if sub.size == 0 then true
  else if sub.size > s.size then false
  else containsSubBoolAux s sub 0 (s.size - sub.size + 1)

def colHasNullsOrderSpec (c : OdinString) : Bool :=
  let u := upperAscii c
  containsSubBool u nullsFirstBytes || containsSubBool u nullsLastBytes

def hasNullsOrderSpec (cols : OdinSlice OdinString) : Bool :=
  cols.any colHasNullsOrderSpec

end TinyQueryVerified.Stage21CapabilitySpec
