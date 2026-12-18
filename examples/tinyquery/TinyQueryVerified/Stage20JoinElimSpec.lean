import LeadinTrusted.Semantics
import TinyQueryVerified.Stage20JoinElimCaptured

namespace TinyQueryVerified.Stage20JoinElimSpec

open LeadinTrusted

/-- Exact prefix-match specification for `core:strings.has_prefix`. -/
def hasPrefixSpec (s pfx : OdinString) : Bool :=
  if s.size ≥ pfx.size then
    s.extract 0 pfx.size == pfx
  else false

/-- Index of the first occurrence of byte `c` in `s` starting from `i`. -/
def firstByteIndexAux (s : OdinString) (c : U8) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h == c then some i
      else firstByteIndexAux s c (i + 1) rem
    else none

def firstByteIndex (s : OdinString) (c : U8) : Option Nat :=
  firstByteIndexAux s c 0 s.size

/-- Index of the first occurrence of substring `sub` in `s`. -/
def firstSubIndexAux (s sub : OdinString) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if i + sub.size ≤ s.size then
      if odinStringMatchAt s sub i sub.size then some i
      else firstSubIndexAux s sub (i + 1) rem
    else none

def firstSubIndex (s sub : OdinString) : Option Nat :=
  if sub.size == 0 then some 0
  else if sub.size > s.size then none
  else firstSubIndexAux s sub 0 (s.size - sub.size + 1)

/-- `" AS "` delimiter bytes `[32, 65, 83, 32]`. -/
def asSep : OdinString := #[(32 : U8), 65, 83, 32]

/-- Exact specification of `types.split_alias`. -/
def splitAliasSpec (name : OdinString) : OdinString × OdinString :=
  match firstSubIndex name asSep with
  | some idx => (name.extract 0 idx, name.extract (idx + 4) name.size)
  | none => (name, #[])

/-- Exact specification of `types.table_name`. -/
def tableNameSpec (name : OdinString) : OdinString :=
  (splitAliasSpec name).1

/-- Exact specification of `types.table_alias`. -/
def tableAliasSpec (name : OdinString) : OdinString :=
  let (body, alias) := splitAliasSpec name
  if alias == #[] then body
  else
    match firstByteIndex alias (40 : U8) with
    | some i => odinStringTrimSpace (alias.extract 0 i)
    | none => alias

/-- Exact specification of `join_elim.scan_parts` (now delegates to `table_name` and `table_alias`). -/
def scanPartsSpec (name : OdinString) : OdinString × OdinString :=
  (tableNameSpec name, tableAliasSpec name)

/-- Exact specification of `join_elim.has_alias_prefix` (guards empty alias and trailing dot). -/
def hasAliasPrefixSpec (name alias : OdinString) : Bool :=
  if h : 0 < alias.size ∧ alias.size + 1 < name.size then
    (name[alias.size]'(by omega) == (46 : U8)) && hasPrefixSpec name alias
  else false

/-- Pure ASCII string predicate (`< 128` for every byte), matching `strings.equal_fold` domain. -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- ASCII uppercase-to-lowercase byte fold (total on all bytes `0..255`). -/
def asciiLowerByte (b : U8) : U8 :=
  if (b >= (65 : U8)) && (b <= (90 : U8)) then b + (32 : U8) else b

/-- Bounded ASCII case-insensitive slice match of `text[i .. i + alias.size]` against `alias`. -/
def asciiEqSliceAtAux (text alias : OdinString) (i j : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h1 : i + j < text.size then
      if h2 : j < alias.size then
        if asciiLowerByte (text[i + j]'h1) != asciiLowerByte (alias[j]'h2) then false
        else asciiEqSliceAtAux text alias i (j + 1) rem
      else false
    else false

def asciiEqSliceAt (text alias : OdinString) (i : Nat) : Bool :=
  asciiEqSliceAtAux text alias i 0 alias.size

/-- Identifier-or-dot boundary character class checked by `join_elim.has_alias_ref`:
`[a-zA-Z0-9_.]`. -/
def isAliasBoundaryIdent (b : U8) : Bool :=
  ((b >= (97 : U8)) && (b <= (122 : U8))) ||
  ((b >= (65 : U8)) && (b <= (90 : U8))) ||
  ((b >= (48 : U8)) && (b <= (57 : U8))) ||
  (b == (95 : U8)) ||
  (b == (46 : U8))

/-- Does `text` contain an isolated ASCII case-insensitive `alias.<col>` occurrence at byte offset `i`? -/
def hasAliasRefAt (text alias : OdinString) (i : Nat) : Bool :=
  if h : i + alias.size + 1 < text.size then
    if (text[i + alias.size]'(by omega) == (46 : U8)) && asciiEqSliceAt text alias i then
      if h0 : i = 0 then true
      else !isAliasBoundaryIdent (text[i - 1]'(by omega))
    else false
  else false

/-- Bounded scan from position `i` for `rem` steps checking `hasAliasRefAt`. -/
def hasAliasRefFrom (text alias : OdinString) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if hasAliasRefAt text alias i then true
    else hasAliasRefFrom text alias (i + 1) rem

/-- Exact specification of `join_elim.has_alias_ref`. -/
def hasAliasRefSpec (text alias : OdinString) : Bool :=
  if alias.size == 0 || text.size ≤ alias.size + 1 then false
  else hasAliasRefFrom text alias 0 (text.size - alias.size - 1)

/-- Propositional counterpart of `hasAliasRefSpec`. -/
def hasAliasRefProp (text alias : OdinString) : Prop :=
  0 < alias.size ∧ ∃ i, hasAliasRefAt text alias i = true

/-- Exact count of columns in `cols` referencing `alias`. -/
def countColsNat (cols : OdinSlice OdinString) (alias : OdinString) : Nat :=
  (cols.toList.filter (fun c => hasAliasRefSpec c alias)).length

/-- Exact specification of `join_elim.name_prefix`. -/
def namePrefixSpec (name : OdinString) : OdinString :=
  match firstSubIndex name #[(46 : U8)] with
  | some i => name.extract 0 i
  | none => #[]

/-- True iff byte `c` does not appear anywhere in `s`. -/
def hasNoByte (s : OdinString) (c : U8) : Prop :=
  ∀ i (hi : i < s.size), s[i]'hi ≠ c

end TinyQueryVerified.Stage20JoinElimSpec
