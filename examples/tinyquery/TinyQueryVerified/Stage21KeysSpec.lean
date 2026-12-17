import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21KeysCaptured

open LeadinTrusted
open TinyQueryVerified.Stage21KeysCaptured

namespace TinyQueryVerified.Stage21KeysSpec

/-- Dot byte `'.'` (ASCII 46), `'('` (40), `')'` (41), `','` (44). -/
def dotByte : U8 := (46 : U8)
def lparenStr : OdinString := #[(40 : U8)]
def rparenStr : OdinString := #[(41 : U8)]
def commaStr  : OdinString := #[(44 : U8)]

/-- Exact qualified column name specification (patched `keys.odin:255-259`):
    non-empty `pfx` and `col` with `name == pfx ++ "." ++ col`. -/
def qualMatchesSpec (name pfx col : OdinString) : Bool :=
  decide (0 < pfx.size ∧ 0 < col.size ∧ name = pfx ++ #[dotByte] ++ col)

/-- Propositional column-match specification (`keys.odin:261-263`). -/
def columnMatchesProp (name col table alias : OdinString) : Prop :=
  name = col ∨
    (0 < table.size ∧ 0 < col.size ∧ name = table ++ #[dotByte] ++ col) ∨
    (0 < alias.size ∧ 0 < col.size ∧ name = alias ++ #[dotByte] ++ col)

/-- Computable column-match specification (`keys.odin:261-263`). -/
def columnMatchesSpec (name col table alias : OdinString) : Bool :=
  (name == col) || qualMatchesSpec name table col || qualMatchesSpec name alias col

/-- Index of the first occurrence of byte `b` in `s` starting from `i`, or `none`. -/
def firstByteFrom (s : OdinString) (b : U8) (i : Nat) : Option Nat :=
  if h : i < s.size then
    if s[i]'h == b then some i
    else firstByteFrom s b (i + 1)
  else none
termination_by s.size - i

def firstDotIdx (s : OdinString) : Option Nat :=
  firstByteFrom s dotByte 0

/-- Propositional `column_belongs_to` specification (patched `keys.odin:265-268`):
    non-empty prefix before `'.'` AND non-empty column name after `'.'` (`i + 1 < name.size`). -/
def columnBelongsToProp (name table alias : OdinString) : Prop :=
  ∃ i, firstDotIdx name = some i ∧ 0 < i ∧ i + 1 < name.size ∧
    (name.extract 0 i = table ∨ name.extract 0 i = alias)

/-- Computable `column_belongs_to` specification. -/
def columnBelongsToSpec (name table alias : OdinString) : Bool :=
  match firstDotIdx name with
  | some i => decide (0 < i) && decide (i + 1 < name.size) && ((name.extract 0 i == table) || (name.extract 0 i == alias))
  | none => false

/-- Propositional `column_belongs_to_any` specification (patched `keys.odin:270-273`). -/
def columnBelongsToAnyProp (name : OdinString) (aliases : OdinSlice OdinString) : Prop :=
  ∃ i, firstDotIdx name = some i ∧ 0 < i ∧ i + 1 < name.size ∧ aliases.contains (name.extract 0 i) = true

/-- Computable `column_belongs_to_any` specification. -/
def columnBelongsToAnySpec (name : OdinString) (aliases : OdinSlice OdinString) : Bool :=
  match firstDotIdx name with
  | some i => decide (0 < i) && decide (i + 1 < name.size) && aliases.contains (name.extract 0 i)
  | none => false

/-- Pure RHS / scope satisfaction predicate for an equality `e` covering `col` under `scope`
    (patched `keys.odin:115-120`: rejects self-equality `e.r == e.l` and same-side RHS). -/
def eqCoversColSpec (e : Equality) (col : OdinString) (scope : Key_Scope) : Bool :=
  columnMatchesSpec e.l col scope.table scope.alias &&
  (e.const ||
    ((scope.mode == Cover_Mode.Join) && (e.r != #[]) && (e.r != e.l) &&
      !(columnBelongsToSpec e.r scope.table scope.alias) &&
      (columnBelongsToSpec e.r scope.other_table scope.other_alias ||
       columnBelongsToAnySpec e.r scope.other_aliases)))

def eqCoversColProp (e : Equality) (col : OdinString) (scope : Key_Scope) : Prop :=
  columnMatchesProp e.l col scope.table scope.alias ∧
  (e.const = true ∨
    (scope.mode = Cover_Mode.Join ∧ e.r ≠ #[] ∧ e.r ≠ e.l ∧
      ¬ columnBelongsToProp e.r scope.table scope.alias ∧
      (columnBelongsToProp e.r scope.other_table scope.other_alias ∨
       columnBelongsToAnyProp e.r scope.other_aliases)))

/-- Pure key-coverage check for a single `Key_Fact` (patched `keys.odin:109-123`:
    requires non-empty `k.cols`). -/
def keyCoveredSpec (k : Key_Fact) (eqs : OdinSlice Equality) (scope : Key_Scope) : Bool :=
  decide (0 < k.cols.size) && k.cols.all (fun col => eqs.any (fun e => eqCoversColSpec e col scope))

def keyCoveredProp (k : Key_Fact) (eqs : OdinSlice Equality) (scope : Key_Scope) : Prop :=
  0 < k.cols.size ∧
  ∀ j (hj : j < k.cols.size), ∃ (i : Nat) (hi : i < eqs.size), eqCoversColProp (eqs[i]'hi) (k.cols[j]'hj) scope

/-- Pure join of a string slice with separator `sep`. -/
def joinStrings (a : OdinSlice OdinString) (sep : OdinString) : OdinString :=
  if h : a.size = 0 then #[]
  else odinStringJoinLoop a sep 1 (a[0]'(by omega))

/-- Formatted key label `table(c1,c2,...)` returned by `covers_key`. -/
def formatKeyLabel (table : OdinString) (cols : OdinSlice OdinString) : OdinString :=
  table ++ lparenStr ++ joinStrings cols commaStr ++ rparenStr

/-- Computable first-covered-key specification (`keys.odin:107-125`). -/
def coversKeyFrom (keys : OdinSlice Key_Fact) (eqs : OdinSlice Equality)
    (scope : Key_Scope) (idx : Nat) : OdinString × OdinBool :=
  if h : idx < keys.size then
    if keyCoveredSpec (keys[idx]'h) eqs scope then
      (formatKeyLabel scope.table (keys[idx]'h).cols, true)
    else
      coversKeyFrom keys eqs scope (idx + 1)
  else (#[], false)
termination_by keys.size - idx

def coversKeySpec (keys : OdinSlice Key_Fact) (eqs : OdinSlice Equality)
    (scope : Key_Scope) : OdinString × OdinBool :=
  coversKeyFrom keys eqs scope 0

/-- Exact `column_ref` specification (`keys.odin:245`). -/
def columnRefSpec : Option Expr → OdinString
  | none => #[]
  | some e => if e.kind == Expr_Kind.COLUMN then e.name else #[]

/-- Exact `is_const` kind predicate (`keys.odin:247-253`). -/
def isConstKind : Expr_Kind → Bool
  | .CONST_INT | .CONST_STR | .CONST_FLOAT | .CONST_BOOL | .CONST_PARAM | .NULL => true
  | _ => false

/-- Exact `is_const` specification on `Option Expr`. -/
def isConstSpec : Option Expr → Bool
  | none => false
  | some e => isConstKind e.kind

end TinyQueryVerified.Stage21KeysSpec
