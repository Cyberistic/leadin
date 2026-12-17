import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24TqBuilderCaptured

open LeadinTrusted
open TinyQueryVerified.Stage24TqBuilderCaptured

namespace TinyQueryVerified.Stage24TqBuilderSpec

def sAs : OdinString := #[32, 65, 83, 32] -- " AS "
def sDot : OdinString := #[46] -- "."
def sDesc : OdinString := #[32, 68, 69, 83, 67] -- " DESC"
def sTqPrefix : OdinString := #[116, 113, 58, 32] -- "tq: "
def sHasNoCol : OdinString :=
  #[32, 104, 97, 115, 32, 110, 111, 32, 99, 111, 108, 117, 109, 110, 32] -- " has no column "

/-- Reference specification of `tq.odin:ref_alias`. -/
def refAliasSpec (r : Ref) : OdinString :=
  if r.alias != #[] then r.alias else r.table.name

/-- Reference specification of `tq.odin:ref_name`. -/
def refNameSpec (r : Ref) : OdinString :=
  if r.alias == #[] then r.table.name else r.table.name ++ sAs ++ r.alias

/-- Reference specification of `tq.odin:qualified`. -/
def qualifiedSpec (c : Column_Ref) : OdinString :=
  refAliasSpec c.ref ++ sDot ++ c.name

/-- Reference specification of `tq.odin:order`. -/
def orderSpec (c : Column_Ref) (descending : Bool) : OdinString :=
  if descending then qualifiedSpec c ++ sDesc else qualifiedSpec c

/-- Reference specification of `tq.odin:has_column` (exact byte-wise match). -/
def hasColumnAux (cols : OdinSlice Column) (name : OdinString) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if h : i < cols.size then
      if (cols[i]'h).name == name then true
      else hasColumnAux cols name (i + 1) rem
    else false

def hasColumnSpec (t : Table) (name : OdinString) : Bool :=
  hasColumnAux t.columns name 0 t.columns.size

/-- First invalid `Column_Ref` encountered in `cols`, if any. -/
def firstInvalidColAux (cols : OdinSlice Column_Ref) (i : Nat) : Nat → Option Column_Ref
  | 0 => none
  | rem + 1 =>
    if h : i < cols.size then
      let c := cols[i]'h
      if !hasColumnSpec c.ref.table c.name then some c
      else firstInvalidColAux cols (i + 1) rem
    else none

def firstInvalidCol (cols : OdinSlice Column_Ref) : Option Column_Ref :=
  firstInvalidColAux cols 0 cols.size

/-- Reference specification of `tq.odin:validate`. -/
def validateSpec (cols : OdinSlice Column_Ref) : OdinString :=
  match firstInvalidCol cols with
  | none => #[]
  | some c => sTqPrefix ++ c.ref.table.name ++ sHasNoCol ++ c.name

/-- Concrete witness strings for real bugs in unmodified `tq.odin`. -/
def wUsers : OdinString := #[117, 115, 101, 114, 115] -- "users"
def wId : OdinString := #[105, 100] -- "id"
def wAge : OdinString := #[97, 103, 101] -- "age"
def wAgeUpper : OdinString := #[65, 71, 69] -- "AGE"
def wU : OdinString := #[117] -- "u"
def wSpaces3 : OdinString := #[32, 32, 32] -- "   "
def wA : OdinString := #[97] -- "a"
def wB : OdinString := #[98] -- "b"
def wC : OdinString := #[99] -- "c"
def wAAsB : OdinString := #[97, 32, 65, 83, 32, 98] -- "a AS b"
def wADotB : OdinString := #[97, 46, 98] -- "a.b"
def wBDotC : OdinString := #[98, 46, 99] -- "b.c"
def wADotBDotC : OdinString := #[97, 46, 98, 46, 99] -- "a.b.c"
def wAgeDesc : OdinString := #[97, 103, 101, 32, 68, 69, 83, 67] -- "age DESC"
def wUAgeDesc : OdinString := #[117, 46, 97, 103, 101, 32, 68, 69, 83, 67] -- "u.age DESC"
def wDotId : OdinString := #[46, 105, 100] -- ".id"
def wDotDesc : OdinString := #[46, 32, 68, 69, 83, 67] -- ". DESC"
def wUsersAsSpaces : OdinString := #[117, 115, 101, 114, 115, 32, 65, 83, 32, 32, 32, 32] -- "users AS    "
def wSpacesDotAge : OdinString := #[32, 32, 32, 46, 97, 103, 101] -- "   .age"
def wSqliAlias : OdinString := #[117, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 120, 45, 45] -- "u; DROP TABLE x--"
def wSqliQualId : OdinString :=
  #[117, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 120, 45, 45, 46, 105, 100] -- "u; DROP TABLE x--.id"
def wErrUsersNoAgeUpper : OdinString :=
  sTqPrefix ++ wUsers ++ sHasNoCol ++ wAgeUpper

def usersTable : Table :=
  { name := wUsers
    columns := #[
      { name := wId, typ := .INT, nullable := false, primary := true },
      { name := wAge, typ := .INT, nullable := false, primary := false }
    ] }

def emptyNameTable : Table :=
  { name := #[]
    columns := #[{ name := #[], typ := .STR, nullable := false, primary := false }] }

def emptyTableNameWithId : Table :=
  { name := #[]
    columns := #[{ name := wId, typ := .INT, nullable := false, primary := true }] }

def dupColsTable : Table :=
  { name := wUsers
    columns := #[
      { name := wId, typ := .INT, nullable := false, primary := true },
      { name := wId, typ := .STR, nullable := true, primary := false }
    ] }

end TinyQueryVerified.Stage24TqBuilderSpec
