import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21MigrateCaptured

open LeadinTrusted
open TinyQueryVerified.Stage21MigrateCaptured

namespace TinyQueryVerified.Stage21MigrateSpec

/-- ASCII-only string predicate (required for `strings.equal_fold` UB-freedom). -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Pure ASCII case-insensitive string equality matching `odinStringEqualFold` on ASCII inputs. -/
def asciiEqualFold (u v : OdinString) : Bool :=
  u.size == v.size && odinAsciiEqualFoldAux u v 0 u.size

/-- Reference specification of `migrate.odin:safe_widening`. -/
def expectedSafeWidening (from_ to : Type_) : Bool :=
  if from_ == to then true
  else if to == Type_.TEXT then true
  else match from_ with
    | .BOOL    => to == .INT || to == .BIGINT || to == .FLOAT || to == .DECIMAL
    | .INT     => to == .BIGINT || to == .FLOAT || to == .DECIMAL
    | .BIGINT  => to == .FLOAT || to == .DECIMAL
    | .DECIMAL => to == .FLOAT
    | .DATE    => to == .TIMESTAMP
    | _        => false

/-- First index `≥ i` in `xs` satisfying `p`, or `-1` if none exists. -/
def firstMatchIdxAux {α : Type} (p : α → Bool) (xs : Array α) (i : Nat) : I64 :=
  if h : i < xs.size then
    if p (xs[i]'h) then Int64.ofInt (i : Int)
    else firstMatchIdxAux p xs (i + 1)
  else (-1 : I64)
termination_by xs.size - i

def firstMatchIdx {α : Type} (p : α → Bool) (xs : Array α) : I64 :=
  firstMatchIdxAux p xs 0

/-- Reference specification of `schema.odin:key_eq` on ASCII `on_delete`/`on_update`/`cols`:
    case-insensitive and symmetric even when keys contain duplicate column names. -/
def expectedKeyEq (a b : Key) : Bool :=
  a.kind == b.kind &&
  a.ref == b.ref &&
  asciiEqualFold a.on_delete b.on_delete &&
  asciiEqualFold a.on_update b.on_update &&
  a.cols.size == b.cols.size &&
  a.cols.toList.all (fun c => b.cols.toList.any (fun d => asciiEqualFold c d)) &&
  b.cols.toList.all (fun c => a.cols.toList.any (fun d => asciiEqualFold c d))

/-- Elementwise ASCII case-insensitive equality on two column name lists. -/
def colsEqualFoldList : List OdinString → List OdinString → Bool
  | [], [] => true
  | x :: xs, y :: ys => asciiEqualFold x y && colsEqualFoldList xs ys
  | _, _ => false

/-- Reference specification of `schema.odin:index_eq` on ASCII names and column lists. -/
def expectedIndexEq (a b : Index) : Bool :=
  a.unique == b.unique &&
  a.where_sql == b.where_sql &&
  a.cols.size == b.cols.size &&
  (a.name == (#[] : OdinString) || b.name == (#[] : OdinString) || asciiEqualFold a.name b.name) &&
  colsEqualFoldList a.cols.toList b.cols.toList

/-- Reference specification of `migrate.odin:find_col`. -/
def expectedFindCol (cols : OdinSlice Column) (name : OdinString) : I64 :=
  firstMatchIdx (fun c => asciiEqualFold c.name name) cols

/-- Reference specification of `migrate.odin:find_key`. -/
def expectedFindKey (keys : OdinSlice Key) (target : Key) : I64 :=
  firstMatchIdx (fun k => expectedKeyEq k target) keys

/-- Reference specification of `migrate.odin:find_index`. -/
def expectedFindIndex (indexes : OdinSlice Index) (target : Index) : I64 :=
  firstMatchIdx (fun idx => expectedIndexEq idx target) indexes

/-- ASCII precondition for a `Key` (`on_delete`, `on_update`, and all column names in `cols`). -/
def keyAscii (k : Key) : Prop :=
  isAsciiStr k.on_delete ∧ isAsciiStr k.on_update ∧
  ∀ j (hj : j < k.cols.size), isAsciiStr (k.cols[j]'hj)

/-- ASCII precondition for an `Index` (`name` and all column names in `cols`). -/
def indexAscii (idx : Index) : Prop :=
  isAsciiStr idx.name ∧ ∀ j (hj : j < idx.cols.size), isAsciiStr (idx.cols[j]'hj)

-- Concrete ASCII witnesses for real bugs / edge cases in `migrate.odin` & `schema.odin`.
def strId    : OdinString := #[105, 100]                    -- "id"
def strID    : OdinString := #[73, 68]                      -- "ID"
def strName  : OdinString := #[110, 97, 109, 101]           -- "name"
def strIdxA  : OdinString := #[105, 100, 120, 95, 97]       -- "idx_a"
def strIdxC  : OdinString := #[105, 100, 120, 95, 99]       -- "idx_c"

/-- `key_eq` non-symmetry counterexample: `["id", "id"]` vs `["id", "name"]`. -/
def keyDupA : Key := { kind := .UNIQUE, cols := #[strId, strId] }
def keyDupB : Key := { kind := .UNIQUE, cols := #[strId, strName] }

/-- `key_eq` case-sensitivity mismatch witness: `"id"` vs `"ID"`. -/
def keyLower : Key := { kind := .PRIMARY, cols := #[strId] }
def keyUpper : Key := { kind := .PRIMARY, cols := #[strID] }

/-- `index_eq` non-transitivity counterexample: `"idx_a"` ~ `""` ~ `"idx_c"`, `"idx_a"` ≁ `"idx_c"`. -/
def idxNamedA  : Index := { name := strIdxA, cols := #[strId] }
def idxUnnamed : Index := { name := #[],     cols := #[strId] }
def idxNamedC  : Index := { name := strIdxC, cols := #[strId] }

end TinyQueryVerified.Stage21MigrateSpec
