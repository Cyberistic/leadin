import LeadinTrusted.Semantics
import TinyQueryVerified.Stage23MigrateSqlCaptured

open LeadinTrusted
open TinyQueryVerified.Stage23MigrateSqlCaptured

namespace TinyQueryVerified.Stage23MigrateSqlSpec

/-- ASCII-only byte-string predicate (`< 128`). -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Pure ASCII case-insensitive string equality matching `odinStringEqualFold` on ASCII inputs. -/
def asciiEqualFold (u v : OdinString) : Bool :=
  u.size == v.size && odinAsciiEqualFoldAux u v 0 u.size

/-- Canonical separator and tag byte strings used by `migrate_sql.odin` and `ddl.odin`. -/
def sUnderscore : OdinString := #[95]                 -- "_"
def sPk         : OdinString := #[112, 107]           -- "pk"
def sUq         : OdinString := #[117, 113]           -- "uq"
def sFk         : OdinString := #[102, 107]           -- "fk"
def sIdxPrefix  : OdinString := #[105, 100, 120, 95]  -- "idx_"

/-- Pure `Key_Kind` tag used by `migrate_sql.odin:constraint_name`. -/
def keyKindTag : Key_Kind → OdinString
  | .PRIMARY => sPk
  | .FOREIGN => sFk
  | .UNIQUE  => sUq

/-- Pure list-based byte join matching `odinStringJoin`. -/
def joinList (sep : OdinString) : List OdinString → OdinString
  | [] => #[]
  | [x] => x
  | x :: xs => x ++ sep ++ joinList sep xs

/-- Pure array-based byte join matching `odinStringJoin`. -/
def joinBytes (a : OdinSlice OdinString) (sep : OdinString) : OdinString :=
  joinList sep a.toList

/-- Pure concatenation of a slice of byte strings matching `tcat` / `odinStringConcatenate`. -/
def concatBytes (parts : OdinSlice OdinString) : OdinString :=
  joinBytes parts #[]

/-- Reference specification of `migrate_sql.odin:constraint_name`. -/
def expectedConstraintName (table : OdinString) (k : Key) : OdinString :=
  if k.name != #[] then k.name
  else table ++ sUnderscore ++ keyKindTag k.kind ++ sUnderscore ++ joinBytes k.cols sUnderscore

/-- Reference specification of `ddl.odin:index_name`. -/
def expectedIndexName (table : OdinString) (idx : Index) : OdinString :=
  if idx.name != #[] then idx.name
  else sIdxPrefix ++ table ++ sUnderscore ++ joinBytes idx.cols sUnderscore

/-- Pure per-op rebuild necessity predicate for SQLite (`migrate_sql.odin:29-36`). -/
def opForcesSqliteRebuild (op : Migration_Op) : Bool :=
  match op.kind with
  | .ALTER_TYPE | .SET_NOT_NULL | .DROP_NOT_NULL | .SET_DEFAULT | .ADD_KEY | .DROP_KEY => true
  | .ADD_COLUMN => op.col.auto_increment || (!op.col.nullable && (odinStringTrimSpace op.col.default == #[]))
  | .CREATE_TABLE | .DROP_TABLE | .DROP_COLUMN | .ADD_INDEX | .DROP_INDEX => false

/-- Reference specification of `migrate_sql.odin:sqlite_needs_rebuild` on ASCII table names. -/
def expectedSqliteNeedsRebuild (ops : OdinSlice Migration_Op) (table : OdinString) : Bool :=
  ops.toList.any (fun op => asciiEqualFold op.table table && opForcesSqliteRebuild op)

/-- ASCII precondition on all op table names in `ops`. -/
def opsTablesAscii (ops : OdinSlice Migration_Op) : Prop :=
  ∀ j (hj : j < ops.size), isAsciiStr (ops[j]'hj).table

-- Concrete ASCII witnesses for real bugs and edge cases in `migrate_sql.odin` and `ddl.odin`.
def strT          : OdinString := #[116]                                                        -- "t"
def strA          : OdinString := #[97]                                                         -- "a"
def strC          : OdinString := #[99]                                                         -- "c"
def strAB         : OdinString := #[97, 95, 98]                                                 -- "a_b"
def strBC         : OdinString := #[98, 95, 99]                                                 -- "b_c"
def strId         : OdinString := #[105, 100]                                                   -- "id"
def strUq         : OdinString := #[117, 113]                                                   -- "uq"
def strUser       : OdinString := #[117, 115, 101, 114]                                         -- "user"
def strUserPk     : OdinString := #[117, 115, 101, 114, 95, 112, 107]                           -- "user_pk"
def strUsers      : OdinString := #[117, 115, 101, 114, 115]                                    -- "users"
def strUsersCap   : OdinString := #[85, 115, 101, 114, 115]                                     -- "Users"
def strEmail      : OdinString := #[101, 109, 97, 105, 108]                                     -- "email"
def strEmailCap   : OdinString := #[69, 109, 97, 105, 108]                                      -- "Email"
def strOrders     : OdinString := #[111, 114, 100, 101, 114, 115]                               -- "orders"
def strOrgId      : OdinString := #[111, 114, 103, 95, 105, 100]                                -- "org_id"
def strOrgs       : OdinString := #[111, 114, 103, 115]                                         -- "orgs"
def strTenants    : OdinString := #[116, 101, 110, 97, 110, 116, 115]                           -- "tenants"
def strSpace      : OdinString := #[32]                                                         -- " "
def strSpaces3    : OdinString := #[32, 32, 32]                                                 -- "   "

def strTUqABC     : OdinString := #[116, 95, 117, 113, 95, 97, 95, 98, 95, 99]                  -- "t_uq_a_b_c"
def strUserPkUqId : OdinString := #[117, 115, 101, 114, 95, 112, 107, 95, 117, 113, 95, 105, 100] -- "user_pk_uq_id"
def strOrdersFk   : OdinString := #[111, 114, 100, 101, 114, 115, 95, 102, 107, 95, 111, 114, 103, 95, 105, 100] -- "orders_fk_org_id"
def strUsersPkEnd : OdinString := #[117, 115, 101, 114, 115, 95, 112, 107, 95]                  -- "users_pk_"
def strIdxABC     : OdinString := #[105, 100, 120, 95, 97, 95, 98, 95, 99]                      -- "idx_a_b_c"
def strIdxUsersEnd : OdinString := #[105, 100, 120, 95, 117, 115, 101, 114, 115, 95]            -- "idx_users_"

-- Key / Index bug witnesses.
def keyColSplit1  : Key := { kind := .UNIQUE, cols := #[strAB, strC] }
def keyColSplit2  : Key := { kind := .UNIQUE, cols := #[strA, strBC] }
def keyCrossA     : Key := { kind := .UNIQUE, cols := #[strId] }
def keyCrossB     : Key := { kind := .PRIMARY, cols := #[strUq, strId] }
def keyFkOrgs     : Key := { kind := .FOREIGN, cols := #[strOrgId], ref := strOrgs }
def keyFkTenants  : Key := { kind := .FOREIGN, cols := #[strOrgId], ref := strTenants }
def keyEmailLo    : Key := { kind := .UNIQUE, cols := #[strEmail] }
def keyEmailHi    : Key := { kind := .UNIQUE, cols := #[strEmailCap] }
def keyEmptyCols  : Key := { kind := .PRIMARY, cols := #[] }
def keyBlankName  : Key := { name := strSpace, kind := .PRIMARY, cols := #[strId] }

def idxSplit1     : Index := { cols := #[strC] }
def idxSplit2     : Index := { cols := #[strBC] }
def idxEmptyCols  : Index := { cols := #[] }

-- Migration_Op bug witnesses for `sqlite_needs_rebuild`.
def opAddNotNullBlankDefault : Migration_Op :=
  { kind := .ADD_COLUMN, table := strUsers, col := { name := strC, typ := .INT, nullable := false, default := strSpaces3 } }
def opAddAutoIncCol : Migration_Op :=
  { kind := .ADD_COLUMN, table := strUsers, col := { name := strId, typ := .INT, nullable := true, auto_increment := true } }
def opDropPkCol : Migration_Op :=
  { kind := .DROP_COLUMN, table := strUsers, col := { name := strId, typ := .INT, nullable := false } }
def opAlterCapTable : Migration_Op :=
  { kind := .ALTER_TYPE, table := strUsersCap, col := { name := strC, typ := .TEXT } }
def opDropTableUsers : Migration_Op :=
  { kind := .DROP_TABLE, table := strUsers }
def opCreateTableUsers : Migration_Op :=
  { kind := .CREATE_TABLE, table := strUsers }
def opAlterUsers : Migration_Op :=
  { kind := .ALTER_TYPE, table := strUsers, col := { name := strC, typ := .TEXT } }

end TinyQueryVerified.Stage23MigrateSqlSpec
