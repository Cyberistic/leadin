import LeadinTrusted.Semantics
import TinyQueryVerified.Stage30MissFuseCaptured

open LeadinTrusted
open TinyQueryVerified.Stage30MissFuseCaptured

namespace TinyQueryVerified.Stage30MissFuseSpec

/-- Pure ASCII byte predicate (`< 128`). -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ (j : Nat) (hj : j < s.size), s[j]'hj < (128 : U8)

/-! ## Part 1: `dialect.quote_ident` exact specification -/

def isIdentStartByte (c : U8) : Bool :=
  (c >= (97 : U8) && c <= (122 : U8)) ||
  (c >= (65 : U8) && c <= (90 : U8)) ||
  c == (95 : U8)

def isIdentContByte (c : U8) : Bool :=
  isIdentStartByte c || (c >= (48 : U8) && c <= (57 : U8))

def isSafeIdentTail : List U8 → Bool
  | [] => true
  | c :: cs => isIdentContByte c && isSafeIdentTail cs

/-- Pure specification of `dialect.is_safe_ident`. -/
def isSafeIdentSpec (s : OdinString) : Bool :=
  match s.toList with
  | [] => false
  | c0 :: cs => isIdentStartByte c0 && isSafeIdentTail cs

/-- Pure ASCII uppercasing. -/
def asciiToUpperStr (s : OdinString) : OdinString :=
  s.map odinAsciiToUpper

/-- Pure specification of `dialect.is_reserved` on ASCII strings. -/
def isReservedSpec (s : OdinString) : Bool :=
  (odinBinarySearchStringLoop dialect_RESERVED_WORDS (asciiToUpperStr s) 0
    dialect_RESERVED_WORDS.size dialect_RESERVED_WORDS.size).2

/-- Pure specification of `dialect.quote_char`. -/
def quoteCharByte (d : dialect_Dialect) : U8 :=
  if d == .MYSQL then (96 : U8) else (34 : U8)

def quoteCharSpec (d : dialect_Dialect) : OdinString :=
  #[quoteCharByte d]

/-- Escape interior quote bytes by doubling `q`. -/
def escapeQuoteBytes (q : U8) : List U8 → List U8
  | [] => []
  | c :: cs =>
    if c == q then q :: c :: escapeQuoteBytes q cs
    else c :: escapeQuoteBytes q cs

/-- Structural SQL-escaping invariant: every occurrence of quote byte `q` in `bs`
occurs strictly in doubled pairs `q :: q :: rest`, so an interior payload can never
break out of a `q`-delimited SQL literal or quoted identifier. -/
inductive AllQuotesDoubled (q : U8) : List U8 → Prop
  | nil : AllQuotesDoubled q []
  | pair {rest} : AllQuotesDoubled q rest → AllQuotesDoubled q (q :: q :: rest)
  | other {c rest} : c ≠ q → AllQuotesDoubled q rest → AllQuotesDoubled q (c :: rest)

/-- Pure specification of `write_sql_str_lit`: encloses `s` in `'...'` with every `'` doubled. -/
def sqlStrLitSpec (s : OdinString) : OdinString :=
  ((39 : U8) :: escapeQuoteBytes (39 : U8) s.toList ++ [(39 : U8)]).toArray

/-- Pure specification of `dialect.quote_ident_always`. -/
def quoteIdentAlwaysSpec (s : OdinString) (d : dialect_Dialect) : OdinString :=
  let q := quoteCharByte d
  (q :: escapeQuoteBytes q s.toList ++ [q]).toArray

/-- Pure specification of `dialect.quote_ident` on ASCII strings. -/
def quoteIdentSpec (s : OdinString) (d : dialect_Dialect) : OdinString :=
  if isSafeIdentSpec s && !isReservedSpec s then s
  else quoteIdentAlwaysSpec s d

/-! ## Part 2: `cut_jit_key` exact specification -/

/-- Official FNV-1a 64-bit offset basis (`0xcbf29ce484222325`). -/
def fnvOffsetBasis : U64 := 14695981039346656037

/-- Official FNV-1a 64-bit prime (`0x100000001b3`). -/
def fnvPrime : U64 := 1099511628211

def fnv1aStep (h : U64) (b : U8) : U64 :=
  (h ^^^ u8ToU64 b) * fnvPrime

def fnv1aList (seed : U64) (bs : List U8) : U64 :=
  bs.foldl fnv1aStep seed

def fnv1aBytes (seed : U64) (data : Array U8) : U64 :=
  fnv1aList seed data.toList

def u64LEByteList (v : U64) : List U8 :=
  [ v.toUInt8,
    (v >>> 8).toUInt8,
    (v >>> 16).toUInt8,
    (v >>> 24).toUInt8,
    (v >>> 32).toUInt8,
    (v >>> 40).toUInt8,
    (v >>> 48).toUInt8,
    (v >>> 56).toUInt8 ]

def expectedHashStr (h : U64) (s : OdinString) : U64 :=
  fnv1aStep (fnv1aBytes h s) (255 : U8)

def expectedHashU64 (h : U64) (v : U64) : U64 :=
  fnv1aList h (u64LEByteList v)

/-- Domain tag `"tinyquery-cut-jit-v1"` from `miss_fuse.odin:257`. -/
def cutJitDomainTag : OdinString :=
  #[116, 105, 110, 121, 113, 117, 101, 114, 121, 45, 99, 117, 116, 45, 106, 105, 116, 45, 118, 49]

/-- Enum ordinal of `dialect.Dialect`. -/
def dialectOrdinal : dialect_Dialect → U64
  | .SQLITE     => 0
  | .DUCKDB     => 1
  | .POSTGRES   => 2
  | .MYSQL      => 3
  | .CLICKHOUSE => 4

/-- Collect unique in-bounds `atom_fp`s in encounter order. -/
def collectUniqueFpsStep (atoms : OdinSlice uop_Atom_Info) (acc : List U64) (idx : I64) : List U64 :=
  if h : 0 ≤ idx.toInt ∧ idx.toInt < (atoms.size : Int) then
    let fp := (atoms[idx.toInt.toNat]'(by omega)).atom_fp
    if acc.contains fp then acc else acc ++ [fp]
  else
    acc

def collectUniqueFps (atoms : OdinSlice uop_Atom_Info) (miss : List I64) : List U64 :=
  miss.foldl (collectUniqueFpsStep atoms) []

/-- Sorted unique in-bounds `atom_fp` list for `cut_jit_key`. -/
def sortedUniqueFps (analysis : uop_Batch_Analysis) (miss_indices : OdinSlice I64) : List U64 :=
  odinSortList (fun a b : U64 => decide (a < b)) (collectUniqueFps analysis.atoms miss_indices.toList)

/-- Pure predicate: `fp` is the `atom_fp` of some in-bounds index in `miss_indices`. -/
def inValidAtomFps (analysis : uop_Batch_Analysis) (miss_indices : OdinSlice I64) (fp : U64) : Prop :=
  ∃ idx ∈ miss_indices.toList,
    ∃ (h : 0 ≤ idx.toInt ∧ idx.toInt < (analysis.atoms.size : Int)),
      (analysis.atoms[idx.toInt.toNat]'(by omega)).atom_fp = fp

/-- Base hash prefix before streaming sorted unique `atom_fp`s. -/
def cutJitKeyBaseSpec (dial : dialect_Dialect) (rtt_bucket_ms : I64) : U64 :=
  let h0 := expectedHashStr fnvOffsetBasis cutJitDomainTag
  let h1 := expectedHashU64 h0 (dialectOrdinal dial)
  expectedHashU64 h1 (i64ToU64 rtt_bucket_ms)

/-- Exact specification of `cut_jit_key` on non-nil `analysis`. -/
def cutJitKeySpec (analysis : uop_Batch_Analysis) (miss_indices : OdinSlice I64)
    (dial : dialect_Dialect) (rtt_bucket_ms : I64) : U64 :=
  (sortedUniqueFps analysis miss_indices).foldl expectedHashU64 (cutJitKeyBaseSpec dial rtt_bucket_ms)

/-! ## Part 3: `emit_cte_hash_rel_sql` exact specification -/

def sCommaSpace : OdinString := #[44, 32]
def sCommaSpaceC : OdinString := #[44, 32, 95, 99, 46]
def sSingleQuote : OdinString := #[39]
def sQuoteCommaSpace : OdinString := #[39, 44, 32]
def sQuoteCommaSpaceC : OdinString := #[39, 44, 32, 95, 99, 46]
def sSpaceOrderBySpace : OdinString := #[32, 79, 82, 68, 69, 82, 32, 66, 89, 32]
def sWithP : OdinString :=
  #[87, 73, 84, 72, 32, 95, 112, 32, 65, 83, 32, 77, 65, 84, 69, 82, 73, 65, 76, 73, 90, 69, 68, 32, 40]
def sAggSelect : OdinString :=
  #[41, 44, 32, 95, 97, 103, 103, 32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32]
def sAsFkComma : OdinString :=
  #[32, 65, 83, 32, 95, 102, 107, 44, 32]
def sPgJsonbAggOpen : OdinString :=
  #[106, 115, 111, 110, 98, 95, 97, 103, 103, 40, 106, 115, 111, 110, 98, 95, 98, 117, 105, 108, 100, 95, 111, 98, 106, 101, 99, 116, 40]
def sPgAsItemsFrom : OdinString :=
  #[41, 32, 65, 83, 32, 95, 105, 116, 101, 109, 115, 32, 70, 82, 79, 77, 32]
def sSpaceWhereSpace : OdinString := #[32, 87, 72, 69, 82, 69, 32]
def sInSelect : OdinString := #[32, 73, 78, 32, 40, 83, 69, 76, 69, 67, 84, 32]
def sFromPGroupBy : OdinString :=
  #[32, 70, 82, 79, 77, 32, 95, 112, 41, 32, 71, 82, 79, 85, 80, 32, 66, 89, 32]
def sCloseParenSpace : OdinString := #[41, 32]
def sPgOuterSelect : OdinString :=
  #[83, 69, 76, 69, 67, 84, 32, 95, 112, 46, 42, 44, 32, 67, 79, 65, 76, 69, 83, 67, 69, 40, 95, 97, 103, 103, 46, 95, 105, 116, 101, 109, 115, 44, 32, 39, 91, 93, 39, 58, 58, 106, 115, 111, 110, 98, 41, 32, 65, 83, 32]
def sOuterFromLeftJoin : OdinString :=
  #[32, 70, 82, 79, 77, 32, 95, 112, 32, 76, 69, 70, 84, 32, 74, 79, 73, 78, 32, 95, 97, 103, 103, 32, 79, 78, 32, 95, 97, 103, 103, 46, 95, 102, 107, 32, 61, 32, 95, 112, 46]
def sSqJsonGroupOpen : OdinString :=
  #[106, 115, 111, 110, 95, 103, 114, 111, 117, 112, 95, 97, 114, 114, 97, 121, 40, 106, 115, 111, 110, 95, 111, 98, 106, 101, 99, 116, 40]
def sSqAsItemsFromSub : OdinString :=
  #[41, 41, 32, 65, 83, 32, 95, 105, 116, 101, 109, 115, 32, 70, 82, 79, 77, 32, 40, 83, 69, 76, 69, 67, 84, 32, 42, 32, 70, 82, 79, 77, 32]
def sFromPClose : OdinString := #[32, 70, 82, 79, 77, 32, 95, 112, 41]
def sSqCloseGroupBy : OdinString :=
  #[41, 32, 95, 99, 32, 71, 82, 79, 85, 80, 32, 66, 89, 32, 95, 99, 46]
def sSqOuterSelect : OdinString :=
  #[83, 69, 76, 69, 67, 84, 32, 95, 112, 46, 42, 44, 32, 67, 79, 65, 76, 69, 83, 67, 69, 40, 95, 97, 103, 103, 46, 95, 105, 116, 101, 109, 115, 44, 32, 39, 91, 93, 39, 41, 32, 65, 83, 32]

def joinSep (sep : OdinString) (items : List OdinString) : OdinString :=
  match items with
  | [] => #[]
  | x :: xs => xs.foldl (fun acc y => acc ++ sep ++ y) x

def pgJsonPairSpec (col : OdinString) (dial : dialect_Dialect) : OdinString :=
  sqlStrLitSpec col ++ sCommaSpace ++ quoteIdentSpec col dial

def sqJsonPairSpec (col : OdinString) (dial : dialect_Dialect) : OdinString :=
  sqlStrLitSpec col ++ sCommaSpaceC ++ quoteIdentSpec col dial

/-- Exact specification of `emit_cte_hash_rel_sql` for `dial ∈ {.POSTGRES, .SQLITE}` and non-empty `child_cols`. -/
def emitCteHashRelSqlSpec (spec : Cte_Hash_Rel_Spec) (dial : dialect_Dialect) : OdinString :=
  let q_child := quoteIdentSpec spec.child_table dial
  let q_fk := quoteIdentSpec spec.child_fk dial
  let q_pk := quoteIdentSpec spec.parent_col dial
  let q_alias := quoteIdentSpec spec.rel_alias dial
  let hdr := sWithP ++ spec.parent_sql ++ sAggSelect ++ q_fk ++ sAsFkComma
  if dial == .POSTGRES then
    let pairs := joinSep sCommaSpace (spec.child_cols.toList.map (fun c => pgJsonPairSpec c dial))
    let ord := if spec.order_sql != #[] then sSpaceOrderBySpace ++ spec.order_sql else #[]
    hdr ++ sPgJsonbAggOpen ++ pairs ++ #[41] ++ ord ++ sPgAsItemsFrom ++ q_child ++
      sSpaceWhereSpace ++ q_fk ++ sInSelect ++ q_pk ++ sFromPGroupBy ++ q_fk ++ sCloseParenSpace ++
      sPgOuterSelect ++ q_alias ++ sOuterFromLeftJoin ++ q_pk
  else
    let pairs := joinSep sCommaSpace (spec.child_cols.toList.map (fun c => sqJsonPairSpec c dial))
    let ord := if spec.order_sql != #[] then sSpaceOrderBySpace ++ spec.order_sql else #[]
    hdr ++ sSqJsonGroupOpen ++ pairs ++ sSqAsItemsFromSub ++ q_child ++
      sSpaceWhereSpace ++ q_fk ++ sInSelect ++ q_pk ++ sFromPClose ++ ord ++
      sSqCloseGroupBy ++ q_fk ++ sCloseParenSpace ++
      sSqOuterSelect ++ q_alias ++ sOuterFromLeftJoin ++ q_pk

/-! ## Part 4: `emit_factorized_pool_cte` exact specification -/

def sPoolPrefix : OdinString := #[95, 112, 111, 111, 108, 95]
def sOutPoolPrefix : OdinString := #[95, 95, 112, 111, 111, 108, 95]
def sAsSelect : OdinString := #[32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32]
def sSpaceFromSpace : OdinString := #[32, 70, 82, 79, 77, 32]
def sSpaceInOpen : OdinString := #[32, 73, 78, 32, 40]
def sSpaceUnionSpace : OdinString := #[32, 85, 78, 73, 79, 78, 32]
def sCloseClose : OdinString := #[41, 41]
def sPgPoolOpen : OdinString :=
  #[67, 79, 65, 76, 69, 83, 67, 69, 40, 40, 83, 69, 76, 69, 67, 84, 32, 106, 115, 111, 110, 98, 95, 111, 98, 106, 101, 99, 116, 95, 97, 103, 103, 40]
def sPgTextBuildObj : OdinString :=
  #[58, 58, 116, 101, 120, 116, 44, 32, 106, 115, 111, 110, 98, 95, 98, 117, 105, 108, 100, 95, 111, 98, 106, 101, 99, 116, 40]
def sCloseFrom : OdinString :=
  #[41, 41, 32, 70, 82, 79, 77, 32]
def sPgPoolCloseAs : OdinString :=
  #[41, 44, 32, 39, 123, 125, 39, 58, 58, 106, 115, 111, 110, 98, 41, 32, 65, 83, 32]
def sSqPoolOpen : OdinString :=
  #[67, 79, 65, 76, 69, 83, 67, 69, 40, 40, 83, 69, 76, 69, 67, 84, 32, 106, 115, 111, 110, 95, 103, 114, 111, 117, 112, 95, 111, 98, 106, 101, 99, 116, 40, 67, 65, 83, 84, 40]
def sSqAsTextJsonObj : OdinString :=
  #[32, 65, 83, 32, 84, 69, 88, 84, 41, 44, 32, 106, 115, 111, 110, 95, 111, 98, 106, 101, 99, 116, 40]
def sSqPoolCloseAs : OdinString :=
  #[41, 44, 32, 39, 123, 125, 39, 41, 32, 65, 83, 32]

/-- Exact specification of the CTE SQL output of patched `emit_factorized_pool_cte`. -/
def emitPoolCteSqlSpec (spec : Factorized_Pool_Spec) (dial : dialect_Dialect) : OdinString :=
  let q_tbl := quoteIdentSpec spec.entity_table dial
  let q_pk := quoteIdentSpec spec.entity_pk dial
  let q_pool := quoteIdentSpec (sPoolPrefix ++ spec.entity_table) dial
  let pkPrefix := if spec.entity_cols.contains spec.entity_pk then #[] else q_pk ++ sCommaSpace
  let cols := joinSep sCommaSpace (spec.entity_cols.toList.map (fun c => quoteIdentSpec c dial))
  let unions := joinSep sSpaceUnionSpace spec.id_unions.toList
  q_pool ++ sAsSelect ++ pkPrefix ++ cols ++
    sSpaceFromSpace ++ q_tbl ++ sSpaceWhereSpace ++ q_pk ++ sSpaceInOpen ++ unions ++ sCloseClose

/-- Exact specification of the SELECT expression output of patched `emit_factorized_pool_cte`. -/
def emitPoolSelectExprSpec (spec : Factorized_Pool_Spec) (dial : dialect_Dialect) : OdinString :=
  let q_pk := quoteIdentSpec spec.entity_pk dial
  let q_pool := quoteIdentSpec (sPoolPrefix ++ spec.entity_table) dial
  let q_out := quoteIdentSpec (sOutPoolPrefix ++ spec.entity_table) dial
  let pairs := joinSep sCommaSpace (spec.entity_cols.toList.map (fun c => pgJsonPairSpec c dial))
  if dial == .POSTGRES then
    sPgPoolOpen ++ q_pk ++ sPgTextBuildObj ++ pairs ++
      sCloseFrom ++ q_pool ++ sPgPoolCloseAs ++ q_out
  else
    sSqPoolOpen ++ q_pk ++ sSqAsTextJsonObj ++ pairs ++
      sCloseFrom ++ q_pool ++ sSqPoolCloseAs ++ q_out

/-! ## Concrete Witnesses for Golden Vectors & Machine-Proven TinyQuery Bugs -/

/-- Sample two-atom `Batch_Analysis` (`atoms[0].atom_fp = 10`, `atoms[1].atom_fp = 42`). -/
def sampleAnalysis : uop_Batch_Analysis :=
  { atoms := #[
      { root_idx := 0, atom_fp := 10, uop_fp := 10 },
      { root_idx := 1, atom_fp := 42, uop_fp := 42 }
    ] }

/-- `a'); DROP TABLE users; --` -/
def wSqliCol : OdinString := #[97, 39, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45]
/-- `SELECT id FROM posts` -/
def sParentSql : OdinString := #[83, 69, 76, 69, 67, 84, 32, 105, 100, 32, 70, 82, 79, 77, 32, 112, 111, 115, 116, 115]
/-- `id` -/
def sId : OdinString := #[105, 100]
/-- `comments` -/
def sComments : OdinString := #[99, 111, 109, 109, 101, 110, 116, 115]
/-- `post_id` -/
def sPostId : OdinString := #[112, 111, 115, 116, 95, 105, 100]
/-- `my-users` -/
def sMyUsers : OdinString := #[109, 121, 45, 117, 115, 101, 114, 115]
/-- `"my-users"` -/
def sQuotedMyUsers : OdinString := #[34, 109, 121, 45, 117, 115, 101, 114, 115, 34]
/-- `users` -/
def sUsers : OdinString := #[117, 115, 101, 114, 115]
/-- `name` -/
def sName : OdinString := #[110, 97, 109, 101]
/-- `""` -/
def sEmptyQuoted : OdinString := #[34, 34]
/-- `SELECT author_id FROM posts` -/
def sSelectAuthorPosts : OdinString := #[83, 69, 76, 69, 67, 84, 32, 97, 117, 116, 104, 111, 114, 95, 105, 100, 32, 70, 82, 79, 77, 32, 112, 111, 115, 116, 115]
/-- `x AS (SELECT 1); DROP TABLE users; --` -/
def sPoolTableSqli : OdinString := #[120, 32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32, 49, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45]
/-- `SELECT 1` -/
def sSelect1 : OdinString := #[83, 69, 76, 69, 67, 84, 32, 49]
/-- `'a''); DROP TABLE users; --', "a'); DROP TABLE users; --"` -/
def wCteEscapedPgSub : OdinString := #[39, 97, 39, 39, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 39, 44, 32, 34, 97, 39, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34]
/-- `'a''); DROP TABLE users; --', _c."a'); DROP TABLE users; --"` -/
def wCteEscapedSqSub : OdinString := #[39, 97, 39, 39, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 39, 44, 32, 95, 99, 46, 34, 97, 39, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34]
/-- `"_pool_my-users" AS (SELECT id FROM "my-users" WHERE id IN (SELECT author_id FROM posts))` -/
def wPoolHyphenCteFixed : OdinString := #[34, 95, 112, 111, 111, 108, 95, 109, 121, 45, 117, 115, 101, 114, 115, 34, 32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32, 105, 100, 32, 70, 82, 79, 77, 32, 34, 109, 121, 45, 117, 115, 101, 114, 115, 34, 32, 87, 72, 69, 82, 69, 32, 105, 100, 32, 73, 78, 32, 40, 83, 69, 76, 69, 67, 84, 32, 97, 117, 116, 104, 111, 114, 95, 105, 100, 32, 70, 82, 79, 77, 32, 112, 111, 115, 116, 115, 41, 41]
/-- `COALESCE((SELECT jsonb_object_agg(id::text, jsonb_build_object('id', id)) FROM "_pool_my-users"), '{}'::jsonb) AS "__pool_my-users"` -/
def wPoolHyphenSelPgFixed : OdinString := #[67, 79, 65, 76, 69, 83, 67, 69, 40, 40, 83, 69, 76, 69, 67, 84, 32, 106, 115, 111, 110, 98, 95, 111, 98, 106, 101, 99, 116, 95, 97, 103, 103, 40, 105, 100, 58, 58, 116, 101, 120, 116, 44, 32, 106, 115, 111, 110, 98, 95, 98, 117, 105, 108, 100, 95, 111, 98, 106, 101, 99, 116, 40, 39, 105, 100, 39, 44, 32, 105, 100, 41, 41, 32, 70, 82, 79, 77, 32, 34, 95, 112, 111, 111, 108, 95, 109, 121, 45, 117, 115, 101, 114, 115, 34, 41, 44, 32, 39, 123, 125, 39, 58, 58, 106, 115, 111, 110, 98, 41, 32, 65, 83, 32, 34, 95, 95, 112, 111, 111, 108, 95, 109, 121, 45, 117, 115, 101, 114, 115, 34]
/-- `"_pool_x AS (SELECT 1); DROP TABLE users; --" AS (SELECT id` -/
def wPoolTableQuotedCtePre : OdinString := #[34, 95, 112, 111, 111, 108, 95, 120, 32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32, 49, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34, 32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32, 105, 100]
/-- `FROM "_pool_x AS (SELECT 1); DROP TABLE users; --"), '{}'::jsonb) AS "__pool_x AS (SELECT 1); DROP TABLE users; --"` -/
def wPoolTableQuotedSelPgSub : OdinString := #[70, 82, 79, 77, 32, 34, 95, 112, 111, 111, 108, 95, 120, 32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32, 49, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34, 41, 44, 32, 39, 123, 125, 39, 58, 58, 106, 115, 111, 110, 98, 41, 32, 65, 83, 32, 34, 95, 95, 112, 111, 111, 108, 95, 120, 32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32, 49, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34]
/-- `FROM "_pool_x AS (SELECT 1); DROP TABLE users; --"), '{}') AS "__pool_x AS (SELECT 1); DROP TABLE users; --"` -/
def wPoolTableQuotedSelSqSub : OdinString := #[70, 82, 79, 77, 32, 34, 95, 112, 111, 111, 108, 95, 120, 32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32, 49, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34, 41, 44, 32, 39, 123, 125, 39, 41, 32, 65, 83, 32, 34, 95, 95, 112, 111, 111, 108, 95, 120, 32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32, 49, 41, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 117, 115, 101, 114, 115, 59, 32, 45, 45, 34]
/-- `_pool_users AS (SELECT id, name FROM users WHERE id IN (SELECT author_id FROM posts))` -/
def wPoolPkProjectedCte : OdinString := #[95, 112, 111, 111, 108, 95, 117, 115, 101, 114, 115, 32, 65, 83, 32, 40, 83, 69, 76, 69, 67, 84, 32, 105, 100, 44, 32, 110, 97, 109, 101, 32, 70, 82, 79, 77, 32, 117, 115, 101, 114, 115, 32, 87, 72, 69, 82, 69, 32, 105, 100, 32, 73, 78, 32, 40, 83, 69, 76, 69, 67, 84, 32, 97, 117, 116, 104, 111, 114, 95, 105, 100, 32, 70, 82, 79, 77, 32, 112, 111, 115, 116, 115, 41, 41]
/-- `COALESCE((SELECT jsonb_object_agg(id::text, jsonb_build_object('name', name)) FROM _pool_users), '{}'::jsonb) AS __pool_users` -/
def wPoolMissingPkSelPg : OdinString := #[67, 79, 65, 76, 69, 83, 67, 69, 40, 40, 83, 69, 76, 69, 67, 84, 32, 106, 115, 111, 110, 98, 95, 111, 98, 106, 101, 99, 116, 95, 97, 103, 103, 40, 105, 100, 58, 58, 116, 101, 120, 116, 44, 32, 106, 115, 111, 110, 98, 95, 98, 117, 105, 108, 100, 95, 111, 98, 106, 101, 99, 116, 40, 39, 110, 97, 109, 101, 39, 44, 32, 110, 97, 109, 101, 41, 41, 32, 70, 82, 79, 77, 32, 95, 112, 111, 111, 108, 95, 117, 115, 101, 114, 115, 41, 44, 32, 39, 123, 125, 39, 58, 58, 106, 115, 111, 110, 98, 41, 32, 65, 83, 32, 95, 95, 112, 111, 111, 108, 95, 117, 115, 101, 114, 115]
/-- `COALESCE((SELECT json_group_object(CAST(id AS TEXT), json_object('name', name)) FROM _pool_users), '{}') AS __pool_users` -/
def wPoolMissingPkSelSq : OdinString := #[67, 79, 65, 76, 69, 83, 67, 69, 40, 40, 83, 69, 76, 69, 67, 84, 32, 106, 115, 111, 110, 95, 103, 114, 111, 117, 112, 95, 111, 98, 106, 101, 99, 116, 40, 67, 65, 83, 84, 40, 105, 100, 32, 65, 83, 32, 84, 69, 88, 84, 41, 44, 32, 106, 115, 111, 110, 95, 111, 98, 106, 101, 99, 116, 40, 39, 110, 97, 109, 101, 39, 44, 32, 110, 97, 109, 101, 41, 41, 32, 70, 82, 79, 77, 32, 95, 112, 111, 111, 108, 95, 117, 115, 101, 114, 115, 41, 44, 32, 39, 123, 125, 39, 41, 32, 65, 83, 32, 95, 95, 112, 111, 111, 108, 95, 117, 115, 101, 114, 115]

/-- Bug M4 witness spec for `emit_cte_hash_rel_sql`. -/
def wCteSqliSpec : Cte_Hash_Rel_Spec :=
  { parent_sql := sParentSql,
    parent_col := sId,
    rel_alias := sComments,
    child_table := sComments,
    child_fk := sPostId,
    child_cols := #[wSqliCol],
    order_sql := #[] }

/-- Bug M5 witness spec: all 5 metadata strings empty, only `child_cols` non-empty. -/
def wCteEmptyMetaSpec : Cte_Hash_Rel_Spec :=
  { parent_sql := #[],
    parent_col := #[],
    rel_alias := #[],
    child_table := #[],
    child_fk := #[],
    child_cols := #[sId],
    order_sql := #[] }

/-- Bug M6a witness spec: benign hyphenated table name `"my-users"` breaks `_pool_my-users` / `__pool_my-users`. -/
def wPoolHyphenSpec : Factorized_Pool_Spec :=
  { entity_table := sMyUsers,
    entity_pk := sId,
    entity_cols := #[sId],
    id_unions := #[sSelectAuthorPosts] }

/-- Bug M6b witness spec: adversarial `entity_table` injects raw SQL into `_pool_{0}` and `__pool_{0}`. -/
def wPoolTableSqliSpec : Factorized_Pool_Spec :=
  { entity_table := sPoolTableSqli,
    entity_pk := sId,
    entity_cols := #[sId],
    id_unions := #[sSelect1] }

/-- Bug M7 witness spec: single-quote SQL injection in `entity_cols` JSON key. -/
def wPoolColSqliSpec : Factorized_Pool_Spec :=
  { entity_table := sUsers,
    entity_pk := sId,
    entity_cols := #[wSqliCol],
    id_unions := #[sSelect1] }

/-- Bug M8 witness spec: `entity_pk = "id"` omitted from `entity_cols = ["name"]` -> CTE lacks `id` referenced by outer `jsonb_object_agg(id::text, ...)`. -/
def wPoolMissingPkSpec : Factorized_Pool_Spec :=
  { entity_table := sUsers,
    entity_pk := sId,
    entity_cols := #[sName],
    id_unions := #[sSelectAuthorPosts] }

/-- Bug M9 witness spec: empty `entity_table`, empty `entity_pk`, and empty `id_unions` query string accepted. -/
def wPoolEmptyMetaSpec : Factorized_Pool_Spec :=
  { entity_table := #[],
    entity_pk := #[],
    entity_cols := #[sName],
    id_unions := #[#[]] }

/-- Substring containment predicate (`needle` occurs at offset `off` in `hay`). -/
def hasSubstringAt (hay needle : OdinString) (off : Nat) : Prop :=
  off + needle.size ≤ hay.size ∧ hay.extract off (off + needle.size) = needle

end TinyQueryVerified.Stage30MissFuseSpec
