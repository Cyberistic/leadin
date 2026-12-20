import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24SqlEmitCaptured

open LeadinTrusted
open TinyQueryVerified.Stage24SqlEmitCaptured

namespace TinyQueryVerified.Stage24SqlEmitSpec

/-- Pure ASCII byte predicate (`< 128`). -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ (j : Nat) (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Pure helper: list of ASCII bytes to `OdinString`. -/
def mkAscii (bs : List U8) : OdinString := bs.toArray

/-- Reference `set_op_text` mapping all 6 SQL set operators. -/
def setOpTextSpec : uop_Set_Op → OdinString
  | .UNION         => #[85, 78, 73, 79, 78]
  | .UNION_ALL     => #[85, 78, 73, 79, 78, 32, 65, 76, 76]
  | .INTERSECT     => #[73, 78, 84, 69, 82, 83, 69, 67, 84]
  | .EXCEPT        => #[69, 88, 67, 69, 80, 84]
  | .INTERSECT_ALL => #[73, 78, 84, 69, 82, 83, 69, 67, 84, 32, 65, 76, 76]
  | .EXCEPT_ALL    => #[69, 88, 67, 69, 80, 84, 32, 65, 76, 76]

/-- Reference `set_precedence`: `INTERSECT` / `INTERSECT ALL` bind tighter (`2`) than `UNION` / `EXCEPT` (`1`). -/
def setPrecedenceSpec : uop_Set_Op → I64
  | .INTERSECT     => (2 : I64)
  | .INTERSECT_ALL => (2 : I64)
  | _              => (1 : I64)

/-- Reference `join_word` mapping all 4 SQL join kinds. -/
def joinWordSpec : uop_Join_Kind → OdinString
  | .INNER => #[73, 78, 78, 69, 82, 32, 74, 79, 73, 78]
  | .LEFT  => #[76, 69, 70, 84, 32, 74, 79, 73, 78]
  | .RIGHT => #[82, 73, 71, 72, 84, 32, 74, 79, 73, 78]
  | .FULL  => #[70, 85, 76, 76, 32, 74, 79, 73, 78]

/-- Literal `" JOIN"` suffix. -/
def sSpaceJoin : OdinString := #[32, 74, 79, 73, 78]

/-- Literal `", "` separator. -/
def sCommaSpace : OdinString := #[44, 32]

/-- Literal `" "` separator. -/
def sSpace : OdinString := #[32]

/-- Literal `" NULLS "` separator. -/
def sSpaceNullsSpace : OdinString := #[32, 78, 85, 76, 76, 83, 32]

/-- Literal `" OFFSET "` prefix. -/
def sSpaceOffsetSpace : OdinString := #[32, 79, 70, 70, 83, 69, 84, 32]

/-- Literal `" LIMIT 18446744073709551615"`. -/
def sLimitU64Max : OdinString :=
  #[32, 76, 73, 77, 73, 84, 32, 49, 56, 52, 52, 54, 55, 52, 52, 48, 55, 51, 55, 48, 57, 53, 53, 49, 54, 49, 53]

/-- Literal `" LIMIT -1"`. -/
def sLimitNeg1 : OdinString := #[32, 76, 73, 77, 73, 84, 32, 45, 49]

/-- Reference `dialect.quote_char`. -/
def quoteCharSpec (d : dialect_Dialect) : OdinString :=
  if d == .MYSQL then #[96] else #[34]

/-- Pure ASCII uppercasing. -/
def asciiToUpperStr (s : OdinString) : OdinString :=
  s.map odinAsciiToUpper

/-- Pure ASCII case-insensitive equality. -/
def asciiEqualFoldSpec (u v : OdinString) : Bool :=
  u.size == v.size && odinAsciiEqualFoldAux u v 0 u.size

/-- Pure `dialect.is_reserved` on ASCII strings. -/
def isReservedSpec (s : OdinString) : Bool :=
  (odinBinarySearchStringLoop dialect_RESERVED_WORDS (asciiToUpperStr s) 0
    dialect_RESERVED_WORDS.size dialect_RESERVED_WORDS.size).2

/-- Pure ASCII identifier start byte check (`a-z`, `A-Z`, `_`). -/
def isIdentStartByte (c : U8) : Bool :=
  ((c >= (97 : U8)) && (c <= (122 : U8))) || ((c >= (65 : U8)) && (c <= (90 : U8))) || (c == (95 : U8))

/-- Pure ASCII identifier continuation byte check (`a-z`, `A-Z`, `0-9`, `_`). -/
def isIdentContByte (c : U8) : Bool :=
  (((c >= (97 : U8)) && (c <= (122 : U8))) || ((c >= (65 : U8)) && (c <= (90 : U8))) ||
   ((c >= (48 : U8)) && (c <= (57 : U8)))) || (c == (95 : U8))

def isSafeIdentAux (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < s.size then
      if isIdentContByte (s[i]'h) then isSafeIdentAux s (i + 1) rem else false
    else true

/-- Pure reference `dialect.is_safe_ident`. -/
def isSafeIdentSpec (s : OdinString) : Bool :=
  if h : 0 < s.size then
    if isIdentStartByte (s[0]'h) then isSafeIdentAux s 1 (s.size - 1) else false
  else false

def quoteIdentAlwaysAux (s ch : OdinString) (q : U8) (i : Nat) (acc : OdinString) : Nat → OdinString
  | 0 => acc
  | rem + 1 =>
    if h : i < s.size then
      let c := s[i]'h
      let acc' := (if c == q then acc ++ ch else acc).push c
      quoteIdentAlwaysAux s ch q (i + 1) acc' rem
    else acc

/-- Pure reference `dialect.quote_ident_always` (wraps in dialect quote char and doubles embedded quotes). -/
def quoteIdentAlwaysSpec (s : OdinString) (d : dialect_Dialect) : OdinString :=
  let ch := quoteCharSpec d
  let q : U8 := if d == .MYSQL then (96 : U8) else (34 : U8)
  quoteIdentAlwaysAux s ch q 0 ch s.size ++ ch

/-- Pure `quote_ident` on ASCII strings. -/
def quoteIdentSpec (s : OdinString) (d : dialect_Dialect) : OdinString :=
  if isSafeIdentSpec s && !isReservedSpec s then s
  else quoteIdentAlwaysSpec s d

/-- Pure `write_ident_list` payload for a list of column identifiers. -/
def identListSpec (cols : List OdinString) (d : dialect_Dialect) : OdinString :=
  match cols with
  | [] => #[]
  | c :: cs => cs.foldl (fun acc x => acc ++ sCommaSpace ++ quoteIdentSpec x d) (quoteIdentSpec c d)

/-- Reference `write_unbounded_limit` clause per SQL dialect. -/
def unboundedLimitSpec : dialect_Dialect → OdinString
  | .POSTGRES   => #[]
  | .DUCKDB     => #[]
  | .MYSQL      => sLimitU64Max
  | .CLICKHOUSE => sLimitU64Max
  | .SQLITE     => sLimitNeg1

/-- Reference `offset_only_clause` payload per SQL dialect and offset `n`. -/
def offsetOnlyClauseSpec (n : I64) (d : dialect_Dialect) : OdinString :=
  unboundedLimitSpec d ++ sSpaceOffsetSpace ++ odinFormatI64 n

/-- ASCII whitespace check used by `split_order_parts__trim_ci`. -/
def isAsciiWsByte (b : U8) : Bool :=
  b == (32 : U8) || b == (9 : U8) || b == (10 : U8) || b == (13 : U8)

/-- Pure reference for `split_order_parts__trim_ci` on ASCII inputs. -/
def trimCiOrderSpec (body tail : OdinString) : OdinString × Bool :=
  if h : body.size > tail.size then
    let suffix := body.extract (body.size - tail.size) body.size
    if asciiEqualFoldSpec suffix tail then
      let sep := body[body.size - tail.size - 1]'(by omega)
      if isAsciiWsByte sep then
        let head := odinStringTrimRightSpace (body.extract 0 (body.size - tail.size))
        if (odinStringTrimSpace head).size > 0 then (head, true) else (body, false)
      else (body, false)
    else (body, false)
  else (body, false)

def sNullsFirst : OdinString := #[78, 85, 76, 76, 83, 32, 70, 73, 82, 83, 84]
def sNullsLast  : OdinString := #[78, 85, 76, 76, 83, 32, 76, 65, 83, 84]
def sFirst      : OdinString := #[70, 73, 82, 83, 84]
def sLast       : OdinString := #[76, 65, 83, 84]
def sDesc       : OdinString := #[68, 69, 83, 67]
def sAsc        : OdinString := #[65, 83, 67]

/-- Pure reference for `split_order_parts` on ASCII inputs. -/
def splitOrderPartsSpec (s : OdinString) : OdinString × OdinString × OdinString :=
  let col0 := odinStringTrimRightSpace s
  let (b1, ok1) := trimCiOrderSpec col0 sNullsFirst
  let (col1, nulls) :=
    if ok1 then (b1, sFirst)
    else
      let (b2, ok2) := trimCiOrderSpec col0 sNullsLast
      if ok2 then (b2, sLast) else (col0, #[])
  let (b3, ok3) := trimCiOrderSpec col1 sDesc
  let (col2, dir) :=
    if ok3 then (b3, sDesc)
    else
      let (b4, ok4) := trimCiOrderSpec col1 sAsc
      if ok4 then (b4, sAsc) else (col1, #[])
  (col2, dir, nulls)

/-- Pure reference for `uop.last_segment`. -/
def lastSegmentSpec (name : OdinString) : OdinString :=
  let idx := odinStringLastIndexByteAux name (46 : U8) name.size
  if idx >= (0 : I64) then
    name.extract (idx.toInt.toNat + 1) name.size
  else
    name

/-- Pure reference for `strip_sort_qualifier` on ASCII inputs. -/
def stripSortQualifierSpec (spec : OdinString) : OdinString :=
  let (col, dir, nulls) := splitOrderPartsSpec spec
  let bare := lastSegmentSpec col
  if dir != #[] && nulls != #[] then
    bare ++ sSpace ++ dir ++ sSpaceNullsSpace ++ nulls
  else if dir != #[] then
    bare ++ sSpace ++ dir
  else if nulls != #[] then
    bare ++ sSpaceNullsSpace ++ nulls
  else
    bare

def sSpaceAsSpace : OdinString := #[32, 65, 83, 32]
def sCountStar    : OdinString := #[67, 79, 85, 78, 84, 40, 42, 41]
def sCountOne     : OdinString := #[67, 79, 85, 78, 84, 40, 49, 41]

/-- Pure reference for `uop.split_alias` body component. -/
def splitAliasBodySpec (name : OdinString) : OdinString :=
  if sSpaceAsSpace.size > name.size then name
  else
    let idx := odinStringIndexAux name sSpaceAsSpace 0 (name.size - sSpaceAsSpace.size + 1)
    if idx >= (0 : I64) then name.extract 0 idx.toInt.toNat else name

/-- Pure single-column predicate for `cols_only_star_aggs`. -/
def isStarAggColSpec (c : OdinString) : Bool :=
  let body := splitAliasBodySpec (odinStringTrimSpace c)
  let u := asciiToUpperStr (odinStringTrimSpace body)
  u == sCountStar || u == sCountOne

/-- Pure reference for `cols_only_star_aggs`. -/
def colsOnlyStarAggsSpec (cols : OdinSlice OdinString) : Bool :=
  cols.size > 0 && cols.toList.all isStarAggColSpec

/-! ## Concrete Witnesses & Real-Bug Inputs -/

-- Positive examples
def wColId        : OdinString := #[105, 100]                                     -- "id"
def wColSelect    : OdinString := #[115, 101, 108, 101, 99, 116]                  -- "select"
def wColOrder     : OdinString := #[111, 114, 100, 101, 114]                      -- "order"
def wIdentResSql  : OdinString := #[105, 100, 44, 32, 34, 115, 101, 108, 101, 99, 116, 34] -- `id, "select"`
def wIdentResMy   : OdinString := #[105, 100, 44, 32, 96, 115, 101, 108, 101, 99, 116, 96] -- "id, `select`"
def wSortQual     : OdinString := #[116, 46, 97, 32, 100, 101, 115, 99, 32, 110, 117, 108, 108, 115, 32, 102, 105, 114, 115, 116] -- "t.a desc nulls first"
def wSortStripped : OdinString := #[97, 32, 68, 69, 83, 67, 32, 78, 85, 76, 76, 83, 32, 70, 73, 82, 83, 84] -- "a DESC NULLS FIRST"
def wCountStarAsN : OdinString := #[32, 99, 111, 117, 110, 116, 40, 42, 41, 32, 65, 83, 32, 110, 32] -- " count(*) AS n "
def wCount1       : OdinString := #[67, 79, 85, 78, 84, 40, 49, 41]               -- "COUNT(1)"

-- Real bug witnesses
/-- SQL injection payload emitted completely unquoted by `write_ident_list`. -/
def wBugSqlInj    : OdinString := #[97, 59, 32, 68, 82, 79, 80, 32, 84, 65, 66, 76, 69, 32, 116, 45, 45] -- "a; DROP TABLE t--"
/-- Space/hyphen identifiers emitted unquoted by `write_ident_list`. -/
def wBugSpaceId   : OdinString := #[102, 105, 114, 115, 116, 32, 110, 97, 109, 101] -- "first name"
def wBugHyphenId  : OdinString := #[117, 115, 101, 114, 45, 105, 100]             -- "user-id"
def wBugSpaceHyphenOut : OdinString :=
  #[102, 105, 114, 115, 116, 32, 110, 97, 109, 101, 44, 32, 117, 115, 101, 114, 45, 105, 100] -- "first name, user-id"
/-- SQL set-op keywords `intersect`/`except` missing from `RESERVED_WORDS`. -/
def wBugIntersect : OdinString := #[105, 110, 116, 101, 114, 115, 101, 99, 116]   -- "intersect"
def wBugExcept    : OdinString := #[101, 120, 99, 101, 112, 116]                  -- "except"
def wBugSetKwOut  : OdinString := #[105, 110, 116, 101, 114, 115, 101, 99, 116, 44, 32, 101, 120, 99, 101, 112, 116] -- "intersect, except"
/-- Function call in ORDER BY corrupted to unbalanced `"a) DESC"` by `strip_sort_qualifier`. -/
def wBugFuncOrder : OdinString := #[76, 79, 87, 69, 82, 40, 116, 46, 97, 41, 32, 68, 69, 83, 67] -- "LOWER(t.a) DESC"
def wBugFuncOut   : OdinString := #[97, 41, 32, 68, 69, 83, 67]                   -- "a) DESC"
/-- Decimal literal `"3.14 DESC"` corrupted to `"14 DESC"` by `strip_sort_qualifier`. -/
def wBugDecOrder  : OdinString := #[51, 46, 49, 52, 32, 68, 69, 83, 67]           -- "3.14 DESC"
def wBugDecOut    : OdinString := #[49, 52, 32, 68, 69, 83, 67]                   -- "14 DESC"
/-- Trailing-dot `"t.a. DESC"` corrupted to `" DESC"` by `strip_sort_qualifier`. -/
def wBugTrailDot  : OdinString := #[116, 46, 97, 46, 32, 68, 69, 83, 67]          -- "t.a. DESC"
def wBugTrailOut  : OdinString := #[32, 68, 69, 83, 67]                           -- " DESC"
/-- Lowercase `as` alias `"count(*) as n"` rejected by `cols_only_star_aggs`. -/
def wBugLowerAs   : OdinString := #[99, 111, 117, 110, 116, 40, 42, 41, 32, 97, 115, 32, 110] -- "count(*) as n"
/-- Whitespace inside parens `"COUNT( * )"` rejected by `cols_only_star_aggs`. -/
def wBugSpacedArg : OdinString := #[67, 79, 85, 78, 84, 40, 32, 42, 32, 41]       -- "COUNT( * )"
/-- Negative offset `offset_only_clause` outputs `" OFFSET -1"` / `" LIMIT -1 OFFSET -1"`. -/
def wBugNegOffPg  : OdinString := #[32, 79, 70, 70, 83, 69, 84, 32, 45, 49]       -- " OFFSET -1"
def wBugNegOffSq  : OdinString := #[32, 76, 73, 77, 73, 84, 32, 45, 49, 32, 79, 70, 70, 83, 69, 84, 32, 45, 49] -- " LIMIT -1 OFFSET -1"

end TinyQueryVerified.Stage24SqlEmitSpec
