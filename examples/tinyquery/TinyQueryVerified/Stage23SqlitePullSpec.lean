import LeadinTrusted.Semantics
import TinyQueryVerified.Stage23SqlitePullCaptured

open LeadinTrusted
open TinyQueryVerified.Stage23SqlitePullCaptured

namespace TinyQueryVerified.Stage23SqlitePullSpec

/-! # Pure Specifications & Witnesses for Stage 23 SQLite Pull-Query SQL Generation

Pure reference models for all 16 captured procs from live TinyQuery:
- `dialect/dialect.odin`: `quote_char`, `is_reserved`, `is_safe_ident`, `quote_ident_always`, `quote_ident`
- `renderer/shared.odin`: `quote_ident`, `is_valid_func_ident`, `is_single_table_func`, `is_safe_col_defs`, `tcat`, `quote_qualified`, `quote_table`
- `uop/types.odin`: `split_alias`
- `runtime/sqlite/columns.odin`: `pull_query_where`, `pull_query`, `pull_query_range`
-/

def isAsciiStr (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), s[i] < (128 : U8)

def asciiToUpperStr (s : OdinString) : OdinString :=
  s.map odinAsciiToUpper

def asciiToLowerStr (s : OdinString) : OdinString :=
  s.map odinAsciiToLower

/-- Lexicographic comparison on byte lists (exact model of `odinStringCompare`). -/
def listLexCmp : List U8 → List U8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a < b then .lt
    else if b < a then .gt
    else listLexCmp as bs

def orderingToI64 : Ordering → I64
  | .lt => (-1 : I64)
  | .eq => (0 : I64)
  | .gt => (1 : I64)

/-- Strict sortedness of a slice of `OdinString` under `odinStringCompare`. -/
def isStrictlySorted (arr : OdinSlice OdinString) : Prop :=
  ∀ i j (hi : i < arr.size) (hj : j < arr.size), i < j →
    odinStringCompare arr[i] arr[j] < (0 : I64)

/-- Structural first index of a single byte `c` in `s`. -/
def firstByteIndexAux (s : OdinString) (c : U8) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < s.size then
      if s[i] == c then some i
      else firstByteIndexAux s c (i + 1) rem
    else none

def firstByteIndex (s : OdinString) (c : U8) : Option Nat :=
  firstByteIndexAux s c 0 s.size

/-- Structural last index of a single byte `c` in `s`. -/
def lastByteIndexAux (s : OdinString) (c : U8) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    if h : n < s.size then
      if s[n] == c then some n
      else lastByteIndexAux s c n
    else lastByteIndexAux s c n

def lastByteIndex (s : OdinString) (c : U8) : Option Nat :=
  lastByteIndexAux s c s.size

/-- Structural first index of non-empty substring `sub` in `s`. -/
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

/-! ## Exact ASCII Literal Constants -/

def sBacktick : OdinString := #[(96 : U8)]
def sDQuote : OdinString := #[(34 : U8)]
def sLParen : OdinString := #[(40 : U8)]
def sStar : OdinString := #[(42 : U8)]
def sDot : OdinString := #[(46 : U8)]
def sCommaSpace : OdinString := #[(44 : U8), (32 : U8)]
def sSpaceAsSpace : OdinString := #[(32 : U8), (65 : U8), (83 : U8), (32 : U8)]
def sSelectSpace : OdinString := #[(83 : U8), (69 : U8), (76 : U8), (69 : U8), (67 : U8), (84 : U8), (32 : U8)]
def sSpaceFromSpace : OdinString := #[(32 : U8), (70 : U8), (82 : U8), (79 : U8), (77 : U8), (32 : U8)]
def sSpaceWhereSpace : OdinString := #[(32 : U8), (87 : U8), (72 : U8), (69 : U8), (82 : U8), (69 : U8), (32 : U8)]
def sSpaceAndSpace : OdinString := #[(32 : U8), (65 : U8), (78 : U8), (68 : U8), (32 : U8)]
def sRParenAndSpace : OdinString := #[(41 : U8), (32 : U8), (65 : U8), (78 : U8), (68 : U8), (32 : U8)]
def sRowidBetween : OdinString :=
  #[(114 : U8), (111 : U8), (119 : U8), (105 : U8), (100 : U8), (32 : U8),
    (66 : U8), (69 : U8), (84 : U8), (87 : U8), (69 : U8), (69 : U8), (78 : U8), (32 : U8),
    (63 : U8), (49 : U8), (32 : U8), (65 : U8), (78 : U8), (68 : U8), (32 : U8), (63 : U8), (50 : U8)]
def sSelectStarFromSpace : OdinString := sSelectSpace ++ sStar ++ sSpaceFromSpace

/-! ## Pure Specifications for All 16 Procs -/

def quoteCharByte (d : dialect_Dialect) : U8 :=
  if d == .MYSQL then (96 : U8) else (34 : U8)

def quoteCharSpec (d : dialect_Dialect) : OdinString :=
  if d == .MYSQL then sBacktick else sDQuote

def isReservedSpec (s : OdinString) : Bool :=
  dialect_RESERVED_WORDS.contains (asciiToUpperStr s)

def isIdentStartByte (c : U8) : Bool :=
  (c >= (97 : U8) && c <= (122 : U8)) ||
  (c >= (65 : U8) && c <= (90 : U8)) ||
  c == (95 : U8)

def isIdentContByte (c : U8) : Bool :=
  isIdentStartByte c || (c >= (48 : U8) && c <= (57 : U8))

def isSafeIdentTail : List U8 → Bool
  | [] => true
  | c :: cs => isIdentContByte c && isSafeIdentTail cs

def isSafeIdentSpec (s : OdinString) : Bool :=
  match s.toList with
  | [] => false
  | c0 :: cs => isIdentStartByte c0 && isSafeIdentTail cs

def escapeQuoteBytes (q : U8) : List U8 → List U8
  | [] => []
  | c :: cs =>
    if c == q then q :: c :: escapeQuoteBytes q cs
    else c :: escapeQuoteBytes q cs

def quoteIdentAlwaysSpec (s : OdinString) (d : dialect_Dialect) : OdinString :=
  let q := quoteCharByte d
  (q :: escapeQuoteBytes q s.toList ++ [q]).toArray

def quoteIdentSpec (s : OdinString) (d : dialect_Dialect) : OdinString :=
  if isSafeIdentSpec s && !isReservedSpec s then s
  else quoteIdentAlwaysSpec s d

def splitAliasSpec (name : OdinString) : OdinString × OdinString :=
  match firstSubIndex name sSpaceAsSpace with
  | some idx => (name.extract 0 idx, name.extract (idx + 4) name.size)
  | none => (name, #[])

def concatList : List OdinString → OdinString
  | [] => #[]
  | x :: xs => x ++ concatList xs

def tcatSpec (parts : OdinSlice OdinString) : OdinString :=
  concatList parts.toList

def isAllowedTableFuncHead (head : OdinString) : Bool :=
  head == (#[(114 : U8), (101 : U8), (97 : U8), (100 : U8), (95 : U8), (112 : U8), (97 : U8), (114 : U8), (113 : U8), (117 : U8), (101 : U8), (116 : U8)] : OdinString) ||
  head == (#[(112 : U8), (97 : U8), (114 : U8), (113 : U8), (117 : U8), (101 : U8), (116 : U8), (95 : U8), (115 : U8), (99 : U8), (97 : U8), (110 : U8)] : OdinString) ||
  head == (#[(114 : U8), (101 : U8), (97 : U8), (100 : U8), (95 : U8), (99 : U8), (115 : U8), (118 : U8)] : OdinString) ||
  head == (#[(114 : U8), (101 : U8), (97 : U8), (100 : U8), (95 : U8), (99 : U8), (115 : U8), (118 : U8), (95 : U8), (97 : U8), (117 : U8), (116 : U8), (111 : U8)] : OdinString) ||
  head == (#[(114 : U8), (101 : U8), (97 : U8), (100 : U8), (95 : U8), (106 : U8), (115 : U8), (111 : U8), (110 : U8)] : OdinString) ||
  head == (#[(114 : U8), (97 : U8), (110 : U8), (103 : U8), (101 : U8)] : OdinString) ||
  head == (#[(103 : U8), (101 : U8), (110 : U8), (101 : U8), (114 : U8), (97 : U8), (116 : U8), (101 : U8), (95 : U8), (115 : U8), (101 : U8), (114 : U8), (105 : U8), (101 : U8), (115 : U8)] : OdinString) ||
  head == (#[(117 : U8), (110 : U8), (110 : U8), (101 : U8), (115 : U8), (116 : U8)] : OdinString) ||
  head == (#[(106 : U8), (115 : U8), (111 : U8), (110 : U8), (95 : U8), (101 : U8), (97 : U8), (99 : U8), (104 : U8)] : OdinString) ||
  head == (#[(106 : U8), (115 : U8), (111 : U8), (110 : U8), (95 : U8), (116 : U8), (114 : U8), (101 : U8), (101 : U8)] : OdinString) ||
  head == (#[(100 : U8), (117 : U8), (99 : U8), (107 : U8), (100 : U8), (98 : U8), (95 : U8), (116 : U8), (97 : U8), (98 : U8), (108 : U8), (101 : U8), (115 : U8)] : OdinString) ||
  head == (#[(116 : U8), (105 : U8), (110 : U8), (121 : U8), (113 : U8), (117 : U8), (101 : U8), (114 : U8), (121 : U8), (95 : U8), (115 : U8), (116 : U8), (97 : U8), (116 : U8), (117 : U8), (115 : U8)] : OdinString)

def scanTableFuncArgs (s : OdinString) (i depth : Nat) (inStr : Bool) : Bool :=
  if h : i < s.size then
    let c := s[i]
    if inStr then
      if c == (39 : U8) then
        if h2 : i + 1 < s.size then
          if s[i + 1] == (39 : U8) then
            scanTableFuncArgs s (i + 2) depth true
          else
            scanTableFuncArgs s (i + 1) depth false
        else
          scanTableFuncArgs s (i + 1) depth false
      else
        scanTableFuncArgs s (i + 1) depth true
    else if c == (39 : U8) then
      scanTableFuncArgs s (i + 1) depth true
    else if c == (59 : U8) then false
    else if c == (45 : U8) && (if h2 : i + 1 < s.size then s[i + 1] == (45 : U8) else false) then false
    else if c == (47 : U8) && (if h2 : i + 1 < s.size then s[i + 1] == (42 : U8) else false) then false
    else if c == (40 : U8) then
      scanTableFuncArgs s (i + 1) (depth + 1) false
    else if c == (41 : U8) then
      if depth == 0 then false
      else
        let depth' := depth - 1
        if depth' == 0 && i != s.size - 1 then false
        else scanTableFuncArgs s (i + 1) depth' false
    else
      scanTableFuncArgs s (i + 1) depth false
  else
    !inStr && depth == 0
termination_by s.size - i

def isSingleTableFuncSpec (s : OdinString) : Bool :=
  let trimmed := odinStringTrimSpace s
  match firstByteIndex trimmed (40 : U8) with
  | none => false
  | some lp =>
    if lp == 0 then false
    else if hlast : trimmed.size - 1 < trimmed.size then
      if trimmed[trimmed.size - 1] != (41 : U8) then false
      else
        let head0 := asciiToLowerStr (trimmed.extract 0 lp)
        let (validPrefix, head) :=
          match lastByteIndex head0 (46 : U8) with
          | none => (true, head0)
          | some dot => (isSafeIdentSpec (head0.extract 0 dot), head0.extract (dot + 1) head0.size)
        if !validPrefix then false
        else if !isAllowedTableFuncHead head then false
        else scanTableFuncArgs trimmed lp 0 false
    else false

def scanSafeColDefs (s : OdinString) (i depth : Nat) : Bool :=
  if h : i < s.size then
    let c := s[i]
    if c == (0 : U8) || c == (59 : U8) || c == (39 : U8) || c == (34 : U8) then false
    else if c == (45 : U8) && (if h2 : i + 1 < s.size then s[i + 1] == (45 : U8) else false) then false
    else if c == (47 : U8) && (if h2 : i + 1 < s.size then s[i + 1] == (42 : U8) else false) then false
    else if c == (40 : U8) then
      scanSafeColDefs s (i + 1) (depth + 1)
    else if c == (41 : U8) then
      if depth == 0 then false
      else
        let depth' := depth - 1
        if depth' == 0 && i != s.size - 1 then false
        else scanSafeColDefs s (i + 1) depth'
    else
      scanSafeColDefs s (i + 1) depth
  else
    depth == 0
termination_by s.size - i

def isSafeColDefsSpec (s : OdinString) : Bool :=
  if h : 2 ≤ s.size then
    if s[0] != (40 : U8) || s[s.size - 1] != (41 : U8) then false
    else scanSafeColDefs s 0 0
  else false

def quoteQualifiedPartSpec (p : OdinString) (d : dialect_Dialect) : OdinString :=
  if p == sStar then sStar else quoteIdentSpec p d

def joinQuotedPartsList (d : dialect_Dialect) : List OdinString → OdinString
  | [] => #[]
  | [p] => quoteQualifiedPartSpec p d
  | p :: q :: rest => quoteQualifiedPartSpec p d ++ sDot ++ joinQuotedPartsList d (q :: rest)

def quoteQualifiedSpec (s : OdinString) (d : dialect_Dialect) : OdinString :=
  if s == sStar then sStar
  else if !(firstSubIndex s sDot).isSome then quoteIdentSpec s d
  else
    let parts := odinStringSplitLoop s sDot 0 0 #[] (s.size + 1)
    joinQuotedPartsList d parts.toList

def quoteTableSpec (s : OdinString) (d : dialect_Dialect) : OdinString :=
  let (body, alias) := splitAliasSpec s
  if isSingleTableFuncSpec body then
    if alias == #[] then
      body
    else
      match firstByteIndex alias (40 : U8) with
      | some i =>
        let tail := alias.extract i alias.size
        if isSafeColDefsSpec tail then
          let alias' := odinStringTrimSpace (alias.extract 0 i)
          body ++ sSpaceAsSpace ++ quoteIdentSpec alias' d ++ tail
        else
          body ++ sSpaceAsSpace ++ quoteIdentSpec alias d
      | none =>
        body ++ sSpaceAsSpace ++ quoteIdentSpec alias d
  else
    if alias == #[] then
      quoteQualifiedSpec body d
    else
      quoteQualifiedSpec body d ++ sSpaceAsSpace ++ quoteIdentSpec alias d

def joinQuotedColsList : List OdinString → OdinString
  | [] => #[]
  | [x] => quoteIdentSpec x .SQLITE
  | x :: y :: rest => quoteIdentSpec x .SQLITE ++ sCommaSpace ++ joinQuotedColsList (y :: rest)

def pullColsSpec (pulled : OdinSlice OdinString) : OdinString :=
  if pulled.size == 0 then sStar else joinQuotedColsList pulled.toList

def pullFromSpec (table alias : OdinString) : OdinString :=
  let base := quoteTableSpec table .SQLITE
  let table_alias := (splitAliasSpec table).2
  let a := odinStringTrimSpace alias
  if a != #[] && a != table && table_alias == #[] then
    base ++ sSpaceAsSpace ++ quoteIdentSpec a .SQLITE
  else
    base

def pullQueryWhereSpec (pulled : OdinSlice OdinString) (table alias predicate : OdinString) : OdinString :=
  let cols := pullColsSpec pulled
  let from_ := pullFromSpec table alias
  let pred := odinStringTrimSpace predicate
  if pred.size == 0 then
    sSelectSpace ++ cols ++ sSpaceFromSpace ++ from_
  else
    sSelectSpace ++ cols ++ sSpaceFromSpace ++ from_ ++ sSpaceWhereSpace ++ pred

def pullQueryRangeSpec (pulled : OdinSlice OdinString) (table alias narrow : OdinString) : OdinString :=
  let n := odinStringTrimSpace narrow
  let pred := if n.size == 0 then sRowidBetween else sLParen ++ n ++ sRParenAndSpace ++ sRowidBetween
  pullQueryWhereSpec pulled table alias pred

/-- Exact size budget needed so every intermediate `odinStringConcatenate` / `sliceLen` stays ≤ `i64MaxInt`. -/
def pullWhereSizeBudget (pulled : OdinSlice OdinString) (table alias predicate : OdinString) : Nat :=
  (pullColsSpec pulled).size + 3 * table.size + 2 * alias.size + predicate.size + 64

/-! ## Concrete ASCII Test & Bug Counterexample Witnesses -/

-- Golden witnesses
-- 'id'
def wId : OdinString := #[(105 : U8), (100 : U8)]
-- 'select'
def wSelect : OdinString := #[(115 : U8), (101 : U8), (108 : U8), (101 : U8), (99 : U8), (116 : U8)]
-- 'order'
def wOrder : OdinString := #[(111 : U8), (114 : U8), (100 : U8), (101 : U8), (114 : U8)]
-- 'from'
def wFrom : OdinString := #[(102 : U8), (114 : U8), (111 : U8), (109 : U8)]
-- 'f'
def wF : OdinString := #[(102 : U8)]
-- 't'
def wT : OdinString := #[(116 : U8)]
-- 'u'
def wU : OdinString := #[(117 : U8)]
-- 'id > 10'
def wPredGt10 : OdinString := #[(105 : U8), (100 : U8), (32 : U8), (62 : U8), (32 : U8), (49 : U8), (48 : U8)]
-- 'SELECT id, "select", "order" FROM "from" AS f WHERE id > 10'
def wGoldenWhere : OdinString := #[(83 : U8), (69 : U8), (76 : U8), (69 : U8), (67 : U8), (84 : U8), (32 : U8), (105 : U8), (100 : U8), (44 : U8), (32 : U8), (34 : U8), (115 : U8), (101 : U8), (108 : U8), (101 : U8), (99 : U8), (116 : U8), (34 : U8), (44 : U8), (32 : U8), (34 : U8), (111 : U8), (114 : U8), (100 : U8), (101 : U8), (114 : U8), (34 : U8), (32 : U8), (70 : U8), (82 : U8), (79 : U8), (77 : U8), (32 : U8), (34 : U8), (102 : U8), (114 : U8), (111 : U8), (109 : U8), (34 : U8), (32 : U8), (65 : U8), (83 : U8), (32 : U8), (102 : U8), (32 : U8), (87 : U8), (72 : U8), (69 : U8), (82 : U8), (69 : U8), (32 : U8), (105 : U8), (100 : U8), (32 : U8), (62 : U8), (32 : U8), (49 : U8), (48 : U8)]
-- 'SELECT * FROM t'
def wGoldenStar : OdinString := #[(83 : U8), (69 : U8), (76 : U8), (69 : U8), (67 : U8), (84 : U8), (32 : U8), (42 : U8), (32 : U8), (70 : U8), (82 : U8), (79 : U8), (77 : U8), (32 : U8), (116 : U8)]
-- 'SELECT id FROM t WHERE rowid BETWEEN ?1 AND ?2'
def wGoldenRangeEmpty : OdinString := #[(83 : U8), (69 : U8), (76 : U8), (69 : U8), (67 : U8), (84 : U8), (32 : U8), (105 : U8), (100 : U8), (32 : U8), (70 : U8), (82 : U8), (79 : U8), (77 : U8), (32 : U8), (116 : U8), (32 : U8), (87 : U8), (72 : U8), (69 : U8), (82 : U8), (69 : U8), (32 : U8), (114 : U8), (111 : U8), (119 : U8), (105 : U8), (100 : U8), (32 : U8), (66 : U8), (69 : U8), (84 : U8), (87 : U8), (69 : U8), (69 : U8), (78 : U8), (32 : U8), (63 : U8), (49 : U8), (32 : U8), (65 : U8), (78 : U8), (68 : U8), (32 : U8), (63 : U8), (50 : U8)]
-- 'read_csv("a.csv") AS from (id INT)'
def wTableFuncAlias : OdinString := #[(114 : U8), (101 : U8), (97 : U8), (100 : U8), (95 : U8), (99 : U8), (115 : U8), (118 : U8), (40 : U8), (34 : U8), (97 : U8), (46 : U8), (99 : U8), (115 : U8), (118 : U8), (34 : U8), (41 : U8), (32 : U8), (65 : U8), (83 : U8), (32 : U8), (102 : U8), (114 : U8), (111 : U8), (109 : U8), (32 : U8), (40 : U8), (105 : U8), (100 : U8), (32 : U8), (73 : U8), (78 : U8), (84 : U8), (41 : U8)]
-- 'read_csv("a.csv") AS "from"(id INT)'
def wTableFuncAliasOut : OdinString := #[(114 : U8), (101 : U8), (97 : U8), (100 : U8), (95 : U8), (99 : U8), (115 : U8), (118 : U8), (40 : U8), (34 : U8), (97 : U8), (46 : U8), (99 : U8), (115 : U8), (118 : U8), (34 : U8), (41 : U8), (32 : U8), (65 : U8), (83 : U8), (32 : U8), (34 : U8), (102 : U8), (114 : U8), (111 : U8), (109 : U8), (34 : U8), (40 : U8), (105 : U8), (100 : U8), (32 : U8), (73 : U8), (78 : U8), (84 : U8), (41 : U8)]
-- '"select"'
def wSelectQuotedSqlite : OdinString := #[(34 : U8), (115 : U8), (101 : U8), (108 : U8), (101 : U8), (99 : U8), (116 : U8), (34 : U8)]
-- '`select`'
def wSelectQuotedMysql : OdinString := #[(96 : U8), (115 : U8), (101 : U8), (108 : U8), (101 : U8), (99 : U8), (116 : U8), (96 : U8)]

-- Fix 1: OR/AND precedence fix in `pull_query_range` (`columns.odin`)
-- 'a = 1 OR b = 2'
def wOrNarrow : OdinString := #[(97 : U8), (32 : U8), (61 : U8), (32 : U8), (49 : U8), (32 : U8), (79 : U8), (82 : U8), (32 : U8), (98 : U8), (32 : U8), (61 : U8), (32 : U8), (50 : U8)]
-- 'SELECT id FROM t WHERE (a = 1 OR b = 2) AND rowid BETWEEN ?1 AND ?2'
def wOrRangeFixed : OdinString := #[(83 : U8), (69 : U8), (76 : U8), (69 : U8), (67 : U8), (84 : U8), (32 : U8), (105 : U8), (100 : U8), (32 : U8), (70 : U8), (82 : U8), (79 : U8), (77 : U8), (32 : U8), (116 : U8), (32 : U8), (87 : U8), (72 : U8), (69 : U8), (82 : U8), (69 : U8), (32 : U8), (40 : U8), (97 : U8), (32 : U8), (61 : U8), (32 : U8), (49 : U8), (32 : U8), (79 : U8), (82 : U8), (32 : U8), (98 : U8), (32 : U8), (61 : U8), (32 : U8), (50 : U8), (41 : U8), (32 : U8), (65 : U8), (78 : U8), (68 : U8), (32 : U8), (114 : U8), (111 : U8), (119 : U8), (105 : U8), (100 : U8), (32 : U8), (66 : U8), (69 : U8), (84 : U8), (87 : U8), (69 : U8), (69 : U8), (78 : U8), (32 : U8), (63 : U8), (49 : U8), (32 : U8), (65 : U8), (78 : U8), (68 : U8), (32 : U8), (63 : U8), (50 : U8)]

-- Fix 2: No double `AS` clause in `pull_query_where` (`columns.odin`)
-- 'users AS u'
def wUsersAsU : OdinString := #[(117 : U8), (115 : U8), (101 : U8), (114 : U8), (115 : U8), (32 : U8), (65 : U8), (83 : U8), (32 : U8), (117 : U8)]
-- 'SELECT * FROM users AS u'
def wNoDoubleAsFixed : OdinString := #[(83 : U8), (69 : U8), (76 : U8), (69 : U8), (67 : U8), (84 : U8), (32 : U8), (42 : U8), (32 : U8), (70 : U8), (82 : U8), (79 : U8), (77 : U8), (32 : U8), (117 : U8), (115 : U8), (101 : U8), (114 : U8), (115 : U8), (32 : U8), (65 : U8), (83 : U8), (32 : U8), (117 : U8)]

-- Bug 3: Unquoted special identifiers, SQL injection & missing SQLite reserved words (`dialect.odin:48-52`)
-- 'my col'
def wSpaceCol : OdinString := #[(109 : U8), (121 : U8), (32 : U8), (99 : U8), (111 : U8), (108 : U8)]
-- 'user-id'
def wHyphenCol : OdinString := #[(117 : U8), (115 : U8), (101 : U8), (114 : U8), (45 : U8), (105 : U8), (100 : U8)]
-- 'a"b'
def wQuoteCol : OdinString := #[(97 : U8), (34 : U8), (98 : U8)]
-- 'x; DROP TABLE t--'
def wSqliCol : OdinString := #[(120 : U8), (59 : U8), (32 : U8), (68 : U8), (82 : U8), (79 : U8), (80 : U8), (32 : U8), (84 : U8), (65 : U8), (66 : U8), (76 : U8), (69 : U8), (32 : U8), (116 : U8), (45 : U8), (45 : U8)]
-- 'unique'
def wUnique : OdinString := #[(117 : U8), (110 : U8), (105 : U8), (113 : U8), (117 : U8), (101 : U8)]
-- 'using'
def wUsing : OdinString := #[(117 : U8), (115 : U8), (105 : U8), (110 : U8), (103 : U8)]
-- 'transaction'
def wTransaction : OdinString := #[(116 : U8), (114 : U8), (97 : U8), (110 : U8), (115 : U8), (97 : U8), (99 : U8), (116 : U8), (105 : U8), (111 : U8), (110 : U8)]
-- 'returning'
def wReturning : OdinString := #[(114 : U8), (101 : U8), (116 : U8), (117 : U8), (114 : U8), (110 : U8), (105 : U8), (110 : U8), (103 : U8)]
-- 'window'
def wWindow : OdinString := #[(119 : U8), (105 : U8), (110 : U8), (100 : U8), (111 : U8), (119 : U8)]
-- 'SELECT x; DROP TABLE t-- FROM t'
def wSqliQuery : OdinString := #[(83 : U8), (69 : U8), (76 : U8), (69 : U8), (67 : U8), (84 : U8), (32 : U8), (120 : U8), (59 : U8), (32 : U8), (68 : U8), (82 : U8), (79 : U8), (80 : U8), (32 : U8), (84 : U8), (65 : U8), (66 : U8), (76 : U8), (69 : U8), (32 : U8), (116 : U8), (45 : U8), (45 : U8), (32 : U8), (70 : U8), (82 : U8), (79 : U8), (77 : U8), (32 : U8), (116 : U8)]

-- Bug 4: Parenthesis / table-function quoting bypass in `renderer.quote_table` (`shared.odin:61`)
-- 'select(1)'
def wParenTable : OdinString := #[(115 : U8), (101 : U8), (108 : U8), (101 : U8), (99 : U8), (116 : U8), (40 : U8), (49 : U8), (41 : U8)]
-- 't; DROP TABLE x(--'
def wParenSqliTable : OdinString := #[(116 : U8), (59 : U8), (32 : U8), (68 : U8), (82 : U8), (79 : U8), (80 : U8), (32 : U8), (84 : U8), (65 : U8), (66 : U8), (76 : U8), (69 : U8), (32 : U8), (120 : U8), (40 : U8), (45 : U8), (45 : U8)]
-- 'SELECT * FROM t; DROP TABLE x(--'
def wParenTableSql : OdinString := #[(83 : U8), (69 : U8), (76 : U8), (69 : U8), (67 : U8), (84 : U8), (32 : U8), (42 : U8), (32 : U8), (70 : U8), (82 : U8), (79 : U8), (77 : U8), (32 : U8), (116 : U8), (59 : U8), (32 : U8), (68 : U8), (82 : U8), (79 : U8), (80 : U8), (32 : U8), (84 : U8), (65 : U8), (66 : U8), (76 : U8), (69 : U8), (32 : U8), (120 : U8), (40 : U8), (45 : U8), (45 : U8)]

-- Bug 5: Whitespace-only alias and predicate accepted without trimming (`columns.odin:47-51`)
-- '   '
def wThreeSpaces : OdinString := #[(32 : U8), (32 : U8), (32 : U8)]
-- 'SELECT * FROM t AS    '
def wBlankAliasSql : OdinString := #[(83 : U8), (69 : U8), (76 : U8), (69 : U8), (67 : U8), (84 : U8), (32 : U8), (42 : U8), (32 : U8), (70 : U8), (82 : U8), (79 : U8), (77 : U8), (32 : U8), (116 : U8), (32 : U8), (65 : U8), (83 : U8), (32 : U8), (32 : U8), (32 : U8), (32 : U8)]
-- 'SELECT * FROM t WHERE    '
def wBlankPredSql : OdinString := #[(83 : U8), (69 : U8), (76 : U8), (69 : U8), (67 : U8), (84 : U8), (32 : U8), (42 : U8), (32 : U8), (70 : U8), (82 : U8), (79 : U8), (77 : U8), (32 : U8), (116 : U8), (32 : U8), (87 : U8), (72 : U8), (69 : U8), (82 : U8), (69 : U8), (32 : U8), (32 : U8), (32 : U8), (32 : U8)]

-- Bug 6: Case-sensitive `" AS "` split bug in `uop.split_alias` (`uop/types.odin:55`)
-- 'users as select'
def wLowerAs : OdinString := #[(117 : U8), (115 : U8), (101 : U8), (114 : U8), (115 : U8), (32 : U8), (97 : U8), (115 : U8), (32 : U8), (115 : U8), (101 : U8), (108 : U8), (101 : U8), (99 : U8), (116 : U8)]

-- Bug 7: Positional `?1` parameter collision in `pull_query_range` (`columns.odin:31-32`)
-- 'x = ?1'
def wParamNarrow : OdinString := #[(120 : U8), (32 : U8), (61 : U8), (32 : U8), (63 : U8), (49 : U8)]
-- 'SELECT id FROM t WHERE x = ?1 AND rowid BETWEEN ?1 AND ?2'
def wParamCollisionSql : OdinString := #[(83 : U8), (69 : U8), (76 : U8), (69 : U8), (67 : U8), (84 : U8), (32 : U8), (105 : U8), (100 : U8), (32 : U8), (70 : U8), (82 : U8), (79 : U8), (77 : U8), (32 : U8), (116 : U8), (32 : U8), (87 : U8), (72 : U8), (69 : U8), (82 : U8), (69 : U8), (32 : U8), (120 : U8), (32 : U8), (61 : U8), (32 : U8), (63 : U8), (49 : U8), (32 : U8), (65 : U8), (78 : U8), (68 : U8), (32 : U8), (114 : U8), (111 : U8), (119 : U8), (105 : U8), (100 : U8), (32 : U8), (66 : U8), (69 : U8), (84 : U8), (87 : U8), (69 : U8), (69 : U8), (78 : U8), (32 : U8), (63 : U8), (49 : U8), (32 : U8), (65 : U8), (78 : U8), (68 : U8), (32 : U8), (63 : U8), (50 : U8)]

-- Fix 4 & 5: Hardened quoting witnesses for live TinyQuery (`dialect.quote_ident` + `renderer.quote_table`)
-- '"my col"'
def wSpaceColQuoted : OdinString := sDQuote ++ wSpaceCol ++ sDQuote
-- '"a""b"'
def wQuoteColQuoted : OdinString := #[(34 : U8), (97 : U8), (34 : U8), (34 : U8), (98 : U8), (34 : U8)]
-- '"x; DROP TABLE t--"'
def wSqliColQuoted : OdinString := sDQuote ++ wSqliCol ++ sDQuote
-- '"select(1)"'
def wParenTableQuoted : OdinString := sDQuote ++ wParenTable ++ sDQuote
-- '"t; DROP TABLE x(--"'
def wParenSqliTableQuoted : OdinString := sDQuote ++ wParenSqliTable ++ sDQuote

end TinyQueryVerified.Stage23SqlitePullSpec
