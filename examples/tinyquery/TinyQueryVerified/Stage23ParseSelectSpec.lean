import LeadinTrusted.Semantics
import TinyQueryVerified.Stage23ParseSelectCaptured

open LeadinTrusted
open TinyQueryVerified.Stage23ParseSelectCaptured

namespace TinyQueryVerified.Stage23ParseSelectSpec

/-- ASCII-only byte-string predicate (`< 128`). -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Pure ASCII case-insensitive equality matching `odinStringEqualFold` on ASCII inputs. -/
def asciiEqualFold (u v : OdinString) : Bool :=
  u.size == v.size && odinAsciiEqualFoldAux u v 0 u.size

/-- Pure ASCII uppercase conversion matching `odinStringToUpper` on ASCII inputs. -/
def asciiToUpperStr (s : OdinString) : OdinString :=
  (s.toList.map odinAsciiToUpper).toArray

/-- Kernel-fast list-based byte slice extraction (provably equal to `Array.extract`). -/
def extractBytes (s : OdinString) (lo hi : Nat) : OdinString :=
  ((s.toList.drop lo).take (hi - lo)).toArray

/-- Pure suffix-match specification for `core:strings.has_suffix`. -/
def hasSuffixSpec (s suffix : OdinString) : Bool :=
  if s.size ≥ suffix.size then
    extractBytes s (s.size - suffix.size) s.size == suffix
  else
    false

/-- Pure structurally-recursive first-byte-index specification for `strings.index_byte`. -/
def firstByteIndexAux (s : OdinString) (c : U8) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h == c then some i
      else firstByteIndexAux s c (i + 1) rem
    else none

def firstByteIndex (s : OdinString) (c : U8) : Option Nat :=
  firstByteIndexAux s c 0 s.size

/-- Pure first-substring-index specification for `strings.index`. -/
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

-- Canonical SQL keyword / suffix byte strings.
def sNullsFirst   : OdinString := #[78, 85, 76, 76, 83, 32, 70, 73, 82, 83, 84]      -- "NULLS FIRST"
def sNullsLast    : OdinString := #[78, 85, 76, 76, 83, 32, 76, 65, 83, 84]          -- "NULLS LAST"
def sSpNullsFirst : OdinString := #[32, 78, 85, 76, 76, 83, 32, 70, 73, 82, 83, 84]  -- " NULLS FIRST"
def sSpNullsLast  : OdinString := #[32, 78, 85, 76, 76, 83, 32, 76, 65, 83, 84]      -- " NULLS LAST"
def sSpDesc       : OdinString := #[32, 68, 69, 83, 67]                              -- " DESC"
def sSpAsc        : OdinString := #[32, 65, 83, 67]                                  -- " ASC"
def sFirst        : OdinString := #[70, 73, 82, 83, 84]                              -- "FIRST"
def sLast         : OdinString := #[76, 65, 83, 84]                                  -- "LAST"
def sDesc         : OdinString := #[68, 69, 83, 67]                                  -- "DESC"
def sAsc          : OdinString := #[65, 83, 67]                                      -- "ASC"

def sCOUNT        : OdinString := #[67, 79, 85, 78, 84]
def sSUM          : OdinString := #[83, 85, 77]
def sMIN          : OdinString := #[77, 73, 78]
def sMAX          : OdinString := #[77, 65, 88]
def sAVG          : OdinString := #[65, 86, 71]
def sLParen       : OdinString := #[40]
def sRParen       : OdinString := #[41]

def isOrderSepByte (b : U8) : Bool :=
  b == (32 : U8) || b == (9 : U8) || b == (10 : U8) || b == (13 : U8)

/-- Pure case-insensitive suffix trim matching patched `split_order_parts__trim_ci`. -/
def trimCiSpec (body tail : OdinString) : OdinString × Bool :=
  if hgt : body.size > tail.size then
    if asciiEqualFold (extractBytes body (body.size - tail.size) body.size) tail then
      let sep := body[body.size - tail.size - 1]'(by omega)
      if isOrderSepByte sep then
        let head := odinStringTrimRightSpace (extractBytes body 0 (body.size - tail.size))
        if (odinStringTrimSpace head).size > 0 then (head, true)
        else (body, false)
      else (body, false)
    else (body, false)
  else (body, false)

/-- Pure specification of patched `shared.odin:split_order_parts` on ASCII inputs. -/
def expectedSplitOrderParts (s : OdinString) : OdinString × OdinString × OdinString :=
  let s0 := odinStringTrimRightSpace s
  let (col1, nulls) :=
    let (b, ok) := trimCiSpec s0 sNullsFirst
    if ok then (b, sFirst)
    else
      let (b2, ok2) := trimCiSpec s0 sNullsLast
      if ok2 then (b2, sLast)
      else (s0, #[])
  let (col2, dir) :=
    let (b, ok) := trimCiSpec col1 sDesc
    if ok then (b, sDesc)
    else
      let (b2, ok2) := trimCiSpec col1 sAsc
      if ok2 then (b2, sAsc)
      else (col1, #[])
  (col2, dir, nulls)

/-- Pure specification of `parse_select.odin:split_order_suffix` on ASCII inputs. -/
def expectedSplitOrderSuffix (entry : OdinString) : OdinString × OdinString :=
  let (body, _, _) := expectedSplitOrderParts entry
  (body, extractBytes entry body.size entry.size)

/-- True iff `s` ends case-insensitively with any recognized order suffix token. -/
def hasOrderSuffix (s : OdinString) : Bool :=
  (trimCiSpec s sNullsFirst).2 || (trimCiSpec s sNullsLast).2 ||
  (trimCiSpec s sDesc).2 || (trimCiSpec s sAsc).2

/-- Identifier start byte `[A-Za-z_]` for patched `parse_select.odin:simple_column`. -/
def isIdentStartByte (c : U8) : Bool :=
  (c >= 97 && c <= 122) || (c >= 65 && c <= 90) || c == 95

/-- ASCII digit byte `[0-9]`. -/
def isIdentDigitByte (c : U8) : Bool :=
  c >= 48 && c <= 57

/-- Segment-aware dot-separated SQL identifier automaton matching patched `simple_column`. -/
def simpleColList : Bool → List U8 → Bool
  | seg_start, [] => !seg_start
  | seg_start, c :: rest =>
    if c == (46 : U8) then
      if seg_start || rest.isEmpty then false
      else simpleColList true rest
    else if seg_start then
      if isIdentStartByte c then simpleColList false rest
      else false
    else
      if isIdentStartByte c || isIdentDigitByte c then simpleColList false rest
      else false

/-- Pure specification of patched `parse_select.odin:simple_column`. -/
def expectedSimpleColumn (s : OdinString) : Bool :=
  s.size != 0 && simpleColList true s.toList

/-- Balanced parenthesis scanner for patched `parser_agg_call`. -/
def aggParenScanAux (t : OdinString) (cur : Nat) : Nat → Nat → Option Nat
  | 0, depth => some depth
  | rem + 1, depth =>
    if h : cur < t.size then
      if t[cur]'h == (40 : U8) then
        aggParenScanAux t (cur + 1) rem (depth + 1)
      else if t[cur]'h == (41 : U8) then
        if depth ≤ 1 then none
        else aggParenScanAux t (cur + 1) rem (depth - 1)
      else
        aggParenScanAux t (cur + 1) rem depth
    else
      some depth

/-- Pure specification of `parse_expr.odin:is_aggregate_name` on ASCII inputs. -/
def expectedIsAggregateName (name : OdinString) : Bool :=
  asciiEqualFold name sCOUNT || asciiEqualFold name sSUM ||
  asciiEqualFold name sMIN || asciiEqualFold name sMAX ||
  asciiEqualFold name sAVG

/-- Pure specification of patched `parse_select.odin:parser_agg_call` on ASCII inputs. -/
def expectedParserAggCall (text : OdinString) : Bool :=
  let t := odinStringTrimSpace text
  match firstByteIndex t (40 : U8) with
  | some lp =>
    if lp > 0 && hasSuffixSpec t sRParen && expectedIsAggregateName (odinStringTrimSpace (extractBytes t 0 lp)) then
      if (odinStringTrimSpace (extractBytes t (lp + 1) (t.size - 1))).size == 0 then false
      else aggParenScanAux t (lp + 1) (t.size - 1 - (lp + 1)) 1 == some 1
    else false
  | none => false

/-- Byte predicate for `shared.odin:is_all_digits`. -/
def isDigitByte (c : U8) : Bool :=
  !(c < 48) && !(c > 57)

/-- Pure specification of `shared.odin:is_all_digits`. -/
def expectedIsAllDigits (s : OdinString) : Bool :=
  s.size != 0 && s.toList.all isDigitByte

/-- Pure specification of `parse_select.odin:window_keyword` on ASCII inputs. -/
def expectedWindowKeyword (s : OdinString) : Bool :=
  let u := asciiToUpperStr s
  u == #[80, 65, 82, 84, 73, 84, 73, 79, 78] ||   -- PARTITION
  u == #[66, 89] ||                                -- BY
  u == #[79, 82, 68, 69, 82] ||                    -- ORDER
  u == #[65, 83, 67] ||                            -- ASC
  u == #[68, 69, 83, 67] ||                        -- DESC
  u == #[82, 79, 87, 83] ||                        -- ROWS
  u == #[82, 65, 78, 71, 69] ||                    -- RANGE
  u == #[71, 82, 79, 85, 80, 83] ||                -- GROUPS
  u == #[66, 69, 84, 87, 69, 69, 78] ||            -- BETWEEN
  u == #[85, 78, 66, 79, 85, 78, 68, 69, 68] ||    -- UNBOUNDED
  u == #[80, 82, 69, 67, 69, 68, 73, 78, 71] ||    -- PRECEDING
  u == #[70, 79, 76, 76, 79, 87, 73, 78, 71] ||    -- FOLLOWING
  u == #[67, 85, 82, 82, 69, 78, 84] ||            -- CURRENT
  u == #[82, 79, 87] ||                            -- ROW
  u == #[78, 85, 76, 76, 83] ||                    -- NULLS
  u == #[70, 73, 82, 83, 84] ||                    -- FIRST
  u == #[76, 65, 83, 84]                           -- LAST

/-- Pure specification of patched `shared.odin:window_for` (case-insensitive on ASCII). -/
def expectedWindowForList (col : OdinString) : List Window_Def → Window_Def × Bool
  | [] => ({}, false)
  | w :: ws => if asciiEqualFold w.alias col then (w, true) else expectedWindowForList col ws

def expectedWindowFor (windows : OdinSlice Window_Def) (col : OdinString) : Window_Def × Bool :=
  expectedWindowForList col windows.toList

-- Canonical function name byte strings for `shared.odin:func_name`.
def sLENGTH          : OdinString := #[76, 69, 78, 71, 84, 72]
def sSTRLEN          : OdinString := #[83, 84, 82, 76, 69, 78]
def sCHAR_LENGTH     : OdinString := #[67, 72, 65, 82, 95, 76, 69, 78, 71, 84, 72]
def sLengthUTF8      : OdinString := #[108, 101, 110, 103, 116, 104, 85, 84, 70, 56]
def sSUBSTR          : OdinString := #[83, 85, 66, 83, 84, 82]
def sSUBSTRING       : OdinString := #[83, 85, 66, 83, 84, 82, 73, 78, 71]
def sSubstringUTF8   : OdinString := #[115, 117, 98, 115, 116, 114, 105, 110, 103, 85, 84, 70, 56]
def sJSON_OBJECT     : OdinString := #[74, 83, 79, 78, 95, 79, 66, 74, 69, 67, 84]
def sJsonBuildObject : OdinString := #[106, 115, 111, 110, 95, 98, 117, 105, 108, 100, 95, 111, 98, 106, 101, 99, 116]
def sJSON_ARRAY      : OdinString := #[74, 83, 79, 78, 95, 65, 82, 82, 65, 89]
def sJsonBuildArray  : OdinString := #[106, 115, 111, 110, 95, 98, 117, 105, 108, 100, 95, 97, 114, 114, 97, 121]
def sJSON_AGG        : OdinString := #[74, 83, 79, 78, 95, 65, 71, 71]
def sJsonGroupArray  : OdinString := #[106, 115, 111, 110, 95, 103, 114, 111, 117, 112, 95, 97, 114, 114, 97, 121]
def sJSON_ARRAYAGG   : OdinString := #[74, 83, 79, 78, 95, 65, 82, 82, 65, 89, 65, 71, 71]

/-- Pure specification of `shared.odin:func_name` on ASCII inputs. -/
def expectedFuncName (name : OdinString) (d : dialect_Dialect) : OdinString :=
  let u := asciiToUpperStr name
  if u == sLENGTH || u == sSTRLEN then
    match d with
    | .SQLITE | .POSTGRES => sLENGTH
    | .MYSQL => sCHAR_LENGTH
    | .CLICKHOUSE => sLengthUTF8
    | .DUCKDB => name
  else if u == sSUBSTR || u == sSUBSTRING then
    match d with
    | .CLICKHOUSE => sSubstringUTF8
    | _ => name
  else if u == sJSON_OBJECT then
    match d with
    | .POSTGRES => sJsonBuildObject
    | _ => name
  else if u == sJSON_ARRAY then
    match d with
    | .POSTGRES => sJsonBuildArray
    | _ => name
  else if u == sJSON_AGG then
    match d with
    | .SQLITE | .DUCKDB => sJsonGroupArray
    | .MYSQL => sJSON_ARRAYAGG
    | _ => name
  else
    name

/-- Pure specification of `shared.odin:call_text_name` on ASCII inputs. -/
def expectedCallTextName (text : OdinString) (d : dialect_Dialect) : OdinString :=
  match firstSubIndex text sLParen with
  | none => text
  | some lp =>
    if lp == 0 then text
    else
      let prefix_ := extractBytes text 0 lp
      let mapped := expectedFuncName prefix_ d
      if mapped == prefix_ then text
      else mapped ++ extractBytes text lp text.size

/-- Pure specification of `shared.odin:binary_op`. -/
def expectedBinaryOp : uop_Expr_Kind → OdinString
  | .EQ        => #[61]
  | .NE        => #[33, 61]
  | .LT        => #[60]
  | .GT        => #[62]
  | .LE        => #[60, 61]
  | .GE        => #[62, 61]
  | .LIKE      => #[76, 73, 75, 69]
  | .NOT_LIKE  => #[78, 79, 84, 32, 76, 73, 75, 69]
  | .ADD       => #[43]
  | .SUB       => #[45]
  | .MUL       => #[42]
  | .DIV       => #[47]
  | .ILIKE     => #[73, 76, 73, 75, 69]
  | .NOT_ILIKE => #[78, 79, 84, 32, 73, 76, 73, 75, 69]
  | _          => #[63]

-- Concrete ASCII witnesses for positive cases and real bugs in `parse_select.odin` & `shared.odin`.
def strX                  : OdinString := #[120]                                                                          -- "x"
def strXSp                : OdinString := #[120, 32]                                                                      -- "x "
def strXDescNullsFirstLo  : OdinString := #[120, 32, 100, 101, 115, 99, 32, 110, 117, 108, 108, 115, 32, 102, 105, 114, 115, 116] -- "x desc nulls first"
def strDescNullsFirstLo   : OdinString := #[32, 100, 101, 115, 99, 32, 110, 117, 108, 108, 115, 32, 102, 105, 114, 115, 116]      -- " desc nulls first"
def strXAscNullsLastMix   : OdinString := #[120, 32, 65, 115, 99, 32, 78, 117, 108, 108, 115, 32, 76, 97, 115, 116]       -- "x Asc Nulls Last"
def strAscNullsLastMix    : OdinString := #[32, 65, 115, 99, 32, 78, 117, 108, 108, 115, 32, 76, 97, 115, 116]            -- " Asc Nulls Last"
def strXDescTrailSp       : OdinString := #[120, 32, 68, 69, 83, 67, 32]                                                  -- "x DESC "
def strXDoubleSpDesc      : OdinString := #[120, 32, 32, 68, 69, 83, 67]                                                  -- "x  DESC"
def strXNulls2SpFirst     : OdinString := #[120, 32, 78, 85, 76, 76, 83, 32, 32, 70, 73, 82, 83, 84]                      -- "x NULLS  FIRST"
def strXTabDesc           : OdinString := #[120, 9, 68, 69, 83, 67]                                                       -- "x\tDESC"
def strSpAscNullsLast     : OdinString := #[32, 65, 83, 67, 32, 78, 85, 76, 76, 83, 32, 76, 65, 83, 84]                   -- " ASC NULLS LAST"
def strXAscDesc           : OdinString := #[120, 32, 65, 83, 67, 32, 68, 69, 83, 67]                                      -- "x ASC DESC"
def strXAsc               : OdinString := #[120, 32, 65, 83, 67]                                                          -- "x ASC"
def strXNullsFirstDesc    : OdinString := #[120, 32, 78, 85, 76, 76, 83, 32, 70, 73, 82, 83, 84, 32, 68, 69, 83, 67]      -- "x NULLS FIRST DESC"
def strXNullsFirst        : OdinString := #[120, 32, 78, 85, 76, 76, 83, 32, 70, 73, 82, 83, 84]                          -- "x NULLS FIRST"

def strDot                : OdinString := #[46]                                                                           -- "."
def strDotDot             : OdinString := #[46, 46]                                                                       -- ".."
def strADotDotB           : OdinString := #[97, 46, 46, 98]                                                               -- "a..b"
def strDotA               : OdinString := #[46, 97]                                                                       -- ".a"
def strADot               : OdinString := #[97, 46]                                                                       -- "a."
def str123                : OdinString := #[49, 50, 51]                                                                   -- "123"
def str314                : OdinString := #[51, 46, 49, 52]                                                               -- "3.14"

def strCompoundAgg        : OdinString := #[67, 79, 85, 78, 84, 40, 97, 41, 32, 43, 32, 83, 85, 77, 40, 98, 41]           -- "COUNT(a) + SUM(b)"
def strCountEmpty         : OdinString := #[67, 79, 85, 78, 84, 40, 41]                                                   -- "COUNT()"
def strLeadSpCount        : OdinString := #[32, 67, 79, 85, 78, 84, 40, 120, 41]                                          -- " COUNT(x)"
def strInnerSpCount       : OdinString := #[67, 79, 85, 78, 84, 32, 40, 120, 41]                                          -- "COUNT (x)"
def strTrailSpCount       : OdinString := #[67, 79, 85, 78, 84, 40, 120, 41, 32]                                          -- "COUNT(x) "

def strEXCLUDE            : OdinString := #[69, 88, 67, 76, 85, 68, 69]                                                   -- "EXCLUDE"
def strTIES               : OdinString := #[84, 73, 69, 83]                                                               -- "TIES"
def strOTHERS             : OdinString := #[79, 84, 72, 69, 82, 83]                                                       -- "OTHERS"
def strNO                 : OdinString := #[78, 79]                                                                       -- "NO"

def strRN                 : OdinString := #[82, 78]                                                                       -- "RN"
def strRnLo               : OdinString := #[114, 110]                                                                     -- "rn"
def winRN                 : Window_Def := { fn := #[82, 79, 87, 95, 78, 85, 77, 66, 69, 82, 40, 41], spec := #[], alias := strRN, refs := #[] }

def strLeadSpLengthX      : OdinString := #[32, 76, 69, 78, 71, 84, 72, 40, 120, 41]                                      -- " LENGTH(x)"
def strStrlenX            : OdinString := #[83, 84, 82, 76, 69, 78, 40, 120, 41]                                          -- "STRLEN(x)"

end TinyQueryVerified.Stage23ParseSelectSpec
