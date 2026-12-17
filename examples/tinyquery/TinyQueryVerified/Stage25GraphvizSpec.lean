import LeadinTrusted.Semantics
import TinyQueryVerified.Stage25GraphvizCaptured

open LeadinTrusted
open TinyQueryVerified.Stage25GraphvizCaptured

namespace TinyQueryVerified.Stage25GraphvizSpec

def sEq : OdinString := #[61] -- "="
def sNe : OdinString := #[33, 61] -- "!="
def sLt : OdinString := #[60] -- "<"
def sLe : OdinString := #[60, 61] -- "<="
def sGt : OdinString := #[62] -- ">"
def sGe : OdinString := #[62, 61] -- ">="
def sAnd : OdinString := #[65, 78, 68] -- "AND"
def sOr : OdinString := #[79, 82] -- "OR"
def sLike : OdinString := #[76, 73, 75, 69] -- "LIKE"
def sNotLike : OdinString := #[78, 79, 84, 32, 76, 73, 75, 69] -- "NOT LIKE"
def sIlike : OdinString := #[73, 76, 73, 75, 69] -- "ILIKE"
def sNotIlike : OdinString := #[78, 79, 84, 32, 73, 76, 73, 75, 69] -- "NOT ILIKE"
def sAdd : OdinString := #[43] -- "+"
def sSub : OdinString := #[45] -- "-"
def sMul : OdinString := #[42] -- "*"
def sDiv : OdinString := #[47] -- "/"
def sPow : OdinString := #[94] -- "^"
def sConcat : OdinString := #[124, 124] -- "||"

/-- Exact predicate for the 18 binary `uop.Expr_Kind` operators mapped by `op_symbol`. -/
def isBinaryExprKind : uop_Expr_Kind → Bool
  | .EQ | .NE | .LT | .LE | .GT | .GE
  | .AND | .OR | .LIKE | .NOT_LIKE | .ILIKE | .NOT_ILIKE
  | .ADD | .SUB | .MUL | .DIV | .POW | .CONCAT => true
  | _ => false

/-- Reference specification of `graphviz.odin:op_symbol`. -/
def opSymbolSpec : uop_Expr_Kind → OdinString
  | .EQ => sEq
  | .NE => sNe
  | .LT => sLt
  | .LE => sLe
  | .GT => sGt
  | .GE => sGe
  | .AND => sAnd
  | .OR => sOr
  | .LIKE => sLike
  | .NOT_LIKE => sNotLike
  | .ILIKE => sIlike
  | .NOT_ILIKE => sNotIlike
  | .ADD => sAdd
  | .SUB => sSub
  | .MUL => sMul
  | .DIV => sDiv
  | .POW => sPow
  | .CONCAT => sConcat
  | _ => #[]

def cScan : OdinString := #[35, 49, 102, 54, 102, 52, 51] -- "#1f6f43"
def cConst : OdinString := #[35, 51, 101, 53, 102, 52, 98] -- "#3e5f4b"
def cFilter : OdinString := #[35, 49, 102, 52, 102, 56, 102] -- "#1f4f8f"
def cProject : OdinString := #[35, 53, 98, 51, 102, 56, 102] -- "#5b3f8f"
def cJoin : OdinString := #[35, 56, 102, 53, 97, 49, 102] -- "#8f5a1f"
def cSemi : OdinString := #[35, 57, 97, 52, 97, 50, 97] -- "#9a4a2a"
def cGroup : OdinString := #[35, 49, 102, 55, 102, 55, 102] -- "#1f7f7f"
def cWindow : OdinString := #[35, 50, 100, 54, 102, 56, 97] -- "#2d6f8a"
def cSort : OdinString := #[35, 55, 102, 54, 102, 49, 102] -- "#7f6f1f"
def cLimit : OdinString := #[35, 53, 53, 53, 53, 53, 53] -- "#555555"
def cDistinct : OdinString := #[35, 50, 97, 54, 102, 54, 97] -- "#2a6f6a"
def cSet : OdinString := #[35, 54, 102, 51, 102, 55, 102] -- "#6f3f7f"
def cSubquery : OdinString := #[35, 52, 97, 52, 97, 55, 102] -- "#4a4a7f"
def cCopy : OdinString := #[35, 97, 49, 51, 53, 55, 50] -- "#a13572"
def cDml : OdinString := #[35, 56, 102, 49, 102, 49, 102] -- "#8f1f1f"
def cFallback : OdinString := #[35, 52, 52, 52, 52, 52, 52] -- "#444444"

/-- Reference specification of `graphviz.odin:node_color`. -/
def nodeColorSpec : uop_UOp_Kind → OdinString
  | .SCAN => cScan
  | .CONST => cConst
  | .FILTER => cFilter
  | .PROJECT => cProject
  | .JOIN => cJoin
  | .SEMI_JOIN | .ANTI_JOIN => cSemi
  | .GROUP => cGroup
  | .WINDOW => cWindow
  | .SORT => cSort
  | .LIMIT | .OFFSET => cLimit
  | .DISTINCT => cDistinct
  | .SET => cSet
  | .SUBQUERY | .CTE => cSubquery
  | .COPY => cCopy
  | .INSERT | .UPDATE | .DELETE | .UPSERT => cDml

/-- Whether `b` is a lowercase ASCII hexadecimal digit (`0-9` or `a-f`). -/
def isHexLowerByte (b : U8) : Bool :=
  ((48 : U8) ≤ b && b ≤ (57 : U8)) || ((97 : U8) ≤ b && b ≤ (102 : U8))

/-- Whether `s` is a valid 7-byte lowercase `#rrggbb` hex color string. -/
def isValidHexColor (s : OdinString) : Bool :=
  if h : s.size = 7 then
    s[0]'(by omega) == (35 : U8) &&
    isHexLowerByte (s[1]'(by omega)) &&
    isHexLowerByte (s[2]'(by omega)) &&
    isHexLowerByte (s[3]'(by omega)) &&
    isHexLowerByte (s[4]'(by omega)) &&
    isHexLowerByte (s[5]'(by omega)) &&
    isHexLowerByte (s[6]'(by omega))
  else false

/-- Canonical color group representative for `uop.UOp_Kind`. -/
def colorGroup : uop_UOp_Kind → Nat
  | .SCAN => 0
  | .CONST => 1
  | .FILTER => 2
  | .PROJECT => 3
  | .JOIN => 4
  | .SEMI_JOIN | .ANTI_JOIN => 5
  | .GROUP => 6
  | .WINDOW => 7
  | .SORT => 8
  | .LIMIT | .OFFSET => 9
  | .DISTINCT => 10
  | .SET => 11
  | .SUBQUERY | .CTE => 12
  | .COPY => 13
  | .INSERT | .UPDATE | .DELETE | .UPSERT => 14

-- Known stage names (21)
def stStart : OdinString := #[115, 116, 97, 114, 116]
def stLowerScalar : OdinString := #[108, 111, 119, 101, 114, 45, 115, 99, 97, 108, 97, 114]
def stFactorOr : OdinString := #[102, 97, 99, 116, 111, 114, 45, 111, 114]
def stCanonicalize : OdinString := #[99, 97, 110, 111, 110, 105, 99, 97, 108, 105, 122, 101]
def stExtractJoins : OdinString := #[101, 120, 116, 114, 97, 99, 116, 45, 106, 111, 105, 110, 115]
def stReorderJoins : OdinString := #[114, 101, 111, 114, 100, 101, 114, 45, 106, 111, 105, 110, 115]
def stMergeDead : OdinString := #[109, 101, 114, 103, 101, 45, 100, 101, 97, 100]
def stDecorrelate : OdinString := #[100, 101, 99, 111, 114, 114, 101, 108, 97, 116, 101]
def stCanonicalize2 : OdinString := #[99, 97, 110, 111, 110, 105, 99, 97, 108, 105, 122, 101, 45, 50]
def stPruneProjections : OdinString := #[112, 114, 117, 110, 101, 45, 112, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115]
def stEliminateJoins : OdinString := #[101, 108, 105, 109, 105, 110, 97, 116, 101, 45, 106, 111, 105, 110, 115]
def stCse : OdinString := #[99, 115, 101]
def stPushFilters : OdinString := #[112, 117, 115, 104, 45, 102, 105, 108, 116, 101, 114, 115]
def stPushExtra : OdinString := #[112, 117, 115, 104, 45, 101, 120, 116, 114, 97]
def stPrependDims : OdinString := #[112, 114, 101, 112, 101, 110, 100, 45, 100, 105, 109, 115]
def stScanColumns : OdinString := #[115, 99, 97, 110, 45, 99, 111, 108, 117, 109, 110, 115]
def stPlaced : OdinString := #[112, 108, 97, 99, 101, 100]
def stCapability : OdinString := #[99, 97, 112, 97, 98, 105, 108, 105, 116, 121]
def stResolved : OdinString := #[114, 101, 115, 111, 108, 118, 101, 100]
def stExecuted : OdinString := #[101, 120, 101, 99, 117, 116, 101, 100]
def stTransfer : OdinString := #[116, 114, 97, 110, 115, 102, 101, 114]

-- Descriptions (21)
def sdStart : OdinString := #[97, 117, 116, 104, 111, 114, 101, 100, 32, 103, 114, 97, 112, 104]
def sdLowerScalar : OdinString := #[108, 111, 119, 101, 114, 32, 115, 99, 97, 108, 97, 114, 32, 115, 117, 98, 113, 117, 101, 114, 105, 101, 115, 32, 38, 32, 115, 104, 97, 114, 101, 32, 109, 117, 108, 116, 105, 45, 114, 101, 102, 32, 67, 84, 69, 115]
def sdFactorOr : OdinString := #[108, 105, 102, 116, 32, 99, 111, 109, 109, 111, 110, 32, 79, 82, 32, 99, 111, 110, 106, 117, 110, 99, 116, 115, 32, 38, 32, 115, 105, 110, 103, 108, 101, 45, 116, 97, 98, 108, 101, 32, 79, 82, 32, 98, 111, 117, 110, 100, 115]
def sdCanonicalize : OdinString := #[105, 100, 101, 110, 116, 105, 116, 105, 101, 115, 32, 97, 110, 100, 32, 99, 111, 109, 112, 97, 114, 105, 115, 111, 110, 32, 111, 114, 105, 101, 110, 116, 97, 116, 105, 111, 110]
def sdExtractJoins : OdinString := #[109, 111, 118, 101, 32, 101, 113, 117, 97, 108, 105, 116, 121, 32, 112, 114, 101, 100, 105, 99, 97, 116, 101, 115, 32, 102, 114, 111, 109, 32, 87, 72, 69, 82, 69, 32, 105, 110, 116, 111, 32, 74, 79, 73, 78, 32, 79, 78]
def sdReorderJoins : OdinString := #[68, 80, 99, 99, 112, 32, 47, 32, 103, 114, 101, 101, 100, 121, 32, 47, 32, 98, 101, 97, 109, 32, 106, 111, 105, 110, 32, 111, 114, 100, 101, 114]
def sdMergeDead : OdinString := #[109, 101, 114, 103, 101, 32, 97, 100, 106, 97, 99, 101, 110, 116, 32, 102, 105, 108, 116, 101, 114, 115, 44, 32, 100, 114, 111, 112, 32, 110, 111, 45, 111, 112, 32, 110, 111, 100, 101, 115]
def sdDecorrelate : OdinString := #[115, 101, 109, 105, 47, 97, 110, 116, 105, 32, 106, 111, 105, 110, 32, 116, 111, 32, 105, 110, 110, 101, 114, 47, 108, 101, 102, 116, 32, 106, 111, 105, 110, 32, 111, 110, 32, 97, 32, 117, 110, 105, 113, 117, 101, 32, 110, 111, 110, 45, 110, 117, 108, 108, 32, 107, 101, 121]
def sdCanonicalize2 : OdinString := #[99, 97, 110, 111, 110, 105, 99, 97, 108, 105, 122, 101, 32, 112, 114, 101, 100, 105, 99, 97, 116, 101, 115, 32, 115, 121, 110, 116, 104, 101, 115, 105, 122, 101, 100, 32, 98, 121, 32, 109, 101, 114, 103, 105, 110, 103]
def sdPruneProjections : OdinString := #[100, 114, 111, 112, 32, 99, 111, 108, 117, 109, 110, 115, 32, 110, 111, 32, 97, 110, 99, 101, 115, 116, 111, 114, 32, 114, 101, 97, 100, 115]
def sdEliminateJoins : OdinString := #[100, 114, 111, 112, 32, 117, 110, 114, 101, 102, 101, 114, 101, 110, 99, 101, 100, 32, 117, 110, 105, 113, 117, 101, 45, 107, 101, 121, 32, 106, 111, 105, 110, 115]
def sdCse : OdinString := #[104, 97, 115, 104, 45, 99, 111, 110, 115, 32, 101, 113, 117, 97, 108, 32, 100, 101, 116, 101, 114, 109, 105, 110, 105, 115, 116, 105, 99, 32, 115, 117, 98, 116, 114, 101, 101, 115]
def sdPushFilters : OdinString := #[112, 117, 115, 104, 32, 115, 105, 110, 103, 108, 101, 45, 116, 97, 98, 108, 101, 32, 112, 114, 101, 100, 105, 99, 97, 116, 101, 115, 32, 116, 111, 32, 115, 99, 97, 110, 115]
def sdPushExtra : OdinString := #[112, 117, 115, 104, 32, 83, 69, 77, 73, 47, 65, 78, 84, 73, 32, 97, 110, 100, 32, 76, 69, 70, 84, 32, 74, 79, 73, 78, 32, 112, 114, 101, 100, 105, 99, 97, 116, 101, 115]
def sdPrependDims : OdinString := #[102, 108, 111, 97, 116, 32, 115, 101, 108, 101, 99, 116, 105, 118, 101, 32, 100, 105, 109, 101, 110, 115, 105, 111, 110, 115, 32, 97, 104, 101, 97, 100, 32, 111, 102, 32, 108, 97, 114, 103, 101, 32, 112, 114, 111, 98, 101, 115]
def sdScanColumns : OdinString := #[110, 97, 114, 114, 111, 119, 32, 115, 99, 97, 110, 32, 99, 111, 108, 117, 109, 110, 32, 112, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115]
def sdPlaced : OdinString := #[97, 115, 115, 105, 103, 110, 32, 100, 101, 118, 105, 99, 101, 115, 32, 97, 110, 100, 32, 105, 110, 115, 101, 114, 116, 32, 67, 79, 80, 89, 32, 101, 100, 103, 101, 115]
def sdCapability : OdinString := #[99, 97, 112, 97, 98, 105, 108, 105, 116, 121, 45, 107, 101, 121, 101, 100, 32, 108, 111, 119, 101, 114, 105, 110, 103, 32, 116, 97, 103, 115]
def sdResolved : OdinString := #[114, 101, 115, 111, 108, 118, 101, 32, 99, 111, 108, 117, 109, 110, 32, 116, 121, 112, 101, 115, 32, 97, 110, 100, 32, 113, 117, 97, 108, 105, 102, 105, 99, 97, 116, 105, 111, 110]
def sdExecuted : OdinString := #[101, 120, 101, 99, 117, 116, 101, 100, 32, 112, 108, 97, 110, 32, 119, 105, 116, 104, 32, 111, 98, 115, 101, 114, 118, 101, 100, 32, 114, 111, 119, 115, 44, 32, 116, 105, 109, 105, 110, 103, 32, 38, 32, 112, 105, 112, 101, 108, 105, 110, 101, 32, 112, 97, 116, 104, 115]
def sdTransfer : OdinString := #[99, 114, 111, 115, 115, 45, 100, 101, 118, 105, 99, 101, 32, 67, 79, 80, 89, 32, 116, 114, 97, 110, 115, 102, 101, 114, 115, 32, 97, 110, 100, 32, 114, 111, 111, 116, 32, 101, 120, 101, 99, 117, 116, 105, 111, 110]

def stageDescTable : List (OdinString × OdinString) :=
  [ (stStart, sdStart),
    (stLowerScalar, sdLowerScalar),
    (stFactorOr, sdFactorOr),
    (stCanonicalize, sdCanonicalize),
    (stExtractJoins, sdExtractJoins),
    (stReorderJoins, sdReorderJoins),
    (stMergeDead, sdMergeDead),
    (stDecorrelate, sdDecorrelate),
    (stCanonicalize2, sdCanonicalize2),
    (stPruneProjections, sdPruneProjections),
    (stEliminateJoins, sdEliminateJoins),
    (stCse, sdCse),
    (stPushFilters, sdPushFilters),
    (stPushExtra, sdPushExtra),
    (stPrependDims, sdPrependDims),
    (stScanColumns, sdScanColumns),
    (stPlaced, sdPlaced),
    (stCapability, sdCapability),
    (stResolved, sdResolved),
    (stExecuted, sdExecuted),
    (stTransfer, sdTransfer) ]

def stageDescLookup (name : OdinString) : List (OdinString × OdinString) → OdinString
  | [] => #[]
  | (k, v) :: rest => if name == k then v else stageDescLookup name rest

/-- Reference specification of `graphviz.odin:stage_desc`. -/
def stageDescSpec (name : OdinString) : OdinString :=
  stageDescLookup name stageDescTable

def wStartUpper : OdinString := #[83, 84, 65, 82, 84] -- "START"
def wStartSpaced : OdinString := #[32, 115, 116, 97, 114, 116, 32] -- " start "
def wCseUpper : OdinString := #[67, 83, 69] -- "CSE"

end TinyQueryVerified.Stage25GraphvizSpec
