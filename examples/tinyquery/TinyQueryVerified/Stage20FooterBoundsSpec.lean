import LeadinTrusted.Semantics
import TinyQueryVerified.Stage20FooterBoundsCaptured

namespace TinyQueryVerified.Stage20FooterBoundsSpec

open LeadinTrusted
open TinyQueryVerified.Stage20FooterBoundsCaptured

/-! ## 1. `single_parquet_scan_path` Specification -/

/-- Expected literal prefix `"read_parquet('"`. -/
def readParquetPrefix : OdinString :=
  #[(114 : U8), 101, 97, 100, 95, 112, 97, 114, 113, 117, 101, 116, 40, 39]

/-- Glob metacharacters rejected by `single_parquet_scan_path`: `"*?["`. -/
def globChars : OdinString :=
  #[(42 : U8), 63, 91]

/-- First byte index of `needle` in `s`, or `none` if absent. -/
def findByteAux (s : OdinString) (needle : U8) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h == needle then some i
      else findByteAux s needle (i + 1) rem
    else none

def findByte (s : OdinString) (needle : U8) : Option Nat :=
  findByteAux s needle 0 s.size

/-- Pure functional specification of `single_parquet_scan_path`. -/
def singleParquetScanPathSpec (call : OdinString) : OdinString × Bool :=
  let s := odinStringTrimSpace call
  if !odinStringHasPrefix s readParquetPrefix then
    (#[], false)
  else
    let rest := s.extract readParquetPrefix.size s.size
    match findByte rest (39 : U8) with
    | none => (#[], false)
    | some endIdx =>
      if endIdx == 0 then
        (#[], false)
      else
        let path := rest.extract 0 endIdx
        let tail := rest.extract (endIdx + 1) rest.size
        if odinStringTrimSpace tail != #[(41 : U8)] || path.any (fun b => globChars.contains b) then
          (#[], false)
        else
          (path, true)

/-- Declarative validity predicate for `single_parquet_scan_path` accepting `(call, path)`. -/
def isValidSingleParquetScan (call path : OdinString) : Prop :=
  ∃ tail : OdinString,
    odinStringTrimSpace call = readParquetPrefix ++ path ++ #[(39 : U8)] ++ tail ∧
    0 < path.size ∧
    (∀ i (hi : i < path.size),
      path[i]'hi ≠ (39 : U8) ∧
      path[i]'hi ≠ (42 : U8) ∧
      path[i]'hi ≠ (63 : U8) ∧
      path[i]'hi ≠ (91 : U8)) ∧
    odinStringTrimSpace tail = #[(41 : U8)]

/-! ## 2. `find_leaf_index` Specification -/

def isAsciiString (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), (s[i]'hi) < (128 : U8)

def asciiCaseEq (u v : OdinString) : Bool :=
  if u.size != v.size then false
  else odinAsciiEqualFoldAux u v 0 u.size

def findLeafIndexAux (leaves : OdinSlice Leaf) (name : OdinString) (i : Nat) : Nat → Int
  | 0 => -1
  | rem + 1 =>
    if h : i < leaves.size then
      if asciiCaseEq (leaves[i]'h).name name then (i : Int)
      else findLeafIndexAux leaves name (i + 1) rem
    else -1

def findLeafIndexSpec (leaves : OdinSlice Leaf) (name : OdinString) : Int :=
  findLeafIndexAux leaves name 0 leaves.size

/-! ## 3. Concrete Golden & Bug Counterexample Vectors -/

-- "read_parquet('a.parquet')"
def vecScanSimple : OdinString :=
  #[114,101,97,100,95,112,97,114,113,117,101,116,40,39,97,46,112,97,114,113,117,101,116,39,41]
-- "a.parquet"
def vecPathSimple : OdinString :=
  #[97,46,112,97,114,113,117,101,116]
-- "  read_parquet('a.parquet'  )  "
def vecScanTrimmed : OdinString :=
  #[32,32,114,101,97,100,95,112,97,114,113,117,101,116,40,39,97,46,112,97,114,113,117,101,116,39,32,32,41,32,32]
-- "read_parquet('*.parquet')"
def vecScanGlobStar : OdinString :=
  #[114,101,97,100,95,112,97,114,113,117,101,116,40,39,42,46,112,97,114,113,117,101,116,39,41]
-- "read_parquet('a?.parquet')"
def vecScanGlobQ : OdinString :=
  #[114,101,97,100,95,112,97,114,113,117,101,116,40,39,97,63,46,112,97,114,113,117,101,116,39,41]
-- "read_parquet('a[0].parquet')"
def vecScanGlobBrk : OdinString :=
  #[114,101,97,100,95,112,97,114,113,117,101,116,40,39,97,91,48,93,46,112,97,114,113,117,101,116,39,41]
-- "read_parquet('')"
def vecScanEmptyPath : OdinString :=
  #[114,101,97,100,95,112,97,114,113,117,101,116,40,39,39,41]
-- Bug counterexamples:
-- "read_parquet( 'a.parquet')" (asymmetric whitespace: leading space inside parens rejected)
def vecScanLeadingSpaceBug : OdinString :=
  #[114,101,97,100,95,112,97,114,113,117,101,116,40,32,39,97,46,112,97,114,113,117,101,116,39,41]
-- "READ_PARQUET('a.parquet')" (case-sensitive SQL function name rejected)
def vecScanUpperCaseBug : OdinString :=
  #[82,69,65,68,95,80,65,82,81,85,69,84,40,39,97,46,112,97,114,113,117,101,116,39,41]
-- "read_parquet('a.parquet') AS t" (aliased scan rejected — footer_bounds.odin:291 passes leaf.arg.name)
def vecScanAliasedBug : OdinString :=
  #[114,101,97,100,95,112,97,114,113,117,101,116,40,39,97,46,112,97,114,113,117,101,116,39,41,32,65,83,32,116]

-- Leaf vectors
def leafId : Leaf := { name := #[105, 100], typ := Physical.INT64 }          -- "id"
def leafUserId : Leaf := { name := #[117, 115, 101, 114, 95, 105, 100], typ := Physical.INT64 } -- "user_id"
def leafIDUpper : Leaf := { name := #[73, 68], typ := Physical.INT32 }       -- "ID"
def vecLeaves : OdinSlice Leaf := #[leafId, leafUserId, leafIDUpper]
def vecColUserIdUpper : OdinString := #[85, 83, 69, 82, 95, 73, 68]          -- "USER_ID"
def vecColIdMixed : OdinString := #[73, 100]                                 -- "Id"
def vecColMissing : OdinString := #[97, 98, 99]                              -- "abc"

end TinyQueryVerified.Stage20FooterBoundsSpec
