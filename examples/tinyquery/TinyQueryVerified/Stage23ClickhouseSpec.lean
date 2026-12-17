import LeadinTrusted.Semantics
import TinyQueryVerified.Stage23ClickhouseCaptured

open LeadinTrusted
open TinyQueryVerified.Stage23ClickhouseCaptured

namespace TinyQueryVerified.Stage23ClickhouseSpec

/-- ASCII-only string predicate. -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Reference specification of `strings.has_prefix`. -/
def hasPrefixSpec (s pfx : OdinString) : Bool :=
  if s.size ≥ pfx.size then
    s.extract 0 pfx.size == pfx
  else false

/-- Reference specification of `strings.has_suffix`. -/
def hasSuffixSpec (s suf : OdinString) : Bool :=
  if s.size ≥ suf.size then
    s.extract (s.size - suf.size) s.size == suf
  else false

def sNullableOpen : OdinString := #[78, 117, 108, 108, 97, 98, 108, 101, 40]
def sLowCardOpen : OdinString := #[76, 111, 119, 67, 97, 114, 100, 105, 110, 97, 108, 105, 116, 121, 40]
def sCloseParen : OdinString := #[41]
def sInt8 : OdinString := #[73, 110, 116, 56]
def sInt16 : OdinString := #[73, 110, 116, 49, 54]
def sInt32 : OdinString := #[73, 110, 116, 51, 50]
def sInt64 : OdinString := #[73, 110, 116, 54, 52]
def sInt128 : OdinString := #[73, 110, 116, 49, 50, 56]
def sInt256 : OdinString := #[73, 110, 116, 50, 53, 54]
def sUInt8 : OdinString := #[85, 73, 110, 116, 56]
def sUInt16 : OdinString := #[85, 73, 110, 116, 49, 54]
def sUInt32 : OdinString := #[85, 73, 110, 116, 51, 50]
def sUInt64 : OdinString := #[85, 73, 110, 116, 54, 52]
def sUInt128 : OdinString := #[85, 73, 110, 116, 49, 50, 56]
def sUInt256 : OdinString := #[85, 73, 110, 116, 50, 53, 54]
def sFloat32 : OdinString := #[70, 108, 111, 97, 116, 51, 50]
def sFloat64 : OdinString := #[70, 108, 111, 97, 116, 54, 52]
def sDateTime : OdinString := #[68, 97, 116, 101, 84, 105, 109, 101]
def sDateTimeOpen : OdinString := #[68, 97, 116, 101, 84, 105, 109, 101, 40]
def sDateTime64 : OdinString := #[68, 97, 116, 101, 84, 105, 109, 101, 54, 52]
def sDateTime64Open : OdinString := #[68, 97, 116, 101, 84, 105, 109, 101, 54, 52, 40]
def sINTEGER : OdinString := #[73, 78, 84, 69, 71, 69, 82]
def sTEXT : OdinString := #[84, 69, 88, 84]
def sIntPK : OdinString := #[73, 78, 84, 69, 71, 69, 82, 32, 80, 82, 73, 77, 65, 82, 89, 32, 75, 69, 89]
def sNullInt32 : OdinString := #[78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 51, 50, 41]
def sString : OdinString := #[83, 116, 114, 105, 110, 103]
def sNlParen : OdinString := #[10, 41]
def sNlParenMem : OdinString := #[10, 41, 32, 69, 78, 71, 73, 78, 69, 32, 61, 32, 77, 101, 109, 111, 114, 121]
def wCol : OdinString := #[99]
def wLowCardStr : OdinString := #[76, 111, 119, 67, 97, 114, 100, 105, 110, 97, 108, 105, 116, 121, 40, 83, 116, 114, 105, 110, 103, 41]
def wLowCardNullInt64 : OdinString := #[76, 111, 119, 67, 97, 114, 100, 105, 110, 97, 108, 105, 116, 121, 40, 78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 54, 52, 41, 41]
def wNullLowCardFloat64 : OdinString := #[78, 117, 108, 108, 97, 98, 108, 101, 40, 76, 111, 119, 67, 97, 114, 100, 105, 110, 97, 108, 105, 116, 121, 40, 70, 108, 111, 97, 116, 54, 52, 41, 41]
def wSpacedNestedUInt32 : OdinString := #[32, 32, 76, 111, 119, 67, 97, 114, 100, 105, 110, 97, 108, 105, 116, 121, 40, 32, 32, 78, 117, 108, 108, 97, 98, 108, 101, 40, 32, 32, 85, 73, 110, 116, 51, 50, 32, 32, 41, 32, 32, 41, 32, 32]
def wMultiNullable : OdinString := #[78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 51, 50, 41, 44, 32, 78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 54, 52, 41]
def wMultiNullableCorrupt : OdinString := #[73, 110, 116, 51, 50, 41, 44, 32, 78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 54, 52]
def wExtraCloseParen : OdinString := #[78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 51, 50, 41, 41]
def wInt32CloseParen : OdinString := #[73, 110, 116, 51, 50, 41]
def wEmptyNullable : OdinString := #[78, 117, 108, 108, 97, 98, 108, 101, 40, 41]
def wLowCardNullInt32 : OdinString := #[76, 111, 119, 67, 97, 114, 100, 105, 110, 97, 108, 105, 116, 121, 40, 78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 51, 50, 41, 41]
def wSpacedNullInt32 : OdinString := #[32, 78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 51, 50, 41]
def wUnclosedNullInt32 : OdinString := #[78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 51, 50]
def wDateTime64_3 : OdinString := #[68, 97, 116, 101, 84, 105, 109, 101, 54, 52, 40, 51, 41]
def wBool : OdinString := #[66, 111, 111, 108]
def wDateTimeBogus : OdinString := #[68, 97, 116, 101, 84, 105, 109, 101, 66, 111, 103, 117, 115]
def wSeedSql : OdinString := #[67, 82, 69, 65, 84, 69, 32, 84, 65, 66, 76, 69, 32, 117, 32, 40, 10, 32, 32, 105, 100, 32, 73, 78, 84, 69, 71, 69, 82, 32, 80, 82, 73, 77, 65, 82, 89, 32, 75, 69, 89, 44, 10, 32, 32, 110, 97, 109, 101, 32, 84, 69, 88, 84, 44, 10, 32, 32, 97, 103, 101, 32, 73, 78, 84, 69, 71, 69, 82, 10, 41]
def wSeedSqlS1 : OdinString := #[67, 82, 69, 65, 84, 69, 32, 84, 65, 66, 76, 69, 32, 117, 32, 40, 10, 32, 32, 105, 100, 32, 73, 110, 116, 51, 50, 44, 10, 32, 32, 110, 97, 109, 101, 32, 84, 69, 88, 84, 44, 10, 32, 32, 97, 103, 101, 32, 73, 78, 84, 69, 71, 69, 82, 10, 41]
def wSeedSqlS2 : OdinString := #[67, 82, 69, 65, 84, 69, 32, 84, 65, 66, 76, 69, 32, 117, 32, 40, 10, 32, 32, 105, 100, 32, 73, 110, 116, 51, 50, 44, 10, 32, 32, 110, 97, 109, 101, 32, 84, 69, 88, 84, 44, 10, 32, 32, 97, 103, 101, 32, 78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 51, 50, 41, 10, 41]
def wSeedSqlS3 : OdinString := #[67, 82, 69, 65, 84, 69, 32, 84, 65, 66, 76, 69, 32, 117, 32, 40, 10, 32, 32, 105, 100, 32, 73, 110, 116, 51, 50, 44, 10, 32, 32, 110, 97, 109, 101, 32, 83, 116, 114, 105, 110, 103, 44, 10, 32, 32, 97, 103, 101, 32, 78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 51, 50, 41, 10, 41]
def wSeedSqlOut : OdinString := #[67, 82, 69, 65, 84, 69, 32, 84, 65, 66, 76, 69, 32, 117, 32, 40, 10, 32, 32, 105, 100, 32, 73, 110, 116, 51, 50, 44, 10, 32, 32, 110, 97, 109, 101, 32, 83, 116, 114, 105, 110, 103, 44, 10, 32, 32, 97, 103, 101, 32, 78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 51, 50, 41, 10, 41, 32, 69, 78, 71, 73, 78, 69, 32, 61, 32, 77, 101, 109, 111, 114, 121]
def wContextTextSql : OdinString := #[67, 82, 69, 65, 84, 69, 32, 84, 65, 66, 76, 69, 32, 116, 32, 40, 67, 79, 78, 84, 69, 88, 84, 32, 84, 69, 88, 84, 41]
def wContextTextOut : OdinString := #[67, 82, 69, 65, 84, 69, 32, 84, 65, 66, 76, 69, 32, 116, 32, 40, 67, 79, 78, 83, 116, 114, 105, 110, 103, 32, 83, 116, 114, 105, 110, 103, 41]
def wDoubleSpacePK : OdinString := #[105, 100, 32, 73, 78, 84, 69, 71, 69, 82, 32, 32, 80, 82, 73, 77, 65, 82, 89, 32, 75, 69, 89]
def wDoubleSpacePKOut : OdinString := #[105, 100, 32, 78, 117, 108, 108, 97, 98, 108, 101, 40, 73, 110, 116, 51, 50, 41, 32, 32, 80, 82, 73, 77, 65, 82, 89, 32, 75, 69, 89]

/-- Balanced parenthesis scanner for `strip_wrapper`.
Starts with `depth = 1` right after `prefix_` and scans up to (excluding) the final `')'`.
Returns `none` if `depth` ever hits `0` early (meaning the opening `'('` closed before the end),
otherwise `some finalDepth`. -/
def parenScanAux (b : OdinString) (cur : Nat) : Nat → Nat → Option Nat
  | 0, depth => some depth
  | rem + 1, depth =>
    if h : cur < b.size then
      if b[cur]'h == (40 : U8) then
        parenScanAux b (cur + 1) rem (depth + 1)
      else if b[cur]'h == (41 : U8) then
        if depth ≤ 1 then none
        else parenScanAux b (cur + 1) rem (depth - 1)
      else
        parenScanAux b (cur + 1) rem depth
    else
      some depth

/-- Exact reference specification of `clickhouse.odin:strip_wrapper`. -/
def stripWrapperSpec (b pfx : OdinString) : OdinString × Bool :=
  if !(hasPrefixSpec b pfx) || !(hasSuffixSpec b sCloseParen) then
    (b, false)
  else
    match parenScanAux b pfx.size (b.size - 1 - pfx.size) 1 with
    | some 1 =>
      let inner := odinStringTrimSpace (b.extract pfx.size (b.size - 1))
      if inner.size == 0 then (b, false) else (inner, true)
    | _ => (b, false)

/-- One unwrapping step of `clickhouse.odin:unwrap_type` (patched): strips balanced non-empty
outer `Nullable(...)` or `LowCardinality(...)` and trims surrounding whitespace. -/
def unwrapStep (b : OdinString) : Option OdinString :=
  let r1 := stripWrapperSpec b sNullableOpen
  if r1.2 then some r1.1
  else
    let r2 := stripWrapperSpec b sLowCardOpen
    if r2.2 then some r2.1
    else none

/-- Structurally recursive unwrapping loop. -/
def unwrapLoopSpec : Nat → OdinString → OdinString
  | 0, b => b
  | n + 1, b =>
    match unwrapStep b with
    | some b' => unwrapLoopSpec n b'
    | none => b

/-- Exact fuel-free reference specification of `clickhouse.odin:unwrap_type`.
Since every continuing step strips at least 10 bytes (`Nullable(` + `)`), `t.size / 10 + 1`
iterations always reach a fixed point. -/
def unwrapTypeSpec (t : OdinString) : OdinString :=
  unwrapLoopSpec (t.size / 10 + 1) (odinStringTrimSpace t)

/-- Structurally recursive nullability loop matching `clickhouse.odin:is_nullable_type`. -/
def isNullableLoopSpec : Nat → OdinString → Bool
  | 0, _ => false
  | n + 1, b =>
    if (stripWrapperSpec b sNullableOpen).2 then true
    else
      let r2 := stripWrapperSpec b sLowCardOpen
      if r2.2 then isNullableLoopSpec n r2.1
      else false

/-- Exact fuel-free reference specification of `clickhouse.odin:is_nullable_type`. -/
def isNullableTypeSpec (t : OdinString) : Bool :=
  isNullableLoopSpec (t.size / 16 + 1) (odinStringTrimSpace t)

/-- Reference specification of `clickhouse.odin:is_int_type`. -/
def isIntTypeSpec (t : OdinString) : Bool :=
  t == sInt8 || t == sInt16 || t == sInt32 || t == sInt64 || t == sInt128 || t == sInt256 ||
  t == sUInt8 || t == sUInt16 || t == sUInt32 || t == sUInt64 || t == sUInt128 || t == sUInt256

/-- Reference specification of `clickhouse.odin:is_float_type`. -/
def isFloatTypeSpec (t : OdinString) : Bool :=
  t == sFloat32 || t == sFloat64

/-- Reference specification of `clickhouse.odin:is_timestamp_type` (patched: strict `DateTime`/`DateTime64`). -/
def isTimestampTypeSpec (t : OdinString) : Bool :=
  t == sDateTime || hasPrefixSpec t sDateTimeOpen ||
  t == sDateTime64 || hasPrefixSpec t sDateTime64Open

/-- Reference specification of `clickhouse.odin:ch_type`. -/
def chTypeSpec (t : OdinString) : OdinString :=
  if isIntTypeSpec (unwrapTypeSpec t) then sINTEGER else sTEXT

/-- Reference specification of `clickhouse.odin:column_from_catalog` (patched: uses `is_nullable_type`). -/
def columnFromCatalogSpec (name data_type : OdinString) : schema_Column :=
  { name := name,
    typ := if isIntTypeSpec (unwrapTypeSpec data_type) then .INT else .TEXT,
    nullable := isNullableTypeSpec data_type }

/-- Pure single-pass non-overlapping byte-slice replacement specification (for non-empty `old`). -/
def replaceAllSpec (s old new_ : OdinString) : OdinString :=
  (odinStringReplaceAllLoop s old new_ 0 #[] false s.size).1

/-- Reference specification of `clickhouse.odin:translate`. -/
def translateSpec (sql : OdinString) : OdinString :=
  let s1 := replaceAllSpec sql sIntPK sInt32
  let s2 := replaceAllSpec s1 sINTEGER sNullInt32
  let s3 := replaceAllSpec s2 sTEXT sString
  replaceAllSpec s3 sNlParen sNlParenMem

end TinyQueryVerified.Stage23ClickhouseSpec
