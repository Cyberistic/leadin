import LeadinTrusted.Semantics
import TinyQueryVerified.Stage20AdmitCaptured

open LeadinTrusted
open TinyQueryVerified.Stage20AdmitCaptured

namespace TinyQueryVerified.Stage20AdmitSpec

/-- ASCII bytes of `"PRIMARY"`, `"FOREIGN"`, `"UNIQUE"`. -/
def primaryBytes : OdinString := #[80, 82, 73, 77, 65, 82, 89]
def foreignBytes : OdinString := #[70, 79, 82, 69, 73, 71, 78]
def uniqueBytes  : OdinString := #[85, 78, 73, 81, 85, 69]

/-- Reference specification of `admit.odin:key_kind_name`. -/
def expectedKeyKindName : Key_Kind → OdinString
  | .PRIMARY => primaryBytes
  | .FOREIGN => foreignBytes
  | .UNIQUE  => uniqueBytes

/-- Mathematical effective row width in `admit.odin:table_rewrite_bytes`:
    positive `avg_row_bytes` if given, otherwise default `64` bytes/row. -/
def effectiveWidthInt (st : Table_Stat) : Int :=
  if st.avg_row_bytes.toInt > 0 then st.avg_row_bytes.toInt else 64

/-- Unbounded mathematical rewrite-byte cost (`rows * width`, or `0` for `rows ≤ 0`). -/
def expectedRewriteBytesInt (st : Table_Stat) : Int :=
  if st.rows.toInt ≤ 0 then 0 else st.rows.toInt * effectiveWidthInt st

/-- Saturating mathematical rewrite-byte cost in `[0, i64MaxInt]`. -/
def expectedRewriteBytesSatInt (st : Table_Stat) : Int :=
  min (expectedRewriteBytesInt st) i64MaxInt

/-- Former Stage 20 overflow witness (`rows = 2^57`, default width 64 -> `2^63` B),
    which previously wrapped to `Int64.minValue` (`-2^63`) and now saturates at `i64MaxInt`. -/
def overflowNegStat : Table_Stat :=
  { rows := Int64.ofInt (2 ^ 57), avg_row_bytes := (0 : I64) }

/-- Former Stage 20 overflow witness (`rows = 2^58`, default width 64 -> `2^64` B),
    which previously wrapped to `0` and now saturates at `i64MaxInt`. -/
def overflowZeroStat : Table_Stat :=
  { rows := Int64.ofInt (2 ^ 58), avg_row_bytes := (0 : I64) }

/-- Former Stage 20 overflow witness with custom width (`10^12` rows × `10^7` B/row = `10^19` B),
    which previously wrapped negative (`-8446744073709551616`) and now saturates at `i64MaxInt`. -/
def overflowCustomWidthStat : Table_Stat :=
  { rows := Int64.ofInt 1000000000000, avg_row_bytes := Int64.ofInt 10000000 }

end TinyQueryVerified.Stage20AdmitSpec
