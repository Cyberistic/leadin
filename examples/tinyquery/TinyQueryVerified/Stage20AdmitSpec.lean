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

/-- Concrete witness for `admit.odin:78` signed `i64` overflow to `Int64.minValue` (`-2^63`),
    which bypasses both `a.rewrite_bytes > 0` (`admit.odin:180`) and
    `rep.total_rewrite > budget.max_rewrite_bytes` (`admit.odin:205`). -/
def overflowNegStat : Table_Stat :=
  { rows := Int64.ofInt (2 ^ 57), avg_row_bytes := (0 : I64) }

/-- Concrete witness for `admit.odin:78` signed `i64` overflow wrapping exactly to `0`
    (`2^58 * 64 = 2^64 ≡ 0 mod 2^64`), reporting zero rewrite cost for a 16 EiB table. -/
def overflowZeroStat : Table_Stat :=
  { rows := Int64.ofInt (2 ^ 58), avg_row_bytes := (0 : I64) }

/-- Concrete witness with explicit non-default width (`10^12` rows × `10^7` B/row = `10^19` B)
    wrapping negative (`-8446744073709551616`) in `i64`. -/
def overflowCustomWidthStat : Table_Stat :=
  { rows := Int64.ofInt 1000000000000, avg_row_bytes := Int64.ofInt 10000000 }

end TinyQueryVerified.Stage20AdmitSpec
