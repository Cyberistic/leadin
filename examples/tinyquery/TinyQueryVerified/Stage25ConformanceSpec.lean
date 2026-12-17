import LeadinTrusted.Semantics
import TinyQueryVerified.Stage25ConformanceCaptured

open LeadinTrusted
open TinyQueryVerified.Stage25ConformanceCaptured

namespace TinyQueryVerified.Stage25ConformanceSpec

def sN : OdinString := #[78] -- "N"
def sI : OdinString := #[73] -- "I"
def sB1 : OdinString := #[66, 49] -- "B1"
def sB0 : OdinString := #[66, 48] -- "B0"
def sS : OdinString := #[83] -- "S"
def sColon : OdinString := #[58] -- ":"
def sPipe : OdinString := #[124] -- "|"

/-- Reference specification of `conformance.odin:canonical_null`. -/
def canonicalNullSpec : OdinString := sN

/-- Reference specification of `conformance.odin:canonical_int`. -/
def canonicalIntSpec (v : I64) : OdinString := sI ++ odinFormatI64 v

/-- Reference specification of `conformance.odin:canonical_bool`. -/
def canonicalBoolSpec (v : OdinBool) : OdinString := if v then sB1 else sB0

/-- Reference specification of `conformance.odin:canonical_str`. -/
def canonicalStrSpec (v : OdinString) : OdinString :=
  sS ++ odinFormatI64 (Int64.ofInt v.size) ++ sColon ++ v

/-- Sum type of all four verified canonical value kinds. -/
inductive CanonicalVal where
  | null
  | int (v : I64)
  | bool (v : OdinBool)
  | str (v : OdinString)
  deriving DecidableEq, Repr

/-- Unified canonical value encoder across all four types. -/
def canonicalValSpec : CanonicalVal → OdinString
  | .null => canonicalNullSpec
  | .int v => canonicalIntSpec v
  | .bool b => canonicalBoolSpec b
  | .str s => canonicalStrSpec s

/-- Size-validity predicate ensuring string lengths fit in `i64`. -/
def canonicalValValid : CanonicalVal → Prop
  | .str s => (s.size : Int) ≤ i64MaxInt
  | _ => True

/-- Pipe-separated canonical row key (matching `key_value_row` / `key_cell`). -/
def canonicalRowKeyList : List CanonicalVal → List UInt8
  | [] => []
  | [v] => (canonicalValSpec v).toList
  | v :: vs => (canonicalValSpec v).toList ++ (124 : UInt8) :: canonicalRowKeyList vs

def canonicalRowKeySpec (row : List CanonicalVal) : OdinString :=
  (canonicalRowKeyList row).toArray

/-- Concrete witnesses for golden formatting & collision-freedom checks. -/
def wI64Min : I64 := Int64.ofInt i64MinInt
def wI64Max : I64 := Int64.ofInt i64MaxInt
def wStrA : OdinString := #[97] -- "a"
def wStrPipe : OdinString := #[97, 124, 73, 49] -- "a|I1"
def wStrColon : OdinString := #[48, 58, 78] -- "0:N"
def wInt0 : OdinString := #[73, 48] -- "I0"
def wIntNeg1 : OdinString := #[73, 45, 49] -- "I-1"
def wIntMax : OdinString :=
  #[73, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 55]
def wIntMin : OdinString :=
  #[73, 45, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56]
def wStrEmptyEnc : OdinString := #[83, 48, 58] -- "S0:"
def wStrPipeEnc : OdinString := #[83, 52, 58, 97, 124, 73, 49] -- "S4:a|I1"
def wStrColonEnc : OdinString := #[83, 51, 58, 48, 58, 78] -- "S3:0:N"

end TinyQueryVerified.Stage25ConformanceSpec
