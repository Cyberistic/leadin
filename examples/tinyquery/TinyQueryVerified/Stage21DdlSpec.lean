import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21DdlCaptured

open LeadinTrusted
open TinyQueryVerified.Stage21DdlCaptured

namespace TinyQueryVerified.Stage21DdlSpec

-- Canonical SQL DDL type byte strings across all 5 dialects.
def sINTEGER         : OdinString := #[73, 78, 84, 69, 71, 69, 82]
def sINT             : OdinString := #[73, 78, 84]
def sBIGINT          : OdinString := #[66, 73, 71, 73, 78, 84]
def sREAL            : OdinString := #[82, 69, 65, 76]
def sDOUBLE          : OdinString := #[68, 79, 85, 66, 76, 69]
def sDOUBLE_PREC     : OdinString := #[68, 79, 85, 66, 76, 69, 32, 80, 82, 69, 67, 73, 83, 73, 79, 78]
def sBOOLEAN         : OdinString := #[66, 79, 79, 76, 69, 65, 78]
def sTEXT            : OdinString := #[84, 69, 88, 84]
def sVARCHAR         : OdinString := #[86, 65, 82, 67, 72, 65, 82]
def sDATE            : OdinString := #[68, 65, 84, 69]
def sDECIMAL         : OdinString := #[68, 69, 67, 73, 77, 65, 76]
def sNUMERIC         : OdinString := #[78, 85, 77, 69, 82, 73, 67]
def sJSON            : OdinString := #[74, 83, 79, 78]
def sJSONB           : OdinString := #[74, 83, 79, 78, 66]
def sTIMESTAMP       : OdinString := #[84, 73, 77, 69, 83, 84, 65, 77, 80]
def sTIMESTAMPTZ     : OdinString := #[84, 73, 77, 69, 83, 84, 65, 77, 80, 84, 90]
def sDATETIME        : OdinString := #[68, 65, 84, 69, 84, 73, 77, 69]
def sUUID            : OdinString := #[85, 85, 73, 68]
def sCHAR36          : OdinString := #[67, 72, 65, 82, 40, 51, 54, 41]
def sBLOB            : OdinString := #[66, 76, 79, 66]
def sBYTEA           : OdinString := #[66, 89, 84, 69, 65]
def sInt32           : OdinString := #[73, 110, 116, 51, 50]
def sInt64           : OdinString := #[73, 110, 116, 54, 52]
def sFloat64         : OdinString := #[70, 108, 111, 97, 116, 54, 52]
def sUInt8           : OdinString := #[85, 73, 110, 116, 56]
def sString          : OdinString := #[83, 116, 114, 105, 110, 103]
def sDate            : OdinString := #[68, 97, 116, 101]
def sDateTime64      : OdinString := #[68, 97, 116, 101, 84, 105, 109, 101, 54, 52]

/-- Reference specification of `ddl.odin:ddl_type` across all 60 `(Type_, dial_Dialect)` pairs. -/
def expectedDdlType (t : Type_) (d : dial_Dialect) : OdinString :=
  match d, t with
  | .SQLITE,     .INT       => sINTEGER
  | .SQLITE,     .FLOAT     => sREAL
  | .SQLITE,     .BOOL      => sBOOLEAN
  | .SQLITE,     .TEXT      => sTEXT
  | .SQLITE,     .DATE      => sDATE
  | .SQLITE,     .DECIMAL   => sDECIMAL
  | .SQLITE,     .JSON      => sJSON
  | .SQLITE,     .ENUM      => sTEXT
  | .SQLITE,     .BIGINT    => sINTEGER
  | .SQLITE,     .TIMESTAMP => sTIMESTAMP
  | .SQLITE,     .UUID      => sTEXT
  | .SQLITE,     .BYTES     => sBLOB
  | .DUCKDB,     .INT       => sINTEGER
  | .DUCKDB,     .FLOAT     => sDOUBLE
  | .DUCKDB,     .BOOL      => sBOOLEAN
  | .DUCKDB,     .TEXT      => sVARCHAR
  | .DUCKDB,     .DATE      => sDATE
  | .DUCKDB,     .DECIMAL   => sDECIMAL
  | .DUCKDB,     .JSON      => sJSON
  | .DUCKDB,     .ENUM      => sVARCHAR
  | .DUCKDB,     .BIGINT    => sBIGINT
  | .DUCKDB,     .TIMESTAMP => sTIMESTAMP
  | .DUCKDB,     .UUID      => sUUID
  | .DUCKDB,     .BYTES     => sBLOB
  | .POSTGRES,   .INT       => sINTEGER
  | .POSTGRES,   .FLOAT     => sDOUBLE_PREC
  | .POSTGRES,   .BOOL      => sBOOLEAN
  | .POSTGRES,   .TEXT      => sTEXT
  | .POSTGRES,   .DATE      => sDATE
  | .POSTGRES,   .DECIMAL   => sNUMERIC
  | .POSTGRES,   .JSON      => sJSONB
  | .POSTGRES,   .ENUM      => sTEXT
  | .POSTGRES,   .BIGINT    => sBIGINT
  | .POSTGRES,   .TIMESTAMP => sTIMESTAMPTZ
  | .POSTGRES,   .UUID      => sUUID
  | .POSTGRES,   .BYTES     => sBYTEA
  | .MYSQL,      .INT       => sINT
  | .MYSQL,      .FLOAT     => sDOUBLE
  | .MYSQL,      .BOOL      => sBOOLEAN
  | .MYSQL,      .TEXT      => sTEXT
  | .MYSQL,      .DATE      => sDATE
  | .MYSQL,      .DECIMAL   => sDECIMAL
  | .MYSQL,      .JSON      => sJSON
  | .MYSQL,      .ENUM      => sTEXT
  | .MYSQL,      .BIGINT    => sBIGINT
  | .MYSQL,      .TIMESTAMP => sDATETIME
  | .MYSQL,      .UUID      => sCHAR36
  | .MYSQL,      .BYTES     => sBLOB
  | .CLICKHOUSE, .INT       => sInt32
  | .CLICKHOUSE, .FLOAT     => sFloat64
  | .CLICKHOUSE, .BOOL      => sUInt8
  | .CLICKHOUSE, .TEXT      => sString
  | .CLICKHOUSE, .DATE      => sDate
  | .CLICKHOUSE, .DECIMAL   => sString
  | .CLICKHOUSE, .JSON      => sString
  | .CLICKHOUSE, .ENUM      => sString
  | .CLICKHOUSE, .BIGINT    => sInt64
  | .CLICKHOUSE, .TIMESTAMP => sDateTime64
  | .CLICKHOUSE, .UUID      => sUUID
  | .CLICKHOUSE, .BYTES     => sString

/-- ASCII-only string predicate. -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Pure ASCII case-insensitive string equality. -/
def asciiEqualFold (u v : OdinString) : Bool :=
  u.size == v.size && odinAsciiEqualFoldAux u v 0 u.size

/-- Reference single-column primary-key predicate on one `Key`. -/
def keyIsSinglePkFor (k : Key) (col_name : OdinString) : Bool :=
  if h : k.kind == Key_Kind.PRIMARY ∧ k.cols.size = 1 then
    asciiEqualFold (k.cols[0]'(by omega)) col_name
  else false

/-- Reference specification of `ddl.odin:is_single_pk_col`. -/
def expectedIsSinglePkCol (s : Schema) (col_name : OdinString) : Bool :=
  s.keys.toList.any (fun k => keyIsSinglePkFor k col_name)

-- Concrete witnesses for `is_single_pk_col`.
def strId   : OdinString := #[105, 100]
def strID   : OdinString := #[73, 68]
def strName : OdinString := #[110, 97, 109, 101]

def singlePkSchema : Schema :=
  { keys := #[{ kind := .PRIMARY, cols := #[strId] }] }

def compositePkSchema : Schema :=
  { keys := #[{ kind := .PRIMARY, cols := #[strId, strName] }] }

def uniqueAndFkSchema : Schema :=
  { keys := #[{ kind := .UNIQUE, cols := #[strId] }, { kind := .FOREIGN, cols := #[strId] }] }

end TinyQueryVerified.Stage21DdlSpec
