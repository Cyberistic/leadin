import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24StatfileCaptured

open LeadinTrusted
open TinyQueryVerified.Stage24StatfileCaptured

namespace TinyQueryVerified.Stage24StatfileSpec

/-- Official FNV-1a 64-bit offset basis (`0xcbf29ce484222325`). -/
def fnvOffsetBasis : U64 := (14695981039346656037 : U64)

/-- Official FNV-1a 64-bit prime (`0x100000001b3`). -/
def fnvPrime : U64 := (1099511628211 : U64)

/-- Single-byte FNV-1a 64-bit step. -/
def fnv1aStep (h : U64) (b : U8) : U64 :=
  (h ^^^ u8ToU64 b) * fnvPrime

/-- Reference FNV-1a 64-bit hash over a byte list. -/
def fnv1aList (seed : U64) (bs : List U8) : U64 :=
  bs.foldl fnv1aStep seed

/-- Reference FNV-1a 64-bit hash over an `OdinSlice U8`. -/
def fnv1aBytes (seed : U64) (data : OdinSlice U8) : U64 :=
  fnv1aList seed data.toList

/-- Reference `uop.hash_str`: FNV-1a over `s` followed by separator `0xff`. -/
def expectedHashStr (h : U64) (s : OdinString) : U64 :=
  fnv1aStep (fnv1aBytes h s) (255 : U8)

/-- Literal `"/"` separator. -/
def sSlash : OdinString := #[47]

/-- Literal `".stats"` extension. -/
def sDotStats : OdinString := #[46, 115, 116, 97, 116, 115]

/-- Predicate for lowercase ASCII hex digit (`'0'..'9'` or `'a'..'f'`). -/
def isLowerHexByte (b : U8) : Prop :=
  ((48 : U8) ≤ b ∧ b ≤ (57 : U8)) ∨ ((97 : U8) ≤ b ∧ b ≤ (102 : U8))

/-- Directory prefix emitted by `statfile.sidecar_path` before the 16-hex-digit hash:
    empty for `dir == ""`, `"/"` for slash-only `dir`, and `trim_right(dir, "/") ++ "/"` otherwise. -/
def sidecarDirPrefix (dir : OdinString) : OdinString :=
  if dir == #[] then
    #[]
  else
    let d := odinStringTrimRightAux dir sSlash dir.size
    if d == #[] then sSlash else d ++ sSlash

/-- Pure reference specification for `statfile.sidecar_path`. -/
def sidecarPathSpec (dir path : OdinString) : OdinString :=
  sidecarDirPrefix dir ++ odinU64ToHexLower16 (expectedHashStr fnvOffsetBasis path) ++ sDotStats

/-- Column uniqueness predicate enforced by patched `statfile.unique_columns`. -/
def isUniqueCol (rows : I64) (c : Column) : Bool :=
  c.name != #[] && c.ndv == rows && c.nulls == (0 : I64) &&
    c.max_freq >= (0 : I64) && c.max_freq <= (1 : I64)

/-- Pure reference specification for patched `statfile.unique_columns`. -/
def uniqueColumnsSpec (f : File) (rows : I64) : OdinSlice OdinString :=
  if !f.exact || rows <= (0 : I64) then
    #[]
  else
    ((f.columns.toList.filter (isUniqueCol rows)).map (·.name)).toArray

/-! ## Concrete Witnesses & Regression Inputs -/

def wDir         : OdinString := #[47, 116, 109, 112, 47, 115, 116, 97, 116, 115]             -- "/tmp/stats"
def wDirSlash    : OdinString := #[47, 116, 109, 112, 47, 115, 116, 97, 116, 115, 47]         -- "/tmp/stats/"
def wRootDouble  : OdinString := #[47, 47]                                                    -- "//"
def wDataCsv     : OdinString := #[100, 97, 116, 97, 46, 99, 115, 118]                        -- "data.csv"
def wDotDataCsv  : OdinString := #[46, 47, 100, 97, 116, 97, 46, 99, 115, 118]                -- "./data.csv"
def wColId       : OdinString := #[105, 100]                                                  -- "id"
def wColName     : OdinString := #[110, 97, 109, 101]                                         -- "name"

def mkCol (name : OdinString) (ndv maxFreq nulls : I64) : Column :=
  { name := name, ndv := ndv, max_freq := maxFreq, nulls := nulls }

def wSampledFile : File :=
  { exact := false, columns := #[mkCol wColId 10 1 0] }

def wExactMixedFile : File :=
  { exact := true,
    columns := #[mkCol wColId 10 1 0, mkCol wColName 10 1 1, mkCol wDataCsv 5 2 0] }

/-- Regression witness: exact file with negative sentinel `ndv = -1, nulls = 0`. -/
def wBugNegRowsFile : File :=
  { exact := true, columns := #[mkCol wColId (-1 : I64) 0 0] }

/-- Regression witness: exact file with inconsistent `max_freq = 5` while `ndv = 10, nulls = 0`. -/
def wBugMaxFreqFile : File :=
  { exact := true, columns := #[mkCol wColId 10 5 0] }

/-- Regression witness: exact file with negative `max_freq = -1` while `ndv = 10, nulls = 0`. -/
def wBugNegMaxFreqFile : File :=
  { exact := true, columns := #[mkCol wColId 10 (-1 : I64) 0] }

/-- Regression witness: exact file with empty column name and duplicate column names. -/
def wBugEmptyDupFile : File :=
  { exact := true, columns := #[mkCol #[] 10 1 0, mkCol wColId 10 1 0, mkCol wColId 10 1 0] }

end TinyQueryVerified.Stage24StatfileSpec
