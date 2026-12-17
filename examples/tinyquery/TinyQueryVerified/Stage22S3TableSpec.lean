import LeadinTrusted.Semantics
import TinyQueryVerified.Stage22S3TableCaptured

open LeadinTrusted
open TinyQueryVerified.Stage22S3TableCaptured

namespace TinyQueryVerified.Stage22S3TableSpec

-- Mode & format byte strings
def sDataset  : OdinString := #[100, 97, 116, 97, 115, 101, 116]                               -- "dataset"
def sBlob     : OdinString := #[98, 108, 111, 98]                                              -- "blob"
def sAuto     : OdinString := #[97, 117, 116, 111]                                             -- "auto"
def sParquet  : OdinString := #[112, 97, 114, 113, 117, 101, 116]                              -- "parquet"
def sCsv      : OdinString := #[99, 115, 118]                                                  -- "csv"
def sJson     : OdinString := #[106, 115, 111, 110]                                            -- "json"

def sUnknownModePfx   : OdinString := #[115, 51, 58, 32, 117, 110, 107, 110, 111, 119, 110, 32, 109, 111, 100, 101, 32, 39]       -- "s3: unknown mode '"
def sUnknownFmtPfx    : OdinString := #[115, 51, 58, 32, 117, 110, 107, 110, 111, 119, 110, 32, 102, 111, 114, 109, 97, 116, 32, 39] -- "s3: unknown format '"
def sFmtReqDatasetPfx : OdinString := #[115, 51, 58, 32, 102, 111, 114, 109, 97, 116, 32, 39] -- "s3: format '"
def sFmtReqDatasetSfx : OdinString := #[39, 32, 114, 101, 113, 117, 105, 114, 101, 115, 32, 109, 111, 100, 101, 61, 100, 97, 116, 97, 115, 101, 116] -- "' requires mode=dataset"
def sQuote            : OdinString := #[39]                                                       -- "'"

-- Extension byte strings
def extPng     : OdinString := #[46, 112, 110, 103]
def extJpg     : OdinString := #[46, 106, 112, 103]
def extJpeg    : OdinString := #[46, 106, 112, 101, 103]
def extGif     : OdinString := #[46, 103, 105, 102]
def extWebp    : OdinString := #[46, 119, 101, 98, 112]
def extSvg     : OdinString := #[46, 115, 118, 103]
def extAvif    : OdinString := #[46, 97, 118, 105, 102]
def extIco     : OdinString := #[46, 105, 99, 111]
def extPdf     : OdinString := #[46, 112, 100, 102]
def extJson    : OdinString := #[46, 106, 115, 111, 110]
def extJsonl   : OdinString := #[46, 106, 115, 111, 110, 108]
def extNdjson  : OdinString := #[46, 110, 100, 106, 115, 111, 110]
def extCsv     : OdinString := #[46, 99, 115, 118]
def extTsv     : OdinString := #[46, 116, 115, 118]
def extParquet : OdinString := #[46, 112, 97, 114, 113, 117, 101, 116]
def extTxt     : OdinString := #[46, 116, 120, 116]
def extLog     : OdinString := #[46, 108, 111, 103]
def extMd      : OdinString := #[46, 109, 100]
def extHtml    : OdinString := #[46, 104, 116, 109, 108]
def extHtm     : OdinString := #[46, 104, 116, 109]
def extXml     : OdinString := #[46, 120, 109, 108]
def extWasm    : OdinString := #[46, 119, 97, 115, 109]
def extZip     : OdinString := #[46, 122, 105, 112]
def extGz      : OdinString := #[46, 103, 122]
def extMp4     : OdinString := #[46, 109, 112, 52]
def extMp3     : OdinString := #[46, 109, 112, 51]

-- MIME type byte strings
def mimeOctet   : OdinString := #[97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 47, 111, 99, 116, 101, 116, 45, 115, 116, 114, 101, 97, 109]
def mimePng     : OdinString := #[105, 109, 97, 103, 101, 47, 112, 110, 103]
def mimeJpeg    : OdinString := #[105, 109, 97, 103, 101, 47, 106, 112, 101, 103]
def mimeGif     : OdinString := #[105, 109, 97, 103, 101, 47, 103, 105, 102]
def mimeWebp    : OdinString := #[105, 109, 97, 103, 101, 47, 119, 101, 98, 112]
def mimeSvg     : OdinString := #[105, 109, 97, 103, 101, 47, 115, 118, 103, 43, 120, 109, 108]
def mimeAvif    : OdinString := #[105, 109, 97, 103, 101, 47, 97, 118, 105, 102]
def mimeIco     : OdinString := #[105, 109, 97, 103, 101, 47, 120, 45, 105, 99, 111, 110]
def mimePdf     : OdinString := #[97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 47, 112, 100, 102]
def mimeJson    : OdinString := #[97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 47, 106, 115, 111, 110]
def mimeNdjson  : OdinString := #[97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 47, 120, 45, 110, 100, 106, 115, 111, 110]
def mimeCsv     : OdinString := #[116, 101, 120, 116, 47, 99, 115, 118]
def mimeTsv     : OdinString := #[116, 101, 120, 116, 47, 116, 97, 98, 45, 115, 101, 112, 97, 114, 97, 116, 101, 100, 45, 118, 97, 108, 117, 101, 115]
def mimeParquet : OdinString := #[97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 47, 118, 110, 100, 46, 97, 112, 97, 99, 104, 101, 46, 112, 97, 114, 113, 117, 101, 116]
def mimePlain   : OdinString := #[116, 101, 120, 116, 47, 112, 108, 97, 105, 110]
def mimeHtml    : OdinString := #[116, 101, 120, 116, 47, 104, 116, 109, 108]
def mimeXml     : OdinString := #[97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 47, 120, 109, 108]
def mimeWasm    : OdinString := #[97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 47, 119, 97, 115, 109]
def mimeZip     : OdinString := #[97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 47, 122, 105, 112]
def mimeGzip    : OdinString := #[97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 47, 103, 122, 105, 112]
def mimeMp4     : OdinString := #[118, 105, 100, 101, 111, 47, 109, 112, 52]
def mimeMp3     : OdinString := #[97, 117, 100, 105, 111, 47, 109, 112, 101, 103]

def sDotDot     : OdinString := #[46, 46]
def sDotSingle  : OdinString := #[46]
def sStar       : OdinString := #[42]
def sStarSlash  : OdinString := #[42, 47, 42]
def sSlashStar  : OdinString := #[47, 42]

/-- ASCII-only byte-string predicate (`< 128`). -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Pure ASCII case-insensitive equality. -/
def asciiEqualFold (u v : OdinString) : Bool :=
  u.size == v.size && odinAsciiEqualFoldAux u v 0 u.size

/-- Pure ASCII lowercase conversion (kernel-reducible). -/
def asciiToLowerStr (s : OdinString) : OdinString :=
  (s.toList.map odinAsciiToLower).toArray

/-- Pure suffix-match specification for `core:strings.has_suffix`. -/
def hasSuffixSpec (s suffix : OdinString) : Bool :=
  if s.size ≥ suffix.size then
    s.extract (s.size - suffix.size) s.size == suffix
  else
    false

/-- Pure `Option Nat` specification of `strings.last_index_byte`. -/
def lastByteIndexAux (s : OdinString) (c : U8) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    if h : n < s.size then
      if s[n]'h == c then some n
      else lastByteIndexAux s c n
    else lastByteIndexAux s c n

def lastByteIndex (s : OdinString) (c : U8) : Option Nat :=
  lastByteIndexAux s c s.size

/-- Pure `Option Nat` specification of `strings.index_byte`. -/
def firstByteIndexAux (s : OdinString) (c : U8) (i : Nat) : Option Nat :=
  if h : i < s.size then
    if s[i]'h == c then some i
    else firstByteIndexAux s c (i + 1)
  else none
termination_by s.size - i

def firstByteIndex (s : OdinString) (c : U8) : Option Nat :=
  firstByteIndexAux s c 0

/-- Pure `Option Nat` specification of `strings.index(s, sub)`. -/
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

/-- Pure specification of patched `s3/table.odin:parse_mode_and_format`:
    trims whitespace on `mode_s`/`fmt_s`, never leaks `.DATASET` on error, and rejects
    dataset-only formats (`parquet`, `csv`, `json`) in `BLOB` mode. -/
def parseModeAndFormatSpec (mode_s fmt_s : OdinString) :
    Table_Mode × Dataset_Format × OdinString :=
  let ms := odinStringTrimSpace mode_s
  let fs := odinStringTrimSpace fmt_s
  if asciiEqualFold ms sDataset then
    let low := asciiToLowerStr fs
    if low == #[] || low == sAuto then (.DATASET, .AUTO, #[])
    else if low == sParquet then (.DATASET, .PARQUET, #[])
    else if low == sCsv then (.DATASET, .CSV, #[])
    else if low == sJson then (.DATASET, .JSON, #[])
    else (.BLOB, .AUTO, sUnknownFmtPfx ++ fs ++ sQuote)
  else if ms != #[] && !asciiEqualFold ms sBlob then
    (.BLOB, .AUTO, sUnknownModePfx ++ ms ++ sQuote)
  else
    let low := asciiToLowerStr fs
    if low == #[] || low == sAuto then (.BLOB, .AUTO, #[])
    else if low == sParquet || low == sCsv || low == sJson then
      (.BLOB, .AUTO, sFmtReqDatasetPfx ++ fs ++ sFmtReqDatasetSfx)
    else
      (.BLOB, .AUTO, sUnknownFmtPfx ++ fs ++ sQuote)

/-- Exact extension-to-MIME dispatch table from `s3/table.odin:infer_content_type`. -/
def mimeForLowerExt (ext : OdinString) : OdinString :=
  if ext == extPng then mimePng
  else if ext == extJpg || ext == extJpeg then mimeJpeg
  else if ext == extGif then mimeGif
  else if ext == extWebp then mimeWebp
  else if ext == extSvg then mimeSvg
  else if ext == extAvif then mimeAvif
  else if ext == extIco then mimeIco
  else if ext == extPdf then mimePdf
  else if ext == extJson then mimeJson
  else if ext == extJsonl || ext == extNdjson then mimeNdjson
  else if ext == extCsv then mimeCsv
  else if ext == extTsv then mimeTsv
  else if ext == extParquet then mimeParquet
  else if ext == extTxt || ext == extLog || ext == extMd then mimePlain
  else if ext == extHtml || ext == extHtm then mimeHtml
  else if ext == extXml then mimeXml
  else if ext == extWasm then mimeWasm
  else if ext == extZip then mimeZip
  else if ext == extGz then mimeGzip
  else if ext == extMp4 then mimeMp4
  else if ext == extMp3 then mimeMp3
  else mimeOctet

/-- Predicate: `key`'s extension suffix (after last `.`, when present and after last `/`) is ASCII. -/
def hasAsciiExt (key : OdinString) : Prop :=
  match lastByteIndex key (46 : U8), lastByteIndex key (47 : U8) with
  | some d, none => isAsciiStr (key.extract d key.size)
  | some d, some sl => d ≥ sl → isAsciiStr (key.extract d key.size)
  | none, _ => True

/-- Pure specification of `s3/table.odin:infer_content_type`. -/
def inferContentTypeSpec (key : OdinString) : OdinString :=
  match lastByteIndex key (46 : U8) with
  | none => mimeOctet
  | some d =>
    match lastByteIndex key (47 : U8) with
    | some sl => if d < sl then mimeOctet else mimeForLowerExt (asciiToLowerStr (key.extract d key.size))
    | none => mimeForLowerExt (asciiToLowerStr (key.extract d key.size))

/-- Pure specification of `s3/table.odin:valid_segment_value`. -/
def validSegmentValueSpec (v : OdinString) : Bool :=
  v.size > 0 &&
  v != sDotSingle &&
  (firstByteIndex v (47 : U8)).isNone &&
  (firstByteIndex v (92 : U8)).isNone &&
  (firstByteIndex v (0 : U8)).isNone &&
  (firstSubIndex v sDotDot).isNone

/-- Pure per-entry matcher for `s3/table.odin:check_accept`. -/
def acceptRuleMatches (key content_type eff ext_mime raw : OdinString) : Bool :=
  let r := odinStringTrimSpace raw
  if r == #[] then false
  else if r == sStar || r == sStarSlash then true
  else if h0 : 0 < r.size then
    if r[0]'h0 == (46 : U8) then
      if key.size ≥ r.size then asciiEqualFold (key.extract (key.size - r.size) key.size) r
      else false
    else if hasSuffixSpec r sSlashStar then
      let px := r.extract 0 (r.size - 1)
      (eff.size > px.size && asciiEqualFold (eff.extract 0 px.size) px) ||
      (content_type == #[] && ext_mime.size > px.size && asciiEqualFold (ext_mime.extract 0 px.size) px)
    else
      asciiEqualFold eff r || (content_type == #[] && asciiEqualFold ext_mime r)
  else false

/-- Pure specification of `s3/table.odin:check_accept`. -/
def checkAcceptSpec (accept : OdinSlice OdinString) (key content_type : OdinString) : Bool :=
  if accept.size == 0 then true
  else
    let ext_mime := inferContentTypeSpec key
    let eff0 := odinStringTrimSpace content_type
    let eff1 := match firstByteIndex eff0 (59 : U8) with
      | some semi => odinStringTrimSpace (eff0.extract 0 semi)
      | none => eff0
    let eff := if eff1 == #[] then ext_mime else eff1
    accept.toList.any (fun raw => acceptRuleMatches key content_type eff ext_mime raw)

-- Concrete witnesses for `parse_mode_and_format`, `infer_content_type`, `valid_segment_value`, `check_accept`.
def strUpperBlob     : OdinString := #[66, 76, 79, 66]                                             -- "BLOB"
def strMixedDataset  : OdinString := #[68, 97, 116, 97, 115, 101, 116]                             -- "Dataset"
def strUpperParquet  : OdinString := #[80, 65, 82, 81, 85, 69, 84]                                 -- "PARQUET"
def strMixedCsv      : OdinString := #[67, 115, 118]                                               -- "Csv"
def strMixedJson     : OdinString := #[74, 115, 79, 110]                                           -- "JsOn"
def strUpperAuto     : OdinString := #[65, 85, 84, 79]                                             -- "AUTO"
def strBad           : OdinString := #[98, 97, 100]                                                -- "bad"
def strTsv           : OdinString := #[116, 115, 118]                                              -- "tsv"
def strJsonl         : OdinString := #[106, 115, 111, 110, 108]                                    -- "jsonl"
def strNdjson        : OdinString := #[110, 100, 106, 115, 111, 110]                               -- "ndjson"
def strSpacedDataset : OdinString := #[32, 100, 97, 116, 97, 115, 101, 116, 32]                    -- " dataset "
def strSpacedCsv     : OdinString := #[32, 99, 115, 118, 32]                                       -- " csv "

def strDirPngFile    : OdinString := #[100, 105, 114, 46, 112, 110, 103, 47, 102, 105, 108, 101]   -- "dir.png/file"
def strATarGz        : OdinString := #[97, 46, 116, 97, 114, 46, 103, 122]                         -- "a.tar.gz"
def strDirDotJson    : OdinString := #[100, 105, 114, 47, 46, 106, 115, 111, 110]                  -- "dir/.json"
def strTrailSlashPng : OdinString := #[97, 46, 112, 110, 103, 47]                                  -- "a.png/"
def strUpperPng      : OdinString := #[97, 46, 80, 78, 71]                                         -- "a.PNG"
def strMixedParquet  : OdinString := #[100, 46, 80, 97, 114, 113, 117, 101, 116]                   -- "d.Parquet"
def strUpperJsonl    : OdinString := #[101, 46, 74, 83, 79, 78, 76]                                -- "e.JSONL"
def strBinFile       : OdinString := #[102, 46, 98, 105, 110]                                      -- "f.bin"

def strSegOk         : OdinString := #[117, 115, 101, 114, 95, 52, 50]                             -- "user_42"
def strSegSlash      : OdinString := #[97, 47, 98]                                                 -- "a/b"
def strSegBackslash  : OdinString := #[97, 92, 98]                                                 -- "a\\b"
def strSegNul        : OdinString := #[97, 0, 98]                                                  -- "a\0b"
def strSegMidDotDot  : OdinString := #[97, 46, 46, 98]                                             -- "a..b"

def strSpaces        : OdinString := #[32, 32, 32]                                                 -- "   "
def strImageWild     : OdinString := #[105, 109, 97, 103, 101, 47, 42]                             -- "image/*"
def strPngWithParam  : OdinString := #[105, 109, 97, 103, 101, 47, 112, 110, 103, 59, 32, 99, 61, 49] -- "image/png; c=1"
def strEmptyParamCt  : OdinString := #[59, 32, 99, 61, 49]                                         -- "; c=1"
def strDataUpperCsv  : OdinString := #[100, 47, 50, 46, 67, 83, 86]                                -- "d/2.CSV"
def strPhotoPng      : OdinString := #[112, 46, 112, 110, 103]                                     -- "p.png"

end TinyQueryVerified.Stage22S3TableSpec
