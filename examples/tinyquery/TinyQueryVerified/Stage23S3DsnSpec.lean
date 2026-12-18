import LeadinTrusted.Semantics
import TinyQueryVerified.Stage23S3DsnCaptured

open LeadinTrusted
open TinyQueryVerified.Stage23S3DsnCaptured

namespace TinyQueryVerified.Stage23S3DsnSpec

def sColonSlashSlash         : OdinString := #[58, 47, 47] -- "://"
def sSlash                   : OdinString := #[47] -- "/"
def sS3                      : OdinString := #[115, 51] -- "s3"
def sR2                      : OdinString := #[114, 50] -- "r2"
def sHttp                    : OdinString := #[104, 116, 116, 112] -- "http"
def sHttps                   : OdinString := #[104, 116, 116, 112, 115] -- "https"

/-- ASCII-only string predicate. -/
def isAsciiStr (s : OdinString) : Prop :=
  ∀ j (hj : j < s.size), s[j]'hj < (128 : U8)

/-- Pure ASCII lowercase conversion. -/
def asciiToLowerStr (s : OdinString) : OdinString :=
  s.map odinAsciiToLower

-- Golden / malformed URI witnesses for `split_uri_key`
def strS3Simple              : OdinString := #[115, 51, 58, 47, 47, 109, 121, 98, 117, 99, 107, 101, 116, 47, 100, 105, 114, 47, 102, 105, 108, 101, 46, 112, 97, 114, 113, 117, 101, 116] -- "s3://mybucket/dir/file.parquet"
def strS3Bucket              : OdinString := #[115, 51, 58, 47, 47, 109, 121, 98, 117, 99, 107, 101, 116] -- "s3://mybucket"
def strKeyDirFile            : OdinString := #[100, 105, 114, 47, 102, 105, 108, 101, 46, 112, 97, 114, 113, 117, 101, 116] -- "dir/file.parquet"
def strS3Query               : OdinString := #[32, 32, 115, 51, 58, 47, 47, 109, 121, 98, 117, 99, 107, 101, 116, 47, 97, 47, 98, 63, 114, 101, 103, 105, 111, 110, 61, 117, 115, 45, 119, 101, 115, 116, 45, 50, 38, 112, 97, 116, 104, 95, 115, 116, 121, 108, 101, 61, 49, 32, 32] -- "  s3://mybucket/a/b?region=us-west-2&path_style=1  "
def strS3BucketQuery         : OdinString := #[115, 51, 58, 47, 47, 109, 121, 98, 117, 99, 107, 101, 116, 63, 114, 101, 103, 105, 111, 110, 61, 117, 115, 45, 119, 101, 115, 116, 45, 50, 38, 112, 97, 116, 104, 95, 115, 116, 121, 108, 101, 61, 49] -- "s3://mybucket?region=us-west-2&path_style=1"
def strKeyAB                 : OdinString := #[97, 47, 98] -- "a/b"
def strR2Query               : OdinString := #[114, 50, 58, 47, 47, 97, 99, 99, 116, 45, 98, 107, 116, 47, 108, 111, 103, 115, 47, 50, 48, 50, 54, 46, 106, 115, 111, 110, 63, 97, 99, 99, 111, 117, 110, 116, 95, 105, 100, 61, 97, 98, 99] -- "r2://acct-bkt/logs/2026.json?account_id=abc"
def strR2BucketQuery         : OdinString := #[114, 50, 58, 47, 47, 97, 99, 99, 116, 45, 98, 107, 116, 63, 97, 99, 99, 111, 117, 110, 116, 95, 105, 100, 61, 97, 98, 99] -- "r2://acct-bkt?account_id=abc"
def strKeyLogs               : OdinString := #[108, 111, 103, 115, 47, 50, 48, 50, 54, 46, 106, 115, 111, 110] -- "logs/2026.json"
def strNoScheme              : OdinString := #[109, 121, 98, 117, 99, 107, 101, 116, 47, 107, 101, 121] -- "mybucket/key"
def strEmptyScheme           : OdinString := #[58, 47, 47, 109, 121, 98, 117, 99, 107, 101, 116, 47, 107, 101, 121] -- "://mybucket/key"
def strEmptyBucket           : OdinString := #[115, 51, 58, 47, 47, 47, 107, 101, 121] -- "s3:///key"
def strNoKey                 : OdinString := #[115, 51, 58, 47, 47, 109, 121, 98, 117, 99, 107, 101, 116] -- "s3://mybucket"
def strTrailSlash            : OdinString := #[115, 51, 58, 47, 47, 109, 121, 98, 117, 99, 107, 101, 116, 47] -- "s3://mybucket/"
def strSpaces                : OdinString := #[32, 32, 32, 9, 10, 32, 32] -- "   \t\n  "

-- Bugfix witnesses for `split_uri_key`
def strHttpUri               : OdinString := #[104, 116, 116, 112, 58, 47, 47, 108, 111, 99, 97, 108, 104, 111, 115, 116, 58, 57, 48, 48, 48, 47, 109, 121, 98, 117, 99, 107, 101, 116, 47, 100, 105, 114, 47, 102, 105, 108, 101, 46, 112, 97, 114, 113, 117, 101, 116] -- "http://localhost:9000/mybucket/dir/file.parquet"
def strHttpFixedBdsn         : OdinString := #[104, 116, 116, 112, 58, 47, 47, 108, 111, 99, 97, 108, 104, 111, 115, 116, 58, 57, 48, 48, 48, 47, 109, 121, 98, 117, 99, 107, 101, 116] -- "http://localhost:9000/mybucket"
def strHttpsUri              : OdinString := #[104, 116, 116, 112, 115, 58, 47, 47, 115, 51, 46, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 47, 109, 121, 98, 117, 99, 107, 101, 116, 47, 107, 101, 121, 46, 99, 115, 118] -- "https://s3.example.com/mybucket/key.csv"
def strHttpsFixedBdsn        : OdinString := #[104, 116, 116, 112, 115, 58, 47, 47, 115, 51, 46, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 47, 109, 121, 98, 117, 99, 107, 101, 116] -- "https://s3.example.com/mybucket"
def strKeyCsv                : OdinString := #[107, 101, 121, 46, 99, 115, 118] -- "key.csv"
def strFtpUri                : OdinString := #[102, 116, 112, 58, 47, 47, 98, 117, 99, 107, 101, 116, 47, 107, 101, 121] -- "ftp://bucket/key"
def strKeySimple             : OdinString := #[107, 101, 121] -- "key"
def strDoubleSlashUri        : OdinString := #[115, 51, 58, 47, 47, 98, 117, 99, 107, 101, 116, 47, 47, 112, 97, 116, 104, 47, 102, 105, 108, 101] -- "s3://bucket//path/file"
def strS3BucketPlain         : OdinString := #[115, 51, 58, 47, 47, 98, 117, 99, 107, 101, 116] -- "s3://bucket"
def strCleanPathFile         : OdinString := #[112, 97, 116, 104, 47, 102, 105, 108, 101] -- "path/file"
def strDanglingQUri          : OdinString := #[115, 51, 58, 47, 47, 98, 117, 99, 107, 101, 116, 47, 107, 63] -- "s3://bucket/k?"
def strKeyK                  : OdinString := #[107] -- "k"
def strFragUri               : OdinString := #[115, 51, 58, 47, 47, 98, 117, 99, 107, 101, 116, 47, 107, 35, 102, 114, 97, 103] -- "s3://bucket/k#frag"
def strFullDataFileCsv       : OdinString := #[100, 97, 116, 97, 47, 102, 105, 108, 101, 46, 99, 115, 118] -- "data/file.csv"

-- Witnesses for `full_s3_key`
def strPrefixData            : OdinString := #[100, 97, 116, 97] -- "data"
def strPrefixDataSlash       : OdinString := #[100, 97, 116, 97, 47] -- "data/"
def strRelSlashes            : OdinString := #[47, 47, 47, 97, 47, 98] -- "///a/b"
def strRelOnlySlashes        : OdinString := #[47, 47, 47] -- "///"
def strFullDataAB            : OdinString := #[100, 97, 116, 97, 47, 97, 47, 98] -- "data/a/b"
def strFileCsv               : OdinString := #[102, 105, 108, 101, 46, 99, 115, 118] -- "file.csv"
def strFullDoubleSlashFile   : OdinString := #[100, 97, 116, 97, 47, 47, 102, 105, 108, 101, 46, 99, 115, 118] -- "data//file.csv"

-- Witnesses for `uri_encode` / `uri_decode`
def strPctNul                : OdinString := #[37, 48, 48] -- "%00"
def strPctCrlf               : OdinString := #[97, 37, 48, 100, 37, 48, 97, 98] -- "a%0d%0ab"
def strCrlf                  : OdinString := #[97, 13, 10, 98] -- "a\r\nb"
def strPlus                  : OdinString := #[97, 43, 98] -- "a+b"
def strPctZZ                 : OdinString := #[37, 90, 90] -- "%ZZ"
def strPct2                  : OdinString := #[37, 50] -- "%2"
def strPct                   : OdinString := #[37] -- "%"
def strPct0x                 : OdinString := #[37, 48, 120] -- "%0x"
def strHelloSpace            : OdinString := #[104, 101, 108, 108, 111, 32, 119, 111, 114, 108, 100, 47, 97, 43, 98, 63, 99, 61, 49, 38, 100, 61, 50] -- "hello world/a+b?c=1&d=2"
def strHelloEncSlash         : OdinString := #[104, 101, 108, 108, 111, 37, 50, 48, 119, 111, 114, 108, 100, 37, 50, 70, 97, 37, 50, 66, 98, 37, 51, 70, 99, 37, 51, 68, 49, 37, 50, 54, 100, 37, 51, 68, 50] -- "hello%20world%2Fa%2Bb%3Fc%3D1%26d%3D2"
def strHelloKeepSlash        : OdinString := #[104, 101, 108, 108, 111, 37, 50, 48, 119, 111, 114, 108, 100, 47, 97, 37, 50, 66, 98, 37, 51, 70, 99, 37, 51, 68, 49, 37, 50, 54, 100, 37, 51, 68, 50] -- "hello%20world/a%2Bb%3Fc%3D1%26d%3D2"

/-- Pure `Option Nat` specification of `strings.index_byte` (structurally recursive for fast kernel reduction). -/
def firstByteIndexAux (s : OdinString) (c : U8) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h == c then some i
      else firstByteIndexAux s c (i + 1) rem
    else none

def firstByteIndex (s : OdinString) (c : U8) : Option Nat :=
  firstByteIndexAux s c 0 s.size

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

/-- Pure leading-slash trimmer (`strings.trim_left(s, "/")`). -/
def trimLeftSlashList : List U8 → List U8
  | [] => []
  | c :: rest => if c == (47 : U8) then trimLeftSlashList rest else c :: rest

def trimLeftSlash (s : OdinString) : OdinString :=
  (trimLeftSlashList s.toList).toArray

/-- Pure trailing-slash trimmer (`strings.trim_right(s, "/")`). -/
def trimRightSlash (s : OdinString) : OdinString :=
  odinStringTrimRightAux s sSlash s.size

/-- Pure specification of `http_os.odin:split_uri_key` (patched: strips `#frag`, drops dangling `?`,
validates `s3`/`r2`/`http`/`https` schemes, handles HTTP path-style `/bucket/key`, trims leading `/` on key). -/
def splitUriKeySpec (uri : OdinString) : OdinString × OdinString × Bool :=
  let trimmed := odinStringTrimSpace uri
  let base0 :=
    match firstByteIndex trimmed (35 : U8) with
    | some h => trimmed.extract 0 h
    | none => trimmed
  let (base, qpart) :=
    match firstByteIndex base0 (63 : U8) with
    | some q =>
      (base0.extract 0 q, if q + 1 < base0.size then base0.extract q base0.size else #[])
    | none => (base0, #[])
  match firstSubIndex base sColonSlashSlash with
  | some sep =>
    if sep = 0 then (#[], #[], false)
    else
      let scheme := asciiToLowerStr (base.extract 0 sep)
      let rest := base.extract (sep + 3) base.size
      if scheme == sS3 || scheme == sR2 then
        match firstByteIndex rest (47 : U8) with
        | some sl =>
          if sl = 0 then (#[], #[], false)
          else
            let k := trimLeftSlash (rest.extract (sl + 1) rest.size)
            if k.size == 0 then (#[], #[], false)
            else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ qpart, k, true)
        | none => (#[], #[], false)
      else if scheme == sHttp || scheme == sHttps then
        match firstByteIndex rest (47 : U8) with
        | some sl =>
          if sl = 0 then (#[], #[], false)
          else
            let after := trimLeftSlash (rest.extract (sl + 1) rest.size)
            match firstByteIndex after (47 : U8) with
            | some bsl =>
              if bsl = 0 then (#[], #[], false)
              else
                let k := trimLeftSlash (after.extract (bsl + 1) after.size)
                if k.size == 0 then (#[], #[], false)
                else (scheme ++ sColonSlashSlash ++ rest.extract 0 sl ++ sSlash ++ after.extract 0 bsl ++ qpart, k, true)
            | none => (#[], #[], false)
        | none => (#[], #[], false)
      else (#[], #[], false)
  | none => (#[], #[], false)

/-- Pure specification of `http_os.odin:full_s3_key` on a non-nil `DB` (patched: trims trailing `/` from prefix). -/
def fullS3KeySpec (pfx rel : OdinString) : OdinString :=
  let c := trimLeftSlash rel
  let p := trimRightSlash pfx
  if p == #[] then c
  else if c == #[] then p ++ sSlash
  else p ++ sSlash ++ c

/-- Pure specification of `http_os.odin:is_retryable_status`. -/
def isRetryableStatusSpec (status : I64) : Bool :=
  status == (429 : I64) || status == (500 : I64) || status == (502 : I64) ||
  status == (503 : I64) || status == (504 : I64)

/-- RFC 3986 unreserved byte predicate from `sigv4.odin:uri_encode`. -/
def isUriUnreserved (c : U8) : Bool :=
  (c >= (65 : U8) && c <= (90 : U8)) ||
  (c >= (97 : U8) && c <= (122 : U8)) ||
  (c >= (48 : U8) && c <= (57 : U8)) ||
  c == (45 : U8) || c == (95 : U8) || c == (46 : U8) || c == (126 : U8)

def hexUpperByte (n : Nat) : U8 :=
  if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (55 + n)

def uriEncodeByte (encode_slash : Bool) (c : U8) : List U8 :=
  if isUriUnreserved c || (!encode_slash && c == (47 : U8)) then [c]
  else [(37 : U8), hexUpperByte (c.toNat / 16), hexUpperByte (c.toNat % 16)]

def uriEncodeList (encode_slash : Bool) : List U8 → List U8
  | [] => []
  | c :: rest => uriEncodeByte encode_slash c ++ uriEncodeList encode_slash rest

/-- Pure specification of `sigv4.odin:uri_encode`. -/
def uriEncodeSpec (s : OdinString) (encode_slash : Bool) : OdinString :=
  (uriEncodeList encode_slash s.toList).toArray

def uriDecodeOptList : List U8 → Option (List U8)
  | [] => some []
  | c :: rest =>
    if c == (37 : U8) then
      match rest with
      | h1 :: h2 :: tail =>
        let r := odinHexDecodeSequence #[h1, h2]
        if r.2 then (uriDecodeOptList tail).map (r.1 :: ·) else none
      | _ => none
    else
      (uriDecodeOptList rest).map (c :: ·)

/-- Pure specification of `sigv4.odin:uri_decode` (all-or-nothing via `entity.percent_decode`). -/
def uriDecodeSpec (s : OdinString) : OdinString :=
  match uriDecodeOptList s.toList with
  | some out => out.toArray
  | none => s

/-- Helper DB constructor for `full_s3_key` tests. -/
def mkDBWithPrefix (pfx : OdinString) : DB :=
  { cfg := { prefix_ := pfx }, tables := () }

end TinyQueryVerified.Stage23S3DsnSpec
