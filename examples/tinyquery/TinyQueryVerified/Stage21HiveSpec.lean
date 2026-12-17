import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21HiveCaptured

open LeadinTrusted
open TinyQueryVerified.Stage21HiveCaptured

namespace TinyQueryVerified.Stage21HiveSpec

/-- ASCII hex digit predicate matching `core:encoding/hex.hex_digit` (`[0-9a-fA-F]`). -/
def isHexByte (b : U8) : Bool :=
  odinDigitVal b < 16

/-- Byte decoded from two valid ASCII hex digit bytes `(hi, lo)`. -/
def hexPairByte (hi lo : U8) : U8 :=
  UInt8.ofNat (odinDigitVal hi * 16 + odinDigitVal lo)

/-- Reference list-level specification of patched `hive.odin:hive_decode` (RFC 3986):
    valid `%XX` hex pairs decode to one byte, and all other bytes (including literal `'+'`
    and malformed/truncated `'%'`) are copied verbatim. -/
def expectedHiveDecodeList : List U8 → List U8
  | [] => []
  | b :: rest =>
    if b == (37 : U8) then
      match rest with
      | h1 :: h2 :: tail =>
        if isHexByte h1 && isHexByte h2 then
          hexPairByte h1 h2 :: expectedHiveDecodeList tail
        else
          b :: expectedHiveDecodeList (h1 :: h2 :: tail)
      | rest' => b :: expectedHiveDecodeList rest'
    else
      b :: expectedHiveDecodeList rest
termination_by xs => xs.length

/-- Reference array-level specification of `hive.odin:hive_decode`. -/
def expectedHiveDecode (s : OdinString) : OdinString :=
  (expectedHiveDecodeList s.toList).toArray

/-- Uppercase ASCII hex digit for nibble `n < 16`. -/
def hexUpperDigit (n : Nat) : U8 :=
  if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (55 + n)

/-- Minimal Hive encoder: percent-encodes `'%'` (`%25`), preserving all other bytes (including `'+'`). -/
def hiveEncodeList : List U8 → List U8
  | [] => []
  | b :: rest =>
    if b == (37 : U8) then
      (37 : U8) :: hexUpperDigit (b.toNat / 16) :: hexUpperDigit (b.toNat % 16) :: hiveEncodeList rest
    else
      b :: hiveEncodeList rest

def hiveEncode (s : OdinString) : OdinString :=
  (hiveEncodeList s.toList).toArray

/-- ASCII decimal digit predicate `'0'..'9'`. -/
def isAsciiDigit (b : U8) : Bool :=
  !(decide (b < (48 : U8)) || decide (b > (57 : U8)))

/-- Strict canonical decimal integer shape: optional leading `'-'` followed by `≥ 1`
    ASCII digits `'0'..'9'` (rejecting `'_'`, `'+'`, whitespace, etc.). -/
def isCanonicalDecimalStr (v : OdinString) : Bool :=
  if h : v.size = 0 then false
  else
    let start : Nat := if v[0]'(by omega) == (45 : U8) then 1 else 0
    decide (start < v.size) && (v.extract start v.size).all isAsciiDigit

/-- Reference specification of patched `hive.odin:hive_value_type`:
    strict canonical decimal shape AND base-10 `i64` parse success. -/
def expectedHiveValueType (v : OdinString) : Hive_Type :=
  if isCanonicalDecimalStr v then
    match odinStrconvParseInt v (10 : I64) with
    | .ok (_, true) => Hive_Type.INT
    | _ => Hive_Type.TEXT
  else Hive_Type.TEXT

/-- Partial order on `Hive_Type`: `INT ≤ TEXT`. -/
def hiveTypeLe (a b : Hive_Type) : Bool :=
  (a == Hive_Type.INT) || (b == Hive_Type.TEXT)

/-- Reference join specification of `hive.odin:hive_merge_type`. -/
def expectedHiveMergeType (a b : Hive_Type) : Hive_Type :=
  if a == Hive_Type.TEXT || b == Hive_Type.TEXT then Hive_Type.TEXT else Hive_Type.INT

-- Concrete ASCII test strings for malformed escapes, bugs, and boundary cases.
def strPctZZ     : OdinString := #[37, 90, 90]                                       -- "%ZZ"
def strPctA      : OdinString := #[37, 65]                                           -- "%A"
def strPct       : OdinString := #[37]                                               -- "%"
def strPct0x     : OdinString := #[37, 48, 120]                                      -- "%0x"
def strPct2f     : OdinString := #[37, 50, 102]                                      -- "%2f"
def strPct2F     : OdinString := #[37, 50, 70]                                       -- "%2F"
def strPctAB     : OdinString := #[37, 97, 66]                                       -- "%aB"
def strSlash     : OdinString := #[47]                                               -- "/"
def strByteAB    : OdinString := #[171]                                              -- 0xAB
def strAPlus     : OdinString := #[65, 43]                                           -- "A+"
def strASpace    : OdinString := #[65, 32]                                           -- "A "
def strPlus42    : OdinString := #[43, 52, 50]                                       -- "+42"
def strSpace42   : OdinString := #[32, 52, 50]                                       -- " 42"
def strPct2520   : OdinString := #[37, 50, 53, 50, 48]                               -- "%2520"
def strPct20     : OdinString := #[37, 50, 48]                                       -- "%20"
def strSpace     : OdinString := #[32]                                               -- " "
def strPct2B     : OdinString := #[37, 50, 66]                                       -- "%2B"
def strPlus      : OdinString := #[43]                                               -- "+"
def strMinus     : OdinString := #[45]                                               -- "-"
def strZero      : OdinString := #[48]                                               -- "0"
def str42        : OdinString := #[52, 50]                                           -- "42"
def strNeg42     : OdinString := #[45, 52, 50]                                       -- "-42"
def strI64Max    : OdinString := #[57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 55] -- "9223372036854775807"
def strI64Min    : OdinString := #[45, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56] -- "-9223372036854775808"
def strI64Over   : OdinString := #[57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56] -- "9223372036854775808"
def strPi        : OdinString := #[51, 46, 49, 52]                                   -- "3.14"
def str2024_01   : OdinString := #[50, 48, 50, 52, 95, 48, 49]                       -- "2024_01"
def str1_000     : OdinString := #[49, 95, 48, 48, 48]                               -- "1_000"
def strUnder0    : OdinString := #[95, 48]                                           -- "_0"
def strUnder2    : OdinString := #[95, 95]                                           -- "__"

end TinyQueryVerified.Stage21HiveSpec
