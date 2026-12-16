import LeadinTrusted.Semantics
import TinyQueryVerified.Stage20S3XmlCaptured

namespace TinyQueryVerified.Stage20S3XmlSpec

open LeadinTrusted
open TinyQueryVerified.Stage20S3XmlCaptured

/-! ## 1. `xml_escape` Specification -/

def xmlEscapeByte (b : U8) : OdinString :=
  if b == (38 : U8) then #[38, 97, 109, 112, 59]          -- "&amp;"
  else if b == (60 : U8) then #[38, 108, 116, 59]         -- "&lt;"
  else if b == (62 : U8) then #[38, 103, 116, 59]         -- "&gt;"
  else if b == (34 : U8) then #[38, 113, 117, 111, 116, 59] -- "&quot;"
  else if b == (39 : U8) then #[38, 97, 112, 111, 115, 59]  -- "&apos;"
  else #[b]

def isXmlSpecialByte (b : U8) : Bool :=
  b == (38 : U8) || b == (60 : U8) || b == (62 : U8) || b == (34 : U8) || b == (39 : U8)

def xmlEscapeAux (s : OdinString) (i : Nat) (acc : OdinString) : Nat → OdinString
  | 0 => acc
  | rem + 1 =>
    if h : i < s.size then
      xmlEscapeAux s (i + 1) (acc ++ xmlEscapeByte (s[i]'h)) rem
    else acc

def xmlEscapeSpec (s : OdinString) : OdinString :=
  xmlEscapeAux s 0 #[] s.size

/-! ## 2. `xml_unescape` Specification -/

def findByteAux (s : OdinString) (needle : U8) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h == needle then some i
      else findByteAux s needle (i + 1) rem
    else none

def findByte (s : OdinString) (needle : U8) : Option Nat :=
  findByteAux s needle 0 s.size

def isValidXmlCodepoint (code : U64) : Bool :=
  (code > (0 : U64)) && (code <= (1114111 : U64)) &&
  ((code < (55296 : U64)) || (code > (57343 : U64)))

/-- Predicate characterizing an invalid numeric character reference (`#...`) that violates
    XML 1.0 §4.1 (leading `'+'`, embedded `'_'`, or invalid Unicode scalar value `0`, surrogate,
    or `> 0x10FFFF`). -/
def isInvalidXmlNumericEntity (ent : OdinString) : Prop :=
  ∃ h1 : 1 < ent.size,
    ent[0]'(by omega) = (35 : U8) ∧
    let hex_m := if h2 : 2 < ent.size then ent[1]'(by omega) == (120 : U8) || ent[1]'(by omega) == (88 : U8) else false
    let numStr := if hex_m then ent.extract 2 ent.size else ent.extract 1 ent.size
    let base := if hex_m then 16 else 10
    (∃ hns : 0 < numStr.size, numStr[0]'hns = (43 : U8)) ∨
    (∃ j, ∃ hj : j < numStr.size, numStr[j]'hj = (95 : U8)) ∨
    isValidXmlCodepoint (odinParseU64Loop numStr base 0 0 0 numStr.size).1 = false

def decodeXmlEntity (ent : OdinString) : Option OdinString :=
  if ent == #[97, 109, 112] then some #[38]             -- "amp" -> "&"
  else if ent == #[108, 116] then some #[60]            -- "lt" -> "<"
  else if ent == #[103, 116] then some #[62]            -- "gt" -> ">"
  else if ent == #[113, 117, 111, 116] then some #[34]  -- "quot" -> "\""
  else if ent == #[97, 112, 111, 115] then some #[39]   -- "apos" -> "'"
  else if h1 : 1 < ent.size then
    if ent[0]'(by omega) == (35 : U8) then
      let hex_m : Bool :=
        if h2 : 2 < ent.size then
          ent[1]'(by omega) == (120 : U8) || ent[1]'(by omega) == (88 : U8)
        else false
      let numStr := if hex_m then ent.extract 2 ent.size else ent.extract 1 ent.size
      let base : Nat := if hex_m then 16 else 10
      if hns : 0 < numStr.size then
        if numStr[0]'hns != (43 : U8) && (findByte numStr (95 : U8)).isNone then
          let (code, pok) := odinParseU64Loop numStr base 0 0 0 numStr.size
          if pok && isValidXmlCodepoint code then
            let (rbuf, rlen) := odinUtf8EncodeRune (u64ToI32 code)
            some (rbuf.toArray.extract 0 rlen.toInt.toNat)
          else none
        else none
      else none
    else none
  else none

def xmlUnescapeLoopSpec (s : OdinString) (i : Nat) (acc : OdinString) : Nat → OdinString
  | 0 => acc
  | fuel + 1 =>
    if h : i < s.size then
      if s[i]'h == (38 : U8) then
        match findByte (s.extract i s.size) (59 : U8) with
        | some semi =>
          if semi > 1 then
            let ent := s.extract (i + 1) (i + semi)
            match decodeXmlEntity ent with
            | some rep => xmlUnescapeLoopSpec s (i + semi + 1) (acc ++ rep) fuel
            | none => xmlUnescapeLoopSpec s (i + 1) (acc.push (s[i]'h)) fuel
          else
            xmlUnescapeLoopSpec s (i + 1) (acc.push (s[i]'h)) fuel
        | none => xmlUnescapeLoopSpec s (i + 1) (acc.push (s[i]'h)) fuel
      else
        xmlUnescapeLoopSpec s (i + 1) (acc.push (s[i]'h)) fuel
    else acc

def xmlUnescapeSpec (s : OdinString) : OdinString :=
  match findByte s (38 : U8) with
  | none => s
  | some _ => xmlUnescapeLoopSpec s 0 #[] s.size

/-! ## 3. `strip_etag_quotes` and `xml_is_truncated` Specifications -/

def stripEtagQuotesSpec (raw : OdinString) : OdinString :=
  let u := xmlUnescapeSpec (odinStringTrimSpace raw)
  if h : 2 ≤ u.size then
    if u[0]'(by omega) == (34 : U8) && u[u.size - 1]'(by omega) == (34 : U8) then
      u.extract 1 (u.size - 1)
    else u
  else u

def isCleanEtag (e : OdinString) : Prop :=
  odinStringTrimSpace e = e ∧
  (∀ i (hi : i < e.size), e[i]'hi ≠ (38 : U8)) ∧
  ¬(∃ h : 2 ≤ e.size, e[0]'(by omega) = (34 : U8) ∧ e[e.size - 1]'(by omega) = (34 : U8))

def isAsciiString (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), (s[i]'hi) < (128 : U8)

def asciiCaseEq (u v : OdinString) : Bool :=
  if u.size != v.size then false
  else odinAsciiEqualFoldAux u v 0 u.size

def tagError : OdinString := #[69, 114, 114, 111, 114]              -- "Error"
def tagCode : OdinString := #[67, 111, 100, 101]                    -- "Code"
def tagMessage : OdinString := #[77, 101, 115, 115, 97, 103, 101]   -- "Message"
def tagIsTruncated : OdinString := #[73, 115, 84, 114, 117, 110, 99, 97, 116, 101, 100] -- "IsTruncated"
def strTrueLower : OdinString := #[116, 114, 117, 101]              -- "true"

/-! ## 4. Concrete Golden & Bug Counterexample Vectors -/

-- Escaping / unescaping golden vectors
def vecAllSpecial : OdinString := #[38, 60, 62, 34, 39] -- "&<>\"'"
def vecAllSpecialEsc : OdinString :=
  #[38,97,109,112,59,38,108,116,59,38,103,116,59,38,113,117,111,116,59,38,97,112,111,115,59]
-- "&#65;&#x42;&#x20AC;" -> "AB€" (#[65, 66, 0xE2, 0x82, 0xAC])
def vecNumEntities : OdinString :=
  #[38,35,54,53,59,38,35,120,52,50,59,38,35,120,50,48,65,67,59]
def vecNumEntitiesOut : OdinString := #[65, 66, 0xE2, 0x82, 0xAC]
-- "&unknown;" (preserved verbatim)
def vecUnknownEnt : OdinString := #[38,117,110,107,110,111,119,110,59]
-- "&foo&amp;" -> "&foo&"
def vecAmpThenValid : OdinString := #[38,102,111,111,38,97,109,112,59]
def vecAmpThenValidOut : OdinString := #[38,102,111,111,38]
-- "&#x110000;" (above U+10FFFF -> preserved verbatim)
def vecOutOfRangeCharRef : OdinString := #[38,35,120,49,49,48,48,48,48,59]

-- Former Stage 20 BUG vectors in xml_unescape (xml.odin:41-43), now REJECTED (preserved verbatim):
-- 1. XML 1.0 §4.1 forbids '+' and '_' in CharRef:
def vecBugPlusDec : OdinString := #[38,35,43,54,53,59]        -- "&#+65;" -> preserved verbatim
def vecBugUnderDec : OdinString := #[38,35,54,95,53,59]       -- "&#6_5;" -> preserved verbatim
def vecBugPlusHex : OdinString := #[38,35,120,43,52,49,59]    -- "&#x+41;" -> preserved verbatim
def vecBugUnderHex : OdinString := #[38,35,120,52,95,49,59]   -- "&#x4_1;" -> preserved verbatim
def vecLetterA : OdinString := #[65]                          -- "A"
-- 2. NUL and UTF-16 surrogate code points (0x0000, 0xD800..0xDFFF) now rejected (preserved verbatim):
def vecBugNulDec : OdinString := #[38,35,48,59]               -- "&#0;" -> preserved verbatim
def vecBugNulHex : OdinString := #[38,35,120,48,59]           -- "&#x0;" -> preserved verbatim
def vecBugSurrogateDec : OdinString := #[38,35,53,53,50,57,54,59] -- "&#55296;" -> preserved verbatim
def vecBugSurrogateHex : OdinString := #[38,35,120,68,56,48,48,59] -- "&#xD800;" -> preserved verbatim
def vecUtf8Replacement : OdinString := #[0xEF, 0xBF, 0xBD]    -- U+FFFD

-- strip_etag_quotes golden & non-idempotence bug vectors:
def vecEtagQuoted : OdinString := #[34, 97, 98, 99, 45, 51, 34]   -- "\"abc-3\""
def vecEtagEntSpaced : OdinString :=
  #[32,38,113,117,111,116,59,97,98,99,45,51,38,113,117,111,116,59,32] -- " &quot;abc-3&quot; "
def vecEtagClean : OdinString := #[97, 98, 99, 45, 51]            -- "abc-3"
-- Non-idempotence counterexamples:
def vecEtagDoubleQuote : OdinString := #[34, 34, 97, 98, 99, 34, 34] -- "\"\"abc\"\""
def vecEtagSingleQuote : OdinString := #[34, 97, 98, 99, 34]         -- "\"abc\""
def vecEtagAbc : OdinString := #[97, 98, 99]                         -- "abc"
def vecEtagSpacedInner : OdinString := #[34, 32, 97, 98, 99, 32, 34] -- "\" abc \""
def vecEtagSpacedMid : OdinString := #[32, 97, 98, 99, 32]           -- " abc "
def vecEtagDoubleEsc : OdinString :=
  #[38,97,109,112,59,113,117,111,116,59,97,98,99,38,97,109,112,59,113,117,111,116,59] -- "&amp;quot;abc&amp;quot;"
def vecEtagOnceEsc : OdinString :=
  #[38,113,117,111,116,59,97,98,99,38,113,117,111,116,59] -- "&quot;abc&quot;"

-- xml_next_tag bug counterexamples (xml.odin:75-89):
-- 1. Malformed open tag "<Code/foo>err</Code>" accepted as <Code>
def vecTagBugSlash : OdinString :=
  #[60,67,111,100,101,47,102,111,111,62,101,114,114,60,47,67,111,100,101,62]
def vecErrStr : OdinString := #[101, 114, 114] -- "err"
-- 2. Attribute containing '>' truncates open tag: "<Code a=\"1>2\">ok</Code>" -> inner = "2\">ok"
def vecTagBugAttrGt : OdinString :=
  #[60,67,111,100,101,32,97,61,34,49,62,50,34,62,111,107,60,47,67,111,100,101,62]
def vecAttrGtCorrupt : OdinString := #[50, 34, 62, 111, 107] -- "2\">ok"
-- 3. Nested same-name tags "<T><a><T>b</T></a></T>" break on inner </T>
def vecTagT : OdinString := #[84]
def vecTagBugNested : OdinString :=
  #[60,84,62,60,97,62,60,84,62,98,60,47,84,62,60,47,97,62,60,47,84,62]
def vecNestedInner : OdinString := #[60,97,62,60,84,62,98] -- "<a><T>b"
def vecNestedAfter : OdinString := #[60,47,97,62,60,47,84,62] -- "</a></T>"
-- 4. Valid XML 1.0 §3.1 closing tag whitespace "<Code>ok</Code >" rejected
def vecTagBugCloseWs : OdinString :=
  #[60,67,111,100,101,62,111,107,60,47,67,111,100,101,32,62]
-- 5. XML comment spoofing: "<!--<Code>Fake</Code>--><Code>Real</Code>" extracts "Fake"
def vecTagBugComment : OdinString :=
  #[60,33,45,45,60,67,111,100,101,62,70,97,107,101,60,47,67,111,100,101,62,45,45,62,60,67,111,100,101,62,82,101,97,108,60,47,67,111,100,101,62]
def vecFake : OdinString := #[70, 97, 107, 101] -- "Fake"

-- parse_s3_error golden vectors:
-- "<Error><Code>NoSuchKey</Code><Message>a&amp;b</Message></Error>"
def vecS3ErrFull : OdinString :=
  #[60,69,114,114,111,114,62,60,67,111,100,101,62,78,111,83,117,99,104,75,101,121,60,47,67,111,100,101,62,60,77,101,115,115,97,103,101,62,97,38,97,109,112,59,98,60,47,77,101,115,115,97,103,101,62,60,47,69,114,114,111,114,62]
def vecNoSuchKey : OdinString := #[78,111,83,117,99,104,75,101,121] -- "NoSuchKey"
def vecAampB : OdinString := #[97, 38, 98] -- "a&b"
-- Bare "<Code>Denied</Code>" (no <Error> wrapper)
def vecS3ErrBare : OdinString := #[60,67,111,100,101,62,68,101,110,105,101,100,60,47,67,111,100,101,62]
def vecDenied : OdinString := #[68,101,110,105,101,100] -- "Denied"
-- Non-error XML "<Ok/>"
def vecS3ErrNone : OdinString := #[60, 79, 107, 47, 62]

-- xml_is_truncated golden vectors:
-- "<IsTruncated>true</IsTruncated>"
def vecTruncTrue : OdinString :=
  #[60,73,115,84,114,117,110,99,97,116,101,100,62,116,114,117,101,60,47,73,115,84,114,117,110,99,97,116,101,100,62]
-- "<IsTruncated> TRUE </IsTruncated>"
def vecTruncUpperSp : OdinString :=
  #[60,73,115,84,114,117,110,99,97,116,101,100,62,32,84,82,85,69,32,60,47,73,115,84,114,117,110,99,97,116,101,100,62]
-- "<IsTruncated>false</IsTruncated>"
def vecTruncFalse : OdinString :=
  #[60,73,115,84,114,117,110,99,97,116,101,100,62,102,97,108,115,101,60,47,73,115,84,114,117,110,99,97,116,101,100,62]
-- "<IsTruncated/>"
def vecTruncSelfClose : OdinString :=
  #[60,73,115,84,114,117,110,99,97,116,101,100,47,62]

end TinyQueryVerified.Stage20S3XmlSpec
