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

/-! ## 2. `scan_tag` Specification -/

def findByteAux (s : OdinString) (needle : U8) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h == needle then some i
      else findByteAux s needle (i + 1) rem
    else none

def findByte (s : OdinString) (needle : U8) : Option Nat :=
  findByteAux s needle 0 s.size

def findSubstrAux (s sub : OdinString) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if s.extract i (i + sub.size) == sub then some i
    else findSubstrAux s sub (i + 1) rem

def findSubstr (s sub : OdinString) : Option Nat :=
  if sub.size == 0 then some 0
  else if sub.size > s.size then none
  else findSubstrAux s sub 0 (s.size - sub.size + 1)

def scanTagOpen (tag : OdinString) : OdinString :=
  #[(60 : U8)] ++ tag

def scanTagClose (tag : OdinString) : OdinString :=
  #[(60 : U8), 47] ++ tag ++ #[(62 : U8)]

def scanTagAfterOpen (open_ close cur1 : OdinString) (next : OdinString → OdinString × Bool) : OdinString × Bool :=
  if h0 : 0 < cur1.size then
    let c0 := cur1[0]'h0
    if c0 == (47 : U8) && (if h1 : 1 < cur1.size then cur1[1]'h1 == (62 : U8) else false) then
      (#[], true)
    else if c0 != (62 : U8) && c0 != (32 : U8) && c0 != (9 : U8) && c0 != (13 : U8) && c0 != (10 : U8) then
      next cur1
    else
      match findByte cur1 (62 : U8) with
      | none => (#[], false)
      | some gt =>
        if hgt : 0 < gt ∧ gt - 1 < cur1.size then
          if cur1[gt - 1]'hgt.2 == (47 : U8) then
            (#[], true)
          else
            let body := cur1.extract (gt + 1) cur1.size
            match findSubstr body close with
            | some ci => (body.extract 0 ci, true)
            | none => (#[], false)
        else
          let body := cur1.extract (gt + 1) cur1.size
          match findSubstr body close with
          | some ci => (body.extract 0 ci, true)
          | none => (#[], false)
  else
    (#[], false)

def scanTagLoopSpec (open_ close cur : OdinString) : Nat → OdinString × Bool
  | 0 => (#[], false)
  | fuel + 1 =>
    if cur.size == 0 then (#[], false)
    else
      match findSubstr cur open_ with
      | none => (#[], false)
      | some i =>
        let cur1 := cur.extract (i + open_.size) cur.size
        scanTagAfterOpen open_ close cur1 (fun c => scanTagLoopSpec open_ close c fuel)

def scanTagSpec (src tag : OdinString) (fuel : Nat) : OdinString × Bool :=
  scanTagLoopSpec (scanTagOpen tag) (scanTagClose tag) src fuel

/-! ## 3. Concrete Golden & Edge-Case Vectors -/

def tagCode : OdinString := #[67, 111, 100, 101] -- "Code"

def vecAllSpecial : OdinString := #[38, 60, 62, 34, 39] -- "&<>\"'"
def vecAllSpecialEsc : OdinString :=
  #[38,97,109,112,59,38,108,116,59,38,103,116,59,38,113,117,111,116,59,38,97,112,111,115,59]

-- "<Code>NoSuchKey</Code>"
def vecCodeBasic : OdinString :=
  #[60,67,111,100,101,62,78,111,83,117,99,104,75,101,121,60,47,67,111,100,101,62]
def vecNoSuchKey : OdinString := #[78,111,83,117,99,104,75,101,121]

-- "<Code a=\"1\">Denied</Code>"
def vecCodeAttr : OdinString :=
  #[60,67,111,100,101,32,97,61,34,49,34,62,68,101,110,105,101,100,60,47,67,111,100,101,62]
def vecDenied : OdinString := #[68,101,110,105,101,100]

-- "<CodeExtra>bad</CodeExtra><Code>good</Code>"
def vecPrefixCollision : OdinString :=
  #[60,67,111,100,101,69,120,116,114,97,62,98,97,100,60,47,67,111,100,101,69,120,116,114,97,62,60,67,111,100,101,62,103,111,111,100,60,47,67,111,100,101,62]
def vecGood : OdinString := #[103,111,111,100]

-- "<Code/>" and "<Code a=\"1\"/>"
def vecSelfCloseBare : OdinString := #[60,67,111,100,101,47,62]
def vecSelfCloseAttr : OdinString := #[60,67,111,100,101,32,97,61,34,49,34,47,62]

-- "<Code/foo>err</Code>" (rejected)
def vecTagBugSlash : OdinString :=
  #[60,67,111,100,101,47,102,111,111,62,101,114,114,60,47,67,111,100,101,62]
-- "<Code>ok</Code >" (rejected)
def vecTagBugCloseWs : OdinString :=
  #[60,67,111,100,101,62,111,107,60,47,67,111,100,101,32,62]
-- "<Ok/>" (not found)
def vecOtherTag : OdinString := #[60,79,107,47,62]
-- "<Code>unclosed" (not found)
def vecUnclosed : OdinString := #[60,67,111,100,101,62,117,110,99,108,111,115,101,100]

end TinyQueryVerified.Stage20S3XmlSpec
