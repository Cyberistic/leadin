import LeadinTrusted.Semantics
import TinyQueryVerified.Stage22BsonCaptured

open LeadinTrusted
open TinyQueryVerified.Stage22BsonCaptured

namespace TinyQueryVerified.Stage22BsonSpec

/-!
# Stage 22 — Patched TinyQuery MongoDB BSON Binary Wire Decoder Spec

Pure mathematical specifications, wire-format encoders, and fix-verification witnesses
for patched `/Users/cyberistic/Documents/tinyquery/tinyquery/runtime/mongo/bson.odin`
(`read_i32`, `read_i64`, `read_f64`, `bson_elem`, `bson_find`, `bson_int`, `bson_text`).
-/

/-- Maximum BSON document size representable in the signed 32-bit BSON length header. -/
def bsonMaxDocSize : Int := 2147483647

def decodeU32LE (b0 b1 b2 b3 : U8) : U32 :=
  UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)

def decodeI32LE (b0 b1 b2 b3 : U8) : I32 :=
  u32ToI32 (decodeU32LE b0 b1 b2 b3)

def decodeI32LESlice (b : OdinSlice U8) (h : 4 ≤ b.size) : I32 :=
  decodeI32LE (b[0]'(by omega)) (b[1]'(by omega)) (b[2]'(by omega)) (b[3]'(by omega))

def encodeU32LE (u : U32) : Array U8 :=
  #[ (u &&& (0xFF : U32)).toUInt8
   , ((u >>> (8 : U32)) &&& (0xFF : U32)).toUInt8
   , ((u >>> (16 : U32)) &&& (0xFF : U32)).toUInt8
   , ((u >>> (24 : U32)) &&& (0xFF : U32)).toUInt8 ]

def encodeI32LE (v : I32) : Array U8 :=
  encodeU32LE v.toUInt32

def decodeU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : U8) : U64 :=
  UInt64.ofNat (
    b0.toNat +
    b1.toNat * 256 +
    b2.toNat * 65536 +
    b3.toNat * 16777216 +
    b4.toNat * 4294967296 +
    b5.toNat * 1099511627776 +
    b6.toNat * 281474976710656 +
    b7.toNat * 72057594037927936)

def decodeU64LESlice (b : OdinSlice U8) (h : 8 ≤ b.size) : U64 :=
  decodeU64LE
    (b[0]'(by omega)) (b[1]'(by omega)) (b[2]'(by omega)) (b[3]'(by omega))
    (b[4]'(by omega)) (b[5]'(by omega)) (b[6]'(by omega)) (b[7]'(by omega))

def decodeI64LE (b0 b1 b2 b3 b4 b5 b6 b7 : U8) : I64 :=
  u64ToI64 (decodeU64LE b0 b1 b2 b3 b4 b5 b6 b7)

def decodeI64LESlice (b : OdinSlice U8) (h : 8 ≤ b.size) : I64 :=
  decodeI64LE
    (b[0]'(by omega)) (b[1]'(by omega)) (b[2]'(by omega)) (b[3]'(by omega))
    (b[4]'(by omega)) (b[5]'(by omega)) (b[6]'(by omega)) (b[7]'(by omega))

def encodeU64LE (u : U64) : Array U8 :=
  #[ (u &&& (0xFF : U64)).toUInt8
   , ((u >>> (8 : U64)) &&& (0xFF : U64)).toUInt8
   , ((u >>> (16 : U64)) &&& (0xFF : U64)).toUInt8
   , ((u >>> (24 : U64)) &&& (0xFF : U64)).toUInt8
   , ((u >>> (32 : U64)) &&& (0xFF : U64)).toUInt8
   , ((u >>> (40 : U64)) &&& (0xFF : U64)).toUInt8
   , ((u >>> (48 : U64)) &&& (0xFF : U64)).toUInt8
   , ((u >>> (56 : U64)) &&& (0xFF : U64)).toUInt8 ]

def encodeI64LE (v : I64) : Array U8 :=
  encodeU64LE v.toUInt64

def isFixed8Kind (k : Kind) : Bool :=
  k.raw == (1 : U8) || k.raw == (9 : U8) || k.raw == (17 : U8) || k.raw == (18 : U8)

def isLenPrefixedKind (k : Kind) : Bool :=
  k.raw == (2 : U8) || k.raw == (13 : U8) || k.raw == (14 : U8) ||
  k.raw == (3 : U8) || k.raw == (4 : U8) || k.raw == (5 : U8)

def isZeroLenKind (k : Kind) : Bool :=
  k.raw == (10 : U8) || k.raw == (6 : U8) || k.raw == (255 : U8) || k.raw == (127 : U8)

def isStringLikeKind (k : Kind) : Bool :=
  (k == Kind.String || k == Kind.JS) || k == Kind.Symbol

def isSupportedBsonKind (k : Kind) : Bool :=
  isFixed8Kind k || isLenPrefixedKind k || k.raw == (11 : U8) ||
  k.raw == (7 : U8) || k.raw == (8 : U8) || k.raw == (16 : U8) || k.raw == (19 : U8) ||
  isZeroLenKind k

def lenPrefixedPayloadLen (k : Kind) (rawLen : Int) : Option Int :=
  if (k == Kind.String || k == Kind.JS) || k == Kind.Symbol then
    if rawLen < 1 then none else some (rawLen + 4)
  else if k == Kind.Binary then
    if rawLen < 0 then none else some (rawLen + 5)
  else
    if rawLen < 5 then none else some rawLen

def fixedKindPayloadLen (k : Kind) : Option Nat :=
  if isFixed8Kind k then some 8
  else if k.raw == (7 : U8) then some 12
  else if k.raw == (8 : U8) then some 1
  else if k.raw == (16 : U8) then some 4
  else if k.raw == (19 : U8) then some 16
  else if isZeroLenKind k then some 0
  else none

/-- Pure NUL-byte scanner starting at index `i`. Returns the first index `j ≥ i`
    with `doc[j] = 0`, or `doc.size` if none exists. -/
def findNulAux (doc : Array U8) (i : Nat) : Nat → Nat
  | 0 => i
  | rem + 1 =>
    if h : i < doc.size then
      if doc[i] != (0 : U8) then findNulAux doc (i + 1) rem
      else i
    else i

def findNul (doc : Array U8) (i : Nat) : Nat :=
  findNulAux doc i (doc.size - i)

/-- Exact pure specification of `bson_elem` across ALL positions `pos : I64` (overflow-free). -/
def bsonElemSpec (doc : OdinSlice U8) (pos : I64) : Elem × I64 × OdinBool :=
  if pos.toInt < 0 || pos.toInt > (doc.size : Int) - 2 then
    ({}, (0 : I64), false)
  else
    let p := pos.toInt.toNat
    if hp : p < doc.size then
      let kind : Kind := { raw := doc[p] }
      let start := p + 1
      let nulIdx := findNul doc start
      if nulIdx >= doc.size then
        ({}, (0 : I64), false)
      else
        let name : OdinString := doc.extract start nulIdx
        let valStart := nulIdx + 1
        let nOpt : Option Int :=
          if isFixed8Kind kind then some 8
          else if kind.raw == (11 : U8) then
            let j1 := findNul doc valStart
            if j1 >= doc.size then none
            else
              let j2 := findNul doc (j1 + 1)
              if j2 >= doc.size then none
              else some (((j2 + 1) - valStart : Nat) : Int)
          else if isLenPrefixedKind kind then
            if h4 : valStart + 4 ≤ doc.size then
              let rawLen := decodeI32LE
                (doc[valStart]'(by omega))
                (doc[valStart + 1]'(by omega))
                (doc[valStart + 2]'(by omega))
                (doc[valStart + 3]'(by omega))
              lenPrefixedPayloadLen kind rawLen.toInt
            else none
          else if kind.raw == (7 : U8) then some 12
          else if kind.raw == (8 : U8) then some 1
          else if kind.raw == (16 : U8) then some 4
          else if kind.raw == (19 : U8) then some 16
          else if isZeroLenKind kind then some 0
          else none
        match nOpt with
        | none => ({}, (0 : I64), false)
        | some n =>
          if n < 0 || n > (doc.size : Int) - (valStart : Int) then
            ({}, (0 : I64), false)
          else
            let valEnd := valStart + n.toNat
            if isStringLikeKind kind && doc[valEnd - 1]? != some (0 : U8) then
              ({}, (0 : I64), false)
            else
              let value : OdinSlice U8 := doc.extract valStart valEnd
              ({ kind := kind, name := name, value := value }, Int64.ofInt valEnd, true)
    else
      ({}, (0 : I64), false)

/-- Pure cursor-advancing specification of `bson_find`'s loop on the validated document body `doc[:docLen-1]`. -/
def bsonFindSpecAux (body : OdinSlice U8) (name : OdinString) (pos : Nat) : Nat → Elem × OdinBool
  | 0 => ({}, false)
  | rem + 1 =>
    if pos < body.size then
      let res := bsonElemSpec body (Int64.ofInt pos)
      let e := res.1
      let next := res.2.1
      let ok := res.2.2
      if !ok then ({}, false)
      else if e.name == name then (e, true)
      else
        if pos < next.toInt.toNat then
          bsonFindSpecAux body name next.toInt.toNat rem
        else
          ({}, false)
    else
      ({}, false)

/-- Exact pure specification of `bson_find`, validating document length header `[5, len(doc)]`
    and mandatory `0x00` EOO terminator at `doc[docLen - 1]`. -/
def bsonFindSpec (doc : OdinSlice U8) (name : OdinString) : Elem × OdinBool :=
  if h5 : 5 ≤ doc.size then
    let docLen := (decodeI32LESlice doc (by omega)).toInt
    if docLen < 5 || docLen > (doc.size : Int) then
      ({}, false)
    else
      let d := docLen.toNat
      if doc[d - 1]? != some (0 : U8) then
        ({}, false)
      else
        let body := doc.extract 0 (d - 1)
        bsonFindSpecAux body name 4 body.size
  else
    ({}, false)

/-- Exact pure specification of `bson_int` on non-overflowing documents. -/
def bsonIntSpec (doc : OdinSlice U8) (name : OdinString) : I64 × OdinBool :=
  let res := bsonFindSpec doc name
  let e := res.1
  let ok := res.2
  if !ok then ((0 : I64), false)
  else if e.kind.raw == (16 : U8) then
    if h4 : 4 ≤ e.value.size then
      (i32ToI64 (decodeI32LE
        (e.value[0]'(by omega))
        (e.value[1]'(by omega))
        (e.value[2]'(by omega))
        (e.value[3]'(by omega))), true)
    else ((0 : I64), false)
  else if e.kind.raw == (18 : U8) then
    if h8 : 8 ≤ e.value.size then
      (decodeI64LE
        (e.value[0]'(by omega))
        (e.value[1]'(by omega))
        (e.value[2]'(by omega))
        (e.value[3]'(by omega))
        (e.value[4]'(by omega))
        (e.value[5]'(by omega))
        (e.value[6]'(by omega))
        (e.value[7]'(by omega)), true)
    else ((0 : I64), false)
  else if e.kind.raw == (1 : U8) then
    if h8 : 8 ≤ e.value.size then
      (f64ToI64 (u64BitsToF64 (decodeU64LE
        (e.value[0]'(by omega))
        (e.value[1]'(by omega))
        (e.value[2]'(by omega))
        (e.value[3]'(by omega))
        (e.value[4]'(by omega))
        (e.value[5]'(by omega))
        (e.value[6]'(by omega))
        (e.value[7]'(by omega)))), true)
    else ((0 : I64), false)
  else ((0 : I64), false)

/-- Exact UB-free pure specification of `bson_text` on non-overflowing documents. -/
def bsonTextSpec (doc : OdinSlice U8) (name : OdinString) : OdinString × OdinBool :=
  let res := bsonFindSpec doc name
  let e := res.1
  let ok := res.2
  if !ok || e.kind != Kind.String then (#[], false)
  else (e.value.extract 4 (e.value.size - 1), true)

/-! ### Well-Formed BSON Wire Format Encoder -/

structure BsonField where
  kind : Kind
  name : OdinString
  payload : OdinSlice U8
  deriving DecidableEq, Repr, Inhabited

def noNulBytes (s : Array U8) : Prop :=
  ∀ j (hj : j < s.size), s[j] ≠ (0 : U8)

def wfBsonPayload (k : Kind) (payload : Array U8) : Prop :=
  if isFixed8Kind k then payload.size = 8
  else if k.raw == (7 : U8) then payload.size = 12
  else if k.raw == (8 : U8) then payload.size = 1
  else if k.raw == (16 : U8) then payload.size = 4
  else if k.raw == (19 : U8) then payload.size = 16
  else if isZeroLenKind k then payload.size = 0
  else if k.raw == (2 : U8) || k.raw == (13 : U8) || k.raw == (14 : U8) then
    ∃ (s : OdinString),
      (s.size + 1 : Int) ≤ 2147483647 ∧
      payload = encodeI32LE (Int32.ofInt (s.size + 1)) ++ s ++ #[(0 : U8)]
  else if k.raw == (5 : U8) then
    ∃ (subtype : U8) (data : Array U8),
      (data.size : Int) ≤ 2147483647 ∧
      payload = encodeI32LE (Int32.ofInt data.size) ++ #[subtype] ++ data
  else if k.raw == (3 : U8) || k.raw == (4 : U8) then
    5 ≤ payload.size ∧ (payload.size : Int) ≤ 2147483647 ∧
    ∃ (body : Array U8), payload = encodeI32LE (Int32.ofInt payload.size) ++ body
  else if k.raw == (11 : U8) then
    ∃ (pat opts : Array U8),
      noNulBytes pat ∧ noNulBytes opts ∧
      payload = pat ++ #[(0 : U8)] ++ opts ++ #[(0 : U8)]
  else False

def wfBsonField (f : BsonField) : Prop :=
  isSupportedBsonKind f.kind = true ∧
  noNulBytes f.name ∧
  wfBsonPayload f.kind f.payload

def encodeBsonField (f : BsonField) : Array U8 :=
  #[f.kind.raw] ++ f.name ++ #[(0 : U8)] ++ f.payload

def encodeBsonFields : List BsonField → Array U8
  | [] => #[]
  | f :: fs => encodeBsonField f ++ encodeBsonFields fs

def encodeBsonDoc (fs : List BsonField) : Array U8 :=
  let body := encodeBsonFields fs
  encodeI32LE (Int32.ofInt (4 + body.size + 1)) ++ body ++ #[(0 : U8)]

def lookupBsonField : List BsonField → OdinString → Option BsonField
  | [], _ => none
  | f :: fs, target => if f.name == target then some f else lookupBsonField fs target

def expectedFindField (fs : List BsonField) (target : OdinString) : Elem × OdinBool :=
  match lookupBsonField fs target with
  | some f => ({ kind := f.kind, name := f.name, value := f.payload }, true)
  | none => ({}, false)

def mkInt32Field (name : OdinString) (v : I32) : BsonField :=
  { kind := Kind.Int32, name := name, payload := encodeI32LE v }

def mkInt64Field (name : OdinString) (v : I64) : BsonField :=
  { kind := Kind.Int64, name := name, payload := encodeI64LE v }

def mkStringField (name : OdinString) (s : OdinString) : BsonField :=
  { kind := Kind.String
  , name := name
  , payload := encodeI32LE (Int32.ofInt (s.size + 1)) ++ s ++ #[(0 : U8)] }

/-! ### Concrete Crafted BSON Security & Bug Witnesses -/

/-- Crafted 12-byte BSON doc with valid length header (12) and EOO `0x00`,
    containing String field `"a"` whose BSON string length prefix is `0` (`00 00 00 00`).
    Rejected by `bson_elem`'s `raw_n < 1` guard (preventing `bson_text` slice OOB). -/
def docStringLenZero : OdinSlice U8 :=
  #[ (12 : U8), 0, 0, 0
   , 0x02, 0x61, 0x00
   , 0x00, 0x00, 0x00, 0x00
   , 0x00 ]

/-- Crafted 12-byte BSON doc with String field `"a"` whose length prefix is `-4` (`fc ff ff ff`).
    Rejected by `bson_elem`'s `raw_n < 1` guard. -/
def docStringLenNeg4 : OdinSlice U8 :=
  #[ (12 : U8), 0, 0, 0
   , 0x02, 0x61, 0x00
   , 0xfc, 0xff, 0xff, 0xff
   , 0x00 ]

/-- Crafted 13-byte BSON doc with String field `"a"` whose negative length is `-3` (`fd ff ff ff`).
    Rejected by `bson_elem`'s `raw_n < 1` guard (preventing phantom `Kind.Min_Key` smuggling). -/
def docStringLenNeg3Smuggle : OdinSlice U8 :=
  #[ (13 : U8), 0, 0, 0
   , 0x02, 0x61, 0x00
   , 0xfd, 0xff, 0xff, 0xff
   , 0x00
   , 0x00 ]

/-- Crafted 12-byte BSON doc with Binary field `"b"` whose negative length is `-5` (`fb ff ff ff`).
    Rejected by `bson_elem`'s `raw_n < 0` guard. -/
def docBinaryLenNeg5 : OdinSlice U8 :=
  #[ (12 : U8), 0, 0, 0
   , 0x05, 0x62, 0x00
   , 0xfb, 0xff, 0xff, 0xff
   , 0x00 ]

/-- Crafted 12-byte BSON doc with embedded Document field `"d"` whose length is `0` (`00 00 00 00`).
    Rejected by `bson_elem`'s `raw_n < 5` guard (BSON minimum document size is 5 bytes). -/
def docEmbeddedZeroLen : OdinSlice U8 :=
  #[ (12 : U8), 0, 0, 0
   , 0x03, 0x64, 0x00
   , 0x00, 0x00, 0x00, 0x00
   , 0x00 ]

/-- Crafted 14-byte BSON doc with String field `"s"` of length `2` whose bytes are `'a', 'b'`
    (missing mandatory trailing `0x00`). `bson_text` silently accepts and truncates `'b'`,
    returning `"a"`. -/
def docStringMissingNul : OdinSlice U8 :=
  #[ (14 : U8), 0, 0, 0
   , 0x02, 0x73, 0x00
   , 0x02, 0x00, 0x00, 0x00
   , 0x61, 0x62
   , 0x00 ]

/-- Malformed 12-byte buffer with bogus 4-byte length header `0xdeadbeef` and non-zero
    final byte `0xff` (missing BSON EOO `0x00`). `bson_find` and `bson_int` silently
    accept it and decode `"x" = 7`. -/
def docBogusHeaderAndEoo : OdinSlice U8 :=
  #[ 0xef, 0xbe, 0xad, 0xde
   , 0x10, 0x78, 0x00
   , 0x07, 0x00, 0x00, 0x00
   , 0xff ]

/-- Spec-valid 19-byte BSON document containing a `Kind.Regex` (`0x0b`) field `"r"`
    (pattern `"a"`, options `"i"`) followed by `Kind.Int32` field `"x" = 42`.
    Patched `bson_elem` parses `.Regex` cleanly and `bson_find`/`bson_int` locate `"x" = 42`. -/
def docRegexBeforeInt32 : OdinSlice U8 :=
  #[ (19 : U8), 0, 0, 0
   , 0x0b, 0x72, 0x00, 0x61, 0x00, 0x69, 0x00
   , 0x10, 0x78, 0x00, 0x2a, 0x00, 0x00, 0x00
   , 0x00 ]

end TinyQueryVerified.Stage22BsonSpec
