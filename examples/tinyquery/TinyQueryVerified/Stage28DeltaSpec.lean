import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28DeltaCaptured

open LeadinTrusted
open TinyQueryVerified.Stage28DeltaCaptured

namespace TinyQueryVerified.Stage28DeltaSpec

def z85Alpha : OdinString :=
  #[(48 : U8), (49 : U8), (50 : U8), (51 : U8), (52 : U8), (53 : U8), (54 : U8), (55 : U8), (56 : U8), (57 : U8),
    (97 : U8), (98 : U8), (99 : U8), (100 : U8), (101 : U8), (102 : U8), (103 : U8), (104 : U8), (105 : U8), (106 : U8),
    (107 : U8), (108 : U8), (109 : U8), (110 : U8), (111 : U8), (112 : U8), (113 : U8), (114 : U8), (115 : U8), (116 : U8),
    (117 : U8), (118 : U8), (119 : U8), (120 : U8), (121 : U8), (122 : U8),
    (65 : U8), (66 : U8), (67 : U8), (68 : U8), (69 : U8), (70 : U8), (71 : U8), (72 : U8), (73 : U8), (74 : U8),
    (75 : U8), (76 : U8), (77 : U8), (78 : U8), (79 : U8), (80 : U8), (81 : U8), (82 : U8), (83 : U8), (84 : U8),
    (85 : U8), (86 : U8), (87 : U8), (88 : U8), (89 : U8), (90 : U8),
    (46 : U8), (45 : U8), (58 : U8), (43 : U8), (61 : U8), (94 : U8), (33 : U8), (47 : U8), (42 : U8), (63 : U8),
    (38 : U8), (60 : U8), (62 : U8), (40 : U8), (41 : U8), (91 : U8), (93 : U8), (123 : U8), (125 : U8), (64 : U8),
    (37 : U8), (36 : U8), (35 : U8)]

/-- Exact Z85 digit decoding function (`-1` for invalid bytes, `0..84` for valid Z85 alphabet bytes). -/
def z85LutVal (c : Nat) : I8 :=
  if 48 ≤ c ∧ c ≤ 57 then Int8.ofInt (c - 48)            -- '0'..'9' -> 0..9
  else if 97 ≤ c ∧ c ≤ 122 then Int8.ofInt (c - 97 + 10) -- 'a'..'z' -> 10..35
  else if 65 ≤ c ∧ c ≤ 90 then Int8.ofInt (c - 65 + 36)  -- 'A'..'Z' -> 36..61
  else match c with
  | 46  => (62 : I8)  -- '.'
  | 45  => (63 : I8)  -- '-'
  | 58  => (64 : I8)  -- ':'
  | 43  => (65 : I8)  -- '+'
  | 61  => (66 : I8)  -- '='
  | 94  => (67 : I8)  -- '^'
  | 33  => (68 : I8)  -- '!'
  | 47  => (69 : I8)  -- '/'
  | 42  => (70 : I8)  -- '*'
  | 63  => (71 : I8)  -- '?'
  | 38  => (72 : I8)  -- '&'
  | 60  => (73 : I8)  -- '<'
  | 62  => (74 : I8)  -- '>'
  | 40  => (75 : I8)  -- '('
  | 41  => (76 : I8)  -- ')'
  | 91  => (77 : I8)  -- '['
  | 93  => (78 : I8)  -- ']'
  | 123 => (79 : I8)  -- '{'
  | 125 => (80 : I8)  -- '}'
  | 64  => (81 : I8)  -- '@'
  | 37  => (82 : I8)  -- '%'
  | 36  => (83 : I8)  -- '$'
  | 35  => (84 : I8)  -- '#'
  | _   => (-1 : I8)

def z85AlphaAt (d : Nat) : U8 :=
  if h : d < z85Alpha.size then z85Alpha[d] else (0 : U8)

def z85DigitOfByte (c : U8) : Option Nat :=
  if c.toNat < 128 then
    let v := z85LutVal c.toNat
    if v < (0 : I8) then none else some v.toInt.toNat
  else none

def u32FromBE4 (b0 b1 b2 b3 : U8) : U32 :=
  (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

def z85EncodeWordList (v : U32) : List U8 :=
  let n := v.toNat
  [ z85AlphaAt ((n / 52200625) % 85),
    z85AlphaAt ((n / 614125) % 85),
    z85AlphaAt ((n / 7225) % 85),
    z85AlphaAt ((n / 85) % 85),
    z85AlphaAt (n % 85) ]

def z85EncodeChunksAux : List U8 → List U8
  | b0 :: b1 :: b2 :: b3 :: rest => z85EncodeWordList (u32FromBE4 b0 b1 b2 b3) ++ z85EncodeChunksAux rest
  | _ => []

def z85EncodeSpec (src : OdinSlice U8) : OdinString × OdinBool :=
  if src.size % 4 != 0 then (#[], false)
  else ((z85EncodeChunksAux src.toList).toArray, true)

def u32ToBE4List (v : U32) : List U8 :=
  [ ((v >>> 24) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8,
    ((v >>> 8) &&& 0xFF).toUInt8,
    (v &&& 0xFF).toUInt8 ]

def z85DecodeChunk5 (c0 c1 c2 c3 c4 : U8) : Option (List U8) :=
  match z85DigitOfByte c0, z85DigitOfByte c1, z85DigitOfByte c2, z85DigitOfByte c3, z85DigitOfByte c4 with
  | some d0, some d1, some d2, some d3, some d4 =>
    let v : Nat := (((d0 * 85 + d1) * 85 + d2) * 85 + d3) * 85 + d4
    if v ≤ 0xFFFFFFFF then some (u32ToBE4List (UInt32.ofNat v))
    else none
  | _, _, _, _, _ => none

def z85DecodeChunksAux : List U8 → Option (List U8)
  | [] => some []
  | c0 :: c1 :: c2 :: c3 :: c4 :: rest =>
    match z85DecodeChunk5 c0 c1 c2 c3 c4 with
    | none => none
    | some bs =>
      match z85DecodeChunksAux rest with
      | none => none
      | some tail => some (bs ++ tail)
  | _ => none

def z85DecodeSpec (s : OdinString) : OdinSlice U8 × OdinBool :=
  if s.size % 5 != 0 then (#[], false)
  else if s.size == 0 then (#[], true)
  else
    match z85DecodeChunksAux s.toList with
    | none => (#[], false)
    | some bs => (bs.toArray, true)

def isAsciiDigit (b : U8) : Bool :=
  (48 : U8) ≤ b && b ≤ (57 : U8)

def jsonSuffix : OdinString :=
  #[(46 : U8), (106 : U8), (115 : U8), (111 : U8), (110 : U8)]

def decimalNatOfBytes (bs : List U8) : Nat :=
  bs.foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0

def parseDeltaCommitVersionSpec (filename : OdinString) : Option I64 :=
  if filename.size == 25 &&
     filename.extract 20 25 == jsonSuffix &&
     (filename.extract 0 20).toList.all isAsciiDigit then
    let n := decimalNatOfBytes (filename.extract 0 20).toList
    if n ≤ i64MaxInt.toNat then some (Int64.ofInt (Int.ofNat n))
    else none
  else none

def evalCellLessSpec (a b : eval_Cell) : OdinBool :=
  if a.kind != b.kind then false
  else match a.kind with
  | .INT    => decide (a.i < b.i)
  | .FLOAT  => decide (a.f < b.f)
  | .BOOL   => (!a.b) && b.b
  | .STRING => decide (odinStringCompare a.s b.s < (0 : I64))
  | .NULL   => false

end TinyQueryVerified.Stage28DeltaSpec
