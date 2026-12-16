import LeadinTrusted.Semantics
import TinyQueryVerified.Stage20ThriftCoreCaptured

open LeadinTrusted
open TinyQueryVerified.Stage20ThriftCoreCaptured

namespace TinyQueryVerified.Stage20ThriftCoreSpec

/-- Safe invariant for a Thrift Compact Protocol `CReader`:
    buffer size fits in `i64`, cursor lies in `[0, data.size]`, and struct nesting depth
    lies in `[0, 32]`. -/
def validReader (r : CReader) : Prop :=
  (r.data.size : Int) ≤ i64MaxInt ∧
  0 ≤ r.pos.toInt ∧
  r.pos.toInt ≤ (r.data.size : Int) ∧
  0 ≤ r.depth.toInt ∧
  r.depth.toInt ≤ 32

/-- Canonical unsigned LEB128 varint encoder (1..10 bytes, structurally bounded). -/
def encodeVarintAux : Nat → U64 → List U8
  | 0, _ => []
  | k + 1, u =>
    let lo : U8 := (u &&& (127 : U64)).toUInt8
    let rest : U64 := u >>> (7 : U64)
    if rest == (0 : U64) then [lo]
    else (lo ||| (128 : U8)) :: encodeVarintAux k rest

def encodeVarint (u : U64) : Array U8 :=
  (encodeVarintAux 10 u).toArray

/-- Mathematical Thrift ZigZag decoding of an unsigned `u64` into `Int`. -/
def thriftZigzagInt (u : U64) : Int :=
  if u.toNat % 2 = 0 then ((u.toNat / 2 : Nat) : Int)
  else -(((u.toNat / 2 : Nat) : Int) + 1)

/-- Mathematical Thrift ZigZag decoding into `I64`. -/
def thriftZigzagDecode (u : U64) : I64 :=
  Int64.ofInt (thriftZigzagInt u)

/-- Mathematical Thrift ZigZag encoding from `I64` into `U64`. -/
def zigzagEncode (x : I64) : U64 :=
  if x.toInt ≥ 0 then UInt64.ofNat (2 * x.toInt.toNat)
  else UInt64.ofNat (2 * (-x.toInt - 1).toNat + 1)

/-- Canonical Thrift binary encoding: length-prefixed byte payload. -/
def encodeBinary (payload : Array U8) : Array U8 :=
  encodeVarint (UInt64.ofNat payload.size) ++ payload

/-- Former Stage 20 9-byte attacker-controlled Thrift binary payload encoding `len = 2^63 - 1`.
    Previously caused signed `r.pos + n` overflow UB in `read_bytes`; now cleanly rejected
    with `Error.Corrupt_Metadata` and `#[]`. -/
def overflowBinaryPayload : Array U8 :=
  #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f]

/-- Former Stage 20 10-byte overlong varint encoding `2 * 2^63 = 2^64` (strictly overflows `u64`).
    Previously silently truncated to `0` with `Error.None`; now rejected with `Error.Corrupt_Metadata`. -/
def varint10thByteWrapZero : Array U8 :=
  #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02]

/-- Former Stage 20 10-byte overlong varint encoding `127 * 2^63` (`b = 0x7f` at `shift == 63`):
    Previously silently truncated to `2^63` with `Error.None`; now rejected with `Error.Corrupt_Metadata`. -/
def varint10thByteHighBits : Array U8 :=
  #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7f]

end TinyQueryVerified.Stage20ThriftCoreSpec
