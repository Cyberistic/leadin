import LeadinTrusted.Semantics
import TinyQueryVerified.Stage4.ParquetVarintCaptured

namespace TinyQueryVerified.Stage4.ParquetVarintSpec

open LeadinTrusted

/-- uvarint result for an empty / exhausted input: no bytes decoded. -/
def uvarintEmptySpec : U64 × I64 := ((0 : U64), (0 : I64))

/-- One LEB128 step: fold the low 7 bits of `b` into `acc` at position `i * 7`. -/
def leb128Step (acc : U64) (b : U8) (i : I64) : U64 :=
  acc ||| (u8ToU64 (b &&& (127 : U8)) <<< i64ToU64 (i * (7 : I64)))

/-- Exact mathematical ZigZag decoding into the integers.

For any `u : U64`, `u.toNat / 2 < 2 ^ 63`, so the result always lies in
`[-(2 ^ 63), 2 ^ 63 - 1]`: even `u` decode to nonnegative numbers and odd
`u` decode to negative numbers (`u = 0 ↦ 0`, `u = 1 ↦ -1`, `u = 2 ↦ 1`,
`u = 2 ^ 64 - 1 ↦ -(2 ^ 63)`). -/
def zigzagDecodeInt (u : U64) : Int :=
  if u.toNat % 2 = 0 then ((u.toNat / 2 : Nat) : Int)
  else -(((u.toNat / 2 : Nat) : Int) + 1)

/-- ZigZag decoding as TinyQuery computes it: `i64(u >> 1) ~ -i64(u & 1)`. -/
def zigzagDecodeSpec (u : U64) : I64 :=
  u64ToI64 (u >>> (1 : U64)) ^^^ (-(u64ToI64 (u &&& (1 : U64))))

/-- ZigZag encoding: `(n << 1) ~ (n >> 63)` with the sign bit of `n` replicated. -/
def zigzagEncodeSpec (n : I64) : U64 :=
  (i64ToU64 n <<< (1 : U64)) ^^^ (i64ToU64 (n >>> (63 : I64)))

/-- Even payload `u = 2 * k` decodes (mathematically) to `k`. -/
def zigzagDecodeEven (k : U64) : U64 := k <<< (1 : U64)

/-- Odd payload `u = 2 * k + 1` decodes (mathematically) to `-(k + 1)`. -/
def zigzagDecodeOdd (k : U64) : U64 := (k <<< (1 : U64)) ||| (1 : U64)

end TinyQueryVerified.Stage4.ParquetVarintSpec
