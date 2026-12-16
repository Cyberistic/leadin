import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21WcojOrderCaptured

open LeadinTrusted
open TinyQueryVerified.Stage21WcojOrderCaptured

namespace TinyQueryVerified.Stage21WcojOrderSpec

/-- All-zero 256-bit shard mask. -/
def zeroMask : Vector U64 4 := #v[(0 : U64), (0 : U64), (0 : U64), (0 : U64)]

/-- All-ones 256-bit shard mask (`~u64(0)` in every word). -/
def fullMask : Vector U64 4 :=
  #v[(18446744073709551615 : U64), (18446744073709551615 : U64),
     (18446744073709551615 : U64), (18446744073709551615 : U64)]

/-- Bit `b ∈ [0, 256)` of a 256-bit `[4]u64` shard mask. -/
def maskBit (mask : Vector U64 4) (b : Nat) : Bool :=
  if h : b < 256 then
    ((mask[b / 64]'(by omega)).toNat / 2 ^ (b % 64)) % 2 == 1
  else
    false

/-- Number of set bits strictly below index `b` in a 256-bit `[4]u64` shard mask. -/
def maskPopcountBefore (mask : Vector U64 4) : Nat → Nat
  | 0 => 0
  | k + 1 => maskPopcountBefore mask k + (if maskBit mask k then 1 else 0)

/-- Total popcount of a 256-bit `[4]u64` shard mask. -/
def maskTotalPopcount (mask : Vector U64 4) : Nat :=
  maskPopcountBefore mask 256

/-- Structural invariant of a sparse popcount-indexed `Shard_Profile`:
    `cells.size` fits in `i64` and holds at least one entry per set bit in `sp.mask`. -/
def ValidShardProfile (sp : Shard_Profile) : Prop :=
  (sp.cells.size : Int) ≤ i64MaxInt ∧ maskTotalPopcount sp.mask ≤ sp.cells.size

/-- Non-negativity invariant on stored cell `l1` row counts. -/
def NonNegL1 (sp : Shard_Profile) : Prop :=
  ∀ (i : Nat) (hi : i < sp.cells.size), 0 ≤ sp.cells[i].l1.toInt

/-- Bitwise subset relation `m1 ⊆ m2` over all 256 shard bits. -/
def MaskSubset (m1 m2 : Vector U64 4) : Prop :=
  ∀ b, b < 256 → maskBit m1 b = true → maskBit m2 b = true

/-- Stored `l1` value at shard index `b` via popcount rank (0 if rank out of range). -/
def shardCellL1 (sp : Shard_Profile) (b : Nat) : Int :=
  let rk := maskPopcountBefore sp.mask b
  if h : rk < sp.cells.size then sp.cells[rk].l1.toInt else 0

/-- Exact unbounded mathematical sum of `l1` across active bits `< k` in `sp.mask & mask`. -/
def maskedL1SumAux (sp : Shard_Profile) (mask : Vector U64 4) : Nat → Int
  | 0 => 0
  | k + 1 =>
    maskedL1SumAux sp mask k +
    (if maskBit sp.mask k && maskBit mask k then shardCellL1 sp k else 0)

/-- Exact unbounded mathematical masked L1 sum over all 256 shards `0..255`. -/
def expectedMaskedL1Sum (sp : Shard_Profile) (mask : Vector U64 4) : Int :=
  maskedL1SumAux sp mask 256

/-- Concrete cell constructor for test/witness profiles. -/
def mkL1Cell (v : I64) : Shard_Cell :=
  { l1 := v }

/-- Witness profile with two live shards (bits 0 and 1), each with `l1 = i64MaxInt`,
    demonstrating that `uop.sat_add` prevents signed `i64` wraparound overflow. -/
def hugeL1Profile : Shard_Profile :=
  { mask := #v[(3 : U64), (0 : U64), (0 : U64), (0 : U64)],
    cells := #[mkL1Cell (Int64.ofInt i64MaxInt), mkL1Cell (Int64.ofInt i64MaxInt)] }

/-- Witness profile with one live shard (bit 0, `l1 = 10`) for the negative-fallback edge case. -/
def singleCellProfile : Shard_Profile :=
  { mask := #v[(1 : U64), (0 : U64), (0 : U64), (0 : U64)],
    cells := #[mkL1Cell (10 : I64)] }

/-- Malformed sparse profile whose `mask` claims 2 live shards (bits 0 and 1) while
    `cells` has length 1, triggering an OOB trap on shard 1. -/
def corruptSparseProfile : Shard_Profile :=
  { mask := #v[(3 : U64), (0 : U64), (0 : U64), (0 : U64)],
    cells := #[mkL1Cell (10 : I64)] }

end TinyQueryVerified.Stage21WcojOrderSpec
