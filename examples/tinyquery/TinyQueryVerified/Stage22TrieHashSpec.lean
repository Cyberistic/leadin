import LeadinTrusted.Semantics
import TinyQueryVerified.Stage22TrieHashCaptured

open LeadinTrusted
open TinyQueryVerified.Stage22TrieHashCaptured

namespace TinyQueryVerified.Stage22TrieHashSpec

/-- SplitMix64 mixing constants from `uop/extras/wcoj.odin`. -/
def smC1 : U64 := 0xbf58476d1ce4e5b9
def smC2 : U64 := 0x94d049bb133111eb
def smGamma : U64 := 0x9e3779b97f4a7c15
def ykSeed : U64 := 0x517cc1b727220a95

/-- Exact modular multiplicative inverses mod `2^64` of `smC1`, `smC2`, `smGamma`. -/
def smC1Inv : U64 := 0x96de1b173f119089
def smC2Inv : U64 := 0x319642b2d24d8ec3
def smGammaInv : U64 := 0xf1de83e19937733d

/-- Inverse of `x ↦ x ^^^ (x >>> k)` on `U64` when `3 * k ≥ 64` (used for `k ∈ {27, 30, 31}`). -/
def unXorShift64 (k : U64) (y : U64) : U64 :=
  let y1 := y ^^^ (y >>> k)
  y1 ^^^ (y1 >>> (k + k))

/-- Pure mathematical specification of `splitmix64`. -/
def splitmix64Spec (x : U64) : U64 :=
  let z1 := (x ^^^ (x >>> 30)) * smC1
  let z2 := (z1 ^^^ (z1 >>> 27)) * smC2
  z2 ^^^ (z2 >>> 31)

/-- Explicit two-sided inverse of `splitmix64Spec`. -/
def splitmix64Inv (y : U64) : U64 :=
  let z2 := unXorShift64 31 y
  let z1 := unXorShift64 27 (z2 * smC2Inv)
  unXorShift64 30 (z1 * smC1Inv)

/-- Pure mathematical specification of `trie_hash`. -/
def trieHashSpec (parent : I32) (key : I64) : U64 :=
  splitmix64Spec (i64ToU64 key ^^^ (u32ToU64 (i32ToU32 parent) * smGamma))

/-- Explicit inverse of `trieHashSpec parent` in `key`. -/
def trieHashInvKey (parent : I32) (h : U64) : I64 :=
  u64ToI64 (splitmix64Inv h ^^^ (u32ToU64 (i32ToU32 parent) * smGamma))

/-- Pure mathematical specification of `yk_hash1`. -/
def ykHash1Spec (k : I64) : U64 :=
  splitmix64Spec (i64ToU64 k + smGamma)

/-- Explicit two-sided inverse of `ykHash1Spec`. -/
def ykHash1Inv (h : U64) : I64 :=
  u64ToI64 (splitmix64Inv h - smGamma)

/-- Pure list-fold specification of `yk_hashn`. -/
def ykHashnList (ks : List I64) : U64 :=
  ks.foldl (fun h k => ykHash1Spec (u64ToI64 (h ^^^ i64ToU64 k))) ykSeed

/-- Exact total power-of-two capacity specification for ALL signed `i64` inputs:
    returns `8` for `n ≤ 4`, saturates to `2^62` for `n ≥ 2^61`, and otherwise
    returns the smallest power of two `2^k ≥ max(8, 2 * n)`. -/
def pow2CapNatAux : Nat → Nat → Nat → Nat
  | 0, cap, _ => cap
  | fuel + 1, cap, target =>
    if cap < target then pow2CapNatAux fuel (cap * 2) target else cap

def pow2CapSpec (n : Int) : Nat :=
  if n ≤ 4 then 8
  else if (2 ^ 61 : Int) ≤ n then 2 ^ 62
  else pow2CapNatAux 60 8 (2 * n.toNat)

/-- Predicate that `m` is an exact power of two `2^k` with `k ≥ 3`. -/
def IsPow2AtLeast8 (m : Nat) : Prop :=
  ∃ k : Nat, 3 ≤ k ∧ m = 2 ^ k

/-- Safe non-overflowing signed domain for `pow2_cap`: `-2^62 ≤ n ≤ 2^61`. -/
def Pow2CapSafe (n : I64) : Prop :=
  -(2 ^ 62 : Int) ≤ n.toInt ∧ n.toInt ≤ (2 ^ 61 : Int)

/-- Pure mathematical specification of `yk_key_eq_n` over an in-bounds slice region. -/
def ykKeyEqProp (ht_keys : OdinSlice I64) (base nk : Nat) (tup : OdinSlice I64) : Prop :=
  ∀ i : Nat, i < nk →
    ∀ (h1 : base + i < ht_keys.size) (h2 : i < tup.size),
      ht_keys[base + i]'h1 = tup[i]'h2

end TinyQueryVerified.Stage22TrieHashSpec
