import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import CryptoVerified.Poly1305Captured

namespace CryptoVerified.Poly1305Spec

open LeadinTrusted
open CryptoVerified.Poly1305Captured

def p1305 : Nat := 2 ^ 130 - 5

def eval4344 (l0 l1 l2 : U64) : Nat :=
  l0.toNat + l1.toNat * 2 ^ 44 + l2.toNat * 2 ^ 87

/-- Output limbs of `fe_carry`, `fe_carry_mul`, `fe_carry_square`, and `fe_from_bytes`:
    strictly `< 2^44`, `< 2^43`, and `≤ 2^43` (directly accepted by `fe_to_bytes` and `fe_add`/`fe_sub`/`fe_opp`). -/
def TightOut4344 (l0 l1 l2 : U64) : Prop :=
  l0.toNat < 2 ^ 44 ∧ l1.toNat < 2 ^ 43 ∧ l2.toNat ≤ 2 ^ 43

/-- Tight limbs accepted by `fe_add`, `fe_sub`, and `fe_opp`. -/
def TightBound4344 (l0 l1 l2 : U64) : Prop :=
  l0.toNat < 2 ^ 44 + 2 ^ 20 ∧ l1.toNat < 2 ^ 43 + 2 ^ 20 ∧ l2.toNat < 2 ^ 43 + 2 ^ 20

/-- Loose limbs produced by `fe_add`, `fe_sub`, `fe_opp` and accepted by `fe_carry`, `fe_carry_mul`, `fe_carry_square`. -/
def LooseBound4344 (l0 l1 l2 : U64) : Prop :=
  l0.toNat < 2 ^ 46 ∧ l1.toNat < 2 ^ 45 ∧ l2.toNat < 2 ^ 45

def fe3Alloc (h : SepHeap) (p : Ptr) : Prop :=
  p.offset = 0 ∧ ∃ blk : Block, h p.alloc = some blk ∧ 24 ≤ blk.size

def fe3At (h : SepHeap) (p : Ptr) (l0 l1 l2 : U64) : Prop :=
  readArrU64LE h p 3 (0 : I64) = .ok l0 ∧
  readArrU64LE h p 3 (1 : I64) = .ok l1 ∧
  readArrU64LE h p 3 (2 : I64) = .ok l2

def bytes32Alloc (h : SepHeap) (p : Ptr) : Prop :=
  p.offset = 0 ∧ ∃ blk : Block, h p.alloc = some blk ∧ 32 ≤ blk.size

def bytes17At (h : SepHeap) (p : Ptr) (bs : Fin 17 → U8) : Prop :=
  ∀ i : Fin 17, readArrByte h p 32 (Int64.ofInt i.val) = .ok (bs i)

def evalBytes17Aux (bs : Fin 17 → U8) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if h : n < 17 then
      evalBytes17Aux bs n + (bs ⟨n, h⟩).toNat * 2 ^ (8 * n)
    else
      evalBytes17Aux bs n

def evalBytes17 (bs : Fin 17 → U8) : Nat :=
  evalBytes17Aux bs 17

def evalSlice16Aux (s : OdinSlice U8) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if h : n < s.size then
      evalSlice16Aux s n + (s[n]'h).toNat * 2 ^ (8 * n)
    else
      evalSlice16Aux s n

def evalSlice16 (s : OdinSlice U8) : Nat :=
  evalSlice16Aux s 16

/-- RFC 8439 §2.5.2 clamped `r` key bytes (16 bytes LE). -/
def rfc8439RBytes : OdinSlice U8 :=
  #[0x85, 0xd6, 0xbe, 0x08, 0x54, 0x55, 0x6d, 0x03, 0x7c, 0x44, 0x52, 0x0e, 0x40, 0xd5, 0x06, 0x08]

/-- RFC 8439 §2.5.2 `s` key integer (little-endian `key[16..31]`). -/
def rfc8439S : Nat := 0x1bf54941aff6bf4afdb20dfb8a800301

/-- RFC 8439 §2.5.2 message `"Cryptographic Forum Research Group"` split into three 16-byte Poly1305 blocks. -/
def rfc8439Block0 : OdinSlice U8 :=
  #[67, 114, 121, 112, 116, 111, 103, 114, 97, 112, 104, 105, 99, 32, 70, 111]

def rfc8439Block1 : OdinSlice U8 :=
  #[114, 117, 109, 32, 82, 101, 115, 101, 97, 114, 99, 104, 32, 71, 114, 111]

def rfc8439Block2 : OdinSlice U8 :=
  #[117, 112, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Expected RFC 8439 §2.5.2 Poly1305 tag integer (`a8061dc1305136c6c22b8baf0c0127a9` little-endian). -/
def rfc8439ExpectedTag : Nat := 0xa927010caf8b2bc2c6365130c11d06a8

/-- One Poly1305 block accumulation step using the captured Odin procedures (`_blocks` loop body). -/
def poly1305BlockStep (h : SepHeap) (accP rP nP : Ptr) (blk : OdinSlice U8) (hibit : U8) : Result SepHeap := do
  let h1 ← fe_from_bytes h nP blk hibit
  let aRelax ← fe_relax_cast h1 accP
  let h2 ← fe_add h1 aRelax accP nP
  let aRelax2 ← fe_relax_cast h2 accP
  let rRelax ← fe_relax_cast h2 rP
  fe_carry_mul h2 accP aRelax2 rRelax

end CryptoVerified.Poly1305Spec
