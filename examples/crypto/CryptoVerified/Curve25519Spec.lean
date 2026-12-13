import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import CryptoVerified.Curve25519Captured

namespace CryptoVerified.Curve25519Spec

open LeadinTrusted
open CryptoVerified.Curve25519Captured

def p25519 : Nat := 2 ^ 255 - 19

def eval51 (l0 l1 l2 l3 l4 : U64) : Nat :=
  l0.toNat + l1.toNat * 2 ^ 51 + l2.toNat * 2 ^ 102 + l3.toNat * 2 ^ 153 + l4.toNat * 2 ^ 204

def Canonical51 (l0 l1 l2 l3 l4 : U64) : Prop :=
  l0.toNat < 2 ^ 51 ∧ l1.toNat < 2 ^ 51 ∧ l2.toNat < 2 ^ 51 ∧
  l3.toNat < 2 ^ 51 ∧ l4.toNat < 2 ^ 51

def TightBound (l0 l1 l2 l3 l4 : U64) : Prop :=
  l0.toNat < 2 ^ 51 + 2 ^ 30 ∧ l1.toNat < 2 ^ 51 + 2 ^ 30 ∧ l2.toNat < 2 ^ 51 + 2 ^ 30 ∧
  l3.toNat < 2 ^ 51 + 2 ^ 30 ∧ l4.toNat < 2 ^ 51 + 2 ^ 30

def LooseBound (l0 l1 l2 l3 l4 : U64) : Prop :=
  l0.toNat < 2 ^ 53 ∧ l1.toNat < 2 ^ 53 ∧ l2.toNat < 2 ^ 53 ∧
  l3.toNat < 2 ^ 53 ∧ l4.toNat < 2 ^ 53

def feAlloc (h : SepHeap) (p : Ptr) : Prop :=
  p.offset = 0 ∧ ∃ blk : Block, h p.alloc = some blk ∧ 40 ≤ blk.size

def feAt (h : SepHeap) (p : Ptr) (l0 l1 l2 l3 l4 : U64) : Prop :=
  readArrU64LE h p 5 (0 : I64) = .ok l0 ∧
  readArrU64LE h p 5 (1 : I64) = .ok l1 ∧
  readArrU64LE h p 5 (2 : I64) = .ok l2 ∧
  readArrU64LE h p 5 (3 : I64) = .ok l3 ∧
  readArrU64LE h p 5 (4 : I64) = .ok l4

def bytes32Alloc (h : SepHeap) (p : Ptr) : Prop :=
  p.offset = 0 ∧ ∃ blk : Block, h p.alloc = some blk ∧ 32 ≤ blk.size

def bytes32At (h : SepHeap) (p : Ptr) (bs : Fin 32 → U8) : Prop :=
  ∀ i : Fin 32, readArrByte h p 32 (Int64.ofInt i.val) = .ok (bs i)

def evalBytes32Aux (bs : Fin 32 → U8) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if h : n < 32 then
      evalBytes32Aux bs n + (bs ⟨n, h⟩).toNat * 2 ^ (8 * n)
    else
      evalBytes32Aux bs n

def evalBytes32 (bs : Fin 32 → U8) : Nat :=
  evalBytes32Aux bs 32

def feSqrtM1Limbs : U64 × U64 × U64 × U64 × U64 :=
  ((1718705420411056 : U64), (234908883556509 : U64), (2233514472574048 : U64),
   (2117202627021982 : U64), (765476049583133 : U64))

end CryptoVerified.Curve25519Spec
