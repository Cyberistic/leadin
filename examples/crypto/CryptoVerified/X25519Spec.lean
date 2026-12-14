import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import CryptoVerified.X25519Captured

namespace CryptoVerified.X25519Spec

open LeadinTrusted
open CryptoVerified.X25519Captured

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

/-- Clear the top bit (bit 255) of a 32-byte little-endian u-coordinate per RFC 7748 §5. -/
def maskTopBit32 (bs : Fin 32 → U8) : Fin 32 → U8 :=
  fun i => if i.val = 31 then bs i &&& (127 : U8) else bs i

/-- Stack freshness: `n` consecutive allocation IDs starting at `base` are unallocated. -/
def stackFresh (h : SepHeap) (base : AllocId) (n : Nat) : Prop :=
  ∀ j : Nat, j < n → h (base + j) = none

/-- Constant `sqrt(-1) mod p25519` used in `field_curve25519/field.odin`. -/
def feSqrtM1Val : Nat :=
  eval51 (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
    (2117202627021982 : U64) (765476049583133 : U64)

/-- Bit `pos` (0-indexed LSB-first) of a 32-byte little-endian scalar. -/
def scalarBitSpec (bs : Fin 32 → U8) (pos : Nat) : Nat :=
  if h : pos / 8 < 32 then ((bs ⟨pos / 8, h⟩).toNat / 2 ^ (pos % 8)) % 2 else 0

/-- Modular subtraction in `F_{p25519}`. -/
def modSubP (a b : Nat) : Nat :=
  (a % p25519 + p25519 - b % p25519) % p25519

/-- One projective Montgomery differential-add-and-double step in `F_{p25519}`
    (RFC 7748 §5, with Monocypher's equivalent `BB + 121666 * E = AA + 121665 * E`). -/
def montLadderStep (x1 x2 z2 x3 z3 : Nat) : Nat × Nat × Nat × Nat :=
  let A  := (x2 + z2) % p25519
  let AA := (A * A) % p25519
  let B  := modSubP x2 z2
  let BB := (B * B) % p25519
  let E  := modSubP AA BB
  let C  := (x3 + z3) % p25519
  let D  := modSubP x3 z3
  let DA := (D * A) % p25519
  let CB := (C * B) % p25519
  let x3' := ((DA + CB) * (DA + CB)) % p25519
  let diff := modSubP DA CB
  let z3' := (x1 * ((diff * diff) % p25519)) % p25519
  let x2' := (AA * BB) % p25519
  let z2' := (E * ((BB + (121666 * E) % p25519) % p25519)) % p25519
  (x2', z2', x3', z3')

/-- Pure mathematical Montgomery ladder loop from bit `rem - 1` down to `0` (no swap-trick state). -/
def montLadderLoop (x1 : Nat) (s : Fin 32 → U8) :
    Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, st => st
  | k + 1, (x2, z2, x3, z3) =>
    let b := scalarBitSpec s k
    let (nx2, nz2, nx3, nz3) :=
      if b = 0 then
        montLadderStep x1 x2 z2 x3 z3
      else
        let (rx3, rz3, rx2, rz2) := montLadderStep x1 x3 z3 x2 z2
        (rx2, rz2, rx3, rz3)
    montLadderLoop x1 s k (nx2, nz2, nx3, nz3)

/-- Full 255-bit projective Montgomery ladder `(X2, Z2)` starting from `(1, 0, x1, 1)`. -/
def montLadder (x1 : Nat) (s : Fin 32 → U8) : Nat × Nat × Nat × Nat :=
  montLadderLoop (x1 % p25519) s 255 (1, 0, x1 % p25519, 1)

/-- Structurally recursive binary modular exponentiation mod `p25519` (`fuel` bits). -/
def powModP25519Aux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, base, exp, acc =>
    let acc' := if exp % 2 = 1 then (acc * base) % p25519 else acc
    let base' := (base * base) % p25519
    powModP25519Aux k base' (exp / 2) acc'

def powModP25519 (base exp : Nat) : Nat :=
  powModP25519Aux 256 (base % p25519) exp 1

/-- Euler's criterion predicate for non-zero elements of `F_{p25519}`:
    `a^((p25519 - 1)/2) ≡ ±1 (mod p25519)`. -/
def eulerNonZeroP25519 (a : Nat) : Prop :=
  (a ^ ((p25519 - 1) / 2)) % p25519 = 1 ∨
  (a ^ ((p25519 - 1) / 2)) % p25519 = p25519 - 1

/-- Convert a 32-element `Array U8` literal to `Fin 32 → U8` (for test vectors). -/
def arrToBytes32 (a : Array U8) (h : a.size = 32) : Fin 32 → U8 :=
  fun i => a[i.val]'(by omega)

/-- RFC 7748 §5.2 Test Vector 1: clamped scalar `a546e36b...ba449ac4`. -/
def rfc7748Vec1ScalarArr : Array U8 :=
  #[0xa0, 0x46, 0xe3, 0x6b, 0xf0, 0x52, 0x7c, 0x9d,
    0x3b, 0x16, 0x15, 0x4b, 0x82, 0x46, 0x5e, 0xdd,
    0x62, 0x14, 0x4c, 0x0a, 0xc1, 0xfc, 0x5a, 0x18,
    0x50, 0x6a, 0x22, 0x44, 0xba, 0x44, 0x9a, 0x44]

/-- RFC 7748 §5.2 Test Vector 1: input u-coordinate `e6db6867...d0ab1c4c`. -/
def rfc7748Vec1PointArr : Array U8 :=
  #[0xe6, 0xdb, 0x68, 0x67, 0x58, 0x30, 0x30, 0xdb,
    0x35, 0x94, 0xc1, 0xa4, 0x24, 0xb1, 0x5f, 0x7c,
    0x72, 0x66, 0x24, 0xec, 0x26, 0xb3, 0x35, 0x3b,
    0x10, 0xa9, 0x03, 0xa6, 0xd0, 0xab, 0x1c, 0x4c]

/-- RFC 7748 §5.2 Test Vector 1: expected output `c3da5537...77a28552` as a 256-bit LE integer. -/
def rfc7748Vec1ExpectedArr : Array U8 :=
  #[0xc3, 0xda, 0x55, 0x37, 0x9d, 0xe9, 0xc6, 0x90,
    0x8e, 0x94, 0xea, 0x4d, 0xf2, 0x8d, 0x08, 0x4f,
    0x32, 0xec, 0xcf, 0x03, 0x49, 0x1c, 0x71, 0xf7,
    0x54, 0xb4, 0x07, 0x55, 0x77, 0xa2, 0x85, 0x52]

def rfc7748Vec1Scalar : Fin 32 → U8 := arrToBytes32 rfc7748Vec1ScalarArr rfl
def rfc7748Vec1Point : Fin 32 → U8 := arrToBytes32 rfc7748Vec1PointArr rfl
def rfc7748Vec1Expected : Nat := evalBytes32 (arrToBytes32 rfc7748Vec1ExpectedArr rfl)

/-- RFC 7748 §6.1 Alice's private key (clamped) and X25519 basepoint `u = 9`. -/
def rfc7748AliceScalarArr : Array U8 :=
  #[0x70, 0x07, 0x6d, 0x0a, 0x73, 0x18, 0xa5, 0x7d,
    0x3c, 0x16, 0xc1, 0x72, 0x51, 0xb2, 0x66, 0x45,
    0xdf, 0x4c, 0x2f, 0x87, 0xeb, 0xc0, 0x99, 0x2a,
    0xb1, 0x77, 0xfb, 0xa5, 0x1d, 0xb9, 0x2c, 0x6a]

def rfc7748BasepointArr : Array U8 :=
  #[0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

def rfc7748AlicePubExpectedArr : Array U8 :=
  #[0x85, 0x20, 0xf0, 0x09, 0x89, 0x30, 0xa7, 0x54,
    0x74, 0x8b, 0x7d, 0xdc, 0xb4, 0x3e, 0xf7, 0x5a,
    0x0d, 0xbf, 0x3a, 0x0d, 0x26, 0x38, 0x1a, 0xf4,
    0xeb, 0xa4, 0xa9, 0x8e, 0xaa, 0x9b, 0x4e, 0x6a]

def rfc7748AliceScalar : Fin 32 → U8 := arrToBytes32 rfc7748AliceScalarArr rfl
def rfc7748Basepoint : Fin 32 → U8 := arrToBytes32 rfc7748BasepointArr rfl
def rfc7748AlicePubExpected : Nat := evalBytes32 (arrToBytes32 rfc7748AlicePubExpectedArr rfl)

end CryptoVerified.X25519Spec
