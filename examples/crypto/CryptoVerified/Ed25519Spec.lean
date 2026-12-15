import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import CryptoVerified.Ed25519Captured

namespace CryptoVerified.Ed25519Spec

open LeadinTrusted
open CryptoVerified.Ed25519Captured

/-! ## Base Field `F_{p25519}` & Memory Predicates -/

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

/-- Clear the top bit (bit 255) of a 32-byte little-endian encoding (RFC 8032 §5.1.3). -/
def maskTopBit32 (bs : Fin 32 → U8) : Fin 32 → U8 :=
  fun i => if i.val = 31 then bs i &&& (127 : U8) else bs i

/-- Stack freshness: `n` consecutive allocation IDs starting at `base` are unallocated. -/
def stackFresh (h : SepHeap) (base : AllocId) (n : Nat) : Prop :=
  ∀ j : Nat, j < n → h (base + j) = none

/-- Constant `sqrt(-1) mod p25519` used in `field_curve25519/field.odin`. -/
def feSqrtM1Val : Nat :=
  eval51 (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
    (2117202627021982 : U64) (765476049583133 : U64)

/-- Euler's criterion predicate for non-zero elements of `F_{p25519}`. -/
def eulerNonZeroP25519 (a : Nat) : Prop :=
  (a ^ ((p25519 - 1) / 2)) % p25519 = 1 ∨
  (a ^ ((p25519 - 1) / 2)) % p25519 = p25519 - 1

/-- Convert a 32-element `Array U8` literal to `Fin 32 → U8`. -/
def arrToBytes32 (a : Array U8) (h : a.size = 32) : Fin 32 → U8 :=
  fun i => a[i.val]'(by omega)

/-- A tight field element stored at `p` representing natural value `v`. -/
def feTightVal (h : SepHeap) (p : Ptr) (v : Nat) : Prop :=
  ∃ l0 l1 l2 l3 l4 : U64, feAt h p l0 l1 l2 l3 l4 ∧ TightBound l0 l1 l2 l3 l4 ∧
    eval51 l0 l1 l2 l3 l4 = v

/-- A loose field element stored at `p` representing natural value `v`. -/
def feLooseVal (h : SepHeap) (p : Ptr) (v : Nat) : Prop :=
  ∃ l0 l1 l2 l3 l4 : U64, feAt h p l0 l1 l2 l3 l4 ∧ LooseBound l0 l1 l2 l3 l4 ∧
    eval51 l0 l1 l2 l3 l4 = v

/-! ## Edwards25519 Curve Constants (RFC 8032 §5.1) -/

/-- Curve constant `d = -121665 / 121666 mod p25519`. -/
def ed25519D : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- Precomputed `2 * d mod p25519`. -/
def ed25519D2 : Nat := (2 * ed25519D) % p25519

/-- Curve twist parameter `a = -1 mod p25519`. -/
def ed25519A : Nat := p25519 - 1

/-- RFC 8032 §5.1 basepoint `B` affine coordinates `(B_x, B_y)`. -/
def basepointX : Nat :=
  eval51 (1738742601995546 : U64) (1146398526822698 : U64) (2070867633025821 : U64)
    (562264141797630 : U64) (587772402128613 : U64)

def basepointY : Nat :=
  eval51 (1801439850948184 : U64) (1351079888211148 : U64) (450359962737049 : U64)
    (900719925474099 : U64) (1801439850948198 : U64)

def basepointT : Nat :=
  eval51 (1841354044333475 : U64) (16398895984059 : U64) (755974180946558 : U64)
    (900171276175154 : U64) (1821297809914039 : U64)

/-! ## Extended Twisted Edwards Coordinates & Group Law -/

/-- Extended homogeneous coordinates `(X : Y : Z : T)` with `x = X/Z, y = Y/Z, x*y = T/Z`. -/
structure ExtPt where
  X : Nat
  Y : Nat
  Z : Nat
  T : Nat
  deriving DecidableEq, Repr

/-- Neutral element `O = (0 : 1 : 1 : 0)`. -/
def extIdentity : ExtPt := { X := 0, Y := 1, Z := 1, T := 0 }

/-- RFC 8032 basepoint `B = (B_x : B_y : 1 : B_x * B_y)`. -/
def extBasepoint : ExtPt := { X := basepointX, Y := basepointY, Z := 1, T := basepointT }

/-- Modular subtraction in `F_{p25519}`. -/
def modSubP (a b : Nat) : Nat :=
  (a % p25519 + p25519 - b % p25519) % p25519

/-- Affine twisted Edwards25519 curve equation `-x^2 + y^2 ≡ 1 + d*x^2*y^2 (mod p25519)`,
    written without subtraction as `y^2 ≡ 1 + x^2 + d*x^2*y^2 (mod p25519)`. -/
def OnEdwardsCurve (x y : Nat) : Prop :=
  (y * y) % p25519 = (1 + x * x + ed25519D * (x * x % p25519) * (y * y % p25519)) % p25519

/-- Valid extended twisted Edwards point: `Z ≢ 0`, `X*Y ≡ T*Z`, and extended curve equation
    `Y^2 ≡ Z^2 + X^2 + d*T^2 (mod p25519)` (equivalent to `-x^2 + y^2 ≡ 1 + d*x^2*y^2` via `T = X*Y/Z`). -/
def ValidExtPt (P : ExtPt) : Prop :=
  P.Z % p25519 ≠ 0 ∧
  (P.X * P.Y) % p25519 = (P.T * P.Z) % p25519 ∧
  (P.Y * P.Y) % p25519 =
    (P.Z * P.Z + P.X * P.X + ed25519D * (P.T * P.T % p25519)) % p25519

/-- Projective point equivalence `(X1/Z1, Y1/Z1) = (X2/Z2, Y2/Z2)` in `F_{p25519}`. -/
def extEq (P Q : ExtPt) : Prop :=
  (P.X * Q.Z) % p25519 = (Q.X * P.Z) % p25519 ∧
  (P.Y * Q.Z) % p25519 = (Q.Y * P.Z) % p25519

/-- Extended point negation `-(X : Y : Z : T) = (-X : Y : Z : -T)`. -/
def extNeg (P : ExtPt) : ExtPt :=
  { X := modSubP 0 P.X, Y := P.Y % p25519, Z := P.Z % p25519, T := modSubP 0 P.T }

/-- Complete extended twisted Edwards addition (`add-2008-hwcd-3`, RFC 8032 §5.1.4). -/
def extAdd (P Q : ExtPt) : ExtPt :=
  let t0 := modSubP P.Y P.X
  let t1 := modSubP Q.Y Q.X
  let A  := (t0 * t1) % p25519
  let t2 := (P.Y + P.X) % p25519
  let t3 := (Q.Y + Q.X) % p25519
  let B  := (t2 * t3) % p25519
  let t4 := (ed25519D2 * Q.T) % p25519
  let C  := (P.T * t4) % p25519
  let t5 := (2 * Q.Z) % p25519
  let D  := (P.Z * t5) % p25519
  let E  := modSubP B A
  let F  := modSubP D C
  let G  := (D + C) % p25519
  let H  := (B + A) % p25519
  { X := (E * F) % p25519, Y := (G * H) % p25519, Z := (F * G) % p25519, T := (E * H) % p25519 }

/-- Extended twisted Edwards doubling (`dbl-2008-hwcd`, `a = -1`). -/
def extDouble (P : ExtPt) : ExtPt :=
  let A  := (P.X * P.X) % p25519
  let B  := (P.Y * P.Y) % p25519
  let C  := (2 * ((P.Z * P.Z) % p25519)) % p25519
  let D  := (ed25519A * A) % p25519
  let t1 := (P.X + P.Y) % p25519
  let t2 := (t1 * t1) % p25519
  let t3 := modSubP t2 A
  let E  := modSubP t3 B
  let G  := (D + B) % p25519
  let F  := modSubP G C
  let H  := modSubP D B
  { X := (E * F) % p25519, Y := (G * H) % p25519, Z := (F * G) % p25519, T := (E * H) % p25519 }

/-- Cofactor-8 multiplication `[8]P = 2(2(2P))`. -/
def extMul8 (P : ExtPt) : ExtPt :=
  extDouble (extDouble (extDouble P))

/-- Small-order predicate: `[8]P = O`. -/
def isSmallOrderPt (P : ExtPt) : Prop :=
  extEq (extMul8 P) extIdentity

/-- Pure extended coordinates equality mod `p25519` (all 4 coordinates congruent). -/
def extModEq (P Q : ExtPt) : Prop :=
  P.X % p25519 = Q.X % p25519 ∧ P.Y % p25519 = Q.Y % p25519 ∧
  P.Z % p25519 = Q.Z % p25519 ∧ P.T % p25519 = Q.T % p25519

/-! ## Heap Layout Predicates for `_edwards25519` Structs -/

/-- Pairwise disjointness of the 4 field blocks of a `Group_Element`. -/
def geDisjoint (g : Group_Element) : Prop :=
  g.x.alloc ≠ g.y.alloc ∧ g.x.alloc ≠ g.z.alloc ∧ g.x.alloc ≠ g.t.alloc ∧
  g.y.alloc ≠ g.z.alloc ∧ g.y.alloc ≠ g.t.alloc ∧ g.z.alloc ≠ g.t.alloc

def geAllocMem (g : Group_Element) (k : AllocId) : Prop :=
  k = g.x.alloc ∨ k = g.y.alloc ∨ k = g.z.alloc ∨ k = g.t.alloc

def geAlloc (h : SepHeap) (g : Group_Element) : Prop :=
  geDisjoint g ∧ feAlloc h g.x ∧ feAlloc h g.y ∧ feAlloc h g.z ∧ feAlloc h g.t

def geAt (h : SepHeap) (g : Group_Element) (P : ExtPt) : Prop :=
  feTightVal h g.x P.X ∧ feTightVal h g.y P.Y ∧ feTightVal h g.z P.Z ∧ feTightVal h g.t P.T

/-- Pairwise disjointness of the 4 field blocks of an `Addend_Group_Element`. -/
def addendDisjoint (g : Addend_Group_Element) : Prop :=
  g.y2_minus_x2.alloc ≠ g.y2_plus_x2.alloc ∧ g.y2_minus_x2.alloc ≠ g.k_times_t2.alloc ∧
  g.y2_minus_x2.alloc ≠ g.two_times_z2.alloc ∧ g.y2_plus_x2.alloc ≠ g.k_times_t2.alloc ∧
  g.y2_plus_x2.alloc ≠ g.two_times_z2.alloc ∧ g.k_times_t2.alloc ≠ g.two_times_z2.alloc

def addendAllocMem (g : Addend_Group_Element) (k : AllocId) : Prop :=
  k = g.y2_minus_x2.alloc ∨ k = g.y2_plus_x2.alloc ∨
  k = g.k_times_t2.alloc ∨ k = g.two_times_z2.alloc

def addendAlloc (h : SepHeap) (g : Addend_Group_Element) : Prop :=
  addendDisjoint g ∧
  feAlloc h g.y2_minus_x2 ∧ feAlloc h g.y2_plus_x2 ∧
  feAlloc h g.k_times_t2 ∧ feAlloc h g.two_times_z2

def addendAt (h : SepHeap) (g : Addend_Group_Element) (t1 t3 t4 t5 : Nat) : Prop :=
  feLooseVal h g.y2_minus_x2 t1 ∧ feLooseVal h g.y2_plus_x2 t3 ∧
  feTightVal h g.k_times_t2 t4 ∧ feLooseVal h g.two_times_z2 t5

def addScratchList (s : Add_Scratch) : List Ptr :=
  [s.A, s.B, s.C, s.D, s.E, s.F, s.G, s.H, s.t0, s.t2]

def addScratchAllocMem (s : Add_Scratch) (k : AllocId) : Prop :=
  k ∈ (addScratchList s).map Ptr.alloc

def addScratchAlloc (h : SepHeap) (s : Add_Scratch) : Prop :=
  ((addScratchList s).map Ptr.alloc).Nodup ∧ ∀ p ∈ addScratchList s, feAlloc h p

def doubleScratchList (s : Double_Scratch) : List Ptr :=
  [s.A, s.B, s.C, s.D, s.G, s.t0, s.t2, s.t3, s.E, s.F, s.H, s.t1]

def doubleScratchAllocMem (s : Double_Scratch) (k : AllocId) : Prop :=
  k ∈ (doubleScratchList s).map Ptr.alloc

def doubleScratchAlloc (h : SepHeap) (s : Double_Scratch) : Prop :=
  ((doubleScratchList s).map Ptr.alloc).Nodup ∧ ∀ p ∈ doubleScratchList s, feAlloc h p

/-- Disjointness between a `Group_Element` and any predicate on `AllocId`. -/
def geDisjointFrom (g : Group_Element) (P : AllocId → Prop) : Prop :=
  ¬ P g.x.alloc ∧ ¬ P g.y.alloc ∧ ¬ P g.z.alloc ∧ ¬ P g.t.alloc

/-! ## RFC 8032 Point Encoding & Concrete Vectors -/

/-- RFC 8032 §5.1.2 canonical point encoding predicate:
    `bs` encodes canonical affine `(x, y)` on Edwards25519 with `y` in bits 0..254
    and `x mod 2` in bit 255. -/
def rfc8032Encodes (bs : Fin 32 → U8) (x y : Nat) : Prop :=
  x < p25519 ∧ y < p25519 ∧ OnEdwardsCurve x y ∧
  evalBytes32 (maskTopBit32 bs) = y ∧
  (bs ⟨31, by omega⟩).toNat / 128 = x % 2

/-- RFC 8032 §5.1 encoded basepoint `B` (`58666666...66`). -/
def rfc8032BasepointArr : Array U8 :=
  #[0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66]

/-- RFC 8032 canonical neutral element `O = (0, 1)` (`010000...00`). -/
def rfc8032IdentityArr : Array U8 :=
  #[0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- Non-canonical `-0` encoding of identity `(0, 1)` with sign bit = 1 (`010000...80`),
    which RFC 8032 §5.1.3 rejects and Odin's `ge_bytes` erroneously emits on `ge_negate(O)` and `G + (-G)`. -/
def nonCanonNegZeroArr : Array U8 :=
  #[0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80]

def rfc8032BasepointBytes : Fin 32 → U8 := arrToBytes32 rfc8032BasepointArr rfl
def rfc8032IdentityBytes : Fin 32 → U8 := arrToBytes32 rfc8032IdentityArr rfl
def nonCanonNegZeroBytes : Fin 32 → U8 := arrToBytes32 nonCanonNegZeroArr rfl

end CryptoVerified.Ed25519Spec
