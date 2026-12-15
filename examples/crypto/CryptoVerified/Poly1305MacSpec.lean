import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import CryptoVerified.Poly1305MacCaptured

namespace CryptoVerified.Poly1305MacSpec

open LeadinTrusted
open CryptoVerified.Poly1305MacCaptured

/-- Poly1305 prime modulus `2^130 - 5`. -/
def p1305 : Nat := 2 ^ 130 - 5

/-- Value of a 3-limb radix `2^44 / 2^43 / 2^43` field element. -/
def eval4344 (l0 l1 l2 : U64) : Nat :=
  l0.toNat + l1.toNat * 2 ^ 44 + l2.toNat * 2 ^ 87

def TightOut4344 (l0 l1 l2 : U64) : Prop :=
  l0.toNat < 2 ^ 44 ∧ l1.toNat < 2 ^ 43 ∧ l2.toNat ≤ 2 ^ 43

def TightBound4344 (l0 l1 l2 : U64) : Prop :=
  l0.toNat < 2 ^ 44 + 2 ^ 20 ∧ l1.toNat < 2 ^ 43 + 2 ^ 20 ∧ l2.toNat < 2 ^ 43 + 2 ^ 20

def LooseBound4344 (l0 l1 l2 : U64) : Prop :=
  l0.toNat < 2 ^ 46 ∧ l1.toNat < 2 ^ 45 ∧ l2.toNat < 2 ^ 45

/-- Little-endian integer value of a byte list (RFC 8439 §2.5 `le_bytes_to_num`). -/
def leBytesToNat : List U8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leBytesToNat bs

/-- Little-endian integer value of a byte slice. -/
def leSliceToNat (s : OdinSlice U8) : Nat :=
  leBytesToNat s.toList

/-- Encode a natural number modulo `2^128` as 16 little-endian bytes (`num_to_16_le_bytes`). -/
def natTo16LeBytes (n : Nat) : OdinSlice U8 :=
  #[UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 256 ^ 2) % 256),
    UInt8.ofNat ((n / 256 ^ 3) % 256),
    UInt8.ofNat ((n / 256 ^ 4) % 256),
    UInt8.ofNat ((n / 256 ^ 5) % 256),
    UInt8.ofNat ((n / 256 ^ 6) % 256),
    UInt8.ofNat ((n / 256 ^ 7) % 256),
    UInt8.ofNat ((n / 256 ^ 8) % 256),
    UInt8.ofNat ((n / 256 ^ 9) % 256),
    UInt8.ofNat ((n / 256 ^ 10) % 256),
    UInt8.ofNat ((n / 256 ^ 11) % 256),
    UInt8.ofNat ((n / 256 ^ 12) % 256),
    UInt8.ofNat ((n / 256 ^ 13) % 256),
    UInt8.ofNat ((n / 256 ^ 14) % 256),
    UInt8.ofNat ((n / 256 ^ 15) % 256)]

/-- RFC 8439 §2.5.1 `clamp(r)`: clears top 4 bits of bytes 3,7,11,15 and bottom 2 bits of bytes 4,8,12. -/
def clampRNat (rLo rHi : U64) : Nat :=
  (rLo &&& (0x0ffffffc0fffffff : U64)).toNat +
    (rHi &&& (0x0ffffffc0ffffffc : U64)).toNat * 2 ^ 64

/-- RFC 8439 §2.5 clamped `r` directly from a 32-byte key slice. -/
def keyClampR (key : OdinSlice U8) : Nat :=
  let rLo : U64 := UInt64.ofNat (leBytesToNat (key.extract 0 8).toList)
  let rHi : U64 := UInt64.ofNat (leBytesToNat (key.extract 8 16).toList)
  clampRNat rLo rHi

/-- RFC 8439 §2.5 pad `s` directly from a 32-byte key slice (`le_bytes_to_num(key[16..31])`). -/
def keyPadS (key : OdinSlice U8) : Nat :=
  leBytesToNat (key.extract 16 32).toList

/-- Structurally recursive Poly1305 accumulator over 16-byte chunks (at most `steps` chunks). -/
def poly1305BlocksAccAux (r : Nat) : Nat → Nat → List U8 → Nat
  | 0, a, _ => a % p1305
  | _ + 1, a, [] => a % p1305
  | k + 1, a, b :: tail =>
    let bs := b :: tail
    let chunk := bs.take 16
    let rest := bs.drop 16
    let n := leBytesToNat chunk + 2 ^ (8 * chunk.length)
    poly1305BlocksAccAux r k (((a + n) * r) % p1305) rest

/-- RFC 8439 §2.5 Poly1305 accumulator over a list of bytes processed in 16-byte chunks.
    Each chunk `c` (length `1 ≤ |c| ≤ 16`) contributes `(a + (le_bytes_to_num c + 2^(8*|c|))) * r mod p1305`. -/
def poly1305BlocksAcc (r : Nat) (a : Nat) (bs : List U8) : Nat :=
  poly1305BlocksAccAux r (bs.length / 16 + 1) a bs

/-- Pure RFC 8439 §2.5 Poly1305 MAC integer `(acc + s) mod 2^128`. -/
def poly1305MacNat (key msg : OdinSlice U8) : Nat :=
  (poly1305BlocksAcc (keyClampR key) 0 msg.toList + keyPadS key) % 2 ^ 128

/-- Pure RFC 8439 §2.5 Poly1305 16-byte MAC tag. -/
def poly1305MacBytes (key msg : OdinSlice U8) : OdinSlice U8 :=
  natTo16LeBytes (poly1305MacNat key msg)

/-- Heap allocation predicate for a 3-limb `Tight_Field_Element` (`[3]u64`, 24 bytes) at offset 0. -/
def fe3Alloc (h : SepHeap) (p : Ptr) : Prop :=
  p.offset = 0 ∧ ∃ blk : Block, h p.alloc = some blk ∧ 24 ≤ blk.size

/-- Limb values stored at a `Tight_Field_Element` pointer. -/
def fe3At (h : SepHeap) (p : Ptr) (l0 l1 l2 : U64) : Prop :=
  readArrU64LE h p 3 (0 : I64) = .ok l0 ∧
  readArrU64LE h p 3 (1 : I64) = .ok l1 ∧
  readArrU64LE h p 3 (2 : I64) = .ok l2

/-- Heap allocation predicate for a byte buffer of at least `n` bytes at offset 0. -/
def bytesAlloc (h : SepHeap) (p : Ptr) (n : Nat) : Prop :=
  p.offset = 0 ∧ ∃ blk : Block, h p.alloc = some blk ∧ n ≤ blk.size

/-- Fresh stack slots `[stackBase .. stackBase + slots)` are unallocated in `h`. -/
def stackFresh (h : SepHeap) (stackBase : AllocId) (slots : Nat) : Prop :=
  ∀ i : Nat, i < slots → h (stackBase + i) = none

/-- All 6 field allocations of a `poly1305.Context` are pairwise distinct. -/
def ctxDisjoint (ctx : Context) : Prop :=
  ctx._r.alloc ≠ ctx._a.alloc ∧ ctx._r.alloc ≠ ctx._s.alloc ∧
  ctx._r.alloc ≠ ctx._buffer.alloc ∧ ctx._r.alloc ≠ ctx._leftover.alloc ∧
  ctx._r.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._a.alloc ≠ ctx._s.alloc ∧ ctx._a.alloc ≠ ctx._buffer.alloc ∧
  ctx._a.alloc ≠ ctx._leftover.alloc ∧ ctx._a.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._s.alloc ≠ ctx._buffer.alloc ∧ ctx._s.alloc ≠ ctx._leftover.alloc ∧
  ctx._s.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._buffer.alloc ≠ ctx._leftover.alloc ∧ ctx._buffer.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._leftover.alloc ≠ ctx._is_initialized.alloc

/-- `ctx` is validly allocated in `h` with disjoint fields of the exact Odin sizes. -/
def ctxAlloc (h : SepHeap) (ctx : Context) : Prop :=
  ctxDisjoint ctx ∧
  fe3Alloc h ctx._r ∧
  fe3Alloc h ctx._a ∧
  bytesAlloc h ctx._s 16 ∧
  bytesAlloc h ctx._buffer 16 ∧
  bytesAlloc h ctx._leftover 8 ∧
  bytesAlloc h ctx._is_initialized 1

/-- Frame relation: `h'` agrees with `h` on every allocation outside `ctx`. -/
def ctxFrame (ctx : Context) (h h' : SepHeap) : Prop :=
  ∀ k : AllocId,
    k ≠ ctx._r.alloc → k ≠ ctx._a.alloc → k ≠ ctx._s.alloc →
    k ≠ ctx._buffer.alloc → k ≠ ctx._leftover.alloc → k ≠ ctx._is_initialized.alloc →
    h' k = h k

/-- Every byte in `[0..n)` at pointer `p` is zero. -/
def allZeroBytes (h : SepHeap) (p : Ptr) (n : Nat) : Prop :=
  ∀ i : Nat, i < n → readArrByte h p n (Int64.ofInt i) = .ok (0 : U8)

/-- Sanitized (post-`reset`) `poly1305.Context`: all secret fields zeroed and uninitialized. -/
def ctxSanitized (h : SepHeap) (ctx : Context) : Prop :=
  ctxAlloc h ctx ∧
  allZeroBytes h ctx._r 24 ∧
  allZeroBytes h ctx._a 24 ∧
  allZeroBytes h ctx._s 16 ∧
  allZeroBytes h ctx._buffer 16 ∧
  readBoolByte h ctx._is_initialized = .ok false

/-- Active initialized `poly1305.Context` holding clamped key `r`, pad `s`, accumulator `acc (mod p1305)`,
    and `buf` (`buf.length < 16`) leftover bytes buffered in `ctx._buffer`. -/
def ctxState (h : SepHeap) (ctx : Context) (r s acc : Nat) (buf : List U8) : Prop :=
  ctxAlloc h ctx ∧
  readBoolByte h ctx._is_initialized = .ok true ∧
  (∃ r0 r1 r2, fe3At h ctx._r r0 r1 r2 ∧ TightOut4344 r0 r1 r2 ∧ eval4344 r0 r1 r2 = r) ∧
  (∃ a0 a1 a2, fe3At h ctx._a a0 a1 a2 ∧ TightOut4344 a0 a1 a2 ∧ eval4344 a0 a1 a2 % p1305 = acc % p1305) ∧
  (∃ s0 s1, readArrU64LE h ctx._s 2 (0 : I64) = .ok s0 ∧
            readArrU64LE h ctx._s 2 (1 : I64) = .ok s1 ∧
            s0.toNat + s1.toNat * 2 ^ 64 = s) ∧
  buf.length < 16 ∧
  readI64LE h ctx._leftover = .ok (Int64.ofInt buf.length) ∧
  (∀ i : Nat, (hi : i < buf.length) → readArrByte h ctx._buffer 16 (Int64.ofInt i) = .ok buf[i])

/-- Poly1305 accumulator for a sequence of full 16-byte blocks with constant high-bit `hibit` (`1` or `0`). -/
def poly1305FullBlocksAcc (r : Nat) (hibit : Nat) : Nat → Nat → List U8 → Nat
  | 0, a, _ => a % p1305
  | k + 1, a, bs =>
    if bs.length < 16 then a % p1305
    else
      let chunk := bs.take 16
      let rest := bs.drop 16
      let n := leBytesToNat chunk + hibit * 2 ^ 128
      poly1305FullBlocksAcc r hibit k (((a + n) * r) % p1305) rest

/-- RFC 8439 §2.5.2 32-byte one-time key. -/
def rfc8439Key252 : OdinSlice U8 :=
  #[0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33,
    0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06, 0xa8,
    0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd,
    0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49, 0xf5, 0x1b]

/-- RFC 8439 §2.5.2 34-byte message `"Cryptographic Forum Research Group"`. -/
def rfc8439Msg252 : OdinSlice U8 :=
  #[0x43, 0x72, 0x79, 0x70, 0x74, 0x6f, 0x67, 0x72,
    0x61, 0x70, 0x68, 0x69, 0x63, 0x20, 0x46, 0x6f,
    0x72, 0x75, 0x6d, 0x20, 0x52, 0x65, 0x73, 0x65,
    0x61, 0x72, 0x63, 0x68, 0x20, 0x47, 0x72, 0x6f,
    0x75, 0x70]

/-- RFC 8439 §2.5.2 expected 16-byte tag (`a8061dc1305136c6c22b8baf0c0127a9`). -/
def rfc8439Tag252 : OdinSlice U8 :=
  #[0xa8, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6,
    0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27, 0xa9]

end CryptoVerified.Poly1305MacSpec
