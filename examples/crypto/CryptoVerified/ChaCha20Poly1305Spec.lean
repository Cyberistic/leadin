import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import CryptoVerified.Poly1305MacSpec
import CryptoVerified.ChaCha20Poly1305Captured

namespace CryptoVerified.ChaCha20Poly1305Spec

open LeadinTrusted
open CryptoVerified.Poly1305MacSpec
open CryptoVerified.ChaCha20Poly1305Captured

/-- Pure RFC 8439 §2.1 ChaCha20 quarter round on 4 `U32` words. -/
def chachaQR (a b c d : U32) : U32 × U32 × U32 × U32 :=
  let a1 := a + b
  let x1 := d ^^^ a1
  let d1 := (x1 <<< 16) ||| (x1 >>> 16)
  let c1 := c + d1
  let x2 := b ^^^ c1
  let b1 := (x2 <<< 12) ||| (x2 >>> 20)
  let a2 := a1 + b1
  let x3 := d1 ^^^ a2
  let d2 := (x3 <<< 8) ||| (x3 >>> 24)
  let c2 := c1 + d2
  let x4 := b1 ^^^ c2
  let b2 := (x4 <<< 7) ||| (x4 >>> 25)
  (a2, b2, c2, d2)

/-- Pure RFC 8439 §2.3 ChaCha20 state (16 `U32` words as a flat structure for fast kernel reduction). -/
structure ChaChaState where
  w0 : U32
  w1 : U32
  w2 : U32
  w3 : U32
  w4 : U32
  w5 : U32
  w6 : U32
  w7 : U32
  w8 : U32
  w9 : U32
  w10 : U32
  w11 : U32
  w12 : U32
  w13 : U32
  w14 : U32
  w15 : U32
  deriving DecidableEq, Repr

/-- One ChaCha20 double round (4 column quarter rounds + 4 diagonal quarter rounds). -/
def chachaDoubleRound (s : ChaChaState) : ChaChaState :=
  let (x0, x4, x8, x12) := chachaQR s.w0 s.w4 s.w8 s.w12
  let (x1, x5, x9, x13) := chachaQR s.w1 s.w5 s.w9 s.w13
  let (x2, x6, x10, x14) := chachaQR s.w2 s.w6 s.w10 s.w14
  let (x3, x7, x11, x15) := chachaQR s.w3 s.w7 s.w11 s.w15
  let (y0, y5, y10, y15) := chachaQR x0 x5 x10 x15
  let (y1, y6, y11, y12) := chachaQR x1 x6 x11 x12
  let (y2, y7, y8, y13) := chachaQR x2 x7 x8 x13
  let (y3, y4, y9, y14) := chachaQR x3 x4 x9 x14
  ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩

/-- Iterate `n` ChaCha20 double rounds. -/
def chachaRounds : Nat → ChaChaState → ChaChaState
  | 0, s => s
  | n + 1, s => chachaRounds n (chachaDoubleRound s)

/-- Load a little-endian `U32` at byte offset `off` (0 if out of range). -/
def getU32LE (b : OdinSlice U8) (off : Nat) : U32 :=
  let b0 := if h : off < b.size then b[off] else 0
  let b1 := if h : off + 1 < b.size then b[off + 1] else 0
  let b2 := if h : off + 2 < b.size then b[off + 2] else 0
  let b3 := if h : off + 3 < b.size then b[off + 3] else 0
  UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)

/-- Serialize a `U32` into 4 little-endian bytes. -/
def u32ToLeBytesList (w : U32) : List U8 :=
  [(w &&& 0xFF).toUInt8, ((w >>> 8) &&& 0xFF).toUInt8,
   ((w >>> 16) &&& 0xFF).toUInt8, ((w >>> 24) &&& 0xFF).toUInt8]

/-- Serialize 16 `U32` words to 64 little-endian bytes. -/
def stateToBytes64List (s : ChaChaState) : List U8 :=
  u32ToLeBytesList s.w0 ++ u32ToLeBytesList s.w1 ++ u32ToLeBytesList s.w2 ++ u32ToLeBytesList s.w3 ++
  u32ToLeBytesList s.w4 ++ u32ToLeBytesList s.w5 ++ u32ToLeBytesList s.w6 ++ u32ToLeBytesList s.w7 ++
  u32ToLeBytesList s.w8 ++ u32ToLeBytesList s.w9 ++ u32ToLeBytesList s.w10 ++ u32ToLeBytesList s.w11 ++
  u32ToLeBytesList s.w12 ++ u32ToLeBytesList s.w13 ++ u32ToLeBytesList s.w14 ++ u32ToLeBytesList s.w15

def stateToBytes64 (s : ChaChaState) : OdinSlice U8 :=
  (stateToBytes64List s).toArray

/-- RFC 8439 §2.3 initial ChaCha20 state matrix for 32-byte `key`, 32-bit `counter`, and 12-byte `nonce`. -/
def chachaInitState (key : OdinSlice U8) (counter : U32) (nonce : OdinSlice U8) : ChaChaState :=
  ⟨(0x61707865 : U32), (0x3320646e : U32), (0x79622d32 : U32), (0x6b206574 : U32),
   getU32LE key 0, getU32LE key 4, getU32LE key 8, getU32LE key 12,
   getU32LE key 16, getU32LE key 20, getU32LE key 24, getU32LE key 28,
   counter, getU32LE nonce 0, getU32LE nonce 4, getU32LE nonce 8⟩

/-- RFC 8439 §2.3 ChaCha20 block function: 20 rounds (10 double rounds) + feedforward addition -> 64 bytes. -/
def chacha20BlockWords (s : ChaChaState) : ChaChaState :=
  let w := chachaRounds 10 s
  ⟨w.w0 + s.w0, w.w1 + s.w1, w.w2 + s.w2, w.w3 + s.w3,
   w.w4 + s.w4, w.w5 + s.w5, w.w6 + s.w6, w.w7 + s.w7,
   w.w8 + s.w8, w.w9 + s.w9, w.w10 + s.w10, w.w11 + s.w11,
   w.w12 + s.w12, w.w13 + s.w13, w.w14 + s.w14, w.w15 + s.w15⟩

def chacha20Block (key : OdinSlice U8) (counter : U32) (nonce : OdinSlice U8) : OdinSlice U8 :=
  stateToBytes64 (chacha20BlockWords (chachaInitState key counter nonce))

/-- Pure draft-irtf-cfrg-xchacha §2.2 HChaCha20 subkey derivation (32 bytes). -/
def hchacha20Spec (key iv16 : OdinSlice U8) : OdinSlice U8 :=
  let s : ChaChaState :=
    ⟨(0x61707865 : U32), (0x3320646e : U32), (0x79622d32 : U32), (0x6b206574 : U32),
     getU32LE key 0, getU32LE key 4, getU32LE key 8, getU32LE key 12,
     getU32LE key 16, getU32LE key 20, getU32LE key 24, getU32LE key 28,
     getU32LE iv16 0, getU32LE iv16 4, getU32LE iv16 8, getU32LE iv16 12⟩
  let w := chachaRounds 10 s
  (u32ToLeBytesList w.w0 ++ u32ToLeBytesList w.w1 ++ u32ToLeBytesList w.w2 ++ u32ToLeBytesList w.w3 ++
   u32ToLeBytesList w.w12 ++ u32ToLeBytesList w.w13 ++ u32ToLeBytesList w.w14 ++ u32ToLeBytesList w.w15).toArray

/-- Generate `n` consecutive 64-byte ChaCha20 keystream blocks starting at `counter`. -/
def chacha20KeystreamBlocks (key : OdinSlice U8) (counter : U32) (nonce : OdinSlice U8) : Nat → List U8
  | 0 => []
  | k + 1 =>
    stateToBytes64List (chacha20BlockWords (chachaInitState key counter nonce)) ++
      chacha20KeystreamBlocks key (counter + 1) nonce k

/-- Pure RFC 8439 §2.4 ChaCha20 keystream of `len` bytes starting at `counter`. -/
def chacha20Keystream (key : OdinSlice U8) (counter : U32) (nonce : OdinSlice U8) (len : Nat) : OdinSlice U8 :=
  let nblocks := (len + 63) / 64
  ((chacha20KeystreamBlocks key counter nonce nblocks).take len).toArray

/-- Bytewise XOR of two byte lists (length = min of inputs). -/
def xorBytesList : List U8 → List U8 → List U8
  | a :: as, b :: bs => (a ^^^ b) :: xorBytesList as bs
  | _, _ => []

/-- Pure RFC 8439 §2.4 ChaCha20 encryption / decryption (`plaintext XOR keystream`). -/
def chacha20Encrypt (key : OdinSlice U8) (counter : U32) (nonce msg : OdinSlice U8) : OdinSlice U8 :=
  let ks := (chacha20KeystreamBlocks key counter nonce ((msg.size + 63) / 64)).take msg.size
  (xorBytesList msg.toList ks).toArray

/-- RFC 8439 §2.8 `pad16(x)`: 0..15 zero bytes so `|x| + |pad16(x)| ≡ 0 (mod 16)`. -/
def pad16Len (n : Nat) : Nat :=
  let r := n % 16
  if r == 0 then 0 else 16 - r

def pad16Bytes (n : Nat) : OdinSlice U8 :=
  Array.replicate (pad16Len n) (0 : U8)

/-- Encode a `Nat` as 8 little-endian bytes (`num_to_8_le_bytes`). -/
def natTo8LeBytes (n : Nat) : OdinSlice U8 :=
  #[UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 256 ^ 2) % 256),
    UInt8.ofNat ((n / 256 ^ 3) % 256),
    UInt8.ofNat ((n / 256 ^ 4) % 256),
    UInt8.ofNat ((n / 256 ^ 5) % 256),
    UInt8.ofNat ((n / 256 ^ 6) % 256),
    UInt8.ofNat ((n / 256 ^ 7) % 256)]

/-- RFC 8439 §2.8 AEAD MAC input framing:
    `aad || pad16(aad) || ct || pad16(ct) || le64(|aad|) || le64(|ct|)`. -/
def aeadMacData (aad ct : OdinSlice U8) : OdinSlice U8 :=
  aad ++ pad16Bytes aad.size ++ ct ++ pad16Bytes ct.size ++
    natTo8LeBytes aad.size ++ natTo8LeBytes ct.size

/-- RFC 8439 §2.6 `poly1305_key_gen(key, nonce)` = first 32 bytes of ChaCha20 block 0. -/
def poly1305KeyGen (key nonce : OdinSlice U8) : OdinSlice U8 :=
  (chacha20Block key 0 nonce).extract 0 32

/-- Pure RFC 8439 §2.8 `AEAD_CHACHA20_POLY1305` seal -> `(ciphertext, tag)`. -/
def aeadSealSpec (key nonce aad pt : OdinSlice U8) : OdinSlice U8 × OdinSlice U8 :=
  let otk := poly1305KeyGen key nonce
  let ct := chacha20Encrypt key 1 nonce pt
  let tag := poly1305MacBytes otk (aeadMacData aad ct)
  (ct, tag)

/-- Pure RFC 8439 §2.8 `AEAD_CHACHA20_POLY1305` open -> `some plaintext` iff tag authenticates. -/
def aeadOpenSpec (key nonce aad ct tag : OdinSlice U8) : Option (OdinSlice U8) :=
  let otk := poly1305KeyGen key nonce
  let expected := poly1305MacBytes otk (aeadMacData aad ct)
  if tag == expected then some (chacha20Encrypt key 1 nonce ct) else none

-- ============================================================================
-- Official RFC 8439 & draft-irtf-cfrg-xchacha Test Vectors
-- ============================================================================

def rfc8439Key232 : OdinSlice U8 :=
  #[0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
    0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
    0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
    0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f]

def rfc8439Nonce232 : OdinSlice U8 :=
  #[0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00]

def rfc8439Block232Expected : OdinSlice U8 :=
  #[0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15, 0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20, 0x71, 0xc4,
    0xc7, 0xd1, 0xf4, 0xc7, 0x33, 0xc0, 0x68, 0x03, 0x04, 0x22, 0xaa, 0x9a, 0xc3, 0xd4, 0x6c, 0x4e,
    0xd2, 0x82, 0x64, 0x46, 0x07, 0x9f, 0xaa, 0x09, 0x14, 0xc2, 0xd7, 0x05, 0xd9, 0x8b, 0x02, 0xa2,
    0xb5, 0x12, 0x9c, 0xd1, 0xde, 0x16, 0x4e, 0xb9, 0xcb, 0xd0, 0x83, 0xe8, 0xa2, 0x50, 0x3c, 0x4e]

def rfc8439Nonce242 : OdinSlice U8 :=
  #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00]

def rfc8439Pt114 : OdinSlice U8 :=
  #[0x4c, 0x61, 0x64, 0x69, 0x65, 0x73, 0x20, 0x61, 0x6e, 0x64, 0x20, 0x47, 0x65, 0x6e, 0x74, 0x6c,
    0x65, 0x6d, 0x65, 0x6e, 0x20, 0x6f, 0x66, 0x20, 0x74, 0x68, 0x65, 0x20, 0x63, 0x6c, 0x61, 0x73,
    0x73, 0x20, 0x6f, 0x66, 0x20, 0x27, 0x39, 0x39, 0x3a, 0x20, 0x49, 0x66, 0x20, 0x49, 0x20, 0x63,
    0x6f, 0x75, 0x6c, 0x64, 0x20, 0x6f, 0x66, 0x66, 0x65, 0x72, 0x20, 0x79, 0x6f, 0x75, 0x20, 0x6f,
    0x6e, 0x6c, 0x79, 0x20, 0x6f, 0x6e, 0x65, 0x20, 0x74, 0x69, 0x70, 0x20, 0x66, 0x6f, 0x72, 0x20,
    0x74, 0x68, 0x65, 0x20, 0x66, 0x75, 0x74, 0x75, 0x72, 0x65, 0x2c, 0x20, 0x73, 0x75, 0x6e, 0x73,
    0x63, 0x72, 0x65, 0x65, 0x6e, 0x20, 0x77, 0x6f, 0x75, 0x6c, 0x64, 0x20, 0x62, 0x65, 0x20, 0x69,
    0x74, 0x2e]

def rfc8439Ct242Expected : OdinSlice U8 :=
  #[0x6e, 0x2e, 0x35, 0x9a, 0x25, 0x68, 0xf9, 0x80, 0x41, 0xba, 0x07, 0x28, 0xdd, 0x0d, 0x69, 0x81,
    0xe9, 0x7e, 0x7a, 0xec, 0x1d, 0x43, 0x60, 0xc2, 0x0a, 0x27, 0xaf, 0xcc, 0xfd, 0x9f, 0xae, 0x0b,
    0xf9, 0x1b, 0x65, 0xc5, 0x52, 0x47, 0x33, 0xab, 0x8f, 0x59, 0x3d, 0xab, 0xcd, 0x62, 0xb3, 0x57,
    0x16, 0x39, 0xd6, 0x24, 0xe6, 0x51, 0x52, 0xab, 0x8f, 0x53, 0x0c, 0x35, 0x9f, 0x08, 0x61, 0xd8,
    0x07, 0xca, 0x0d, 0xbf, 0x50, 0x0d, 0x6a, 0x61, 0x56, 0xa3, 0x8e, 0x08, 0x8a, 0x22, 0xb6, 0x5e,
    0x52, 0xbc, 0x51, 0x4d, 0x16, 0xcc, 0xf8, 0x06, 0x81, 0x8c, 0xe9, 0x1a, 0xb7, 0x79, 0x37, 0x36,
    0x5a, 0xf9, 0x0b, 0xbf, 0x74, 0xa3, 0x5b, 0xe6, 0xb4, 0x0b, 0x8e, 0xed, 0xf2, 0x78, 0x5e, 0x42,
    0x87, 0x4d]

/-- draft-irtf-cfrg-xchacha §2.2.1 HChaCha20 16-byte input nonce and expected 32-byte subkey. -/
def xchachaIv221 : OdinSlice U8 :=
  #[0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a,
    0x00, 0x00, 0x00, 0x00, 0x31, 0x41, 0x59, 0x27]

def xchachaSubkey221Expected : OdinSlice U8 :=
  #[0x82, 0x41, 0x3b, 0x42, 0x27, 0xb2, 0x7b, 0xfe, 0xd3, 0x0e, 0x42, 0x50, 0x8a, 0x87, 0x7d, 0x73,
    0xa0, 0xf9, 0xe4, 0xd5, 0x8a, 0x74, 0xa8, 0x53, 0xc1, 0x2e, 0xc4, 0x13, 0x26, 0xd3, 0xec, 0xdc]

/-- RFC 8439 §2.8.2 AEAD_CHACHA20_POLY1305 test vector. -/
def rfc8439AeadKey282 : OdinSlice U8 :=
  #[0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87,
    0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f,
    0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97,
    0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f]

def rfc8439AeadNonce282 : OdinSlice U8 :=
  #[0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47]

def rfc8439AeadAad282 : OdinSlice U8 :=
  #[0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7]

def rfc8439AeadCt282Expected : OdinSlice U8 :=
  #[0xd3, 0x1a, 0x8d, 0x34, 0x64, 0x8e, 0x60, 0xdb, 0x7b, 0x86, 0xaf, 0xbc, 0x53, 0xef, 0x7e, 0xc2,
    0xa4, 0xad, 0xed, 0x51, 0x29, 0x6e, 0x08, 0xfe, 0xa9, 0xe2, 0xb5, 0xa7, 0x36, 0xee, 0x62, 0xd6,
    0x3d, 0xbe, 0xa4, 0x5e, 0x8c, 0xa9, 0x67, 0x12, 0x82, 0xfa, 0xfb, 0x69, 0xda, 0x92, 0x72, 0x8b,
    0x1a, 0x71, 0xde, 0x0a, 0x9e, 0x06, 0x0b, 0x29, 0x05, 0xd6, 0xa5, 0xb6, 0x7e, 0xcd, 0x3b, 0x36,
    0x92, 0xdd, 0xbd, 0x7f, 0x2d, 0x77, 0x8b, 0x8c, 0x98, 0x03, 0xae, 0xe3, 0x28, 0x09, 0x1b, 0x58,
    0xfa, 0xb3, 0x24, 0xe4, 0xfa, 0xd6, 0x75, 0x94, 0x55, 0x85, 0x80, 0x8b, 0x48, 0x31, 0xd7, 0xbc,
    0x3f, 0xf4, 0xde, 0xf0, 0x8e, 0x4b, 0x7a, 0x9d, 0xe5, 0x76, 0xd2, 0x65, 0x86, 0xce, 0xc6, 0x4b,
    0x61, 0x16]

def rfc8439AeadTag282Expected : OdinSlice U8 :=
  #[0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a,
    0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06, 0x91]

-- ============================================================================
-- Generalized Counter Arithmetic & Multi-Block Stream Spec
-- ============================================================================

/-- 64-bit little-endian counter view of words `(w12, w13)` in a `ChaChaState`. -/
def stateCtr64 (s : ChaChaState) : U64 :=
  UInt64.ofNat (2 ^ 32 * s.w13.toNat + s.w12.toNat)

/-- Advance the 64-bit counter `(w12, w13)` of `s` by `delta`. -/
def stateAdvanceCtr (s : ChaChaState) (delta : U64) : ChaChaState :=
  let c' := stateCtr64 s + delta
  { s with w12 := c'.toUInt32, w13 := UInt32.ofNat (c'.toNat / 2 ^ 32) }

/-- Generate `n` consecutive 64-byte ChaCha20 keystream blocks starting from state `s`,
    advancing the 64-bit counter `(w12, w13)` by 1 per block. -/
def chacha20StateBlocks (s : ChaChaState) : Nat → List U8
  | 0 => []
  | k + 1 => stateToBytes64List (chacha20BlockWords s) ++ chacha20StateBlocks (stateAdvanceCtr s 1) k

/-- Pure `stream_blocks` output for `nr_blocks` starting at `s`:
    keystream when `src = none`, or `src[0..64*nr_blocks) XOR keystream` when `src = some b`. -/
def streamBlocksBytes (s : ChaChaState) (src : Option (OdinSlice U8)) (nrBlocks : Nat) : List U8 :=
  let ks := chacha20StateBlocks s nrBlocks
  match src with
  | none => ks
  | some b => xorBytesList (b.toList.take (64 * nrBlocks)) ks

/-- RFC 8439 / draft-irtf-cfrg-xchacha 12-byte ChaCha20 nonce derived from a 24-byte XChaCha IV. -/
def xchachaNonce12 (iv24 : OdinSlice U8) : OdinSlice U8 :=
  #[0, 0, 0, 0] ++ iv24.extract 16 24

/-- Pure draft-irtf-cfrg-xchacha §2.3 `AEAD_XChaCha20_Poly1305` seal. -/
def xaeadSealSpec (key iv24 aad pt : OdinSlice U8) : OdinSlice U8 × OdinSlice U8 :=
  aeadSealSpec (hchacha20Spec key (iv24.extract 0 16)) (xchachaNonce12 iv24) aad pt

/-- Pure draft-irtf-cfrg-xchacha §2.3 `AEAD_XChaCha20_Poly1305` open. -/
def xaeadOpenSpec (key iv24 aad ct tag : OdinSlice U8) : Option (OdinSlice U8) :=
  aeadOpenSpec (hchacha20Spec key (iv24.extract 0 16)) (xchachaNonce12 iv24) aad ct tag

-- ============================================================================
-- Separation-Heap State Predicates for Official Odin Context Structs
-- ============================================================================

/-- Encoding of `chacha20.Implementation` stored in `Context._impl`. -/
def implToU8 : chacha20_Implementation → U8
  | .Portable => 0
  | .Simd128 => 1
  | .Simd256 => 2

/-- Pairwise disjointness of the 4 heap allocations in `chacha20poly1305.Context`. -/
def aeadCtxDisjoint (ctx : Context) : Prop :=
  ctx._key.alloc ≠ ctx._impl.alloc ∧
  ctx._key.alloc ≠ ctx._is_xchacha.alloc ∧
  ctx._key.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._impl.alloc ≠ ctx._is_xchacha.alloc ∧
  ctx._impl.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._is_xchacha.alloc ≠ ctx._is_initialized.alloc

/-- Well-allocated `chacha20poly1305.Context`. -/
def aeadCtxAlloc (h : SepHeap) (ctx : Context) : Prop :=
  aeadCtxDisjoint ctx ∧
  bytesAlloc h ctx._key 32 ∧
  bytesAlloc h ctx._impl 1 ∧
  bytesAlloc h ctx._is_xchacha 1 ∧
  bytesAlloc h ctx._is_initialized 1

/-- Initialized `chacha20poly1305.Context` holding `(key, impl, isXChaCha)`. -/
def aeadCtxState (h : SepHeap) (ctx : Context) (key : OdinSlice U8)
    (impl : chacha20_Implementation) (isXChaCha : Bool) : Prop :=
  aeadCtxAlloc h ctx ∧
  key.size = 32 ∧
  (∀ i : Nat, (hi : i < key.size) → readArrByte h ctx._key 32 (Int64.ofInt i) = .ok (key[i]'hi)) ∧
  readByte h ctx._impl = .ok (implToU8 impl) ∧
  readBoolByte h ctx._is_xchacha = .ok isXChaCha ∧
  readBoolByte h ctx._is_initialized = .ok true

/-- Sanitized `chacha20poly1305.Context` after `reset`. -/
def aeadCtxSanitized (h : SepHeap) (ctx : Context) : Prop :=
  aeadCtxAlloc h ctx ∧
  (∀ i : Nat, i < 32 → readArrByte h ctx._key 32 (Int64.ofInt i) = .ok 0) ∧
  readBoolByte h ctx._is_xchacha = .ok false ∧
  readBoolByte h ctx._is_initialized = .ok false

/-- Frame predicate for `chacha20poly1305.Context`. -/
def aeadCtxFrame (ctx : Context) (h h' : SepHeap) : Prop :=
  ∀ k : AllocId,
    k ≠ ctx._key.alloc →
    k ≠ ctx._impl.alloc →
    k ≠ ctx._is_xchacha.alloc →
    k ≠ ctx._is_initialized.alloc →
    h' k = h k

/-- Pairwise disjointness of the 6 heap allocations in `_chacha20.Context`. -/
def ccCtxDisjoint (ctx : _chacha20_Context) : Prop :=
  ctx._s.alloc ≠ ctx._buffer.alloc ∧
  ctx._s.alloc ≠ ctx._off.alloc ∧
  ctx._s.alloc ≠ ctx._is_ietf_flavor.alloc ∧
  ctx._s.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._s.alloc ≠ ctx._is_exhausted.alloc ∧
  ctx._buffer.alloc ≠ ctx._off.alloc ∧
  ctx._buffer.alloc ≠ ctx._is_ietf_flavor.alloc ∧
  ctx._buffer.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._buffer.alloc ≠ ctx._is_exhausted.alloc ∧
  ctx._off.alloc ≠ ctx._is_ietf_flavor.alloc ∧
  ctx._off.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._off.alloc ≠ ctx._is_exhausted.alloc ∧
  ctx._is_ietf_flavor.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._is_ietf_flavor.alloc ≠ ctx._is_exhausted.alloc ∧
  ctx._is_initialized.alloc ≠ ctx._is_exhausted.alloc

/-- Well-allocated `_chacha20.Context`. -/
def ccCtxAlloc (h : SepHeap) (ctx : _chacha20_Context) : Prop :=
  ccCtxDisjoint ctx ∧
  bytesAlloc h ctx._s 64 ∧
  bytesAlloc h ctx._buffer 64 ∧
  bytesAlloc h ctx._off 8 ∧
  bytesAlloc h ctx._is_ietf_flavor 1 ∧
  bytesAlloc h ctx._is_initialized 1 ∧
  bytesAlloc h ctx._is_exhausted 1

/-- The 16 little-endian `U32` words at `p` equal `s`. -/
def ccStateAt (h : SepHeap) (p : Ptr) (s : ChaChaState) : Prop :=
  readArrU32LE h p 16 0 = .ok s.w0 ∧
  readArrU32LE h p 16 1 = .ok s.w1 ∧
  readArrU32LE h p 16 2 = .ok s.w2 ∧
  readArrU32LE h p 16 3 = .ok s.w3 ∧
  readArrU32LE h p 16 4 = .ok s.w4 ∧
  readArrU32LE h p 16 5 = .ok s.w5 ∧
  readArrU32LE h p 16 6 = .ok s.w6 ∧
  readArrU32LE h p 16 7 = .ok s.w7 ∧
  readArrU32LE h p 16 8 = .ok s.w8 ∧
  readArrU32LE h p 16 9 = .ok s.w9 ∧
  readArrU32LE h p 16 10 = .ok s.w10 ∧
  readArrU32LE h p 16 11 = .ok s.w11 ∧
  readArrU32LE h p 16 12 = .ok s.w12 ∧
  readArrU32LE h p 16 13 = .ok s.w13 ∧
  readArrU32LE h p 16 14 = .ok s.w14 ∧
  readArrU32LE h p 16 15 = .ok s.w15

/-- Initialized `_chacha20.Context` holding state `s`, buffer offset `off`, and flavor/exhaustion flags. -/
def ccCtxState (h : SepHeap) (ctx : _chacha20_Context) (s : ChaChaState)
    (off : I64) (isIetf isExhausted : Bool) : Prop :=
  ccCtxAlloc h ctx ∧
  ccStateAt h ctx._s s ∧
  readI64LE h ctx._off = .ok off ∧
  readBoolByte h ctx._is_ietf_flavor = .ok isIetf ∧
  readBoolByte h ctx._is_initialized = .ok true ∧
  readBoolByte h ctx._is_exhausted = .ok isExhausted

/-- Sanitized `_chacha20.Context` after `_chacha20.reset`. -/
def ccCtxSanitized (h : SepHeap) (ctx : _chacha20_Context) : Prop :=
  ccCtxAlloc h ctx ∧
  (∀ i : Nat, i < 64 → readArrByte h ctx._s 64 (Int64.ofInt i) = .ok 0) ∧
  (∀ i : Nat, i < 64 → readArrByte h ctx._buffer 64 (Int64.ofInt i) = .ok 0) ∧
  readBoolByte h ctx._is_initialized = .ok false

/-- Frame predicate for `_chacha20.Context`. -/
def ccCtxFrame (ctx : _chacha20_Context) (h h' : SepHeap) : Prop :=
  ∀ k : AllocId,
    k ≠ ctx._s.alloc →
    k ≠ ctx._buffer.alloc →
    k ≠ ctx._off.alloc →
    k ≠ ctx._is_ietf_flavor.alloc →
    k ≠ ctx._is_initialized.alloc →
    k ≠ ctx._is_exhausted.alloc →
    h' k = h k

/-- Pairwise disjointness of the 6 heap allocations in `ChaCha20Poly1305Captured.poly1305_Context`. -/
def p1305CtxDisjoint (ctx : poly1305_Context) : Prop :=
  ctx._r.alloc ≠ ctx._a.alloc ∧
  ctx._r.alloc ≠ ctx._s.alloc ∧
  ctx._r.alloc ≠ ctx._buffer.alloc ∧
  ctx._r.alloc ≠ ctx._leftover.alloc ∧
  ctx._r.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._a.alloc ≠ ctx._s.alloc ∧
  ctx._a.alloc ≠ ctx._buffer.alloc ∧
  ctx._a.alloc ≠ ctx._leftover.alloc ∧
  ctx._a.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._s.alloc ≠ ctx._buffer.alloc ∧
  ctx._s.alloc ≠ ctx._leftover.alloc ∧
  ctx._s.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._buffer.alloc ≠ ctx._leftover.alloc ∧
  ctx._buffer.alloc ≠ ctx._is_initialized.alloc ∧
  ctx._leftover.alloc ≠ ctx._is_initialized.alloc

/-- Well-allocated `poly1305_Context` in `ChaCha20Poly1305Captured`. -/
def p1305CtxAlloc (h : SepHeap) (ctx : poly1305_Context) : Prop :=
  p1305CtxDisjoint ctx ∧
  fe3Alloc h ctx._r ∧
  fe3Alloc h ctx._a ∧
  bytesAlloc h ctx._s 16 ∧
  bytesAlloc h ctx._buffer 16 ∧
  bytesAlloc h ctx._leftover 8 ∧
  bytesAlloc h ctx._is_initialized 1

/-- Initialized `poly1305_Context` holding `(r, s, acc, buf)`. -/
def p1305CtxState (h : SepHeap) (ctx : poly1305_Context)
    (r s acc : Nat) (buf : List U8) : Prop :=
  p1305CtxAlloc h ctx ∧
  readBoolByte h ctx._is_initialized = .ok true ∧
  (∃ r0 r1 r2 : U64, fe3At h ctx._r r0 r1 r2 ∧ TightOut4344 r0 r1 r2 ∧ eval4344 r0 r1 r2 = r) ∧
  (∃ a0 a1 a2 : U64, fe3At h ctx._a a0 a1 a2 ∧ TightOut4344 a0 a1 a2 ∧
    eval4344 a0 a1 a2 % p1305 = acc % p1305) ∧
  (∃ s0 s1 : U64, readArrU64LE h ctx._s 2 0 = .ok s0 ∧ readArrU64LE h ctx._s 2 1 = .ok s1 ∧
    s0.toNat + s1.toNat * 2 ^ 64 = s) ∧
  buf.length < 16 ∧
  readI64LE h ctx._leftover = .ok (Int64.ofInt buf.length) ∧
  (∀ i : Nat, (hi : i < buf.length) →
    readArrByte h ctx._buffer 16 (Int64.ofInt i) = .ok (buf[i]'hi))

/-- Sanitized `poly1305_Context` after `poly1305_reset` / `poly1305_final`. -/
def p1305CtxSanitized (h : SepHeap) (ctx : poly1305_Context) : Prop :=
  p1305CtxAlloc h ctx ∧
  allZeroBytes h ctx._r 24 ∧
  allZeroBytes h ctx._a 24 ∧
  allZeroBytes h ctx._s 16 ∧
  allZeroBytes h ctx._buffer 16 ∧
  readBoolByte h ctx._is_initialized = .ok false

/-- Frame predicate for `poly1305_Context`. -/
def p1305CtxFrame (ctx : poly1305_Context) (h h' : SepHeap) : Prop :=
  ∀ k : AllocId,
    k ≠ ctx._r.alloc →
    k ≠ ctx._a.alloc →
    k ≠ ctx._s.alloc →
    k ≠ ctx._buffer.alloc →
    k ≠ ctx._leftover.alloc →
    k ≠ ctx._is_initialized.alloc →
    h' k = h k

-- ============================================================================
-- RFC 8439 §2.8 & XChaCha20-Poly1305 AEAD Composition over Captured Procs
-- ============================================================================

/-- Encrypt / decrypt arbitrary-length `msg` by padding to a 64-byte multiple,
    calling captured `ref_stream_blocks`, and slicing back to `msg.size`. -/
def chacha20XorBlocksCaptured (fuel : Nat) (h : SepHeap) (sctx : _chacha20_Context)
    (msg : OdinSlice U8) : Result (OdinSlice U8 × SepHeap) := do
  let nblocks : Nat := (msg.size + 63) / 64
  let paddedLen : Nat := nblocks * 64
  let paddedSrc : OdinSlice U8 := msg ++ Array.replicate (paddedLen - msg.size) (0 : U8)
  let dst0 : OdinSlice U8 := Array.replicate paddedLen (0 : U8)
  let (dst1, h1) ← ref_stream_blocks fuel h sctx dst0 (some paddedSrc) (Int64.ofInt nblocks)
  let out ← sliceSub dst1 (0 : I64) (Int64.ofInt msg.size)
  return (out, h1)

/-- Allocate a stack `_chacha20_Context` at `sb + 0 .. sb + 5`. -/
def allocChaChaCtx (h : SepHeap) (sb : AllocId) : Result (_chacha20_Context × SepHeap) := do
  let h ← allocBlock h (sb + 0) 64
  let h ← allocBlock h (sb + 1) 64
  let h ← allocBlock h (sb + 2) 8
  let h ← allocBlock h (sb + 3) 1
  let h ← allocBlock h (sb + 4) 1
  let h ← allocBlock h (sb + 5) 1
  return ({ _s := { alloc := sb + 0, offset := 0 },
            _buffer := { alloc := sb + 1, offset := 0 },
            _off := { alloc := sb + 2, offset := 0 },
            _is_ietf_flavor := { alloc := sb + 3, offset := 0 },
            _is_initialized := { alloc := sb + 4, offset := 0 },
            _is_exhausted := { alloc := sb + 5, offset := 0 } }, h)

/-- Free a stack `_chacha20_Context` at `sb + 0 .. sb + 5`. -/
def freeChaChaCtx (h : SepHeap) (sb : AllocId) : Result SepHeap := do
  let h ← freeBlock h (sb + 5)
  let h ← freeBlock h (sb + 4)
  let h ← freeBlock h (sb + 3)
  let h ← freeBlock h (sb + 2)
  let h ← freeBlock h (sb + 1)
  freeBlock h (sb + 0)

/-- Allocate a stack `poly1305_Context` at `sb + 0 .. sb + 5`. -/
def allocPolyCtx (h : SepHeap) (sb : AllocId) : Result (poly1305_Context × SepHeap) := do
  let h ← allocBlock h (sb + 0) 24
  let h ← allocBlock h (sb + 1) 24
  let h ← allocBlock h (sb + 2) 16
  let h ← allocBlock h (sb + 3) 16
  let h ← allocBlock h (sb + 4) 8
  let h ← allocBlock h (sb + 5) 1
  return ({ _r := { alloc := sb + 0, offset := 0 },
            _a := { alloc := sb + 1, offset := 0 },
            _s := { alloc := sb + 2, offset := 0 },
            _buffer := { alloc := sb + 3, offset := 0 },
            _leftover := { alloc := sb + 4, offset := 0 },
            _is_initialized := { alloc := sb + 5, offset := 0 } }, h)

/-- Free a stack `poly1305_Context` at `sb + 0 .. sb + 5`. -/
def freePolyCtx (h : SepHeap) (sb : AllocId) : Result SepHeap := do
  let h ← freeBlock h (sb + 5)
  let h ← freeBlock h (sb + 4)
  let h ← freeBlock h (sb + 3)
  let h ← freeBlock h (sb + 2)
  let h ← freeBlock h (sb + 1)
  freeBlock h (sb + 0)

/-- RFC 8439 §2.8 / XChaCha20-Poly1305 AEAD `seal` composed directly from the captured
    official Odin procs (`_validate_common_slice_sizes`, `ref_hchacha20`, `_chacha20_init`,
    `_chacha20_seek`, `ref_stream_blocks`, `_chacha20_reset`, `poly1305_init`,
    `poly1305_update`, `_update_mac_pad16`, `poly1305_final`).
    Uses 13 stack allocations at `stackBase + 0 .. stackBase + 12`. -/
def aeadSealCaptured (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (ctx : Context) (dst tag iv aad plaintext : OdinSlice U8) :
    Result (OdinSlice U8 × OdinSlice U8 × SepHeap) := do
  if !(← readBoolByte h ctx._is_initialized) then
    let _ ← (Result.ub "ensure failed" : Result PUnit)
  let isXChaCha ← readBoolByte h ctx._is_xchacha
  _validate_common_slice_sizes tag iv aad plaintext isXChaCha
  if !((← sliceLen dst) == (← sliceLen plaintext)) then
    let _ ← (Result.ub "ensure failed" : Result PUnit)
  let key ← readBytesSlice h ctx._key 32 0 32
  let (effKey, effIv) ←
    if isXChaCha then do
      let iv16 ← sliceSub iv 0 16
      let subkey ← ref_hchacha20 fuel (Array.replicate 32 0) key iv16
      let iv8 ← sliceSub iv 16 24
      pure (subkey, #[0, 0, 0, 0] ++ iv8)
    else
      pure (key, iv)
  let (sctx, h) ← allocChaChaCtx h stackBase
  let h ← _chacha20_init h sctx effKey effIv false
  let (blk0, h) ← ref_stream_blocks fuel h sctx (Array.replicate 64 0) none 1
  let otk ← sliceSub blk0 0 32
  let (mctx, h) ← allocPolyCtx h (stackBase + 6)
  let h ← poly1305_init h (stackBase + 12) mctx otk
  let h ← poly1305_update fuel h (stackBase + 12) mctx aad
  let h ← _update_mac_pad16 fuel h (stackBase + 12) mctx (← sliceLen aad)
  let h ← _chacha20_seek h sctx 1
  let (ct, h) ← chacha20XorBlocksCaptured fuel h sctx plaintext
  let h ← _chacha20_reset h sctx
  let h ← poly1305_update fuel h (stackBase + 12) mctx ct
  let h ← _update_mac_pad16 fuel h (stackBase + 12) mctx (← sliceLen ct)
  let lBuf0 ← sliceStoreU64LE (Array.replicate 16 0) 0 (i64ToU64 (← sliceLen aad))
  let lBuf ← sliceStoreU64LE lBuf0 8 (i64ToU64 (← sliceLen ct))
  let h ← poly1305_update fuel h (stackBase + 12) mctx lBuf
  let (tagOut, h) ← poly1305_final fuel h (stackBase + 12) mctx tag
  let h ← freePolyCtx h (stackBase + 6)
  let h ← freeChaChaCtx h stackBase
  return (ct, tagOut, h)

/-- RFC 8439 §2.8 / XChaCha20-Poly1305 AEAD `open` composed directly from the captured
    official Odin procs, verifying the tag in constant time before decrypting and
    zeroing the output slice on authentication failure. -/
def aeadOpenCaptured (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (ctx : Context) (dst iv aad ciphertext tag : OdinSlice U8) :
    Result (OdinSlice U8 × OdinBool × SepHeap) := do
  if !(← readBoolByte h ctx._is_initialized) then
    let _ ← (Result.ub "ensure failed" : Result PUnit)
  let isXChaCha ← readBoolByte h ctx._is_xchacha
  _validate_common_slice_sizes tag iv aad ciphertext isXChaCha
  if !((← sliceLen ciphertext) == (← sliceLen dst)) then
    let _ ← (Result.ub "ensure failed" : Result PUnit)
  let key ← readBytesSlice h ctx._key 32 0 32
  let (effKey, effIv) ←
    if isXChaCha then do
      let iv16 ← sliceSub iv 0 16
      let subkey ← ref_hchacha20 fuel (Array.replicate 32 0) key iv16
      let iv8 ← sliceSub iv 16 24
      pure (subkey, #[0, 0, 0, 0] ++ iv8)
    else
      pure (key, iv)
  let (sctx, h) ← allocChaChaCtx h stackBase
  let h ← _chacha20_init h sctx effKey effIv false
  let (blk0, h) ← ref_stream_blocks fuel h sctx (Array.replicate 64 0) none 1
  let otk ← sliceSub blk0 0 32
  let (mctx, h) ← allocPolyCtx h (stackBase + 6)
  let h ← poly1305_init h (stackBase + 12) mctx otk
  let h ← poly1305_update fuel h (stackBase + 12) mctx aad
  let h ← _update_mac_pad16 fuel h (stackBase + 12) mctx (← sliceLen aad)
  let h ← poly1305_update fuel h (stackBase + 12) mctx ciphertext
  let h ← _update_mac_pad16 fuel h (stackBase + 12) mctx (← sliceLen ciphertext)
  let lBuf0 ← sliceStoreU64LE (Array.replicate 16 0) 0 (i64ToU64 (← sliceLen aad))
  let lBuf ← sliceStoreU64LE lBuf0 8 (i64ToU64 (← sliceLen ciphertext))
  let h ← poly1305_update fuel h (stackBase + 12) mctx lBuf
  let (derivedTag, h) ← poly1305_final fuel h (stackBase + 12) mctx (Array.replicate 16 0)
  let cmp := sliceCompareCT tag derivedTag
  if cmp != (1 : I64) then do
    let h ← _chacha20_reset h sctx
    let h ← freePolyCtx h (stackBase + 6)
    let h ← freeChaChaCtx h stackBase
    return (Array.replicate ciphertext.size (0 : U8), false, h)
  let h ← _chacha20_seek h sctx 1
  let (pt, h) ← chacha20XorBlocksCaptured fuel h sctx ciphertext
  let h ← _chacha20_reset h sctx
  let h ← freePolyCtx h (stackBase + 6)
  let h ← freeChaChaCtx h stackBase
  return (pt, true, h)

end CryptoVerified.ChaCha20Poly1305Spec
