import LeadinTrusted.Semantics
import CryptoVerified.SHA256Captured

namespace CryptoVerified.SHA256Spec

open LeadinTrusted
open CryptoVerified.SHA256Captured

def rotr32 (x n : U32) : U32 :=
  if n == 0 then x else (x >>> n) ||| (x <<< ((32 : U32) - n))

def specCh (x y z : U32) : U32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def specMaj (x y z : U32) : U32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def specSigma0 (x : U32) : U32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def specSigma1 (x : U32) : U32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def specSmallSigma0 (x : U32) : U32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def specSmallSigma1 (x : U32) : U32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def sha256InitCtx : Context_256 := {
  block := Vector.replicate 64 (0 : U8)
  h := #v[
    (0x6a09e667 : U32), (0xbb67ae85 : U32), (0x3c6ef372 : U32), (0xa54ff53a : U32),
    (0x510e527f : U32), (0x9b05688c : U32), (0x1f83d9ab : U32), (0x5be0cd19 : U32)
  ]
  bitlength := 0
  length := 0
  md_bits := 256
  is_hw_accelerated := false
  is_initialized := true
}

def padZeros (n : Nat) : List U8 := List.replicate n (0 : U8)

-- NIST FIPS 180-4 / RFC 6234 single padded block for "" (0 bytes).
def fipsEmptyBlock : Array U8 :=
  ([(0x80 : U8)] ++ padZeros 63).toArray

-- NIST FIPS 180-4 B.1 single padded block for "abc" (3 bytes = 24 bits).
def fipsAbcBlock : Array U8 :=
  ([(0x61 : U8), (0x62 : U8), (0x63 : U8), (0x80 : U8)] ++ padZeros 58 ++ [(0x00 : U8), (0x18 : U8)]).toArray

-- NIST FIPS 180-4 B.2 two padded blocks for
-- "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" (56 bytes = 448 bits).
def fipsTwoBlock : Array U8 :=
  ([(0x61 : U8), (0x62 : U8), (0x63 : U8), (0x64 : U8), (0x62 : U8), (0x63 : U8), (0x64 : U8), (0x65 : U8),
    (0x63 : U8), (0x64 : U8), (0x65 : U8), (0x66 : U8), (0x64 : U8), (0x65 : U8), (0x66 : U8), (0x67 : U8),
    (0x65 : U8), (0x66 : U8), (0x67 : U8), (0x68 : U8), (0x66 : U8), (0x67 : U8), (0x68 : U8), (0x69 : U8),
    (0x67 : U8), (0x68 : U8), (0x69 : U8), (0x6a : U8), (0x68 : U8), (0x69 : U8), (0x6a : U8), (0x6b : U8),
    (0x69 : U8), (0x6a : U8), (0x6b : U8), (0x6c : U8), (0x6a : U8), (0x6b : U8), (0x6c : U8), (0x6d : U8),
    (0x6b : U8), (0x6c : U8), (0x6d : U8), (0x6e : U8), (0x6c : U8), (0x6d : U8), (0x6e : U8), (0x6f : U8),
    (0x6d : U8), (0x6e : U8), (0x6f : U8), (0x70 : U8), (0x6e : U8), (0x6f : U8), (0x70 : U8), (0x71 : U8),
    (0x80 : U8)] ++ padZeros 69 ++ [(0x01 : U8), (0xc0 : U8)]).toArray

def fipsEmptyHash : Vector U32 8 := #v[
  (0xe3b0c442 : U32), (0x98fc1c14 : U32), (0x9afbf4c8 : U32), (0x996fb924 : U32),
  (0x27ae41e4 : U32), (0x649b934c : U32), (0xa495991b : U32), (0x7852b855 : U32)
]

def fipsAbcHash : Vector U32 8 := #v[
  (0xba7816bf : U32), (0x8f01cfea : U32), (0x414140de : U32), (0x5dae2223 : U32),
  (0xb00361a3 : U32), (0x96177a9c : U32), (0xb410ff61 : U32), (0xf20015ad : U32)
]

def fipsTwoBlockHash : Vector U32 8 := #v[
  (0x248d6a61 : U32), (0xd20638b8 : U32), (0xe5c02693 : U32), (0x0c3e6039 : U32),
  (0xa33ce459 : U32), (0x64ff2167 : U32), (0xf6ecedd4 : U32), (0x19db06c1 : U32)
]

def fipsTwoBlock0 : Array U8 :=
  ([(0x61 : U8), (0x62 : U8), (0x63 : U8), (0x64 : U8), (0x62 : U8), (0x63 : U8), (0x64 : U8), (0x65 : U8),
    (0x63 : U8), (0x64 : U8), (0x65 : U8), (0x66 : U8), (0x64 : U8), (0x65 : U8), (0x66 : U8), (0x67 : U8),
    (0x65 : U8), (0x66 : U8), (0x67 : U8), (0x68 : U8), (0x66 : U8), (0x67 : U8), (0x68 : U8), (0x69 : U8),
    (0x67 : U8), (0x68 : U8), (0x69 : U8), (0x6a : U8), (0x68 : U8), (0x69 : U8), (0x6a : U8), (0x6b : U8),
    (0x69 : U8), (0x6a : U8), (0x6b : U8), (0x6c : U8), (0x6a : U8), (0x6b : U8), (0x6c : U8), (0x6d : U8),
    (0x6b : U8), (0x6c : U8), (0x6d : U8), (0x6e : U8), (0x6c : U8), (0x6d : U8), (0x6e : U8), (0x6f : U8),
    (0x6d : U8), (0x6e : U8), (0x6f : U8), (0x70 : U8), (0x6e : U8), (0x6f : U8), (0x70 : U8), (0x71 : U8),
    (0x80 : U8)] ++ padZeros 7).toArray

def fipsTwoBlock1 : Array U8 :=
  (padZeros 62 ++ [(0x01 : U8), (0xc0 : U8)]).toArray

end CryptoVerified.SHA256Spec
