import LeadinTrusted.Semantics

open LeadinTrusted

namespace TinyQueryVerified.Stage19FingerprintSpec

/-- Official FNV-1a 64-bit offset basis (`0xcbf29ce484222325`). -/
def fnvOffsetBasis : U64 := 14695981039346656037

/-- Official FNV-1a 64-bit prime (`0x100000001b3`). -/
def fnvPrime : U64 := 1099511628211

/-- Single-byte FNV-1a 64-bit mixing step: `(h XOR b) * FNV_PRIME (mod 2^64)`. -/
def fnv1aStep (h : U64) (b : U8) : U64 :=
  (h ^^^ u8ToU64 b) * fnvPrime

/-- Reference FNV-1a 64-bit recurrence over a list of bytes. -/
def fnv1aList (seed : U64) (bs : List U8) : U64 :=
  bs.foldl fnv1aStep seed

/-- Reference FNV-1a 64-bit recurrence over an `Array U8`. -/
def fnv1aBytes (seed : U64) (data : Array U8) : U64 :=
  fnv1aList seed data.toList

/-- Little-endian 8-byte expansion of a 64-bit unsigned integer. -/
def u64LEByteList (v : U64) : List U8 :=
  [ v.toUInt8,
    (v >>> 8).toUInt8,
    (v >>> 16).toUInt8,
    (v >>> 24).toUInt8,
    (v >>> 32).toUInt8,
    (v >>> 40).toUInt8,
    (v >>> 48).toUInt8,
    (v >>> 56).toUInt8 ]

/-- Reference `hash_str`: FNV-1a over `s` followed by the `0xff` delimiter byte. -/
def expectedHashStr (h : U64) (s : OdinString) : U64 :=
  fnv1aStep (fnv1aBytes h s) (255 : U8)

/-- Reference `hash_u64`: FNV-1a over the 8 little-endian bytes of `v`. -/
def expectedHashU64 (h : U64) (v : U64) : U64 :=
  fnv1aList h (u64LEByteList v)

/-- Golden byte array for `"tinyquery-uop-v1"` (the root domain separator in `fingerprint.odin:23`). -/
def tinyqueryDomainTag : OdinString :=
  #[116, 105, 110, 121, 113, 117, 101, 114, 121, 45, 117, 111, 112, 45, 118, 49]

/-- Golden byte array for `"foobar"`. -/
def foobarBytes : OdinString :=
  #[102, 111, 111, 98, 97, 114]

end TinyQueryVerified.Stage19FingerprintSpec
