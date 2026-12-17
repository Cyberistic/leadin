import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage22BsonCaptured
import TinyQueryVerified.Stage22BsonSpec

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage22BsonCaptured
open TinyQueryVerified.Stage22BsonSpec

namespace TinyQueryVerified.Stage22BsonProof

/-!
# Stage 22 — Formal Verification & Bug Proofs for Unmodified TinyQuery BSON Decoder

Verifies all 7 pure BSON wire-format procedures captured from unmodified
`/Users/cyberistic/Documents/tinyquery/tinyquery/runtime/mongo/bson.odin`:
`read_i32`, `read_i64`, `read_f64`, `bson_elem`, `bson_find`, `bson_int`, `bson_text`.
-/

/-! ### Private Arithmetic, Slice, and Endian Helpers -/

@[simp]
private theorem result_bind_ub {α β : Type} (msg : String) (f : α → Result β) :
    (Result.ub msg >>= f) = Result.ub msg := rfl

private theorem i64_toInt_0 : (0 : I64).toInt = 0 := by decide
private theorem i64_toInt_1 : (1 : I64).toInt = 1 := by decide
private theorem i64_toInt_2 : (2 : I64).toInt = 2 := by decide
private theorem i64_toInt_4 : (4 : I64).toInt = 4 := by decide

private theorem i32_toInt_ofInt (x : Int) (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    (Int32.ofInt x).toInt = x := by
  rw [Int32.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int32.size] <;> omega

private theorem i64_toInt_ofInt (x : Int) (hlo : i64MinInt ≤ x) (hhi : x ≤ i64MaxInt) :
    (Int64.ofInt x).toInt = x := by
  rw [Int64.toInt_ofInt]
  unfold i64MinInt at hlo; unfold i64MaxInt at hhi
  rw [Int.bmod_eq_of_le] <;> simp only [Int64.size] <;> omega

private theorem i64_add_toInt (a b : I64)
    (hlo : i64MinInt ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt ≤ i64MaxInt) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  unfold i64MinInt at hlo; unfold i64MaxInt at hhi
  rw [Int.bmod_eq_of_le] <;> omega

private theorem i64_sub_toInt (a b : I64)
    (hlo : i64MinInt ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt ≤ i64MaxInt) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  unfold i64MinInt at hlo; unfold i64MaxInt at hhi
  rw [Int.bmod_eq_of_le] <;> omega

private theorem i64_eq_of_toInt {a b : I64} (h : a.toInt = b.toInt) : a = b := by
  exact Int64.toInt_inj.mp h

private theorem i64_lt_iff (a b : I64) : (a < b) ↔ a.toInt < b.toInt :=
  Int64.lt_iff_toInt_lt

private theorem i64_le_iff (a b : I64) : (a ≤ b) ↔ a.toInt ≤ b.toInt :=
  Int64.le_iff_toInt_le

private theorem i32ToI64_toInt (x : I32) : (i32ToI64 x).toInt = x.toInt := by
  unfold i32ToI64
  rw [Int32.toInt_toInt64]

private theorem i32_toInt_bounds (x : I32) :
    -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  omega

private theorem sliceLen_ok {α : Type} (s : Array α) (h : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt s.size) := by
  unfold sliceLen
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ite_false]

private theorem sliceGet_ok {α : Type} (s : Array α) (idx : I64)
    (h0 : 0 ≤ idx.toInt) (h1 : idx.toInt.toNat < s.size) :
    sliceGet s idx = .ok s[idx.toInt.toNat] := by
  unfold sliceGet
  have hnot : ¬ (idx.toInt < 0) := by omega
  simp only [hnot, dite_false, h1, dite_true]

private theorem sliceGet_ofNat {α : Type} (s : Array α) (i : Nat)
    (hi : i < s.size) (hsz : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt i) = .ok s[i] := by
  unfold sliceGet
  have hi_toInt : (Int64.ofInt i).toInt = (i : Int) :=
    i64_toInt_ofInt i (by unfold i64MinInt; omega) (by omega)
  have hnot : ¬ ((Int64.ofInt i).toInt < 0) := by rw [hi_toInt]; omega
  have hnat : (Int64.ofInt i).toInt.toNat = i := by rw [hi_toInt]; omega
  simp only [hnot, dite_false]
  split
  · congr 1; simp only [hnat]
  · exfalso; omega

private theorem sliceSub_ok {α : Type} (s : Array α) (lo hi : I64)
    (h0 : 0 ≤ lo.toInt) (h1 : lo.toInt ≤ hi.toInt) (h2 : hi.toInt.toNat ≤ s.size) :
    sliceSub s lo hi = .ok (s.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold sliceSub
  have hn0 : ¬ (lo.toInt < 0) := by omega
  have hn1 : ¬ (lo.toInt > hi.toInt) := by omega
  have hn2 : ¬ (hi.toInt.toNat > s.size) := by omega
  simp only [hn0, ite_false, hn1, hn2]

private theorem byte_decomp4 (n : Nat) (hn : n < 2 ^ 32) :
    (n % 256 + n / 256 % 256 * 256 + n / 65536 % 256 * 65536 +
      n / 16777216 % 256 * 16777216) % 2 ^ 32 = n := by
  have h1 : (n / 256) / 256 = n / 65536 := by rw [Nat.div_div_eq_div_mul]
  have h2 : (n / 65536) / 256 = n / 16777216 := by rw [Nat.div_div_eq_div_mul]
  have h3 : n / 16777216 < 256 := Nat.div_lt_of_lt_mul hn
  have hm3 : n / 16777216 % 256 = n / 16777216 := Nat.mod_eq_of_lt h3
  have hd0 := Nat.div_add_mod n 256
  have hd1 := Nat.div_add_mod (n / 256) 256
  have hd2 := Nat.div_add_mod (n / 65536) 256
  rw [h1] at hd1
  rw [h2] at hd2
  rw [hm3]
  have heq : n % 256 + n / 256 % 256 * 256 + n / 65536 % 256 * 65536 +
      n / 16777216 * 16777216 = n := by omega
  rw [heq, Nat.mod_eq_of_lt hn]

private theorem u32_shift_byte (u k : U32) (hk : k.toNat < 32) :
    (((u >>> k) &&& (0xFF : U32)).toUInt8).toNat = (u.toNat / 2 ^ k.toNat) % 256 := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight]
  have hmod : k.toNat % 32 = k.toNat := Nat.mod_eq_of_lt hk
  have hff : (0xFF : U32).toNat = 2 ^ 8 - 1 := by decide
  rw [hmod, hff, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod _ 256

private theorem u32_low_byte (u : U32) :
    ((u &&& (0xFF : U32)).toUInt8).toNat = u.toNat % 256 := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_and]
  have hff : (0xFF : U32).toNat = 2 ^ 8 - 1 := by decide
  rw [hff, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod _ 256

private theorem u32_le_roundtrip (u : U32) :
    decodeU32LE
      (u &&& (0xFF : U32)).toUInt8
      (((u >>> (8 : U32)) &&& (0xFF : U32)).toUInt8)
      (((u >>> (16 : U32)) &&& (0xFF : U32)).toUInt8)
      (((u >>> (24 : U32)) &&& (0xFF : U32)).toUInt8) = u := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (decodeU32LE _ _ _ _).toNat = u.toNat
  unfold decodeU32LE
  have hu : u.toNat < 2 ^ 32 := u.toBitVec.isLt
  have h0 := u32_low_byte u
  have h1 : (((u >>> (8 : U32)) &&& (0xFF : U32)).toUInt8).toNat = (u.toNat / 256) % 256 := by
    rw [u32_shift_byte u 8 (by decide)]
    have hd : 2 ^ (8 : U32).toNat = 256 := by decide
    rw [hd]
  have h2 : (((u >>> (16 : U32)) &&& (0xFF : U32)).toUInt8).toNat = (u.toNat / 65536) % 256 := by
    rw [u32_shift_byte u 16 (by decide)]
    have hd : 2 ^ (16 : U32).toNat = 65536 := by decide
    rw [hd]
  have h3 : (((u >>> (24 : U32)) &&& (0xFF : U32)).toUInt8).toNat = (u.toNat / 16777216) % 256 := by
    rw [u32_shift_byte u 24 (by decide)]
    have hd : 2 ^ (24 : U32).toNat = 16777216 := by decide
    rw [hd]
  rw [UInt32.toNat_ofNat', h0, h1, h2, h3]
  exact byte_decomp4 u.toNat hu

private theorem u64_shift_byte (u k : U64) (hk : k.toNat < 64) :
    (((u >>> k) &&& (0xFF : U64)).toUInt8).toNat = (u.toNat / 2 ^ k.toNat) % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight]
  have hmod : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt hk
  have hff : (0xFF : U64).toNat = 2 ^ 8 - 1 := by decide
  rw [hmod, hff, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod _ 256

private theorem u64_low_byte (u : U64) :
    ((u &&& (0xFF : U64)).toUInt8).toNat = u.toNat % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and]
  have hff : (0xFF : U64).toNat = 2 ^ 8 - 1 := by decide
  rw [hff, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod _ 256

private theorem byte_decomp8 (n : Nat) (hn : n < 2 ^ 64) :
    (n % 256 +
      n / 256 % 256 * 256 +
      n / 65536 % 256 * 65536 +
      n / 16777216 % 256 * 16777216 +
      n / 4294967296 % 256 * 4294967296 +
      n / 1099511627776 % 256 * 1099511627776 +
      n / 281474976710656 % 256 * 281474976710656 +
      n / 72057594037927936 % 256 * 72057594037927936) % 2 ^ 64 = n := by
  let lo := n % 4294967296
  let hi := n / 4294967296
  have hlo : lo < 2 ^ 32 := Nat.mod_lt n (by decide)
  have hhi : hi < 2 ^ 32 := Nat.div_lt_of_lt_mul hn
  have hsplit : n = lo + hi * 4294967296 := by
    have := Nat.div_add_mod n 4294967296
    omega
  have hl0 : n % 256 = lo % 256 := by
    conv => lhs; rw [hsplit]
    have : hi * 4294967296 = (hi * 16777216) * 256 := by omega
    rw [this, Nat.add_mul_mod_self_right]
  have hl1 : n / 256 % 256 = lo / 256 % 256 := by
    conv => lhs; rw [hsplit]
    have : lo + hi * 4294967296 = lo + (hi * 16777216) * 256 := by omega
    rw [this, Nat.add_mul_div_right _ _ (by decide)]
    have : hi * 16777216 = (hi * 65536) * 256 := by omega
    rw [this, Nat.add_mul_mod_self_right]
  have hl2 : n / 65536 % 256 = lo / 65536 % 256 := by
    conv => lhs; rw [hsplit]
    have : lo + hi * 4294967296 = lo + (hi * 65536) * 65536 := by omega
    rw [this, Nat.add_mul_div_right _ _ (by decide)]
    have : hi * 65536 = (hi * 256) * 256 := by omega
    rw [this, Nat.add_mul_mod_self_right]
  have hl3 : n / 16777216 % 256 = lo / 16777216 % 256 := by
    conv => lhs; rw [hsplit]
    have : lo + hi * 4294967296 = lo + (hi * 256) * 16777216 := by omega
    rw [this, Nat.add_mul_div_right _ _ (by decide), Nat.add_mul_mod_self_right]
  have hh1 : n / 1099511627776 = hi / 256 := by change n / (4294967296 * 256) = _; rw [← Nat.div_div_eq_div_mul]
  have hh2 : n / 281474976710656 = hi / 65536 := by change n / (4294967296 * 65536) = _; rw [← Nat.div_div_eq_div_mul]
  have hh3 : n / 72057594037927936 = hi / 16777216 := by change n / (4294967296 * 16777216) = _; rw [← Nat.div_div_eq_div_mul]
  have h4lo := byte_decomp4 lo hlo
  have h4hi := byte_decomp4 hi hhi
  have hlo_eq : lo % 256 + lo / 256 % 256 * 256 + lo / 65536 % 256 * 65536 +
      lo / 16777216 % 256 * 16777216 = lo := by
    have hlt : lo % 256 + lo / 256 % 256 * 256 + lo / 65536 % 256 * 65536 +
        lo / 16777216 % 256 * 16777216 < 2 ^ 32 := by omega
    rwa [Nat.mod_eq_of_lt hlt] at h4lo
  have hhi_eq : hi % 256 + hi / 256 % 256 * 256 + hi / 65536 % 256 * 65536 +
      hi / 16777216 % 256 * 16777216 = hi := by
    have hlt : hi % 256 + hi / 256 % 256 * 256 + hi / 65536 % 256 * 65536 +
        hi / 16777216 % 256 * 16777216 < 2 ^ 32 := by omega
    rwa [Nat.mod_eq_of_lt hlt] at h4hi
  rw [hl0, hl1, hl2, hl3, hh1, hh2, hh3]
  have hsum : lo % 256 + lo / 256 % 256 * 256 + lo / 65536 % 256 * 65536 +
      lo / 16777216 % 256 * 16777216 +
      hi % 256 * 4294967296 +
      hi / 256 % 256 * 1099511627776 +
      hi / 65536 % 256 * 281474976710656 +
      hi / 16777216 % 256 * 72057594037927936 = lo + hi * 4294967296 := by
    have : (hi % 256 + hi / 256 % 256 * 256 + hi / 65536 % 256 * 65536 +
        hi / 16777216 % 256 * 16777216) * 4294967296 = hi * 4294967296 := congrArg (· * 4294967296) hhi_eq
    omega
  rw [hsum, ← hsplit, Nat.mod_eq_of_lt hn]

private theorem u64_le_roundtrip (u : U64) :
    decodeU64LE
      (u &&& (0xFF : U64)).toUInt8
      (((u >>> (8 : U64)) &&& (0xFF : U64)).toUInt8)
      (((u >>> (16 : U64)) &&& (0xFF : U64)).toUInt8)
      (((u >>> (24 : U64)) &&& (0xFF : U64)).toUInt8)
      (((u >>> (32 : U64)) &&& (0xFF : U64)).toUInt8)
      (((u >>> (40 : U64)) &&& (0xFF : U64)).toUInt8)
      (((u >>> (48 : U64)) &&& (0xFF : U64)).toUInt8)
      (((u >>> (56 : U64)) &&& (0xFF : U64)).toUInt8) = u := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (decodeU64LE _ _ _ _ _ _ _ _).toNat = u.toNat
  unfold decodeU64LE
  have hu : u.toNat < 2 ^ 64 := u.toBitVec.isLt
  have h0 := u64_low_byte u
  have h1 : (((u >>> (8 : U64)) &&& (0xFF : U64)).toUInt8).toNat = (u.toNat / 256) % 256 := by
    rw [u64_shift_byte u 8 (by decide)]
    have hd : 2 ^ (8 : U64).toNat = 256 := by decide
    rw [hd]
  have h2 : (((u >>> (16 : U64)) &&& (0xFF : U64)).toUInt8).toNat = (u.toNat / 65536) % 256 := by
    rw [u64_shift_byte u 16 (by decide)]
    have hd : 2 ^ (16 : U64).toNat = 65536 := by decide
    rw [hd]
  have h3 : (((u >>> (24 : U64)) &&& (0xFF : U64)).toUInt8).toNat = (u.toNat / 16777216) % 256 := by
    rw [u64_shift_byte u 24 (by decide)]
    have hd : 2 ^ (24 : U64).toNat = 16777216 := by decide
    rw [hd]
  have h4 : (((u >>> (32 : U64)) &&& (0xFF : U64)).toUInt8).toNat = (u.toNat / 4294967296) % 256 := by
    rw [u64_shift_byte u 32 (by decide)]
    have hd : 2 ^ (32 : U64).toNat = 4294967296 := by decide
    rw [hd]
  have h5 : (((u >>> (40 : U64)) &&& (0xFF : U64)).toUInt8).toNat = (u.toNat / 1099511627776) % 256 := by
    rw [u64_shift_byte u 40 (by decide)]
    have hd : 2 ^ (40 : U64).toNat = 1099511627776 := by decide
    rw [hd]
  have h6 : (((u >>> (48 : U64)) &&& (0xFF : U64)).toUInt8).toNat = (u.toNat / 281474976710656) % 256 := by
    rw [u64_shift_byte u 48 (by decide)]
    have hd : 2 ^ (48 : U64).toNat = 281474976710656 := by decide
    rw [hd]
  have h7 : (((u >>> (56 : U64)) &&& (0xFF : U64)).toUInt8).toNat = (u.toNat / 72057594037927936) % 256 := by
    rw [u64_shift_byte u 56 (by decide)]
    have hd : 2 ^ (56 : U64).toNat = 72057594037927936 := by decide
    rw [hd]
  rw [UInt64.toNat_ofNat', h0, h1, h2, h3, h4, h5, h6, h7]
  exact byte_decomp8 u.toNat hu

private theorem encodeI32LE_size (v : I32) : (encodeI32LE v).size = 4 := rfl
private theorem encodeI64LE_size (v : I64) : (encodeI64LE v).size = 8 := rfl

private theorem decodeI32LE_encodeI32LE (v : I32) :
    decodeI32LE
      ((encodeI32LE v)[0]'(by rw [encodeI32LE_size]; omega))
      ((encodeI32LE v)[1]'(by rw [encodeI32LE_size]; omega))
      ((encodeI32LE v)[2]'(by rw [encodeI32LE_size]; omega))
      ((encodeI32LE v)[3]'(by rw [encodeI32LE_size]; omega)) = v := by
  unfold decodeI32LE encodeI32LE encodeU32LE u32ToI32
  change (decodeU32LE
    (v.toUInt32 &&& (0xFF : U32)).toUInt8
    (((v.toUInt32 >>> (8 : U32)) &&& (0xFF : U32)).toUInt8)
    (((v.toUInt32 >>> (16 : U32)) &&& (0xFF : U32)).toUInt8)
    (((v.toUInt32 >>> (24 : U32)) &&& (0xFF : U32)).toUInt8)).toInt32 = v
  rw [u32_le_roundtrip v.toUInt32]
  exact Int32.toInt32_toUInt32 v

private theorem decodeI64LE_encodeI64LE (v : I64) :
    decodeI64LE
      ((encodeI64LE v)[0]'(by rw [encodeI64LE_size]; omega))
      ((encodeI64LE v)[1]'(by rw [encodeI64LE_size]; omega))
      ((encodeI64LE v)[2]'(by rw [encodeI64LE_size]; omega))
      ((encodeI64LE v)[3]'(by rw [encodeI64LE_size]; omega))
      ((encodeI64LE v)[4]'(by rw [encodeI64LE_size]; omega))
      ((encodeI64LE v)[5]'(by rw [encodeI64LE_size]; omega))
      ((encodeI64LE v)[6]'(by rw [encodeI64LE_size]; omega))
      ((encodeI64LE v)[7]'(by rw [encodeI64LE_size]; omega)) = v := by
  unfold decodeI64LE encodeI64LE encodeU64LE u64ToI64
  change (decodeU64LE
    (v.toUInt64 &&& (0xFF : U64)).toUInt8
    (((v.toUInt64 >>> (8 : U64)) &&& (0xFF : U64)).toUInt8)
    (((v.toUInt64 >>> (16 : U64)) &&& (0xFF : U64)).toUInt8)
    (((v.toUInt64 >>> (24 : U64)) &&& (0xFF : U64)).toUInt8)
    (((v.toUInt64 >>> (32 : U64)) &&& (0xFF : U64)).toUInt8)
    (((v.toUInt64 >>> (40 : U64)) &&& (0xFF : U64)).toUInt8)
    (((v.toUInt64 >>> (48 : U64)) &&& (0xFF : U64)).toUInt8)
    (((v.toUInt64 >>> (56 : U64)) &&& (0xFF : U64)).toUInt8)).toInt64 = v
  rw [u64_le_roundtrip v.toUInt64]
  exact Int64.toInt64_toUInt64 v

/-! ### Group A: Little-Endian Primitives (`read_i32`, `read_i64`, `read_f64`) -/

theorem read_i32_exact (b : OdinSlice U8) :
    (∀ h4 : 4 ≤ b.size, read_i32 b = .ok (decodeI32LESlice b h4)) ∧
    (b.size < 4 → read_i32 b = .ub "slice index out of bounds") := by
  constructor
  · intro h4
    unfold read_i32 sliceLoadU32LE decodeI32LESlice decodeI32LE decodeU32LE
    have h0 : ¬ ((0 : I64).toInt < 0) := by decide
    have hz : (0 : I64).toInt.toNat = 0 := by decide
    simp only [h0, ite_false, hz, Nat.zero_add, h4, dite_true, result_bind_ok, result_pure_eq]
  · intro hlt
    unfold read_i32 sliceLoadU32LE
    have h0 : ¬ ((0 : I64).toInt < 0) := by decide
    have hz : (0 : I64).toInt.toNat = 0 := by decide
    have hn4 : ¬ (4 ≤ b.size) := by omega
    simp only [h0, ite_false, hz, Nat.zero_add, hn4, dite_false, result_bind_ub]

theorem read_i32_encode_roundtrip (v : I32) (rest : Array U8) :
    read_i32 (encodeI32LE v ++ rest) = .ok v := by
  have h4 : 4 ≤ (encodeI32LE v ++ rest).size := by
    simp [encodeI32LE_size]
  rw [(read_i32_exact (encodeI32LE v ++ rest)).1 h4]
  unfold decodeI32LESlice
  have g0 : (encodeI32LE v ++ rest)[0]'(by omega) = (encodeI32LE v)[0]'(by rw [encodeI32LE_size]; omega) :=
    Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
  have g1 : (encodeI32LE v ++ rest)[1]'(by omega) = (encodeI32LE v)[1]'(by rw [encodeI32LE_size]; omega) :=
    Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
  have g2 : (encodeI32LE v ++ rest)[2]'(by omega) = (encodeI32LE v)[2]'(by rw [encodeI32LE_size]; omega) :=
    Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
  have g3 : (encodeI32LE v ++ rest)[3]'(by omega) = (encodeI32LE v)[3]'(by rw [encodeI32LE_size]; omega) :=
    Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
  rw [g0, g1, g2, g3, decodeI32LE_encodeI32LE]

theorem read_i64_exact (b : OdinSlice U8) :
    (∀ h8 : 8 ≤ b.size, read_i64 b = .ok (decodeI64LESlice b h8)) ∧
    (b.size < 8 → read_i64 b = .ub "slice index out of bounds") := by
  constructor
  · intro h8
    unfold read_i64 sliceLoadU64LE decodeI64LESlice decodeI64LE decodeU64LE
    have h0 : ¬ ((0 : I64).toInt < 0) := by decide
    have hz : (0 : I64).toInt.toNat = 0 := by decide
    simp only [h0, ite_false, hz, Nat.zero_add, h8, dite_true, result_bind_ok, result_pure_eq]
  · intro hlt
    unfold read_i64 sliceLoadU64LE
    have h0 : ¬ ((0 : I64).toInt < 0) := by decide
    have hz : (0 : I64).toInt.toNat = 0 := by decide
    have hn8 : ¬ (8 ≤ b.size) := by omega
    simp only [h0, ite_false, hz, Nat.zero_add, hn8, dite_false, result_bind_ub]

theorem read_i64_encode_roundtrip (v : I64) (rest : Array U8) :
    read_i64 (encodeI64LE v ++ rest) = .ok v := by
  have h8 : 8 ≤ (encodeI64LE v ++ rest).size := by
    simp [encodeI64LE_size]
  rw [(read_i64_exact (encodeI64LE v ++ rest)).1 h8]
  unfold decodeI64LESlice
  have g0 : (encodeI64LE v ++ rest)[0]'(by omega) = (encodeI64LE v)[0]'(by rw [encodeI64LE_size]; omega) :=
    Array.getElem_append_left (by rw [encodeI64LE_size]; omega)
  have g1 : (encodeI64LE v ++ rest)[1]'(by omega) = (encodeI64LE v)[1]'(by rw [encodeI64LE_size]; omega) :=
    Array.getElem_append_left (by rw [encodeI64LE_size]; omega)
  have g2 : (encodeI64LE v ++ rest)[2]'(by omega) = (encodeI64LE v)[2]'(by rw [encodeI64LE_size]; omega) :=
    Array.getElem_append_left (by rw [encodeI64LE_size]; omega)
  have g3 : (encodeI64LE v ++ rest)[3]'(by omega) = (encodeI64LE v)[3]'(by rw [encodeI64LE_size]; omega) :=
    Array.getElem_append_left (by rw [encodeI64LE_size]; omega)
  have g4 : (encodeI64LE v ++ rest)[4]'(by omega) = (encodeI64LE v)[4]'(by rw [encodeI64LE_size]; omega) :=
    Array.getElem_append_left (by rw [encodeI64LE_size]; omega)
  have g5 : (encodeI64LE v ++ rest)[5]'(by omega) = (encodeI64LE v)[5]'(by rw [encodeI64LE_size]; omega) :=
    Array.getElem_append_left (by rw [encodeI64LE_size]; omega)
  have g6 : (encodeI64LE v ++ rest)[6]'(by omega) = (encodeI64LE v)[6]'(by rw [encodeI64LE_size]; omega) :=
    Array.getElem_append_left (by rw [encodeI64LE_size]; omega)
  have g7 : (encodeI64LE v ++ rest)[7]'(by omega) = (encodeI64LE v)[7]'(by rw [encodeI64LE_size]; omega) :=
    Array.getElem_append_left (by rw [encodeI64LE_size]; omega)
  rw [g0, g1, g2, g3, g4, g5, g6, g7, decodeI64LE_encodeI64LE]

theorem read_f64_exact (b : OdinSlice U8) :
    (∀ h8 : 8 ≤ b.size, read_f64 b = .ok (u64BitsToF64 (decodeU64LESlice b h8))) ∧
    (b.size < 8 → read_f64 b = .ub "slice index out of bounds") := by
  constructor
  · intro h8
    unfold read_f64 sliceLoadU64LE decodeU64LESlice decodeU64LE
    have h0 : ¬ ((0 : I64).toInt < 0) := by decide
    have hz : (0 : I64).toInt.toNat = 0 := by decide
    simp only [h0, ite_false, hz, Nat.zero_add, h8, dite_true, result_bind_ok, result_pure_eq]
  · intro hlt
    unfold read_f64 sliceLoadU64LE
    have h0 : ¬ ((0 : I64).toInt < 0) := by decide
    have hz : (0 : I64).toInt.toNat = 0 := by decide
    have hn8 : ¬ (8 ≤ b.size) := by omega
    simp only [h0, ite_false, hz, Nat.zero_add, hn8, dite_false, result_bind_ub]

/-! ### Private `findNul` and `bson_elem` Loop Lemmas -/

private theorem findNul_unfold (doc : Array U8) (i : Nat) :
    findNul doc i =
      if h : i < doc.size then
        if doc[i] != (0 : U8) then findNul doc (i + 1)
        else i
      else i := by
  unfold findNul
  by_cases hi : i < doc.size
  · have hrem : doc.size - i = (doc.size - (i + 1)) + 1 := by omega
    rw [hrem, findNulAux]
  · have hrem : doc.size - i = 0 := by omega
    rw [hrem, findNulAux]
    simp only [hi, dite_false]

private theorem findNul_ge (doc : Array U8) (i : Nat) : i ≤ findNul doc i := by
  rw [findNul_unfold]
  split
  · split
    · have ih := findNul_ge doc (i + 1)
      omega
    · exact Nat.le_refl i
  · exact Nat.le_refl i
termination_by doc.size - i

private theorem findNul_le (doc : Array U8) (i : Nat) (hi : i ≤ doc.size) :
    findNul doc i ≤ doc.size := by
  rw [findNul_unfold]
  split
  · rename_i hlt
    split
    · exact findNul_le doc (i + 1) (by omega)
    · omega
  · exact hi
termination_by doc.size - i

private theorem findNul_zero (doc : Array U8) (i : Nat) (hlt : findNul doc i < doc.size) :
    doc[findNul doc i]'hlt = (0 : U8) := by
  have huf := findNul_unfold doc i
  split at huf
  · rename_i hi
    split at huf
    · rename_i hne
      have hlt' : findNul doc (i + 1) < doc.size := by rw [← huf]; exact hlt
      have ih := findNul_zero doc (i + 1) hlt'
      simpa only [huf] using ih
    · rename_i heq
      simp at heq
      simpa only [huf] using heq
  · rename_i hni
    rw [huf] at hlt
    omega
termination_by doc.size - i

private theorem findNul_ne_zero (doc : Array U8) (i j : Nat)
    (hij : i ≤ j) (hj : j < findNul doc i) (hjd : j < doc.size) :
    doc[j]'hjd ≠ (0 : U8) := by
  rw [findNul_unfold] at hj
  split at hj
  · rename_i hi
    split at hj
    · rename_i hne
      by_cases hji : j = i
      · subst hji
        simp at hne
        exact hne
      · exact findNul_ne_zero doc (i + 1) j (by omega) hj hjd
    · omega
  · omega
termination_by doc.size - i

private theorem findNul_whileLoop (doc : OdinSlice U8) (hsz : (doc.size : Int) ≤ i64MaxInt)
    (e : Elem) (next : I64) (ok : OdinBool) (start : I64) (i : Nat) (fuel : Nat)
    (hi : i ≤ doc.size) (hfuel : doc.size - i + 1 ≤ fuel) :
    (whileLoop (ρ := Elem × I64 × OdinBool) fuel
      (fun (__cst_4 : Elem × I64 × I64 × OdinBool × I64) => do
        let (__cst_4_e, __cst_4_i, __cst_4_next, __cst_4_ok, __cst_4_start) := __cst_4
        let _e : Elem := __cst_4_e
        let i : I64 := __cst_4_i
        let _next : I64 := __cst_4_next
        let _ok : OdinBool := __cst_4_ok
        let _start : I64 := __cst_4_start
        pure (← (if (i < (← sliceLen doc)) then (do pure ((← sliceGet doc i) != (0 : U8))) else pure false)))
      (fun (__bst_5 : Elem × I64 × I64 × OdinBool × I64) => do
        let (__bst_5_e, __bst_5_i, __bst_5_next, __bst_5_ok, __bst_5_start) := __bst_5
        let mut e : Elem := __bst_5_e
        let mut i : I64 := __bst_5_i
        let mut next : I64 := __bst_5_next
        let mut ok : OdinBool := __bst_5_ok
        let mut start : I64 := __bst_5_start
        let __asgn_6 : I64 := (1 : I64)
        let __upd_7 : I64 := i + __asgn_6
        i := __upd_7
        return LoopStep.cont (e, i, next, ok, start))
      (e, Int64.ofInt i, next, ok, start)) =
    .ok (.done (e, Int64.ofInt (findNul doc i), next, ok, start)) := by
  let cond : (Elem × I64 × I64 × OdinBool × I64) → Result Bool :=
    fun (__cst_4 : Elem × I64 × I64 × OdinBool × I64) => do
      let (__cst_4_e, __cst_4_i, __cst_4_next, __cst_4_ok, __cst_4_start) := __cst_4
      let _e : Elem := __cst_4_e
      let i : I64 := __cst_4_i
      let _next : I64 := __cst_4_next
      let _ok : OdinBool := __cst_4_ok
      let _start : I64 := __cst_4_start
      pure (← (if (i < (← sliceLen doc)) then (do pure ((← sliceGet doc i) != (0 : U8))) else pure false))
  let body : (Elem × I64 × I64 × OdinBool × I64) → Result (LoopStep (Elem × I64 × I64 × OdinBool × I64) (Elem × I64 × OdinBool)) :=
    fun (__bst_5 : Elem × I64 × I64 × OdinBool × I64) => do
      let (__bst_5_e, __bst_5_i, __bst_5_next, __bst_5_ok, __bst_5_start) := __bst_5
      let mut e : Elem := __bst_5_e
      let mut i : I64 := __bst_5_i
      let mut next : I64 := __bst_5_next
      let mut ok : OdinBool := __bst_5_ok
      let mut start : I64 := __bst_5_start
      let __asgn_6 : I64 := (1 : I64)
      let __upd_7 : I64 := i + __asgn_6
      i := __upd_7
      return LoopStep.cont (e, i, next, ok, start)
  change whileLoop fuel cond body (e, Int64.ofInt i, next, ok, start) = _
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  rw [whileLoop]
  have hlen : sliceLen doc = .ok (Int64.ofInt doc.size) := sliceLen_ok doc hsz
  have hi_toInt : (Int64.ofInt i).toInt = (i : Int) :=
    i64_toInt_ofInt i (by unfold i64MinInt; omega) (by omega)
  have hsz_toInt : (Int64.ofInt doc.size).toInt = (doc.size : Int) :=
    i64_toInt_ofInt doc.size (by unfold i64MinInt; omega) hsz
  have hlt_iff : (Int64.ofInt i < Int64.ofInt doc.size) ↔ i < doc.size := by
    rw [i64_lt_iff, hi_toInt, hsz_toInt]
    omega
  by_cases hlt : i < doc.size
  · have hlt_i64 : Int64.ofInt i < Int64.ofInt doc.size := hlt_iff.mpr hlt
    have hget : sliceGet doc (Int64.ofInt i) = .ok (doc[i]'hlt) :=
      sliceGet_ofNat doc i hlt hsz
    have hcond : cond (e, Int64.ofInt i, next, ok, start) = .ok (doc[i]'hlt != (0 : U8)) := by
      simp only [cond, hlen, result_bind_ok, hlt_i64, ite_true, hget, result_pure_eq]
    by_cases hnz : (doc[i]'hlt != (0 : U8)) = true
    · have hfn : findNul doc i = findNul doc (i + 1) := by
        rw [findNul_unfold]
        simp [hlt, hnz]
      rw [hfn]
      have hinc : Int64.ofInt i + (1 : I64) = Int64.ofInt (i + 1 : Nat) := by
        apply i64_eq_of_toInt
        rw [i64_add_toInt]
        · rw [hi_toInt, i64_toInt_1, i64_toInt_ofInt (i + 1 : Nat) (by unfold i64MinInt; omega) (by omega)]
          omega
        · rw [hi_toInt, i64_toInt_1]; unfold i64MinInt; omega
        · rw [hi_toInt, i64_toInt_1]; omega
      have hbody : body (e, Int64.ofInt i, next, ok, start) =
          .ok (.cont (e, Int64.ofInt (i + 1 : Nat), next, ok, start)) := by
        simp only [body, hinc, result_pure_eq]
      simp only [hcond, hnz, result_bind_ok, Bool.not_true, Bool.false_eq_true, ite_false, hbody]
      exact findNul_whileLoop doc hsz e next ok start (i + 1) fuel' (by omega) (by omega)
    · have hfn : findNul doc i = i := by
        rw [findNul_unfold]
        simp [hlt, hnz]
      rw [hfn]
      have hnzf : (doc[i]'hlt != (0 : U8)) = false := by
        cases h : (doc[i]'hlt != (0 : U8)) <;> simp_all
      simp only [hcond, hnzf, result_bind_ok, Bool.not_false, ite_true]
  · have hlt_i64 : ¬ (Int64.ofInt i < Int64.ofInt doc.size) := by
      intro hc; exact hlt (hlt_iff.mp hc)
    have hcond : cond (e, Int64.ofInt i, next, ok, start) = .ok false := by
      simp only [cond, hlen, result_bind_ok, hlt_i64, ite_false, result_pure_eq]
    have hfn : findNul doc i = i := by
      rw [findNul_unfold]
      simp [hlt]
    rw [hfn]
    simp only [hcond, result_bind_ok, Bool.not_false, ite_true]
termination_by doc.size - i

private theorem findNul_whileLoop7 (doc : OdinSlice U8) (hsz : (doc.size : Int) ≤ i64MaxInt)
    (e : Elem) (i0 : I64) (j : Nat) (n next : I64) (ok : OdinBool) (start : I64) (fuel : Nat)
    (hj : j ≤ doc.size) (hfuel : doc.size - j + 1 ≤ fuel) :
    (whileLoop (ρ := Elem × I64 × OdinBool) fuel
      (fun (__cst : Elem × I64 × I64 × I64 × I64 × OdinBool × I64) => do
        let (_, _, j, _, _, _, _) := __cst
        pure (← (if (j < (← sliceLen doc)) then (do pure ((← sliceGet doc j) != (0 : U8))) else pure false)))
      (fun (__bst : Elem × I64 × I64 × I64 × I64 × OdinBool × I64) => do
        let (e, i0, j, n, next, ok, start) := __bst
        return LoopStep.cont (e, i0, j + (1 : I64), n, next, ok, start))
      (e, i0, Int64.ofInt j, n, next, ok, start)) =
    .ok (.done (e, i0, Int64.ofInt (findNul doc j), n, next, ok, start)) := by
  let cond : (Elem × I64 × I64 × I64 × I64 × OdinBool × I64) → Result Bool :=
    fun (_, _, j, _, _, _, _) => do
      pure (← (if (j < (← sliceLen doc)) then (do pure ((← sliceGet doc j) != (0 : U8))) else pure false))
  let body : (Elem × I64 × I64 × I64 × I64 × OdinBool × I64) →
      Result (LoopStep (Elem × I64 × I64 × I64 × I64 × OdinBool × I64) (Elem × I64 × OdinBool)) :=
    fun (e, i0, j, n, next, ok, start) => do
      return LoopStep.cont (e, i0, j + (1 : I64), n, next, ok, start)
  change whileLoop fuel cond body (e, i0, Int64.ofInt j, n, next, ok, start) = _
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  rw [whileLoop]
  have hlen : sliceLen doc = .ok (Int64.ofInt doc.size) := sliceLen_ok doc hsz
  have hj_toInt : (Int64.ofInt j).toInt = (j : Int) :=
    i64_toInt_ofInt j (by unfold i64MinInt; omega) (by omega)
  have hsz_toInt : (Int64.ofInt doc.size).toInt = (doc.size : Int) :=
    i64_toInt_ofInt doc.size (by unfold i64MinInt; omega) hsz
  have hlt_iff : (Int64.ofInt j < Int64.ofInt doc.size) ↔ j < doc.size := by
    rw [i64_lt_iff, hj_toInt, hsz_toInt]; omega
  by_cases hlt : j < doc.size
  · have hlt_i64 : Int64.ofInt j < Int64.ofInt doc.size := hlt_iff.mpr hlt
    have hget : sliceGet doc (Int64.ofInt j) = .ok (doc[j]'hlt) := sliceGet_ofNat doc j hlt hsz
    have hcond : cond (e, i0, Int64.ofInt j, n, next, ok, start) = .ok (doc[j]'hlt != (0 : U8)) := by
      simp only [cond, hlen, result_bind_ok, hlt_i64, ite_true, hget, result_pure_eq]
    by_cases hnz : (doc[j]'hlt != (0 : U8)) = true
    · have hfn : findNul doc j = findNul doc (j + 1) := by rw [findNul_unfold]; simp [hlt, hnz]
      rw [hfn]
      have hinc : Int64.ofInt j + (1 : I64) = Int64.ofInt (j + 1 : Nat) := by
        apply i64_eq_of_toInt
        rw [i64_add_toInt]
        · rw [hj_toInt, i64_toInt_1, i64_toInt_ofInt (j + 1 : Nat) (by unfold i64MinInt; omega) (by omega)]; omega
        · rw [hj_toInt, i64_toInt_1]; unfold i64MinInt; omega
        · rw [hj_toInt, i64_toInt_1]; omega
      have hbody : body (e, i0, Int64.ofInt j, n, next, ok, start) =
          .ok (.cont (e, i0, Int64.ofInt (j + 1 : Nat), n, next, ok, start)) := by
        simp only [body, hinc, result_pure_eq]
      simp only [hcond, hnz, result_bind_ok, Bool.not_true, Bool.false_eq_true, ite_false, hbody]
      exact findNul_whileLoop7 doc hsz e i0 (j + 1) n next ok start fuel' (by omega) (by omega)
    · have hfn : findNul doc j = j := by rw [findNul_unfold]; simp [hlt, hnz]
      rw [hfn]
      have hnzf : (doc[j]'hlt != (0 : U8)) = false := by cases h : (doc[j]'hlt != (0 : U8)) <;> simp_all
      simp only [hcond, hnzf, result_bind_ok, Bool.not_false, ite_true]
  · have hlt_i64 : ¬ (Int64.ofInt j < Int64.ofInt doc.size) := fun hc => hlt (hlt_iff.mp hc)
    have hcond : cond (e, i0, Int64.ofInt j, n, next, ok, start) = .ok false := by
      simp only [cond, hlen, result_bind_ok, hlt_i64, ite_false, result_pure_eq]
    have hfn : findNul doc j = j := by rw [findNul_unfold]; simp [hlt]
    rw [hfn]
    simp only [hcond, result_bind_ok, Bool.not_false, ite_true]
termination_by doc.size - j

private theorem findNul_append_nul (pre name rest : Array U8) (hnn : noNulBytes name) :
    findNul (pre ++ name ++ #[(0 : U8)] ++ rest) pre.size = pre.size + name.size := by
  suffices haux : ∀ k (hk : k ≤ name.size),
      findNul (pre ++ name ++ #[(0 : U8)] ++ rest) (pre.size + k) = pre.size + name.size by
    simpa using haux 0 (Nat.zero_le _)
  intro k hk
  induction hrem : name.size - k generalizing k with
  | zero =>
    have hkeq : k = name.size := by omega
    subst hkeq
    rw [findNul_unfold]
    have hlt : pre.size + name.size < (pre ++ name ++ #[(0 : U8)] ++ rest).size := by
      simp; omega
    have hget : (pre ++ name ++ #[(0 : U8)] ++ rest)[pre.size + name.size]'hlt = (0 : U8) := by
      have h1 : pre.size + name.size < (pre ++ name ++ #[(0 : U8)]).size := by simp
      rw [Array.getElem_append_left h1]
      rw [Array.getElem_append_right (by simp)]
      simp
    simp only [hlt, dite_true, hget, bne_self_eq_false, Bool.false_eq_true, ite_false]
  | succ rem ih =>
    have hklt : k < name.size := by omega
    rw [findNul_unfold]
    have hlt : pre.size + k < (pre ++ name ++ #[(0 : U8)] ++ rest).size := by simp; omega
    have hget : (pre ++ name ++ #[(0 : U8)] ++ rest)[pre.size + k]'hlt = name[k]'hklt := by
      have h1 : pre.size + k < (pre ++ name ++ #[(0 : U8)]).size := by simp; omega
      rw [Array.getElem_append_left h1]
      have h2 : pre.size + k < (pre ++ name).size := by simp; omega
      rw [Array.getElem_append_left h2]
      rw [Array.getElem_append_right (by omega)]
      simp
    have hne : name[k]'hklt ≠ (0 : U8) := hnn k hklt
    have hneb : (name[k]'hklt != (0 : U8)) = true := by simp [hne]
    simp only [hlt, dite_true, hget, hneb, ite_true]
    have hnext : pre.size + k + 1 = pre.size + (k + 1) := by omega
    rw [hnext]
    exact ih (k + 1) (by omega) (by omega)

/-! ### Group B: Core BSON Wire Element Decoder (`bson_elem`) -/

private theorem bson_elem_finish (doc : OdinSlice U8)
    (hsz : (doc.size : Int) ≤ i64MaxInt)
    (kind : Kind) (name : OdinString) (valStart : Nat) (hvs : valStart ≤ doc.size)
    (nI64 : I64) (nVal : Int) (hnEq : nI64.toInt = nVal)
    (hstrPos : isStringLikeKind kind = true → 1 ≤ nVal) :
    ((if nI64 < (0 : I64) then Result.ok true
      else Result.ok (decide (nI64 > Int64.ofInt doc.size - Int64.ofInt valStart))) >>= fun __do_lift =>
      if __do_lift = true then Result.ok (({} : Elem), (0 : I64), false)
      else
        (if (((kind == Kind.String) || (kind == Kind.JS)) || (kind == Kind.Symbol)) then
          sliceGet doc (((Int64.ofInt valStart) + nI64) - (1 : I64)) >>= fun b => Result.ok (b != (0 : U8))
         else Result.ok false) >>= fun __do_lift_nul =>
        if __do_lift_nul = true then Result.ok (({} : Elem), (0 : I64), false)
        else sliceSub doc (Int64.ofInt valStart) ((Int64.ofInt valStart) + nI64) >>= fun __do_lift =>
          Result.ok ({ kind := kind, name := name, value := __do_lift }, (Int64.ofInt valStart) + nI64, true)) =
    .ok (if nVal < 0 || nVal > (doc.size : Int) - (valStart : Int) then
          ({}, (0 : I64), false)
        else
          let valEnd := valStart + nVal.toNat
          if isStringLikeKind kind && doc[valEnd - 1]? != some (0 : U8) then
            ({}, (0 : I64), false)
          else
            ({ kind := kind, name := name, value := doc.extract valStart valEnd }, Int64.ofInt valEnd, true)) := by
  have hvs_toInt : (Int64.ofInt valStart).toInt = (valStart : Int) :=
    i64_toInt_ofInt valStart (by unfold i64MinInt; omega) (by omega)
  have hsz_toInt : (Int64.ofInt doc.size).toInt = (doc.size : Int) :=
    i64_toInt_ofInt doc.size (by unfold i64MinInt; omega) hsz
  have hrem_toInt : (Int64.ofInt doc.size - Int64.ofInt valStart).toInt = (doc.size : Int) - (valStart : Int) := by
    rw [i64_sub_toInt]
    · rw [hsz_toInt, hvs_toInt]
    · rw [hsz_toInt, hvs_toInt]; unfold i64MinInt; omega
    · rw [hsz_toInt, hvs_toInt]; omega
  have hnlt_iff : (nI64 < (0 : I64)) ↔ nVal < 0 := by rw [i64_lt_iff, hnEq, i64_toInt_0]
  by_cases hneg : nVal < 0
  · have hlt : nI64 < (0 : I64) := hnlt_iff.mpr hneg
    simp only [hlt, ite_true, result_bind_ok, hneg, decide_true, Bool.true_or]
  · have hnlt : ¬ (nI64 < (0 : I64)) := fun h => hneg (hnlt_iff.mp h)
    have hgt_iff : (nI64 > Int64.ofInt doc.size - Int64.ofInt valStart) ↔ nVal > (doc.size : Int) - (valStart : Int) := by
      change (Int64.ofInt doc.size - Int64.ofInt valStart < nI64) ↔ _
      rw [i64_lt_iff, hrem_toInt, hnEq]
    by_cases hgt : nVal > (doc.size : Int) - (valStart : Int)
    · have hgt' : nI64 > Int64.ofInt doc.size - Int64.ofInt valStart := hgt_iff.mpr hgt
      simp only [hnlt, ite_false, result_bind_ok, hgt', decide_true, ite_true, hneg, hgt, Bool.or_true]
    · have hngt' : ¬ (nI64 > Int64.ofInt doc.size - Int64.ofInt valStart) := fun h => hgt (hgt_iff.mp h)
      have hadd_toInt : ((Int64.ofInt valStart) + nI64).toInt = (valStart : Int) + nVal := by
        rw [i64_add_toInt]
        · rw [hvs_toInt, hnEq]
        · rw [hvs_toInt, hnEq]; unfold i64MinInt; omega
        · rw [hvs_toInt, hnEq]; omega
      have hsum_eq : (Int64.ofInt valStart) + nI64 = Int64.ofInt (valStart + nVal.toNat : Nat) := by
        apply i64_eq_of_toInt
        rw [hadd_toInt, i64_toInt_ofInt (valStart + nVal.toNat : Nat) (by unfold i64MinInt; omega) (by omega)]
        omega
      have hsub : sliceSub doc (Int64.ofInt valStart) ((Int64.ofInt valStart) + nI64) =
          .ok (doc.extract valStart (valStart + nVal.toNat)) := by
        have hs := sliceSub_ok doc (Int64.ofInt valStart) ((Int64.ofInt valStart) + nI64)
          (by rw [hvs_toInt]; omega)
          (by rw [hvs_toInt, hadd_toInt]; omega)
          (by rw [hadd_toInt]; omega)
        have hn1 : (Int64.ofInt valStart).toInt.toNat = valStart := by rw [hvs_toInt]; omega
        have hn2 : ((Int64.ofInt valStart) + nI64).toInt.toNat = valStart + nVal.toNat := by
          rw [hadd_toInt]; omega
        rwa [hn1, hn2] at hs
      have hsl_eq : (((kind == Kind.String) || (kind == Kind.JS)) || (kind == Kind.Symbol)) = isStringLikeKind kind := rfl
      simp only [hnlt, ite_false, result_bind_ok, hngt', decide_false, Bool.false_eq_true,
        hneg, hgt, Bool.or_self, hsl_eq]
      by_cases hsl : isStringLikeKind kind = true
      · have hn1 : 1 ≤ nVal := hstrPos hsl
        have hlast_lt : valStart + nVal.toNat - 1 < doc.size := by omega
        have hlast_sub : ((Int64.ofInt valStart + nI64) - (1 : I64)).toInt = ((valStart + nVal.toNat - 1 : Nat) : Int) := by
          rw [i64_sub_toInt, hadd_toInt, i64_toInt_1]
          · omega
          · rw [hadd_toInt, i64_toInt_1]; unfold i64MinInt; omega
          · rw [hadd_toInt, i64_toInt_1]; omega
        have hget_last : sliceGet doc (((Int64.ofInt valStart) + nI64) - (1 : I64)) =
            .ok (doc[valStart + nVal.toNat - 1]'hlast_lt) := by
          have hg := sliceGet_ok doc (((Int64.ofInt valStart) + nI64) - (1 : I64))
            (by rw [hlast_sub]; omega) (by rw [hlast_sub]; omega)
          have htn : (((Int64.ofInt valStart) + nI64) - (1 : I64)).toInt.toNat = valStart + nVal.toNat - 1 := by
            rw [hlast_sub]; omega
          simpa only [htn] using hg
        have hopt : doc[valStart + nVal.toNat - 1]? = some (doc[valStart + nVal.toNat - 1]'hlast_lt) :=
          Array.getElem?_eq_getElem hlast_lt
        have hbne_eq : (doc[valStart + nVal.toNat - 1]'hlast_lt != (0 : U8)) =
            (some (doc[valStart + nVal.toNat - 1]'hlast_lt) != some (0 : U8)) := rfl
        simp only [hsl, ite_true, Bool.true_and, hget_last, result_bind_ok, hopt, ← hbne_eq]
        cases hnul : (doc[valStart + nVal.toNat - 1]'hlast_lt != (0 : U8))
        · simp only [Bool.false_eq_true, ite_false]
          rw [hsub]
          simp only [result_bind_ok, hsum_eq]
        · simp only [ite_true]
      · have hslf : isStringLikeKind kind = false := by cases h : isStringLikeKind kind <;> simp_all
        simp only [hslf, Bool.false_eq_true, ite_false, Bool.false_and, result_bind_ok]
        rw [hsub]
        simp only [result_bind_ok, hsum_eq]

private theorem i64_toInt_5 : (5 : I64).toInt = 5 := by decide

private theorem lenPrefixedPayloadLen_ge5 (k : Kind) (rawLen n : Int)
    (h : lenPrefixedPayloadLen k rawLen = some n) : 5 ≤ n := by
  unfold lenPrefixedPayloadLen at h
  split at h
  · split at h
    · simp at h
    · simp only [Option.some.injEq] at h; omega
  · split at h
    · split at h
      · simp at h
      · simp only [Option.some.injEq] at h; omega
    · split at h
      · simp at h
      · simp only [Option.some.injEq] at h; omega

private theorem bson_elem_switch_tail (doc : OdinSlice U8) (fuel : Nat)
    (hsz : (doc.size : Int) ≤ i64MaxInt) (hfuel : doc.size ≤ fuel)
    (kind : Kind) (name : OdinString) (valStart : Nat) (hvs1 : 1 ≤ valStart) (hvs : valStart ≤ doc.size)
    (next0 : I64) (ok0 : OdinBool) (start0 : I64) :
    (show Result (Elem × I64 × OdinBool) from do
      let mut e : Elem := { kind := kind, name := name, value := #[] }
      let mut i : I64 := Int64.ofInt valStart
      let mut next : I64 := next0
      let mut ok : OdinBool := ok0
      let mut start : I64 := start0
      let mut n : I64 := (0 : I64)
      let __sw_14 : Kind := e.kind
      if (((__sw_14).raw == (Kind.Double).raw) || ((__sw_14).raw == (Kind.Date_Time).raw) || ((__sw_14).raw == (Kind.Timestamp).raw) || ((__sw_14).raw == (Kind.Int64).raw)) then do
        let __asgn_15 : I64 := (8 : I64)
        n := __asgn_15
      else if (((__sw_14).raw == (Kind.Regex).raw)) then do
        let mut j : I64 := i
        match ← whileLoop fuel
          (fun (__cst_17 : (Elem × I64 × I64 × I64 × I64 × OdinBool × I64)) => do
            let (_, _, j, _, _, _, _) := __cst_17
            pure (← (if (j < (← sliceLen doc)) then (do pure (((← sliceGet doc j) != (0 : U8)))) else pure false)))
          (fun (__bst_18 : (Elem × I64 × I64 × I64 × I64 × OdinBool × I64)) => do
            let (e, i, j, n, next, ok, start) := __bst_18
            return LoopStep.cont (e, i, j + (1 : I64), n, next, ok, start))
          (e, i, j, n, next, ok, start) with
        | .ret __lret_21 => return __lret_21
        | .done __ldone_22 => do
          let (e', i', j', n', next', ok', start') := __ldone_22
          e := e'; i := i'; j := j'; n := n'; next := next'; ok := ok'; start := start'
        if (j >= (← sliceLen doc)) then do
          return (({} : Elem), (0 : I64), false)
        j := j + (1 : I64)
        match ← whileLoop fuel
          (fun (__cst_25 : (Elem × I64 × I64 × I64 × I64 × OdinBool × I64)) => do
            let (_, _, j, _, _, _, _) := __cst_25
            pure (← (if (j < (← sliceLen doc)) then (do pure (((← sliceGet doc j) != (0 : U8)))) else pure false)))
          (fun (__bst_26 : (Elem × I64 × I64 × I64 × I64 × OdinBool × I64)) => do
            let (e, i, j, n, next, ok, start) := __bst_26
            return LoopStep.cont (e, i, j + (1 : I64), n, next, ok, start))
          (e, i, j, n, next, ok, start) with
        | .ret __lret_29 => return __lret_29
        | .done __ldone_30 => do
          let (e', i', j', n', next', ok', start') := __ldone_30
          e := e'; i := i'; j := j'; n := n'; next := next'; ok := ok'; start := start'
        if (j >= (← sliceLen doc)) then do
          return (({} : Elem), (0 : I64), false)
        n := (j + (1 : I64)) - i
      else if (((__sw_14).raw == (Kind.String).raw) || ((__sw_14).raw == (Kind.JS).raw) || ((__sw_14).raw == (Kind.Symbol).raw) || ((__sw_14).raw == (Kind.Document).raw) || ((__sw_14).raw == (Kind.Array).raw) || ((__sw_14).raw == (Kind.Binary).raw)) then do
        if (((← sliceLen doc) - i) < (4 : I64)) then do
          return (({} : Elem), (0 : I64), false)
        let __init_32 : I64 := i32ToI64 (← read_i32 (← sliceSub doc i (← sliceLen doc)))
        let mut raw_n : I64 := __init_32
        if ((((e).kind == Kind.String) || ((e).kind == Kind.JS)) || ((e).kind == Kind.Symbol)) then do
          if (raw_n < (1 : I64)) then do
            return (({} : Elem), (0 : I64), false)
          n := raw_n + (4 : I64)
        else do
          if ((e).kind == Kind.Binary) then do
            if (raw_n < (0 : I64)) then do
              return (({} : Elem), (0 : I64), false)
            n := raw_n + (5 : I64)
          else do
            if (raw_n < (5 : I64)) then do
              return (({} : Elem), (0 : I64), false)
            n := raw_n
      else if (((__sw_14).raw == (Kind.Object_Id).raw)) then do
        n := (12 : I64)
      else if (((__sw_14).raw == (Kind.Bool).raw)) then do
        n := (1 : I64)
      else if (((__sw_14).raw == (Kind.Int32).raw)) then do
        n := (4 : I64)
      else if (((__sw_14).raw == (Kind.Decimal128).raw)) then do
        n := (16 : I64)
      else if (((__sw_14).raw == (Kind.Null).raw) || ((__sw_14).raw == (Kind.Undefined).raw) || ((__sw_14).raw == (Kind.Min_Key).raw) || ((__sw_14).raw == (Kind.Max_Key).raw)) then do
        n := (0 : I64)
      else do
        return (({} : Elem), (0 : I64), false)
      if (← (if (n < (0 : I64)) then pure true else (do pure ((n > ((← sliceLen doc) - i)))))) then do
        return (({} : Elem), (0 : I64), false)
      if (← (if (((((e).kind == Kind.String) || ((e).kind == Kind.JS)) || ((e).kind == Kind.Symbol))) then (do pure (((← sliceGet doc (((i + n) - (1 : I64)))) != (0 : U8)))) else pure false)) then do
        return (({} : Elem), (0 : I64), false)
      let __asgn_41 : OdinSlice U8 := (← sliceSub doc i (i + n))
      e := ({ e with value := __asgn_41 } : Elem)
      return (e, (i + n), true)) =
    .ok (
      let nOpt : Option Int :=
        if isFixed8Kind kind then some 8
        else if kind.raw == (11 : U8) then
          let j1 := findNul doc valStart
          if j1 >= doc.size then none
          else
            let j2 := findNul doc (j1 + 1)
            if j2 >= doc.size then none
            else some (((j2 + 1) - valStart : Nat) : Int)
        else if isLenPrefixedKind kind then
          if h4 : valStart + 4 ≤ doc.size then
            let rawLen := decodeI32LE
              (doc[valStart]'(by omega))
              (doc[valStart + 1]'(by omega))
              (doc[valStart + 2]'(by omega))
              (doc[valStart + 3]'(by omega))
            lenPrefixedPayloadLen kind rawLen.toInt
          else none
        else if kind.raw == (7 : U8) then some 12
        else if kind.raw == (8 : U8) then some 1
        else if kind.raw == (16 : U8) then some 4
        else if kind.raw == (19 : U8) then some 16
        else if isZeroLenKind kind then some 0
        else none
      match nOpt with
      | none => ({}, (0 : I64), false)
      | some n =>
        if n < 0 || n > (doc.size : Int) - (valStart : Int) then
          ({}, (0 : I64), false)
        else
          let valEnd := valStart + n.toNat
          if isStringLikeKind kind && doc[valEnd - 1]? != some (0 : U8) then
            ({}, (0 : I64), false)
          else
            ({ kind := kind, name := name, value := doc.extract valStart valEnd }, Int64.ofInt valEnd, true)) := by
  have hlen : sliceLen doc = .ok (Int64.ofInt doc.size) := sliceLen_ok doc hsz
  have hvs_toInt : (Int64.ofInt valStart).toInt = (valStart : Int) :=
    i64_toInt_ofInt valStart (by unfold i64MinInt; omega) (by omega)
  have hsz_toInt : (Int64.ofInt doc.size).toInt = (doc.size : Int) :=
    i64_toInt_ofInt doc.size (by unfold i64MinInt; omega) hsz
  have hf8_eq : (((kind.raw == (Kind.Double).raw) || (kind.raw == (Kind.Date_Time).raw) ||
      (kind.raw == (Kind.Timestamp).raw) || (kind.raw == (Kind.Int64).raw))) = isFixed8Kind kind := rfl
  have hlp_eq : (((kind.raw == (Kind.String).raw) || (kind.raw == (Kind.JS).raw) ||
      (kind.raw == (Kind.Symbol).raw) || (kind.raw == (Kind.Document).raw) ||
      (kind.raw == (Kind.Array).raw) || (kind.raw == (Kind.Binary).raw))) = isLenPrefixedKind kind := rfl
  have hz_eq : (((kind.raw == (Kind.Null).raw) || (kind.raw == (Kind.Undefined).raw) ||
      (kind.raw == (Kind.Min_Key).raw) || (kind.raw == (Kind.Max_Key).raw))) = isZeroLenKind kind := rfl
  have hnotStr_of_raw : ∀ (hnot : kind.raw ≠ 2 ∧ kind.raw ≠ 13 ∧ kind.raw ≠ 14), isStringLikeKind kind = true → False := by
    intro hnot hs
    rcases kind with ⟨r⟩
    unfold isStringLikeKind at hs
    simp [Kind.String, Kind.JS, Kind.Symbol] at hs
    rcases hs with (rfl | rfl) | rfl <;> simp at hnot
  dsimp only
  rw [hf8_eq, hlp_eq, hz_eq]
  simp only [Kind.Regex, Kind.Object_Id, Kind.Bool, Kind.Int32, Kind.Decimal128]
  by_cases h1 : isFixed8Kind kind = true
  · have hns : isStringLikeKind kind = true → 1 ≤ (8 : Int) := fun _ => by omega
    simp only [h1, ite_true, hlen, result_bind_ok, result_pure_eq]
    exact bson_elem_finish doc hsz kind name valStart hvs (8 : I64) 8 (by decide) hns
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases hrx : (kind.raw == (11 : U8)) = true
    · simp only [hrx, ite_true]
      have hloop1 := findNul_whileLoop7 doc hsz { kind := kind, name := name, value := #[] }
        (Int64.ofInt valStart) valStart (0 : I64) next0 ok0 start0 fuel hvs (by omega)
      simp only [hlen, result_bind_ok, result_pure_eq] at hloop1
      let j1 := findNul doc valStart
      have hj1_ge : valStart ≤ j1 := findNul_ge doc valStart
      have hj1_le : j1 ≤ doc.size := findNul_le doc valStart hvs
      have hj1_toInt : (Int64.ofInt j1).toInt = (j1 : Int) :=
        i64_toInt_ofInt j1 (by unfold i64MinInt; omega) (by omega)
      have hge1_iff : (Int64.ofInt j1 ≥ Int64.ofInt doc.size) ↔ j1 ≥ doc.size := by
        change (Int64.ofInt doc.size ≤ Int64.ofInt j1) ↔ _
        rw [i64_le_iff, hsz_toInt, hj1_toInt]; omega
      simp only [hlen, result_bind_ok, result_pure_eq, hloop1]
      by_cases hge1 : j1 ≥ doc.size
      · have hge1' : Int64.ofInt j1 ≥ Int64.ofInt doc.size := hge1_iff.mpr hge1
        simp only [j1] at hge1 hge1'
        simp only [hge1', ite_true, hge1]
      · have hnge1' : ¬ (Int64.ofInt j1 ≥ Int64.ofInt doc.size) := fun h => hge1 (hge1_iff.mp h)
        have hj1_inc : Int64.ofInt j1 + (1 : I64) = Int64.ofInt (j1 + 1 : Nat) := by
          apply i64_eq_of_toInt
          rw [i64_add_toInt, hj1_toInt, i64_toInt_1,
            i64_toInt_ofInt (j1 + 1 : Nat) (by unfold i64MinInt; omega) (by omega)]
          · omega
          · rw [hj1_toInt, i64_toInt_1]; unfold i64MinInt; omega
          · rw [hj1_toInt, i64_toInt_1]; omega
        have hloop2 := findNul_whileLoop7 doc hsz { kind := kind, name := name, value := #[] }
          (Int64.ofInt valStart) (j1 + 1) (0 : I64) next0 ok0 start0 fuel (by omega) (by omega)
        simp only [hlen, result_bind_ok, result_pure_eq] at hloop2
        let j2 := findNul doc (j1 + 1)
        have hj2_ge : j1 + 1 ≤ j2 := findNul_ge doc (j1 + 1)
        have hj2_le : j2 ≤ doc.size := findNul_le doc (j1 + 1) (by omega)
        have hj2_toInt : (Int64.ofInt j2).toInt = (j2 : Int) :=
          i64_toInt_ofInt j2 (by unfold i64MinInt; omega) (by omega)
        have hge2_iff : (Int64.ofInt j2 ≥ Int64.ofInt doc.size) ↔ j2 ≥ doc.size := by
          change (Int64.ofInt doc.size ≤ Int64.ofInt j2) ↔ _
          rw [i64_le_iff, hsz_toInt, hj2_toInt]; omega
        simp only [j1] at hge1 hnge1' hj1_inc hloop2
        simp only [hnge1', ite_false, hge1, hj1_inc, hloop2, result_bind_ok]
        by_cases hge2 : j2 ≥ doc.size
        · have hge2' : Int64.ofInt j2 ≥ Int64.ofInt doc.size := hge2_iff.mpr hge2
          simp only [j2, j1] at hge2 hge2'
          simp only [hge2', ite_true, hge2]
        · have hnge2' : ¬ (Int64.ofInt j2 ≥ Int64.ofInt doc.size) := fun h => hge2 (hge2_iff.mp h)
          have hrx_len_toInt : ((Int64.ofInt j2 + (1 : I64)) - Int64.ofInt valStart).toInt =
              (((j2 + 1) - valStart : Nat) : Int) := by
            have hj2p1 : (Int64.ofInt j2 + (1 : I64)).toInt = (j2 : Int) + 1 := by
              rw [i64_add_toInt, hj2_toInt, i64_toInt_1]
              · rw [hj2_toInt, i64_toInt_1]; unfold i64MinInt; omega
              · rw [hj2_toInt, i64_toInt_1]; omega
            rw [i64_sub_toInt, hj2p1, hvs_toInt]
            · omega
            · rw [hj2p1, hvs_toInt]; unfold i64MinInt; omega
            · rw [hj2p1, hvs_toInt]; omega
          have hfin := bson_elem_finish doc hsz kind name valStart hvs
            ((Int64.ofInt j2 + (1 : I64)) - Int64.ofInt valStart) (((j2 + 1) - valStart : Nat) : Int)
            hrx_len_toInt (fun _ => by omega)
          simp only [j2, j1] at hge2 hnge2' hfin
          simp only [hnge2', ite_false, hge2]
          exact hfin
    · simp only [hrx, Bool.false_eq_true, ite_false]
      by_cases h2 : isLenPrefixedKind kind = true
      · simp only [h2, ite_true]
        have hrem_toInt : (Int64.ofInt doc.size - Int64.ofInt valStart).toInt = (doc.size : Int) - (valStart : Int) := by
          rw [i64_sub_toInt]
          · rw [hsz_toInt, hvs_toInt]
          · rw [hsz_toInt, hvs_toInt]; unfold i64MinInt; omega
          · rw [hsz_toInt, hvs_toInt]; omega
        have hlt4_iff : (Int64.ofInt doc.size - Int64.ofInt valStart < (4 : I64)) ↔ ¬ (valStart + 4 ≤ doc.size) := by
          rw [i64_lt_iff, hrem_toInt, i64_toInt_4]; omega
        by_cases h4 : valStart + 4 ≤ doc.size
        · have hnlt4 : ¬ (Int64.ofInt doc.size - Int64.ofInt valStart < (4 : I64)) :=
            fun hc => (hlt4_iff.mp hc) h4
          have hsubTail : sliceSub doc (Int64.ofInt valStart) (Int64.ofInt doc.size) =
              .ok (doc.extract valStart doc.size) := by
            have hs := sliceSub_ok doc (Int64.ofInt valStart) (Int64.ofInt doc.size)
              (by rw [hvs_toInt]; omega)
              (by rw [hvs_toInt, hsz_toInt]; omega)
              (by rw [hsz_toInt]; omega)
            have hn1 : (Int64.ofInt valStart).toInt.toNat = valStart := by rw [hvs_toInt]; omega
            have hn2 : (Int64.ofInt doc.size).toInt.toNat = doc.size := by rw [hsz_toInt]; omega
            rwa [hn1, hn2] at hs
          have htail_sz : (doc.extract valStart doc.size).size = doc.size - valStart := by
            simp [Array.size_extract]
          have hread : read_i32 (doc.extract valStart doc.size) =
              .ok (decodeI32LE
                (doc[valStart]'(by omega))
                (doc[valStart + 1]'(by omega))
                (doc[valStart + 2]'(by omega))
                (doc[valStart + 3]'(by omega))) := by
            rw [(read_i32_exact (doc.extract valStart doc.size)).1 (by omega)]
            unfold decodeI32LESlice
            congr 1
            have e0 : (doc.extract valStart doc.size)[0]'(by omega) = doc[valStart]'(by omega) := by simp [Array.getElem_extract]
            have e1 : (doc.extract valStart doc.size)[1]'(by omega) = doc[valStart + 1]'(by omega) := by simp [Array.getElem_extract]
            have e2 : (doc.extract valStart doc.size)[2]'(by omega) = doc[valStart + 2]'(by omega) := by simp [Array.getElem_extract]
            have e3 : (doc.extract valStart doc.size)[3]'(by omega) = doc[valStart + 3]'(by omega) := by simp [Array.getElem_extract]
            rw [e0, e1, e2, e3]
          have hstep : ∀ (rawLen : I32),
              read_i32 (doc.extract valStart doc.size) = .ok rawLen →
              (do
                let __do_lift ← read_i32 (doc.extract valStart doc.size)
                if (((kind == Kind.String) || (kind == Kind.JS)) || (kind == Kind.Symbol)) then
                  if (i32ToI64 __do_lift < (1 : I64)) then Result.ok (({} : Elem), (0 : I64), false)
                  else
                    (if (i32ToI64 __do_lift + (4 : I64) < (0 : I64)) then Result.ok true
                     else Result.ok (decide (i32ToI64 __do_lift + (4 : I64) > Int64.ofInt doc.size - Int64.ofInt valStart))) >>= fun __do_lift_1 =>
                      if __do_lift_1 = true then Result.ok (({} : Elem), (0 : I64), false)
                      else
                        (if (((kind == Kind.String) || (kind == Kind.JS)) || (kind == Kind.Symbol)) then
                          sliceGet doc (((Int64.ofInt valStart) + (i32ToI64 __do_lift + (4 : I64))) - (1 : I64)) >>= fun b => Result.ok (b != (0 : U8))
                         else Result.ok false) >>= fun __do_lift_n =>
                        if __do_lift_n = true then Result.ok (({} : Elem), (0 : I64), false)
                        else sliceSub doc (Int64.ofInt valStart) ((Int64.ofInt valStart) + (i32ToI64 __do_lift + (4 : I64))) >>= fun __do_lift_2 =>
                          Result.ok ({ kind := kind, name := name, value := __do_lift_2 }, (Int64.ofInt valStart) + (i32ToI64 __do_lift + (4 : I64)), true)
                else if (kind == Kind.Binary) then
                  if (i32ToI64 __do_lift < (0 : I64)) then Result.ok (({} : Elem), (0 : I64), false)
                  else
                    (if (i32ToI64 __do_lift + (5 : I64) < (0 : I64)) then Result.ok true
                     else Result.ok (decide (i32ToI64 __do_lift + (5 : I64) > Int64.ofInt doc.size - Int64.ofInt valStart))) >>= fun __do_lift_1 =>
                      if __do_lift_1 = true then Result.ok (({} : Elem), (0 : I64), false)
                      else
                        (if (((kind == Kind.String) || (kind == Kind.JS)) || (kind == Kind.Symbol)) then
                          sliceGet doc (((Int64.ofInt valStart) + (i32ToI64 __do_lift + (5 : I64))) - (1 : I64)) >>= fun b => Result.ok (b != (0 : U8))
                         else Result.ok false) >>= fun __do_lift_n =>
                        if __do_lift_n = true then Result.ok (({} : Elem), (0 : I64), false)
                        else sliceSub doc (Int64.ofInt valStart) ((Int64.ofInt valStart) + (i32ToI64 __do_lift + (5 : I64))) >>= fun __do_lift_2 =>
                          Result.ok ({ kind := kind, name := name, value := __do_lift_2 }, (Int64.ofInt valStart) + (i32ToI64 __do_lift + (5 : I64)), true)
                else
                  if (i32ToI64 __do_lift < (5 : I64)) then Result.ok (({} : Elem), (0 : I64), false)
                  else
                    (if (i32ToI64 __do_lift < (0 : I64)) then Result.ok true
                     else Result.ok (decide (i32ToI64 __do_lift > Int64.ofInt doc.size - Int64.ofInt valStart))) >>= fun __do_lift_1 =>
                      if __do_lift_1 = true then Result.ok (({} : Elem), (0 : I64), false)
                      else
                        (if (((kind == Kind.String) || (kind == Kind.JS)) || (kind == Kind.Symbol)) then
                          sliceGet doc (((Int64.ofInt valStart) + i32ToI64 __do_lift) - (1 : I64)) >>= fun b => Result.ok (b != (0 : U8))
                         else Result.ok false) >>= fun __do_lift_n =>
                        if __do_lift_n = true then Result.ok (({} : Elem), (0 : I64), false)
                        else sliceSub doc (Int64.ofInt valStart) ((Int64.ofInt valStart) + i32ToI64 __do_lift) >>= fun __do_lift_2 =>
                          Result.ok ({ kind := kind, name := name, value := __do_lift_2 }, (Int64.ofInt valStart) + i32ToI64 __do_lift, true)) =
              .ok (match lenPrefixedPayloadLen kind rawLen.toInt with
                   | none => ({}, (0 : I64), false)
                   | some n =>
                     if n < 0 || n > (doc.size : Int) - (valStart : Int) then
                       ({}, (0 : I64), false)
                     else
                       let valEnd := valStart + n.toNat
                       if isStringLikeKind kind && doc[valEnd - 1]? != some (0 : U8) then
                         ({}, (0 : I64), false)
                       else
                         ({ kind := kind, name := name, value := doc.extract valStart valEnd }, Int64.ofInt valEnd, true)) := by
            intro rawLen hr
            have hx := i32_toInt_bounds rawLen
            simp only [hr, result_bind_ok]
            unfold lenPrefixedPayloadLen
            by_cases hsjs : (((kind == Kind.String) || (kind == Kind.JS)) || (kind == Kind.Symbol)) = true
            · simp only [hsjs, ite_true]
              have hlt1_iff : (i32ToI64 rawLen < (1 : I64)) ↔ rawLen.toInt < 1 := by
                rw [i64_lt_iff, i32ToI64_toInt, i64_toInt_1]
              by_cases hlt1 : rawLen.toInt < 1
              · have hlt1' : i32ToI64 rawLen < (1 : I64) := hlt1_iff.mpr hlt1
                simp only [hlt1', ite_true, hlt1]
              · have hnlt1' : ¬ (i32ToI64 rawLen < (1 : I64)) := fun h => hlt1 (hlt1_iff.mp h)
                simp only [hnlt1', ite_false, hlt1]
                have hadd4 : (i32ToI64 rawLen + (4 : I64)).toInt = rawLen.toInt + 4 := by
                  rw [i64_add_toInt]
                  · rw [i32ToI64_toInt, i64_toInt_4]
                  · rw [i32ToI64_toInt, i64_toInt_4]; unfold i64MinInt; omega
                  · rw [i32ToI64_toInt, i64_toInt_4]; unfold i64MaxInt; omega
                have hfin := bson_elem_finish doc hsz kind name valStart hvs
                  (i32ToI64 rawLen + (4 : I64)) (rawLen.toInt + 4) hadd4 (fun _ => by omega)
                simpa only [hsjs, ite_true] using hfin
            · simp only [hsjs, Bool.false_eq_true, ite_false]
              by_cases hbin : (kind == Kind.Binary) = true
              · simp only [hbin, ite_true]
                have hlt0_iff : (i32ToI64 rawLen < (0 : I64)) ↔ rawLen.toInt < 0 := by
                  rw [i64_lt_iff, i32ToI64_toInt, i64_toInt_0]
                by_cases hlt0 : rawLen.toInt < 0
                · have hlt0' : i32ToI64 rawLen < (0 : I64) := hlt0_iff.mpr hlt0
                  simp only [hlt0', ite_true, hlt0]
                · have hnlt0' : ¬ (i32ToI64 rawLen < (0 : I64)) := fun h => hlt0 (hlt0_iff.mp h)
                  simp only [hnlt0', ite_false, hlt0]
                  have hadd5 : (i32ToI64 rawLen + (5 : I64)).toInt = rawLen.toInt + 5 := by
                    rw [i64_add_toInt]
                    · rw [i32ToI64_toInt, i64_toInt_5]
                    · rw [i32ToI64_toInt, i64_toInt_5]; unfold i64MinInt; omega
                    · rw [i32ToI64_toInt, i64_toInt_5]; unfold i64MaxInt; omega
                  have hfin := bson_elem_finish doc hsz kind name valStart hvs
                    (i32ToI64 rawLen + (5 : I64)) (rawLen.toInt + 5) hadd5 (fun _ => by omega)
                  simpa only [hsjs, Bool.false_eq_true, ite_false] using hfin
              · simp only [hbin, Bool.false_eq_true, ite_false]
                have hlt5_iff : (i32ToI64 rawLen < (5 : I64)) ↔ rawLen.toInt < 5 := by
                  rw [i64_lt_iff, i32ToI64_toInt, i64_toInt_5]
                by_cases hlt5 : rawLen.toInt < 5
                · have hlt5' : i32ToI64 rawLen < (5 : I64) := hlt5_iff.mpr hlt5
                  simp only [hlt5', ite_true, hlt5]
                · have hnlt5' : ¬ (i32ToI64 rawLen < (5 : I64)) := fun h => hlt5 (hlt5_iff.mp h)
                  simp only [hnlt5', ite_false, hlt5]
                  have hfin := bson_elem_finish doc hsz kind name valStart hvs
                    (i32ToI64 rawLen) rawLen.toInt (i32ToI64_toInt rawLen) (fun _ => by omega)
                  simpa only [hsjs, Bool.false_eq_true, ite_false] using hfin
          simp only [hlen, result_bind_ok, hnlt4, ite_false, hsubTail, h4, dite_true, result_pure_eq]
          exact hstep _ hread
        · have hlt4 : Int64.ofInt doc.size - Int64.ofInt valStart < (4 : I64) := hlt4_iff.mpr h4
          simp only [hlen, result_bind_ok, hlt4, ite_true, h4, dite_false, result_pure_eq]
      · simp only [h2, Bool.false_eq_true, ite_false]
        by_cases h3 : (kind.raw == (7 : U8)) = true
        · simp only [h3, ite_true, hlen, result_bind_ok, result_pure_eq]
          exact bson_elem_finish doc hsz kind name valStart hvs (12 : I64) 12 (by decide) (fun _ => by omega)
        · simp only [h3, Bool.false_eq_true, ite_false]
          by_cases h4 : (kind.raw == (8 : U8)) = true
          · simp only [h4, ite_true, hlen, result_bind_ok, result_pure_eq]
            exact bson_elem_finish doc hsz kind name valStart hvs (1 : I64) 1 (by decide) (fun _ => by omega)
          · simp only [h4, Bool.false_eq_true, ite_false]
            by_cases h5 : (kind.raw == (16 : U8)) = true
            · simp only [h5, ite_true, hlen, result_bind_ok, result_pure_eq]
              exact bson_elem_finish doc hsz kind name valStart hvs (4 : I64) 4 (by decide) (fun _ => by omega)
            · simp only [h5, Bool.false_eq_true, ite_false]
              by_cases h6 : (kind.raw == (19 : U8)) = true
              · simp only [h6, ite_true, hlen, result_bind_ok, result_pure_eq]
                exact bson_elem_finish doc hsz kind name valStart hvs (16 : I64) 16 (by decide) (fun _ => by omega)
              · simp only [h6, Bool.false_eq_true, ite_false]
                by_cases h7 : isZeroLenKind kind = true
                · have hns0 : isStringLikeKind kind = true → 1 ≤ (0 : Int) := by
                    intro hs; exfalso
                    unfold isZeroLenKind at h7; simp only [Bool.or_eq_true, beq_iff_eq] at h7
                    exact hnotStr_of_raw (by rcases h7 with ((h | h) | h) | h <;> rw [h] <;> decide) hs
                  simp only [h7, ite_true, hlen, result_bind_ok, result_pure_eq]
                  exact bson_elem_finish doc hsz kind name valStart hvs (0 : I64) 0 (by decide) hns0
                · simp only [h7, Bool.false_eq_true, ite_false, result_pure_eq]

/-- Universal full functional equivalence for `bson_elem`: for EVERY document (`doc.size ≤ i64MaxInt`),
    EVERY position `pos : I64` (overflow-free, including `i64Max` and `i64Max - 1`!), and `fuel ≥ doc.size`,
    `bson_elem` is completely UB-free and matches `bsonElemSpec` identically across all 256 tag bytes. -/
theorem bson_elem_exact (doc : OdinSlice U8) (pos : I64) (fuel : Nat)
    (hsz : (doc.size : Int) ≤ i64MaxInt)
    (hfuel : doc.size ≤ fuel) :
    bson_elem fuel doc pos = .ok (bsonElemSpec doc pos) := by
  have hlen : sliceLen doc = .ok (Int64.ofInt doc.size) := sliceLen_ok doc hsz
  have hsz_toInt : (Int64.ofInt doc.size).toInt = (doc.size : Int) :=
    i64_toInt_ofInt doc.size (by unfold i64MinInt; omega) hsz
  have h0_toInt : (0 : I64).toInt = 0 := by decide
  have h2_toInt : (2 : I64).toInt = 2 := by decide
  unfold bson_elem bsonElemSpec
  by_cases hneg : pos.toInt < 0
  · have hlt0 : pos < (0 : I64) := (i64_lt_iff pos 0).mpr (by rw [h0_toInt]; exact hneg)
    simp [hlt0, hneg]
  · have hnlt0 : ¬ (pos < (0 : I64)) := fun h => hneg (by rw [i64_lt_iff, h0_toInt] at h; exact h)
    have hsub2_toInt : (Int64.ofInt doc.size - (2 : I64)).toInt = (doc.size : Int) - 2 := by
      rw [i64_sub_toInt]
      · rw [hsz_toInt, h2_toInt]
      · rw [hsz_toInt, h2_toInt]; unfold i64MinInt; omega
      · rw [hsz_toInt, h2_toInt]; omega
    have hgt_iff : (pos > Int64.ofInt doc.size - (2 : I64)) ↔ pos.toInt > (doc.size : Int) - 2 := by
      change (Int64.ofInt doc.size - (2 : I64) < pos) ↔ _
      rw [i64_lt_iff, hsub2_toInt]
    by_cases hgt : pos.toInt > (doc.size : Int) - 2
    · have hgt' : pos > Int64.ofInt doc.size - (2 : I64) := hgt_iff.mpr hgt
      simp [hnlt0, hlen, hgt', hneg, hgt]
    · have hngt' : ¬ (pos > Int64.ofInt doc.size - (2 : I64)) := fun h => hgt (hgt_iff.mp h)
      let p := pos.toInt.toNat
      have hp_eq : (p : Int) = pos.toInt := by omega
      have hp_lt : p < doc.size := by omega
      have hget : sliceGet doc pos = .ok (doc[p]'hp_lt) := sliceGet_ok doc pos (by omega) hp_lt
      have hstart_eq : pos + (1 : I64) = Int64.ofInt (p + 1 : Nat) := by
        apply i64_eq_of_toInt
        have h1 : (1 : I64).toInt = 1 := by decide
        rw [i64_add_toInt, h1, i64_toInt_ofInt (p + 1 : Nat) (by unfold i64MinInt; omega) (by omega)]
        · omega
        · rw [h1]; unfold i64MinInt; omega
        · rw [h1]; omega
      have hloop := findNul_whileLoop doc hsz
        { kind := { raw := doc[p]'hp_lt }, name := #[], value := #[] }
        (0 : I64) false (Int64.ofInt (p + 1 : Nat)) (p + 1) fuel (by omega) (by omega)
      simp only [hlen, result_bind_ok, result_pure_eq] at hloop
      let nulIdx := findNul doc (p + 1)
      have hnul_ge : p + 1 ≤ nulIdx := findNul_ge doc (p + 1)
      have hnul_le : nulIdx ≤ doc.size := findNul_le doc (p + 1) (by omega)
      have hnul_toInt : (Int64.ofInt nulIdx).toInt = (nulIdx : Int) :=
        i64_toInt_ofInt nulIdx (by unfold i64MinInt; omega) (by omega)
      have hge_iff : (Int64.ofInt nulIdx ≥ Int64.ofInt doc.size) ↔ nulIdx ≥ doc.size := by
        change (Int64.ofInt doc.size ≤ Int64.ofInt nulIdx) ↔ _
        rw [i64_le_iff, hsz_toInt, hnul_toInt]; omega
      simp only [p] at hp_lt
      simp only [hnlt0, hlen, result_bind_ok, hngt', decide_false, Bool.false_eq_true, ite_false,
        hget, hstart_eq, result_pure_eq, hloop, hneg, hgt, Bool.or_self, hp_lt, dite_true]
      dsimp only [p]
      by_cases hge : nulIdx ≥ doc.size
      · have hge' : Int64.ofInt nulIdx ≥ Int64.ofInt doc.size := hge_iff.mpr hge
        simp only [nulIdx, p] at hge hge'
        simp only [hge', ite_true, hge]
      · have hnge' : ¬ (Int64.ofInt nulIdx ≥ Int64.ofInt doc.size) := fun h => hge (hge_iff.mp h)
        have hsubName : sliceSub doc (Int64.ofInt (p + 1 : Nat)) (Int64.ofInt nulIdx) =
            .ok (doc.extract (p + 1) nulIdx) := by
          have hs_toInt : (Int64.ofInt (p + 1 : Nat)).toInt = (p + 1 : Int) :=
            i64_toInt_ofInt (p + 1 : Nat) (by unfold i64MinInt; omega) (by omega)
          have hs := sliceSub_ok doc (Int64.ofInt (p + 1 : Nat)) (Int64.ofInt nulIdx)
            (by rw [hs_toInt]; omega)
            (by rw [hs_toInt, hnul_toInt]; omega)
            (by rw [hnul_toInt]; omega)
          have hn1 : (Int64.ofInt (p + 1 : Nat)).toInt.toNat = p + 1 := by rw [hs_toInt]; omega
          have hn2 : (Int64.ofInt nulIdx).toInt.toNat = nulIdx := by rw [hnul_toInt]; omega
          rwa [hn1, hn2] at hs
        have hvs_eq : Int64.ofInt nulIdx + (1 : I64) = Int64.ofInt (nulIdx + 1 : Nat) := by
          apply i64_eq_of_toInt
          rw [i64_add_toInt, hnul_toInt, i64_toInt_1,
            i64_toInt_ofInt (nulIdx + 1 : Nat) (by unfold i64MinInt; omega) (by omega)]
          · omega
          · rw [hnul_toInt, i64_toInt_1]; unfold i64MinInt; omega
          · rw [hnul_toInt, i64_toInt_1]; omega
        have htail := bson_elem_switch_tail doc fuel hsz hfuel { raw := doc[p]'hp_lt }
          (doc.extract (p + 1) nulIdx) (nulIdx + 1) (by omega) (by omega)
          (0 : I64) false (Int64.ofInt (p + 1 : Nat))
        simp only [hlen, result_bind_ok, result_pure_eq] at htail
        simp only [nulIdx, p] at hge hnge' hsubName hvs_eq htail
        simp only [hnge', ite_false, hge, hsubName, result_bind_ok, hvs_eq]
        exact htail

private theorem bsonElemSpec_ok_props (doc : OdinSlice U8) (pos : I64)
    (hsz : (doc.size : Int) ≤ i64MaxInt)
    (e : Elem) (next : I64)
    (hok : bsonElemSpec doc pos = (e, next, true)) :
    0 ≤ pos.toInt ∧
    pos.toInt + 2 ≤ next.toInt ∧
    next.toInt ≤ (doc.size : Int) ∧
    noNulBytes e.name ∧
    pos.toInt + 1 + (e.name.size : Int) + 1 + (e.value.size : Int) = next.toInt ∧
    isSupportedBsonKind e.kind = true ∧
    (∀ kLen, fixedKindPayloadLen e.kind = some kLen → e.value.size = kLen) ∧
    (isLenPrefixedKind e.kind = true → 5 ≤ e.value.size) ∧
    (isStringLikeKind e.kind = true → e.value[e.value.size - 1]? = some (0 : U8)) := by
  unfold bsonElemSpec at hok
  split at hok
  · simp at hok
  · rename_i hnotbad
    have hpos0 : 0 ≤ pos.toInt := by simp at hnotbad; omega
    have hpos2 : pos.toInt + 2 ≤ (doc.size : Int) := by simp at hnotbad; omega
    dsimp only at hok
    split at hok
    · rename_i hp
      split at hok
      · simp at hok
      · rename_i hnul_lt
        have hnul_ge : pos.toInt.toNat + 1 ≤ findNul doc (pos.toInt.toNat + 1) :=
          findNul_ge doc (pos.toInt.toNat + 1)
        have hnul_lt' : findNul doc (pos.toInt.toNat + 1) < doc.size := by omega
        split at hok
        · simp at hok
        · rename_i n hnOpt
          split at hok
          · simp at hok
          · rename_i hnbad
            have hn0 : 0 ≤ n := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnbad; omega
            have hnle : (findNul doc (pos.toInt.toNat + 1) + 1 : Int) + n ≤ (doc.size : Int) := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnbad; omega
            split at hok
            · simp at hok
            · rename_i hstrOk
              have heq := Prod.mk.inj hok
              have heq2 := Prod.mk.inj heq.2
              have he : e = { kind := { raw := doc[pos.toInt.toNat]'hp }
                             , name := doc.extract (pos.toInt.toNat + 1) (findNul doc (pos.toInt.toNat + 1))
                             , value := doc.extract (findNul doc (pos.toInt.toNat + 1) + 1)
                                 (findNul doc (pos.toInt.toNat + 1) + 1 + n.toNat) } := heq.1.symm
              have hnext : next = Int64.ofInt (findNul doc (pos.toInt.toNat + 1) + 1 + n.toNat : Nat) := heq2.1.symm
              have hnext_toInt : next.toInt = (findNul doc (pos.toInt.toNat + 1) + 1 + n.toNat : Int) := by
                rw [hnext]
                exact i64_toInt_ofInt _ (by unfold i64MinInt; omega) (by omega)
              have hname_sz : e.name.size = findNul doc (pos.toInt.toNat + 1) - (pos.toInt.toNat + 1) := by
                rw [he]; simp only [Array.size_extract]; omega
              have hval_sz : e.value.size = n.toNat := by
                rw [he]; simp only [Array.size_extract]; omega
              have hnn : noNulBytes e.name := by
                intro j hj
                subst he
                simp only [Array.getElem_extract]
                exact findNul_ne_zero doc (pos.toInt.toNat + 1) (pos.toInt.toNat + 1 + j)
                  (by omega) (by simp only [Array.size_extract] at hj; omega) (by simp only [Array.size_extract] at hj; omega)
              have hkind_props :
                  isSupportedBsonKind ({ raw := doc[pos.toInt.toNat]'hp } : Kind) = true ∧
                  (∀ kLen, fixedKindPayloadLen ({ raw := doc[pos.toInt.toNat]'hp } : Kind) = some kLen → n.toNat = kLen) ∧
                  (isLenPrefixedKind ({ raw := doc[pos.toInt.toNat]'hp } : Kind) = true → 5 ≤ n.toNat) := by
                revert hnOpt
                generalize doc[pos.toInt.toNat]'hp = b
                intro hnOpt
                unfold isSupportedBsonKind fixedKindPayloadLen
                by_cases hf8 : isFixed8Kind { raw := b } = true
                · have hnlp : isLenPrefixedKind { raw := b } = false := by
                    unfold isFixed8Kind at hf8; unfold isLenPrefixedKind
                    simp only [Bool.or_eq_true, beq_iff_eq] at hf8
                    rcases hf8 with ((h | h) | h) | h <;> rw [h] <;> decide
                  simp only [hf8, ite_true, Bool.true_or, Option.some.injEq, hnlp, Bool.false_eq_true] at hnOpt ⊢
                  exact ⟨trivial, fun kLen hk => by omega, fun hc => False.elim hc⟩
                · simp only [hf8, Bool.false_eq_true, ite_false, Bool.false_or] at hnOpt ⊢
                  by_cases hrx : (b == (11 : U8)) = true
                  · have hbrx : b = 11 := by simpa using hrx
                    subst hbrx
                    simp only [beq_self_eq_true, ite_true, Bool.true_or, Bool.or_true] at hnOpt ⊢
                    refine ⟨trivial, fun kLen hk => by simp [isZeroLenKind] at hk, fun hc => by simp [isLenPrefixedKind] at hc⟩
                  · simp only [hrx, Bool.false_eq_true, ite_false, Bool.or_false] at hnOpt ⊢
                    by_cases hlp : isLenPrefixedKind { raw := b } = true
                    · simp only [hlp, ite_true, Bool.true_or] at hnOpt ⊢
                      have hnot7 : (b == (7 : U8)) = false := by unfold isLenPrefixedKind at hlp; cases h : b == 7 <;> simp_all
                      have hnot8 : (b == (8 : U8)) = false := by unfold isLenPrefixedKind at hlp; cases h : b == 8 <;> simp_all
                      have hnot16 : (b == (16 : U8)) = false := by unfold isLenPrefixedKind at hlp; cases h : b == 16 <;> simp_all
                      have hnot19 : (b == (19 : U8)) = false := by unfold isLenPrefixedKind at hlp; cases h : b == 19 <;> simp_all
                      have hnotz : isZeroLenKind { raw := b } = false := by
                        unfold isLenPrefixedKind at hlp; unfold isZeroLenKind
                        simp only [Bool.or_eq_true, beq_iff_eq] at hlp
                        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
                        rcases hlp with ((((h | h) | h) | h) | h) | h <;> rw [h] <;> decide
                      refine ⟨trivial, ?_, ?_⟩
                      · simp [hnot7, hnot8, hnot16, hnot19, hnotz]
                      · intro _
                        split at hnOpt
                        · have hge5 := lenPrefixedPayloadLen_ge5 { raw := b } _ n hnOpt; omega
                        · simp at hnOpt
                    · simp only [hlp, Bool.false_eq_true, ite_false, Bool.false_or] at hnOpt ⊢
                      by_cases h7 : (b == (7 : U8)) = true
                      · simp only [h7, ite_true, Bool.true_or, Option.some.injEq] at hnOpt ⊢
                        exact ⟨trivial, fun kLen hk => by omega, fun hc => False.elim hc⟩
                      · simp only [h7, Bool.false_eq_true, ite_false, Bool.false_or] at hnOpt ⊢
                        by_cases h8 : (b == (8 : U8)) = true
                        · simp only [h8, ite_true, Bool.true_or, Option.some.injEq] at hnOpt ⊢
                          exact ⟨trivial, fun kLen hk => by omega, fun hc => False.elim hc⟩
                        · simp only [h8, Bool.false_eq_true, ite_false, Bool.false_or] at hnOpt ⊢
                          by_cases h16 : (b == (16 : U8)) = true
                          · simp only [h16, ite_true, Bool.true_or, Option.some.injEq] at hnOpt ⊢
                            exact ⟨trivial, fun kLen hk => by omega, fun hc => False.elim hc⟩
                          · simp only [h16, Bool.false_eq_true, ite_false, Bool.false_or] at hnOpt ⊢
                            by_cases h19 : (b == (19 : U8)) = true
                            · simp only [h19, ite_true, Bool.true_or, Option.some.injEq] at hnOpt ⊢
                              exact ⟨trivial, fun kLen hk => by omega, fun hc => False.elim hc⟩
                            · simp only [h19, Bool.false_eq_true, ite_false, Bool.false_or] at hnOpt ⊢
                              by_cases hz : isZeroLenKind { raw := b } = true
                              · simp only [hz, ite_true, Option.some.injEq] at hnOpt ⊢
                                exact ⟨trivial, fun kLen hk => by omega, fun hc => False.elim hc⟩
                              · simp only [hz, Bool.false_eq_true, ite_false, reduceCtorEq] at hnOpt
              have hstr_nul : isStringLikeKind e.kind = true → e.value[e.value.size - 1]? = some (0 : U8) := by
                intro hsl
                have hsl' : isStringLikeKind ({ raw := doc[pos.toInt.toNat]'hp } : Kind) = true := by rw [he] at hsl; exact hsl
                have hlp : isLenPrefixedKind ({ raw := doc[pos.toInt.toNat]'hp } : Kind) = true := by
                  unfold isStringLikeKind at hsl'; unfold isLenPrefixedKind
                  simp only [Bool.or_eq_true, beq_iff_eq] at hsl'
                  rcases hsl' with (h | h) | h <;> rw [h] <;> decide
                have h5 : 5 ≤ n.toNat := hkind_props.2.2 hlp
                have hdoc_nul : doc[findNul doc (pos.toInt.toNat + 1) + 1 + n.toNat - 1]? = some (0 : U8) := by
                  simp only [hsl', Bool.true_and, bne_iff_ne, ne_eq, Classical.not_not] at hstrOk
                  exact hstrOk
                rw [he]
                have hlt_ev : (doc.extract (findNul doc (pos.toInt.toNat + 1) + 1)
                    (findNul doc (pos.toInt.toNat + 1) + 1 + n.toNat)).size - 1 <
                    (doc.extract (findNul doc (pos.toInt.toNat + 1) + 1)
                    (findNul doc (pos.toInt.toNat + 1) + 1 + n.toNat)).size := by
                  simp only [Array.size_extract]; omega
                rw [Array.getElem?_eq_getElem hlt_ev, Array.getElem_extract]
                have hidx : findNul doc (pos.toInt.toNat + 1) + 1 +
                    ((doc.extract (findNul doc (pos.toInt.toNat + 1) + 1)
                      (findNul doc (pos.toInt.toNat + 1) + 1 + n.toNat)).size - 1) =
                    findNul doc (pos.toInt.toNat + 1) + 1 + n.toNat - 1 := by
                  simp only [Array.size_extract]; omega
                rw [Array.getElem?_eq_getElem (by omega)] at hdoc_nul
                simpa only [hidx] using hdoc_nul
              refine ⟨hpos0, ?_, ?_, hnn, ?_, ?_, ?_, ?_, hstr_nul⟩
              · omega
              · omega
              · omega
              · rw [he]; exact hkind_props.1
              · intro kLen hk; rw [he] at hk; rw [hval_sz]; exact hkind_props.2.1 kLen hk
              · intro hlp; rw [he] at hlp; rw [hval_sz]; exact hkind_props.2.2 hlp
    · simp at hok

/-- Strict cursor progression (`next ≥ pos + 2`), bounds safety, CString NUL-freedom,
    exact byte accounting, fixed-width payload sizes, `≥ 5`-byte minimum length on all
    length-prefixed BSON elements, and mandatory trailing `0x00` NUL on String/JS/Symbol. -/
theorem bson_elem_progress_and_bounds (doc : OdinSlice U8) (pos : I64) (fuel : Nat)
    (e : Elem) (next : I64)
    (hsz : (doc.size : Int) ≤ i64MaxInt)
    (hfuel : doc.size ≤ fuel)
    (hok : bson_elem fuel doc pos = .ok (e, next, true)) :
    0 ≤ pos.toInt ∧
    pos.toInt + 2 ≤ next.toInt ∧
    next.toInt ≤ (doc.size : Int) ∧
    noNulBytes e.name ∧
    pos.toInt + 1 + (e.name.size : Int) + 1 + (e.value.size : Int) = next.toInt ∧
    isSupportedBsonKind e.kind = true ∧
    (∀ kLen, fixedKindPayloadLen e.kind = some kLen → e.value.size = kLen) ∧
    (isLenPrefixedKind e.kind = true → 5 ≤ e.value.size) ∧
    (isStringLikeKind e.kind = true → e.value[e.value.size - 1]? = some (0 : U8)) := by
  rw [bson_elem_exact doc pos fuel hsz hfuel, result_ok_inj] at hok
  exact bsonElemSpec_ok_props doc pos hsz e next hok

/-- `bson_elem` cleanly rejects negative positions, short/overflowing positions (`pos > doc.size - 2`),
    unterminated CString names (no NUL byte after `pos`), and all unsupported BSON tag bytes
    (such as `0x00`, `DB_Pointer 0x0c`, `JS_Scope 0x0f`). -/
theorem bson_elem_rejects_truncation_and_unknown_kind (doc : OdinSlice U8) (pos : I64) (fuel : Nat)
    (hsz : (doc.size : Int) ≤ i64MaxInt)
    (hfuel : doc.size ≤ fuel) :
    ((pos.toInt < 0 ∨ pos.toInt > (doc.size : Int) - 2) →
      bson_elem fuel doc pos = .ok ({}, (0 : I64), false)) ∧
    ((0 ≤ pos.toInt ∧ pos.toInt ≤ (doc.size : Int) - 2 ∧
      (∀ j (hj : j < doc.size), pos.toInt.toNat + 1 ≤ j → doc[j]'hj ≠ (0 : U8))) →
      bson_elem fuel doc pos = .ok ({}, (0 : I64), false)) ∧
    (∀ hp : pos.toInt.toNat < doc.size,
      isSupportedBsonKind { raw := doc[pos.toInt.toNat]'hp } = false →
      bson_elem fuel doc pos = .ok ({}, (0 : I64), false)) := by
  rw [bson_elem_exact doc pos fuel hsz hfuel]
  refine ⟨?_, ?_, ?_⟩
  · intro hbad
    unfold bsonElemSpec
    have hcond : (pos.toInt < 0 || pos.toInt > (doc.size : Int) - 2) = true := by
      rcases hbad with h | h <;> simp [h]
    simp [hcond]
  · intro ⟨h0, h2, hnonul⟩
    unfold bsonElemSpec
    have hcond : (pos.toInt < 0 || pos.toInt > (doc.size : Int) - 2) = false := by
      simp; omega
    have hp : pos.toInt.toNat < doc.size := by omega
    have hnul_eq : findNul doc (pos.toInt.toNat + 1) ≥ doc.size := by
      by_cases hlt : findNul doc (pos.toInt.toNat + 1) < doc.size
      · exfalso
        have hz := findNul_zero doc (pos.toInt.toNat + 1) hlt
        have hge := findNul_ge doc (pos.toInt.toNat + 1)
        exact hnonul _ hlt hge hz
      · omega
    simp only [hcond, Bool.false_eq_true, ite_false, hp, dite_true, hnul_eq, ite_true]
  · intro hp hunsup
    unfold bsonElemSpec
    by_cases hbad : (pos.toInt < 0 || pos.toInt > (doc.size : Int) - 2) = true
    · simp only [hbad, ite_true]
    · simp only [hbad, Bool.false_eq_true, ite_false, hp, dite_true]
      by_cases hnul : findNul doc (pos.toInt.toNat + 1) ≥ doc.size
      · simp only [hnul, ite_true]
      · simp only [hnul, ite_false]
        unfold isSupportedBsonKind at hunsup
        simp only [Bool.or_eq_false_iff] at hunsup
        rcases hunsup with ⟨⟨⟨⟨⟨⟨⟨hf8, hlp⟩, h11⟩, h7⟩, h8⟩, h16⟩, h19⟩, hz⟩
        simp only [hf8, h11, hlp, h7, h8, h16, h19, hz, Bool.false_eq_true, ite_false]

private theorem bsonElemSpec_encode_roundtrip (f : BsonField) (pre rest : Array U8)
    (hwf : wfBsonField f)
    (hsz : ((pre ++ encodeBsonField f ++ rest).size : Int) ≤ i64MaxInt) :
    bsonElemSpec (pre ++ encodeBsonField f ++ rest) (Int64.ofInt pre.size) =
      ({ kind := f.kind, name := f.name, value := f.payload },
       Int64.ofInt (pre.size + (encodeBsonField f).size),
       true) := by
  rcases hwf with ⟨hsup, hnn, hpay⟩
  let doc := pre ++ encodeBsonField f ++ rest
  have hdoc_eq : doc = pre ++ #[f.kind.raw] ++ f.name ++ #[(0 : U8)] ++ (f.payload ++ rest) := by
    simp only [doc, encodeBsonField, Array.append_assoc]
  have hszMax : (doc.size : Int) ≤ i64MaxInt := hsz
  have hpre_toInt : (Int64.ofInt pre.size).toInt = (pre.size : Int) :=
    i64_toInt_ofInt pre.size (by unfold i64MinInt; omega)
      (by have : pre.size ≤ doc.size := by simp only [doc, Array.size_append]; omega
          omega)
  have hpre_nat : (Int64.ofInt pre.size).toInt.toNat = pre.size := by rw [hpre_toInt]; omega
  have henc_sz : (encodeBsonField f).size = 1 + f.name.size + 1 + f.payload.size := by
    unfold encodeBsonField; simp; omega
  have hdoc_sz : doc.size = pre.size + 1 + f.name.size + 1 + f.payload.size + rest.size := by
    simp [doc, henc_sz]; omega
  have hpre_lt : pre.size < doc.size := by omega
  have htag : doc[pre.size]'hpre_lt = f.kind.raw := by
    conv => lhs; simp only [hdoc_eq]
    rw [Array.getElem_append_left (by simp; omega)]
    rw [Array.getElem_append_left (by simp; omega)]
    rw [Array.getElem_append_left (by simp)]
    rw [Array.getElem_append_right (by omega)]
    simp
  have hnul : findNul doc (pre.size + 1) = pre.size + 1 + f.name.size := by
    have h1 : doc = (pre ++ #[f.kind.raw]) ++ f.name ++ #[(0 : U8)] ++ (f.payload ++ rest) := hdoc_eq
    have hszp : (pre ++ #[f.kind.raw]).size = pre.size + 1 := by simp
    rw [h1, ← hszp]
    exact findNul_append_nul (pre ++ #[f.kind.raw]) f.name (f.payload ++ rest) hnn
  have hname_ext : doc.extract (pre.size + 1) (pre.size + 1 + f.name.size) = f.name := by
    apply Array.ext
    · simp only [Array.size_extract]; omega
    · intro j hj1 hj2
      simp only [Array.getElem_extract]
      conv => lhs; simp only [hdoc_eq]
      rw [Array.getElem_append_left (by simp; omega)]
      rw [Array.getElem_append_left (by simp; omega)]
      rw [Array.getElem_append_right (by simp)]
      simp
  have hval_ext : doc.extract (pre.size + 1 + f.name.size + 1)
      (pre.size + 1 + f.name.size + 1 + f.payload.size) = f.payload := by
    apply Array.ext
    · simp only [Array.size_extract]; omega
    · intro j hj1 hj2
      simp only [Array.getElem_extract]
      conv => lhs; simp only [hdoc_eq]
      rw [Array.getElem_append_right (by simp; omega)]
      have hsub : pre.size + 1 + f.name.size + 1 + j - (pre ++ #[f.kind.raw] ++ f.name ++ #[(0 : U8)]).size = j := by
        simp; omega
      simp only [hsub]
      exact Array.getElem_append_left hj2
  -- Compute payload length branch
  let vs := pre.size + 1 + f.name.size + 1
  have hkind_eq : ({ raw := f.kind.raw } : Kind) = f.kind := by cases f.kind; rfl
  have hget_pay : ∀ j (hj : j < f.payload.size),
      doc[vs + j]'(by omega) = f.payload[j]'hj := by
    intro j hj
    conv => lhs; simp only [hdoc_eq]
    rw [Array.getElem_append_right (by simp [vs]; omega)]
    have hsub : vs + j - (pre ++ #[f.kind.raw] ++ f.name ++ #[(0 : U8)]).size = j := by
      simp [vs]; omega
    simp only [hsub]
    exact Array.getElem_append_left hj
  have hstr_nul_ok : isStringLikeKind f.kind = true → doc[vs + f.payload.size - 1]? = some (0 : U8) := by
    intro hsl
    have hstr_raw : (f.kind.raw == (2 : U8) || f.kind.raw == (13 : U8) || f.kind.raw == (14 : U8)) = true := by
      rcases f with ⟨⟨rb⟩, _, _⟩
      unfold isStringLikeKind at hsl
      simp [Kind.String, Kind.JS, Kind.Symbol] at hsl ⊢
      exact hsl
    have hwf_str : ∃ (s : OdinString), (s.size + 1 : Int) ≤ 2147483647 ∧
        f.payload = encodeI32LE (Int32.ofInt (s.size + 1)) ++ s ++ #[(0 : U8)] := by
      unfold wfBsonPayload at hpay
      rcases f with ⟨⟨rb⟩, _, _⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at hstr_raw
      rcases hstr_raw with (rfl | rfl) | rfl <;>
        simpa [isFixed8Kind, isZeroLenKind] using hpay
    rcases hwf_str with ⟨s, _, hpeq⟩
    have hpsz : f.payload.size = 4 + s.size + 1 := by rw [hpeq]; simp [encodeI32LE_size]; omega
    have hlt_doc : vs + f.payload.size - 1 < doc.size := by omega
    rw [Array.getElem?_eq_getElem hlt_doc]
    congr 1
    have hget_last : doc[vs + f.payload.size - 1]'hlt_doc = doc[vs + (f.payload.size - 1)]'(by omega) := by
      congr 1; omega
    rw [hget_last, hget_pay (f.payload.size - 1) (by omega)]
    have hlast : f.payload[f.payload.size - 1]'(by omega) = (0 : U8) := by
      have heq_get : ∀ (a b : Array U8) (hab : a = b) (ha : a.size - 1 < a.size),
          a[a.size - 1]'ha = b[b.size - 1]'(by rw [← hab]; exact ha) := by
        intro a b hab ha; subst hab; rfl
      rw [heq_get f.payload (encodeI32LE (Int32.ofInt (s.size + 1)) ++ s ++ #[(0 : U8)]) hpeq (by omega)]
      rw [Array.getElem_append_right (by simp [encodeI32LE_size])]
      simp [encodeI32LE_size]
    exact hlast
  have hnOpt_eq :
      (if isFixed8Kind f.kind then some (8 : Int)
       else if f.kind.raw == (11 : U8) then
         let j1 := findNul doc vs
         if j1 >= doc.size then none
         else
           let j2 := findNul doc (j1 + 1)
           if j2 >= doc.size then none
           else some (((j2 + 1) - vs : Nat) : Int)
       else if isLenPrefixedKind f.kind then
         if h4 : vs + 4 ≤ doc.size then
           let rawLen := decodeI32LE
             (doc[vs]'(by omega))
             (doc[vs + 1]'(by omega))
             (doc[vs + 2]'(by omega))
             (doc[vs + 3]'(by omega))
           lenPrefixedPayloadLen f.kind rawLen.toInt
         else none
       else if f.kind.raw == (7 : U8) then some 12
       else if f.kind.raw == (8 : U8) then some 1
       else if f.kind.raw == (16 : U8) then some 4
       else if f.kind.raw == (19 : U8) then some 16
       else if isZeroLenKind f.kind then some 0
       else none) = some (f.payload.size : Int) := by
    unfold wfBsonPayload at hpay
    by_cases hf8 : isFixed8Kind f.kind = true
    · simp [hf8] at hpay ⊢; omega
    · simp only [hf8, Bool.false_eq_true, ite_false] at hpay ⊢
      by_cases hrx : (f.kind.raw == (11 : U8)) = true
      · have hbrx : f.kind.raw = 11 := by simpa using hrx
        have hpay_rx : ∃ (pat opts : Array U8), noNulBytes pat ∧ noNulBytes opts ∧
            f.payload = pat ++ #[(0 : U8)] ++ opts ++ #[(0 : U8)] := by
          rcases f with ⟨⟨rb⟩, _, _⟩
          dsimp only at hbrx hpay
          subst hbrx
          simpa [isFixed8Kind, isZeroLenKind] using hpay
        rcases hpay_rx with ⟨pat, opts, hpat, hopts, hpeq⟩
        have hpsz : f.payload.size = pat.size + 1 + opts.size + 1 := by rw [hpeq]; simp; omega
        have hdoc_rx1 : doc = (pre ++ #[f.kind.raw] ++ f.name ++ #[(0 : U8)]) ++ pat ++ #[(0 : U8)] ++ (opts ++ #[(0 : U8)] ++ rest) := by
          rw [hdoc_eq, hpeq]; simp only [Array.append_assoc]
        have hsz_pre1 : (pre ++ #[f.kind.raw] ++ f.name ++ #[(0 : U8)]).size = vs := by simp [vs]; omega
        have hj1 : findNul doc vs = vs + pat.size := by
          rw [hdoc_rx1, ← hsz_pre1]
          exact findNul_append_nul (pre ++ #[f.kind.raw] ++ f.name ++ #[(0 : U8)]) pat (opts ++ #[(0 : U8)] ++ rest) hpat
        have hdoc_rx2 : doc = (pre ++ #[f.kind.raw] ++ f.name ++ #[(0 : U8)] ++ pat ++ #[(0 : U8)]) ++ opts ++ #[(0 : U8)] ++ rest := by
          rw [hdoc_eq, hpeq]; simp only [Array.append_assoc]
        have hsz_pre2 : (pre ++ #[f.kind.raw] ++ f.name ++ #[(0 : U8)] ++ pat ++ #[(0 : U8)]).size = vs + pat.size + 1 := by
          simp [vs]; omega
        have hj2 : findNul doc (vs + pat.size + 1) = vs + pat.size + 1 + opts.size := by
          rw [hdoc_rx2, ← hsz_pre2]
          exact findNul_append_nul (pre ++ #[f.kind.raw] ++ f.name ++ #[(0 : U8)] ++ pat ++ #[(0 : U8)]) opts rest hopts
        have hj1_lt : ¬ (vs + pat.size ≥ doc.size) := by omega
        have hj2_lt : ¬ (vs + pat.size + 1 + opts.size ≥ doc.size) := by omega
        simp only [hrx, ite_true, hj1, hj1_lt, ite_false, hj2, hj2_lt]
        congr 1; omega
      · simp only [hrx, Bool.false_eq_true, ite_false]
        by_cases h7 : (f.kind.raw == (7 : U8)) = true
        · have hnlp : isLenPrefixedKind f.kind = false := by
            have : f.kind.raw = 7 := by simpa using h7
            unfold isLenPrefixedKind; rw [this]; decide
          simp [h7, hnlp] at hpay ⊢; omega
        · simp only [h7, Bool.false_eq_true, ite_false] at hpay ⊢
          by_cases h8 : (f.kind.raw == (8 : U8)) = true
          · have hnlp : isLenPrefixedKind f.kind = false := by
              have : f.kind.raw = 8 := by simpa using h8
              unfold isLenPrefixedKind; rw [this]; decide
            simp [h8, hnlp] at hpay ⊢; omega
          · simp only [h8, Bool.false_eq_true, ite_false] at hpay ⊢
            by_cases h16 : (f.kind.raw == (16 : U8)) = true
            · have hnlp : isLenPrefixedKind f.kind = false := by
                have : f.kind.raw = 16 := by simpa using h16
                unfold isLenPrefixedKind; rw [this]; decide
              simp [h16, hnlp] at hpay ⊢; omega
            · simp only [h16, Bool.false_eq_true, ite_false] at hpay ⊢
              by_cases h19 : (f.kind.raw == (19 : U8)) = true
              · have hnlp : isLenPrefixedKind f.kind = false := by
                  have : f.kind.raw = 19 := by simpa using h19
                  unfold isLenPrefixedKind; rw [this]; decide
                simp [h19, hnlp] at hpay ⊢; omega
              · simp only [h19, Bool.false_eq_true, ite_false] at hpay ⊢
                by_cases hz : isZeroLenKind f.kind = true
                · have hnlp : isLenPrefixedKind f.kind = false := by
                    unfold isZeroLenKind at hz; simp only [Bool.or_eq_true, beq_iff_eq] at hz
                    unfold isLenPrefixedKind; rcases hz with ((h | h) | h) | h <;> rw [h] <;> decide
                  simp only [hz, ite_true, hnlp, Bool.false_eq_true, ite_false] at hpay ⊢
                  rw [hpay]; rfl
                · simp only [hz, Bool.false_eq_true, ite_false] at hpay ⊢
                  by_cases hstr : (f.kind.raw == (2 : U8) || f.kind.raw == (13 : U8) || f.kind.raw == (14 : U8)) = true
                  · have hlp : isLenPrefixedKind f.kind = true := by
                      simp only [Bool.or_eq_true, beq_iff_eq] at hstr
                      unfold isLenPrefixedKind; rcases hstr with (h | h) | h <;> rw [h] <;> decide
                    have hlp_fn : ∀ x : Int, 1 ≤ x → lenPrefixedPayloadLen f.kind x = some (x + 4) := by
                      intro x hx; unfold lenPrefixedPayloadLen
                      simp only [Bool.or_eq_true, beq_iff_eq] at hstr
                      rcases f with ⟨⟨rb⟩, _, _⟩; dsimp only at hstr ⊢
                      have hbr : (({ raw := rb } == Kind.String || { raw := rb } == Kind.JS) || { raw := rb } == Kind.Symbol) = true := by
                        rcases hstr with (rfl | rfl) | rfl <;> rfl
                      have hnlt : ¬ (x < 1) := by omega
                      simp only [hbr, ite_true, hnlt, ite_false]
                    simp only [hstr, ite_true] at hpay
                    rcases hpay with ⟨s, hslim, hpeq⟩
                    have hpsz : f.payload.size = 4 + s.size + 1 := by rw [hpeq]; simp [encodeI32LE_size]; omega
                    have h4 : vs + 4 ≤ doc.size := by omega
                    simp only [hlp, ite_true, h4, dite_true]
                    have hg0 := hget_pay 0 (by omega); have hg1 := hget_pay 1 (by omega)
                    have hg2 := hget_pay 2 (by omega); have hg3 := hget_pay 3 (by omega)
                    have he0 : f.payload[0]'(by omega) = (encodeI32LE (Int32.ofInt (s.size + 1)))[0]'(by rw [encodeI32LE_size]; omega) := by
                      simp only [hpeq]; rw [Array.getElem_append_left (by simp [encodeI32LE_size]; omega)]; exact Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
                    have he1 : f.payload[1]'(by omega) = (encodeI32LE (Int32.ofInt (s.size + 1)))[1]'(by rw [encodeI32LE_size]; omega) := by
                      simp only [hpeq]; rw [Array.getElem_append_left (by simp [encodeI32LE_size]; omega)]; exact Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
                    have he2 : f.payload[2]'(by omega) = (encodeI32LE (Int32.ofInt (s.size + 1)))[2]'(by rw [encodeI32LE_size]; omega) := by
                      simp only [hpeq]; rw [Array.getElem_append_left (by simp [encodeI32LE_size]; omega)]; exact Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
                    have he3 : f.payload[3]'(by omega) = (encodeI32LE (Int32.ofInt (s.size + 1)))[3]'(by rw [encodeI32LE_size]; omega) := by
                      simp only [hpeq]; rw [Array.getElem_append_left (by simp [encodeI32LE_size]; omega)]; exact Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
                    simp only [Nat.add_zero] at hg0
                    rw [hg0, hg1, hg2, hg3, he0, he1, he2, he3, decodeI32LE_encodeI32LE]
                    have hi32 : (Int32.ofInt (s.size + 1)).toInt = (s.size + 1 : Int) := i32_toInt_ofInt (s.size + 1) (by omega) (by omega)
                    rw [hi32, hlp_fn _ (by omega)]; congr 1; omega
                  · simp only [hstr, Bool.false_eq_true, ite_false] at hpay
                    by_cases hbin : (f.kind.raw == (5 : U8)) = true
                    · have hlp : isLenPrefixedKind f.kind = true := by
                        have : f.kind.raw = 5 := by simpa using hbin
                        unfold isLenPrefixedKind; rw [this]; decide
                      have hlp_fn : ∀ x : Int, 0 ≤ x → lenPrefixedPayloadLen f.kind x = some (x + 5) := by
                        intro x hx; unfold lenPrefixedPayloadLen
                        rcases f with ⟨⟨rb⟩, _, _⟩
                        have : rb = 5 := by simpa using hbin
                        subst this
                        have hbr1 : (({ raw := (5 : U8) } == Kind.String || { raw := (5 : U8) } == Kind.JS) || { raw := (5 : U8) } == Kind.Symbol) = false := rfl
                        have hbr2 : ({ raw := (5 : U8) } == Kind.Binary) = true := rfl
                        have hnlt : ¬ (x < 0) := by omega
                        simp only [hbr1, Bool.false_eq_true, ite_false, hbr2, ite_true, hnlt]
                      simp only [hbin, ite_true] at hpay
                      rcases hpay with ⟨sub, data, hdlim, hpeq⟩
                      have hpsz : f.payload.size = 4 + 1 + data.size := by rw [hpeq]; simp [encodeI32LE_size]
                      have h4 : vs + 4 ≤ doc.size := by omega
                      simp only [hlp, ite_true, h4, dite_true]
                      have hg0 := hget_pay 0 (by omega); have hg1 := hget_pay 1 (by omega)
                      have hg2 := hget_pay 2 (by omega); have hg3 := hget_pay 3 (by omega)
                      have he0 : f.payload[0]'(by omega) = (encodeI32LE (Int32.ofInt data.size))[0]'(by rw [encodeI32LE_size]; omega) := by
                        simp only [hpeq]; rw [Array.getElem_append_left (by simp [encodeI32LE_size])]; exact Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
                      have he1 : f.payload[1]'(by omega) = (encodeI32LE (Int32.ofInt data.size))[1]'(by rw [encodeI32LE_size]; omega) := by
                        simp only [hpeq]; rw [Array.getElem_append_left (by simp [encodeI32LE_size])]; exact Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
                      have he2 : f.payload[2]'(by omega) = (encodeI32LE (Int32.ofInt data.size))[2]'(by rw [encodeI32LE_size]; omega) := by
                        simp only [hpeq]; rw [Array.getElem_append_left (by simp [encodeI32LE_size])]; exact Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
                      have he3 : f.payload[3]'(by omega) = (encodeI32LE (Int32.ofInt data.size))[3]'(by rw [encodeI32LE_size]; omega) := by
                        simp only [hpeq]; rw [Array.getElem_append_left (by simp [encodeI32LE_size])]; exact Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
                      simp only [Nat.add_zero] at hg0
                      rw [hg0, hg1, hg2, hg3, he0, he1, he2, he3, decodeI32LE_encodeI32LE]
                      have hi32 : (Int32.ofInt data.size).toInt = (data.size : Int) := i32_toInt_ofInt data.size (by omega) (by omega)
                      rw [hi32, hlp_fn _ (by omega)]; congr 1; omega
                    · simp only [hbin, Bool.false_eq_true, ite_false] at hpay
                      by_cases hda : (f.kind.raw == (3 : U8) || f.kind.raw == (4 : U8)) = true
                      · have hlp : isLenPrefixedKind f.kind = true := by
                          simp only [Bool.or_eq_true, beq_iff_eq] at hda
                          unfold isLenPrefixedKind; rcases hda with h | h <;> rw [h] <;> decide
                        have hlp_fn : ∀ x : Int, 5 ≤ x → lenPrefixedPayloadLen f.kind x = some x := by
                          intro x hx; unfold lenPrefixedPayloadLen
                          rcases f with ⟨⟨rb⟩, _, _⟩
                          have : rb = 3 ∨ rb = 4 := by simp only [Bool.or_eq_true, beq_iff_eq] at hda; exact hda
                          have hbr1 : (({ raw := rb } == Kind.String || { raw := rb } == Kind.JS) || { raw := rb } == Kind.Symbol) = false := by
                            rcases this with rfl | rfl <;> rfl
                          have hbr2 : ({ raw := rb } == Kind.Binary) = false := by
                            rcases this with rfl | rfl <;> rfl
                          have hnlt : ¬ (x < 5) := by omega
                          simp only [hbr1, hbr2, Bool.false_eq_true, ite_false, hnlt]
                        simp only [hda, ite_true] at hpay
                        rcases hpay with ⟨hp5, hplim, body, hpeq⟩
                        have h4 : vs + 4 ≤ doc.size := by omega
                        simp only [hlp, ite_true, h4, dite_true]
                        have hg0 := hget_pay 0 (by omega); have hg1 := hget_pay 1 (by omega)
                        have hg2 := hget_pay 2 (by omega); have hg3 := hget_pay 3 (by omega)
                        have hget_body : ∀ k (hk : k < 4),
                            f.payload[k]'(by omega) = (encodeI32LE (Int32.ofInt f.payload.size))[k]'(by rw [encodeI32LE_size]; omega) := by
                          intro k hk
                          have heq_get : ∀ (a b : Array U8) (hab : a = b) (ha : k < a.size),
                              a[k]'ha = b[k]'(by rw [← hab]; exact ha) := by intro a b hab ha; subst hab; rfl
                          rw [heq_get f.payload (encodeI32LE (Int32.ofInt f.payload.size) ++ body) hpeq (by omega)]
                          exact Array.getElem_append_left (by rw [encodeI32LE_size]; omega)
                        have he0 := hget_body 0 (by omega); have he1 := hget_body 1 (by omega)
                        have he2 := hget_body 2 (by omega); have he3 := hget_body 3 (by omega)
                        simp only [Nat.add_zero] at hg0
                        rw [hg0, hg1, hg2, hg3, he0, he1, he2, he3, decodeI32LE_encodeI32LE]
                        have hi32 : (Int32.ofInt f.payload.size).toInt = (f.payload.size : Int) := i32_toInt_ofInt f.payload.size (by omega) (by omega)
                        rw [hi32, hlp_fn _ (by omega)]
                      · simp [hda, hrx] at hpay
  change bsonElemSpec doc (Int64.ofInt pre.size) = _
  unfold bsonElemSpec
  have hcond : ((Int64.ofInt pre.size).toInt < 0 || (Int64.ofInt pre.size).toInt > (doc.size : Int) - 2) = false := by
    rw [hpre_toInt]; simp; omega
  have hnul_nlt : ¬ (pre.size + 1 + f.name.size ≥ doc.size) := by omega
  have hcheck : ((f.payload.size : Int) < 0 || (f.payload.size : Int) > (doc.size : Int) - (vs : Int)) = false := by
    simp [vs]; omega
  simp only [hcond, Bool.false_eq_true, ite_false, hpre_nat, hpre_lt, dite_true,
    htag, hnul, hnul_nlt, hname_ext]
  change (match (if isFixed8Kind f.kind then some (8 : Int)
       else if f.kind.raw == (11 : U8) then
         let j1 := findNul doc vs
         if j1 >= doc.size then none
         else
           let j2 := findNul doc (j1 + 1)
           if j2 >= doc.size then none
           else some (((j2 + 1) - vs : Nat) : Int)
       else if isLenPrefixedKind f.kind then
         if h4 : vs + 4 ≤ doc.size then
           let rawLen := decodeI32LE
             (doc[vs]'(by omega))
             (doc[vs + 1]'(by omega))
             (doc[vs + 2]'(by omega))
             (doc[vs + 3]'(by omega))
           lenPrefixedPayloadLen f.kind rawLen.toInt
         else none
       else if f.kind.raw == (7 : U8) then some 12
       else if f.kind.raw == (8 : U8) then some 1
       else if f.kind.raw == (16 : U8) then some 4
       else if f.kind.raw == (19 : U8) then some 16
       else if isZeroLenKind f.kind then some 0
       else none) with
    | none => (({} : Elem), (0 : I64), false)
    | some n =>
      if n < 0 || n > (doc.size : Int) - (vs : Int) then
        (({} : Elem), (0 : I64), false)
      else
        let valEnd := vs + n.toNat
        if isStringLikeKind f.kind && doc[valEnd - 1]? != some (0 : U8) then
          (({} : Elem), (0 : I64), false)
        else
          (({ kind := f.kind, name := f.name, value := doc.extract vs valEnd } : Elem), Int64.ofInt valEnd, true)) = _
  rw [hnOpt_eq]
  have hstr_guard : (isStringLikeKind f.kind && doc[vs + f.payload.size - 1]? != some (0 : U8)) = false := by
    cases hsl : isStringLikeKind f.kind
    · simp
    · simp [hstr_nul_ok hsl]
  simp only [hcheck, Bool.false_eq_true, ite_false, Int.toNat_natCast, hstr_guard]
  rw [hval_ext]
  have hend_eq' : vs + f.payload.size = pre.size + (encodeBsonField f).size := by
    simp [vs, henc_sz]; omega
  rw [hend_eq']
  rfl

/-- Full encode/decode round-trip for `bson_elem` across all 19 supported BSON wire types (including `Regex`). -/
theorem bson_elem_encode_roundtrip (f : BsonField) (pre rest : Array U8) (fuel : Nat)
    (hwf : wfBsonField f)
    (hsz : ((pre ++ encodeBsonField f ++ rest).size : Int) ≤ i64MaxInt)
    (hfuel : (pre ++ encodeBsonField f ++ rest).size ≤ fuel) :
    bson_elem fuel (pre ++ encodeBsonField f ++ rest) (Int64.ofInt pre.size) =
      .ok ({ kind := f.kind, name := f.name, value := f.payload },
           Int64.ofInt (pre.size + (encodeBsonField f).size),
           true) := by
  rw [bson_elem_exact _ _ fuel hsz hfuel]
  rw [bsonElemSpec_encode_roundtrip f pre rest hwf hsz]

/-! ### Group C: Document Scanner (`bson_find`) -/

private theorem bsonFindSpecAux_ge (body : OdinSlice U8) (name : OdinString)
    (pos rem : Nat) (hge : ¬ (pos < body.size)) :
    bsonFindSpecAux body name pos rem = ({}, false) := by
  cases rem with
  | zero => rfl
  | succ rem' =>
    unfold bsonFindSpecAux
    simp only [hge, ite_false]

private theorem bson_find_loop_exact (doc : OdinSlice U8) (name : OdinString)
    (d : Nat) (hd5 : 5 ≤ d) (hd_le : d ≤ doc.size)
    (hsz : (doc.size : Int) ≤ i64MaxInt)
    (innerFuel : Nat) (hinner : d - 1 ≤ innerFuel)
    (pos rem outerFuel : Nat)
    (hpos : pos ≤ d - 1)
    (hrem : (d - 1) - pos ≤ rem)
    (houter : (d - 1) - pos + 1 ≤ outerFuel) :
    ((do
      let mut doc_len : I64 := Int64.ofInt d
      let mut pos : I64 := Int64.ofInt pos
      match ← whileLoop outerFuel
        (fun (__cst_44 : (I64 × I64)) => do
          let (__cst_44_doc_len, __cst_44_pos) := __cst_44
          let doc_len : I64 := __cst_44_doc_len
          let pos : I64 := __cst_44_pos
          pure ((pos < (doc_len - (1 : I64))))
        )
        (fun (__bst_45 : (I64 × I64)) => do
          let (__bst_45_doc_len, __bst_45_pos) := __bst_45
          let mut doc_len : I64 := __bst_45_doc_len
          let mut pos : I64 := __bst_45_pos
          let __tup_46 := (← bson_elem innerFuel ((← sliceSub (doc) ((0 : I64)) ((doc_len - (1 : I64))))) (pos))
          let mut e : Elem := __tup_46.1
          let mut next : I64 := __tup_46.2.1
          let mut ok : OdinBool := __tup_46.2.2
          if (!(ok)) then do
            return LoopStep.ret ((({} : Elem), false))
          if ((e).name == name) then do
            return LoopStep.ret ((e, true))
          let __asgn_47 : I64 := next
          pos := __asgn_47
          return LoopStep.cont (doc_len, pos)
        ) (doc_len, pos) with
      | .ret __lret_48 => return __lret_48
      | .done __ldone_49 => do
        let (__ldone_49_doc_len, __ldone_49_pos) := __ldone_49
        doc_len := __ldone_49_doc_len
        pos := __ldone_49_pos
      return (({} : Elem), false)) : Result (Elem × OdinBool)) =
    .ok (bsonFindSpecAux (doc.extract 0 (d - 1)) name pos rem) := by
  let body := doc.extract 0 (d - 1)
  have hbody_sz : body.size = d - 1 := by simp [body, Array.size_extract]; omega
  have hbody_max : (body.size : Int) ≤ i64MaxInt := by omega
  have hd_toInt : (Int64.ofInt d).toInt = (d : Int) :=
    i64_toInt_ofInt d (by unfold i64MinInt; omega) (by omega)
  have hd1_toInt : (Int64.ofInt d - (1 : I64)).toInt = ((d - 1 : Nat) : Int) := by
    rw [i64_sub_toInt, hd_toInt, i64_toInt_1]
    · omega
    · rw [hd_toInt, i64_toInt_1]; unfold i64MinInt; omega
    · rw [hd_toInt, i64_toInt_1]; omega
  have hsub_body : sliceSub doc (0 : I64) (Int64.ofInt d - (1 : I64)) = .ok body := by
    have hs := sliceSub_ok doc (0 : I64) (Int64.ofInt d - (1 : I64))
      (by rw [i64_toInt_0]; omega) (by rw [i64_toInt_0, hd1_toInt]; omega) (by rw [hd1_toInt]; omega)
    have h0 : (0 : I64).toInt.toNat = 0 := by decide
    have h1 : (Int64.ofInt d - (1 : I64)).toInt.toNat = d - 1 := by rw [hd1_toInt]; omega
    rwa [h0, h1] at hs
  induction outerFuel generalizing pos rem with
  | zero => omega
  | succ fuel' ih =>
    have hpos_toInt : (Int64.ofInt pos).toInt = (pos : Int) :=
      i64_toInt_ofInt pos (by unfold i64MinInt; omega) (by omega)
    have hlt_iff : (Int64.ofInt pos < Int64.ofInt d - (1 : I64)) ↔ pos < body.size := by
      rw [i64_lt_iff, hpos_toInt, hd1_toInt, hbody_sz]; omega
    by_cases hlt : pos < body.size
    · obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      have hlt' : Int64.ofInt pos < Int64.ofInt d - (1 : I64) := hlt_iff.mpr hlt
      have helem := bson_elem_exact body (Int64.ofInt pos) innerFuel hbody_max (by omega)
      have hlt_b : pos < (doc.extract 0 (d - 1)).size := hlt
      conv => rhs; unfold bsonFindSpecAux
      dsimp only
      rw [whileLoop.eq_def]
      simp only [hlt', decide_true, result_pure_eq, result_bind_ok, Bool.not_true,
        Bool.false_eq_true, ite_false, hlt_b, ite_true, hsub_body, helem]
      have hres : ∃ e next ok, bsonElemSpec body (Int64.ofInt pos) = (e, next, ok) := by
        cases bsonElemSpec body (Int64.ofInt pos) with
        | mk a b => cases b with | mk c d => exact ⟨a, c, d, rfl⟩
      rcases hres with ⟨e, next, ok, hres⟩
      have hres' : bsonElemSpec (doc.extract 0 (d - 1)) (Int64.ofInt pos) = (e, next, ok) := hres
      rw [hres']
      cases ok with
      | false =>
        simp only [Bool.not_false, ite_true, result_bind_ok]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        by_cases hname : (e.name == name) = true
        · simp only [hname, ite_true, result_bind_ok]
        · simp only [hname, Bool.false_eq_true, ite_false, result_bind_ok]
          have hprops := bsonElemSpec_ok_props body (Int64.ofInt pos) hbody_max e next hres
          have hnext_ge : pos + 2 ≤ next.toInt.toNat := by rw [hpos_toInt] at hprops; omega
          have hnext_le : next.toInt.toNat ≤ d - 1 := by omega
          have hnext_eq : next = Int64.ofInt next.toInt.toNat := by
            apply i64_eq_of_toInt
            rw [i64_toInt_ofInt next.toInt.toNat (by unfold i64MinInt; omega) (by omega)]
            rw [hpos_toInt] at hprops; omega
          have hprog : pos < next.toInt.toNat := by omega
          simp only [hprog, ite_true]
          conv => lhs; rw [hnext_eq]
          exact ih next.toInt.toNat rem' hnext_le (by omega) (by omega)
    · have hnlt' : ¬ (Int64.ofInt pos < Int64.ofInt d - (1 : I64)) := fun h => hlt (hlt_iff.mp h)
      dsimp only
      rw [bsonFindSpecAux_ge body name pos rem hlt, whileLoop.eq_def]
      simp only [hnlt', decide_false, result_pure_eq, result_bind_ok, Bool.not_false, ite_true]

private theorem bson_find_header_step (doc : OdinSlice U8)
    (hsz : (doc.size : Int) ≤ i64MaxInt)
    (k : I64 → Result (Elem × OdinBool)) :
    (do
      if ((← sliceLen doc) < (5 : I64)) then do
        return (({} : Elem), false)
      let __init_42 : I64 := (i32ToI64 ((← read_i32 doc)))
      let doc_len : I64 := __init_42
      if (← (if (← (if (doc_len < (5 : I64)) then pure true else (do pure ((doc_len > (← sliceLen doc)))))) then pure true else (do pure (((← sliceGet doc ((doc_len - (1 : I64)))) != (0 : U8)))))) then do
        return (({} : Elem), false)
      k doc_len) =
    (if h5 : 5 ≤ doc.size then
       let docLen := (decodeI32LESlice doc (by omega)).toInt
       if docLen < 5 || docLen > (doc.size : Int) then
         .ok (({} : Elem), false)
       else
         let d := docLen.toNat
         if doc[d - 1]? != some (0 : U8) then
           .ok (({} : Elem), false)
         else
           k (Int64.ofInt d)
     else
       .ok (({} : Elem), false)) := by
  have hlen : sliceLen doc = .ok (Int64.ofInt doc.size) := sliceLen_ok doc hsz
  have hsz_toInt : (Int64.ofInt doc.size).toInt = (doc.size : Int) :=
    i64_toInt_ofInt doc.size (by unfold i64MinInt; omega) hsz
  have hlt5_iff : (Int64.ofInt doc.size < (5 : I64)) ↔ ¬ (5 ≤ doc.size) := by
    rw [i64_lt_iff, hsz_toInt, i64_toInt_5]; omega
  simp only [hlen, result_bind_ok]
  by_cases h5 : 5 ≤ doc.size
  · have hnlt5 : ¬ (Int64.ofInt doc.size < (5 : I64)) := fun hc => (hlt5_iff.mp hc) h5
    have hread := (read_i32_exact doc).1 (by omega)
    simp only [h5, dite_true, hnlt5, ite_false]
    suffices haux : ∀ (rawLen : I32),
        read_i32 doc = .ok rawLen →
        (read_i32 doc >>= fun __do_lift =>
          (if i32ToI64 __do_lift < (5 : I64) then pure true
           else pure (decide (i32ToI64 __do_lift > Int64.ofInt doc.size))) >>= fun __do_lift_1 =>
          (if __do_lift_1 = true then pure true
           else sliceGet doc (i32ToI64 __do_lift - (1 : I64)) >>= fun __do_lift_3 =>
             pure (__do_lift_3 != (0 : U8))) >>= fun __do_lift_2 =>
          if __do_lift_2 = true then pure (({} : Elem), false)
          else k (i32ToI64 __do_lift)) =
        (let docLen := rawLen.toInt
         if docLen < 5 || docLen > (doc.size : Int) then
           .ok (({} : Elem), false)
         else
           let d := docLen.toNat
           if doc[d - 1]? != some (0 : U8) then
             .ok (({} : Elem), false)
           else
             k (Int64.ofInt d)) by
      exact haux (decodeI32LESlice doc (by omega)) hread
    intro rawLen hread'
    have hdl_toInt : (i32ToI64 rawLen).toInt = rawLen.toInt := i32ToI64_toInt rawLen
    have hdl_lt5_iff : (i32ToI64 rawLen < (5 : I64)) ↔ rawLen.toInt < 5 := by
      rw [i64_lt_iff, hdl_toInt, i64_toInt_5]
    have hdl_gt_iff : (i32ToI64 rawLen > Int64.ofInt doc.size) ↔ rawLen.toInt > (doc.size : Int) := by
      change (Int64.ofInt doc.size < i32ToI64 rawLen) ↔ _
      rw [i64_lt_iff, hsz_toInt, hdl_toInt]
    simp only [hread', result_bind_ok]
    by_cases hlt5_dl : rawLen.toInt < 5
    · have h1 : i32ToI64 rawLen < (5 : I64) := hdl_lt5_iff.mpr hlt5_dl
      simp only [h1, ite_true, result_pure_eq, result_bind_ok, hlt5_dl, decide_true, Bool.true_or]
    · have hn1 : ¬ (i32ToI64 rawLen < (5 : I64)) := fun h => hlt5_dl (hdl_lt5_iff.mp h)
      by_cases hgt_dl : rawLen.toInt > (doc.size : Int)
      · have h2 : i32ToI64 rawLen > Int64.ofInt doc.size := hdl_gt_iff.mpr hgt_dl
        simp only [hn1, ite_false, result_bind_ok, h2, decide_true, result_pure_eq, ite_true,
          hlt5_dl, hgt_dl, Bool.or_true]
      · have hn2 : ¬ (i32ToI64 rawLen > Int64.ofInt doc.size) := fun h => hgt_dl (hdl_gt_iff.mp h)
        let d := rawLen.toInt.toNat
        have hd5 : 5 ≤ d := by omega
        have hd_le : d ≤ doc.size := by omega
        have hdl_eq : i32ToI64 rawLen = Int64.ofInt d := by
          apply i64_eq_of_toInt
          rw [hdl_toInt, i64_toInt_ofInt d (by unfold i64MinInt; omega) (by omega)]; omega
        have hd1_sub : (i32ToI64 rawLen - (1 : I64)).toInt = ((d - 1 : Nat) : Int) := by
          rw [i64_sub_toInt, hdl_toInt, i64_toInt_1]
          · omega
          · rw [hdl_toInt, i64_toInt_1]; unfold i64MinInt; omega
          · rw [hdl_toInt, i64_toInt_1]; omega
        have heoo_lt : d - 1 < doc.size := by omega
        have hget_eoo : sliceGet doc (i32ToI64 rawLen - (1 : I64)) = .ok (doc[d - 1]'heoo_lt) := by
          have hg := sliceGet_ok doc (i32ToI64 rawLen - (1 : I64)) (by rw [hd1_sub]; omega) (by rw [hd1_sub]; omega)
          have htn : (i32ToI64 rawLen - (1 : I64)).toInt.toNat = d - 1 := by rw [hd1_sub]; omega
          simpa only [htn] using hg
        have hopt_eoo : doc[rawLen.toInt.toNat - 1]? = some (doc[d - 1]'heoo_lt) :=
          Array.getElem?_eq_getElem heoo_lt
        have hbne_eoo : (some (doc[d - 1]'heoo_lt) != some (0 : U8)) = (doc[d - 1]'heoo_lt != (0 : U8)) := rfl
        simp only [hn1, ite_false, result_bind_ok, hn2, decide_false, Bool.false_eq_true,
          result_pure_eq, hget_eoo, hlt5_dl, hgt_dl, Bool.or_self, hopt_eoo, hbne_eoo]
        cases (doc[d - 1]'heoo_lt != (0 : U8))
        · simp only [Bool.false_eq_true, ite_false, hdl_eq]; rfl
        · simp only [ite_true]
  · have hlt5 : Int64.ofInt doc.size < (5 : I64) := hlt5_iff.mpr h5
    simp only [h5, dite_false, hlt5, ite_true, result_pure_eq]

/-- Universal full functional equivalence and guaranteed termination of patched `bson_find`:
    for EVERY document (`doc.size ≤ i64MaxInt`) and `fuel ≥ doc.size + 1`, `bson_find` is
    completely UB-free, validates the 4-byte length header and trailing `0x00` EOO byte,
    and matches `bsonFindSpec` identically. -/
theorem bson_find_exact (doc : OdinSlice U8) (name : OdinString) (fuel : Nat)
    (hsz : (doc.size : Int) ≤ i64MaxInt)
    (hfuel : doc.size + 1 ≤ fuel) :
    bson_find fuel doc name = .ok (bsonFindSpec doc name) := by
  unfold bson_find bsonFindSpec
  let k : I64 → Result (Elem × OdinBool) := fun doc_len => do
    let __init_43 : I64 := (4 : I64)
    let mut pos : I64 := __init_43
    let mut doc_len : I64 := doc_len
    match ← whileLoop fuel
      (fun (__cst_44 : (I64 × I64)) => do
        let (__cst_44_doc_len, __cst_44_pos) := __cst_44
        let doc_len : I64 := __cst_44_doc_len
        let pos : I64 := __cst_44_pos
        pure ((pos < (doc_len - (1 : I64)))))
      (fun (__bst_45 : (I64 × I64)) => do
        let (__bst_45_doc_len, __bst_45_pos) := __bst_45
        let mut doc_len : I64 := __bst_45_doc_len
        let mut pos : I64 := __bst_45_pos
        let __tup_46 := (← bson_elem fuel ((← sliceSub (doc) ((0 : I64)) ((doc_len - (1 : I64))))) (pos))
        let mut e : Elem := __tup_46.1
        let mut next : I64 := __tup_46.2.1
        let mut ok : OdinBool := __tup_46.2.2
        if (!(ok)) then do
          return LoopStep.ret ((({} : Elem), false))
        if ((e).name == name) then do
          return LoopStep.ret ((e, true))
        let __asgn_47 : I64 := next
        pos := __asgn_47
        return LoopStep.cont (doc_len, pos))
      (doc_len, pos) with
    | .ret __lret_48 => return __lret_48
    | .done __ldone_49 => do
      let (__ldone_49_doc_len, __ldone_49_pos) := __ldone_49
      doc_len := __ldone_49_doc_len
      pos := __ldone_49_pos
    return (({} : Elem), false)
  refine (bson_find_header_step doc hsz k).trans ?_
  split
  · rename_i h5
    dsimp only
    split
    · rfl
    · rename_i hdl_ok
      split
      · rfl
      · have hdl_bounds : 5 ≤ (decodeI32LESlice doc (by omega)).toInt ∧
            (decodeI32LESlice doc (by omega)).toInt ≤ (doc.size : Int) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hdl_ok; omega
        let d := (decodeI32LESlice doc (by omega)).toInt.toNat
        have hd5 : 5 ≤ d := by omega
        have hd_le : d ≤ doc.size := by omega
        have hbody_sz : (doc.extract 0 (d - 1)).size = d - 1 := by simp [Array.size_extract]; omega
        exact bson_find_loop_exact doc name d hd5 hd_le hsz fuel (by omega) 4 (doc.extract 0 (d - 1)).size fuel
          (by omega) (by omega) (by omega)
  · rfl

private theorem bsonFindSpecAux_wellformed (fs : List BsonField) (pre : Array U8) (target : OdinString)
    (rem : Nat)
    (hwf : ∀ f ∈ fs, wfBsonField f)
    (hsz : ((pre ++ encodeBsonFields fs).size : Int) ≤ i64MaxInt)
    (hrem : (pre ++ encodeBsonFields fs).size - pre.size ≤ rem) :
    bsonFindSpecAux (pre ++ encodeBsonFields fs) target pre.size rem =
      match lookupBsonField fs target with
      | some f => ({ kind := f.kind, name := f.name, value := f.payload }, true)
      | none => ({}, false) := by
  induction fs generalizing pre rem with
  | nil =>
    unfold lookupBsonField encodeBsonFields
    have hnlt : ¬ (pre.size < (pre ++ #[]).size) := by simp
    exact bsonFindSpecAux_ge _ target pre.size rem hnlt
  | cons f rest ih =>
    have hf : wfBsonField f := hwf f (by simp)
    have hrest : ∀ g ∈ rest, wfBsonField g := fun g hg => hwf g (by simp [hg])
    let body := pre ++ encodeBsonFields (f :: rest)
    have hbody_eq : body = pre ++ encodeBsonField f ++ encodeBsonFields rest := by
      simp only [body, encodeBsonFields, Array.append_assoc]
    have henc_ge : 2 ≤ (encodeBsonField f).size := by unfold encodeBsonField; simp; omega
    have hlt : pre.size < body.size := by rw [hbody_eq]; simp; omega
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by change body.size - pre.size ≤ rem at hrem; omega⟩
    have hsz' : ((pre ++ encodeBsonField f ++ encodeBsonFields rest).size : Int) ≤ i64MaxInt := by
      rw [← hbody_eq]; exact hsz
    have helem := bsonElemSpec_encode_roundtrip f pre (encodeBsonFields rest) hf hsz'
    rw [← hbody_eq] at helem
    change bsonFindSpecAux body target pre.size (rem' + 1) = _
    conv => lhs; unfold bsonFindSpecAux
    simp only [hlt, ite_true, helem, Bool.not_true, Bool.false_eq_true, ite_false]
    unfold lookupBsonField
    by_cases hnm : (f.name == target) = true
    · simp only [hnm, ite_true]
    · simp only [hnm, Bool.false_eq_true, ite_false]
      have hnext_toInt : (Int64.ofInt (pre.size + (encodeBsonField f).size)).toInt =
          (pre.size + (encodeBsonField f).size : Int) :=
        i64_toInt_ofInt _ (by unfold i64MinInt; omega) (by simp at hsz'; omega)
      have hnext_nat : (Int64.ofInt (pre.size + (encodeBsonField f).size)).toInt.toNat =
          pre.size + (encodeBsonField f).size := by rw [hnext_toInt]; omega
      have hprog : pre.size < pre.size + (encodeBsonField f).size := by omega
      simp only [hnext_nat, hprog, ite_true]
      have hbody_next : body = (pre ++ encodeBsonField f) ++ encodeBsonFields rest := by
        simp only [body, encodeBsonFields, Array.append_assoc]
      have hpre_sz : (pre ++ encodeBsonField f).size = pre.size + (encodeBsonField f).size := by simp
      rw [← hpre_sz]
      have hsz_next : (((pre ++ encodeBsonField f) ++ encodeBsonFields rest).size : Int) ≤ i64MaxInt := by
        rw [← hbody_next]; exact hsz
      have hrem_next : ((pre ++ encodeBsonField f) ++ encodeBsonFields rest).size - (pre ++ encodeBsonField f).size ≤ rem' := by
        rw [← hbody_next, hpre_sz]; change body.size - pre.size ≤ rem' + 1 at hrem; omega
      simpa only [← hbody_next] using ih (pre ++ encodeBsonField f) rem' hrest hsz_next hrem_next

/-- End-to-end well-formed BSON document lookup round-trip: `bson_find` on
    `encodeBsonDoc fs` validates the BSON length header and trailing `0x00` EOO byte,
    and returns the exact first field matching `target` (or `({}, false)`). -/
theorem bson_find_wellformed_doc_lookup (fs : List BsonField) (target : OdinString) (fuel : Nat)
    (hwf : ∀ f ∈ fs, wfBsonField f)
    (hsz : ((encodeBsonDoc fs).size : Int) ≤ bsonMaxDocSize)
    (hfuel : (encodeBsonDoc fs).size + 1 ≤ fuel) :
    bson_find fuel (encodeBsonDoc fs) target = .ok (expectedFindField fs target) := by
  have hsz64 : ((encodeBsonDoc fs).size : Int) ≤ i64MaxInt := by
    unfold bsonMaxDocSize at hsz; unfold i64MaxInt; omega
  rw [bson_find_exact _ _ fuel hsz64 hfuel]
  congr 1
  unfold bsonFindSpec encodeBsonDoc expectedFindField
  let body := encodeBsonFields fs
  let hdr := encodeI32LE (Int32.ofInt (4 + body.size + 1))
  let doc := hdr ++ body ++ #[(0 : U8)]
  have hhdr_sz : hdr.size = 4 := encodeI32LE_size _
  have hdoc_sz : doc.size = 4 + body.size + 1 := by simp [doc, hhdr_sz]; omega
  have h5 : 5 ≤ doc.size := by omega
  have hlim : (4 + body.size + 1 : Int) ≤ 2147483647 := by
    unfold encodeBsonDoc bsonMaxDocSize at hsz
    have : (hdr ++ body ++ #[(0 : U8)]).size = 4 + body.size + 1 := hdoc_sz
    change ((hdr ++ body ++ #[(0 : U8)]).size : Int) ≤ 2147483647 at hsz; omega
  have hdec : decodeI32LESlice doc (by omega) = Int32.ofInt (4 + body.size + 1) := by
    unfold decodeI32LESlice
    have hg : ∀ k (hk : k < 4), doc[k]'(by omega) = hdr[k]'(by rw [hhdr_sz]; omega) := by
      intro k hk
      simp only [doc]
      rw [Array.getElem_append_left (by simp [hhdr_sz]; omega)]
      exact Array.getElem_append_left (by rw [hhdr_sz]; omega)
    rw [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega)]
    exact decodeI32LE_encodeI32LE _
  have hdl_toInt : (decodeI32LESlice doc (by omega)).toInt = (doc.size : Int) := by
    rw [hdec, i32_toInt_ofInt (4 + body.size + 1) (by omega) hlim]; omega
  have heoo : doc[doc.size - 1]? = some (0 : U8) := by
    rw [Array.getElem?_eq_getElem (by omega)]
    congr 1
    simp only [doc]
    rw [Array.getElem_append_right (by simp [hhdr_sz])]
    simp [hhdr_sz]
  have hext : doc.extract 0 (doc.size - 1) = hdr ++ body := by
    apply Array.ext
    · simp [hdoc_sz, hhdr_sz]
    · intro j hj1 hj2
      simp only [Array.getElem_extract, Nat.zero_add, doc]
      exact Array.getElem_append_left hj2
  have hcond_dl : ((decodeI32LESlice doc (by omega)).toInt < 5 || (decodeI32LESlice doc (by omega)).toInt > (doc.size : Int)) = false := by
    rw [hdl_toInt]; simp; omega
  have htn : (decodeI32LESlice doc (by omega)).toInt.toNat = doc.size := by rw [hdl_toInt]; omega
  change (if h5' : 5 ≤ doc.size then
    let docLen := (decodeI32LESlice doc (by omega)).toInt
    if docLen < 5 || docLen > (doc.size : Int) then ({}, false)
    else
      let d := docLen.toNat
      if doc[d - 1]? != some (0 : U8) then ({}, false)
      else bsonFindSpecAux (doc.extract 0 (d - 1)) target 4 (doc.extract 0 (d - 1)).size
    else ({}, false)) = _
  simp only [h5, dite_true, hcond_dl, Bool.false_eq_true, ite_false, htn, heoo, bne_self_eq_false, hext]
  conv => lhs; arg 3; rw [← hhdr_sz]
  exact bsonFindSpecAux_wellformed fs hdr target (hdr ++ body).size hwf
    (by have hhb : (hdr ++ encodeBsonFields fs).size = 4 + body.size := by simp [hhdr_sz, body]
        unfold i64MaxInt; omega)
    (by have hhb : (hdr ++ encodeBsonFields fs).size = (hdr ++ body).size := rfl
        omega)

/-- Any buffer of length `≤ 5` (including empty `#[]` and an empty 5-byte BSON document)
    exits `bson_find` immediately with `.ok ({}, false)` on `fuel ≥ 1`. -/
theorem bson_find_short_doc_false (doc : OdinSlice U8) (name : OdinString) (fuel : Nat)
    (hshort : doc.size ≤ 5) (hfuel : 1 ≤ fuel) :
    bson_find fuel doc name = .ok ({}, false) := by
  have hsz : (doc.size : Int) ≤ i64MaxInt := by unfold i64MaxInt; omega
  unfold bson_find
  let k : I64 → Result (Elem × OdinBool) := fun doc_len => do
    let __init_43 : I64 := (4 : I64)
    let mut pos : I64 := __init_43
    let mut doc_len : I64 := doc_len
    match ← whileLoop fuel
      (fun (__cst_44 : (I64 × I64)) => do
        let (__cst_44_doc_len, __cst_44_pos) := __cst_44
        let doc_len : I64 := __cst_44_doc_len
        let pos : I64 := __cst_44_pos
        pure ((pos < (doc_len - (1 : I64)))))
      (fun (__bst_45 : (I64 × I64)) => do
        let (__bst_45_doc_len, __bst_45_pos) := __bst_45
        let mut doc_len : I64 := __bst_45_doc_len
        let mut pos : I64 := __bst_45_pos
        let __tup_46 := (← bson_elem fuel ((← sliceSub (doc) ((0 : I64)) ((doc_len - (1 : I64))))) (pos))
        let mut e : Elem := __tup_46.1
        let mut next : I64 := __tup_46.2.1
        let mut ok : OdinBool := __tup_46.2.2
        if (!(ok)) then do
          return LoopStep.ret ((({} : Elem), false))
        if ((e).name == name) then do
          return LoopStep.ret ((e, true))
        let __asgn_47 : I64 := next
        pos := __asgn_47
        return LoopStep.cont (doc_len, pos))
      (doc_len, pos) with
    | .ret __lret_48 => return __lret_48
    | .done __ldone_49 => do
      let (__ldone_49_doc_len, __ldone_49_pos) := __ldone_49
      doc_len := __ldone_49_doc_len
      pos := __ldone_49_pos
    return (({} : Elem), false)
  refine (bson_find_header_step doc hsz k).trans ?_
  split
  · rename_i h5
    dsimp only
    split
    · rfl
    · rename_i hdl_ok
      split
      · rfl
      · have hdl_bounds : 5 ≤ (decodeI32LESlice doc (by omega)).toInt ∧
            (decodeI32LESlice doc (by omega)).toInt ≤ (doc.size : Int) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hdl_ok; omega
        have hd5 : (decodeI32LESlice doc (by omega)).toInt.toNat = 5 := by omega
        rw [hd5]
        obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
        dsimp only [k]
        rw [whileLoop.eq_def]
        simp
  · rfl

/-! ### Group D: Typed Accessors (`bson_int`, `bson_text`) -/

private theorem bsonFindSpecAux_ok_sizes (body : OdinSlice U8) (name : OdinString)
    (pos rem : Nat) (e : Elem)
    (hsz : (body.size : Int) ≤ i64MaxInt)
    (hok : bsonFindSpecAux body name pos rem = (e, true)) :
    (∀ kLen, fixedKindPayloadLen e.kind = some kLen → e.value.size = kLen) ∧
    (isLenPrefixedKind e.kind = true → 5 ≤ e.value.size) ∧
    (e.value.size : Int) ≤ (body.size : Int) := by
  induction rem generalizing pos with
  | zero => unfold bsonFindSpecAux at hok; simp at hok
  | succ rem' ih =>
    unfold bsonFindSpecAux at hok
    by_cases hlt : pos < body.size
    · simp only [hlt, ite_true] at hok
      have hres : ∃ e0 next ok, bsonElemSpec body (Int64.ofInt pos) = (e0, next, ok) := by
        cases bsonElemSpec body (Int64.ofInt pos) with
        | mk a b => cases b with | mk c d => exact ⟨a, c, d, rfl⟩
      rcases hres with ⟨e0, next, ok, hres⟩
      rw [hres] at hok
      cases ok with
      | false => simp at hok
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok
        by_cases hnm : (e0.name == name) = true
        · simp only [hnm, ite_true] at hok
          have heq := (Prod.mk.inj hok).1
          subst heq
          have hp := bsonElemSpec_ok_props body (Int64.ofInt pos) hsz e0 next hres
          refine ⟨hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, ?_⟩
          omega
        · simp only [hnm, Bool.false_eq_true, ite_false] at hok
          by_cases hprog : pos < next.toInt.toNat
          · simp only [hprog, ite_true] at hok; exact ih next.toInt.toNat hok
          · simp only [hprog, ite_false] at hok; simp at hok
    · simp only [hlt, ite_false] at hok; simp at hok

private theorem bsonFindSpec_ok_sizes (doc : OdinSlice U8) (name : OdinString) (e : Elem)
    (hsz : (doc.size : Int) ≤ i64MaxInt)
    (hok : bsonFindSpec doc name = (e, true)) :
    (∀ kLen, fixedKindPayloadLen e.kind = some kLen → e.value.size = kLen) ∧
    (isLenPrefixedKind e.kind = true → 5 ≤ e.value.size) ∧
    (e.value.size : Int) ≤ (doc.size : Int) := by
  unfold bsonFindSpec at hok
  split at hok
  · rename_i h5
    dsimp only at hok
    split at hok
    · simp at hok
    · split at hok
      · simp at hok
      · have hbody_le : (doc.extract 0 ((decodeI32LESlice doc (by omega)).toInt.toNat - 1)).size ≤ doc.size := by
          simp only [Array.size_extract]; omega
        have hs := bsonFindSpecAux_ok_sizes _ name 4 _ e (by omega) hok
        exact ⟨hs.1, hs.2.1, by omega⟩
  · simp at hok

/-- Exact UB-free characterization of `bson_int` across all `Int32`, `Int64`, `Double`,
    and non-numeric fields, plus encode/decode round-trip for `Int32` and `Int64` fields. -/
theorem bson_int_exact_and_roundtrip :
    (∀ (doc : OdinSlice U8) (name : OdinString) (fuel : Nat),
      (doc.size : Int) ≤ i64MaxInt →
      doc.size + 1 ≤ fuel →
      bson_int fuel doc name = .ok (bsonIntSpec doc name)) ∧
    (∀ (name : OdinString) (v : I32) (fuel : Nat),
      noNulBytes name →
      ((encodeBsonDoc [mkInt32Field name v]).size : Int) ≤ bsonMaxDocSize →
      (encodeBsonDoc [mkInt32Field name v]).size + 1 ≤ fuel →
      bson_int fuel (encodeBsonDoc [mkInt32Field name v]) name = .ok (i32ToI64 v, true)) ∧
    (∀ (name : OdinString) (v : I64) (fuel : Nat),
      noNulBytes name →
      ((encodeBsonDoc [mkInt64Field name v]).size : Int) ≤ bsonMaxDocSize →
      (encodeBsonDoc [mkInt64Field name v]).size + 1 ≤ fuel →
      bson_int fuel (encodeBsonDoc [mkInt64Field name v]) name = .ok (v, true)) := by
  have hbody : ∀ (e : Elem) (ok : OdinBool),
      (ok = true → ∀ kLen, fixedKindPayloadLen e.kind = some kLen → e.value.size = kLen) →
      (do
        if (!(ok)) then do
          return ((0 : I64), false)
        let __sw_51 : Kind := e.kind
        if (__sw_51.raw == (Kind.Int32).raw) then do
          return (i32ToI64 (← read_i32 e.value), true)
        else if (__sw_51.raw == (Kind.Int64).raw) then do
          return (← read_i64 e.value, true)
        else if (__sw_51.raw == (Kind.Double).raw) then do
          return (f64ToI64 (← read_f64 e.value), true)
        else pure ()
        return ((0 : I64), false)) =
      .ok (if !ok then ((0 : I64), false)
           else if e.kind.raw == (16 : U8) then
             if h4 : 4 ≤ e.value.size then
               (i32ToI64 (decodeI32LE
                 (e.value[0]'(by omega))
                 (e.value[1]'(by omega))
                 (e.value[2]'(by omega))
                 (e.value[3]'(by omega))), true)
             else ((0 : I64), false)
           else if e.kind.raw == (18 : U8) then
             if h8 : 8 ≤ e.value.size then
               (decodeI64LE
                 (e.value[0]'(by omega))
                 (e.value[1]'(by omega))
                 (e.value[2]'(by omega))
                 (e.value[3]'(by omega))
                 (e.value[4]'(by omega))
                 (e.value[5]'(by omega))
                 (e.value[6]'(by omega))
                 (e.value[7]'(by omega)), true)
             else ((0 : I64), false)
           else if e.kind.raw == (1 : U8) then
             if h8 : 8 ≤ e.value.size then
               (f64ToI64 (u64BitsToF64 (decodeU64LE
                 (e.value[0]'(by omega))
                 (e.value[1]'(by omega))
                 (e.value[2]'(by omega))
                 (e.value[3]'(by omega))
                 (e.value[4]'(by omega))
                 (e.value[5]'(by omega))
                 (e.value[6]'(by omega))
                 (e.value[7]'(by omega)))), true)
             else ((0 : I64), false)
           else ((0 : I64), false)) := by
    intro e ok hfixed
    cases ok with
    | false => simp only [Bool.not_false, ite_true, result_pure_eq]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hfixed' := hfixed rfl
      by_cases h16 : (e.kind.raw == (16 : U8)) = true
      · have hev : e.value.size = 4 := hfixed' 4 (by
          unfold fixedKindPayloadLen isFixed8Kind; have : e.kind.raw = 16 := by simpa using h16
          simp [this])
        have h4 : 4 ≤ e.value.size := by omega
        simp only [Kind.Int32, h16, ite_true, h4, dite_true]
        rw [(read_i32_exact e.value).1 h4]; unfold decodeI32LESlice; simp only [result_bind_ok, result_pure_eq]
      · simp only [Kind.Int32, h16, Bool.false_eq_true, ite_false]
        by_cases h18 : (e.kind.raw == (18 : U8)) = true
        · have hev : e.value.size = 8 := hfixed' 8 (by
            unfold fixedKindPayloadLen isFixed8Kind; have : e.kind.raw = 18 := by simpa using h18
            simp [this])
          have h8 : 8 ≤ e.value.size := by omega
          simp only [Kind.Int64, h18, ite_true, h8, dite_true]
          rw [(read_i64_exact e.value).1 h8]; unfold decodeI64LESlice; simp only [result_bind_ok, result_pure_eq]
        · simp only [Kind.Int64, h18, Bool.false_eq_true, ite_false]
          by_cases h1 : (e.kind.raw == (1 : U8)) = true
          · have hev : e.value.size = 8 := hfixed' 8 (by
              unfold fixedKindPayloadLen isFixed8Kind; have : e.kind.raw = 1 := by simpa using h1
              simp [this])
            have h8 : 8 ≤ e.value.size := by omega
            simp only [Kind.Double, h1, ite_true, h8, dite_true]
            rw [(read_f64_exact e.value).1 h8]; unfold decodeU64LESlice; simp only [result_bind_ok, result_pure_eq]
          · simp only [Kind.Double, h1, Bool.false_eq_true, ite_false, result_pure_eq]
  have hexact : ∀ (doc : OdinSlice U8) (name : OdinString) (fuel : Nat),
      (doc.size : Int) ≤ i64MaxInt →
      doc.size + 1 ≤ fuel →
      bson_int fuel doc name = .ok (bsonIntSpec doc name) := by
    intro doc name fuel hsz hfuel
    unfold bson_int bsonIntSpec
    rw [bson_find_exact doc name fuel hsz hfuel]
    simp only [result_bind_ok]
    exact hbody (bsonFindSpec doc name).1 (bsonFindSpec doc name).2 (fun hok =>
      (bsonFindSpec_ok_sizes doc name (bsonFindSpec doc name).1 hsz
        (by cases h : bsonFindSpec doc name with
            | mk e b => rw [h] at hok; dsimp only at hok; subst hok; rfl)).1)
  refine ⟨hexact, ?_, ?_⟩
  · intro name v fuel hnn hsz hfuel
    have hwf : ∀ f ∈ [mkInt32Field name v], wfBsonField f := by
      intro f hf; simp at hf; subst hf
      refine ⟨by unfold mkInt32Field; dsimp only; decide, hnn, ?_⟩
      unfold wfBsonPayload mkInt32Field
      simp [isFixed8Kind, Kind.Int32, encodeI32LE_size]
    unfold bson_int
    rw [bson_find_wellformed_doc_lookup [mkInt32Field name v] name fuel hwf hsz hfuel]
    simp only [expectedFindField, lookupBsonField, mkInt32Field, beq_self_eq_true, ite_true, result_bind_ok,
      Bool.not_true, Bool.false_eq_true, ite_false, Kind.Int32]
    have hrt : read_i32 (encodeI32LE v) = .ok v := by simpa using read_i32_encode_roundtrip v #[]
    simp [hrt]
  · intro name v fuel hnn hsz hfuel
    have hwf : ∀ f ∈ [mkInt64Field name v], wfBsonField f := by
      intro f hf; simp at hf; subst hf
      refine ⟨by unfold mkInt64Field; dsimp only; decide, hnn, ?_⟩
      unfold wfBsonPayload mkInt64Field
      simp [isFixed8Kind, Kind.Int64, encodeI64LE_size]
    unfold bson_int
    rw [bson_find_wellformed_doc_lookup [mkInt64Field name v] name fuel hwf hsz hfuel]
    simp only [expectedFindField, lookupBsonField, mkInt64Field, beq_self_eq_true, ite_true, result_bind_ok,
      Bool.not_true, Bool.false_eq_true, ite_false, Kind.Int32, Kind.Int64]
    have hrt : read_i64 (encodeI64LE v) = .ok v := by simpa using read_i64_encode_roundtrip v #[]
    simp [hrt]

/-- Universal UB-free exact equivalence and encode/decode round-trip for `bson_text`:
    because `bson_elem` enforces `raw_n ≥ 1` and trailing `0x00` NUL on String fields,
    `bson_text` NEVER panics on `e.value[4 : len(e.value) - 1]` and never truncates
    non-NUL strings; encoding `mkStringField name s` round-trips to `s`. -/
theorem bson_text_exact_and_roundtrip :
    (∀ (doc : OdinSlice U8) (name : OdinString) (fuel : Nat),
      (doc.size : Int) ≤ i64MaxInt →
      doc.size + 1 ≤ fuel →
      bson_text fuel doc name = .ok (bsonTextSpec doc name)) ∧
    (∀ (name s : OdinString) (fuel : Nat),
      noNulBytes name →
      (s.size + 1 : Int) ≤ 2147483647 →
      ((encodeBsonDoc [mkStringField name s]).size : Int) ≤ bsonMaxDocSize →
      (encodeBsonDoc [mkStringField name s]).size + 1 ≤ fuel →
      bson_text fuel (encodeBsonDoc [mkStringField name s]) name = .ok (s, true)) := by
  refine ⟨?_, ?_⟩
  · intro doc name fuel hsz hfuel
    unfold bson_text bsonTextSpec
    rw [bson_find_exact doc name fuel hsz hfuel]
    simp only [result_bind_ok]
    by_cases hbad : ((!(bsonFindSpec doc name).2) || ((bsonFindSpec doc name).1.kind != Kind.String)) = true
    · simp only [hbad, ite_true, result_pure_eq]
    · simp only [hbad, Bool.false_eq_true, ite_false]
      have hok : (bsonFindSpec doc name).2 = true := by cases h : (bsonFindSpec doc name).2 <;> simp_all
      have hkind : (bsonFindSpec doc name).1.kind = Kind.String := by
        have hne : ((bsonFindSpec doc name).1.kind != Kind.String) = false := by
          cases h : ((bsonFindSpec doc name).1.kind != Kind.String) <;> simp_all
        simpa [bne_eq_false_iff_eq] using hne
      have hsizes := bsonFindSpec_ok_sizes doc name (bsonFindSpec doc name).1 hsz
        (by cases h : bsonFindSpec doc name with
            | mk e b => rw [h] at hok; dsimp only at hok; subst hok; rfl)
      let ev := (bsonFindSpec doc name).1.value
      have h5 : 5 ≤ ev.size := hsizes.2.1 (by rw [hkind]; decide)
      have hvalMax : (ev.size : Int) ≤ i64MaxInt := by have hle : (ev.size : Int) ≤ (doc.size : Int) := hsizes.2.2; omega
      have hlen : sliceLen ev = .ok (Int64.ofInt ev.size) := sliceLen_ok ev hvalMax
      have hsz_toInt : (Int64.ofInt ev.size).toInt = (ev.size : Int) :=
        i64_toInt_ofInt ev.size (by unfold i64MinInt; omega) hvalMax
      have hsub1 : (Int64.ofInt ev.size - (1 : I64)).toInt = (ev.size : Int) - 1 := by
        rw [i64_sub_toInt]
        · rw [hsz_toInt, i64_toInt_1]
        · rw [hsz_toInt, i64_toInt_1]; unfold i64MinInt; omega
        · rw [hsz_toInt, i64_toInt_1]; omega
      have hsub : sliceSub ev (4 : I64) (Int64.ofInt ev.size - (1 : I64)) =
          .ok (ev.extract 4 (ev.size - 1)) := by
        have hs := sliceSub_ok ev (4 : I64) (Int64.ofInt ev.size - (1 : I64))
          (by rw [i64_toInt_4]; omega) (by rw [i64_toInt_4, hsub1]; omega) (by rw [hsub1]; omega)
        have hn1 : (4 : I64).toInt.toNat = 4 := by decide
        have hn2 : (Int64.ofInt ev.size - (1 : I64)).toInt.toNat = ev.size - 1 := by rw [hsub1]; omega
        rwa [hn1, hn2] at hs
      simp only [ev] at hlen hsub
      simp only [hlen, result_bind_ok, hsub, result_pure_eq]
  · intro name s fuel hnn hslim hsz hfuel
    have hwf : ∀ f ∈ [mkStringField name s], wfBsonField f := by
      intro f hf; simp at hf; subst hf
      refine ⟨by unfold mkStringField; dsimp only; decide, hnn, ?_⟩
      unfold wfBsonPayload mkStringField
      simp [isFixed8Kind, isZeroLenKind, Kind.String]
      exact ⟨s, hslim, rfl⟩
    unfold bson_text
    rw [bson_find_wellformed_doc_lookup [mkStringField name s] name fuel hwf hsz hfuel]
    simp only [expectedFindField, lookupBsonField, mkStringField, beq_self_eq_true, ite_true, result_bind_ok,
      Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ite_false]
    let pay := encodeI32LE (Int32.ofInt (s.size + 1)) ++ s ++ #[(0 : U8)]
    have hpsz : pay.size = 4 + s.size + 1 := by simp [pay, encodeI32LE_size]; omega
    have hpMax : (pay.size : Int) ≤ i64MaxInt := by unfold i64MaxInt; omega
    have hlen : sliceLen pay = .ok (Int64.ofInt pay.size) := sliceLen_ok pay hpMax
    have hsz_toInt : (Int64.ofInt pay.size).toInt = (pay.size : Int) :=
      i64_toInt_ofInt pay.size (by unfold i64MinInt; omega) hpMax
    have hsub1 : (Int64.ofInt pay.size - (1 : I64)).toInt = (pay.size : Int) - 1 := by
      rw [i64_sub_toInt]
      · rw [hsz_toInt, i64_toInt_1]
      · rw [hsz_toInt, i64_toInt_1]; unfold i64MinInt; omega
      · rw [hsz_toInt, i64_toInt_1]; omega
    have hsub : sliceSub pay (4 : I64) (Int64.ofInt pay.size - (1 : I64)) =
        .ok (pay.extract 4 (pay.size - 1)) := by
      have hs := sliceSub_ok pay (4 : I64) (Int64.ofInt pay.size - (1 : I64))
        (by rw [i64_toInt_4]; omega) (by rw [i64_toInt_4, hsub1]; omega) (by rw [hsub1]; omega)
      have hn1 : (4 : I64).toInt.toNat = 4 := by decide
      have hn2 : (Int64.ofInt pay.size - (1 : I64)).toInt.toNat = pay.size - 1 := by rw [hsub1]; omega
      rwa [hn1, hn2] at hs
    have hext : pay.extract 4 (pay.size - 1) = s := by
      apply Array.ext
      · simp [Array.size_extract, hpsz]
      · intro j hj1 hj2
        simp only [Array.getElem_extract, pay]
        rw [Array.getElem_append_left (by simp [encodeI32LE_size]; omega)]
        rw [Array.getElem_append_right (by simp [encodeI32LE_size])]
        simp [encodeI32LE_size]
    simp only [pay] at hlen hsub hext
    simp only [hlen, result_bind_ok, hsub, hext, result_pure_eq]

/-- Under-length & negative-length payload rejection (`bson.odin`):
    `bson_elem`, `bson_find`, and `bson_text` cleanly reject String/JS/Symbol lengths `< 1`,
    Binary lengths `< 0`, and Document/Array lengths `< 5`. -/
theorem bson_elem_rejects_underlength_payloads :
    bson_elem 16 docStringLenZero (4 : I64) = .ok ({}, (0 : I64), false) ∧
    bson_text 16 docStringLenZero #[(0x61 : U8)] = .ok (#[], false) ∧
    bson_elem 16 docStringLenNeg4 (4 : I64) = .ok ({}, (0 : I64), false) ∧
    bson_text 16 docStringLenNeg4 #[(0x61 : U8)] = .ok (#[], false) ∧
    bson_elem 16 docStringLenNeg3Smuggle (4 : I64) = .ok ({}, (0 : I64), false) ∧
    bson_find 16 docStringLenNeg3Smuggle #[(0xff : U8), (0xff : U8)] = .ok ({}, false) ∧
    bson_elem 16 docBinaryLenNeg5 (4 : I64) = .ok ({}, (0 : I64), false) ∧
    bson_elem 16 docEmbeddedZeroLen (4 : I64) = .ok ({}, (0 : I64), false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bson_elem_exact _ _ 16 (by decide) (by decide)]; decide
  · rw [bson_text_exact_and_roundtrip.1 _ _ 16 (by decide) (by decide)]; decide
  · rw [bson_elem_exact _ _ 16 (by decide) (by decide)]; decide
  · rw [bson_text_exact_and_roundtrip.1 _ _ 16 (by decide) (by decide)]; decide
  · rw [bson_elem_exact _ _ 16 (by decide) (by decide)]; decide
  · rw [bson_find_exact _ _ 16 (by decide) (by decide)]; decide
  · rw [bson_elem_exact _ _ 16 (by decide) (by decide)]; decide
  · rw [bson_elem_exact _ _ 16 (by decide) (by decide)]; decide

/-! ### Group E: Machine-Checked Fix-Correctness Theorems for Patched `bson.odin` -/

/-- **FIX 1 (Signed Overflow OOB Eliminated in `bson_elem`)**:
    `pos > len(doc) - 2` never overflows signed 64-bit arithmetic: for EVERY slice `doc`
    (`doc.size ≤ i64MaxInt`) and EVERY `fuel`, `pos = i64Max` and `pos = i64Max - 1` cleanly
    return `.ok ({}, 0, false)` with zero UB! -/
theorem bson_elem_pos_signed_overflow_fixed (doc : OdinSlice U8) (fuel : Nat)
    (hsz : (doc.size : Int) ≤ i64MaxInt) :
    bson_elem fuel doc (Int64.ofInt i64MaxInt) = .ok ({}, (0 : I64), false) ∧
    bson_elem fuel doc (Int64.ofInt (i64MaxInt - 1)) = .ok ({}, (0 : I64), false) := by
  have hlen : sliceLen doc = .ok (Int64.ofInt doc.size) := sliceLen_ok doc hsz
  have hsz_toInt : (Int64.ofInt doc.size).toInt = (doc.size : Int) :=
    i64_toInt_ofInt doc.size (by unfold i64MinInt; omega) hsz
  have hsub2_toInt : (Int64.ofInt doc.size - (2 : I64)).toInt = (doc.size : Int) - 2 := by
    rw [i64_sub_toInt, hsz_toInt, i64_toInt_2]
    · rw [hsz_toInt, i64_toInt_2]; unfold i64MinInt; omega
    · rw [hsz_toInt, i64_toInt_2]; omega
  constructor
  · unfold bson_elem
    have hnotneg : ¬ (Int64.ofInt i64MaxInt < (0 : I64)) := by decide
    have hmax_toInt : (Int64.ofInt i64MaxInt).toInt = i64MaxInt := by decide
    have hgt : Int64.ofInt i64MaxInt > Int64.ofInt doc.size - (2 : I64) := by
      change Int64.ofInt doc.size - (2 : I64) < Int64.ofInt i64MaxInt
      rw [i64_lt_iff, hsub2_toInt, hmax_toInt]; omega
    simp only [hnotneg, ite_false, hlen, result_bind_ok, hgt, decide_true, ite_true, result_pure_eq]
  · unfold bson_elem
    have hnotneg : ¬ (Int64.ofInt (i64MaxInt - 1) < (0 : I64)) := by decide
    have hm1_toInt : (Int64.ofInt (i64MaxInt - 1)).toInt = i64MaxInt - 1 := by decide
    have hgt : Int64.ofInt (i64MaxInt - 1) > Int64.ofInt doc.size - (2 : I64) := by
      change Int64.ofInt doc.size - (2 : I64) < Int64.ofInt (i64MaxInt - 1)
      rw [i64_lt_iff, hsub2_toInt, hm1_toInt]; omega
    simp only [hnotneg, ite_false, hlen, result_bind_ok, hgt, decide_true, ite_true, result_pure_eq]

/-- **FIX 2 (String Trailing-NUL Enforcement in `bson_elem` & `bson_text`)**:
    `docStringMissingNul` (`"s"`, `L = 2`, bytes `'a', 'b'`) is now cleanly rejected by both
    `bson_elem` and `bson_text` (no silent truncation!). -/
theorem bson_text_missing_nul_rejected :
    bson_elem 16 docStringMissingNul (4 : I64) = .ok ({}, (0 : I64), false) ∧
    bson_text 16 docStringMissingNul #[(0x73 : U8)] = .ok (#[], false) := by
  refine ⟨?_, ?_⟩
  · rw [bson_elem_exact _ _ 16 (by decide) (by decide)]; decide
  · rw [bson_text_exact_and_roundtrip.1 _ _ 16 (by decide) (by decide)]; decide

/-- **FIX 3 (Document Length Header & EOO Validation in `bson_find`)**:
    `docBogusHeaderAndEoo` (bogus header `0xdeadbeef`, final byte `0xff`) is now cleanly rejected,
    and universally every successful `bson_find` guarantees `5 ≤ doc.size`, `5 ≤ docLen ≤ doc.size`,
    and `doc[docLen - 1] = 0x00`. -/
theorem bson_find_validates_doc_header_and_eoo :
    bson_find 16 docBogusHeaderAndEoo #[(0x78 : U8)] = .ok ({}, false) ∧
    bson_int 16 docBogusHeaderAndEoo #[(0x78 : U8)] = .ok ((0 : I64), false) ∧
    (∀ (doc : OdinSlice U8) (name : OdinString) (fuel : Nat) (e : Elem),
      (doc.size : Int) ≤ i64MaxInt →
      doc.size + 1 ≤ fuel →
      bson_find fuel doc name = .ok (e, true) →
      ∃ h5 : 5 ≤ doc.size,
        let d := (decodeI32LESlice doc (Nat.le_of_succ_le h5)).toInt
        5 ≤ d ∧ d ≤ (doc.size : Int) ∧ doc[d.toNat - 1]? = some (0 : U8)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bson_find_exact _ _ 16 (by decide) (by decide)]; decide
  · rw [bson_int_exact_and_roundtrip.1 _ _ 16 (by decide) (by decide)]; decide
  · intro doc name fuel e hsz hfuel hok
    rw [bson_find_exact doc name fuel hsz hfuel, result_ok_inj] at hok
    unfold bsonFindSpec at hok
    split at hok
    · rename_i h5
      refine ⟨h5, ?_⟩
      dsimp only at hok
      split at hok
      · simp at hok
      · rename_i hdl_ok
        split at hok
        · simp at hok
        · rename_i heoo_ok
          have h1 : 5 ≤ (decodeI32LESlice doc (by omega)).toInt ∧
              (decodeI32LESlice doc (by omega)).toInt ≤ (doc.size : Int) := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hdl_ok; omega
          have h2 : doc[(decodeI32LESlice doc (by omega)).toInt.toNat - 1]? = some (0 : U8) := by
            simp only [bne_iff_ne, ne_eq, Classical.not_not] at heoo_ok; exact heoo_ok
          exact ⟨h1.1, h1.2, h2⟩
    · simp at hok

/-- **FIX 4 (Spec-Valid `Kind.Regex` `0x0b` Supported in `bson_elem` & `bson_find`)**:
    `docRegexBeforeInt32` (19 bytes: `Regex` `"r"` = `"a\0i\0"` followed by `Int32` `"x" = 42`)
    parses `"r"` cleanly (`next = 11`) and `bson_find`/`bson_int` decode `"x" = 42`. -/
theorem bson_find_supports_regex_elem :
    bson_elem 20 docRegexBeforeInt32 (4 : I64) =
      .ok ({ kind := Kind.Regex, name := #[(0x72 : U8)], value := #[(0x61 : U8), 0, (0x69 : U8), 0] }, (11 : I64), true) ∧
    bson_find 20 docRegexBeforeInt32 #[(0x78 : U8)] =
      .ok ({ kind := Kind.Int32, name := #[(0x78 : U8)], value := #[(0x2a : U8), 0, 0, 0] }, true) ∧
    bson_int 20 docRegexBeforeInt32 #[(0x78 : U8)] = .ok ((42 : I64), true) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bson_elem_exact _ _ 20 (by decide) (by decide)]; decide
  · rw [bson_find_exact _ _ 20 (by decide) (by decide)]; decide
  · rw [bson_int_exact_and_roundtrip.1 _ _ 20 (by decide) (by decide)]; decide

end TinyQueryVerified.Stage22BsonProof
