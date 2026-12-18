import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28IcebergCaptured
import TinyQueryVerified.Stage28IcebergSpec

open LeadinTrusted
open TinyQueryVerified.Stage28IcebergCaptured
open TinyQueryVerified.Stage28IcebergSpec

namespace TinyQueryVerified.Stage28IcebergProof

private theorem u32_byte_toNat (u : U32) (k : U32) (hk : k.toNat < 32) :
    ((u >>> k) &&& (0xFF : U32)).toUInt8.toNat = (u.toNat / 2 ^ k.toNat) % 256 := by
  have h0 : ((u >>> k) &&& (0xFF : U32)).toUInt8.toNat =
      ((u >>> k) &&& (0xFF : U32)).toNat % 256 := by
    rw [UInt32.toNat_toUInt8]
  rw [h0]
  have h1 : ((u >>> k) &&& (0xFF : U32)).toNat = (u >>> k).toNat % 256 := by
    have hff : (0xFF : U32).toNat = 2 ^ 8 - 1 := by decide
    rw [UInt32.toNat_and, hff, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1, Nat.mod_mod]
  have h2 : (u >>> k).toNat = u.toNat / 2 ^ k.toNat := by
    rw [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
  rw [h2]

private theorem u64_byte_toNat (u : U64) (k : U64) (hk : k.toNat < 64) :
    ((u >>> k) &&& (0xFF : U64)).toUInt8.toNat = (u.toNat / 2 ^ k.toNat) % 256 := by
  have h0 : ((u >>> k) &&& (0xFF : U64)).toUInt8.toNat =
      ((u >>> k) &&& (0xFF : U64)).toNat % 256 := by
    rw [UInt64.toNat_toUInt8]
  rw [h0]
  have h1 : ((u >>> k) &&& (0xFF : U64)).toNat = (u >>> k).toNat % 256 := by
    have hff : (0xFF : U64).toNat = 2 ^ 8 - 1 := by decide
    rw [UInt64.toNat_and, hff, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1, Nat.mod_mod]
  have h2 : (u >>> k).toNat = u.toNat / 2 ^ k.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
  rw [h2]

private theorem u32_le_roundtrip_nat (u : U32) :
    UInt32.ofNat (
      (u &&& 0xFF).toUInt8.toNat +
      ((u >>> 8) &&& 0xFF).toUInt8.toNat * 256 +
      ((u >>> 16) &&& 0xFF).toUInt8.toNat * 65536 +
      ((u >>> 24) &&& 0xFF).toUInt8.toNat * 16777216) = u := by
  have hb0 : (u &&& (0xFF : U32)).toUInt8.toNat = u.toNat % 256 := by
    have := u32_byte_toNat u 0 (by decide)
    simpa using this
  have hb1 : ((u >>> 8) &&& (0xFF : U32)).toUInt8.toNat = (u.toNat / 256) % 256 := by
    simpa using u32_byte_toNat u 8 (by decide)
  have hb2 : ((u >>> 16) &&& (0xFF : U32)).toUInt8.toNat = (u.toNat / 65536) % 256 := by
    simpa using u32_byte_toNat u 16 (by decide)
  have hb3 : ((u >>> 24) &&& (0xFF : U32)).toUInt8.toNat = (u.toNat / 16777216) % 256 := by
    simpa using u32_byte_toNat u 24 (by decide)
  rw [hb0, hb1, hb2, hb3]
  have hlt : u.toNat < 4294967296 := u.toBitVec.isLt
  have hsum :
      u.toNat % 256 + (u.toNat / 256) % 256 * 256 +
      (u.toNat / 65536) % 256 * 65536 + (u.toNat / 16777216) % 256 * 16777216 = u.toNat := by
    omega
  rw [hsum, UInt32.ofNat_toNat]

private theorem u64_le_roundtrip_nat (u : U64) :
    UInt64.ofNat (
      (u &&& 0xFF).toUInt8.toNat +
      ((u >>> 8) &&& 0xFF).toUInt8.toNat * 256 +
      ((u >>> 16) &&& 0xFF).toUInt8.toNat * 65536 +
      ((u >>> 24) &&& 0xFF).toUInt8.toNat * 16777216 +
      ((u >>> 32) &&& 0xFF).toUInt8.toNat * 4294967296 +
      ((u >>> 40) &&& 0xFF).toUInt8.toNat * 1099511627776 +
      ((u >>> 48) &&& 0xFF).toUInt8.toNat * 281474976710656 +
      ((u >>> 56) &&& 0xFF).toUInt8.toNat * 72057594037927936) = u := by
  have hb0 : (u &&& (0xFF : U64)).toUInt8.toNat = u.toNat % 256 := by
    have := u64_byte_toNat u 0 (by decide)
    simpa using this
  have hb1 : ((u >>> 8) &&& (0xFF : U64)).toUInt8.toNat = (u.toNat / 256) % 256 := by
    simpa using u64_byte_toNat u 8 (by decide)
  have hb2 : ((u >>> 16) &&& (0xFF : U64)).toUInt8.toNat = (u.toNat / 65536) % 256 := by
    simpa using u64_byte_toNat u 16 (by decide)
  have hb3 : ((u >>> 24) &&& (0xFF : U64)).toUInt8.toNat = (u.toNat / 16777216) % 256 := by
    simpa using u64_byte_toNat u 24 (by decide)
  have hb4 : ((u >>> 32) &&& (0xFF : U64)).toUInt8.toNat = (u.toNat / 4294967296) % 256 := by
    simpa using u64_byte_toNat u 32 (by decide)
  have hb5 : ((u >>> 40) &&& (0xFF : U64)).toUInt8.toNat = (u.toNat / 1099511627776) % 256 := by
    simpa using u64_byte_toNat u 40 (by decide)
  have hb6 : ((u >>> 48) &&& (0xFF : U64)).toUInt8.toNat = (u.toNat / 281474976710656) % 256 := by
    simpa using u64_byte_toNat u 48 (by decide)
  have hb7 : ((u >>> 56) &&& (0xFF : U64)).toUInt8.toNat = (u.toNat / 72057594037927936) % 256 := by
    simpa using u64_byte_toNat u 56 (by decide)
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hlt : u.toNat < 18446744073709551616 := u.toBitVec.isLt
  have hsum :
      u.toNat % 256 + (u.toNat / 256) % 256 * 256 +
      (u.toNat / 65536) % 256 * 65536 + (u.toNat / 16777216) % 256 * 16777216 +
      (u.toNat / 4294967296) % 256 * 4294967296 +
      (u.toNat / 1099511627776) % 256 * 1099511627776 +
      (u.toNat / 281474976710656) % 256 * 281474976710656 +
      (u.toNat / 72057594037927936) % 256 * 72057594037927936 = u.toNat := by
    omega
  rw [hsum, UInt64.ofNat_toNat]

private theorem int32_toUInt32_toInt32 (v : I32) : v.toUInt32.toInt32 = v := by
  cases v with
  | ofUInt32 u => rfl

private theorem int64_toUInt64_toInt64 (v : I64) : v.toUInt64.toInt64 = v := by
  cases v with
  | ofUInt64 u => rfl

private theorem encode_u32_eq_bytes (u : U32) :
    (endianPutU32LE (Array.replicate 4 (0 : U8)) u).1 = encodeU32LESpec u := by
  unfold endianPutU32LE encodeU32LESpec
  simp [Array.replicate]

private theorem encode_u64_eq_bytes (u : U64) :
    (endianPutU64LE (Array.replicate 8 (0 : U8)) u).1 = encodeU64LESpec u := by
  unfold endianPutU64LE encodeU64LESpec
  simp [Array.replicate]

private theorem endianGetU32LE_encodeU32LESpec (u : U32) :
    endianGetU32LE (encodeU32LESpec u) = (u, true) := by
  unfold endianGetU32LE encodeU32LESpec
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.le_refl,
    ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    u32_le_roundtrip_nat]

private theorem endianGetU64LE_encodeU64LESpec (u : U64) :
    endianGetU64LE (encodeU64LESpec u) = (u, true) := by
  unfold endianGetU64LE encodeU64LESpec
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.le_refl,
    ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    u64_le_roundtrip_nat]

private theorem encodeU32LESpec_inj (u1 u2 : U32)
    (h : encodeU32LESpec u1 = encodeU32LESpec u2) : u1 = u2 := by
  have h1 := congrArg (fun a => (endianGetU32LE a).1) h
  rw [endianGetU32LE_encodeU32LESpec, endianGetU32LE_encodeU32LESpec] at h1
  exact h1

private theorem encodeU64LESpec_inj (u1 u2 : U64)
    (h : encodeU64LESpec u1 = encodeU64LESpec u2) : u1 = u2 := by
  have h1 := congrArg (fun a => (endianGetU64LE a).1) h
  rw [endianGetU64LE_encodeU64LESpec, endianGetU64LE_encodeU64LESpec] at h1
  exact h1

/-- `iceberg_encode_i32` produces the exact 4-byte little-endian Iceberg v2
representation and is injective across all `I32` values. -/
theorem iceberg_encode_i32_exact_and_inj (v v1 v2 : I32) :
    iceberg_encode_i32 v = .ok (encodeI32Spec v) ∧
    (encodeI32Spec v).size = 4 ∧
    (iceberg_encode_i32 v1 = iceberg_encode_i32 v2 ↔ v1 = v2) := by
  have hEnc : ∀ x : I32, iceberg_encode_i32 x = .ok (encodeI32Spec x) := by
    intro x
    unfold iceberg_encode_i32 odinMakeSlice endianPutI32LE encodeI32Spec
    have h4 : ((4 : I64) < (0 : I64)) = false := by decide
    have h4n : (4 : I64).toInt.toNat = 4 := by decide
    simp only [h4, Bool.false_eq_true, ↓reduceIte, h4n, bind, pure]
    exact congrArg Result.ok (encode_u32_eq_bytes x.toUInt32)
  refine ⟨hEnc v, by rfl, ?_⟩
  constructor
  · intro heq
    rw [hEnc v1, hEnc v2] at heq
    injection heq with hbytes
    have hu := encodeU32LESpec_inj v1.toUInt32 v2.toUInt32 hbytes
    have h2 := congrArg UInt32.toInt32 hu
    rwa [int32_toUInt32_toInt32, int32_toUInt32_toInt32] at h2
  · intro heq; subst heq; rfl

/-- `iceberg_encode_i64` produces the exact 8-byte little-endian Iceberg v2
representation and is injective across all `I64` values. -/
theorem iceberg_encode_i64_exact_and_inj (v v1 v2 : I64) :
    iceberg_encode_i64 v = .ok (encodeI64Spec v) ∧
    (encodeI64Spec v).size = 8 ∧
    (iceberg_encode_i64 v1 = iceberg_encode_i64 v2 ↔ v1 = v2) := by
  have hEnc : ∀ x : I64, iceberg_encode_i64 x = .ok (encodeI64Spec x) := by
    intro x
    unfold iceberg_encode_i64 odinMakeSlice endianPutI64LE encodeI64Spec
    have h8 : ((8 : I64) < (0 : I64)) = false := by decide
    have h8n : (8 : I64).toInt.toNat = 8 := by decide
    simp only [h8, Bool.false_eq_true, ↓reduceIte, h8n, bind, pure]
    exact congrArg Result.ok (encode_u64_eq_bytes x.toUInt64)
  refine ⟨hEnc v, by rfl, ?_⟩
  constructor
  · intro heq
    rw [hEnc v1, hEnc v2] at heq
    injection heq with hbytes
    have hu := encodeU64LESpec_inj v1.toUInt64 v2.toUInt64 hbytes
    have h2 := congrArg UInt64.toInt64 hu
    rwa [int64_toUInt64_toInt64, int64_toUInt64_toInt64] at h2
  · intro heq; subst heq; rfl

/-- `iceberg_encode_f64` produces the exact 8-byte little-endian IEEE-754
binary64 bit representation (`v.toBits`). -/
theorem iceberg_encode_f64_exact (v : OdinFloat64) :
    iceberg_encode_f64 v = .ok (encodeF64Spec v) ∧
    (encodeF64Spec v).size = 8 := by
  refine ⟨?_, by rfl⟩
  unfold iceberg_encode_f64 odinMakeSlice endianPutF64LE encodeF64Spec
  have h8 : ((8 : I64) < (0 : I64)) = false := by decide
  have h8n : (8 : I64).toInt.toNat = 8 := by decide
  simp only [h8, Bool.false_eq_true, ↓reduceIte, h8n, bind, pure]
  exact congrArg Result.ok (encode_u64_eq_bytes v.toBits)

private theorem int64_toInt_ofInt_nat (n : Nat) (hn : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 2 ^ 64 := by decide
  rw [Int.bmod_eq_of_le]
  · unfold i64MaxInt at hn; omega
  · unfold i64MaxInt at hn; omega

private theorem sliceLen_of_le_i64Max {α : Type} (s : Array α)
    (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt s.size) := by
  unfold sliceLen
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp [hnot]

private theorem int64_ofInt_eq_zero_iff (n : Nat) (hn : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int) == (0 : I64)) = (n == 0) := by
  have hto := int64_toInt_ofInt_nat n hn
  cases n with
  | zero => decide
  | succ k =>
    have hne : Int64.ofInt ((k + 1 : Nat) : Int) ≠ (0 : I64) := by
      intro h
      have := congrArg Int64.toInt h
      rw [hto] at this
      have hz : (0 : I64).toInt = 0 := by decide
      omega
    have hbf : (Int64.ofInt ((k + 1 : Nat) : Int) == (0 : I64)) = false := beq_false_of_ne hne
    rw [hbf]
    rfl

private theorem int64_ofInt_eq_nat_iff (n k : Nat) (hn : (n : Int) ≤ i64MaxInt) (hk : (k : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int) == Int64.ofInt (k : Int)) = (n == k) := by
  have htn := int64_toInt_ofInt_nat n hn
  have htk := int64_toInt_ofInt_nat k hk
  by_cases heq : n = k
  · subst heq; simp
  · have hne : Int64.ofInt (n : Int) ≠ Int64.ofInt (k : Int) := by
      intro h
      have h1 := congrArg Int64.toInt h
      rw [htn, htk] at h1
      omega
    rw [beq_false_of_ne hne, beq_false_of_ne heq]

/-- `iceberg_decode_bound` is UB-free and matches `decodeBoundSpec` across all
Iceberg v2 primitive type strings and byte slices. -/
theorem iceberg_decode_bound_exact (typ : OdinString) (b : OdinSlice U8)
    (hb : (b.size : Int) ≤ i64MaxInt) :
    iceberg_decode_bound typ b = .ok (decodeBoundSpec typ b) := by
  unfold iceberg_decode_bound decodeBoundSpec
  rw [sliceLen_of_le_i64Max b hb]
  simp only [bind, pure]
  rw [int64_ofInt_eq_zero_iff b.size hb]
  by_cases h0 : b.size = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, ↓reduceDIte]
    unfold typString strOfBytes
    by_cases hs : (typ == #[(115 : U8), 116, 114, 105, 110, 103]) = true <;> simp [hs]
  · have hpos : 0 < b.size := by omega
    have h0b : (b.size == 0) = false := by
      cases hsz : b.size with
      | zero => exact absurd hsz h0
      | succ _ => rfl
    have heq1 : (Int64.ofInt (b.size : Int) == (1 : I64)) = (b.size == 1) :=
      int64_ofInt_eq_nat_iff b.size 1 hb (by decide)
    have heq4 : (Int64.ofInt (b.size : Int) == (4 : I64)) = (b.size == 4) :=
      int64_ofInt_eq_nat_iff b.size 4 hb (by decide)
    have heq8 : (Int64.ofInt (b.size : Int) == (8 : I64)) = (b.size == 8) :=
      int64_ofInt_eq_nat_iff b.size 8 hb (by decide)
    simp only [h0b, Bool.false_eq_true, ↓reduceIte, h0, ↓reduceDIte]
    unfold typBoolean typInt typDate typLong typTime typTimestamp typTimestamptz
      typFloat typDouble typString strOfBytes
    by_cases hbool : (typ == #[(98 : U8), 111, 111, 108, 101, 97, 110]) = true
    · simp only [hbool, ↓reduceIte, heq1]
      cases hb1 : (b.size == 1)
      · simp
      · simp only [↓reduceIte]
        have hget : sliceGet b (0 : I64) = .ok (b[0]'hpos) := by
          unfold sliceGet; simp [hpos]
        rw [hget]
    · simp only [hbool]
      by_cases hint : ((typ == #[(105 : U8), 110, 116]) || (typ == #[(100 : U8), 97, 116, 101])) = true
      · simp only [hint, ↓reduceIte, heq4]
        cases hb4 : (b.size == 4)
        · simp
        · simp only [↓reduceIte]
          cases endianGetI32LE b with
          | mk v ok => cases ok <;> simp
      · simp only [hint]
        by_cases hlong : ((typ == #[(108 : U8), 111, 110, 103]) || (typ == #[(116 : U8), 105, 109, 101]) ||
            (typ == #[(116 : U8), 105, 109, 101, 115, 116, 97, 109, 112]) ||
            (typ == #[(116 : U8), 105, 109, 101, 115, 116, 97, 109, 112, 116, 122])) = true
        · simp only [hlong, ↓reduceIte, heq8]
          cases hb8 : (b.size == 8)
          · simp
          · simp only [↓reduceIte]
            cases endianGetI64LE b with
            | mk v ok => cases ok <;> simp
        · simp only [hlong]
          by_cases hflt : (typ == #[(102 : U8), 108, 111, 97, 116]) = true
          · simp only [hflt, ↓reduceIte, heq4]
            cases hb4 : (b.size == 4)
            · simp
            · simp only [↓reduceIte]
              cases endianGetF32LE b with
              | mk v ok => cases ok <;> simp
          · simp only [hflt]
            by_cases hdbl : (typ == #[(100 : U8), 111, 117, 98, 108, 101]) = true
            · simp only [hdbl, ↓reduceIte, heq8]
              cases hb8 : (b.size == 8)
              · simp
              · simp only [↓reduceIte]
                cases endianGetF64LE b with
                | mk v ok => cases ok <;> simp
            · simp only [hdbl]
              by_cases hstr : (typ == #[(115 : U8), 116, 114, 105, 110, 103]) = true <;> simp [hstr]

/-- End-to-end Iceberg v2 single-value encode/decode round-trip theorems
composing captured `iceberg_encode_{i32,i64,f64}` directly into captured
`iceberg_decode_bound`, plus exact boolean and string decoding. -/
theorem iceberg_encode_decode_roundtrip (vi32 : I32) (vi64 : I64) (vf64 : OdinFloat64)
    (b0 : U8) (s : OdinString) (hs : (s.size : Int) ≤ i64MaxInt) :
    ((iceberg_encode_i32 vi32 >>= iceberg_decode_bound typInt) = .ok (.of_I64 (i32ToI64 vi32), true)) ∧
    ((iceberg_encode_i32 vi32 >>= iceberg_decode_bound typDate) = .ok (.of_I64 (i32ToI64 vi32), true)) ∧
    ((iceberg_encode_i64 vi64 >>= iceberg_decode_bound typLong) = .ok (.of_I64 vi64, true)) ∧
    ((iceberg_encode_i64 vi64 >>= iceberg_decode_bound typTime) = .ok (.of_I64 vi64, true)) ∧
    ((iceberg_encode_i64 vi64 >>= iceberg_decode_bound typTimestamp) = .ok (.of_I64 vi64, true)) ∧
    ((iceberg_encode_i64 vi64 >>= iceberg_decode_bound typTimestamptz) = .ok (.of_I64 vi64, true)) ∧
    ((iceberg_encode_f64 vf64 >>= iceberg_decode_bound typDouble) = .ok (.of_OdinFloat64 (Float.ofBits vf64.toBits), true)) ∧
    (iceberg_decode_bound typBoolean #[b0] = .ok (.of_I64 (if b0 != (0 : U8) then (1 : I64) else (0 : I64)), true)) ∧
    (iceberg_decode_bound typString s = .ok (.of_OdinString s, true)) := by
  have hi32 := (iceberg_encode_i32_exact_and_inj vi32 vi32 vi32).1
  have hi64 := (iceberg_encode_i64_exact_and_inj vi64 vi64 vi64).1
  have hf64 := (iceberg_encode_f64_exact vf64).1
  have h4le : ((encodeI32Spec vi32).size : Int) ≤ i64MaxInt := by simp [encodeI32Spec, encodeU32LESpec, i64MaxInt]
  have h8le : ((encodeI64Spec vi64).size : Int) ≤ i64MaxInt := by simp [encodeI64Spec, encodeU64LESpec, i64MaxInt]
  have hf8le : ((encodeF64Spec vf64).size : Int) ≤ i64MaxInt := by simp [encodeF64Spec, encodeU64LESpec, i64MaxInt]
  have h1le : ((#[b0] : OdinSlice U8).size : Int) ≤ i64MaxInt := by simp [i64MaxInt]
  have hget32 : endianGetI32LE (encodeI32Spec vi32) = (vi32, true) := by
    unfold endianGetI32LE encodeI32Spec
    simp [endianGetU32LE_encodeU32LESpec]
  have hget64 : endianGetI64LE (encodeI64Spec vi64) = (vi64, true) := by
    unfold endianGetI64LE encodeI64Spec
    simp [endianGetU64LE_encodeU64LESpec]
  have hgetf64 : endianGetF64LE (encodeF64Spec vf64) = (Float.ofBits vf64.toBits, true) := by
    unfold endianGetF64LE encodeF64Spec
    rw [endianGetU64LE_encodeU64LESpec]
  have hStr : decodeBoundSpec typString s = (.of_OdinString s, true) := by
    unfold decodeBoundSpec
    by_cases hsz : s.size = 0
    · have hempty : s = #[] := by
        cases s with
        | mk l =>
          cases l with
          | nil => rfl
          | cons _ _ => simp at hsz
      subst hempty
      simp
    · have hne1 : (typString == typBoolean) = false := by decide
      have hne2 : (typString == typInt || typString == typDate) = false := by decide
      have hne3 : (typString == typLong || typString == typTime || typString == typTimestamp || typString == typTimestamptz) = false := by decide
      have hne4 : (typString == typFloat) = false := by decide
      have hne5 : (typString == typDouble) = false := by decide
      simp [hsz, hne1, hne2, hne3, hne4, hne5]
  have hsz4 : (encodeI32Spec vi32).size = 4 := by simp [encodeI32Spec, encodeU32LESpec]
  have hsz8 : (encodeI64Spec vi64).size = 8 := by simp [encodeI64Spec, encodeU64LESpec]
  have hszf8 : (encodeF64Spec vf64).size = 8 := by simp [encodeF64Spec, encodeU64LESpec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hi32]; simp only [bind]; rw [iceberg_decode_bound_exact typInt _ h4le]
    unfold decodeBoundSpec
    have hnb : (typInt == typBoolean) = false := by decide
    simp [hsz4, hnb, hget32]
  · rw [hi32]; simp only [bind]; rw [iceberg_decode_bound_exact typDate _ h4le]
    unfold decodeBoundSpec
    have hnb : (typDate == typBoolean) = false := by decide
    simp [hsz4, hnb, hget32]
  · rw [hi64]; simp only [bind]; rw [iceberg_decode_bound_exact typLong _ h8le]
    unfold decodeBoundSpec
    have hnb : (typLong == typBoolean) = false := by decide
    have hni : (typLong == typInt || typLong == typDate) = false := by decide
    simp [hsz8, hnb, hni, hget64]
  · rw [hi64]; simp only [bind]; rw [iceberg_decode_bound_exact typTime _ h8le]
    unfold decodeBoundSpec
    have hnb : (typTime == typBoolean) = false := by decide
    have hni : (typTime == typInt || typTime == typDate) = false := by decide
    simp [hsz8, hnb, hni, hget64]
  · rw [hi64]; simp only [bind]; rw [iceberg_decode_bound_exact typTimestamp _ h8le]
    unfold decodeBoundSpec
    have hnb : (typTimestamp == typBoolean) = false := by decide
    have hni : (typTimestamp == typInt || typTimestamp == typDate) = false := by decide
    simp [hsz8, hnb, hni, hget64]
  · rw [hi64]; simp only [bind]; rw [iceberg_decode_bound_exact typTimestamptz _ h8le]
    unfold decodeBoundSpec
    have hnb : (typTimestamptz == typBoolean) = false := by decide
    have hni : (typTimestamptz == typInt || typTimestamptz == typDate) = false := by decide
    simp [hsz8, hnb, hni, hget64]
  · rw [hf64]; simp only [bind]; rw [iceberg_decode_bound_exact typDouble _ hf8le]
    unfold decodeBoundSpec
    have hnb : (typDouble == typBoolean) = false := by decide
    have hni : (typDouble == typInt || typDouble == typDate) = false := by decide
    have hnl : (typDouble == typLong || typDouble == typTime || typDouble == typTimestamp || typDouble == typTimestamptz) = false := by decide
    have hnf : (typDouble == typFloat) = false := by decide
    simp [hszf8, hnb, hni, hnl, hnf, hgetf64]
  · rw [iceberg_decode_bound_exact typBoolean #[b0] h1le]
    unfold decodeBoundSpec
    simp
  · rw [iceberg_decode_bound_exact typString s hs, hStr]

/-- Universal Iceberg v2 Appendix D exact-length safety for fixed-size types:
for any byte slice `b` whose length does not match the exact wire width
(1 for `boolean`, 4 for `int`/`date`/`float`, 8 for `long`/`time`/`timestamp`/`timestamptz`/`double`),
`iceberg_decode_bound` cleanly rejects both truncated inputs and trailing-garbage payloads. -/
theorem iceberg_decode_bound_exact_length_safety (b : OdinSlice U8)
    (hb : (b.size : Int) ≤ i64MaxInt) :
    (b.size ≠ 1 → iceberg_decode_bound typBoolean b = .ok (.of_uop_Null {}, false)) ∧
    (b.size ≠ 4 → iceberg_decode_bound typInt b = .ok (.of_uop_Null {}, false)) ∧
    (b.size ≠ 4 → iceberg_decode_bound typDate b = .ok (.of_uop_Null {}, false)) ∧
    (b.size ≠ 4 → iceberg_decode_bound typFloat b = .ok (.of_uop_Null {}, false)) ∧
    (b.size ≠ 8 → iceberg_decode_bound typLong b = .ok (.of_uop_Null {}, false)) ∧
    (b.size ≠ 8 → iceberg_decode_bound typTime b = .ok (.of_uop_Null {}, false)) ∧
    (b.size ≠ 8 → iceberg_decode_bound typTimestamp b = .ok (.of_uop_Null {}, false)) ∧
    (b.size ≠ 8 → iceberg_decode_bound typTimestamptz b = .ok (.of_uop_Null {}, false)) ∧
    (b.size ≠ 8 → iceberg_decode_bound typDouble b = .ok (.of_uop_Null {}, false)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    rw [iceberg_decode_bound_exact typBoolean b hb]
    unfold decodeBoundSpec
    by_cases h0 : b.size = 0
    · have hns : (typBoolean == typString) = false := by decide
      simp [h0, hns]
    · simp [h0, beq_false_of_ne hne]
  · intro hne
    rw [iceberg_decode_bound_exact typInt b hb]
    unfold decodeBoundSpec
    by_cases h0 : b.size = 0
    · have hns : (typInt == typString) = false := by decide
      simp [h0, hns]
    · have hnb : (typInt == typBoolean) = false := by decide
      simp [h0, hnb, beq_false_of_ne hne]
  · intro hne
    rw [iceberg_decode_bound_exact typDate b hb]
    unfold decodeBoundSpec
    by_cases h0 : b.size = 0
    · have hns : (typDate == typString) = false := by decide
      simp [h0, hns]
    · have hnb : (typDate == typBoolean) = false := by decide
      simp [h0, hnb, beq_false_of_ne hne]
  · intro hne
    rw [iceberg_decode_bound_exact typFloat b hb]
    unfold decodeBoundSpec
    by_cases h0 : b.size = 0
    · have hns : (typFloat == typString) = false := by decide
      simp [h0, hns]
    · have hnb : (typFloat == typBoolean) = false := by decide
      have hni : (typFloat == typInt || typFloat == typDate) = false := by decide
      have hnl : (typFloat == typLong || typFloat == typTime || typFloat == typTimestamp || typFloat == typTimestamptz) = false := by decide
      simp [h0, hnb, hni, hnl, beq_false_of_ne hne]
  · intro hne
    rw [iceberg_decode_bound_exact typLong b hb]
    unfold decodeBoundSpec
    by_cases h0 : b.size = 0
    · have hns : (typLong == typString) = false := by decide
      simp [h0, hns]
    · have hnb : (typLong == typBoolean) = false := by decide
      have hni : (typLong == typInt || typLong == typDate) = false := by decide
      simp [h0, hnb, hni, beq_false_of_ne hne]
  · intro hne
    rw [iceberg_decode_bound_exact typTime b hb]
    unfold decodeBoundSpec
    by_cases h0 : b.size = 0
    · have hns : (typTime == typString) = false := by decide
      simp [h0, hns]
    · have hnb : (typTime == typBoolean) = false := by decide
      have hni : (typTime == typInt || typTime == typDate) = false := by decide
      simp [h0, hnb, hni, beq_false_of_ne hne]
  · intro hne
    rw [iceberg_decode_bound_exact typTimestamp b hb]
    unfold decodeBoundSpec
    by_cases h0 : b.size = 0
    · have hns : (typTimestamp == typString) = false := by decide
      simp [h0, hns]
    · have hnb : (typTimestamp == typBoolean) = false := by decide
      have hni : (typTimestamp == typInt || typTimestamp == typDate) = false := by decide
      simp [h0, hnb, hni, beq_false_of_ne hne]
  · intro hne
    rw [iceberg_decode_bound_exact typTimestamptz b hb]
    unfold decodeBoundSpec
    by_cases h0 : b.size = 0
    · have hns : (typTimestamptz == typString) = false := by decide
      simp [h0, hns]
    · have hnb : (typTimestamptz == typBoolean) = false := by decide
      have hni : (typTimestamptz == typInt || typTimestamptz == typDate) = false := by decide
      simp [h0, hnb, hni, beq_false_of_ne hne]
  · intro hne
    rw [iceberg_decode_bound_exact typDouble b hb]
    unfold decodeBoundSpec
    by_cases h0 : b.size = 0
    · have hns : (typDouble == typString) = false := by decide
      simp [h0, hns]
    · have hnb : (typDouble == typBoolean) = false := by decide
      have hni : (typDouble == typInt || typDouble == typDate) = false := by decide
      have hnl : (typDouble == typLong || typDouble == typTime || typDouble == typTimestamp || typDouble == typTimestamptz) = false := by decide
      have hnf : (typDouble == typFloat) = false := by decide
      simp [h0, hnb, hni, hnl, hnf, beq_false_of_ne hne]

private theorem equalFold_ascii_ok (u v : OdinString) (hu : isAsciiStr u) (hv : isAsciiStr v) :
    odinStringEqualFold u v = .ok (equalFoldBool u v) := by
  unfold odinStringEqualFold equalFoldBool isAsciiStr at *
  simp only [hu, hv, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hsz : u.size = v.size <;> simp [hsz]

private theorem findColCi_loop_exact (names : OdinSlice OdinString) (want : OdinString)
    (hw : isAsciiStr want)
    (hnames : ∀ j (hj : j < names.size), isAsciiStr (names[j]'hj)) :
    ∀ rem idx, idx + rem = names.size →
      (do
        match ← sliceLoopAux names idx ()
          (fun n i _ => do
            if (← odinStringEqualFold n want) then do
              return LoopStep.ret i
            return LoopStep.cont ()) with
        | .ret r => return r
        | .done _ => pure ()
        return (-((1 : I64)))) = .ok (findColCiAux names want idx rem) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum
    rw [sliceLoopAux]
    have hge : ¬ (idx < names.size) := by omega
    simp [hge, findColCiAux, bind, pure]
  | succ k ih =>
    intro idx hsum
    have hlt : idx < names.size := by omega
    rw [sliceLoopAux]
    simp only [hlt, ↓reduceDIte]
    rw [equalFold_ascii_ok (names[idx]'hlt) want (hnames idx hlt) hw]
    simp only [bind, pure]
    unfold findColCiAux
    simp only [hlt, ↓reduceDIte]
    cases hmatch : equalFoldBool (names[idx]'hlt) want
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (idx + 1) (by omega)
    · simp only [↓reduceIte]

private theorem findColCiAux_bounds (names : OdinSlice OdinString) (want : OdinString)
    (hsz : (names.size : Int) ≤ i64MaxInt) :
    ∀ rem idx, idx + rem = names.size →
      let r := findColCiAux names want idx rem
      (r.toInt = -1 ∧ ∀ j (hj : j < names.size), idx ≤ j → equalFoldBool (names[j]'hj) want = false) ∨
      (idx ≤ r.toInt ∧ r.toInt < (names.size : Int) ∧
        ∃ (hr : r.toInt.toNat < names.size),
          equalFoldBool (names[r.toInt.toNat]'hr) want = true ∧
          ∀ j (hj : j < r.toInt.toNat), idx ≤ j → equalFoldBool (names[j]'(by omega)) want = false) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum
    left
    refine ⟨by unfold findColCiAux; decide, ?_⟩
    intro j hj hge; omega
  | succ k ih =>
    intro idx hsum
    have hlt : idx < names.size := by omega
    dsimp only
    unfold findColCiAux
    simp only [hlt, ↓reduceDIte]
    by_cases hmatch : equalFoldBool (names[idx]'hlt) want = true
    · simp only [hmatch, ↓reduceIte]
      right
      have hto : (Int64.ofInt (idx : Int)).toInt = (idx : Int) :=
        int64_toInt_ofInt_nat idx (by omega)
      refine ⟨by omega, by omega, ⟨by rw [hto]; simpa using hlt, ?_, ?_⟩⟩
      · simp [hto, hmatch]
      · intro j hj hge
        rw [hto] at hj
        omega
    · have hmf : equalFoldBool (names[idx]'hlt) want = false := by
        cases hc : equalFoldBool (names[idx]'hlt) want
        · rfl
        · exact absurd hc hmatch
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      rcases ih (idx + 1) (by omega) with ⟨hneg, hall⟩ | ⟨hlo, hhi, hr, hhit, hprev⟩
      · left
        refine ⟨hneg, ?_⟩
        intro j hj hge
        by_cases heq : j = idx
        · subst heq; exact hmf
        · exact hall j hj (by omega)
      · right
        refine ⟨by omega, hhi, hr, hhit, ?_⟩
        intro j hj hge
        by_cases heq : j = idx
        · subst heq; exact hmf
        · exact hprev j hj (by omega)

/-- `lake.odin:find_col_ci` is UB-free on ASCII inputs, matches `findColCiSpec`,
and returns either `-1` (when no column matches case-insensitively) or the
smallest in-bounds matching column index. -/
theorem find_col_ci_exact_and_bounds (names : OdinSlice OdinString) (want : OdinString)
    (hsz : (names.size : Int) ≤ i64MaxInt)
    (hw : isAsciiStr want)
    (hnames : ∀ j (hj : j < names.size), isAsciiStr (names[j]'hj)) :
    find_col_ci names want = .ok (findColCiSpec names want) ∧
    (let r := findColCiSpec names want
     (r.toInt = -1 ∧ ∀ j (hj : j < names.size), equalFoldBool (names[j]'hj) want = false) ∨
     (0 ≤ r.toInt ∧ r.toInt < (names.size : Int) ∧
       ∃ (hr : r.toInt.toNat < names.size),
         equalFoldBool (names[r.toInt.toNat]'hr) want = true ∧
         ∀ j (hj : j < names.size), j < r.toInt.toNat → equalFoldBool (names[j]'hj) want = false)) := by
  refine ⟨?_, ?_⟩
  · unfold find_col_ci sliceLoop findColCiSpec
    have hnot : ¬ ((names.size : Int) > i64MaxInt) := by omega
    simp only [hnot, ↓reduceIte]
    exact findColCi_loop_exact names want hw hnames names.size 0 (by omega)
  · rcases findColCiAux_bounds names want hsz names.size 0 (by omega) with ⟨hneg, hall⟩ | ⟨hlo, hhi, hr, hhit, hprev⟩
    · left
      refine ⟨hneg, fun j hj => hall j hj (Nat.zero_le j)⟩
    · right
      refine ⟨hlo, hhi, hr, hhit, fun j _ hjlt => hprev j hjlt (Nat.zero_le j)⟩

/-- `lake.odin:eval_cell_eq` is total/UB-free, matches `evalCellEqSpec`, treats
`NULL == NULL` as `true` (equality-delete semantics), rejects `BOOL == INT`,
and exhibits `INT`/`FLOAT` precision-loss non-transitivity whenever distinct
`i1 ≠ i2` round to the same `f64` (e.g. `2^53` and `2^53 + 1`). -/
theorem eval_cell_eq_exact_and_properties (a b : eval_Cell)
    (i1 i2 : I64) (s : OdinString) (bv : OdinBool) :
    eval_cell_eq a b = .ok (evalCellEqSpec a b) ∧
    eval_cell_eq nullCell nullCell = .ok true ∧
    eval_cell_eq (intCell i1) (intCell i1) = .ok true ∧
    eval_cell_eq (boolCell bv) (boolCell bv) = .ok true ∧
    eval_cell_eq (strCell s) (strCell s) = .ok true ∧
    eval_cell_eq (boolCell true) (intCell (1 : I64)) = .ok false ∧
    eval_cell_eq (boolCell false) (intCell (0 : I64)) = .ok false ∧
    (i1 ≠ i2 → (i64ToF64 i1 == i64ToF64 i1) = true → (i64ToF64 i1 == i64ToF64 i2) = true →
      eval_cell_eq (intCell i1) (floatCell (i64ToF64 i1)) = .ok true ∧
      eval_cell_eq (floatCell (i64ToF64 i1)) (intCell i2) = .ok true ∧
      eval_cell_eq (intCell i1) (intCell i2) = .ok false) := by
  have hExact : ∀ x y : eval_Cell, eval_cell_eq x y = .ok (evalCellEqSpec x y) := by
    intro x y
    unfold eval_cell_eq evalCellEqSpec
    cases x.kind <;> cases y.kind <;> simp [pure]
  refine ⟨hExact a b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hExact]; rfl
  · rw [hExact]; simp [evalCellEqSpec, intCell]
  · rw [hExact]; simp [evalCellEqSpec, boolCell]
  · rw [hExact]; simp [evalCellEqSpec, strCell]
  · rw [hExact]; rfl
  · rw [hExact]; rfl
  · intro hne hrefl hcoll
    refine ⟨?_, ?_, ?_⟩
    · rw [hExact]; simp [evalCellEqSpec, intCell, floatCell, hrefl]
    · rw [hExact]; simp [evalCellEqSpec, intCell, floatCell, hcoll]
    · rw [hExact]; simp [evalCellEqSpec, intCell, hne]

end TinyQueryVerified.Stage28IcebergProof
