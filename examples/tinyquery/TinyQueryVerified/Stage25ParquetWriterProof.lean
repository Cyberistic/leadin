import LeadinTrusted.Semantics
import TinyQueryVerified.Stage25ParquetWriterCaptured
import TinyQueryVerified.Stage25ParquetWriterSpec
import TinyQueryVerified.Stage20ThriftCoreCaptured
import TinyQueryVerified.Stage20ThriftCoreSpec
import TinyQueryVerified.Stage20ThriftCoreProof

open LeadinTrusted
open TinyQueryVerified.Stage25ParquetWriterCaptured
open TinyQueryVerified.Stage25ParquetWriterSpec

namespace TinyQueryVerified.Stage25ParquetWriterProof

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_bind_ub {α β : Type} (m : String) (f : α → Result β) :
    ((Result.ub m : Result α) >>= f) = Result.ub m := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem derefMut_some {α : Type} (a : α) :
    derefMut (some a) = Result.ok a := rfl

private theorem derefMut_none {α : Type} :
    derefMut (none : Option α) = Result.ub "nil pointer dereference" := rfl

private theorem i64_ofInt_toInt_of_range {x : Int}
    (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (Int64.ofInt x).toInt = x :=
  Int64.toInt_ofInt_of_le hlo hhi

private theorem i64_add_toInt_of_range {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64_sub_toInt_of_range {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt - b.toInt)
    (hhi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem u64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hn

private theorem i64ToU64_of_nonneg {x : I64} (hx : 0 ≤ x.toInt) :
    i64ToU64 x = UInt64.ofNat x.toInt.toNat := by
  apply UInt64.toNat_inj.mp
  have h1 : x.toUInt64.toNat = x.toBitVec.toNat := by
    rw [← UInt64.toNat_toBitVec]; rfl
  have h2 : x.toInt = x.toBitVec.toInt := rfl
  have hxlt : x.toInt < 2 ^ 63 := Int64.toInt_lt x
  have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
  rw [u64_ofNat_toNat (by omega)]
  show x.toUInt64.toNat = x.toInt.toNat
  rw [h1, h2, BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * x.toBitVec.toNat < 2 ^ 64 := by
    by_cases h : 2 * x.toBitVec.toNat < 2 ^ 64
    · exact h
    · exfalso
      have hge : x.toBitVec.toInt < 0 := by
        rw [BitVec.toInt_eq_toNat_cond]
        simp only [h, ↓reduceIte]
        have := x.toBitVec.isLt
        omega
      rw [← h2] at hge
      omega
  simp [hlt]

private theorem sliceLen_eq {α : Type} {s : Array α}
    (hsize : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  simp only [show ¬ ((s.size : Int) > i64MaxInt) by omega, ↓reduceIte]

private theorem sliceSub_eq {α : Type} {s : Array α} {lo hi : I64}
    (hlo : 0 ≤ lo.toInt) (hleh : lo.toInt ≤ hi.toInt)
    (hhi : hi.toInt.toNat ≤ s.size) :
    sliceSub s lo hi = Result.ok (s.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold sliceSub
  simp only [show ¬ (lo.toInt < 0) by omega, show ¬ (lo.toInt > hi.toInt) by omega,
    show ¬ (hi.toInt.toNat > s.size) by omega, ↓reduceIte]

private theorem sliceSub_full {α : Type} {s : Array α}
    (hsize : (s.size : Int) ≤ i64MaxInt) :
    sliceSub s (0 : I64) (Int64.ofInt (s.size : Int)) = Result.ok s := by
  have h0 : (0 : I64).toInt = 0 := by decide
  have hhi : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
  rw [sliceSub_eq (by rw [h0]; omega) (by rw [h0, hhi]; omega) (by rw [hhi]; omega)]
  have h0n : (0 : I64).toInt.toNat = 0 := by rw [h0]; rfl
  have hhin : (Int64.ofInt (s.size : Int)).toInt.toNat = s.size := by rw [hhi]; omega
  rw [h0n, hhin]
  simp [Array.extract_size]

private theorem fixedGetI64_eq {α : Type} {n : Nat} {a : Vector α n} {idx : I64}
    (h0 : 0 ≤ idx.toInt) (h : idx.toInt.toNat < n) :
    fixedGetI64 a idx = Result.ok (a[idx.toInt.toNat]'h) := by
  unfold fixedGetI64
  simp only [show ¬ (idx.toInt < 0) by omega, ↓reduceIte, h, ↓reduceDIte]

private theorem fixedSetI64_eq {α : Type} {n : Nat} {a : Vector α n} {idx : I64} {val : α}
    (h0 : 0 ≤ idx.toInt) (h : idx.toInt.toNat < n) :
    fixedSetI64 a idx val = Result.ok (a.set idx.toInt.toNat val h) := by
  unfold fixedSetI64
  simp only [show ¬ (idx.toInt < 0) by omega, ↓reduceIte, h, ↓reduceDIte]

private theorem u64Shl_ok {a b : U64} (h : b.toNat < 64) :
    u64Shl a b = Result.ok (a <<< b) := by
  unfold u64Shl
  simp only [show ¬ (b.toNat ≥ 64) by omega, ↓reduceIte]

private theorem u64Shr_ok {a b : U64} (h : b.toNat < 64) :
    u64Shr a b = Result.ok (a >>> b) := by
  unfold u64Shr
  simp only [show ¬ (b.toNat ≥ 64) by omega, ↓reduceIte]

private theorem u32Shr_ok {a b : U32} (h : b.toNat < 32) :
    u32Shr a b = Result.ok (a >>> b) := by
  unfold u32Shr
  simp only [show ¬ (b.toNat ≥ 32) by omega, ↓reduceIte]

private theorem i64Shl_ok {a b : I64} (h0 : 0 ≤ b.toInt) (h : b.toInt < 64) :
    i64Shl a b = Result.ok (a <<< Int64.ofInt b.toInt) := by
  unfold i64Shl
  have hc : (decide (b.toInt < 0) || decide (b.toInt ≥ 64)) = false := by
    simp [show ¬ (b.toInt < 0) by omega, show ¬ (b.toInt ≥ 64) by omega]
  simp [hc]

private theorem i64Shr_ok {a b : I64} (h0 : 0 ≤ b.toInt) (h : b.toInt < 64) :
    i64Shr a b = Result.ok (a >>> Int64.ofInt b.toInt) := by
  unfold i64Shr
  have hc : (decide (b.toInt < 0) || decide (b.toInt ≥ 64)) = false := by
    simp [show ¬ (b.toInt < 0) by omega, show ¬ (b.toInt ≥ 64) by omega]
  simp [hc]

private theorem i32Shl_ok {a b : I32} (h0 : 0 ≤ b.toInt) (h : b.toInt < 32) :
    i32Shl a b = Result.ok (a <<< Int32.ofInt b.toInt) := by
  unfold i32Shl
  have hc : (decide (b.toInt < 0) || decide (b.toInt ≥ 32)) = false := by
    simp [show ¬ (b.toInt < 0) by omega, show ¬ (b.toInt ≥ 32) by omega]
  simp [hc]

private theorem array_push_eq_append_singleton {α : Type} (xs : Array α) (x : α) :
    xs.push x = xs ++ #[x] := by
  simp [Array.append_singleton]

private theorem array_toArray_cons {α : Type} (x : α) (xs : List α) :
    (x :: xs).toArray = #[x] ++ xs.toArray := by
  apply Array.toList_inj.mp
  simp

private theorem array_push4 {α : Type} (buf : Array α) (a b c d : α) :
    (((buf.push a).push b).push c).push d = buf ++ #[a, b, c, d] := by
  apply Array.toList_inj.mp
  simp [List.append_assoc]

private theorem array_push8 {α : Type} (buf : Array α) (a b c d e f g h : α) :
    (((((((buf.push a).push b).push c).push d).push e).push f).push g).push h =
      buf ++ #[a, b, c, d, e, f, g, h] := by
  apply Array.toList_inj.mp
  simp [List.append_assoc]

-- Bridge between Stage25ParquetWriterSpec and Stage20ThriftCoreSpec (used in proofs only)
private theorem encodeVarintAux_eq_stage20 : ∀ (k : Nat) (u : U64),
    encodeVarintAux k u = TinyQueryVerified.Stage20ThriftCoreSpec.encodeVarintAux k u
  | 0, _ => rfl
  | k + 1, u => by
    unfold encodeVarintAux TinyQueryVerified.Stage20ThriftCoreSpec.encodeVarintAux
    by_cases h : (u >>> (7 : U64)) == (0 : U64)
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [encodeVarintAux_eq_stage20 k]

private theorem encodeVarintSpec_eq_stage20 (u : U64) :
    encodeVarintSpec u = TinyQueryVerified.Stage20ThriftCoreSpec.encodeVarint u := by
  unfold encodeVarintSpec TinyQueryVerified.Stage20ThriftCoreSpec.encodeVarint
  rw [encodeVarintAux_eq_stage20]

private theorem zigzagEncodeSpec_eq_stage20 (x : I64) :
    zigzagEncodeSpec x = TinyQueryVerified.Stage20ThriftCoreSpec.zigzagEncode x := rfl

private theorem encodeBinarySpec_eq_stage20 (s : OdinString) :
    encodeBinarySpec s = TinyQueryVerified.Stage20ThriftCoreSpec.encodeBinary s := by
  unfold encodeBinarySpec TinyQueryVerified.Stage20ThriftCoreSpec.encodeBinary
  rw [encodeVarintSpec_eq_stage20]

-- Fast bit-level byte-slice extraction lemmas (zero `bv_decide`, instant in both kernels)
private theorem u32_byte_slice_testBit (n : U32) (k : U32) (hk : k.toNat < 32) (i : Nat) (hi : i < 32) :
    (((n >>> k).toUInt8.toUInt32 <<< k).toNat).testBit i =
      (decide (k.toNat ≤ i) && decide (i < k.toNat + 8) && n.toNat.testBit i) := by
  have hk32 : k.toNat % 32 = k.toNat := Nat.mod_eq_of_lt hk
  have h1 : ((n >>> k).toUInt8.toUInt32 <<< k).toNat =
      (((n.toNat >>> k.toNat) % 2 ^ 8) <<< k.toNat) % 2 ^ 32 := by
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8,
        UInt32.toNat_shiftRight, hk32]
  rw [h1, Nat.testBit_mod_two_pow, show decide (i < 32) = true from decide_eq_true hi, Bool.true_and,
      Nat.testBit_shiftLeft]
  by_cases hge : k.toNat ≤ i
  · simp only [hge, decide_true, Bool.true_and]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have hadd : k.toNat + (i - k.toNat) = i := by omega
    rw [hadd]
    by_cases hlt : i - k.toNat < 8
    · have hlt2 : i < k.toNat + 8 := by omega
      simp [hlt, hlt2]
    · have hlt2 : ¬ (i < k.toNat + 8) := by omega
      simp [hlt, hlt2]
  · simp [hge]

private theorem u64_byte_slice_testBit (v : U64) (k : U64) (hk : k.toNat < 64) (i : Nat) (hi : i < 64) :
    (((v >>> k).toUInt8.toUInt64 <<< k).toNat).testBit i =
      (decide (k.toNat ≤ i) && decide (i < k.toNat + 8) && v.toNat.testBit i) := by
  have hk64 : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt hk
  have h1 : ((v >>> k).toUInt8.toUInt64 <<< k).toNat =
      (((v.toNat >>> k.toNat) % 2 ^ 8) <<< k.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8,
        UInt64.toNat_shiftRight, hk64]
  rw [h1, Nat.testBit_mod_two_pow, show decide (i < 64) = true from decide_eq_true hi, Bool.true_and,
      Nat.testBit_shiftLeft]
  by_cases hge : k.toNat ≤ i
  · simp only [hge, decide_true, Bool.true_and]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have hadd : k.toNat + (i - k.toNat) = i := by omega
    rw [hadd]
    by_cases hlt : i - k.toNat < 8
    · have hlt2 : i < k.toNat + 8 := by omega
      simp [hlt, hlt2]
    · have hlt2 : ¬ (i < k.toNat + 8) := by omega
      simp [hlt, hlt2]
  · simp [hge]

private theorem u32_le_reconstruct (n : U32) :
    decodeU32LE n.toUInt8 (n >>> 8).toUInt8 (n >>> 16).toUInt8 (n >>> 24).toUInt8 = n := by
  unfold decodeU32LE
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · have h0 : (n.toUInt8.toUInt32).toNat.testBit i = (decide (i < 8) && n.toNat.testBit i) := by
      rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, Nat.testBit_mod_two_pow]
    rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or,
        Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h0,
        u32_byte_slice_testBit n 8 (by decide) i hi,
        u32_byte_slice_testBit n 16 (by decide) i hi,
        u32_byte_slice_testBit n 24 (by decide) i hi]
    have h8  : (8  : U32).toNat = 8  := rfl
    have h16 : (16 : U32).toNat = 16 := rfl
    have h24 : (24 : U32).toNat = 24 := rfl
    rw [h8, h16, h24]
    by_cases c1 : i < 8
    · simp only [c1, decide_true, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega,
        show ¬ (24 ≤ i) by omega, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]
    · by_cases c2 : i < 16
      · simp only [c1, show 8 ≤ i by omega, show i < 8 + 8 by omega, show ¬ (16 ≤ i) by omega,
          show ¬ (24 ≤ i) by omega, decide_true, decide_false, Bool.true_and, Bool.false_and,
          Bool.false_or, Bool.or_false]
      · by_cases c3 : i < 24
        · simp only [c1, show ¬ (i < 8 + 8) by omega, show 16 ≤ i by omega, show i < 16 + 8 by omega,
            show ¬ (24 ≤ i) by omega, decide_true, decide_false, Bool.true_and, Bool.false_and,
            Bool.and_false, Bool.false_or, Bool.or_false]
        · simp only [c1, show ¬ (i < 8 + 8) by omega, show ¬ (i < 16 + 8) by omega,
            show 24 ≤ i by omega, show i < 24 + 8 by omega, decide_true, decide_false,
            Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_or]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))]

private theorem u64_le_reconstruct (v : U64) :
    decodeU64LE v.toUInt8 (v >>> 8).toUInt8 (v >>> 16).toUInt8 (v >>> 24).toUInt8
      (v >>> 32).toUInt8 (v >>> 40).toUInt8 (v >>> 48).toUInt8 (v >>> 56).toUInt8 = v := by
  unfold decodeU64LE
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · have h0 : (v.toUInt8.toUInt64).toNat.testBit i = (decide (i < 8) && v.toNat.testBit i) := by
      rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow]
    simp only [UInt64.toNat_or, Nat.testBit_or]
    rw [h0,
        u64_byte_slice_testBit v 8 (by decide) i hi,
        u64_byte_slice_testBit v 16 (by decide) i hi,
        u64_byte_slice_testBit v 24 (by decide) i hi,
        u64_byte_slice_testBit v 32 (by decide) i hi,
        u64_byte_slice_testBit v 40 (by decide) i hi,
        u64_byte_slice_testBit v 48 (by decide) i hi,
        u64_byte_slice_testBit v 56 (by decide) i hi]
    have h8  : (8  : U64).toNat = 8  := rfl
    have h16 : (16 : U64).toNat = 16 := rfl
    have h24 : (24 : U64).toNat = 24 := rfl
    have h32 : (32 : U64).toNat = 32 := rfl
    have h40 : (40 : U64).toNat = 40 := rfl
    have h48 : (48 : U64).toNat = 48 := rfl
    have h56 : (56 : U64).toNat = 56 := rfl
    rw [h8, h16, h24, h32, h40, h48, h56]
    by_cases c1 : i < 8
    · simp only [c1, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
        show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]
    · by_cases c2 : i < 16
      · simp only [c1, show 8 ≤ i by omega, show i < 8 + 8 by omega, show ¬ (16 ≤ i) by omega,
          show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega,
          show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega,
          decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false]
      · by_cases c3 : i < 24
        · simp only [c1, show ¬ (i < 8 + 8) by omega, show 16 ≤ i by omega, show i < 16 + 8 by omega,
            show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega,
            show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega,
            decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false]
        · by_cases c4 : i < 32
          · simp only [c1, show ¬ (i < 8 + 8) by omega, show ¬ (i < 16 + 8) by omega,
              show 24 ≤ i by omega, show i < 24 + 8 by omega, show ¬ (32 ≤ i) by omega,
              show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega,
              decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false]
          · by_cases c5 : i < 40
            · simp only [c1, show ¬ (i < 8 + 8) by omega, show ¬ (i < 16 + 8) by omega,
                show ¬ (i < 24 + 8) by omega, show 32 ≤ i by omega, show i < 32 + 8 by omega,
                show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega,
                decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false]
            · by_cases c6 : i < 48
              · simp only [c1, show ¬ (i < 8 + 8) by omega, show ¬ (i < 16 + 8) by omega,
                  show ¬ (i < 24 + 8) by omega, show ¬ (i < 32 + 8) by omega,
                  show 40 ≤ i by omega, show i < 40 + 8 by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega,
                  decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false]
              · by_cases c7 : i < 56
                · simp only [c1, show ¬ (i < 8 + 8) by omega, show ¬ (i < 16 + 8) by omega,
                    show ¬ (i < 24 + 8) by omega, show ¬ (i < 32 + 8) by omega, show ¬ (i < 40 + 8) by omega,
                    show 48 ≤ i by omega, show i < 48 + 8 by omega, show ¬ (56 ≤ i) by omega,
                    decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false]
                · simp only [c1, show ¬ (i < 8 + 8) by omega, show ¬ (i < 16 + 8) by omega,
                    show ¬ (i < 24 + 8) by omega, show ¬ (i < 32 + 8) by omega, show ¬ (i < 40 + 8) by omega,
                    show ¬ (i < 48 + 8) by omega, show 56 ≤ i by omega, show i < 56 + 8 by omega,
                    decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_or]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))]

-- =========================================================================
-- Group A: Core Writer Init, Byte Append, & Little-Endian Encoders
-- =========================================================================

/-- Theorem 1: `cwriter` initializes a valid `CWriter` with empty buffer, zeroed 32-slot
    field-ID stack, and `depth = 1`. -/
theorem cwriter_init_exact :
    ∃ w : CWriter,
      cwriter = Result.ok w ∧
      validWriter w ∧
      w.data = #[] ∧
      w.depth = (1 : I64) ∧
      w.last = Vector.replicate 32 (0 : I32) := by
  refine ⟨{ depth := (1 : I64) }, rfl, ?_, rfl, rfl, rfl⟩
  have h1 : (1 : I64).toInt = 1 := by decide
  exact ⟨by show 1 ≤ (1 : I64).toInt; rw [h1]; omega,
         by show (1 : I64).toInt ≤ 32; rw [h1]; omega⟩

/-- Theorem 2: `w_byte` traps with nil-pointer UB on `none` and appends exactly one byte
    on `some w`, preserving `last`, `depth`, and `validWriter`. -/
theorem w_byte_exact_and_nil_ub (w : CWriter) (b : U8) :
    w_byte none b = Result.ub "nil pointer dereference" ∧
    w_byte (some w) b = Result.ok (some { w with data := w.data.push b }) ∧
    (validWriter w → validWriter { w with data := w.data.push b }) := by
  refine ⟨rfl, rfl, fun hv => hv⟩

/-- Theorem 3: `w_u32le` traps on `none`, appends the exact 4 little-endian bytes of `n`,
    and is universally invertible by `decodeU32LE` for ALL `n : U32`. -/
theorem w_u32le_exact_and_roundtrip (buf : OdinSlice U8) (n : U32) :
    w_u32le none n = Result.ub "nil pointer dereference" ∧
    w_u32le (some buf) n = Result.ok (some (buf ++ encodeU32LE n)) ∧
    decodeU32LE n.toUInt8 (n >>> 8).toUInt8 (n >>> 16).toUInt8 (n >>> 24).toUInt8 = n := by
  have hs8  : u32Shr n (8 : U32)  = Result.ok (n >>> 8)  := u32Shr_ok (by decide)
  have hs16 : u32Shr n (16 : U32) = Result.ok (n >>> 16) := u32Shr_ok (by decide)
  have hs24 : u32Shr n (24 : U32) = Result.ok (n >>> 24) := u32Shr_ok (by decide)
  refine ⟨?_, ?_, u32_le_reconstruct n⟩
  · unfold w_u32le
    simp only [hs8, hs16, hs24, result_bind_ok, derefMut_none, result_bind_ub]
  · unfold w_u32le encodeU32LE
    simp only [hs8, hs16, hs24, result_bind_ok, derefMut_some, result_pure, u32ToU8]
    rw [array_push4]

/-- Theorem 4: `w_u64le` traps on `none`, appends the exact 8 little-endian bytes of `v`
    via its 8-step `rangeLoop`, and is universally invertible by `decodeU64LE` for ALL `v : U64`. -/
theorem w_u64le_exact_and_roundtrip (buf : OdinSlice U8) (v : U64) :
    w_u64le none v = Result.ub "nil pointer dereference" ∧
    w_u64le (some buf) v = Result.ok (some (buf ++ encodeU64LE v)) ∧
    decodeU64LE v.toUInt8 (v >>> 8).toUInt8 (v >>> 16).toUInt8 (v >>> 24).toUInt8
      (v >>> 32).toUInt8 (v >>> 40).toUInt8 (v >>> 48).toUInt8 (v >>> 56).toUInt8 = v := by
  have hs0 : u64Shr v (i64ToU64 ((8 : I64) * Int64.ofInt 0)) = Result.ok v := by
    rw [u64Shr_ok (by decide)]
    apply congrArg Result.ok
    have h0 : i64ToU64 ((8 : I64) * Int64.ofInt 0) = (0 : U64) := by decide
    rw [h0]
    apply UInt64.toNat_inj.mp
    simp
  have hs8  : u64Shr v (i64ToU64 ((8 : I64) * Int64.ofInt 1)) = Result.ok (v >>> 8) := by
    rw [u64Shr_ok (by decide)]; rfl
  have hs16 : u64Shr v (i64ToU64 ((8 : I64) * Int64.ofInt 2)) = Result.ok (v >>> 16) := by
    rw [u64Shr_ok (by decide)]; rfl
  have hs24 : u64Shr v (i64ToU64 ((8 : I64) * Int64.ofInt 3)) = Result.ok (v >>> 24) := by
    rw [u64Shr_ok (by decide)]; rfl
  have hs32 : u64Shr v (i64ToU64 ((8 : I64) * Int64.ofInt 4)) = Result.ok (v >>> 32) := by
    rw [u64Shr_ok (by decide)]; rfl
  have hs40 : u64Shr v (i64ToU64 ((8 : I64) * Int64.ofInt 5)) = Result.ok (v >>> 40) := by
    rw [u64Shr_ok (by decide)]; rfl
  have hs48 : u64Shr v (i64ToU64 ((8 : I64) * Int64.ofInt 6)) = Result.ok (v >>> 48) := by
    rw [u64Shr_ok (by decide)]; rfl
  have hs56 : u64Shr v (i64ToU64 ((8 : I64) * Int64.ofInt 7)) = Result.ok (v >>> 56) := by
    rw [u64Shr_ok (by decide)]; rfl
  have hrange : ∀ (init : Option (OdinSlice U8)) (f : I64 → Option (OdinSlice U8) → Result (LoopStep (Option (OdinSlice U8)) (Option (OdinSlice U8)))),
      rangeLoop (0 : I64) (8 : I64) init f = rangeLoopNat 0 8 init f := by
    intro init f
    unfold rangeLoop
    simp only [show (0 : I64).toInt = 0 by decide, show (8 : I64).toInt = 8 by decide,
      show (0 : Int) < 8 by decide, ↓reduceIte, show ((8 : Int) - 0).toNat = 8 by decide]
  refine ⟨?_, ?_, u64_le_reconstruct v⟩
  · unfold w_u64le; dsimp only
    rw [hrange]
    simp only [rangeLoopNat, hs0, result_bind_ok, derefMut_none, result_bind_ub]
  · unfold w_u64le; dsimp only
    rw [hrange]
    simp only [rangeLoopNat,
      show (0 : Int) + 1 = 1 by decide,
      show (1 : Int) + 1 = 2 by decide,
      show (2 : Int) + 1 = 3 by decide,
      show (3 : Int) + 1 = 4 by decide,
      show (4 : Int) + 1 = 5 by decide,
      show (5 : Int) + 1 = 6 by decide,
      show (6 : Int) + 1 = 7 by decide,
      hs0, hs8, hs16, hs24, hs32, hs40, hs48, hs56,
      result_bind_ok, derefMut_some, result_pure, u64ToU8]
    unfold encodeU64LE
    rw [array_push8]

-- =========================================================================
-- Group B: Varint, ZigZag, & Binary Value Exact Encoding
-- =========================================================================

private def wVarintCond : ((Option CWriter) × U64) → Result Bool :=
  fun (__cst_15 : ((Option CWriter) × U64)) => do
    let (__cst_15_w, __cst_15_x) := __cst_15
    let _w : (Option CWriter) := __cst_15_w
    let _x : U64 := __cst_15_x
    pure (true)

private def wVarintBody : ((Option CWriter) × U64) → Result (LoopStep ((Option CWriter) × U64) (Option CWriter)) :=
  fun (__bst_16 : ((Option CWriter) × U64)) => do
    let (__bst_16_w, __bst_16_x) := __bst_16
    let mut w : (Option CWriter) := __bst_16_w
    let mut x : U64 := __bst_16_x
    let __init_17 : U8 := (u64ToU8 ((x &&& (127 : U64))))
    let mut b : U8 := __init_17
    let __asgn_18 : U64 := (7 : U64)
    let __upd_19 : U64 := (← u64Shr (x) (__asgn_18))
    x := __upd_19
    if (x != (0 : U64)) then do
      let __asgn_20 : U8 := (128 : U8)
      let __upd_21 : U8 := (b ||| __asgn_20)
      b := __upd_21
    let __mupd_22 := (← w_byte (w) (b))
    w := __mupd_22
    if (x == (0 : U64)) then do
      return LoopStep.brk (w, x)
    return LoopStep.cont (w, x)

private theorem w_varint_eq_while (fuel : Nat) (w : Option CWriter) (v : U64) :
    w_varint fuel w v = (do
      match ← whileLoop fuel wVarintCond wVarintBody (w, v) with
      | .ret r => return r
      | .done d => return d.1) := rfl

private theorem while_w_varint_exact :
    ∀ (k fuel : Nat) (w : CWriter) (x : U64),
      1 ≤ k → k ≤ fuel →
      x.toNat < 2 ^ (7 * k) →
      whileLoop fuel wVarintCond wVarintBody (some w, x) =
        Result.ok (LoopOut.done (some { w with data := w.data ++ (encodeVarintAux k x).toArray }, (0 : U64))) := by
  intro k
  induction k with
  | zero => intro _ _ _ hk; omega
  | succ k' ih =>
    intro fuel w x _ hfuel hx
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hshr7 : u64Shr x (7 : U64) = Result.ok (x >>> (7 : U64)) := u64Shr_ok (by decide)
      by_cases hzero : (x >>> (7 : U64)) == (0 : U64)
      · have hne : ((x >>> (7 : U64)) != (0 : U64)) = false := by simp [bne, hzero]
        have hxeq : x >>> (7 : U64) = (0 : U64) := beq_iff_eq.mp hzero
        have hbody : wVarintBody (some w, x) =
            Result.ok (LoopStep.brk (some { w with data := w.data.push (u64ToU8 (x &&& (127 : U64))) }, (0 : U64))) := by
          unfold wVarintBody
          simp only [hshr7, result_bind_ok, hne, Bool.false_eq_true, ↓reduceIte,
            w_byte, derefMut_some, hzero, result_pure]
          rw [hxeq]
        simp only [whileLoop, wVarintCond, result_bind_ok, result_pure, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hbody]
        unfold encodeVarintAux
        simp only [hzero, ↓reduceIte, u64ToU8]
        have hpush : w.data.push (x &&& (127 : U64)).toUInt8 = w.data ++ [(x &&& (127 : U64)).toUInt8].toArray :=
          array_push_eq_append_singleton _ _
        rw [hpush]
      · have hne : ((x >>> (7 : U64)) != (0 : U64)) = true := by simp [bne, hzero]
        have hxne : x >>> (7 : U64) ≠ (0 : U64) := fun h => hzero (beq_iff_eq.mpr h)
        have hk'_pos : 1 ≤ k' := by
          cases k' with
          | zero =>
            exfalso
            have hxlt : x.toNat < 128 := by simpa using hx
            have h0 : x >>> (7 : U64) = (0 : U64) := UInt64.toNat_inj.mp (by
              rw [UInt64.toNat_shiftRight, show (7 : U64).toNat = 7 from rfl,
                  Nat.shiftRight_eq_div_pow]
              exact Nat.div_eq_of_lt hxlt)
            exact hxne h0
          | succ _ => omega
        have hx'_lt : (x >>> (7 : U64)).toNat < 2 ^ (7 * k') := by
          rw [UInt64.toNat_shiftRight, show (7 : U64).toNat = 7 from rfl, Nat.shiftRight_eq_div_pow]
          have hexp : 7 * (k' + 1) = 7 * k' + 7 := by omega
          rw [hexp, Nat.pow_add] at hx
          exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hx
        let b1 : U8 := (u64ToU8 (x &&& (127 : U64))) ||| (128 : U8)
        let w1 : CWriter := { w with data := w.data.push b1 }
        have hbody : wVarintBody (some w, x) =
            Result.ok (LoopStep.cont (some w1, x >>> (7 : U64))) := by
          unfold wVarintBody
          simp only [hshr7, result_bind_ok, hne, ↓reduceIte,
            w_byte, derefMut_some, hzero, Bool.false_eq_true, result_pure, b1, w1]
        have hrec := ih fuel' w1 (x >>> (7 : U64)) hk'_pos (by omega) hx'_lt
        simp only [whileLoop, wVarintCond, result_bind_ok, result_pure, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hbody, hrec]
        have henc : encodeVarintAux (k' + 1) x =
            b1 :: encodeVarintAux k' (x >>> (7 : U64)) := by
          show (if (x >>> (7 : U64)) == (0 : U64) then [(x &&& (127 : U64)).toUInt8]
                else ((x &&& (127 : U64)).toUInt8 ||| (128 : U8)) :: encodeVarintAux k' (x >>> (7 : U64))) = _
          simp [hzero, b1, u64ToU8]
        rw [henc]
        have hjoin : w1.data ++ (encodeVarintAux k' (x >>> (7 : U64))).toArray =
            w.data ++ (b1 :: encodeVarintAux k' (x >>> (7 : U64))).toArray := by
          apply Array.toList_inj.mp
          simp [w1]
        rw [hjoin]

private theorem encodeVarintAux_len_bounds : ∀ (k : Nat) (u : U64),
    1 ≤ k →
    1 ≤ (encodeVarintAux k u).length ∧ (encodeVarintAux k u).length ≤ k := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k' ih =>
    intro u _
    unfold encodeVarintAux
    by_cases h : (u >>> (7 : U64)) == (0 : U64)
    · simp only [h, ↓reduceIte, List.length_singleton]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      cases k' with
      | zero => simp [encodeVarintAux]
      | succ k'' =>
        have ⟨hlo, hhi⟩ := ih (u >>> (7 : U64)) (by omega)
        omega

private theorem encodeVarintSpec_size_bounds (u : U64) :
    1 ≤ (encodeVarintSpec u).size ∧ (encodeVarintSpec u).size ≤ 10 := by
  unfold encodeVarintSpec
  simpa using encodeVarintAux_len_bounds 10 u (by omega)

/-- Theorem 5: `w_varint` traps on `none`, and for ALL `v : U64` and `fuel ≥ 10` appends
    the exact 1..10 byte LEB128 encoding `encodeVarintSpec v` while preserving `last` and `depth`. -/
theorem w_varint_exact (w : CWriter) (v : U64) (fuel : Nat) (hfuel : 10 ≤ fuel) :
    w_varint fuel none v = Result.ub "nil pointer dereference" ∧
    w_varint fuel (some w) v = Result.ok (some { w with data := w.data ++ encodeVarintSpec v }) ∧
    1 ≤ (encodeVarintSpec v).size ∧ (encodeVarintSpec v).size ≤ 10 := by
  refine ⟨?_, ?_, encodeVarintSpec_size_bounds v⟩
  · cases fuel with
    | zero => omega
    | succ fuel' =>
      have hshr7 : u64Shr v (7 : U64) = Result.ok (v >>> (7 : U64)) := u64Shr_ok (by decide)
      rw [w_varint_eq_while]
      simp only [whileLoop, wVarintCond, result_bind_ok, result_pure, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      unfold wVarintBody
      by_cases hne : (v >>> (7 : U64)) != (0 : U64)
      · simp only [hshr7, result_bind_ok, hne, ↓reduceIte, w_byte, derefMut_none, result_bind_ub]
      · simp only [hshr7, result_bind_ok, hne, Bool.false_eq_true, ↓reduceIte, w_byte, derefMut_none, result_bind_ub]
  · have hv : v.toNat < 2 ^ (7 * 10) := by
      have hlt := UInt64.toNat_lt v
      have hpow : (2 : Nat) ^ 64 < 2 ^ (7 * 10) := by decide
      omega
    have hwh := while_w_varint_exact 10 fuel w v (by omega) hfuel hv
    rw [w_varint_eq_while, hwh]
    rfl

/-- Theorem 6: `w_varint` exact boundary values (`0`, `1..127` single-byte fast path, `128` 2-byte
    boundary, and `UInt64.max` 10-byte max). -/
theorem w_varint_1byte_and_bounds (w : CWriter) (fuel : Nat) (hfuel : 10 ≤ fuel) :
    (∀ v : U64, v.toNat < 128 →
      w_varint fuel (some w) v = Result.ok (some { w with data := w.data ++ #[v.toUInt8] })) ∧
    w_varint fuel (some w) (0 : U64) = Result.ok (some { w with data := w.data ++ #[(0 : U8)] }) ∧
    w_varint fuel (some w) (128 : U64) = Result.ok (some { w with data := w.data ++ #[0x80, 0x01] }) ∧
    w_varint fuel (some w) (0xffffffffffffffff : U64) =
      Result.ok (some { w with data := w.data ++ #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01] }) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [(w_varint_exact w v fuel hfuel).2.1]
    have hshr0 : v >>> (7 : U64) = (0 : U64) := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_shiftRight, show (7 : U64).toNat = 7 from rfl, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt hv)
    have hbeq : ((v >>> (7 : U64)) == (0 : U64)) = true := beq_iff_eq.mpr hshr0
    have hlo : (v &&& (127 : U64)).toUInt8 = v.toUInt8 := by
      apply UInt8.toNat_inj.mp
      have hm : (v &&& (127 : U64)).toNat = v.toNat % 128 := by
        rw [UInt64.toNat_and, show (127 : U64).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, hm, Nat.mod_eq_of_lt hv]
    unfold encodeVarintSpec encodeVarintAux
    simp only [hbeq, ↓reduceIte, hlo]
  · rw [(w_varint_exact w 0 fuel hfuel).2.1]
    have : encodeVarintSpec (0 : U64) = #[(0 : U8)] := by decide
    rw [this]
  · rw [(w_varint_exact w 128 fuel hfuel).2.1]
    have : encodeVarintSpec (128 : U64) = #[0x80, 0x01] := by decide
    rw [this]
  · rw [(w_varint_exact w 0xffffffffffffffff fuel hfuel).2.1]
    have : encodeVarintSpec (0xffffffffffffffff : U64) =
        #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01] := by decide
    rw [this]

private theorem bv64_get63_eq_msb (x : BitVec 64) : x[63] = x.msb := by
  rw [BitVec.msb, BitVec.getMsbD]
  simp [BitVec.getLsbD, BitVec.getElem_eq_testBit_toNat]

private theorem odin_zigzag_eq_spec (v : I64) :
    ((i64ToU64 v <<< (1 : U64)) ^^^ i64ToU64 (v >>> (63 : I64))) = zigzagEncodeSpec v := by
  have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
  have hvlo : -(2 ^ 63 : Int) ≤ v.toInt := Int64.le_toInt v
  have hvhi : v.toInt < 2 ^ 63 := Int64.toInt_lt v
  unfold zigzagEncodeSpec
  by_cases hge : v.toInt ≥ 0
  · simp only [hge, ↓reduceIte]
    have hmsb : v.toBitVec.msb = false := by
      have h1 : v.toInt = v.toBitVec.toInt := rfl
      rw [BitVec.toInt_eq_msb_cond] at h1
      cases hm : v.toBitVec.msb
      · rfl
      · exfalso
        rw [hm] at h1
        have := v.toBitVec.isLt
        simp at h1
        omega
    have hshr0 : v >>> (63 : I64) = (0 : I64) := by
      apply Int64.toBitVec_inj.mp
      change BitVec.sshiftRight v.toBitVec 63 = (0 : BitVec 64)
      apply BitVec.eq_of_getElem_eq
      intro i hi
      rw [BitVec.getElem_sshiftRight]
      by_cases hlt : 63 + i < 64
      · have hi0 : i = 0 := by omega
        subst hi0
        simp [bv64_get63_eq_msb, hmsb]
      · simp [hlt, hmsb]
    have hu : i64ToU64 v = UInt64.ofNat v.toInt.toNat := i64ToU64_of_nonneg (by omega)
    rw [hshr0, show i64ToU64 (0 : I64) = (0 : U64) from rfl, UInt64.xor_zero, hu]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, show (1 : U64).toNat = 1 from rfl,
        u64_ofNat_toNat (by omega), u64_ofNat_toNat (by omega)]
    rw [Nat.shiftLeft_eq]
    have : v.toInt.toNat * 2 ^ 1 = 2 * v.toInt.toNat := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · simp only [hge, ↓reduceIte]
    have hmsb : v.toBitVec.msb = true := by
      have h1 : v.toInt = v.toBitVec.toInt := rfl
      rw [BitVec.toInt_eq_msb_cond] at h1
      cases hm : v.toBitVec.msb
      · exfalso
        rw [hm] at h1
        simp at h1
        omega
      · rfl
    have hshrNeg1 : v >>> (63 : I64) = (-1 : I64) := by
      apply Int64.toBitVec_inj.mp
      change BitVec.sshiftRight v.toBitVec 63 = BitVec.allOnes 64
      apply BitVec.eq_of_getElem_eq
      intro i hi
      rw [BitVec.getElem_sshiftRight, BitVec.getElem_allOnes]
      by_cases hlt : 63 + i < 64
      · have hi0 : i = 0 := by omega
        subst hi0
        simp [bv64_get63_eq_msb, hmsb]
      · simp [hlt, hmsb]
    have hneg1u : i64ToU64 (-1 : I64) = (0xffffffffffffffff : U64) := by decide
    have hv_nat : (i64ToU64 v).toNat = 2 ^ 64 - (-v.toInt).toNat := by
      have h1 : (i64ToU64 v).toNat = v.toBitVec.toNat := by
        rw [← UInt64.toNat_toBitVec]; rfl
      have h2 : v.toInt = v.toBitVec.toInt := rfl
      rw [h1]
      rw [BitVec.toInt_eq_msb_cond, hmsb] at h2
      simp at h2
      omega
    rw [hshrNeg1, hneg1u]
    apply UInt64.toNat_inj.mp
    have hxall : ∀ a : U64, (a ^^^ (0xffffffffffffffff : U64)).toNat = 2 ^ 64 - 1 - a.toNat := by
      intro a
      have hbv : (a ^^^ (0xffffffffffffffff : U64)).toBitVec = ~~~a.toBitVec := by
        rw [UInt64.toBitVec_xor]
        change a.toBitVec ^^^ BitVec.allOnes 64 = ~~~a.toBitVec
        exact BitVec.xor_allOnes
      rw [← UInt64.toNat_toBitVec, hbv, BitVec.toNat_not, UInt64.toNat_toBitVec]
    rw [hxall, UInt64.toNat_shiftLeft, show (1 : U64).toNat = 1 from rfl,
        hv_nat, u64_ofNat_toNat (by omega), Nat.shiftLeft_eq]
    have hmul : (2 ^ 64 - (-v.toInt).toNat) * 2 ^ 1 = 2 ^ 64 + (2 ^ 64 - 2 * (-v.toInt).toNat) := by omega
    rw [hmul, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Theorem 7: `w_zigzag` traps on `none`, and for ALL `v : I64` (including `i64MinInt` and
    `i64MaxInt`) encodes `v` with the exact canonical ZigZag bijection followed by LEB128 varint. -/
theorem w_zigzag_exact (w : CWriter) (v : I64) (fuel : Nat) (hfuel : 10 ≤ fuel) :
    w_zigzag fuel none v = Result.ub "nil pointer dereference" ∧
    w_zigzag fuel (some w) v = Result.ok (some { w with data := w.data ++ encodeVarintSpec (zigzagEncodeSpec v) }) := by
  have hshl : u64Shl (i64ToU64 v) (1 : U64) = Result.ok (i64ToU64 v <<< (1 : U64)) :=
    u64Shl_ok (by decide)
  have hshr : i64Shr v (63 : I64) = Result.ok (v >>> (63 : I64)) := by
    rw [i64Shr_ok (by decide) (by decide)]
    rfl
  constructor
  · unfold w_zigzag
    simp only [hshl, hshr, result_bind_ok, odin_zigzag_eq_spec,
      (w_varint_exact w (zigzagEncodeSpec v) fuel hfuel).1, result_bind_ub]
  · unfold w_zigzag
    simp only [hshl, hshr, result_bind_ok, odin_zigzag_eq_spec,
      (w_varint_exact w (zigzagEncodeSpec v) fuel hfuel).2.1, result_pure]

/-- Theorem 8: `w_binary_value` traps on `none`, and for ALL `s : OdinString` fitting in `i64MaxInt`
    appends the exact length-prefixed binary encoding `encodeBinarySpec s`. -/
theorem w_binary_value_exact (w : CWriter) (s : OdinString) (fuel : Nat)
    (hfuel : 10 ≤ fuel) (hsize : (s.size : Int) ≤ i64MaxInt) :
    w_binary_value fuel none s = Result.ub "nil pointer dereference" ∧
    w_binary_value fuel (some w) s = Result.ok (some { w with data := w.data ++ encodeBinarySpec s }) := by
  have hlen := sliceLen_eq hsize
  have hlenInt : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
  have hu : i64ToU64 (Int64.ofInt (s.size : Int)) = UInt64.ofNat s.size := by
    rw [i64ToU64_of_nonneg (by rw [hlenInt]; omega), hlenInt]
    simp
  constructor
  · unfold w_binary_value
    simp only [hlen, result_bind_ok, hu, (w_varint_exact w (UInt64.ofNat s.size) fuel hfuel).1, result_bind_ub]
  · unfold w_binary_value encodeBinarySpec
    simp only [hlen, result_bind_ok, hu, (w_varint_exact w (UInt64.ofNat s.size) fuel hfuel).2.1,
      derefMut_some, result_pure]
    congr 2
    simp [Array.append_assoc]

-- =========================================================================
-- Group C: CROWN JEWEL — Cross-Module Odin-to-Odin Round-Trip Theorems
--          (`Stage25ParquetWriterCaptured.w_*` ↔ `Stage20ThriftCoreCaptured.read_*`)
-- =========================================================================

/-- Theorem 9 (Cross-Module Framed Varint Round-Trip): Writing ANY `v : U64` with
    unmodified `writer.odin:w_varint` after arbitrary `prefixBytes` and before arbitrary `rest`,
    then reading with unmodified `thrift.odin:read_varint`, recovers `v` verbatim with `err = .None`
    and exact cursor advancement. -/
theorem cross_module_varint_roundtrip (v : U64) (prefixBytes rest : Array U8)
    (w : CWriter) (fuel : Nat)
    (hfuel : 11 ≤ fuel)
    (hw : w.data = prefixBytes)
    (hsize : ((prefixBytes.size + (encodeVarintSpec v).size + rest.size : Nat) : Int) ≤ i64MaxInt) :
    (do
      let w1 ← w_varint fuel (some w) v
      let w1' ← derefMut w1
      let r0 ← TinyQueryVerified.Stage20ThriftCoreCaptured.creader (w1'.data ++ rest)
      let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader :=
        { r0 with pos := Int64.ofInt (prefixBytes.size : Int) }
      TinyQueryVerified.Stage20ThriftCoreCaptured.read_varint fuel (some r1)) =
    Result.ok (v, some {
      data := prefixBytes ++ encodeVarintSpec v ++ rest,
      pos  := Int64.ofInt ((prefixBytes.size + (encodeVarintSpec v).size : Nat) : Int),
      last := Vector.replicate 32 (0 : I16),
      depth := (0 : I64),
      err := TinyQueryVerified.Stage20ThriftCoreCaptured.Error.None,
      msg := #[] }) := by
  have hwv := (w_varint_exact w v fuel (by omega)).2.1
  simp only [hwv, result_bind_ok, derefMut_some, hw]
  unfold TinyQueryVerified.Stage20ThriftCoreCaptured.creader
  simp only [result_pure, result_bind_ok]
  let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := {
    data := prefixBytes ++ encodeVarintSpec v ++ rest,
    pos  := Int64.ofInt (prefixBytes.size : Int) }
  have hdata_sz : (r1.data.size : Int) ≤ i64MaxInt := by
    show ((prefixBytes ++ encodeVarintSpec v ++ rest).size : Int) ≤ i64MaxInt
    rw [Array.size_append, Array.size_append]
    exact hsize
  have hpos : r1.pos.toInt = (prefixBytes.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
  have h0d : (0 : I64).toInt = 0 := by decide
  have hread := TinyQueryVerified.Stage20ThriftCoreProof.read_varint_encode_roundtrip
    v prefixBytes rest r1 fuel hfuel
    (by show prefixBytes ++ encodeVarintSpec v ++ rest = _
        rw [encodeVarintSpec_eq_stage20])
    hdata_sz hpos (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
    (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
  change TinyQueryVerified.Stage20ThriftCoreCaptured.read_varint fuel (some r1) = _
  rw [hread]
  simp only [r1, encodeVarintSpec_eq_stage20]
  rfl

/-- Theorem 10 (Cross-Module Fresh Varint Round-Trip): Direct zero-boilerplate Odin-to-Odin
    composition `cwriter >>= w_varint v >>= creader >>= read_varint` recovers EVERY `v : U64`
    consuming the entire buffer with `err = .None`. -/
theorem cross_module_varint_fresh_roundtrip (v : U64) (fuel : Nat) (hfuel : 11 ≤ fuel) :
    (do
      let w0 ← cwriter
      let w1 ← w_varint fuel (some w0) v
      let w1' ← derefMut w1
      let r0 ← TinyQueryVerified.Stage20ThriftCoreCaptured.creader w1'.data
      TinyQueryVerified.Stage20ThriftCoreCaptured.read_varint fuel (some r0)) =
    Result.ok (v, some {
      data := encodeVarintSpec v,
      pos  := Int64.ofInt ((encodeVarintSpec v).size : Int),
      last := Vector.replicate 32 (0 : I16),
      depth := (0 : I64),
      err := TinyQueryVerified.Stage20ThriftCoreCaptured.Error.None,
      msg := #[] }) := by
  have hb := encodeVarintSpec_size_bounds v
  have hwv := (w_varint_exact { depth := (1 : I64) } v fuel (by omega)).2.1
  unfold cwriter
  simp only [result_pure, result_bind_ok, hwv, derefMut_some, Array.empty_append]
  unfold TinyQueryVerified.Stage20ThriftCoreCaptured.creader
  simp only [result_pure, result_bind_ok]
  let r0 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := { data := encodeVarintSpec v }
  have h0d : (0 : I64).toInt = 0 := by decide
  have hread := TinyQueryVerified.Stage20ThriftCoreProof.read_varint_encode_roundtrip
    v #[] #[] r0 fuel hfuel
    (by show encodeVarintSpec v = _
        rw [encodeVarintSpec_eq_stage20, Array.empty_append, Array.append_empty])
    (by show ((encodeVarintSpec v).size : Int) ≤ i64MaxInt; unfold i64MaxInt; omega)
    (by show (0 : I64).toInt = _; rw [h0d]; simp)
    (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
    (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
  change TinyQueryVerified.Stage20ThriftCoreCaptured.read_varint fuel (some r0) = _
  rw [hread]
  have h0sz : (#[] : Array U8).size = 0 := rfl
  simp only [r0, h0sz, Nat.zero_add, encodeVarintSpec_eq_stage20]
  rfl

/-- Theorem 11 (Cross-Module ZigZag Round-Trip): Direct Odin-to-Odin composition
    `cwriter >>= w_zigzag v >>= creader >>= read_zigzag` recovers EVERY `v : I64`
    (including `Int64.minValue` and `Int64.maxValue`) with `err = .None` and exact EOF. -/
theorem cross_module_zigzag_roundtrip (v : I64) (fuel : Nat) (hfuel : 11 ≤ fuel) :
    (do
      let w0 ← cwriter
      let w1 ← w_zigzag fuel (some w0) v
      let w1' ← derefMut w1
      let r0 ← TinyQueryVerified.Stage20ThriftCoreCaptured.creader w1'.data
      TinyQueryVerified.Stage20ThriftCoreCaptured.read_zigzag fuel (some r0)) =
    Result.ok (v, some {
      data := encodeVarintSpec (zigzagEncodeSpec v),
      pos  := Int64.ofInt ((encodeVarintSpec (zigzagEncodeSpec v)).size : Int),
      last := Vector.replicate 32 (0 : I16),
      depth := (0 : I64),
      err := TinyQueryVerified.Stage20ThriftCoreCaptured.Error.None,
      msg := #[] }) := by
  have hwz := (w_zigzag_exact { depth := (1 : I64) } v fuel (by omega)).2
  unfold cwriter
  simp only [result_pure, result_bind_ok, hwz, derefMut_some, Array.empty_append]
  unfold TinyQueryVerified.Stage20ThriftCoreCaptured.creader
  simp only [result_pure, result_bind_ok]
  let r0 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := { data := encodeVarintSpec (zigzagEncodeSpec v) }
  have hb := encodeVarintSpec_size_bounds (zigzagEncodeSpec v)
  have h0d : (0 : I64).toInt = 0 := by decide
  have hread := TinyQueryVerified.Stage20ThriftCoreProof.read_zigzag_encode_roundtrip
    v #[] #[] r0 fuel hfuel
    (by show encodeVarintSpec (zigzagEncodeSpec v) = _
        rw [encodeVarintSpec_eq_stage20, zigzagEncodeSpec_eq_stage20, Array.empty_append, Array.append_empty])
    (by show ((encodeVarintSpec (zigzagEncodeSpec v)).size : Int) ≤ i64MaxInt
        unfold i64MaxInt; omega)
    (by show (0 : I64).toInt = _; rw [h0d]; simp)
    (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
    (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
  change TinyQueryVerified.Stage20ThriftCoreCaptured.read_zigzag fuel (some r0) = _
  rw [hread]
  have h0sz : (#[] : Array U8).size = 0 := rfl
  simp only [r0, h0sz, Nat.zero_add, encodeVarintSpec_eq_stage20, zigzagEncodeSpec_eq_stage20]
  rfl

/-- Theorem 12 (Cross-Module `i32` Round-Trip): Direct Odin-to-Odin composition
    `cwriter >>= w_zigzag (i32ToI64 v) >>= creader >>= read_i32` recovers EVERY `v : I32`
    (including `Int32.minValue` and `Int32.maxValue`) with `err = .None` and exact EOF. -/
theorem cross_module_i32_roundtrip (v : I32) (fuel : Nat) (hfuel : 11 ≤ fuel) :
    (do
      let w0 ← cwriter
      let w1 ← w_zigzag fuel (some w0) (i32ToI64 v)
      let w1' ← derefMut w1
      let r0 ← TinyQueryVerified.Stage20ThriftCoreCaptured.creader w1'.data
      TinyQueryVerified.Stage20ThriftCoreCaptured.read_i32 fuel (some r0)) =
    Result.ok (v, some {
      data := encodeVarintSpec (zigzagEncodeSpec (i32ToI64 v)),
      pos  := Int64.ofInt ((encodeVarintSpec (zigzagEncodeSpec (i32ToI64 v))).size : Int),
      last := Vector.replicate 32 (0 : I16),
      depth := (0 : I64),
      err := TinyQueryVerified.Stage20ThriftCoreCaptured.Error.None,
      msg := #[] }) := by
  have hwz := (w_zigzag_exact { depth := (1 : I64) } (i32ToI64 v) fuel (by omega)).2
  unfold cwriter
  simp only [result_pure, result_bind_ok, hwz, derefMut_some, Array.empty_append]
  unfold TinyQueryVerified.Stage20ThriftCoreCaptured.creader
  simp only [result_pure, result_bind_ok]
  let r0 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := { data := encodeVarintSpec (zigzagEncodeSpec (i32ToI64 v)) }
  have hb := encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 v))
  have h0d : (0 : I64).toInt = 0 := by decide
  have hi32eq : i32ToI64 v = Int64.ofInt v.toInt := by
    apply Int64.toInt_inj.mp
    have hlo : -(2 ^ 31 : Int) ≤ v.toInt := Int32.le_toInt v
    have hhi : v.toInt < 2 ^ 31 := Int32.toInt_lt v
    rw [i64_ofInt_toInt_of_range (by omega) (by omega)]
    exact Int32.toInt_toInt64 v
  have hread := TinyQueryVerified.Stage20ThriftCoreProof.read_i32_exact_and_roundtrip.1
    v #[] #[] r0 fuel hfuel
    (by show encodeVarintSpec (zigzagEncodeSpec (i32ToI64 v)) = _
        rw [hi32eq, encodeVarintSpec_eq_stage20, zigzagEncodeSpec_eq_stage20, Array.empty_append, Array.append_empty])
    (by show ((encodeVarintSpec (zigzagEncodeSpec (i32ToI64 v))).size : Int) ≤ i64MaxInt
        unfold i64MaxInt; omega)
    (by show (0 : I64).toInt = _; rw [h0d]; simp)
    (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
    (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
  change TinyQueryVerified.Stage20ThriftCoreCaptured.read_i32 fuel (some r0) = _
  rw [hread]
  have h0sz : (#[] : Array U8).size = 0 := rfl
  simp only [r0, h0sz, Nat.zero_add, hi32eq, encodeVarintSpec_eq_stage20, zigzagEncodeSpec_eq_stage20]
  rfl

/-- Theorem 13 (Cross-Module Binary Round-Trip): Direct Odin-to-Odin composition
    `cwriter >>= w_binary_value s >>= creader >>= read_binary` recovers EVERY `s : OdinString`
    fitting in `i64MaxInt - 10` bytes with `err = .None` and exact EOF. -/
theorem cross_module_binary_roundtrip (s : OdinString) (fuel : Nat)
    (hfuel : 11 ≤ fuel) (hsize : (s.size : Int) + 10 ≤ i64MaxInt) :
    (do
      let w0 ← cwriter
      let w1 ← w_binary_value fuel (some w0) s
      let w1' ← derefMut w1
      let r0 ← TinyQueryVerified.Stage20ThriftCoreCaptured.creader w1'.data
      TinyQueryVerified.Stage20ThriftCoreCaptured.read_binary fuel (some r0)) =
    Result.ok (s, some {
      data := encodeBinarySpec s,
      pos  := Int64.ofInt ((encodeBinarySpec s).size : Int),
      last := Vector.replicate 32 (0 : I16),
      depth := (0 : I64),
      err := TinyQueryVerified.Stage20ThriftCoreCaptured.Error.None,
      msg := #[] }) := by
  have hwb := (w_binary_value_exact { depth := (1 : I64) } s fuel (by omega) (by omega)).2
  unfold cwriter
  simp only [result_pure, result_bind_ok, hwb, derefMut_some, Array.empty_append]
  unfold TinyQueryVerified.Stage20ThriftCoreCaptured.creader
  simp only [result_pure, result_bind_ok]
  let r0 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := { data := encodeBinarySpec s }
  have hvb := encodeVarintSpec_size_bounds (UInt64.ofNat s.size)
  have h0d : (0 : I64).toInt = 0 := by decide
  have hbin_sz : (encodeBinarySpec s).size = (encodeVarintSpec (UInt64.ofNat s.size)).size + s.size := by
    unfold encodeBinarySpec; rw [Array.size_append]
  have hread := TinyQueryVerified.Stage20ThriftCoreProof.read_binary_roundtrip
    s #[] #[] r0 fuel hfuel
    (by show encodeBinarySpec s = _
        rw [encodeBinarySpec_eq_stage20, Array.empty_append, Array.append_empty])
    (by show ((encodeBinarySpec s).size : Int) ≤ i64MaxInt
        rw [hbin_sz]; omega)
    (by show (0 : I64).toInt = _; rw [h0d]; simp)
    (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
    (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
  change TinyQueryVerified.Stage20ThriftCoreCaptured.read_binary fuel (some r0) = _
  rw [hread]
  have h0sz : (#[] : Array U8).size = 0 := rfl
  simp only [r0, h0sz, Nat.zero_add, encodeBinarySpec_eq_stage20]
  rfl

/-- Theorem 14 (Cross-Module Multi-Value Stream Round-Trip): Writing a 4-value heterogeneous
    stream `(u : U64, x : I64, y : I32, s : OdinString)` sequentially with `writer.odin`
    (`w_varint`, `w_zigzag`, `w_zigzag (i32ToI64 y)`, `w_binary_value`) and decoding it
    sequentially with `thrift.odin` (`read_varint`, `read_zigzag`, `read_i32`, `read_binary`)
    recovers `(u, x, y, s)` verbatim with `err = .None` and exact EOF (`pos = data.size`). -/
theorem cross_module_stream_multi_value_roundtrip
    (u : U64) (x : I64) (y : I32) (s : OdinString) (fuel : Nat)
    (hfuel : 11 ≤ fuel) (hsize : (s.size : Int) + 40 ≤ i64MaxInt) :
    (do
      let w0 ← cwriter
      let w1 ← w_varint fuel (some w0) u
      let w2 ← w_zigzag fuel w1 x
      let w3 ← w_zigzag fuel w2 (i32ToI64 y)
      let w4 ← w_binary_value fuel w3 s
      let w4' ← derefMut w4
      let r0 ← TinyQueryVerified.Stage20ThriftCoreCaptured.creader w4'.data
      let p1 ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_varint fuel (some r0)
      let p2 ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_zigzag fuel p1.2
      let p3 ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_i32 fuel p2.2
      let p4 ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_binary fuel p3.2
      let r4' ← derefMut p4.2
      return (p1.1, p2.1, p3.1, p4.1, r4'.err, r4'.pos.toInt == (r4'.data.size : Int))) =
    Result.ok (u, x, y, s, TinyQueryVerified.Stage20ThriftCoreCaptured.Error.None, true) := by
  let b1 := encodeVarintSpec u
  let b2 := encodeVarintSpec (zigzagEncodeSpec x)
  let b3 := encodeVarintSpec (zigzagEncodeSpec (i32ToI64 y))
  let b4 := encodeBinarySpec s
  have hb1 : b1.size ≤ 10 := (encodeVarintSpec_size_bounds u).2
  have hb2 : b2.size ≤ 10 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec x)).2
  have hb3 : b3.size ≤ 10 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 y))).2
  have hb4v : (encodeVarintSpec (UInt64.ofNat s.size)).size ≤ 10 :=
    (encodeVarintSpec_size_bounds (UInt64.ofNat s.size)).2
  have hb4sz : b4.size = (encodeVarintSpec (UInt64.ofNat s.size)).size + s.size := by
    show (encodeBinarySpec s).size = _; unfold encodeBinarySpec; rw [Array.size_append]
  have htot : ((b1.size + b2.size + b3.size + b4.size : Nat) : Int) ≤ i64MaxInt := by
    omega
  have hw1 := (w_varint_exact { depth := (1 : I64) } u fuel (by omega)).2.1
  have hw2 := (w_zigzag_exact { data := b1, depth := (1 : I64) } x fuel (by omega)).2
  have hw3 := (w_zigzag_exact { data := b1 ++ b2, depth := (1 : I64) } (i32ToI64 y) fuel (by omega)).2
  have hw4 := (w_binary_value_exact { data := b1 ++ b2 ++ b3, depth := (1 : I64) } s fuel (by omega) (by omega)).2
  let stream := b1 ++ b2 ++ b3 ++ b4
  have hstream_sz : (stream.size : Int) ≤ i64MaxInt := by
    show ((b1 ++ b2 ++ b3 ++ b4).size : Int) ≤ i64MaxInt
    simp only [Array.size_append]; omega
  let r0 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := { data := stream }
  have h0d : (0 : I64).toInt = 0 := by decide
  have h0sz : (#[] : Array U8).size = 0 := rfl
  have hr1 := TinyQueryVerified.Stage20ThriftCoreProof.read_varint_encode_roundtrip
    u #[] (b2 ++ b3 ++ b4) r0 fuel hfuel
    (by show stream = _; simp [stream, b1, encodeVarintSpec_eq_stage20, Array.empty_append, Array.append_assoc])
    hstream_sz
    (by show (0 : I64).toInt = _; rw [h0d]; simp)
    (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
    (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
  let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := { r0 with pos := Int64.ofInt (b1.size : Int) }
  have hr1' : TinyQueryVerified.Stage20ThriftCoreCaptured.read_varint fuel (some r0) =
      Result.ok (u, some r1) := by
    rw [hr1]; simp only [r1, h0sz, Nat.zero_add, b1, encodeVarintSpec_eq_stage20]
  have hr1_pos : r1.pos.toInt = (b1.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at htot; omega)
  have hr2 := TinyQueryVerified.Stage20ThriftCoreProof.read_zigzag_encode_roundtrip
    x b1 (b3 ++ b4) r1 fuel hfuel
    (by show stream = _; simp [stream, b2, encodeVarintSpec_eq_stage20, zigzagEncodeSpec_eq_stage20, Array.append_assoc])
    hstream_sz hr1_pos
    (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
    (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
  let r2 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := { r0 with pos := Int64.ofInt ((b1.size + b2.size : Nat) : Int) }
  have hr2' : TinyQueryVerified.Stage20ThriftCoreCaptured.read_zigzag fuel (some r1) =
      Result.ok (x, some r2) := by
    rw [hr2]; simp only [r2, r1, b2, encodeVarintSpec_eq_stage20, zigzagEncodeSpec_eq_stage20]
  have hr2_pos : r2.pos.toInt = ((b1 ++ b2).size : Int) := by
    rw [Array.size_append]
    exact i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at htot; omega)
  have hi32eq : i32ToI64 y = Int64.ofInt y.toInt := by
    apply Int64.toInt_inj.mp
    have hlo : -(2 ^ 31 : Int) ≤ y.toInt := Int32.le_toInt y
    have hhi : y.toInt < 2 ^ 31 := Int32.toInt_lt y
    rw [i64_ofInt_toInt_of_range (by omega) (by omega)]
    exact Int32.toInt_toInt64 y
  have hr3 := TinyQueryVerified.Stage20ThriftCoreProof.read_i32_exact_and_roundtrip.1
    y (b1 ++ b2) b4 r2 fuel hfuel
    (by show stream = _; simp [stream, b3, hi32eq, encodeVarintSpec_eq_stage20, zigzagEncodeSpec_eq_stage20, Array.append_assoc])
    hstream_sz hr2_pos
    (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
    (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
  let r3 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader :=
    { r0 with pos := Int64.ofInt ((b1.size + b2.size + b3.size : Nat) : Int) }
  have hr3' : TinyQueryVerified.Stage20ThriftCoreCaptured.read_i32 fuel (some r2) =
      Result.ok (y, some r3) := by
    rw [hr3]; simp only [r3, r2, b3, hi32eq, Array.size_append, encodeVarintSpec_eq_stage20, zigzagEncodeSpec_eq_stage20]
  have hr3_pos : r3.pos.toInt = ((b1 ++ b2 ++ b3).size : Int) := by
    simp only [Array.size_append]
    exact i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at htot; omega)
  have hr4 := TinyQueryVerified.Stage20ThriftCoreProof.read_binary_roundtrip
    s (b1 ++ b2 ++ b3) #[] r3 fuel hfuel
    (by show stream = _; simp [stream, b4, encodeBinarySpec_eq_stage20, Array.append_empty])
    hstream_sz hr3_pos
    (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
    (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
  let r4 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader :=
    { r0 with pos := Int64.ofInt ((b1.size + b2.size + b3.size + b4.size : Nat) : Int) }
  have hr4' : TinyQueryVerified.Stage20ThriftCoreCaptured.read_binary fuel (some r3) =
      Result.ok (s, some r4) := by
    rw [hr4]; simp only [r4, r3, b4, Array.size_append, encodeBinarySpec_eq_stage20]
  have hr4_eof : (r4.pos.toInt == (r4.data.size : Int)) = true := by
    apply beq_iff_eq.mpr
    show (Int64.ofInt ((b1.size + b2.size + b3.size + b4.size : Nat) : Int)).toInt = (stream.size : Int)
    rw [i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at htot; omega)]
    simp only [stream, Array.size_append]
  unfold cwriter TinyQueryVerified.Stage20ThriftCoreCaptured.creader
  simp only [result_pure, result_bind_ok]
  rw [hw1]; simp only [result_bind_ok, Array.empty_append]
  change (do let w2 ← w_zigzag fuel (some { data := b1, depth := (1 : I64) }) x
             let w3 ← w_zigzag fuel w2 (i32ToI64 y)
             let w4 ← w_binary_value fuel w3 s
             let w4' ← derefMut w4
             let r0' ← pure ({ data := w4'.data } : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader)
             let p1 ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_varint fuel (some r0')
             let p2 ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_zigzag fuel p1.2
             let p3 ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_i32 fuel p2.2
             let p4 ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_binary fuel p3.2
             let r4' ← derefMut p4.2
             return (p1.1, p2.1, p3.1, p4.1, r4'.err, r4'.pos.toInt == (r4'.data.size : Int))) = _
  rw [hw2]; simp only [result_bind_ok]
  rw [hw3]; simp only [result_bind_ok]
  rw [hw4]; simp only [result_bind_ok, derefMut_some, result_pure]
  change (do
    let p1 ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_varint fuel (some r0)
    let p2 ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_zigzag fuel p1.2
    let p3 ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_i32 fuel p2.2
    let p4 ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_binary fuel p3.2
    let r4' ← derefMut p4.2
    return (p1.1, p2.1, p3.1, p4.1, r4'.err, r4'.pos.toInt == (r4'.data.size : Int))) = _
  simp only [hr1', hr2', hr3', hr4', result_bind_ok, derefMut_some, result_pure, hr4_eof]
  rfl

-- =========================================================================
-- Group D: Thrift Compact Fields, Typed Writers, Lists, & Struct Nesting
-- =========================================================================

private theorem ctype_match_eq (typ : CType) :
    i64ToU8 (match typ with
      | CType.STOP => (0 : I64) | CType.TRUE => (1 : I64) | CType.FALSE => (2 : I64)
      | CType.BYTE => (3 : I64) | CType.I16 => (4 : I64) | CType.I32 => (5 : I64)
      | CType.I64 => (6 : I64) | CType.DOUBLE => (7 : I64) | CType.BINARY => (8 : I64)
      | CType.LIST => (9 : I64) | CType.SET => (10 : I64) | CType.MAP => (11 : I64)
      | CType.STRUCT => (12 : I64)) = ctypeCode typ := by
  cases typ <;> decide

private theorem encodeFieldBytes_size_le (prevId id : I32) (typ : CType) :
    (encodeFieldBytes prevId id typ).size ≤ 11 := by
  unfold encodeFieldBytes
  dsimp only
  split
  · simp
  · rw [Array.size_append]
    have := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 id))).2
    simp; omega

/-- Theorem 15: `w_field` exact semantics on all valid writers (`1 ≤ depth ≤ 32`):
    appends `encodeFieldBytes (w.last[depth - 1]) id typ` (compact 1-byte delta when
    `0 < delta ≤ 15`, extended type byte + zigzag varint otherwise), updates `last[depth - 1] := id`,
    preserves `depth`, `validWriter`, and all other stack slots. -/
theorem w_field_compact_and_extended_exact (w : CWriter) (hv : validWriter w)
    (id : I32) (typ : CType) (fuel : Nat) (hfuel : 10 ≤ fuel) :
    let idx := (w.depth - (1 : I64)).toInt.toNat
    ∃ hidx : idx < 32,
      w_field fuel (some w) id typ =
        Result.ok (some {
          data := w.data ++ encodeFieldBytes (w.last[idx]'hidx) id typ,
          last := w.last.set idx id hidx,
          depth := w.depth }) ∧
      validWriter {
        data := w.data ++ encodeFieldBytes (w.last[idx]'hidx) id typ,
        last := w.last.set idx id hidx,
        depth := w.depth } ∧
      (∀ j (hj : j < 32), j ≠ idx → (w.last.set idx id hidx)[j]'hj = w.last[j]'hj) := by
  obtain ⟨hd1, hd32⟩ := hv
  have h1 : (1 : I64).toInt = 1 := by decide
  have hsub : (w.depth - (1 : I64)).toInt = w.depth.toInt - 1 := by
    have h := i64_sub_toInt_of_range (a := w.depth) (b := (1 : I64)) (by rw [h1]; omega) (by rw [h1]; omega)
    rw [h, h1]
  have hidx_lt : (w.depth - (1 : I64)).toInt.toNat < 32 := by omega
  refine ⟨hidx_lt, ?_, ⟨hd1, hd32⟩, ?_⟩
  · have hget := fixedGetI64_eq (a := w.last) (idx := w.depth - (1 : I64)) (by omega) hidx_lt
    have hset := fixedSetI64_eq (a := w.last) (idx := w.depth - (1 : I64)) (val := id) (by omega) hidx_lt
    have hnot_lt1 : ¬ (w.depth < (1 : I64)) := by
      intro h; have := Int64.lt_iff_toInt_lt.mp h; omega
    have hnot_gt32 : ¬ (w.depth > (32 : I64)) := by
      intro h; have := Int64.lt_iff_toInt_lt.mp h
      have h32 : (32 : I64).toInt = 32 := by decide
      omega
    have hgt32_f : decide (w.depth > (32 : I64)) = false := decide_eq_false hnot_gt32
    unfold w_field encodeFieldBytes
    simp only [derefMut_some, result_bind_ok, hnot_lt1, hgt32_f, Bool.false_eq_true, ↓reduceIte,
      result_pure, hget]
    let d64 : I64 := i32ToI64 id - i32ToI64 (w.last[(w.depth - (1 : I64)).toInt.toNat]'hidx_lt)
    by_cases hc : (d64 > (0 : I64) && d64 <= (15 : I64)) = true
    · have hshl : i64Shl d64 (4 : I64) = Result.ok (d64 <<< (4 : I64)) := by
        rw [i64Shl_ok (by decide) (by decide)]; rfl
      simp only [d64] at hc hshl
      simp only [hc, ↓reduceIte, hshl, result_bind_ok, w_byte, derefMut_some, hset, result_pure,
        array_push_eq_append_singleton]
      cases typ <;> rfl
    · have hcf : (d64 > (0 : I64) && d64 <= (15 : I64)) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [d64] at hcf
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, w_byte, derefMut_some, result_bind_ok, result_pure]
      cases typ <;>
        (dsimp only
         rw [(w_zigzag_exact _ (i32ToI64 id) fuel hfuel).2]
         simp only [result_bind_ok, derefMut_some, hset, array_push_eq_append_singleton,
           Array.append_assoc, ctypeCode]
         rfl)
  · intro j hj hne
    exact Vector.getElem_set_ne hidx_lt hj (by omega)

/-- Theorem 16: `w_i32` and `w_i64` exact wire encoding AND cross-module payload recovery via
    `Stage20ThriftCoreCaptured.read_i32` / `read_zigzag` after the field header. -/
theorem w_i32_and_w_i64_exact (w : CWriter) (hv : validWriter w)
    (id : I32) (v32 : I32) (v64 : I64) (fuel : Nat) (hfuel : 11 ≤ fuel)
    (hwsize : (w.data.size : Int) + 32 ≤ i64MaxInt) :
    let idx := (w.depth - (1 : I64)).toInt.toNat
    ∃ hidx : idx < 32,
      let hdr32 := encodeFieldBytes (w.last[idx]'hidx) id CType.I32
      let hdr64 := encodeFieldBytes (w.last[idx]'hidx) id CType.I64
      w_i32 fuel (some w) id v32 =
        Result.ok (some {
          data := w.data ++ hdr32 ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 v32)),
          last := w.last.set idx id hidx,
          depth := w.depth }) ∧
      w_i64 fuel (some w) id v64 =
        Result.ok (some {
          data := w.data ++ hdr64 ++ encodeVarintSpec (zigzagEncodeSpec v64),
          last := w.last.set idx id hidx,
          depth := w.depth }) ∧
      (do
        let w1 ← w_i32 fuel (some w) id v32
        let w1' ← derefMut w1
        let r0 ← TinyQueryVerified.Stage20ThriftCoreCaptured.creader w1'.data
        let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader :=
          { r0 with pos := Int64.ofInt ((w.data.size + hdr32.size : Nat) : Int) }
        let res ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_i32 fuel (some r1)
        return res.1) = Result.ok v32 ∧
      (do
        let w1 ← w_i64 fuel (some w) id v64
        let w1' ← derefMut w1
        let r0 ← TinyQueryVerified.Stage20ThriftCoreCaptured.creader w1'.data
        let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader :=
          { r0 with pos := Int64.ofInt ((w.data.size + hdr64.size : Nat) : Int) }
        let res ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_zigzag fuel (some r1)
        return res.1) = Result.ok v64 := by
  obtain ⟨hidx, hwf32, _, _⟩ := w_field_compact_and_extended_exact w hv id CType.I32 fuel (by omega)
  obtain ⟨_, hwf64, _, _⟩ := w_field_compact_and_extended_exact w hv id CType.I64 fuel (by omega)
  have hwi32 : w_i32 fuel (some w) id v32 =
      Result.ok (some {
        data := w.data ++ encodeFieldBytes (w.last[(w.depth - (1 : I64)).toInt.toNat]'hidx) id CType.I32 ++
                encodeVarintSpec (zigzagEncodeSpec (i32ToI64 v32)),
        last := w.last.set (w.depth - (1 : I64)).toInt.toNat id hidx,
        depth := w.depth }) := by
    unfold w_i32
    simp only [hwf32, result_bind_ok, (w_zigzag_exact _ (i32ToI64 v32) fuel (by omega)).2, result_pure]
  have hwi64 : w_i64 fuel (some w) id v64 =
      Result.ok (some {
        data := w.data ++ encodeFieldBytes (w.last[(w.depth - (1 : I64)).toInt.toNat]'hidx) id CType.I64 ++
                encodeVarintSpec (zigzagEncodeSpec v64),
        last := w.last.set (w.depth - (1 : I64)).toInt.toNat id hidx,
        depth := w.depth }) := by
    unfold w_i64
    simp only [hwf64, result_bind_ok, (w_zigzag_exact _ v64 fuel (by omega)).2, result_pure]
  have h0d : (0 : I64).toInt = 0 := by decide
  refine ⟨hidx, hwi32, hwi64, ?_, ?_⟩
  · simp only [hwi32, result_bind_ok, derefMut_some]
    unfold TinyQueryVerified.Stage20ThriftCoreCaptured.creader
    simp only [result_pure, result_bind_ok]
    let hdr32 := encodeFieldBytes (w.last[(w.depth - (1 : I64)).toInt.toNat]'hidx) id CType.I32
    let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := {
      data := w.data ++ hdr32 ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 v32)),
      pos := Int64.ofInt ((w.data.size + hdr32.size : Nat) : Int) }
    have hb : (encodeVarintSpec (zigzagEncodeSpec (i32ToI64 v32))).size ≤ 10 :=
      (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 v32))).2
    have hhdr : hdr32.size ≤ 11 := encodeFieldBytes_size_le _ id CType.I32
    have hi32eq : i32ToI64 v32 = Int64.ofInt v32.toInt := by
      apply Int64.toInt_inj.mp
      have hlo := Int32.le_toInt v32; have hhi := Int32.toInt_lt v32
      rw [i64_ofInt_toInt_of_range (by omega) (by omega)]
      exact Int32.toInt_toInt64 v32
    have hread := TinyQueryVerified.Stage20ThriftCoreProof.read_i32_exact_and_roundtrip.1
      v32 (w.data ++ hdr32) #[] r1 fuel hfuel
      (by show w.data ++ hdr32 ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 v32)) = _
          rw [hi32eq, encodeVarintSpec_eq_stage20, zigzagEncodeSpec_eq_stage20, Array.append_empty])
      (by show ((w.data ++ hdr32 ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 v32))).size : Int) ≤ i64MaxInt
          simp only [Array.size_append]; omega)
      (by rw [Array.size_append]
          exact i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hwsize; omega))
      (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
      (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
    change (do let res ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_i32 fuel (some r1); return res.1) = _
    rw [hread]; rfl
  · simp only [hwi64, result_bind_ok, derefMut_some]
    unfold TinyQueryVerified.Stage20ThriftCoreCaptured.creader
    simp only [result_pure, result_bind_ok]
    let hdr64 := encodeFieldBytes (w.last[(w.depth - (1 : I64)).toInt.toNat]'hidx) id CType.I64
    let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := {
      data := w.data ++ hdr64 ++ encodeVarintSpec (zigzagEncodeSpec v64),
      pos := Int64.ofInt ((w.data.size + hdr64.size : Nat) : Int) }
    have hb : (encodeVarintSpec (zigzagEncodeSpec v64)).size ≤ 10 :=
      (encodeVarintSpec_size_bounds (zigzagEncodeSpec v64)).2
    have hhdr : hdr64.size ≤ 11 := encodeFieldBytes_size_le _ id CType.I64
    have hread := TinyQueryVerified.Stage20ThriftCoreProof.read_zigzag_encode_roundtrip
      v64 (w.data ++ hdr64) #[] r1 fuel hfuel
      (by show w.data ++ hdr64 ++ encodeVarintSpec (zigzagEncodeSpec v64) = _
          rw [encodeVarintSpec_eq_stage20, zigzagEncodeSpec_eq_stage20, Array.append_empty])
      (by show ((w.data ++ hdr64 ++ encodeVarintSpec (zigzagEncodeSpec v64)).size : Int) ≤ i64MaxInt
          simp only [Array.size_append]; omega)
      (by rw [Array.size_append]
          exact i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hwsize; omega))
      (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
      (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
    change (do let res ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_zigzag fuel (some r1); return res.1) = _
    rw [hread]; rfl

/-- Theorem 17: `w_binary` exact wire encoding AND cross-module payload recovery via
    `Stage20ThriftCoreCaptured.read_binary` after the field header. -/
theorem w_binary_exact_and_reader_payload (w : CWriter) (hv : validWriter w)
    (id : I32) (s : OdinString) (fuel : Nat) (hfuel : 11 ≤ fuel)
    (hsize : (w.data.size : Int) + (s.size : Int) + 32 ≤ i64MaxInt) :
    let idx := (w.depth - (1 : I64)).toInt.toNat
    ∃ hidx : idx < 32,
      let hdr := encodeFieldBytes (w.last[idx]'hidx) id CType.BINARY
      w_binary fuel (some w) id s =
        Result.ok (some {
          data := w.data ++ hdr ++ encodeBinarySpec s,
          last := w.last.set idx id hidx,
          depth := w.depth }) ∧
      (do
        let w1 ← w_binary fuel (some w) id s
        let w1' ← derefMut w1
        let r0 ← TinyQueryVerified.Stage20ThriftCoreCaptured.creader w1'.data
        let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader :=
          { r0 with pos := Int64.ofInt ((w.data.size + hdr.size : Nat) : Int) }
        let res ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_binary fuel (some r1)
        return res.1) = Result.ok s := by
  obtain ⟨hidx, hwf, _, _⟩ := w_field_compact_and_extended_exact w hv id CType.BINARY fuel (by omega)
  let hdr := encodeFieldBytes (w.last[(w.depth - (1 : I64)).toInt.toNat]'hidx) id CType.BINARY
  have hhdr_sz : hdr.size ≤ 11 := encodeFieldBytes_size_le _ id CType.BINARY
  have hwb : w_binary fuel (some w) id s =
      Result.ok (some {
        data := w.data ++ hdr ++ encodeBinarySpec s,
        last := w.last.set (w.depth - (1 : I64)).toInt.toNat id hidx,
        depth := w.depth }) := by
    unfold w_binary
    simp only [hwf, result_bind_ok, (w_binary_value_exact _ s fuel (by omega) (by omega)).2, result_pure]
    rfl
  have h0d : (0 : I64).toInt = 0 := by decide
  refine ⟨hidx, hwb, ?_⟩
  simp only [hwb, result_bind_ok, derefMut_some]
  unfold TinyQueryVerified.Stage20ThriftCoreCaptured.creader
  simp only [result_pure, result_bind_ok]
  let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := {
    data := w.data ++ hdr ++ encodeBinarySpec s,
    pos := Int64.ofInt ((w.data.size + hdr.size : Nat) : Int) }
  have hb : (encodeVarintSpec (UInt64.ofNat s.size)).size ≤ 10 :=
    (encodeVarintSpec_size_bounds (UInt64.ofNat s.size)).2
  have hbin_sz : (encodeBinarySpec s).size = (encodeVarintSpec (UInt64.ofNat s.size)).size + s.size := by
    unfold encodeBinarySpec; rw [Array.size_append]
  have hread := TinyQueryVerified.Stage20ThriftCoreProof.read_binary_roundtrip
    s (w.data ++ hdr) #[] r1 fuel hfuel
    (by show w.data ++ hdr ++ encodeBinarySpec s = _
        rw [encodeBinarySpec_eq_stage20, Array.append_empty])
    (by show ((w.data ++ hdr ++ encodeBinarySpec s).size : Int) ≤ i64MaxInt
        simp only [Array.size_append, hbin_sz]; omega)
    (by rw [Array.size_append]
        exact i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega))
    (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
    (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
  change (do let res ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_binary fuel (some r1); return res.1) = _
  rw [hread]; rfl

private theorem w_list_header_exact_no_size (w : CWriter) (hv : validWriter w)
    (id : I32) (count : I64) (hcount : 0 ≤ count.toInt) (elem : CType) (fuel : Nat) (hfuel : 10 ≤ fuel) :
    let idx := (w.depth - (1 : I64)).toInt.toNat
    ∃ hidx : idx < 32,
      w_list_header fuel (some w) id count elem =
        Result.ok (some {
          data := w.data ++ encodeFieldBytes (w.last[idx]'hidx) id CType.LIST ++ encodeListTailBytes count elem,
          last := w.last.set idx id hidx,
          depth := w.depth }) := by
  obtain ⟨hidx, hwf, _, _⟩ := w_field_compact_and_extended_exact w hv id CType.LIST fuel hfuel
  have hnot_neg : ¬ (count < (0 : I64)) := by
    intro h; have := Int64.lt_iff_toInt_lt.mp h
    have h0 : (0 : I64).toInt = 0 := by decide
    omega
  refine ⟨hidx, ?_⟩
  unfold w_list_header encodeListTailBytes
  simp only [hnot_neg, ↓reduceIte, hwf, result_bind_ok]
  by_cases hlt : count < (15 : I64)
  · have hshl : i64Shl count (4 : I64) = Result.ok (count <<< (4 : I64)) := by
      rw [i64Shl_ok (by decide) (by decide)]; rfl
    simp only [hlt, ↓reduceIte, hshl, result_bind_ok, w_byte, derefMut_some, result_pure,
      array_push_eq_append_singleton]
    cases elem <;> rfl
  · simp only [hlt, ↓reduceIte, w_byte, derefMut_some, result_bind_ok, result_pure]
    cases elem <;>
      (dsimp only
       rw [(w_varint_exact _ (i64ToU64 count) fuel hfuel).2.1]
       simp only [result_bind_ok, array_push_eq_append_singleton, Array.append_assoc, ctypeCode]
       rfl)

/-- Theorem 18: `w_list_header` exact semantics on all valid writers with `count ≥ 0` (both short `< 15`
    and extended `≥ 15` branches), AND for `count ≥ 15`, reading the extended length varint with
    `Stage20ThriftCoreCaptured.read_varint` recovers `i64ToU64 count` verbatim! -/
theorem w_list_header_exact (w : CWriter) (hv : validWriter w)
    (id : I32) (count : I64) (hcount : 0 ≤ count.toInt) (elem : CType) (fuel : Nat) (hfuel : 11 ≤ fuel)
    (hwsize : (w.data.size : Int) + 32 ≤ i64MaxInt) :
    let idx := (w.depth - (1 : I64)).toInt.toNat
    ∃ hidx : idx < 32,
      let hdr := encodeFieldBytes (w.last[idx]'hidx) id CType.LIST
      w_list_header fuel (some w) id count elem =
        Result.ok (some {
          data := w.data ++ hdr ++ encodeListTailBytes count elem,
          last := w.last.set idx id hidx,
          depth := w.depth }) ∧
      (count.toInt ≥ 15 →
        (do
          let w1 ← w_list_header fuel (some w) id count elem
          let w1' ← derefMut w1
          let r0 ← TinyQueryVerified.Stage20ThriftCoreCaptured.creader w1'.data
          let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader :=
            { r0 with pos := Int64.ofInt ((w.data.size + hdr.size + 1 : Nat) : Int) }
          let res ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_varint fuel (some r1)
          return res.1) = Result.ok (i64ToU64 count)) := by
  obtain ⟨hidx, hwl⟩ := w_list_header_exact_no_size w hv id count hcount elem fuel (by omega)
  let hdr := encodeFieldBytes (w.last[(w.depth - (1 : I64)).toInt.toNat]'hidx) id CType.LIST
  have hhdr_sz : hdr.size ≤ 11 := encodeFieldBytes_size_le _ id CType.LIST
  have h0d : (0 : I64).toInt = 0 := by decide
  refine ⟨hidx, hwl, ?_⟩
  intro hge
  have hnotlt : ¬ (count < (15 : I64)) := by
    intro h
    have := Int64.lt_iff_toInt_lt.mp h
    have h15 : (15 : I64).toInt = 15 := by decide
    omega
  have htail : encodeListTailBytes count elem =
      #[(240 : U8) ||| ctypeCode elem] ++ encodeVarintSpec (i64ToU64 count) := by
    unfold encodeListTailBytes; simp [hnotlt]
  simp only [hwl, htail, result_bind_ok, derefMut_some]
  unfold TinyQueryVerified.Stage20ThriftCoreCaptured.creader
  simp only [result_pure, result_bind_ok]
  let pfx := w.data ++ hdr ++ #[(240 : U8) ||| ctypeCode elem]
  let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := {
    data := w.data ++ hdr ++ (#[(240 : U8) ||| ctypeCode elem] ++ encodeVarintSpec (i64ToU64 count)),
    pos := Int64.ofInt ((w.data.size + hdr.size + 1 : Nat) : Int) }
  have hb : (encodeVarintSpec (i64ToU64 count)).size ≤ 10 := (encodeVarintSpec_size_bounds (i64ToU64 count)).2
  have hread := TinyQueryVerified.Stage20ThriftCoreProof.read_varint_encode_roundtrip
    (i64ToU64 count) pfx #[] r1 fuel hfuel
    (by show w.data ++ hdr ++ (#[(240 : U8) ||| ctypeCode elem] ++ encodeVarintSpec (i64ToU64 count)) = _
        simp [pfx, encodeVarintSpec_eq_stage20, Array.append_assoc, Array.append_empty])
    (by show ((w.data ++ hdr ++ (#[(240 : U8) ||| ctypeCode elem] ++ encodeVarintSpec (i64ToU64 count))).size : Int) ≤ i64MaxInt
        simp only [Array.size_append]; simp; omega)
    (by simp only [pfx, Array.size_append]; simp
        exact i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hwsize; omega))
    (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
    (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
  change (do let res ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_varint fuel (some r1); return res.1) = _
  rw [hread]; rfl

/-- Theorem 19: `w_elem_begin`, `w_struct_begin`, and `w_struct_end` exact stack-frame
    semantics, plus balanced `w_struct_begin`/`w_struct_end` round-trip restoring `depth`
    and preserving outer `last[depth - 1] = id`. -/
theorem w_elem_begin_struct_begin_end_exact (w : CWriter)
    (h1 : 1 ≤ w.depth.toInt) (h31 : w.depth.toInt ≤ 31) (id : I32) (fuel : Nat) (hfuel : 10 ≤ fuel) :
    let d := w.depth.toInt.toNat
    let idx := (w.depth - (1 : I64)).toInt.toNat
    ∃ (hd : d < 32) (hidx : idx < 32),
      w_elem_begin (some w) =
        Result.ok (some { w with last := w.last.set d (0 : I32) hd, depth := w.depth + (1 : I64) }) ∧
      w_struct_begin fuel (some w) id =
        Result.ok (some {
          data := w.data ++ encodeFieldBytes (w.last[idx]'hidx) id CType.STRUCT,
          last := (w.last.set idx id hidx).set d (0 : I32) hd,
          depth := w.depth + (1 : I64) }) ∧
      (2 ≤ w.depth.toInt →
        w_struct_end (some w) =
          Result.ok (some { w with data := w.data.push (0 : U8), depth := w.depth - (1 : I64) })) ∧
      (do
        let w1 ← w_struct_begin fuel (some w) id
        w_struct_end w1) =
        Result.ok (some {
          data := (w.data ++ encodeFieldBytes (w.last[idx]'hidx) id CType.STRUCT).push (0 : U8),
          last := (w.last.set idx id hidx).set d (0 : I32) hd,
          depth := w.depth }) := by
  have hd : w.depth.toInt.toNat < 32 := by omega
  have h1i : (1 : I64).toInt = 1 := by decide
  have h0i : (0 : I64).toInt = 0 := by decide
  have h32i : (32 : I64).toInt = 32 := by decide
  have hsub : (w.depth - (1 : I64)).toInt = w.depth.toInt - 1 := by
    have h := i64_sub_toInt_of_range (a := w.depth) (b := (1 : I64)) (by rw [h1i]; omega) (by rw [h1i]; omega)
    rw [h, h1i]
  have hadd : (w.depth + (1 : I64)).toInt = w.depth.toInt + 1 := by
    have h := i64_add_toInt_of_range (a := w.depth) (b := (1 : I64)) (by rw [h1i]; omega) (by rw [h1i]; omega)
    rw [h, h1i]
  have hidx : (w.depth - (1 : I64)).toInt.toNat < 32 := by omega
  have hnot_lt0 : ¬ (w.depth < (0 : I64)) := by
    intro h; have := Int64.lt_iff_toInt_lt.mp h; omega
  have hnot_lt1 : ¬ (w.depth < (1 : I64)) := by
    intro h; have := Int64.lt_iff_toInt_lt.mp h; omega
  have hge32_f : decide (w.depth >= (32 : I64)) = false := by
    apply decide_eq_false
    intro h; have := Int64.le_iff_toInt_le.mp h; omega
  have helem : ∀ (u : CWriter), u.depth = w.depth →
      w_elem_begin (some u) =
        Result.ok (some { u with last := u.last.set w.depth.toInt.toNat (0 : I32) hd, depth := w.depth + (1 : I64) }) := by
    intro u hu
    unfold w_elem_begin
    have hset := fixedSetI64_eq (a := u.last) (idx := w.depth) (val := (0 : I32)) (by omega) hd
    simp only [derefMut_some, result_bind_ok, hu, hnot_lt0, hge32_f, Bool.false_eq_true, ↓reduceIte,
      hset, result_pure]
  have hend : ∀ (u : CWriter), 2 ≤ u.depth.toInt →
      w_struct_end (some u) =
        Result.ok (some { u with data := u.data.push (0 : U8), depth := u.depth - (1 : I64) }) := by
    intro u hu2
    have hnot_le1 : ¬ (u.depth ≤ (1 : I64)) := by
      intro h; have := Int64.le_iff_toInt_le.mp h; omega
    unfold w_struct_end w_byte
    simp only [derefMut_some, result_bind_ok, hnot_le1, ↓reduceIte, result_pure]
  obtain ⟨_, hwf, _, _⟩ := w_field_compact_and_extended_exact w ⟨h1, by omega⟩ id CType.STRUCT fuel hfuel
  have hsb : w_struct_begin fuel (some w) id =
      Result.ok (some {
        data := w.data ++ encodeFieldBytes (w.last[(w.depth - (1 : I64)).toInt.toNat]'hidx) id CType.STRUCT,
        last := (w.last.set (w.depth - (1 : I64)).toInt.toNat id hidx).set w.depth.toInt.toNat (0 : I32) hd,
        depth := w.depth + (1 : I64) }) := by
    unfold w_struct_begin
    simp only [derefMut_some, result_bind_ok, hnot_lt1, hge32_f, Bool.false_eq_true, ↓reduceIte,
      result_pure, hwf]
    rw [helem { data := w.data ++ encodeFieldBytes (w.last[(w.depth - (1 : I64)).toInt.toNat]'hidx) id CType.STRUCT,
                last := w.last.set (w.depth - (1 : I64)).toInt.toNat id hidx,
                depth := w.depth } rfl]
    rfl
  have hcancel : (w.depth + (1 : I64)) - (1 : I64) = w.depth := by
    apply Int64.toInt_inj.mp
    have hsub2 := i64_sub_toInt_of_range (a := w.depth + (1 : I64)) (b := (1 : I64))
      (by rw [hadd, h1i]; omega) (by rw [hadd, h1i]; omega)
    rw [hsub2, hadd, h1i]; omega
  refine ⟨hd, hidx, helem w rfl, hsb, hend w, ?_⟩
  simp only [hsb, result_bind_ok]
  rw [hend _ (by show 2 ≤ (w.depth + (1 : I64)).toInt; rw [hadd]; omega)]
  simp only [hcancel]

/-- Theorem 20: Nested struct frame isolation — opening a child struct (`w_struct_begin`),
    writing an arbitrary inner `i32` field (`w_i32`), and closing (`w_struct_end`) restores
    exact `depth` AND keeps the outer struct's `last[depth - 1]` equal to `outerId`. -/
theorem w_nested_struct_isolation (w : CWriter)
    (h1 : 1 ≤ w.depth.toInt) (h31 : w.depth.toInt ≤ 31)
    (outerId innerId innerVal : I32) (fuel : Nat) (hfuel : 10 ≤ fuel) :
    let idx := (w.depth - (1 : I64)).toInt.toNat
    ∃ (hidx : idx < 32) (w' : CWriter),
      (do
        let w1 ← w_struct_begin fuel (some w) outerId
        let w2 ← w_i32 fuel w1 innerId innerVal
        w_struct_end w2) = Result.ok (some w') ∧
      validWriter w' ∧
      w'.depth = w.depth ∧
      w'.last[idx]'hidx = outerId := by
  obtain ⟨hd, hidx, _, hsb, _, _⟩ := w_elem_begin_struct_begin_end_exact w h1 h31 outerId fuel hfuel
  have h1i : (1 : I64).toInt = 1 := by decide
  have hadd : (w.depth + (1 : I64)).toInt = w.depth.toInt + 1 := by
    have h := i64_add_toInt_of_range (a := w.depth) (b := (1 : I64)) (by rw [h1i]; omega) (by rw [h1i]; omega)
    rw [h, h1i]
  have hsub : (w.depth - (1 : I64)).toInt = w.depth.toInt - 1 := by
    have h := i64_sub_toInt_of_range (a := w.depth) (b := (1 : I64)) (by rw [h1i]; omega) (by rw [h1i]; omega)
    rw [h, h1i]
  have hcancel : (w.depth + (1 : I64)) - (1 : I64) = w.depth := by
    apply Int64.toInt_inj.mp
    have hsub2 := i64_sub_toInt_of_range (a := w.depth + (1 : I64)) (b := (1 : I64))
      (by rw [hadd, h1i]; omega) (by rw [hadd, h1i]; omega)
    rw [hsub2, hadd, h1i]; omega
  let w1 : CWriter := {
    data := w.data ++ encodeFieldBytes (w.last[(w.depth - (1 : I64)).toInt.toNat]'hidx) outerId CType.STRUCT,
    last := (w.last.set (w.depth - (1 : I64)).toInt.toNat outerId hidx).set w.depth.toInt.toNat (0 : I32) hd,
    depth := w.depth + (1 : I64) }
  have hv1 : validWriter w1 := ⟨by show 1 ≤ (w.depth + (1 : I64)).toInt; rw [hadd]; omega,
                                by show (w.depth + (1 : I64)).toInt ≤ 32; rw [hadd]; omega⟩
  obtain ⟨hidx1, hwf1, _, hne1⟩ := w_field_compact_and_extended_exact w1 hv1 innerId CType.I32 fuel hfuel
  have hwi : w_i32 fuel (some w1) innerId innerVal =
      Result.ok (some {
        data := w1.data ++ encodeFieldBytes (w1.last[(w1.depth - (1 : I64)).toInt.toNat]'hidx1) innerId CType.I32 ++
                encodeVarintSpec (zigzagEncodeSpec (i32ToI64 innerVal)),
        last := w1.last.set (w1.depth - (1 : I64)).toInt.toNat innerId hidx1,
        depth := w1.depth }) := by
    unfold w_i32
    simp only [hwf1, result_bind_ok, (w_zigzag_exact _ (i32ToI64 innerVal) fuel hfuel).2, result_pure]
  let w2 : CWriter := {
    data := w1.data ++ encodeFieldBytes (w1.last[(w1.depth - (1 : I64)).toInt.toNat]'hidx1) innerId CType.I32 ++
            encodeVarintSpec (zigzagEncodeSpec (i32ToI64 innerVal)),
    last := w1.last.set (w1.depth - (1 : I64)).toInt.toNat innerId hidx1,
    depth := w1.depth }
  let w' : CWriter := { w2 with data := w2.data.push (0 : U8), depth := w2.depth - (1 : I64) }
  refine ⟨hidx, w', ?_, ?_, ?_, ?_⟩
  · simp only [hsb, result_bind_ok]
    change (do let w2 ← w_i32 fuel (some w1) innerId innerVal; w_struct_end w2) = Result.ok (some w')
    rw [hwi]; simp only [result_bind_ok]
    have hnot_le1 : ¬ (w1.depth ≤ (1 : I64)) := by
      show ¬ ((w.depth + (1 : I64)) ≤ (1 : I64))
      intro h; have := Int64.le_iff_toInt_le.mp h; omega
    unfold w_struct_end w_byte
    simp only [derefMut_some, result_bind_ok, hnot_le1, ↓reduceIte, result_pure, w', w2]
  · exact ⟨by show 1 ≤ ((w.depth + (1 : I64)) - (1 : I64)).toInt; rw [hcancel]; omega,
           by show ((w.depth + (1 : I64)) - (1 : I64)).toInt ≤ 32; rw [hcancel]; omega⟩
  · exact hcancel
  · have hidx1_eq : (w1.depth - (1 : I64)).toInt.toNat = w.depth.toInt.toNat := by
      show ((w.depth + (1 : I64)) - (1 : I64)).toInt.toNat = _; rw [hcancel]
    have hdiff : (w.depth - (1 : I64)).toInt.toNat ≠ (w1.depth - (1 : I64)).toInt.toNat := by
      rw [hidx1_eq]; omega
    have hstep1 := hne1 (w.depth - (1 : I64)).toInt.toNat hidx hdiff
    show (w1.last.set (w1.depth - (1 : I64)).toInt.toNat innerId hidx1)[(w.depth - (1 : I64)).toInt.toNat]'hidx = outerId
    rw [hstep1]
    show ((w.last.set (w.depth - (1 : I64)).toInt.toNat outerId hidx).set w.depth.toInt.toNat (0 : I32) hd)[(w.depth - (1 : I64)).toInt.toNat]'hidx = outerId
    have hne_d : w.depth.toInt.toNat ≠ (w.depth - (1 : I64)).toInt.toNat := by omega
    rw [Vector.getElem_set_ne hd hidx hne_d, Vector.getElem_set_self]

-- =========================================================================
-- Group E: Parquet Page Headers & Snappy Encoder
-- =========================================================================

private theorem w_i32_compact_step (w : CWriter) (hv : validWriter w) (id val : I32) (fuel : Nat)
    (hfuel : 10 ≤ fuel) :
    let idx := (w.depth - (1 : I64)).toInt.toNat
    ∃ hidx : idx < 32,
      w_i32 fuel (some w) id val =
        Result.ok (some {
          data := w.data ++ encodeFieldBytes (w.last[idx]'hidx) id CType.I32 ++
                  encodeVarintSpec (zigzagEncodeSpec (i32ToI64 val)),
          last := w.last.set idx id hidx,
          depth := w.depth }) := by
  obtain ⟨hidx, hwf, _, _⟩ := w_field_compact_and_extended_exact w hv id CType.I32 fuel hfuel
  refine ⟨hidx, ?_⟩
  unfold w_i32
  simp only [hwf, result_bind_ok, (w_zigzag_exact _ (i32ToI64 val) fuel hfuel).2, result_pure]

private theorem validWriter_depth1 (d : OdinSlice U8) (l : Vector I32 32) :
    validWriter { data := d, last := l, depth := (1 : I64) } :=
  ⟨by show 1 ≤ (1 : I64).toInt; decide, by show (1 : I64).toInt ≤ 32; decide⟩

private theorem validWriter_depth2 (d : OdinSlice U8) (l : Vector I32 32) :
    validWriter { data := d, last := l, depth := (1 : I64) + (1 : I64) } :=
  ⟨by show 1 ≤ ((1 : I64) + (1 : I64)).toInt; decide,
   by show ((1 : I64) + (1 : I64)).toInt ≤ 32; decide⟩

/-- Theorem 21: `encode_dictionary_header` is universally UB-free for ALL
    `(values, page_len, uncompressed_len : I64)` (`fuel ≥ 10`) and emits the exact Thrift
    Compact Parquet DictionaryPageHeader wire bytes (`encodeDictHeaderSpec`). -/
theorem encode_dictionary_header_exact (values page_len uncompressed_len : I64)
    (fuel : Nat) (hfuel : 10 ≤ fuel) :
    encode_dictionary_header fuel values page_len uncompressed_len =
      Result.ok (encodeDictHeaderSpec values page_len uncompressed_len) := by
  have hf01 : encodeFieldBytes (0 : I32) (1 : I32) CType.I32 = #[0x15] := by decide
  have hf12 : encodeFieldBytes (1 : I32) (2 : I32) CType.I32 = #[0x15] := by decide
  have hf23 : encodeFieldBytes (2 : I32) (3 : I32) CType.I32 = #[0x15] := by decide
  have hf37 : encodeFieldBytes (3 : I32) (7 : I32) CType.STRUCT = #[0x4c] := by decide
  have h0idx : ((1 : I64) - (1 : I64)).toInt.toNat = 0 := by decide
  have h1idx : ((1 : I64) + (1 : I64) - (1 : I64)).toInt.toNat = 1 := by decide
  have h1d : (1 : I64).toInt.toNat = 1 := by decide
  have hstep1 := (w_i32_compact_step { depth := (1 : I64) } (validWriter_depth1 _ _) 1 2 fuel hfuel).2
  have hstep2 := (w_i32_compact_step
    { data := #[] ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (2 : I32))),
      last := (Vector.replicate 32 (0 : I32)).set 0 1 (by decide),
      depth := (1 : I64) } (validWriter_depth1 _ _) 2 (i64ToI32 uncompressed_len) fuel hfuel).2
  have hstep3 := (w_i32_compact_step
    { data := #[] ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (2 : I32))) ++
              #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 uncompressed_len))),
      last := ((Vector.replicate 32 (0 : I32)).set 0 1 (by decide)).set 0 2 (by decide),
      depth := (1 : I64) } (validWriter_depth1 _ _) 3 (i64ToI32 page_len) fuel hfuel).2
  have hsb := (w_elem_begin_struct_begin_end_exact
    { data := #[] ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (2 : I32))) ++
              #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 uncompressed_len))) ++
              #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 page_len))),
      last := (((Vector.replicate 32 (0 : I32)).set 0 1 (by decide)).set 0 2 (by decide)).set 0 3 (by decide),
      depth := (1 : I64) } (by show 1 ≤ (1 : I64).toInt; decide) (by show (1 : I64).toInt ≤ 31; decide) 7 fuel hfuel).2.2.2.1
  let l4 := ((((Vector.replicate 32 (0 : I32)).set 0 1 (by decide)).set 0 2 (by decide)).set 0 3 (by decide)).set 0 7 (by decide)
  let l4' := l4.set 1 0 (by decide)
  have hl4' : l4'[1]'(by decide) = (0 : I32) := by simp [l4']
  let d4 := #[] ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (2 : I32))) ++
            #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 uncompressed_len))) ++
            #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 page_len))) ++ #[0x4c]
  have hstep5 := (w_i32_compact_step { data := d4, last := l4', depth := (1 : I64) + (1 : I64) }
    (validWriter_depth2 _ _) 1 (i64ToI32 values) fuel hfuel).2
  have hstep6 := (w_i32_compact_step
    { data := d4 ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 values))),
      last := l4'.set 1 1 (by decide), depth := (1 : I64) + (1 : I64) }
    (validWriter_depth2 _ _) 2 0 fuel hfuel).2
  simp only [h0idx, h1idx, h1d, hl4', Vector.getElem_replicate, Vector.getElem_set_self, hf01, hf12, hf23, hf37]
    at hstep1 hstep2 hstep3 hsb hstep5 hstep6
  unfold encode_dictionary_header cwriter
  simp only [result_pure, result_bind_ok]
  rw [hstep1]; simp only [result_bind_ok, derefMut_some]
  rw [hstep2]; simp only [result_bind_ok, derefMut_some]
  rw [hstep3]; simp only [result_bind_ok, derefMut_some]
  rw [hsb]; simp only [result_bind_ok, derefMut_some]
  rw [hstep5]; simp only [result_bind_ok, derefMut_some]
  rw [hstep6]; simp only [result_bind_ok, derefMut_some, w_struct_end, w_byte,
    show ¬ ((1 : I64) + (1 : I64) ≤ (1 : I64)) by decide, ↓reduceIte, result_pure]
  have hfinal_eq :
      ((((d4 ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 values))) ++
          #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (0 : I32)))).push (0 : U8)).push (0 : U8))) =
      encodeDictHeaderSpec values page_len uncompressed_len := by
    unfold encodeDictHeaderSpec d4
    rw [Array.empty_append, array_push_eq_append_singleton, array_push_eq_append_singleton]
    have h00 : (#[(0 : U8)] : Array U8) ++ #[(0 : U8)] = #[0x00, 0x00] := rfl
    simp only [Array.append_assoc, h00]
  rw [hfinal_eq]
  have hsz : ((encodeDictHeaderSpec values page_len uncompressed_len).size : Int) ≤ i64MaxInt := by
    unfold encodeDictHeaderSpec
    have h1 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 (2 : I32)))).2
    have h2 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 (i64ToI32 uncompressed_len)))).2
    have h3 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 (i64ToI32 page_len)))).2
    have h4 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 (i64ToI32 values)))).2
    have h5 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 (0 : I32)))).2
    simp only [Array.size_append]; unfold i64MaxInt; simp; omega
  rw [sliceLen_eq hsz, result_bind_ok, sliceSub_full hsz]

/-- Theorem 22: `encode_page_header` is universally UB-free for ALL
    `(rows, page_len, uncompressed_len, encoding : I64)` (`fuel ≥ 10`) and emits the exact
    Thrift Compact Parquet DataPageHeader wire bytes (`encodePageHeaderSpec`). -/
theorem encode_page_header_exact (rows page_len uncompressed_len encoding : I64)
    (fuel : Nat) (hfuel : 10 ≤ fuel) :
    encode_page_header fuel rows page_len uncompressed_len encoding =
      Result.ok (encodePageHeaderSpec rows page_len uncompressed_len encoding) := by
  have hf01 : encodeFieldBytes (0 : I32) (1 : I32) CType.I32 = #[0x15] := by decide
  have hf12 : encodeFieldBytes (1 : I32) (2 : I32) CType.I32 = #[0x15] := by decide
  have hf23 : encodeFieldBytes (2 : I32) (3 : I32) CType.I32 = #[0x15] := by decide
  have hf34 : encodeFieldBytes (3 : I32) (4 : I32) CType.I32 = #[0x15] := by decide
  have hf35 : encodeFieldBytes (3 : I32) (5 : I32) CType.STRUCT = #[0x2c] := by decide
  have h0idx : ((1 : I64) - (1 : I64)).toInt.toNat = 0 := by decide
  have h1idx : ((1 : I64) + (1 : I64) - (1 : I64)).toInt.toNat = 1 := by decide
  have h1d : (1 : I64).toInt.toNat = 1 := by decide
  have hstep1 := (w_i32_compact_step { depth := (1 : I64) } (validWriter_depth1 _ _) 1 0 fuel hfuel).2
  have hstep2 := (w_i32_compact_step
    { data := #[] ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (0 : I32))),
      last := (Vector.replicate 32 (0 : I32)).set 0 1 (by decide),
      depth := (1 : I64) } (validWriter_depth1 _ _) 2 (i64ToI32 uncompressed_len) fuel hfuel).2
  have hstep3 := (w_i32_compact_step
    { data := #[] ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (0 : I32))) ++
              #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 uncompressed_len))),
      last := ((Vector.replicate 32 (0 : I32)).set 0 1 (by decide)).set 0 2 (by decide),
      depth := (1 : I64) } (validWriter_depth1 _ _) 3 (i64ToI32 page_len) fuel hfuel).2
  have hsb := (w_elem_begin_struct_begin_end_exact
    { data := #[] ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (0 : I32))) ++
              #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 uncompressed_len))) ++
              #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 page_len))),
      last := (((Vector.replicate 32 (0 : I32)).set 0 1 (by decide)).set 0 2 (by decide)).set 0 3 (by decide),
      depth := (1 : I64) } (by show 1 ≤ (1 : I64).toInt; decide) (by show (1 : I64).toInt ≤ 31; decide) 5 fuel hfuel).2.2.2.1
  let l4 := ((((Vector.replicate 32 (0 : I32)).set 0 1 (by decide)).set 0 2 (by decide)).set 0 3 (by decide)).set 0 5 (by decide)
  let l4' := l4.set 1 0 (by decide)
  have hl4' : l4'[1]'(by decide) = (0 : I32) := by simp [l4']
  let d4 := #[] ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (0 : I32))) ++
            #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 uncompressed_len))) ++
            #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 page_len))) ++ #[0x2c]
  have hstep5 := (w_i32_compact_step { data := d4, last := l4', depth := (1 : I64) + (1 : I64) }
    (validWriter_depth2 _ _) 1 (i64ToI32 rows) fuel hfuel).2
  have hstep6 := (w_i32_compact_step
    { data := d4 ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 rows))),
      last := l4'.set 1 1 (by decide), depth := (1 : I64) + (1 : I64) }
    (validWriter_depth2 _ _) 2 (i64ToI32 encoding) fuel hfuel).2
  have hstep7 := (w_i32_compact_step
    { data := d4 ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 rows))) ++
              #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 encoding))),
      last := (l4'.set 1 1 (by decide)).set 1 2 (by decide), depth := (1 : I64) + (1 : I64) }
    (validWriter_depth2 _ _) 3 3 fuel hfuel).2
  have hstep8 := (w_i32_compact_step
    { data := d4 ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 rows))) ++
              #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 encoding))) ++
              #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (3 : I32))),
      last := ((l4'.set 1 1 (by decide)).set 1 2 (by decide)).set 1 3 (by decide), depth := (1 : I64) + (1 : I64) }
    (validWriter_depth2 _ _) 4 3 fuel hfuel).2
  simp only [h0idx, h1idx, h1d, hl4', Vector.getElem_replicate, Vector.getElem_set_self, hf01, hf12, hf23, hf34, hf35]
    at hstep1 hstep2 hstep3 hsb hstep5 hstep6 hstep7 hstep8
  unfold encode_page_header cwriter
  simp only [result_pure, result_bind_ok]
  rw [hstep1]; simp only [result_bind_ok, derefMut_some]
  rw [hstep2]; simp only [result_bind_ok, derefMut_some]
  rw [hstep3]; simp only [result_bind_ok, derefMut_some]
  rw [hsb]; simp only [result_bind_ok, derefMut_some]
  rw [hstep5]; simp only [result_bind_ok, derefMut_some]
  rw [hstep6]; simp only [result_bind_ok, derefMut_some]
  rw [hstep7]; simp only [result_bind_ok, derefMut_some]
  rw [hstep8]; simp only [result_bind_ok, derefMut_some, w_struct_end, w_byte,
    show ¬ ((1 : I64) + (1 : I64) ≤ (1 : I64)) by decide, ↓reduceIte, result_pure]
  have hfinal_eq :
      ((((d4 ++ #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 rows))) ++
          #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (i64ToI32 encoding))) ++
          #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (3 : I32))) ++
          #[0x15] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (3 : I32)))).push (0 : U8)).push (0 : U8))) =
      encodePageHeaderSpec rows page_len uncompressed_len encoding := by
    unfold encodePageHeaderSpec d4
    rw [Array.empty_append, array_push_eq_append_singleton, array_push_eq_append_singleton]
    have h00 : (#[(0 : U8)] : Array U8) ++ #[(0 : U8)] = #[0x00, 0x00] := rfl
    simp only [Array.append_assoc, h00]
  rw [hfinal_eq]
  have hsz : ((encodePageHeaderSpec rows page_len uncompressed_len encoding).size : Int) ≤ i64MaxInt := by
    unfold encodePageHeaderSpec
    have h1 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 (0 : I32)))).2
    have h2 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 (i64ToI32 uncompressed_len)))).2
    have h3 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 (i64ToI32 page_len)))).2
    have h4 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 (i64ToI32 rows)))).2
    have h5 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 (i64ToI32 encoding)))).2
    have h6 := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 (3 : I32)))).2
    simp only [Array.size_append]; unfold i64MaxInt; simp; omega
  rw [sliceLen_eq hsz, result_bind_ok, sliceSub_full hsz]

-- Helper for `snappy_encode` loop
private def snappyCond (data : OdinSlice U8) : (I64 × OdinSlice U8 × CWriter) → Result Bool :=
  fun (__cst_67 : (I64 × (OdinSlice U8) × CWriter)) => do
    let (__cst_67_i, __cst_67_out, __cst_67_w) := __cst_67
    let i : I64 := __cst_67_i
    let _out : (OdinSlice U8) := __cst_67_out
    let _w : CWriter := __cst_67_w
    pure ((i < (← sliceLen (data))))

private def snappyBody (data : OdinSlice U8) :
    (I64 × OdinSlice U8 × CWriter) → Result (LoopStep (I64 × OdinSlice U8 × CWriter) (OdinSlice U8)) :=
  fun (__bst_68 : (I64 × (OdinSlice U8) × CWriter)) => do
    let (__bst_68_i, __bst_68_out, __bst_68_w) := __bst_68
    let mut i : I64 := __bst_68_i
    let mut out : (OdinSlice U8) := __bst_68_out
    let mut w : CWriter := __bst_68_w
    let __init_69 : I64 := (odinMinI64 ((60 : I64)) (((← sliceLen (data)) - i)))
    let mut chunk : I64 := __init_69
    out := (out).push ((i64ToU8 ((← i64Shl (((chunk - (1 : I64)))) ((2 : I64))))))
    out := ((out) ++ ((← sliceSub (data) (i) ((i + chunk)))))
    let __asgn_70 : I64 := chunk
    let __upd_71 : I64 := (i + __asgn_70)
    i := __upd_71
    return LoopStep.cont (i, out, w)

private theorem snappy_encode_eq_while (fuel : Nat) (data : OdinSlice U8) :
    snappy_encode fuel data = (do
      let w0 ← cwriter
      let n ← sliceLen data
      let w1 ← w_varint fuel (some w0) (i64ToU64 n)
      let w ← derefMut w1
      let wl ← sliceLen w.data
      let out0 ← sliceSub w.data (0 : I64) wl
      match ← whileLoop fuel (snappyCond data) (snappyBody data) ((0 : I64), #[] ++ out0, w) with
      | .ret r => return r
      | .done d => return (← sliceSub d.2.1 (0 : I64) (← sliceLen d.2.1))) := rfl

private theorem snappyChunksAux_size (data : OdinSlice U8) :
    ∀ (k i : Nat),
      i ≤ data.size →
      (data.size - i + 59) / 60 ≤ k →
      (snappyChunksAux data k i).size = (data.size - i) + (data.size - i + 59) / 60 := by
  intro k
  induction k with
  | zero =>
    intro i hi hrem
    have heq : i = data.size := by omega
    subst heq; simp [snappyChunksAux]
  | succ k' ih =>
    intro i hi hrem
    unfold snappyChunksAux
    by_cases hlt : i < data.size
    · simp only [hlt, ↓reduceIte, Array.size_append, Array.size_extract]
      have hsub : min (i + min 60 (data.size - i)) data.size - i = min 60 (data.size - i) := by omega
      rw [hsub]
      have hih := ih (i + min 60 (data.size - i)) (by omega) (by omega)
      rw [hih]
      simp; omega
    · simp only [hlt, ↓reduceIte]
      have heq : i = data.size := by omega
      subst heq; simp

private theorem snappyChunksAux_eq_of_ge (data : OdinSlice U8) :
    ∀ (k1 k2 i : Nat),
      i ≤ data.size →
      (data.size - i + 59) / 60 ≤ k1 →
      (data.size - i + 59) / 60 ≤ k2 →
      snappyChunksAux data k1 i = snappyChunksAux data k2 i := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 i hi h1 _
    have heq : i = data.size := by omega
    subst heq
    cases k2 <;> simp [snappyChunksAux]
  | succ k1' ih =>
    intro k2 i hi h1 h2
    cases k2 with
    | zero =>
      have heq : i = data.size := by omega
      subst heq; simp [snappyChunksAux]
    | succ k2' =>
      unfold snappyChunksAux
      by_cases hlt : i < data.size
      · simp only [hlt, ↓reduceIte]
        congr 1
        exact ih k2' (i + min 60 (data.size - i)) (by omega) (by omega) (by omega)
      · simp [hlt]

private theorem while_snappy_exact (data : OdinSlice U8) (hdata : (data.size : Int) ≤ i64MaxInt) :
    ∀ (fuel : Nat) (i : I64) (out : OdinSlice U8) (w : CWriter),
      0 ≤ i.toInt → i.toInt ≤ (data.size : Int) →
      (data.size - i.toInt.toNat + 59) / 60 + 1 ≤ fuel →
      ∃ i' : I64,
        whileLoop fuel (snappyCond data) (snappyBody data) (i, out, w) =
          Result.ok (LoopOut.done (i', out ++ snappyChunksAux data fuel i.toInt.toNat, w)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hfuel; omega
  | succ fuel' ih =>
    intro i out w hi0 hile hfuel
    have hlen := sliceLen_eq hdata
    have hlenInt : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hdata; omega)
    by_cases hlt : i.toInt.toNat < data.size
    · have hcond_lt : i < Int64.ofInt (data.size : Int) :=
        Int64.lt_iff_toInt_lt.mpr (by rw [hlenInt]; omega)
      have hcond_true : decide (i < Int64.ofInt (data.size : Int)) = true := decide_eq_true hcond_lt
      have hcond : snappyCond data (i, out, w) = Result.ok true := by
        unfold snappyCond
        simp only [hlen, result_bind_ok, hcond_true, result_pure]
      have hrem_toInt : (Int64.ofInt (data.size : Int) - i).toInt = (data.size : Int) - i.toInt := by
        have hmax : (data.size : Int) ≤ 2 ^ 63 - 1 := hdata
        have h := i64_sub_toInt_of_range (a := Int64.ofInt (data.size : Int)) (b := i)
          (by rw [hlenInt]; omega) (by rw [hlenInt]; omega)
        rw [h, hlenInt]
      let chNat := min 60 (data.size - i.toInt.toNat)
      let chI64 : I64 := odinMinI64 (60 : I64) (Int64.ofInt (data.size : Int) - i)
      have hch_toInt : chI64.toInt = (chNat : Int) := by
        unfold chI64 odinMinI64
        have h60 : (60 : I64).toInt = 60 := by decide
        by_cases h60le : (60 : I64) ≤ (Int64.ofInt (data.size : Int) - i)
        · simp only [h60le, ↓reduceIte, h60]
          have := Int64.le_iff_toInt_le.mp h60le
          rw [h60, hrem_toInt] at this
          omega
        · simp only [h60le, ↓reduceIte, hrem_toInt]
          have hgt : ¬ (60 ≤ (data.size : Int) - i.toInt) := fun h =>
            h60le (Int64.le_iff_toInt_le.mpr (by rw [h60, hrem_toInt]; exact h))
          omega
      have hch_ge1 : 1 ≤ chNat := by omega
      have hch_le60 : chNat ≤ 60 := by omega
      have h1i : (1 : I64).toInt = 1 := by decide
      have hchm1_toInt : (chI64 - (1 : I64)).toInt = (chNat - 1 : Nat) := by
        have h := i64_sub_toInt_of_range (a := chI64) (b := (1 : I64))
          (by rw [hch_toInt, h1i]; omega) (by rw [hch_toInt, h1i]; omega)
        rw [h, hch_toInt, h1i]; omega
      have hshl2 : i64Shl (chI64 - (1 : I64)) (2 : I64) = Result.ok ((chI64 - (1 : I64)) <<< (2 : I64)) := by
        rw [i64Shl_ok (by decide) (by decide)]; rfl
      have htag_eq : i64ToU8 ((chI64 - (1 : I64)) <<< (2 : I64)) = UInt8.ofNat ((chNat - 1) * 4) := by
        have hsh_toInt : ((chI64 - (1 : I64)) <<< (2 : I64)).toInt = (((chNat - 1) * 4 : Nat) : Int) := by
          have hbv : ((chI64 - (1 : I64)) <<< (2 : I64)).toBitVec = (chI64 - (1 : I64)).toBitVec <<< 2 := rfl
          have hu1 := i64ToU64_of_nonneg (x := chI64 - (1 : I64)) (by rw [hchm1_toInt]; omega)
          have hnat1 : (chI64 - (1 : I64)).toBitVec.toNat = chNat - 1 := by
            have := congrArg UInt64.toNat hu1
            rw [u64_ofNat_toNat (by omega)] at this
            have h1' : (i64ToU64 (chI64 - (1 : I64))).toNat = (chI64 - (1 : I64)).toBitVec.toNat := by
              rw [← UInt64.toNat_toBitVec]; rfl
            rw [h1'] at this
            rw [hchm1_toInt] at this
            simpa using this
          have hint : ((chI64 - (1 : I64)) <<< (2 : I64)).toInt =
              (((chI64 - (1 : I64)) <<< (2 : I64)).toBitVec).toInt := rfl
          rw [hint, hbv, BitVec.toInt_eq_toNat_cond, BitVec.toNat_shiftLeft, hnat1, Nat.shiftLeft_eq]
          have hlt2 : 2 * (((chNat - 1) * 2 ^ 2) % 2 ^ 64) < 2 ^ 64 := by
            have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp only [hlt2, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]
        have hu2 := i64ToU64_of_nonneg (x := (chI64 - (1 : I64)) <<< (2 : I64)) (by rw [hsh_toInt]; omega)
        unfold i64ToU8
        change (i64ToU64 ((chI64 - (1 : I64)) <<< (2 : I64))).toUInt8 = _
        rw [hu2, hsh_toInt]
        apply UInt8.toNat_inj.mp
        have htn : ((((chNat - 1) * 4 : Nat) : Int)).toNat = (chNat - 1) * 4 := Int.toNat_natCast _
        rw [htn, UInt64.toNat_toUInt8, u64_ofNat_toNat (by omega), UInt8.toNat_ofNat']
      have hi_add : (i + chI64).toInt = i.toInt + (chNat : Int) := by
        have h := i64_add_toInt_of_range (a := i) (b := chI64)
          (by rw [hch_toInt]; omega) (by rw [hch_toInt]; unfold i64MaxInt at hdata; omega)
        rw [h, hch_toInt]
      have hsub_eq := sliceSub_eq (s := data) (lo := i) (hi := i + chI64) hi0 (by rw [hi_add]; omega) (by rw [hi_add]; omega)
      have hhi_nat : (i + chI64).toInt.toNat = i.toInt.toNat + chNat := by rw [hi_add]; omega
      rw [hhi_nat] at hsub_eq
      let out1 := (out.push (UInt8.ofNat ((chNat - 1) * 4))) ++ data.extract i.toInt.toNat (i.toInt.toNat + chNat)
      have hbody : snappyBody data (i, out, w) = Result.ok (LoopStep.cont (i + chI64, out1, w)) := by
        unfold snappyBody
        simp only [hlen, result_bind_ok, hshl2, htag_eq, hsub_eq, result_pure, chI64, out1]
      obtain ⟨i', hrec⟩ := ih (i + chI64) out1 w (by rw [hi_add]; omega) (by rw [hi_add]; omega)
        (by rw [hhi_nat]; omega)
      have hsc : snappyChunksAux data (fuel' + 1) i.toInt.toNat =
          (#[UInt8.ofNat ((chNat - 1) * 4)] ++ data.extract i.toInt.toNat (i.toInt.toNat + chNat)) ++
          snappyChunksAux data fuel' (i.toInt.toNat + chNat) := by
        show (if i.toInt.toNat < data.size then _ else #[]) = _
        simp only [hlt, ↓reduceIte, chNat]
      refine ⟨i', ?_⟩
      simp only [whileLoop, hcond, result_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hbody, hrec, hhi_nat]
      rw [hsc]
      congr 4
      show (out.push (UInt8.ofNat ((chNat - 1) * 4)) ++ data.extract i.toInt.toNat (i.toInt.toNat + chNat)) ++
           snappyChunksAux data fuel' (i.toInt.toNat + chNat) =
           out ++ ((#[UInt8.ofNat ((chNat - 1) * 4)] ++ data.extract i.toInt.toNat (i.toInt.toNat + chNat)) ++
           snappyChunksAux data fuel' (i.toInt.toNat + chNat))
      rw [array_push_eq_append_singleton]
      simp only [Array.append_assoc]
    · have hnotlt : ¬ (i < Int64.ofInt (data.size : Int)) := by
        intro h
        have := Int64.lt_iff_toInt_lt.mp h
        rw [hlenInt] at this; omega
      have hcond : snappyCond data (i, out, w) = Result.ok false := by
        unfold snappyCond
        simp only [hlen, result_bind_ok, decide_eq_false hnotlt, result_pure]
      refine ⟨i, ?_⟩
      simp only [whileLoop, hcond, result_bind_ok, Bool.not_false, ↓reduceIte]
      unfold snappyChunksAux
      simp only [hlt, ↓reduceIte, Array.append_empty]

/-- Theorem 23: `snappy_encode` exact wire output (`snappyEncodeSpec`), exact output byte count
    `encodeVarintSpec(n).size + n + (n + 59) / 60`, AND cross-module header round-trip:
    `Stage20ThriftCoreCaptured.read_varint` on `creader (snappy_encode fuel data)` recovers
    `UInt64.ofNat data.size` with `err = .None`! -/
theorem snappy_encode_exact_and_varint_header_roundtrip (data : OdinSlice U8) (fuel : Nat)
    (hfuel : data.size / 60 + 11 ≤ fuel)
    (hsize : (data.size : Int) + ((data.size + 59) / 60 : Nat) + 10 ≤ i64MaxInt) :
    snappy_encode fuel data = Result.ok (snappyEncodeSpec data) ∧
    (snappyEncodeSpec data).size = (encodeVarintSpec (UInt64.ofNat data.size)).size + data.size + (data.size + 59) / 60 ∧
    (do
      let enc ← snappy_encode fuel data
      let r0 ← TinyQueryVerified.Stage20ThriftCoreCaptured.creader enc
      let res ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_varint fuel (some r0)
      let r1' ← derefMut res.2
      return (res.1, r1'.err)) = Result.ok (UInt64.ofNat data.size, TinyQueryVerified.Stage20ThriftCoreCaptured.Error.None) := by
  have hdata_sz : (data.size : Int) ≤ i64MaxInt := by omega
  have hlen := sliceLen_eq hdata_sz
  have hlenInt : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hdata_sz; omega)
  have hu : i64ToU64 (Int64.ofInt (data.size : Int)) = UInt64.ofNat data.size := by
    rw [i64ToU64_of_nonneg (by rw [hlenInt]; omega), hlenInt]; simp
  have hv_sz := encodeVarintSpec_size_bounds (UInt64.ofNat data.size)
  have hv_le : ((encodeVarintSpec (UInt64.ofNat data.size)).size : Int) ≤ i64MaxInt := by
    unfold i64MaxInt; omega
  have hwv := (w_varint_exact { depth := (1 : I64) } (UInt64.ofNat data.size) fuel (by omega)).2.1
  have hchunks_sz := snappyChunksAux_size data (data.size / 60 + 1) 0 (Nat.zero_le _) (by omega)
  have hspec_sz : (snappyEncodeSpec data).size =
      (encodeVarintSpec (UInt64.ofNat data.size)).size + data.size + (data.size + 59) / 60 := by
    unfold snappyEncodeSpec
    rw [Array.size_append, hchunks_sz]
    simp; omega
  have h0d : (0 : I64).toInt = 0 := by decide
  have hsn : snappy_encode fuel data = Result.ok (snappyEncodeSpec data) := by
    rw [snappy_encode_eq_while]
    unfold cwriter
    simp only [result_pure, result_bind_ok, hlen, hu, hwv, derefMut_some, Array.empty_append,
      sliceLen_eq hv_le, sliceSub_full hv_le]
    obtain ⟨i', hwh⟩ := while_snappy_exact data hdata_sz fuel (0 : I64)
      (encodeVarintSpec (UInt64.ofNat data.size))
      { data := encodeVarintSpec (UInt64.ofNat data.size), depth := (1 : I64) }
      (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
      (by show (0 : I64).toInt ≤ _; rw [h0d]; omega)
      (by rw [show (0 : I64).toInt.toNat = 0 by decide]; omega)
    have heq := snappyChunksAux_eq_of_ge data fuel (data.size / 60 + 1) 0
      (Nat.zero_le _) (by omega) (by omega)
    rw [show (0 : I64).toInt.toNat = 0 by decide, heq] at hwh
    rw [hwh]; simp only [result_bind_ok]
    have hout_le : ((snappyEncodeSpec data).size : Int) ≤ i64MaxInt := by rw [hspec_sz]; omega
    change sliceLen (snappyEncodeSpec data) >>= (fun hi => sliceSub (snappyEncodeSpec data) (0 : I64) hi) = _
    rw [sliceLen_eq hout_le, result_bind_ok, sliceSub_full hout_le]
  refine ⟨hsn, hspec_sz, ?_⟩
  simp only [hsn, result_bind_ok]
  unfold TinyQueryVerified.Stage20ThriftCoreCaptured.creader
  simp only [result_pure, result_bind_ok]
  let r0 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := { data := snappyEncodeSpec data }
  have hread := TinyQueryVerified.Stage20ThriftCoreProof.read_varint_encode_roundtrip
    (UInt64.ofNat data.size) #[] (snappyChunksAux data (data.size / 60 + 1) 0) r0 fuel (by omega)
    (by show snappyEncodeSpec data = _
        unfold snappyEncodeSpec; rw [encodeVarintSpec_eq_stage20, Array.empty_append])
    (by show ((snappyEncodeSpec data).size : Int) ≤ i64MaxInt; rw [hspec_sz]; omega)
    (by show (0 : I64).toInt = _; rw [h0d]; simp)
    (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
    (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
  change (do let res ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_varint fuel (some r0)
             let r1' ← derefMut res.2; return (res.1, r1'.err)) = _
  rw [hread]; rfl

-- =========================================================================
-- Group F: Machine-Checked Fix-Correctness Proofs for Patched `writer.odin`
-- =========================================================================

/-- Theorem 24 (FIX #1 in `writer.odin` — `w_list_header` rejects negative `count` as a clean no-op):
    For ALL writers `w` (even invalid depth or `none`), ALL `id`, ALL `elem`, and EVERY `count < 0`,
    `w_list_header` returns `Result.ok w` unchanged — emitting zero bytes and zero `0xf0` sentinel
    corruption (`-1`, `-2`, `-16` all leave `cwriter()` empty). -/
theorem fix_w_list_header_negative_count_noop (elem : CType) (fuel : Nat) :
    (∀ (w : Option CWriter) (id : I32) (count : I64), count.toInt < 0 →
      w_list_header fuel w id count elem = Result.ok w) ∧
    (do let w0 ← cwriter; let w1 ← w_list_header fuel (some w0) 1 (-1 : I64) elem; return (← derefMut w1).data) =
      Result.ok #[] ∧
    (do let w0 ← cwriter; let w1 ← w_list_header fuel (some w0) 1 (-2 : I64) elem; return (← derefMut w1).data) =
      Result.ok #[] ∧
    (do let w0 ← cwriter; let w1 ← w_list_header fuel (some w0) 1 (-16 : I64) elem; return (← derefMut w1).data) =
      Result.ok #[] := by
  have hnoop : ∀ (w : Option CWriter) (id : I32) (count : I64), count.toInt < 0 →
      w_list_header fuel w id count elem = Result.ok w := by
    intro w id count hneg
    have hlt0 : count < (0 : I64) := Int64.lt_iff_toInt_lt.mpr (by rw [show (0 : I64).toInt = 0 by decide]; omega)
    unfold w_list_header
    simp only [hlt0, ↓reduceIte, result_pure]
  refine ⟨hnoop, ?_, ?_, ?_⟩
  · unfold cwriter; simp only [result_pure, result_bind_ok, hnoop _ _ (-1 : I64) (by decide), derefMut_some]
  · unfold cwriter; simp only [result_pure, result_bind_ok, hnoop _ _ (-2 : I64) (by decide), derefMut_some]
  · unfold cwriter; simp only [result_pure, result_bind_ok, hnoop _ _ (-16 : I64) (by decide), derefMut_some]

/-- Theorem 25 (FIX #2 in `writer.odin` — `w_field` non-wrapping `i64` delta):
    1. Universally, `w_field` takes the 1-byte compact branch iff the exact mathematical difference
       `1 ≤ id.toInt - prevId.toInt ≤ 15` (zero 32-bit wraparound!).
    2. For `last[0] = 2147483647` (`i32Max`) and `id = -2147483648` (`i32Min`), `w_field` now
       emits the exact 6-byte extended encoding `#[0x05] ++ encodeVarintSpec(zigzag(-2147483648))`
       (NOT the bogus 1-byte `0x15`), AND `Stage20ThriftCoreCaptured.read_i32` recovers
       `-2147483648` verbatim! -/
theorem fix_w_field_i64_delta_no_wraparound (fuel : Nat) (hfuel : 11 ≤ fuel) :
    (∀ prevId id : I32,
      ((i32ToI64 id - i32ToI64 prevId) > (0 : I64) && (i32ToI64 id - i32ToI64 prevId) <= (15 : I64)) = true ↔
      (1 ≤ id.toInt - prevId.toInt ∧ id.toInt - prevId.toInt ≤ 15)) ∧
    (let wMax : CWriter := { last := (Vector.replicate 32 (0 : I32)).set 0 (2147483647 : I32) (by decide), depth := (1 : I64) }
     (do let w1 ← w_field fuel (some wMax) (-2147483648 : I32) CType.I32; return (← derefMut w1).data) =
       Result.ok (#[0x05] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (-2147483648 : I32)))) ∧
     (do
       let w1 ← w_field fuel (some wMax) (-2147483648 : I32) CType.I32
       let w1' ← derefMut w1
       let r0 ← TinyQueryVerified.Stage20ThriftCoreCaptured.creader w1'.data
       let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := { r0 with pos := (1 : I64) }
       let res ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_i32 fuel (some r1)
       return res.1) = Result.ok (-2147483648 : I32)) := by
  have hiff : ∀ prevId id : I32,
      ((i32ToI64 id - i32ToI64 prevId) > (0 : I64) && (i32ToI64 id - i32ToI64 prevId) <= (15 : I64)) = true ↔
      (1 ≤ id.toInt - prevId.toInt ∧ id.toInt - prevId.toInt ≤ 15) := by
    intro prevId id
    have hlo1 := Int32.le_toInt id; have hhi1 := Int32.toInt_lt id
    have hlo2 := Int32.le_toInt prevId; have hhi2 := Int32.toInt_lt prevId
    have hi1 : (i32ToI64 id).toInt = id.toInt := Int32.toInt_toInt64 id
    have hi2 : (i32ToI64 prevId).toInt = prevId.toInt := Int32.toInt_toInt64 prevId
    have hsub : (i32ToI64 id - i32ToI64 prevId).toInt = id.toInt - prevId.toInt := by
      have h := i64_sub_toInt_of_range (a := i32ToI64 id) (b := i32ToI64 prevId)
        (by rw [hi1, hi2]; omega) (by rw [hi1, hi2]; omega)
      rw [h, hi1, hi2]
    have h0i : (0 : I64).toInt = 0 := by decide
    have h15i : (15 : I64).toInt = 15 := by decide
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, Int64.lt_iff_toInt_lt,
      Int64.le_iff_toInt_le, hsub, h0i, h15i]
    omega
  refine ⟨hiff, ?_, ?_⟩
  · let wMax : CWriter := { last := (Vector.replicate 32 (0 : I32)).set 0 (2147483647 : I32) (by decide), depth := (1 : I64) }
    have h0idx : ((1 : I64) - (1 : I64)).toInt.toNat = 0 := by decide
    obtain ⟨_, hwf, _, _⟩ := w_field_compact_and_extended_exact wMax (validWriter_depth1 _ _) (-2147483648 : I32) CType.I32 fuel (by omega)
    have henc : encodeFieldBytes (2147483647 : I32) (-2147483648 : I32) CType.I32 =
        #[0x05] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (-2147483648 : I32))) := by
      unfold encodeFieldBytes
      have hnot : ¬ ((i32ToI64 (-2147483648 : I32) - i32ToI64 (2147483647 : I32)) > (0 : I64) &&
                     (i32ToI64 (-2147483648 : I32) - i32ToI64 (2147483647 : I32)) <= (15 : I64)) = true := by decide
      simp [hnot, ctypeCode]
    simp only [wMax, h0idx, Vector.getElem_set_self, henc] at hwf
    simp only [hwf, result_bind_ok, derefMut_some, result_pure, Array.empty_append]
  · let wMax : CWriter := { last := (Vector.replicate 32 (0 : I32)).set 0 (2147483647 : I32) (by decide), depth := (1 : I64) }
    have h0idx : ((1 : I64) - (1 : I64)).toInt.toNat = 0 := by decide
    obtain ⟨_, hwf, _, _⟩ := w_field_compact_and_extended_exact wMax (validWriter_depth1 _ _) (-2147483648 : I32) CType.I32 fuel (by omega)
    have henc : encodeFieldBytes (2147483647 : I32) (-2147483648 : I32) CType.I32 =
        #[0x05] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (-2147483648 : I32))) := by
      unfold encodeFieldBytes
      have hnot : ¬ ((i32ToI64 (-2147483648 : I32) - i32ToI64 (2147483647 : I32)) > (0 : I64) &&
                     (i32ToI64 (-2147483648 : I32) - i32ToI64 (2147483647 : I32)) <= (15 : I64)) = true := by decide
      simp [hnot, ctypeCode]
    simp only [wMax, h0idx, Vector.getElem_set_self, henc] at hwf
    simp only [hwf, result_bind_ok, derefMut_some, Array.empty_append]
    unfold TinyQueryVerified.Stage20ThriftCoreCaptured.creader
    simp only [result_pure, result_bind_ok]
    let r1 : TinyQueryVerified.Stage20ThriftCoreCaptured.CReader := {
      data := #[0x05] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (-2147483648 : I32))),
      pos := (1 : I64) }
    have h0d : (0 : I64).toInt = 0 := by decide
    have h1d : (1 : I64).toInt = 1 := by decide
    have hi32eq : i32ToI64 (-2147483648 : I32) = Int64.ofInt ((-2147483648 : I32).toInt) := by decide
    have hread := TinyQueryVerified.Stage20ThriftCoreProof.read_i32_exact_and_roundtrip.1
      (-2147483648 : I32) #[0x05] #[] r1 fuel hfuel
      (by show #[0x05] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (-2147483648 : I32))) = _
          rw [hi32eq, encodeVarintSpec_eq_stage20, zigzagEncodeSpec_eq_stage20, Array.append_empty])
      (by show ((#[0x05] ++ encodeVarintSpec (zigzagEncodeSpec (i32ToI64 (-2147483648 : I32)))).size : Int) ≤ i64MaxInt
          have hb := (encodeVarintSpec_size_bounds (zigzagEncodeSpec (i32ToI64 (-2147483648 : I32)))).2
          simp only [Array.size_append]; unfold i64MaxInt; simp; omega)
      (by show (1 : I64).toInt = _; rw [h1d]; rfl)
      (by show 0 ≤ (0 : I64).toInt; rw [h0d]; omega)
      (by show (0 : I64).toInt ≤ 32; rw [h0d]; omega) rfl
    change (do let res ← TinyQueryVerified.Stage20ThriftCoreCaptured.read_i32 fuel (some r1); return res.1) = _
    rw [hread]; rfl

/-- Theorem 26 (FIX #3 in `writer.odin` — universal depth-bounds UB elimination & `validWriter` preservation):
    1. Out-of-range depths in `w_field`, `w_elem_begin`, `w_struct_begin`, and `w_struct_end` are
       universally safe no-ops (`Result.ok (some w)`) with ZERO fixed-array OOB/underflow UB.
    2. All four procedures unconditionally preserve `validWriter` (`1 ≤ depth ≤ 32`).
    3. Previously-panicking sequences (`depth = 32` overflow, repeated `w_struct_end` on fresh `cwriter()`)
       all succeed cleanly without UB. -/
theorem fix_depth_bounds_no_ub_and_invariant (fuel : Nat) (hfuel : 10 ≤ fuel) :
    (∀ (w : CWriter) (id : I32) (typ : CType), ¬ validWriter w →
      w_field fuel (some w) id typ = Result.ok (some w)) ∧
    (∀ (w : CWriter), (w.depth.toInt < 0 ∨ w.depth.toInt ≥ 32) →
      w_elem_begin (some w) = Result.ok (some w)) ∧
    (∀ (w : CWriter) (id : I32), (w.depth.toInt < 1 ∨ w.depth.toInt ≥ 32) →
      w_struct_begin fuel (some w) id = Result.ok (some w)) ∧
    (∀ (w : CWriter), w.depth.toInt ≤ 1 →
      w_struct_end (some w) = Result.ok (some w)) ∧
    (∀ (w : CWriter), validWriter w →
      (∃ w1, w_elem_begin (some w) = Result.ok (some w1) ∧ validWriter w1) ∧
      (∀ id, ∃ w2, w_struct_begin fuel (some w) id = Result.ok (some w2) ∧ validWriter w2) ∧
      (∃ w3, w_struct_end (some w) = Result.ok (some w3) ∧ validWriter w3)) ∧
    w_elem_begin (some { depth := (32 : I64) }) = Result.ok (some { depth := (32 : I64) }) ∧
    w_struct_begin fuel (some { depth := (32 : I64) }) 1 = Result.ok (some { depth := (32 : I64) }) ∧
    (do let w0 ← cwriter; let w1 ← w_struct_end (some w0); let w2 ← w_field fuel w1 1 CType.I32; return (← derefMut w2).data) =
      Result.ok #[0x15] ∧
    (do let w0 ← cwriter; let w1 ← w_struct_end (some w0); let w2 ← w_struct_end w1; let w3 ← w_elem_begin w2; return (← derefMut w3).depth) =
      Result.ok (2 : I64) := by
  have h0i : (0 : I64).toInt = 0 := by decide
  have h1i : (1 : I64).toInt = 1 := by decide
  have h32i : (32 : I64).toInt = 32 := by decide
  have hwf_noop : ∀ (w : CWriter) (id : I32) (typ : CType), ¬ validWriter w →
      w_field fuel (some w) id typ = Result.ok (some w) := by
    intro w id typ hnv
    unfold validWriter at hnv
    unfold w_field
    by_cases hlt : w.depth.toInt < 1
    · have h1 : w.depth < (1 : I64) := Int64.lt_iff_toInt_lt.mpr (by omega)
      simp only [derefMut_some, result_bind_ok, h1, ↓reduceIte, result_pure]
    · have hnotlt : ¬ (w.depth < (1 : I64)) := fun h => hlt (by have := Int64.lt_iff_toInt_lt.mp h; omega)
      have hgt : decide (w.depth > (32 : I64)) = true :=
        decide_eq_true (Int64.lt_iff_toInt_lt.mpr (by omega))
      simp only [derefMut_some, result_bind_ok, hnotlt, hgt, ↓reduceIte, result_pure]
  have heb_noop : ∀ (w : CWriter), (w.depth.toInt < 0 ∨ w.depth.toInt ≥ 32) →
      w_elem_begin (some w) = Result.ok (some w) := by
    intro w hbad
    unfold w_elem_begin
    by_cases hlt : w.depth.toInt < 0
    · have h1 : w.depth < (0 : I64) := Int64.lt_iff_toInt_lt.mpr (by omega)
      simp only [derefMut_some, result_bind_ok, h1, ↓reduceIte, result_pure]
    · have hnotlt : ¬ (w.depth < (0 : I64)) := fun h => hlt (by have := Int64.lt_iff_toInt_lt.mp h; omega)
      have hge : decide (w.depth >= (32 : I64)) = true :=
        decide_eq_true (Int64.le_iff_toInt_le.mpr (by omega))
      simp only [derefMut_some, result_bind_ok, hnotlt, hge, ↓reduceIte, result_pure]
  have hsb_noop : ∀ (w : CWriter) (id : I32), (w.depth.toInt < 1 ∨ w.depth.toInt ≥ 32) →
      w_struct_begin fuel (some w) id = Result.ok (some w) := by
    intro w id hbad
    unfold w_struct_begin
    by_cases hlt : w.depth.toInt < 1
    · have h1 : w.depth < (1 : I64) := Int64.lt_iff_toInt_lt.mpr (by omega)
      simp only [derefMut_some, result_bind_ok, h1, ↓reduceIte, result_pure]
    · have hnotlt : ¬ (w.depth < (1 : I64)) := fun h => hlt (by have := Int64.lt_iff_toInt_lt.mp h; omega)
      have hge : decide (w.depth >= (32 : I64)) = true :=
        decide_eq_true (Int64.le_iff_toInt_le.mpr (by omega))
      simp only [derefMut_some, result_bind_ok, hnotlt, hge, ↓reduceIte, result_pure]
  have hse_noop : ∀ (w : CWriter), w.depth.toInt ≤ 1 →
      w_struct_end (some w) = Result.ok (some w) := by
    intro w hle
    have hle1 : w.depth ≤ (1 : I64) := Int64.le_iff_toInt_le.mpr (by omega)
    unfold w_struct_end
    simp only [derefMut_some, result_bind_ok, hle1, ↓reduceIte, result_pure]
  refine ⟨hwf_noop, heb_noop, hsb_noop, hse_noop, ?_, ?_, ?_, ?_, ?_⟩
  · intro w ⟨h1, h32⟩
    refine ⟨?_, ?_, ?_⟩
    · by_cases h31 : w.depth.toInt ≤ 31
      · obtain ⟨hd, _, he, _, _, _⟩ := w_elem_begin_struct_begin_end_exact w h1 h31 0 fuel hfuel
        have hadd := i64_add_toInt_of_range (a := w.depth) (b := (1 : I64)) (by omega) (by omega)
        exact ⟨_, he, ⟨by show 1 ≤ (w.depth + (1 : I64)).toInt; rw [hadd]; omega,
                       by show (w.depth + (1 : I64)).toInt ≤ 32; rw [hadd]; omega⟩⟩
      · exact ⟨w, heb_noop w (Or.inr (by omega)), ⟨h1, h32⟩⟩
    · intro id
      by_cases h31 : w.depth.toInt ≤ 31
      · obtain ⟨hd, _, _, hs, _, _⟩ := w_elem_begin_struct_begin_end_exact w h1 h31 id fuel hfuel
        have hadd := i64_add_toInt_of_range (a := w.depth) (b := (1 : I64)) (by omega) (by omega)
        exact ⟨_, hs, ⟨by show 1 ≤ (w.depth + (1 : I64)).toInt; rw [hadd]; omega,
                       by show (w.depth + (1 : I64)).toInt ≤ 32; rw [hadd]; omega⟩⟩
      · exact ⟨w, hsb_noop w id (Or.inr (by omega)), ⟨h1, h32⟩⟩
    · by_cases h2 : 2 ≤ w.depth.toInt
      · have hnot_le1 : ¬ (w.depth ≤ (1 : I64)) := fun h => by have := Int64.le_iff_toInt_le.mp h; omega
        have hsub := i64_sub_toInt_of_range (a := w.depth) (b := (1 : I64)) (by omega) (by omega)
        refine ⟨{ w with data := w.data.push (0 : U8), depth := w.depth - (1 : I64) }, ?_,
          ⟨by show 1 ≤ (w.depth - (1 : I64)).toInt; rw [hsub]; omega,
           by show (w.depth - (1 : I64)).toInt ≤ 32; rw [hsub]; omega⟩⟩
        unfold w_struct_end w_byte
        simp only [derefMut_some, result_bind_ok, hnot_le1, ↓reduceIte, result_pure]
      · exact ⟨w, hse_noop w (by omega), ⟨h1, h32⟩⟩
  · exact heb_noop { depth := (32 : I64) } (Or.inr (by show (32 : I64).toInt ≥ 32; omega))
  · exact hsb_noop { depth := (32 : I64) } 1 (Or.inr (by show (32 : I64).toInt ≥ 32; omega))
  · unfold cwriter
    simp only [result_pure, result_bind_ok]
    rw [hse_noop { depth := (1 : I64) } (by show (1 : I64).toInt ≤ 1; omega)]
    simp only [result_bind_ok]
    obtain ⟨_, hwf, _, _⟩ := w_field_compact_and_extended_exact { depth := (1 : I64) } (validWriter_depth1 _ _) 1 CType.I32 fuel hfuel
    have h0idx : ((1 : I64) - (1 : I64)).toInt.toNat = 0 := by decide
    have hf01 : encodeFieldBytes (0 : I32) (1 : I32) CType.I32 = #[0x15] := by decide
    simp only [h0idx, Vector.getElem_replicate, hf01] at hwf
    simp only [hwf, result_bind_ok, derefMut_some, Array.empty_append]
  · unfold cwriter
    simp only [result_pure, result_bind_ok]
    rw [hse_noop { depth := (1 : I64) } (by show (1 : I64).toInt ≤ 1; omega)]
    simp only [result_bind_ok]
    rw [hse_noop { depth := (1 : I64) } (by show (1 : I64).toInt ≤ 1; omega)]
    simp only [result_bind_ok]
    obtain ⟨_, _, he, _, _, _⟩ := w_elem_begin_struct_begin_end_exact { depth := (1 : I64) }
      (by show 1 ≤ (1 : I64).toInt; decide) (by show (1 : I64).toInt ≤ 31; decide) 0 fuel hfuel
    simp only [he, result_bind_ok, derefMut_some]
    decide

end TinyQueryVerified.Stage25ParquetWriterProof
