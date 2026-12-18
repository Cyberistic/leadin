import LeadinTrusted.Semantics
import TinyQueryVerified.Stage25RegexpCaptured
import TinyQueryVerified.Stage25RegexpSpec

open LeadinTrusted
open TinyQueryVerified.Stage25RegexpCaptured
open TinyQueryVerified.Stage25RegexpSpec

namespace TinyQueryVerified.Stage25RegexpProof

/-! ### Private Arithmetic & Bit-Level Infrastructure -/

@[simp] private theorem res_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    ((Result.ok x) >>= f) = f x := rfl

@[simp] private theorem res_bind_ub {α β : Type} (m : String) (f : α → Result β) :
    ((Result.ub m) >>= f) = .ub m := rfl

@[simp] private theorem res_pure_eq {α : Type} (x : α) :
    (pure x : Result α) = .ok x := rfl

private theorem int64_toInt_ofInt_nonneg {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  have h1 : (Int64.ofInt (n : Int)).toInt = ((n : Int) : BitVec 64).toInt := rfl
  rw [h1]
  change BitVec.toInt (BitVec.ofInt 64 (n : Int)) = (n : Int)
  rw [BitVec.toInt_ofInt]
  have hmax : i64MaxInt = 9223372036854775807 := rfl
  simp only [Int.bmod]
  omega

private theorem int64_ofInt_add_nat {a b : Nat} (h : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    Int64.ofInt (a : Int) + Int64.ofInt (b : Int) = Int64.ofInt ((a + b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  have ha : (Int64.ofInt (a : Int)).toInt = (a : Int) := int64_toInt_ofInt_nonneg (by omega)
  have hb : (Int64.ofInt (b : Int)).toInt = (b : Int) := int64_toInt_ofInt_nonneg (by omega)
  have hab : (Int64.ofInt ((a + b : Nat) : Int)).toInt = ((a + b : Nat) : Int) :=
    int64_toInt_ofInt_nonneg h
  rw [hab]
  have hmax : i64MaxInt = 9223372036854775807 := rfl
  have hsum : (Int64.ofInt (a : Int) + Int64.ofInt (b : Int)).toInt =
      Int.bmod ((Int64.ofInt (a : Int)).toInt + (Int64.ofInt (b : Int)).toInt) (2 ^ 64) :=
    Int64.toInt_add _ _
  rw [hsum, ha, hb]
  simp only [Int.bmod]
  omega

private theorem int64_ofInt_add_one {a : Nat} (h : ((a + 1 : Nat) : Int) ≤ i64MaxInt) :
    Int64.ofInt (a : Int) + (1 : I64) = Int64.ofInt ((a + 1 : Nat) : Int) :=
  int64_ofInt_add_nat h

private theorem int64_ofInt_add_two {a : Nat} (h : ((a + 2 : Nat) : Int) ≤ i64MaxInt) :
    Int64.ofInt (a : Int) + (2 : I64) = Int64.ofInt ((a + 2 : Nat) : Int) :=
  int64_ofInt_add_nat h

private theorem array_get_congr {α : Type} (a : Array α) {i j : Nat}
    (hi : i < a.size) (hj : j < a.size) (h : i = j) : a[i]'hi = a[j]'hj := by
  subst h; rfl

private theorem derefMut_some {α : Type} (v : α) : derefMut (some v) = .ok v := rfl

private theorem int64_mul10_add_digit {m d : Nat} (hm : m ≤ 254) (hd : d < 10) :
    Int64.ofInt (m : Int) * (10 : I64) + Int64.ofInt (d : Int) =
      Int64.ofInt ((m * 10 + d : Nat) : Int) := by
  have hmax : i64MaxInt = 9223372036854775807 := rfl
  have hc1 : ((2 ^ 64 : Nat) + 1 : Int) / 2 = 9223372036854775808 := by decide
  have hc2 : ((2 ^ 64 : Nat) : Int) / 2 = 9223372036854775808 := by decide
  apply Int64.toInt_inj.mp
  have hm_eq : (Int64.ofInt (m : Int)).toInt = m := int64_toInt_ofInt_nonneg (by omega)
  have hd_eq : (Int64.ofInt (d : Int)).toInt = d := int64_toInt_ofInt_nonneg (by omega)
  have hres_eq : (Int64.ofInt ((m * 10 + d : Nat) : Int)).toInt = (m * 10 + d : Nat) :=
    int64_toInt_ofInt_nonneg (by omega)
  have h10 : (10 : I64).toInt = 10 := rfl
  have hmul : (Int64.ofInt (m : Int) * (10 : I64)).toInt = (m : Int) * 10 := by
    rw [Int64.toInt_mul, hm_eq, h10]
    exact Int.bmod_eq_of_le (m := 2 ^ 64) (by omega) (by omega)
  rw [Int64.toInt_add, hmul, hd_eq, hres_eq]
  have hmod := Int.bmod_eq_of_le (n := (m : Int) * 10 + (d : Int)) (m := 2 ^ 64)
    (by omega) (by omega)
  rw [hmod]
  omega

private theorem int64_lt_iff_toInt {a b : I64} : (a < b) ↔ a.toInt < b.toInt :=
  Int64.lt_iff_toInt_lt

private theorem int64_le_iff_toInt {a b : I64} : (a ≤ b) ↔ a.toInt ≤ b.toInt :=
  Int64.le_iff_toInt_le

private theorem int64_eq_iff_toInt {a b : I64} : a = b ↔ a.toInt = b.toInt :=
  ⟨fun h => by rw [h], Int64.toInt_inj.mp⟩

private theorem sliceLen_ok {α : Type} (s : Array α) (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt s.size) := by
  unfold sliceLen
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp [hnot]

private theorem sliceGet_ok {α : Type} (s : Array α) (i : Nat) (hi : i < s.size)
    (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt i) = .ok (s[i]'hi) := by
  unfold sliceGet
  have hto : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
    int64_toInt_ofInt_nonneg (by omega)
  simp [hto, hi]

private theorem i64ToU8_ofNat_small {n : Nat} (hn : n < 256) :
    i64ToU8 (Int64.ofInt (n : Int)) = UInt8.ofNat n := by
  have hmax : i64MaxInt = 9223372036854775807 := rfl
  unfold i64ToU8
  apply UInt8.toNat_inj.mp
  have h1 : (Int64.ofInt (n : Int)).toUInt64.toNat = n := by
    have hbv : (Int64.ofInt (n : Int)).toBitVec = BitVec.ofNat 64 n := by
      change BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n
      rfl
    have h2 : (Int64.ofInt (n : Int)).toUInt64.toBitVec = BitVec.ofNat 64 n := hbv
    change (Int64.ofInt (n : Int)).toUInt64.toBitVec.toNat = n
    rw [h2, BitVec.toNat_ofNat]
    omega
  simp [UInt64.toUInt8, h1]

private theorem u8_add32_toNat {b : U8} (hb : b.toNat + 32 < 256) :
    (b + (32 : U8)).toNat = b.toNat + 32 := by
  rw [UInt8.toNat_add]
  change (b.toNat + 32) % 256 = b.toNat + 32
  exact Nat.mod_eq_of_lt hb

private theorem u8_sub32_toNat {b : U8} (hb : 32 ≤ b.toNat) :
    (b - (32 : U8)).toNat = b.toNat - 32 := by
  have h := UInt8.toNat_sub_of_le b (32 : U8) hb
  simpa using h

private theorem u8_sub48_toNat {b : U8} (hb : 48 ≤ b.toNat) :
    (b - (48 : U8)).toNat = b.toNat - 48 := by
  have h := UInt8.toNat_sub_of_le b (48 : U8) hb
  simpa using h

private theorem u8_shr6_toNat (b : U8) : (b >>> (6 : U8)).toNat = b.toNat / 64 := by
  have h : (b >>> (6 : U8)).toNat = b.toNat >>> 6 := by
    rw [UInt8.toNat_shiftRight]
    simp
  rw [h, Nat.shiftRight_eq_div_pow]

private theorem u8_and63_toNat (b : U8) : (b &&& (63 : U8)).toNat = b.toNat % 64 := by
  have h : (b &&& (63 : U8)).toNat = b.toNat &&& 63 := UInt8.toNat_and b 63
  rw [h]
  have h63 : (63 : Nat) = 2 ^ 6 - 1 := by decide
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]

private theorem u8ToU64_and63 (b : U8) :
    u8ToU64 (b &&& (63 : U8)) = UInt64.ofNat (b.toNat % 64) := by
  apply UInt64.toNat_inj.mp
  have h : (b &&& (63 : U8)).toNat = b.toNat % 64 := u8_and63_toNat b
  unfold u8ToU64
  rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat', h]
  have hm : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  omega

private theorem u8ToU64_shr6 (b : U8) :
    u8ToU64 (b >>> (6 : U8)) = UInt64.ofNat (b.toNat / 64) := by
  apply UInt64.toNat_inj.mp
  have h : (b >>> (6 : U8)).toNat = b.toNat / 64 := u8_shr6_toNat b
  unfold u8ToU64
  rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat', h]
  have hb : b.toNat < 256 := b.toNat_lt
  omega

private theorem nat_testBit_one_succ (m : Nat) : Nat.testBit 1 (m + 1) = false := by
  have hpow : 1 < 2 ^ (m + 1) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le m))
    omega
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]

private theorem u64_bit_test_iff (w : U64) (k : Nat) (hk : k < 64) :
    ((w &&& ((1 : U64) <<< UInt64.ofNat k)) != (0 : U64)) = w.toBitVec.getLsbD k := by
  have hk64 : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']; omega
  have hshl : ((1 : U64) <<< UInt64.ofNat k).toBitVec = BitVec.ofNat 64 1 <<< k := by
    apply BitVec.eq_of_toNat_eq
    change ((1 : U64) <<< UInt64.ofNat k).toNat = (BitVec.ofNat 64 1 <<< k).toNat
    rw [UInt64.toNat_shiftLeft, BitVec.toNat_shiftLeft]
    simp [hk64, Nat.mod_eq_of_lt hk]
  have hand : (w &&& ((1 : U64) <<< UInt64.ofNat k)).toBitVec =
      w.toBitVec &&& (BitVec.ofNat 64 1 <<< k) := by
    rw [UInt64.toBitVec_and, hshl]
  cases hbit : w.toBitVec.getLsbD k
  · simp only [bne_eq_false_iff_eq]
    apply UInt64.toBitVec_inj.mp
    rw [hand]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
      UInt64.toBitVec_ofNat, BitVec.getLsbD_zero]
    by_cases hle : k ≤ i
    · by_cases heq : i = k
      · subst heq; simp [hbit]
      · have hgt : i - k ≠ 0 := by omega
        have hlsb : (BitVec.ofNat 64 1).getLsbD (i - k) = false := by
          rw [BitVec.getLsbD_ofNat]
          cases hd : i - k with
          | zero => omega
          | succ m => simp [nat_testBit_one_succ]
        simp [hle, hlsb]
    · simp [hle]
  · simp only [bne_iff_ne, ne_eq]
    intro hzero
    have hbv := congrArg UInt64.toBitVec hzero
    rw [hand] at hbv
    have hget := congrArg (fun x : BitVec 64 => x.getLsbD k) hbv
    simp [hk] at hget
    rw [BitVec.getLsbD_eq_getElem hk] at hbit
    rw [hbit] at hget
    contradiction

private theorem bsetHasSpec_eq_getLsbD (bs : ByteSet) (b : U8) :
    bsetHasSpec bs b = (bs[b.toNat / 64]'(by have := b.toNat_lt; omega)).toBitVec.getLsbD (b.toNat % 64) := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hwi : b.toNat / 64 < 4 := by omega
  have hmod : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold bsetHasSpec
  simp only [hwi, dite_true]
  exact u64_bit_test_iff (bs[b.toNat / 64]'hwi) (b.toNat % 64) hmod

private theorem byteSet_ext {a b : ByteSet}
    (h : ∀ c : U8, bsetHasSpec a c = bsetHasSpec b c) : a = b := by
  apply Vector.ext
  intro wi hwi
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let c : U8 := UInt8.ofNat (wi * 64 + k)
  have hc_lt : wi * 64 + k < 256 := by omega
  have hc_toNat : c.toNat = wi * 64 + k := by
    simp only [c, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt hc_lt
  have hdiv : c.toNat / 64 = wi := by omega
  have hmod : c.toNat % 64 = k := by omega
  have hEq := h c
  rw [bsetHasSpec_eq_getLsbD, bsetHasSpec_eq_getLsbD] at hEq
  simpa [hdiv, hmod] using hEq

private theorem bsetHasSpec_set (bs : ByteSet) (b b' : U8) :
    bsetHasSpec (bsetSetSpec bs b) b' = ((b' == b) || bsetHasSpec bs b') := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hb' : b'.toNat < 256 := b'.toNat_lt
  have hwi : b.toNat / 64 < 4 := by omega
  have hwi' : b'.toNat / 64 < 4 := by omega
  have hmod : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hmod' : b'.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [bsetHasSpec_eq_getLsbD, bsetHasSpec_eq_getLsbD]
  unfold bsetSetSpec
  simp only [hwi, dite_true]
  by_cases hsame : b'.toNat / 64 = b.toNat / 64
  · simp only [Vector.getElem_set, hsame.symm, dite_true, ite_true]
    rw [UInt64.toBitVec_or]
    have hshl : ((1 : U64) <<< UInt64.ofNat (b.toNat % 64)).toBitVec =
        BitVec.ofNat 64 1 <<< (b.toNat % 64) := by
      apply BitVec.eq_of_toNat_eq
      change ((1 : U64) <<< UInt64.ofNat (b.toNat % 64)).toNat = (BitVec.ofNat 64 1 <<< (b.toNat % 64)).toNat
      rw [UInt64.toNat_shiftLeft, BitVec.toNat_shiftLeft]
      have h64 : (UInt64.ofNat (b.toNat % 64)).toNat = b.toNat % 64 := by
        rw [UInt64.toNat_ofNat']; omega
      simp [h64, Nat.mod_eq_of_lt hmod]
    rw [hshl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hm : b'.toNat % 64 = b.toNat % 64
    · have heq : b' = b := UInt8.toNat_inj.mp (by omega)
      subst heq
      simp [hmod']
    · have hne : b' ≠ b := by intro h; subst h; exact hm rfl
      have hbeq : (b' == b) = false := beq_false_of_ne hne
      rw [hbeq, Bool.false_or]
      by_cases hle : b.toNat % 64 ≤ b'.toNat % 64
      · have hpos : b'.toNat % 64 - b.toNat % 64 ≠ 0 := by omega
        have h1 : (BitVec.ofNat 64 1).getLsbD (b'.toNat % 64 - b.toNat % 64) = false := by
          rw [BitVec.getLsbD_ofNat]
          cases hd : b'.toNat % 64 - b.toNat % 64 with
          | zero => omega
          | succ m => simp [nat_testBit_one_succ]
        simp [hle, hmod', h1]
      · simp [hle, hmod']
  · have hne : b' ≠ b := by intro h; subst h; exact hsame rfl
    have hbeq : (b' == b) = false := beq_false_of_ne hne
    have hneq' : b.toNat / 64 ≠ b'.toNat / 64 := fun h => hsame h.symm
    simp [Vector.getElem_set, hneq', hbeq]

private theorem bsetHasSpec_invert (bs : ByteSet) (b : U8) :
    bsetHasSpec (bsetInvertSpec bs) b = !bsetHasSpec bs b := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hmod : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [bsetHasSpec_eq_getLsbD, bsetHasSpec_eq_getLsbD]
  unfold bsetInvertSpec
  have hwi : b.toNat / 64 = 0 ∨ b.toNat / 64 = 1 ∨ b.toNat / 64 = 2 ∨ b.toNat / 64 = 3 := by omega
  rcases hwi with hw | hw | hw | hw <;>
    simp [hw, UInt64.toBitVec_not, BitVec.getLsbD_not, hmod]

private theorem bsetHasSpec_or (a b : ByteSet) (c : U8) :
    bsetHasSpec (bsetOrSpec a b) c = (bsetHasSpec a c || bsetHasSpec b c) := by
  have hc : c.toNat < 256 := c.toNat_lt
  rw [bsetHasSpec_eq_getLsbD, bsetHasSpec_eq_getLsbD, bsetHasSpec_eq_getLsbD]
  unfold bsetOrSpec
  have hwi : c.toNat / 64 = 0 ∨ c.toNat / 64 = 1 ∨ c.toNat / 64 = 2 ∨ c.toNat / 64 = 3 := by omega
  rcases hwi with hw | hw | hw | hw <;>
    simp [hw, UInt64.toBitVec_or, BitVec.getLsbD_or]

private theorem bsetHasSpec_empty (b : U8) : bsetHasSpec emptyByteSet b = false := by
  rw [bsetHasSpec_eq_getLsbD]
  unfold emptyByteSet
  simp

private theorem bsetHasSpec_setRange_go (cur rem : Nat) (acc : ByteSet) (b : U8)
    (hbound : cur + rem ≤ 256) :
    bsetHasSpec (bsetSetRangeSpec.go cur rem acc) b =
      (decide (cur ≤ b.toNat ∧ b.toNat < cur + rem) || bsetHasSpec acc b) := by
  induction rem generalizing cur acc with
  | zero =>
    have h0 : ¬ (cur ≤ b.toNat ∧ b.toNat < cur) := by omega
    simp [bsetSetRangeSpec.go, h0]
  | succ k ih =>
    simp only [bsetSetRangeSpec.go]
    rw [ih (cur + 1) (bsetSetSpec acc (UInt8.ofNat cur)) (by omega)]
    rw [bsetHasSpec_set]
    have hcur : (UInt8.ofNat cur).toNat = cur := by
      rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    by_cases h1 : b.toNat = cur
    · have hbeq : (b == UInt8.ofNat cur) = true := beq_iff_eq.mpr (UInt8.toNat_inj.mp (by omega))
      have hdec1 : decide (cur ≤ b.toNat ∧ b.toNat < cur + (k + 1)) = true :=
        decide_eq_true (by omega)
      simp [hbeq, hdec1]
    · have hbeq : (b == UInt8.ofNat cur) = false :=
        beq_false_of_ne (fun h => h1 (by rw [h, hcur]))
      have hiff : (cur + 1 ≤ b.toNat ∧ b.toNat < cur + 1 + k) ↔
          (cur ≤ b.toNat ∧ b.toNat < cur + (k + 1)) := by omega
      simp [hbeq, hiff]

private theorem bsetHasSpec_setRange (bs : ByteSet) (lo hi : Nat) (hhi : hi < 256) (b : U8) :
    bsetHasSpec (bsetSetRangeSpec bs lo hi) b =
      (decide (lo ≤ b.toNat ∧ b.toNat ≤ hi) || bsetHasSpec bs b) := by
  unfold bsetSetRangeSpec
  split
  · rename_i hle
    rw [bsetHasSpec_setRange_go lo (hi - lo + 1) bs b (by omega)]
    have hiff : (lo ≤ b.toNat ∧ b.toNat < lo + (hi - lo + 1)) ↔ (lo ≤ b.toNat ∧ b.toNat ≤ hi) := by
      omega
    simp [hiff]
  · rename_i hgt
    have hfalse : ¬ (lo ≤ b.toNat ∧ b.toNat ≤ hi) := by omega
    simp [hfalse]

private theorem bset_set_some_eq (bs : ByteSet) (b : U8) :
    bset_set (some bs) b = .ok (some (bsetSetSpec bs b)) := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hwi : b.toNat / 64 < 4 := by omega
  have hmod : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hshr6 : u8Shr b (6 : U8) = .ok (b >>> (6 : U8)) := by
    unfold u8Shr; simp
  have hand63 : u8ToU64 (b &&& (63 : U8)) = UInt64.ofNat (b.toNat % 64) := u8ToU64_and63 b
  have hshl64 : u64Shl (1 : U64) (UInt64.ofNat (b.toNat % 64)) =
      .ok ((1 : U64) <<< UInt64.ofNat (b.toNat % 64)) := by
    unfold u64Shl
    have hlt : (UInt64.ofNat (b.toNat % 64)).toNat < 64 := by
      rw [UInt64.toNat_ofNat']; omega
    rw [if_neg (by omega)]
  have hidx : u8ToU64 (b >>> (6 : U8)) = UInt64.ofNat (b.toNat / 64) := u8ToU64_shr6 b
  have hidx_nat : (UInt64.ofNat (b.toNat / 64)).toNat = b.toNat / 64 := by
    rw [UInt64.toNat_ofNat']; omega
  unfold bset_set bsetSetSpec
  simp only [hand63, hshl64, derefMut, hshr6, hidx, fixedGet, fixedSet, hidx_nat, hwi, dite_true,
    res_bind_ok, res_bind_ub, res_pure_eq]

private theorem bset_has_eq (bs : ByteSet) (b : U8) :
    bset_has bs b = .ok (bsetHasSpec bs b) := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hwi : b.toNat / 64 < 4 := by omega
  have hmod : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hshr6 : u8Shr b (6 : U8) = .ok (b >>> (6 : U8)) := by
    unfold u8Shr; simp
  have hand63 : u8ToU64 (b &&& (63 : U8)) = UInt64.ofNat (b.toNat % 64) := u8ToU64_and63 b
  have hshl64 : u64Shl (1 : U64) (UInt64.ofNat (b.toNat % 64)) =
      .ok ((1 : U64) <<< UInt64.ofNat (b.toNat % 64)) := by
    unfold u64Shl
    have hlt : (UInt64.ofNat (b.toNat % 64)).toNat < 64 := by
      rw [UInt64.toNat_ofNat']; omega
    rw [if_neg (by omega)]
  have hidx : u8ToU64 (b >>> (6 : U8)) = UInt64.ofNat (b.toNat / 64) := u8ToU64_shr6 b
  have hidx_nat : (UInt64.ofNat (b.toNat / 64)).toNat = b.toNat / 64 := by
    rw [UInt64.toNat_ofNat']; omega
  unfold bset_has bsetHasSpec
  simp only [hshr6, hidx, fixedGet, hidx_nat, hwi, dite_true, hand63, hshl64,
    res_bind_ok, res_bind_ub, res_pure_eq]

private theorem bset_invert_some_eq (bs : ByteSet) :
    bset_invert (some bs) = .ok (some (bsetInvertSpec bs)) := by
  unfold bset_invert
  simp only [derefMut, rangeLoop, rangeLoopNat, fixedGetI64, fixedSetI64,
    res_bind_ok, res_bind_ub, res_pure_eq]
  change Result.ok (some ((((bs.set 0 (~~~bs[0])).set 1 (~~~(bs.set 0 (~~~bs[0]))[1])).set 2
      (~~~((bs.set 0 (~~~bs[0])).set 1 (~~~(bs.set 0 (~~~bs[0]))[1]))[2])).set 3
      (~~~(((bs.set 0 (~~~bs[0])).set 1 (~~~(bs.set 0 (~~~bs[0]))[1])).set 2
      (~~~((bs.set 0 (~~~bs[0])).set 1 (~~~(bs.set 0 (~~~bs[0]))[1]))[2]))[3]))) =
    Result.ok (some (bsetInvertSpec bs))
  congr 2
  apply Vector.ext
  intro i hi
  unfold bsetInvertSpec
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp

private theorem rangeLoopNatU8_bset_set_pair {ρ : Type} (cur rem : Nat) (bs : ByteSet) (s : ByteSet)
    (hbound : cur + rem ≤ 256) :
    rangeLoopNatU8 (ρ := ρ) cur rem (some bs, s)
      (fun (c : U8) (st : Option ByteSet × ByteSet) => do
        let u ← bset_set (some st.2) c
        let s'' ← derefMut u
        Result.ok (LoopStep.cont (st.1, s''))) =
    .ok (.done (some bs, bsetSetRangeSpec.go cur rem s)) := by
  induction rem generalizing cur s with
  | zero =>
    simp [rangeLoopNatU8, bsetSetRangeSpec.go]
  | succ k ih =>
    simp only [rangeLoopNatU8, bsetSetRangeSpec.go, res_bind_ok, res_bind_ub, res_pure_eq]
    rw [bset_set_some_eq]
    simp only [derefMut, res_bind_ok, res_bind_ub, res_pure_eq]
    exact ih (cur + 1) (bsetSetSpec s (UInt8.ofNat cur)) (by omega)

private theorem rangeLoopU8Incl_bset_set_pair {ρ : Type} (lo hi : U8) (bs s : ByteSet) :
    rangeLoopU8Incl (ρ := ρ) lo hi (some bs, s)
      (fun (c : U8) (st : Option ByteSet × ByteSet) => do
        let u ← bset_set (some st.2) c
        let s'' ← derefMut u
        Result.ok (LoopStep.cont (st.1, s''))) =
    .ok (.done (some bs, bsetSetRangeSpec s lo.toNat hi.toNat)) := by
  unfold rangeLoopU8Incl bsetSetRangeSpec
  split
  · rename_i hle
    have hhi : hi.toNat < 256 := hi.toNat_lt
    exact rangeLoopNatU8_bset_set_pair lo.toNat (hi.toNat - lo.toNat + 1) bs s (by omega)
  · rfl

private theorem rangeLoop_0_4 {σ ρ : Type} (init : σ)
    (body : I64 → σ → Result (LoopStep σ ρ)) :
    rangeLoop (0 : I64) (4 : I64) init body = rangeLoopNat 0 4 init body := by
  unfold rangeLoop
  have hlt : (0 : I64).toInt < (4 : I64).toInt := by decide
  rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
  rfl

private theorem bset_or_loop_eq {ρ : Type} (bs s : ByteSet) :
    rangeLoop (ρ := ρ) (0 : I64) (4 : I64) (some bs, s)
      (fun (w : I64) (st : Option ByteSet × ByteSet) => do
        let (bs', s') := st
        let sw ← fixedGetI64 s' w
        let d ← derefMut bs'
        let dw ← fixedGetI64 d w
        let setv ← fixedSetI64 d w (dw ||| sw)
        pure (LoopStep.cont (some setv, s'))) =
    .ok (.done (some (bsetOrSpec bs s), s)) := by
  unfold rangeLoop
  rw [ite_eq_left_iff.mpr (fun h => absurd (by decide : (0 : I64).toInt < (4 : I64).toInt) h)]
  have hrem : ((4 : I64).toInt - (0 : I64).toInt).toNat = 4 := by decide
  rw [hrem]
  simp [rangeLoopNat, fixedGetI64, fixedSetI64, derefMut]
  apply Vector.ext
  intro i hi
  unfold bsetOrSpec
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp

private theorem bsetFoldCiGo_eq {ρ : Type} (cur rem : Nat) (bs : ByteSet) :
    rangeLoopNatU8 (ρ := ρ) cur rem (some bs)
      (fun (c : U8) (st : Option ByteSet) => do
        let mut bs := st
        let u : U8 := c - (32 : U8)
        if (← (if (← bset_has (← derefMut bs) c) then pure true else (do pure (← bset_has (← derefMut bs) u)))) then do
          let m1 ← bset_set bs c
          bs := m1
          let m2 ← bset_set bs u
          bs := m2
        return LoopStep.cont bs) =
    .ok (.done (some (bsetFoldCiGo cur rem bs))) := by
  induction rem generalizing cur bs with
  | zero =>
    rfl
  | succ k ih =>
    unfold rangeLoopNatU8 bsetFoldCiGo
    simp only [derefMut, bset_has_eq, res_bind_ok, res_pure_eq]
    cases hc : bsetHasSpec bs (UInt8.ofNat cur)
    · cases hu : bsetHasSpec bs (UInt8.ofNat cur - (32 : U8))
      · simp only [Bool.false_or, Bool.false_eq_true, ite_false, res_bind_ok, res_pure_eq]
        simpa [derefMut, bset_has_eq, res_bind_ok, res_pure_eq] using ih (cur + 1) bs
      · simp only [Bool.false_or, Bool.false_eq_true, ite_false, ite_true,
          bset_set_some_eq, res_bind_ok, res_pure_eq]
        simpa [derefMut, bset_has_eq, res_bind_ok, res_pure_eq] using
          ih (cur + 1) (bsetSetSpec (bsetSetSpec bs (UInt8.ofNat cur)) (UInt8.ofNat cur - (32 : U8)))
    · simp only [Bool.true_or, ite_true, bset_set_some_eq, res_bind_ok, res_pure_eq]
      simpa [derefMut, bset_has_eq, res_bind_ok, res_pure_eq] using
        ih (cur + 1) (bsetSetSpec (bsetSetSpec bs (UInt8.ofNat cur)) (UInt8.ofNat cur - (32 : U8)))

private theorem bsetHasSpec_foldCiGo (cur rem : Nat) (hcur : 97 ≤ cur) (hbound : cur + rem ≤ 123)
    (bs : ByteSet) (b : U8) :
    bsetHasSpec (bsetFoldCiGo cur rem bs) b =
      if cur ≤ b.toNat ∧ b.toNat < cur + rem then
        bsetHasSpec bs b || bsetHasSpec bs (b - (32 : U8))
      else if cur - 32 ≤ b.toNat ∧ b.toNat < cur + rem - 32 then
        bsetHasSpec bs b || bsetHasSpec bs (b + (32 : U8))
      else
        bsetHasSpec bs b := by
  induction rem generalizing cur bs with
  | zero =>
    have h1 : ¬ (cur ≤ b.toNat ∧ b.toNat < cur + 0) := by omega
    have h2 : ¬ (cur - 32 ≤ b.toNat ∧ b.toNat < cur + 0 - 32) := by omega
    simp only [bsetFoldCiGo, h1, h2, ite_false]
  | succ k ih =>
    simp only [bsetFoldCiGo]
    let c : U8 := UInt8.ofNat cur
    let u : U8 := c - (32 : U8)
    have hc_nat : c.toNat = cur := by
      simp only [c, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hu_nat : u.toNat = cur - 32 := by
      change (c - (32 : U8)).toNat = cur - 32
      have hsub := UInt8.toNat_sub_of_le (a := c) (b := (32 : U8)) (by
        change (32 : Nat) ≤ c.toNat; omega)
      have h32 : (32 : U8).toNat = 32 := rfl
      omega
    let bs1 : ByteSet :=
      if bsetHasSpec bs c || bsetHasSpec bs u then bsetSetSpec (bsetSetSpec bs c) u else bs
    have hbs1 : ∀ x : U8,
        bsetHasSpec bs1 x =
          if x = c ∨ x = u then bsetHasSpec bs c || bsetHasSpec bs u else bsetHasSpec bs x := by
      intro x
      dsimp only [bs1]
      split
      · rename_i hor
        rw [bsetHasSpec_set, bsetHasSpec_set]
        by_cases hx : x = c ∨ x = u
        · rcases hx with rfl | rfl <;> simp [hor]
        · have hx1 : x ≠ c := fun h => hx (Or.inl h)
          have hx2 : x ≠ u := fun h => hx (Or.inr h)
          have hxc : (x == c) = false := beq_false_of_ne hx1
          have hxu : (x == u) = false := beq_false_of_ne hx2
          simp [hx1, hx2, hxc, hxu]
      · rename_i hnor
        have hnor' : (bsetHasSpec bs c || bsetHasSpec bs u) = false := by
          cases h : (bsetHasSpec bs c || bsetHasSpec bs u)
          · rfl
          · exact absurd h hnor
        have hc0 : bsetHasSpec bs c = false := by
          cases h1 : bsetHasSpec bs c <;> simp [h1] at hnor' ⊢
        have hu0 : bsetHasSpec bs u = false := by
          cases h2 : bsetHasSpec bs u <;> simp [hc0, h2] at hnor' ⊢
        split
        · rename_i hx; rcases hx with rfl | rfl <;> simp [hc0, hu0]
        · rfl
    rw [ih (cur + 1) (by omega) (by omega) bs1]
    by_cases h1 : cur + 1 ≤ b.toNat ∧ b.toNat < cur + 1 + k
    · have h1' : cur ≤ b.toNat ∧ b.toNat < cur + (k + 1) := by omega
      have hbc : b ≠ c := by intro h; rw [h, hc_nat] at h1; omega
      have hbu : b ≠ u := by intro h; rw [h, hu_nat] at h1; omega
      have hbsub_nat : (b - (32 : U8)).toNat = b.toNat - 32 := u8_sub32_toNat (by omega)
      have hbs_c : b - (32 : U8) ≠ c := by intro h; rw [h, hc_nat] at hbsub_nat; omega
      have hbs_u : b - (32 : U8) ≠ u := by intro h; rw [h, hu_nat] at hbsub_nat; omega
      simp [h1, h1', hbs1, hbc, hbu, hbs_c, hbs_u]
    · by_cases h2 : cur + 1 - 32 ≤ b.toNat ∧ b.toNat < cur + 1 + k - 32
      · have h1' : ¬ (cur ≤ b.toNat ∧ b.toNat < cur + (k + 1)) := by omega
        have h2' : cur - 32 ≤ b.toNat ∧ b.toNat < cur + (k + 1) - 32 := by omega
        have hbc : b ≠ c := by intro h; rw [h, hc_nat] at h2; omega
        have hbu : b ≠ u := by intro h; rw [h, hu_nat] at h2; omega
        have hbadd_nat : (b + (32 : U8)).toNat = b.toNat + 32 := u8_add32_toNat (by omega)
        have hba_c : b + (32 : U8) ≠ c := by intro h; rw [h, hc_nat] at hbadd_nat; omega
        have hba_u : b + (32 : U8) ≠ u := by intro h; rw [h, hu_nat] at hbadd_nat; omega
        have hnor1 : ¬ (b = c ∨ b = u) := fun h => h.elim hbc hbu
        have hnor2 : ¬ (b + (32 : U8) = c ∨ b + (32 : U8) = u) := fun h => h.elim hba_c hba_u
        rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2', hbs1, hbs1, if_neg hnor1, if_neg hnor2]
      · simp only [h1, h2, ite_false]
        by_cases hbc : b = c
        · subst hbc
          have hlo : cur ≤ c.toNat ∧ c.toNat < cur + (k + 1) := by omega
          rw [hbs1, if_pos (Or.inl rfl), if_pos hlo]
        · by_cases hbu : b = u
          · subst hbu
            have hlo : ¬ (cur ≤ u.toNat ∧ u.toNat < cur + (k + 1)) := by omega
            have hhi : cur - 32 ≤ u.toNat ∧ u.toNat < cur + (k + 1) - 32 := by omega
            have huc : u + (32 : U8) = c := by
              apply UInt8.toNat_inj.mp
              rw [u8_add32_toNat (by omega), hu_nat, hc_nat]
              omega
            rw [hbs1, if_pos (Or.inr rfl), if_neg hlo, if_pos hhi, huc, Bool.or_comm]
          · have hlo : ¬ (cur ≤ b.toNat ∧ b.toNat < cur + (k + 1)) := by
              intro h; exact hbc (UInt8.toNat_inj.mp (by omega))
            have hhi : ¬ (cur - 32 ≤ b.toNat ∧ b.toNat < cur + (k + 1) - 32) := by
              intro h; exact hbu (UInt8.toNat_inj.mp (by omega))
            have hnor : ¬ (b = c ∨ b = u) := fun h => h.elim hbc hbu
            rw [hbs1, if_neg hnor, if_neg hlo, if_neg hhi]

/-! ### Section 1: Byte-set Algebra & ASCII Case Folding (Theorems 1–9) -/

/-- Theorem 1: Exact bitmask semantics of `bset_set` and `bset_has`, read-after-write, and nil UB. -/
theorem bset_set_has_exact :
    (∀ bs b, bset_set (some bs) b = .ok (some (bsetSetSpec bs b))) ∧
    (∀ bs b, bset_has bs b = .ok (bsetHasSpec bs b)) ∧
    (∀ bs b b', bsetHasSpec (bsetSetSpec bs b) b' = ((b' == b) || bsetHasSpec bs b')) ∧
    (∀ b, bset_set none b = .ub "nil pointer dereference") := by
  refine ⟨bset_set_some_eq, bset_has_eq, bsetHasSpec_set, ?_⟩
  intro b
  have hand63 : u8ToU64 (b &&& (63 : U8)) = UInt64.ofNat (b.toNat % 64) := u8ToU64_and63 b
  have hmod : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hshl64 : u64Shl (1 : U64) (UInt64.ofNat (b.toNat % 64)) =
      .ok ((1 : U64) <<< UInt64.ofNat (b.toNat % 64)) := by
    unfold u64Shl
    have hlt : (UInt64.ofNat (b.toNat % 64)).toNat < 64 := by
      rw [UInt64.toNat_ofNat']; omega
    rw [if_neg (by omega)]
  unfold bset_set
  simp [hand63, hshl64, derefMut, res_bind_ok, res_bind_ub, res_pure_eq]

/-- Theorem 2: `bset_set` is idempotent and commutative on all bytes. -/
theorem bset_set_idempotent_comm :
    (∀ bs b, bsetSetSpec (bsetSetSpec bs b) b = bsetSetSpec bs b) ∧
    (∀ bs a b, bsetSetSpec (bsetSetSpec bs a) b = bsetSetSpec (bsetSetSpec bs b) a) := by
  constructor
  · intro bs b
    apply byteSet_ext
    intro c
    simp [bsetHasSpec_set]
  · intro bs a b
    apply byteSet_ext
    intro c
    simp only [bsetHasSpec_set]
    cases (c == a) <;> cases (c == b) <;> cases (bsetHasSpec bs c) <;> rfl

/-- Theorem 3: Exact semantics of `bset_invert`, bitwise complement, involution, and nil UB. -/
theorem bset_invert_exact_and_involution :
    (∀ bs, bset_invert (some bs) = .ok (some (bsetInvertSpec bs))) ∧
    (∀ bs b, bsetHasSpec (bsetInvertSpec bs) b = !bsetHasSpec bs b) ∧
    (∀ bs, bsetInvertSpec (bsetInvertSpec bs) = bs) ∧
    (bset_invert none = .ub "nil pointer dereference") := by
  refine ⟨bset_invert_some_eq, bsetHasSpec_invert, ?_, ?_⟩
  · intro bs
    apply byteSet_ext
    intro c
    simp [bsetHasSpec_invert]
  · unfold bset_invert
    simp [derefMut, res_bind_ok, res_bind_ub, res_pure_eq]

/-- Theorem 4: Exact semantics of `bset_has_high` and equivalence with having any byte `≥ 0x80`. -/
theorem bset_has_high_exact :
    (∀ bs, bset_has_high bs = .ok (bsetHasHighSpec bs)) ∧
    (∀ bs, bsetHasHighSpec bs = true ↔ ∃ b : U8, 128 ≤ b.toNat ∧ bsetHasSpec bs b = true) := by
  constructor
  · intro bs
    unfold bset_has_high bsetHasHighSpec
    simp [fixedGetI64, res_bind_ok, res_bind_ub, res_pure_eq]
  · intro bs
    constructor
    · intro h
      unfold bsetHasHighSpec at h
      have hne : (bs[2] ||| bs[3]) ≠ (0 : U64) := bne_iff_ne.mp h
      have hbv_ne : (bs[2] ||| bs[3]).toBitVec ≠ (0 : BitVec 64) := by
        intro hz
        exact hne (UInt64.toBitVec_inj.mp hz)
      have hex : ∃ k : Nat, k < 64 ∧ (bs[2] ||| bs[3]).toBitVec.getLsbD k = true := by
        apply Classical.byContradiction
        intro hall
        apply hbv_ne
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        cases hg : (bs[2] ||| bs[3]).toBitVec.getLsbD k
        · simp
        · exact absurd ⟨k, hk, hg⟩ hall
      rcases hex with ⟨k, hklt, hk⟩
      rw [UInt64.toBitVec_or, BitVec.getLsbD_or] at hk
      cases h2 : bs[2].toBitVec.getLsbD k
      · rw [h2, Bool.false_or] at hk
        refine ⟨UInt8.ofNat (192 + k), ?_, ?_⟩
        · rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
        · rw [bsetHasSpec_eq_getLsbD]
          have hn : (UInt8.ofNat (192 + k)).toNat = 192 + k := by
            rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          have hdiv : (UInt8.ofNat (192 + k)).toNat / 64 = 3 := by omega
          have hmod : (UInt8.ofNat (192 + k)).toNat % 64 = k := by omega
          have hvec : bs[(UInt8.ofNat (192 + k)).toNat / 64]'(by omega) = bs[3] := by
            congr 1
          rw [hvec, hmod]; exact hk
      · refine ⟨UInt8.ofNat (128 + k), ?_, ?_⟩
        · rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
        · rw [bsetHasSpec_eq_getLsbD]
          have hn : (UInt8.ofNat (128 + k)).toNat = 128 + k := by
            rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          have hdiv : (UInt8.ofNat (128 + k)).toNat / 64 = 2 := by omega
          have hmod : (UInt8.ofNat (128 + k)).toNat % 64 = k := by omega
          have hvec : bs[(UInt8.ofNat (128 + k)).toNat / 64]'(by omega) = bs[2] := by
            congr 1
          rw [hvec, hmod]; exact h2
    · rintro ⟨b, hge, hhas⟩
      rw [bsetHasSpec_eq_getLsbD] at hhas
      have hb : b.toNat < 256 := b.toNat_lt
      have hmod : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
      unfold bsetHasHighSpec
      rw [bne_iff_ne]
      intro hz
      have hbv := congrArg UInt64.toBitVec hz
      have hget := congrArg (fun x : BitVec 64 => x.getLsbD (b.toNat % 64)) hbv
      rw [UInt64.toBitVec_or, BitVec.getLsbD_or] at hget
      have hwi : b.toNat / 64 = 2 ∨ b.toNat / 64 = 3 := by omega
      rcases hwi with h2 | h3
      · simp [h2] at hhas
        simp [hhas] at hget
      · simp [h3] at hhas
        simp [hhas] at hget

/-- Theorem 5: Exact semantics of `bset_disjoint`, universal bit characterization, symmetry, and complement disjointness. -/
theorem bset_disjoint_exact_and_laws :
    (∀ a b, bset_disjoint a b = .ok (bsetDisjointSpec a b)) ∧
    (∀ a b, bsetDisjointSpec a b = true ↔ ∀ c : U8, !(bsetHasSpec a c && bsetHasSpec b c) = true) ∧
    (∀ a b, bsetDisjointSpec a b = bsetDisjointSpec b a) ∧
    (∀ a, bsetDisjointSpec a (bsetInvertSpec a) = true) := by
  have hchar : ∀ a b, bsetDisjointSpec a b = true ↔ ∀ c : U8, !(bsetHasSpec a c && bsetHasSpec b c) = true := by
    intro a b
    unfold bsetDisjointSpec
    constructor
    · intro hz c
      have h0 : ((((a[0] &&& b[0]) ||| (a[1] &&& b[1])) ||| (a[2] &&& b[2])) ||| (a[3] &&& b[3])) = (0 : U64) :=
        beq_iff_eq.mp hz
      have hbv := congrArg UInt64.toBitVec h0
      have hget := congrArg (fun x : BitVec 64 => x.getLsbD (c.toNat % 64)) hbv
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and] at hget
      rw [bsetHasSpec_eq_getLsbD, bsetHasSpec_eq_getLsbD]
      have hc : c.toNat < 256 := c.toNat_lt
      have hwi : c.toNat / 64 = 0 ∨ c.toNat / 64 = 1 ∨ c.toNat / 64 = 2 ∨ c.toNat / 64 = 3 := by omega
      rcases hwi with hw | hw | hw | hw
      · simp only [hw]
        cases ha : a[0].toBitVec.getLsbD (c.toNat % 64) <;>
          cases hb' : b[0].toBitVec.getLsbD (c.toNat % 64) <;> simp_all
      · simp only [hw]
        cases ha : a[1].toBitVec.getLsbD (c.toNat % 64) <;>
          cases hb' : b[1].toBitVec.getLsbD (c.toNat % 64) <;> simp_all
      · simp only [hw]
        cases ha : a[2].toBitVec.getLsbD (c.toNat % 64) <;>
          cases hb' : b[2].toBitVec.getLsbD (c.toNat % 64) <;> simp_all
      · simp only [hw]
        cases ha : a[3].toBitVec.getLsbD (c.toNat % 64) <;>
          cases hb' : b[3].toBitVec.getLsbD (c.toNat % 64) <;> simp_all
    · intro hall
      rw [beq_iff_eq]
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro k hklt
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
      have hword : ∀ (wi : Nat) (hwi : wi < 4),
          ((a[wi]'hwi).toBitVec.getLsbD k && (b[wi]'hwi).toBitVec.getLsbD k) = false := by
        intro wi hwi
        let c : U8 := UInt8.ofNat (wi * 64 + k)
        have hc_nat : c.toNat = wi * 64 + k := by
          simp only [c, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        have hdiv : c.toNat / 64 = wi := by omega
        have hmod : c.toNat % 64 = k := by omega
        have h1 := hall c
        rw [bsetHasSpec_eq_getLsbD, bsetHasSpec_eq_getLsbD] at h1
        have ha_eq : a[c.toNat / 64]'(by omega) = a[wi]'hwi := by congr 1
        have hb_eq : b[c.toNat / 64]'(by omega) = b[wi]'hwi := by congr 1
        rw [ha_eq, hb_eq, hmod] at h1
        cases ha : (a[wi]'hwi).toBitVec.getLsbD k <;>
          cases hb' : (b[wi]'hwi).toBitVec.getLsbD k <;> simp_all
      simp [hword 0 (by decide), hword 1 (by decide), hword 2 (by decide), hword 3 (by decide)]
  refine ⟨?_, hchar, ?_, ?_⟩
  · intro a b
    unfold bset_disjoint bsetDisjointSpec
    simp [fixedGetI64, res_bind_ok, res_bind_ub, res_pure_eq]
  · intro a b
    cases h1 : bsetDisjointSpec a b <;> cases h2 : bsetDisjointSpec b a
    · rfl
    · exfalso
      have hb := (hchar b a).mp h2
      have ha : bsetDisjointSpec a b = true := (hchar a b).mpr (fun c => by
        have := hb c; rw [Bool.and_comm]; exact this)
      rw [ha] at h1; exact Bool.false_ne_true h1.symm
    · exfalso
      have ha := (hchar a b).mp h1
      have hb : bsetDisjointSpec b a = true := (hchar b a).mpr (fun c => by
        have := ha c; rw [Bool.and_comm]; exact this)
      rw [hb] at h2; exact Bool.false_ne_true h2.symm
    · rfl
  · intro a
    rw [hchar]
    intro c
    rw [bsetHasSpec_invert]
    cases bsetHasSpec a c <;> rfl

/-- Theorem 6: Exact semantics of `ascii_fold` and `fast_lit_byte`, idempotence, and uppercase lowering. -/
theorem ascii_fold_and_fast_lit_byte_exact :
    (∀ c, ascii_fold c = .ok (asciiFoldSpec c)) ∧
    (∀ b ci, fast_lit_byte b ci = .ok (fastLitByteSpec b ci)) ∧
    (∀ c, asciiFoldSpec (asciiFoldSpec c) = asciiFoldSpec c) ∧
    (∀ c : U8, 65 ≤ c.toNat ∧ c.toNat ≤ 90 →
      asciiFoldSpec c = c + (32 : U8) ∧ asciiFoldSpec (c + (32 : U8)) = c + (32 : U8)) := by
  have hascii : ∀ c, ascii_fold c = .ok (asciiFoldSpec c) := by
    intro c
    unfold ascii_fold asciiFoldSpec
    by_cases h1 : (65 : U8) ≤ c <;> by_cases h2 : c ≤ (90 : U8) <;>
      simp [h1, h2, res_bind_ok, res_bind_ub, res_pure_eq]
  refine ⟨hascii, ?_, ?_, ?_⟩
  · intro b ci
    unfold fast_lit_byte fastLitByteSpec
    cases ci <;> simp [hascii, res_bind_ok, res_bind_ub, res_pure_eq]
  · intro c
    unfold asciiFoldSpec
    by_cases h : (65 : U8) ≤ c ∧ c ≤ (90 : U8)
    · have hc : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := ⟨h.1, h.2⟩
      have hadd : (c + (32 : U8)).toNat = c.toNat + 32 := u8_add32_toNat (by omega)
      have hnot : ¬ (c + (32 : U8) ≤ (90 : U8)) := by
        intro hle; change (c + (32 : U8)).toNat ≤ 90 at hle; omega
      simp [h.1, h.2, hnot]
    · have hfalse : ((65 : U8) ≤ c && c ≤ (90 : U8)) = false := by
        by_cases h1 : (65 : U8) ≤ c
        · have h2 : ¬ (c ≤ (90 : U8)) := fun h2 => h ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      simp [hfalse]
  · intro c ⟨hlo, hhi⟩
    have h1 : (65 : U8) ≤ c := hlo
    have h2 : c ≤ (90 : U8) := hhi
    have hadd : (c + (32 : U8)).toNat = c.toNat + 32 := u8_add32_toNat (by omega)
    have hnot : ¬ (c + (32 : U8) ≤ (90 : U8)) := by
      intro hle; change (c + (32 : U8)).toNat ≤ 90 at hle; omega
    unfold asciiFoldSpec
    simp [h1, h2, hnot]

/-- Theorem 7: Exact correspondence of `bset_fold_ci`, exact per-byte bitmask semantics, and nil UB. -/
theorem bset_fold_ci_exact :
    (∀ bs, bset_fold_ci (some bs) = .ok (some (bsetFoldCiSpec bs))) ∧
    (∀ bs b, bsetHasSpec (bsetFoldCiSpec bs) b = bsetFoldCiBit bs b) ∧
    (bset_fold_ci none = .ub "nil pointer dereference") := by
  refine ⟨?_, ?_, ?_⟩
  · intro bs
    unfold bset_fold_ci bsetFoldCiSpec
    dsimp only
    unfold rangeLoopU8Incl
    have hle : (97 : U8).toNat ≤ (122 : U8).toNat := by decide
    have hrem : (122 : U8).toNat - (97 : U8).toNat + 1 = 26 := by decide
    have h97 : (97 : U8).toNat = 97 := rfl
    rw [if_pos hle, hrem, h97]
    have hloop := bsetFoldCiGo_eq (ρ := Option ByteSet) 97 26 bs
    rw [hloop]
    rfl
  · intro bs b
    unfold bsetFoldCiSpec bsetFoldCiBit
    rw [bsetHasSpec_foldCiGo 97 26 (by omega) (by omega) bs b]
    have hlo_iff : (97 ≤ b.toNat ∧ b.toNat < 123) ↔ ((97 : U8) ≤ b && b ≤ (122 : U8)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      change (97 ≤ b.toNat ∧ b.toNat < 123) ↔ (97 ≤ b.toNat ∧ b.toNat ≤ 122)
      omega
    have hhi_iff : (65 ≤ b.toNat ∧ b.toNat < 91) ↔ ((65 : U8) ≤ b && b ≤ (90 : U8)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      change (65 ≤ b.toNat ∧ b.toNat < 91) ↔ (65 ≤ b.toNat ∧ b.toNat ≤ 90)
      omega
    by_cases h1 : 97 ≤ b.toNat ∧ b.toNat < 123
    · simp [h1, hlo_iff.mp h1]
    · have h1b : ((97 : U8) ≤ b && b ≤ (122 : U8)) = false := by
        cases h : ((97 : U8) ≤ b && b ≤ (122 : U8))
        · rfl
        · exact absurd (hlo_iff.mpr h) h1
      by_cases h2 : 65 ≤ b.toNat ∧ b.toNat < 91
      · simp [h1, h1b, h2, hhi_iff.mp h2]
      · have h2b : ((65 : U8) ≤ b && b ≤ (90 : U8)) = false := by
          cases h : ((65 : U8) ≤ b && b ≤ (90 : U8))
          · rfl
          · exact absurd (hhi_iff.mpr h) h2
        simp [h1, h1b, h2, h2b]
  · unfold bset_fold_ci
    simp [rangeLoopU8Incl, rangeLoopNatU8, derefMut, res_bind_ok, res_bind_ub, res_pure_eq]

/-- Theorem 8: `bset_fold_ci` is idempotent (both at the spec level and directly on captured `bset_fold_ci`). -/
theorem bset_fold_ci_idempotent :
    (∀ bs, bsetFoldCiSpec (bsetFoldCiSpec bs) = bsetFoldCiSpec bs) ∧
    (∀ bs, (bset_fold_ci (some bs) >>= bset_fold_ci) = bset_fold_ci (some bs)) := by
  have hidem : ∀ bs, bsetFoldCiSpec (bsetFoldCiSpec bs) = bsetFoldCiSpec bs := by
    intro bs
    apply byteSet_ext
    intro b
    rw [bset_fold_ci_exact.2.1, bset_fold_ci_exact.2.1]
    unfold bsetFoldCiBit
    by_cases h1 : (97 : U8) ≤ b ∧ b ≤ (122 : U8)
    · have hlo_b : 97 ≤ b.toNat ∧ b.toNat ≤ 122 := ⟨h1.1, h1.2⟩
      have hsub_nat : (b - (32 : U8)).toNat = b.toNat - 32 := u8_sub32_toNat (by omega)
      have hsub_hi : (65 : U8) ≤ b - (32 : U8) ∧ b - (32 : U8) ≤ (90 : U8) := by
        constructor
        · change 65 ≤ (b - (32 : U8)).toNat; omega
        · change (b - (32 : U8)).toNat ≤ 90; omega
      have hsub_not_lo : ¬ ((97 : U8) ≤ b - (32 : U8)) := by
        intro h; change 97 ≤ (b - (32 : U8)).toNat at h; omega
      have hback : (b - (32 : U8)) + (32 : U8) = b := by
        apply UInt8.toNat_inj.mp
        rw [u8_add32_toNat (by omega), hsub_nat]; omega
      simp only [h1.1, h1.2, Bool.and_self, decide_true, ite_true,
        bset_fold_ci_exact.2.1, bsetFoldCiBit, hsub_not_lo, decide_false, Bool.false_and, ite_false,
        hsub_hi.1, hsub_hi.2, hback]
      cases bsetHasSpec bs b <;> cases bsetHasSpec bs (b - (32 : U8)) <;> rfl
    · have h1f : ((97 : U8) ≤ b && b ≤ (122 : U8)) = false := by
        by_cases ha : (97 : U8) ≤ b
        · have hb : ¬ (b ≤ (122 : U8)) := fun hb => h1 ⟨ha, hb⟩
          simp [ha, hb]
        · simp [ha]
      by_cases h2 : (65 : U8) ≤ b ∧ b ≤ (90 : U8)
      · have hhi_b : 65 ≤ b.toNat ∧ b.toNat ≤ 90 := ⟨h2.1, h2.2⟩
        have hadd_nat : (b + (32 : U8)).toNat = b.toNat + 32 := u8_add32_toNat (by omega)
        have hadd_lo : (97 : U8) ≤ b + (32 : U8) ∧ b + (32 : U8) ≤ (122 : U8) := by
          constructor
          · change 97 ≤ (b + (32 : U8)).toNat; omega
          · change (b + (32 : U8)).toNat ≤ 122; omega
        have hback : (b + (32 : U8)) - (32 : U8) = b := by
          apply UInt8.toNat_inj.mp
          rw [u8_sub32_toNat (by omega), hadd_nat]; omega
        simp only [h1f, Bool.false_eq_true, ite_false, h2.1, h2.2, decide_true, Bool.and_self, ite_true,
          bset_fold_ci_exact.2.1, bsetFoldCiBit, hadd_lo.1, hadd_lo.2, hback]
        cases bsetHasSpec bs b <;> cases bsetHasSpec bs (b + (32 : U8)) <;> rfl
      · have h2f : ((65 : U8) ≤ b && b ≤ (90 : U8)) = false := by
          by_cases ha : (65 : U8) ≤ b
          · have hb : ¬ (b ≤ (90 : U8)) := fun hb => h2 ⟨ha, hb⟩
            simp [ha, hb]
          · simp [ha]
        simp [h1f, h2f, bset_fold_ci_exact.2.1, bsetFoldCiBit]
  refine ⟨hidem, ?_⟩
  intro bs
  rw [bset_fold_ci_exact.1]
  simp only [res_bind_ok, res_bind_ub, res_pure_eq, bset_fold_ci_exact.1, hidem]

/-- Theorem 9: `bset_fold_ci` enforces ASCII case-symmetry, `ascii_fold` invariance, extensiveness, and preserves high-bit status. -/
theorem bset_fold_ci_case_symmetry_and_high_preserved :
    (∀ bs (c : U8), 97 ≤ c.toNat ∧ c.toNat ≤ 122 →
      bsetHasSpec (bsetFoldCiSpec bs) c = bsetHasSpec (bsetFoldCiSpec bs) (c - (32 : U8))) ∧
    (∀ bs b, bsetHasSpec (bsetFoldCiSpec bs) (asciiFoldSpec b) = bsetHasSpec (bsetFoldCiSpec bs) b) ∧
    (∀ bs b, bsetHasSpec bs b = true → bsetHasSpec (bsetFoldCiSpec bs) b = true) ∧
    (∀ bs, bsetHasHighSpec (bsetFoldCiSpec bs) = bsetHasHighSpec bs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro bs c ⟨hlo, hhi⟩
    rw [bset_fold_ci_exact.2.1, bset_fold_ci_exact.2.1]
    unfold bsetFoldCiBit
    have hsub_nat : (c - (32 : U8)).toNat = c.toNat - 32 := u8_sub32_toNat (by omega)
    have hback : (c - (32 : U8)) + (32 : U8) = c := by
      apply UInt8.toNat_inj.mp
      rw [u8_add32_toNat (by omega), hsub_nat]; omega
    have hc1 : (97 : U8) ≤ c := hlo
    have hc2 : c ≤ (122 : U8) := hhi
    have hu1 : (65 : U8) ≤ c - (32 : U8) := by change 65 ≤ (c - (32 : U8)).toNat; omega
    have hu2 : c - (32 : U8) ≤ (90 : U8) := by change (c - (32 : U8)).toNat ≤ 90; omega
    have hu_not_lo : ¬ ((97 : U8) ≤ c - (32 : U8)) := by
      intro h; change 97 ≤ (c - (32 : U8)).toNat at h; omega
    simp [hc1, hc2, hu1, hu2, hu_not_lo, hback, Bool.or_comm]
  · intro bs b
    unfold asciiFoldSpec
    by_cases h : (65 : U8) ≤ b ∧ b ≤ (90 : U8)
    · have hb : 65 ≤ b.toNat ∧ b.toNat ≤ 90 := ⟨h.1, h.2⟩
      have hadd_nat : (b + (32 : U8)).toNat = b.toNat + 32 := u8_add32_toNat (by omega)
      have hsub : (b + (32 : U8)) - (32 : U8) = b := by
        apply UInt8.toNat_inj.mp
        rw [u8_sub32_toNat (by omega), hadd_nat]; omega
      simp only [h.1, h.2, decide_true, Bool.and_self, ite_true]
      rw [bset_fold_ci_exact.2.1, bset_fold_ci_exact.2.1]
      unfold bsetFoldCiBit
      have hnot_lo : ¬ ((97 : U8) ≤ b) := by intro hle; change 97 ≤ b.toNat at hle; omega
      have hadd1 : (97 : U8) ≤ b + (32 : U8) := by change 97 ≤ (b + (32 : U8)).toNat; omega
      have hadd2 : b + (32 : U8) ≤ (122 : U8) := by change (b + (32 : U8)).toNat ≤ 122; omega
      simp [h.1, h.2, hnot_lo, hadd1, hadd2, hsub, Bool.or_comm]
    · have hf : ((65 : U8) ≤ b && b ≤ (90 : U8)) = false := by
        by_cases ha : (65 : U8) ≤ b
        · have hb : ¬ (b ≤ (90 : U8)) := fun hb => h ⟨ha, hb⟩
          simp [ha, hb]
        · simp [ha]
      simp [hf]
  · intro bs b hhas
    rw [bset_fold_ci_exact.2.1]
    unfold bsetFoldCiBit
    split
    · simp [hhas]
    · split <;> simp [hhas]
  · intro bs
    have hhi_eq : ∀ b : U8, 128 ≤ b.toNat → bsetHasSpec (bsetFoldCiSpec bs) b = bsetHasSpec bs b := by
      intro b hge
      rw [bset_fold_ci_exact.2.1]
      unfold bsetFoldCiBit
      have h1 : ¬ (b ≤ (122 : U8)) := by intro h; change b.toNat ≤ 122 at h; omega
      have h2 : ¬ (b ≤ (90 : U8)) := by intro h; change b.toNat ≤ 90 at h; omega
      simp [h1, h2]
    cases h1 : bsetHasHighSpec (bsetFoldCiSpec bs) <;> cases h2 : bsetHasHighSpec bs
    · rfl
    · exfalso
      rcases (bset_has_high_exact.2 bs).mp h2 with ⟨b, hge, hhas⟩
      have htrue : bsetHasHighSpec (bsetFoldCiSpec bs) = true :=
        (bset_has_high_exact.2 _).mpr ⟨b, hge, by rw [hhi_eq b hge]; exact hhas⟩
      rw [htrue] at h1; contradiction
    · exfalso
      rcases (bset_has_high_exact.2 (bsetFoldCiSpec bs)).mp h1 with ⟨b, hge, hhas⟩
      have htrue : bsetHasHighSpec bs = true :=
        (bset_has_high_exact.2 bs).mpr ⟨b, hge, by rw [← hhi_eq b hge]; exact hhas⟩
      rw [htrue] at h2; contradiction
    · rfl

/-! ### Section 2: Classifiers & Shorthand Character Classes (Theorems 10–13) -/

/-- Theorem 10: Exact classification of `fast_is_escaped_lit` and `fast_is_meta`, exact inclusion, and ASCII non-alphanumeric property. -/
theorem fast_is_escaped_lit_and_meta_exact :
    (∀ b, fast_is_escaped_lit b = .ok (isEscapedLitSpec b)) ∧
    (∀ b, fast_is_meta b = .ok (isMetaSpec b)) ∧
    (∀ b, isEscapedLitSpec b = (isMetaSpec b || b == (47 : U8) || b == (45 : U8))) ∧
    (∀ b, isMetaSpec b = true → isEscapedLitSpec b = true) ∧
    (∀ b, isEscapedLitSpec b = true → b.toNat < 128 ∧ isWordByte b = false) := by
  have hesc : ∀ b, fast_is_escaped_lit b = .ok (isEscapedLitSpec b) := by
    intro b
    unfold fast_is_escaped_lit isEscapedLitSpec
    cases h : (b == 46 || b == 47 || b == 45 || b == 43 || b == 63 || b == 42 || b == 92 ||
        b == 94 || b == 36 || b == 40 || b == 41 || b == 91 || b == 93 || b == 123 ||
        b == 125 || b == 124) <;>
      simp [h, res_bind_ok, res_bind_ub, res_pure_eq]
  have hmeta : ∀ b, fast_is_meta b = .ok (isMetaSpec b) := by
    intro b
    unfold fast_is_meta isMetaSpec
    cases h : (b == 46 || b == 43 || b == 63 || b == 42 || b == 92 || b == 94 || b == 36 ||
        b == 40 || b == 41 || b == 91 || b == 93 || b == 123 || b == 125 || b == 124) <;>
      simp [h, res_bind_ok, res_bind_ub, res_pure_eq]
  have hrel : ∀ b, isEscapedLitSpec b = (isMetaSpec b || b == (47 : U8) || b == (45 : U8)) := by
    intro b
    unfold isEscapedLitSpec isMetaSpec
    by_cases h47 : b = (47 : U8)
    · subst h47; decide
    · by_cases h45 : b = (45 : U8)
      · subst h45; decide
      · simp [beq_false_of_ne h47, beq_false_of_ne h45]
  refine ⟨hesc, hmeta, hrel, ?_, ?_⟩
  · intro b hm
    rw [hrel, hm]; rfl
  · intro b he
    unfold isEscapedLitSpec at he
    simp only [Bool.or_eq_true, beq_iff_eq] at he
    rcases he with (((((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
      decide

private theorem bsetHasSpec_digitSet (b : U8) :
    bsetHasSpec digitByteSet b = isDigitByte b := by
  unfold digitByteSet isDigitByte
  rw [bsetHasSpec_setRange _ 48 57 (by decide) b, bsetHasSpec_empty, Bool.or_false]
  by_cases h : 48 ≤ b.toNat ∧ b.toNat ≤ 57
  · have h1 : (48 : U8) ≤ b := h.1
    have h2 : b ≤ (57 : U8) := h.2
    simp [h, h1, h2]
  · have hfalse : ((48 : U8) ≤ b && b ≤ (57 : U8)) = false := by
      by_cases h1 : (48 : U8) ≤ b
      · have h2 : ¬ (b ≤ (57 : U8)) := fun h2 => h ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    simp [h, hfalse]

private theorem bsetHasSpec_wordSet (b : U8) :
    bsetHasSpec wordByteSet b = isWordByte b := by
  unfold wordByteSet isWordByte isDigitByte
  rw [bsetHasSpec_set, bsetHasSpec_setRange _ 97 122 (by decide),
    bsetHasSpec_setRange _ 65 90 (by decide), bsetHasSpec_setRange _ 48 57 (by decide),
    bsetHasSpec_empty, Bool.or_false]
  have h1 : decide (48 ≤ b.toNat ∧ b.toNat ≤ 57) = ((48 : U8) ≤ b && b ≤ (57 : U8)) := by
    by_cases h : 48 ≤ b.toNat ∧ b.toNat ≤ 57
    · have ha : (48 : U8) ≤ b := h.1; have hb : b ≤ (57 : U8) := h.2; simp [h, ha, hb]
    · have hf : ((48 : U8) ≤ b && b ≤ (57 : U8)) = false := by
        by_cases ha : (48 : U8) ≤ b
        · have hb : ¬ (b ≤ (57 : U8)) := fun hb => h ⟨ha, hb⟩; simp [ha, hb]
        · simp [ha]
      simp [h, hf]
  have h2 : decide (65 ≤ b.toNat ∧ b.toNat ≤ 90) = ((65 : U8) ≤ b && b ≤ (90 : U8)) := by
    by_cases h : 65 ≤ b.toNat ∧ b.toNat ≤ 90
    · have ha : (65 : U8) ≤ b := h.1; have hb : b ≤ (90 : U8) := h.2; simp [h, ha, hb]
    · have hf : ((65 : U8) ≤ b && b ≤ (90 : U8)) = false := by
        by_cases ha : (65 : U8) ≤ b
        · have hb : ¬ (b ≤ (90 : U8)) := fun hb => h ⟨ha, hb⟩; simp [ha, hb]
        · simp [ha]
      simp [h, hf]
  have h3 : decide (97 ≤ b.toNat ∧ b.toNat ≤ 122) = ((97 : U8) ≤ b && b ≤ (122 : U8)) := by
    by_cases h : 97 ≤ b.toNat ∧ b.toNat ≤ 122
    · have ha : (97 : U8) ≤ b := h.1; have hb : b ≤ (122 : U8) := h.2; simp [h, ha, hb]
    · have hf : ((97 : U8) ≤ b && b ≤ (122 : U8)) = false := by
        by_cases ha : (97 : U8) ≤ b
        · have hb : ¬ (b ≤ (122 : U8)) := fun hb => h ⟨ha, hb⟩; simp [ha, hb]
        · simp [ha]
      simp [h, hf]
  rw [h1, h2, h3]
  cases ((48 : U8) ≤ b && b ≤ (57 : U8)) <;>
    cases ((65 : U8) ≤ b && b ≤ (90 : U8)) <;>
    cases ((97 : U8) ≤ b && b ≤ (122 : U8)) <;>
    cases (b == (95 : U8)) <;> rfl

private theorem bsetHasSpec_spaceSet (b : U8) :
    bsetHasSpec spaceByteSet b = isSpaceByte b := by
  unfold spaceByteSet isSpaceByte
  simp only [bsetHasSpec_set, bsetHasSpec_empty, Bool.or_false]
  cases b == 32 <;> cases b == 9 <;> cases b == 10 <;>
    cases b == 13 <;> cases b == 12 <;> cases b == 11 <;> rfl

private theorem bsetHasSpec_shorthandSet (esc b : U8) :
    bsetHasSpec (shorthandSetSpec esc) b = shorthandByteSpec esc b := by
  unfold shorthandSetSpec shorthandByteSpec
  by_cases h1 : esc = 100
  · subst h1; simp [bsetHasSpec_digitSet]
  · by_cases h2 : esc = 68
    · subst h2; simp [bsetHasSpec_invert, bsetHasSpec_digitSet]
    · by_cases h3 : esc = 119
      · subst h3; simp [bsetHasSpec_wordSet]
      · by_cases h4 : esc = 87
        · subst h4; simp [bsetHasSpec_invert, bsetHasSpec_wordSet]
        · by_cases h5 : esc = 115
          · subst h5; simp [bsetHasSpec_spaceSet]
          · by_cases h6 : esc = 83
            · subst h6; simp [bsetHasSpec_invert, bsetHasSpec_spaceSet]
            · simp [h1, h2, h3, h4, h5, h6, bsetHasSpec_empty]

private theorem bset_add_shorthand_some_eq (bs : ByteSet) (esc : U8) :
    bset_add_shorthand (some bs) esc = .ok (isShorthandEsc esc, some (bsetAddShorthandSpec bs esc)) := by
  have hor_done : ∀ (s : ByteSet),
      rangeLoop (ρ := OdinBool × Option ByteSet) (0 : I64) (4 : I64) (some bs, s)
        (fun w st => do
          let sw ← fixedGetI64 st.2 w
          let d ← derefMut st.1
          let dw ← fixedGetI64 d w
          let setv ← fixedSetI64 d w (dw ||| sw)
          Result.ok (LoopStep.cont (some setv, st.2))) =
      .ok (.done (some (bsetOrSpec bs s), s)) := by
    intro s
    rw [rangeLoop_0_4]
    simp [rangeLoopNat, fixedGetI64, fixedSetI64, derefMut, res_bind_ok, res_bind_ub, res_pure_eq]
    apply Vector.ext
    intro i hi
    unfold bsetOrSpec
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp
  unfold bset_add_shorthand isShorthandEsc bsetAddShorthandSpec
  by_cases h1 : esc = 100
  · subst h1
    simp only [beq_self_eq_true, Bool.true_or, ite_true,
      show ((100 : U8) == (68 : U8)) = false by decide, Bool.false_eq_true, ite_false,
      res_bind_ok, res_bind_ub, res_pure_eq,
      rangeLoopU8Incl_bset_set_pair, show ((48 : U8).toNat = 48) by rfl,
      show ((57 : U8).toNat = 57) by rfl, hor_done]
    rfl
  · by_cases h2 : esc = 68
    · subst h2
      simp only [beq_self_eq_true, Bool.or_true, ite_true,
        res_bind_ok, res_bind_ub, res_pure_eq,
        rangeLoopU8Incl_bset_set_pair, show ((48 : U8).toNat = 48) by rfl,
        show ((57 : U8).toNat = 57) by rfl,
        bset_invert_some_eq, derefMut_some, hor_done]
      rfl
    · by_cases h3 : esc = 119
      · subst h3
        simp only [show ((119 : U8) == 100) = false by decide,
          show ((119 : U8) == 68) = false by decide,
          beq_self_eq_true, Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true,
          show ((119 : U8) == 87) = false by decide,
          res_bind_ok, res_bind_ub, res_pure_eq,
          rangeLoopU8Incl_bset_set_pair,
          show ((48 : U8).toNat = 48) by rfl, show ((57 : U8).toNat = 57) by rfl,
          show ((65 : U8).toNat = 65) by rfl, show ((90 : U8).toNat = 90) by rfl,
          show ((97 : U8).toNat = 97) by rfl, show ((122 : U8).toNat = 122) by rfl]
        simp only [bset_set_some_eq, derefMut_some, hor_done, res_bind_ok, res_bind_ub, res_pure_eq]
        rfl
      · by_cases h4 : esc = 87
        · subst h4
          simp only [show ((87 : U8) == 100) = false by decide,
            show ((87 : U8) == 68) = false by decide,
            show ((87 : U8) == 119) = false by decide,
            beq_self_eq_true, Bool.false_or, Bool.or_true, Bool.false_eq_true, ite_false, ite_true,
            res_bind_ok, res_bind_ub, res_pure_eq,
            rangeLoopU8Incl_bset_set_pair,
            show ((48 : U8).toNat = 48) by rfl, show ((57 : U8).toNat = 57) by rfl,
            show ((65 : U8).toNat = 65) by rfl, show ((90 : U8).toNat = 90) by rfl,
            show ((97 : U8).toNat = 97) by rfl, show ((122 : U8).toNat = 122) by rfl]
          simp only [bset_set_some_eq, bset_invert_some_eq, derefMut_some, hor_done, res_bind_ok, res_bind_ub, res_pure_eq]
          rfl
        · by_cases h5 : esc = 115
          · subst h5
            simp only [show ((115 : U8) == 100) = false by decide,
              show ((115 : U8) == 68) = false by decide,
              show ((115 : U8) == 119) = false by decide,
              show ((115 : U8) == 87) = false by decide,
              show ((115 : U8) == 83) = false by decide,
              beq_self_eq_true, Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true,
              res_bind_ok, res_bind_ub, res_pure_eq,
              bset_set_some_eq, derefMut_some, hor_done]
            rfl
          · by_cases h6 : esc = 83
            · subst h6
              simp only [show ((83 : U8) == 100) = false by decide,
                show ((83 : U8) == 68) = false by decide,
                show ((83 : U8) == 119) = false by decide,
                show ((83 : U8) == 87) = false by decide,
                show ((83 : U8) == 115) = false by decide,
                beq_self_eq_true, Bool.false_or, Bool.or_true, Bool.false_eq_true, ite_false, ite_true,
                res_bind_ok, res_bind_ub, res_pure_eq,
                bset_set_some_eq, bset_invert_some_eq, derefMut_some, hor_done]
              rfl
            · simp only [isShorthandEsc, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
                beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6,
                Bool.false_or, Bool.false_eq_true, ite_false,
                res_bind_ok, res_bind_ub, res_pure_eq]

/-- Theorem 11: Exact semantics of `bset_add_shorthand` and additive bitmask equivalence to `\d`/`\D`/`\w`/`\W`/`\s`/`\S`. -/
theorem bset_add_shorthand_exact :
    (∀ bs esc, bset_add_shorthand (some bs) esc =
      .ok (isShorthandEsc esc, some (bsetAddShorthandSpec bs esc))) ∧
    (∀ bs esc b, bsetHasSpec (bsetAddShorthandSpec bs esc) b =
      (bsetHasSpec bs b || shorthandByteSpec esc b)) := by
  refine ⟨bset_add_shorthand_some_eq, ?_⟩
  intro bs esc b
  unfold bsetAddShorthandSpec
  by_cases h : isShorthandEsc esc = true
  · simp [h, bsetHasSpec_or, bsetHasSpec_shorthandSet]
  · have hf : isShorthandEsc esc = false := by
      cases hs : isShorthandEsc esc
      · rfl
      · exact absurd hs h
    have hsh : shorthandByteSpec esc b = false := by
      unfold isShorthandEsc at hf
      unfold shorthandByteSpec
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf
      rcases hf with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      simp [h1, h2, h3, h4, h5, h6]
    simp [hf, hsh]

/-- Theorem 12: Shorthand class duality (`\D = ~\d`, `\W = ~\w`, `\S = ~\s`), `\d ⊆ \w`, disjointness with `\s`, and high-bit flags. -/
theorem bset_add_shorthand_classes_and_duality :
    (shorthandSetSpec 68 = bsetInvertSpec (shorthandSetSpec 100)) ∧
    (shorthandSetSpec 87 = bsetInvertSpec (shorthandSetSpec 119)) ∧
    (shorthandSetSpec 83 = bsetInvertSpec (shorthandSetSpec 115)) ∧
    (∀ b, bsetHasSpec digitByteSet b = true → bsetHasSpec wordByteSet b = true) ∧
    (bsetDisjointSpec digitByteSet spaceByteSet = true) ∧
    (bsetDisjointSpec wordByteSet spaceByteSet = true) ∧
    (bsetHasHighSpec digitByteSet = false ∧ bsetHasHighSpec wordByteSet = false ∧ bsetHasHighSpec spaceByteSet = false) ∧
    (bsetHasHighSpec (shorthandSetSpec 68) = true ∧ bsetHasHighSpec (shorthandSetSpec 87) = true ∧ bsetHasHighSpec (shorthandSetSpec 83) = true) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hd
    rw [bsetHasSpec_digitSet] at hd
    rw [bsetHasSpec_wordSet]
    unfold isWordByte
    simp [hd]
  · rw [bset_disjoint_exact_and_laws.2.1]
    intro c
    rw [bsetHasSpec_digitSet, bsetHasSpec_spaceSet]
    unfold isDigitByte isSpaceByte
    have hc : c.toNat < 256 := c.toNat_lt
    by_cases hd : 48 ≤ c.toNat ∧ c.toNat ≤ 57
    · have hs : (c == 32 || c == 9 || c == 10 || c == 13 || c == 12 || c == 11) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> (intro h; subst h; simp at hd)
      simp [hs]
    · have hdf : ((48 : U8) ≤ c && c ≤ (57 : U8)) = false := by
        by_cases h1 : (48 : U8) ≤ c
        · have h2 : ¬ (c ≤ (57 : U8)) := fun h2 => hd ⟨h1, h2⟩; simp [h1, h2]
        · simp [h1]
      simp [hdf]
  · rw [bset_disjoint_exact_and_laws.2.1]
    intro c
    rw [bsetHasSpec_wordSet, bsetHasSpec_spaceSet]
    unfold isWordByte isDigitByte isSpaceByte
    by_cases hs : c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13 ∨ c = 12 ∨ c = 11
    · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have h1 : c ≠ 32 := fun h => hs (Or.inl h)
      have h2 : c ≠ 9 := fun h => hs (Or.inr (Or.inl h))
      have h3 : c ≠ 10 := fun h => hs (Or.inr (Or.inr (Or.inl h)))
      have h4 : c ≠ 13 := fun h => hs (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have h5 : c ≠ 12 := fun h => hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      have h6 : c ≠ 11 := fun h => hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      simp [h1, h2, h3, h4, h5, h6]
  · refine ⟨?_, ?_, ?_⟩
    · cases h : bsetHasHighSpec digitByteSet
      · rfl
      · exfalso
        rcases (bset_has_high_exact.2 _).mp h with ⟨b, hge, hhas⟩
        rw [bsetHasSpec_digitSet] at hhas
        unfold isDigitByte at hhas
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hhas
        have : b.toNat ≤ 57 := hhas.2
        omega
    · cases h : bsetHasHighSpec wordByteSet
      · rfl
      · exfalso
        rcases (bset_has_high_exact.2 _).mp h with ⟨b, hge, hhas⟩
        rw [bsetHasSpec_wordSet] at hhas
        unfold isWordByte isDigitByte at hhas
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhas
        rcases hhas with (((⟨_, h1⟩ | ⟨_, h2⟩) | ⟨_, h3⟩) | rfl)
        · have : b.toNat ≤ 57 := h1; omega
        · have : b.toNat ≤ 90 := h2; omega
        · have : b.toNat ≤ 122 := h3; omega
        · simp at hge
    · cases h : bsetHasHighSpec spaceByteSet
      · rfl
      · exfalso
        rcases (bset_has_high_exact.2 _).mp h with ⟨b, hge, hhas⟩
        rw [bsetHasSpec_spaceSet] at hhas
        unfold isSpaceByte at hhas
        simp only [Bool.or_eq_true, beq_iff_eq] at hhas
        rcases hhas with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> simp at hge
  · refine ⟨?_, ?_, ?_⟩
    · exact (bset_has_high_exact.2 _).mpr ⟨(128 : U8), by decide, by
        rw [bsetHasSpec_shorthandSet]; decide⟩
    · exact (bset_has_high_exact.2 _).mpr ⟨(128 : U8), by decide, by
        rw [bsetHasSpec_shorthandSet]; decide⟩
    · exact (bset_has_high_exact.2 _).mpr ⟨(128 : U8), by decide, by
        rw [bsetHasSpec_shorthandSet]; decide⟩

/-- Theorem 13: Unknown escapes in `bset_add_shorthand` leave `bs` untouched (even for `none`), whereas valid shorthands trap nil pointers. -/
theorem bset_add_shorthand_unknown_preserves_and_nil_ub :
    (∀ bs esc, isShorthandEsc esc = false → bset_add_shorthand bs esc = .ok (false, bs)) ∧
    (bset_add_shorthand none (100 : U8) = .ub "nil pointer dereference") ∧
    (bset_add_shorthand none (115 : U8) = .ub "nil pointer dereference") := by
  refine ⟨?_, ?_, ?_⟩
  · intro bs esc hf
    unfold isShorthandEsc at hf
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf
    rcases hf with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    unfold bset_add_shorthand
    simp [h1, h2, h3, h4, h5, h6, res_bind_ok, res_bind_ub, res_pure_eq]
  · unfold bset_add_shorthand
    simp only [beq_self_eq_true, Bool.true_or, ite_true,
      show ((100 : U8) == (68 : U8)) = false by decide, Bool.false_eq_true, ite_false]
    have hloop : ∀ (cur rem : Nat) (s : ByteSet),
        cur + rem ≤ 256 →
        rangeLoopNatU8 (ρ := OdinBool × Option ByteSet) cur rem ((none : Option ByteSet), s)
          (fun c st => do
            let (bs', s') := st
            let u ← bset_set (some s') c
            let s'' ← derefMut u
            pure (LoopStep.cont (bs', s''))) =
        .ok (.done (none, bsetSetRangeSpec.go cur rem s)) := by
      intro cur rem s hb
      induction rem generalizing cur s with
      | zero => simp [rangeLoopNatU8, bsetSetRangeSpec.go]
      | succ k ih =>
        simp only [rangeLoopNatU8, bsetSetRangeSpec.go, res_bind_ok, res_bind_ub, res_pure_eq]
        rw [bset_set_some_eq]
        simp only [derefMut, res_bind_ok, res_bind_ub, res_pure_eq]
        exact ih (cur + 1) (bsetSetSpec s (UInt8.ofNat cur)) (by omega)
    have h1 : rangeLoopU8Incl (ρ := OdinBool × Option ByteSet) (48 : U8) (57 : U8) ((none : Option ByteSet), emptyByteSet)
        (fun c st => do
          let (bs', s') := st
          let u ← bset_set (some s') c
          let s'' ← derefMut u
          pure (LoopStep.cont (bs', s''))) = .ok (.done (none, digitByteSet)) := by
      unfold rangeLoopU8Incl
      simp only [show ((48 : U8).toNat ≤ (57 : U8).toNat) by decide, ite_true]
      exact hloop 48 10 emptyByteSet (by decide)
    change (do match ← rangeLoopU8Incl (48 : U8) (57 : U8) ((none : Option ByteSet), emptyByteSet) _ with
      | .ret r => return r
      | .done d => match ← rangeLoop (0 : I64) (4 : I64) d _ with
        | .ret r => return r
        | .done d' => return (true, d'.1)) = .ub "nil pointer dereference"
    rw [h1]
    simp only [res_bind_ok, res_pure_eq]
    unfold rangeLoop
    rw [if_pos (by decide : (0 : I64).toInt < (4 : I64).toInt)]
    have hrem : ((4 : I64).toInt - (0 : I64).toInt).toNat = 4 := by decide
    rw [hrem]
    simp [rangeLoopNat, fixedGetI64, derefMut]
  · unfold bset_add_shorthand
    simp only [show ((115 : U8) == 100) = false by decide,
      show ((115 : U8) == 68) = false by decide,
      show ((115 : U8) == 119) = false by decide,
      show ((115 : U8) == 87) = false by decide,
      show ((115 : U8) == 83) = false by decide,
      beq_self_eq_true, Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true,
      bset_set_some_eq, derefMut, res_bind_ok, res_bind_ub, res_pure_eq]
    unfold rangeLoop
    rw [if_pos (by decide : (0 : I64).toInt < (4 : I64).toInt)]
    have hrem : ((4 : I64).toInt - (0 : I64).toInt).toNat = 4 := by decide
    rw [hrem]
    simp [rangeLoopNat, fixedGetI64, derefMut]

/-! ### Section 3: `#no_bounds_check` UTF-8 Byte-Set Stepper (`bset_step`, Theorems 14–15) -/

/-- Theorem 14: Universal `#no_bounds_check` bounds-safety and exact specification of `bset_step` for ALL `p : I64` (no `p` preconditions!) plus step bounds `0 ≤ step ≤ 4` and `p + step ≤ len(s)` when in-bounds. -/
theorem bset_step_exact_and_no_ub :
    (∀ cls s (p : I64),
      (s.size : Int) ≤ i64MaxInt →
      bset_step cls s p = .ok (bsetStepSpec cls s p)) ∧
    (∀ cls s (p : I64),
      0 ≤ p.toInt → p.toInt < s.size →
      0 ≤ (bsetStepSpec cls s p).toInt ∧
      (bsetStepSpec cls s p).toInt ≤ 4 ∧
      p.toInt + (bsetStepSpec cls s p).toInt ≤ s.size) := by
  have hexact : ∀ cls s (p : I64),
      (s.size : Int) ≤ i64MaxInt →
      bset_step cls s p = .ok (bsetStepSpec cls s p) := by
    intro cls s p hsmax
    have hlen : sliceLen s = .ok (Int64.ofInt s.size) := sliceLen_ok s hsmax
    have hlen_toInt : (Int64.ofInt (s.size : Int)).toInt = s.size :=
      int64_toInt_ofInt_nonneg hsmax
    have h0i : (0 : I64).toInt = 0 := rfl
    unfold bset_step bsetStepSpec
    by_cases hneg : p.toInt < 0
    · have hp_lt : p < (0 : I64) := int64_lt_iff_toInt.mpr (by omega)
      have hnot_in : ¬ (0 ≤ p.toInt ∧ p.toInt < s.size) := by omega
      simp only [hp_lt, hnot_in, dite_false, ite_true, res_bind_ok, res_pure_eq]
    · have hp_nlt : ¬ (p < (0 : I64)) := fun h => hneg (by have := int64_lt_iff_toInt.mp h; omega)
      simp only [hp_nlt, ite_false, hlen, res_bind_ok, res_pure_eq]
      by_cases hge : (s.size : Int) ≤ p.toInt
      · have hp_ge : decide (p ≥ Int64.ofInt s.size) = true :=
          decide_eq_true (ge_iff_le.mpr (int64_le_iff_toInt.mpr (by rw [hlen_toInt]; omega)))
        have hnot_in : ¬ (0 ≤ p.toInt ∧ p.toInt < s.size) := by omega
        simp only [hp_ge, hnot_in, dite_false, ite_true, res_bind_ok, res_pure_eq]
      · have hp_nge : decide (p ≥ Int64.ofInt s.size) = false :=
          decide_eq_false (fun h => hge (by have := int64_le_iff_toInt.mp (ge_iff_le.mp h); rw [hlen_toInt] at this; omega))
        have hp0 : 0 ≤ p.toInt := by omega
        have hplt : p.toInt < s.size := by omega
        have hget : sliceGet s p = .ok (s[p.toInt.toNat]'(by omega)) := by
          unfold sliceGet
          have hlt : p.toInt.toNat < s.size := by omega
          rw [dif_neg hneg, dif_pos hlt]
        have hsub_toInt : (Int64.ofInt (s.size : Int) - p).toInt = (s.size : Int) - p.toInt := by
          rw [Int64.toInt_sub, hlen_toInt]
          have hmax : i64MaxInt = 9223372036854775807 := rfl
          exact Int.bmod_eq_of_le (by omega) (by omega)
        simp only [hp_nge, Bool.false_eq_true, ite_false, hget, hp0, hplt, and_self, dite_true,
          res_bind_ok, res_bind_ub, res_pure_eq]
        generalize s[p.toInt.toNat]'(by omega) = b
        by_cases hlt128 : b < (128 : U8)
        · simp [hlt128, bset_has_eq]
        · simp only [hlt128, ite_false]
          have hhi : bset_has_high cls = .ok (bsetHasHighSpec cls) := bset_has_high_exact.1 cls
          simp only [hhi, res_bind_ok, res_pure_eq]
          cases hh : bsetHasHighSpec cls
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false, hlen, res_bind_ok, res_pure_eq]
            unfold utf8WidthSpec
            by_cases h240 : b ≥ (240 : U8)
            · have hle_iff : ((4 : I64) ≤ Int64.ofInt s.size - p) ↔ (p.toInt + (4 : I64).toInt ≤ s.size) := by
                rw [int64_le_iff_toInt, hsub_toInt]; omega
              by_cases hfit : p.toInt + (4 : I64).toInt ≤ s.size
              · simp only [h240, ite_true, hle_iff.mpr hfit, hfit]
              · simp only [h240, ite_true, show ¬ ((4 : I64) ≤ Int64.ofInt s.size - p) from fun h => hfit (hle_iff.mp h), hfit, ite_false]
            · by_cases h224 : b ≥ (224 : U8)
              · have hle_iff : ((3 : I64) ≤ Int64.ofInt s.size - p) ↔ (p.toInt + (3 : I64).toInt ≤ s.size) := by
                  rw [int64_le_iff_toInt, hsub_toInt]; omega
                by_cases hfit : p.toInt + (3 : I64).toInt ≤ s.size
                · simp only [h240, h224, ite_false, ite_true, hle_iff.mpr hfit, hfit]
                · simp only [h240, h224, ite_false, ite_true, show ¬ ((3 : I64) ≤ Int64.ofInt s.size - p) from fun h => hfit (hle_iff.mp h), hfit]
              · by_cases h192 : b ≥ (192 : U8)
                · have hle_iff : ((2 : I64) ≤ Int64.ofInt s.size - p) ↔ (p.toInt + (2 : I64).toInt ≤ s.size) := by
                    rw [int64_le_iff_toInt, hsub_toInt]; omega
                  by_cases hfit : p.toInt + (2 : I64).toInt ≤ s.size
                  · simp only [h240, h224, h192, ite_false, ite_true, hle_iff.mpr hfit, hfit]
                  · simp only [h240, h224, h192, ite_false, ite_true, show ¬ ((2 : I64) ≤ Int64.ofInt s.size - p) from fun h => hfit (hle_iff.mp h), hfit]
                · have hle_iff : ((1 : I64) ≤ Int64.ofInt s.size - p) ↔ (p.toInt + (1 : I64).toInt ≤ s.size) := by
                    rw [int64_le_iff_toInt, hsub_toInt]; omega
                  have hfit : p.toInt + (1 : I64).toInt ≤ s.size := by
                    change p.toInt + 1 ≤ s.size; omega
                  simp only [h240, h224, h192, ite_false, hle_iff.mpr hfit, hfit, ite_true]
  refine ⟨hexact, ?_⟩
  intro cls s p hp0 hplt
  have h0i : (0 : I64).toInt = 0 := rfl
  have h1i : (1 : I64).toInt = 1 := rfl
  have h2i : (2 : I64).toInt = 2 := rfl
  have h3i : (3 : I64).toInt = 3 := rfl
  have h4i : (4 : I64).toInt = 4 := rfl
  unfold bsetStepSpec
  simp only [hp0, hplt, and_self, dite_true]
  split
  · split <;> omega
  · split
    · omega
    · unfold utf8WidthSpec
      split
      · split <;> omega
      · split
        · split <;> omega
        · split
          · split <;> omega
          · split <;> omega

/-- Theorem 15: Fix-correctness for patched `bset_step`:
    (1) `#no_bounds_check` OOB UB completely eliminated: `p < 0` and `p ≥ len(s)` both return `.ok 0` universally;
    (2) `p + step ≤ len(s)` holds universally even near `i64MaxInt` and on truncated 2/3/4-byte UTF-8 sequences (`0xC3`, `0xE2 0x82`, `0xF0 0x9F 0x98`)! -/
theorem bset_step_bugfixes :
    (∀ cls s (p : I64), (s.size : Int) ≤ i64MaxInt → p.toInt < 0 → bset_step cls s p = .ok (0 : I64)) ∧
    (∀ cls s (p : I64), (s.size : Int) ≤ i64MaxInt → (s.size : Int) ≤ p.toInt → bset_step cls s p = .ok (0 : I64)) ∧
    (bset_step allExceptNewlineSet wUtf8Trunc2 (0 : I64) = .ok (1 : I64) ∧
     bset_step allExceptNewlineSet wUtf8Trunc3 (0 : I64) = .ok (1 : I64) ∧
     bset_step allExceptNewlineSet wUtf8Trunc4 (0 : I64) = .ok (1 : I64)) ∧
    (bset_step allExceptNewlineSet wUtf8EAcute (0 : I64) = .ok (2 : I64)) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro cls s p hs hneg
    rw [bset_step_exact_and_no_ub.1 cls s p hs]
    unfold bsetStepSpec
    have hnot : ¬ (0 ≤ p.toInt ∧ p.toInt < s.size) := by omega
    simp [hnot]
  · intro cls s p hs hge
    rw [bset_step_exact_and_no_ub.1 cls s p hs]
    unfold bsetStepSpec
    have hnot : ¬ (0 ≤ p.toInt ∧ p.toInt < s.size) := by omega
    simp [hnot]
  · rw [bset_step_exact_and_no_ub.1 _ _ _ (by decide)]
    simp [bsetStepSpec, allExceptNewlineSet, bsetInvertSpec, bsetHasHighSpec, bsetSetSpec,
      emptyByteSet, utf8WidthSpec, wUtf8Trunc2]
  · rw [bset_step_exact_and_no_ub.1 _ _ _ (by decide)]
    simp [bsetStepSpec, allExceptNewlineSet, bsetInvertSpec, bsetHasHighSpec, bsetSetSpec,
      emptyByteSet, utf8WidthSpec, wUtf8Trunc3]
  · rw [bset_step_exact_and_no_ub.1 _ _ _ (by decide)]
    simp [bsetStepSpec, allExceptNewlineSet, bsetInvertSpec, bsetHasHighSpec, bsetSetSpec,
      emptyByteSet, utf8WidthSpec, wUtf8Trunc4]
  · rw [bset_step_exact_and_no_ub.1 _ _ _ (by decide)]
    simp [bsetStepSpec, allExceptNewlineSet, bsetInvertSpec, bsetHasHighSpec, bsetSetSpec,
      emptyByteSet, utf8WidthSpec, wUtf8EAcute]

/-! ### Section 4: Brace Quantifier Parser (`parse_brace_quant`, Theorems 16–20) -/

private theorem parseDigitsGo_bounds (pat : OdinString) (rem j acc dig : Nat)
    (hj : j ≤ pat.size) (hacc : acc ≤ 254) :
    match parseDigitsGo pat j acc dig rem with
    | none => True
    | some (j', v, d) =>
      j ≤ j' ∧ j' ≤ pat.size ∧ v ≤ 254 ∧ dig ≤ d ∧ d - dig = j' - j := by
  induction rem generalizing j acc dig with
  | zero => simp [parseDigitsGo]; omega
  | succ r ih =>
    dsimp only [parseDigitsGo]
    by_cases hlt : j < pat.size
    · simp only [hlt, dite_true]
      by_cases hdig : ((48 : U8) ≤ pat[j]'hlt && pat[j]'hlt ≤ (57 : U8)) = true
      · simp only [hdig, ite_true]
        by_cases hov : acc * 10 + (pat[j]'hlt - (48 : U8)).toNat > 254
        · simp [hov]
        · simp only [hov, ite_false]
          have hih := ih (j + 1) (acc * 10 + (pat[j]'hlt - (48 : U8)).toNat) (dig + 1) (by omega) (by omega)
          cases hres : parseDigitsGo pat (j + 1) (acc * 10 + (pat[j]'hlt - (48 : U8)).toNat) (dig + 1) r with
          | none => trivial
          | some t =>
            rcases t with ⟨j', v, d⟩
            rw [hres] at hih
            omega
      · simp [hdig]; omega
    · simp [hlt]; omega

private theorem parseDigitsAux_bounds (pat : OdinString) (j acc dig : Nat)
    (hj : j ≤ pat.size) (hacc : acc ≤ 254) :
    match parseDigitsAux pat j acc dig with
    | none => True
    | some (j', v, d) =>
      j ≤ j' ∧ j' ≤ pat.size ∧ v ≤ 254 ∧ dig ≤ d ∧ d - dig = j' - j :=
  parseDigitsGo_bounds pat (pat.size - j) j acc dig hj hacc

private theorem parseDigitsAux_unfold (pat : OdinString) (j acc dig : Nat) :
    parseDigitsAux pat j acc dig =
      if h : j < pat.size then
        let c := pat[j]'h
        if (48 : U8) ≤ c && c ≤ (57 : U8) then
          let acc' := acc * 10 + (c - (48 : U8)).toNat
          if acc' > 254 then none
          else parseDigitsAux pat (j + 1) acc' (dig + 1)
        else
          some (j, acc, dig)
      else
        some (j, acc, dig) := by
  unfold parseDigitsAux
  by_cases hlt : j < pat.size
  · have hrem : pat.size - j = (pat.size - (j + 1)) + 1 := by omega
    rw [hrem]
    simp [parseDigitsGo, hlt]
  · have hrem : pat.size - j = 0 := by omega
    rw [hrem]
    simp [parseDigitsGo, hlt]

private theorem parse_brace_digit_loop1
    (pat : OdinString) (idx : I64) (min_r max_r : U8) (ok : Bool)
    (hs : (pat.size : Int) ≤ i64MaxInt - 1)
    (fuel j m mDig : Nat)
    (hj : j ≤ pat.size) (hm : m ≤ 254) (hdig : (mDig : Int) + (pat.size - j : Int) ≤ i64MaxInt)
    (hfuel : pat.size - j + 1 ≤ fuel) :
    whileLoop fuel
      (fun (__cst_129 : ((Option I64) × I64 × I64 × I64 × U8 × U8 × OdinBool)) => do
        let (_, __cst_129_j, _, _, _, _, _) := __cst_129
        let j : I64 := __cst_129_j
        pure ((← (if (← (if (j < (← sliceLen (pat))) then (do pure (decide (((← sliceGet (pat) (j)) >= (48 : U8))))) else pure false)) then (do pure (decide (((← sliceGet (pat) (j)) <= (57 : U8))))) else pure false))))
      (fun (__bst_130 : ((Option I64) × I64 × I64 × I64 × U8 × U8 × OdinBool)) => do
        let (__bst_130_idx, __bst_130_j, __bst_130_m, __bst_130_m_dig, __bst_130_max_r, __bst_130_min_r, __bst_130_ok) := __bst_130
        let mut idx : (Option I64) := __bst_130_idx
        let mut j : I64 := __bst_130_j
        let mut m : I64 := __bst_130_m
        let mut m_dig : I64 := __bst_130_m_dig
        let mut max_r : U8 := __bst_130_max_r
        let mut min_r : U8 := __bst_130_min_r
        let mut ok : OdinBool := __bst_130_ok
        let __asgn_131 : I64 := ((m * (10 : I64)) + (u8ToI64 (((← sliceGet (pat) (j)) - (48 : U8)))))
        m := __asgn_131
        let __asgn_132 : I64 := (1 : I64)
        let __upd_133 : I64 := (m_dig + __asgn_132)
        m_dig := __upd_133
        if (m > (254 : I64)) then do
          return LoopStep.ret ((((0 : U8), (0 : U8), false), idx))
        let __asgn_134 : I64 := (1 : I64)
        let __upd_135 : I64 := (j + __asgn_134)
        j := __upd_135
        return LoopStep.cont (idx, j, m, m_dig, max_r, min_r, ok))
      (some idx, Int64.ofInt j, Int64.ofInt m, Int64.ofInt mDig, max_r, min_r, ok) =
    match parseDigitsAux pat j m mDig with
    | none => .ok (.ret (((0 : U8), (0 : U8), false), some idx))
    | some (j', m', mDig') =>
      .ok (.done (some idx, Int64.ofInt j', Int64.ofInt m', Int64.ofInt mDig', max_r, min_r, ok)) := by
  induction fuel generalizing j m mDig with
  | zero => omega
  | succ f ih =>
    have hmax : i64MaxInt = 9223372036854775807 := rfl
    have hlen : sliceLen pat = .ok (Int64.ofInt pat.size) := sliceLen_ok pat (by omega)
    have hj_toInt : (Int64.ofInt (j : Int)).toInt = j := int64_toInt_ofInt_nonneg (by omega)
    have hsz_toInt : (Int64.ofInt (pat.size : Int)).toInt = pat.size := int64_toInt_ofInt_nonneg (by omega)
    have hlt_iff : (Int64.ofInt (j : Int) < Int64.ofInt (pat.size : Int)) ↔ j < pat.size := by
      rw [int64_lt_iff_toInt, hj_toInt, hsz_toInt]; omega
    unfold whileLoop
    rw [parseDigitsAux_unfold]
    by_cases hjlt : j < pat.size
    · have hget : sliceGet pat (Int64.ofInt j) = .ok (pat[j]'hjlt) :=
        sliceGet_ok pat j hjlt (by omega)
      simp only [hlen, hlt_iff.mpr hjlt, ite_true, hget, hjlt, dite_true,
        res_bind_ok, res_bind_ub, res_pure_eq]
      generalize pat[j]'hjlt = c
      by_cases hdigc : (48 : U8) ≤ c ∧ c ≤ (57 : U8)
      · have hge48 : decide (c ≥ (48 : U8)) = true := decide_eq_true hdigc.1
        have hle57 : decide (c ≤ (57 : U8)) = true := decide_eq_true hdigc.2
        have hsub : (c - (48 : U8)).toNat = c.toNat - 48 := u8_sub48_toNat hdigc.1
        have hc_lt10 : (c - (48 : U8)).toNat < 10 := by
          have : c.toNat ≤ 57 := hdigc.2; omega
        have hm'_nat : (Int64.ofInt (m : Int) * (10 : I64) + u8ToI64 (c - (48 : U8))) =
            Int64.ofInt ((m * 10 + (c - (48 : U8)).toNat : Nat) : Int) := by
          have hu_eq : u8ToI64 (c - (48 : U8)) = Int64.ofInt ((c - (48 : U8)).toNat : Int) := rfl
          rw [hu_eq]
          exact int64_mul10_add_digit hm hc_lt10
        have hmdig' : Int64.ofInt (mDig : Int) + (1 : I64) = Int64.ofInt ((mDig + 1 : Nat) : Int) :=
          int64_ofInt_add_one (by omega)
        have hj' : Int64.ofInt (j : Int) + (1 : I64) = Int64.ofInt ((j + 1 : Nat) : Int) :=
          int64_ofInt_add_one (by omega)
        have hgt254_iff : (Int64.ofInt ((m * 10 + (c - (48 : U8)).toNat : Nat) : Int) > (254 : I64)) ↔
            (m * 10 + (c - (48 : U8)).toNat > 254) := by
          rw [gt_iff_lt, int64_lt_iff_toInt, int64_toInt_ofInt_nonneg (by omega)]
          have h254 : (254 : I64).toInt = 254 := rfl
          rw [h254]; omega
        simp only [hge48, hle57, hdigc.1, hdigc.2, decide_true, Bool.and_self, Bool.not_true,
          Bool.false_eq_true, ite_false, ite_true, hm'_nat, hmdig', hj']
        by_cases hov : m * 10 + (c - (48 : U8)).toNat > 254
        · rw [if_pos (hgt254_iff.mpr hov), if_pos hov]; rfl
        · rw [if_neg (fun h => hov (hgt254_iff.mp h)), if_neg hov]
          simp only [res_bind_ok, res_pure_eq]
          simpa [hlen, res_bind_ok, res_pure_eq] using
            ih (j + 1) (m * 10 + (c - (48 : U8)).toNat) (mDig + 1)
              (by omega) (by omega) (by omega) (by omega)
      · by_cases h1 : (48 : U8) ≤ c
        · have h2 : ¬ (c ≤ (57 : U8)) := fun h2 => hdigc ⟨h1, h2⟩
          have hge : decide (c ≥ (48 : U8)) = true := decide_eq_true h1
          have hle : decide (c ≤ (57 : U8)) = false := decide_eq_false h2
          simp only [h1, h2, hge, hle, decide_true, decide_false, Bool.and_false,
            Bool.not_false, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
        · have hge : decide (c ≥ (48 : U8)) = false := decide_eq_false h1
          simp only [h1, hge, decide_false, Bool.false_and,
            Bool.not_false, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
    · have hnotlt : ¬ (Int64.ofInt (j : Int) < Int64.ofInt (pat.size : Int)) :=
        fun h => hjlt (hlt_iff.mp h)
      simp [hlen, hnotlt, hjlt, res_bind_ok, res_bind_ub, res_pure_eq]

private theorem parse_brace_digit_loop2
    (pat : OdinString) (idx : I64) (m mDig : I64) (min_r max_r : U8) (ok : Bool)
    (hs : (pat.size : Int) ≤ i64MaxInt - 1)
    (fuel j n nDig : Nat)
    (hj : j ≤ pat.size) (hn : n ≤ 254) (hdig : (nDig : Int) + (pat.size - j : Int) ≤ i64MaxInt)
    (hfuel : pat.size - j + 1 ≤ fuel) :
    whileLoop fuel
      (fun (__cst_150 : ((Option I64) × I64 × I64 × I64 × U8 × U8 × I64 × I64 × OdinBool)) => do
        let (_, __cst_150_j, _, _, _, _, _, _, _) := __cst_150
        let j : I64 := __cst_150_j
        pure ((← (if (← (if (j < (← sliceLen (pat))) then (do pure (decide (((← sliceGet (pat) (j)) >= (48 : U8))))) else pure false)) then (do pure (decide (((← sliceGet (pat) (j)) <= (57 : U8))))) else pure false))))
      (fun (__bst_151 : ((Option I64) × I64 × I64 × I64 × U8 × U8 × I64 × I64 × OdinBool)) => do
        let (__bst_151_idx, __bst_151_j, __bst_151_m, __bst_151_m_dig, __bst_151_max_r, __bst_151_min_r, __bst_151_n, __bst_151_n_dig, __bst_151_ok) := __bst_151
        let mut idx : (Option I64) := __bst_151_idx
        let mut j : I64 := __bst_151_j
        let mut m : I64 := __bst_151_m
        let mut m_dig : I64 := __bst_151_m_dig
        let mut max_r : U8 := __bst_151_max_r
        let mut min_r : U8 := __bst_151_min_r
        let mut n : I64 := __bst_151_n
        let mut n_dig : I64 := __bst_151_n_dig
        let mut ok : OdinBool := __bst_151_ok
        let __asgn_152 : I64 := ((n * (10 : I64)) + (u8ToI64 (((← sliceGet (pat) (j)) - (48 : U8)))))
        n := __asgn_152
        let __asgn_153 : I64 := (1 : I64)
        let __upd_154 : I64 := (n_dig + __asgn_153)
        n_dig := __upd_154
        if (n > (254 : I64)) then do
          return LoopStep.ret ((((0 : U8), (0 : U8), false), idx))
        let __asgn_155 : I64 := (1 : I64)
        let __upd_156 : I64 := (j + __asgn_155)
        j := __upd_156
        return LoopStep.cont (idx, j, m, m_dig, max_r, min_r, n, n_dig, ok))
      (some idx, Int64.ofInt j, m, mDig, max_r, min_r, Int64.ofInt n, Int64.ofInt nDig, ok) =
    match parseDigitsAux pat j n nDig with
    | none => .ok (.ret (((0 : U8), (0 : U8), false), some idx))
    | some (j', n', nDig') =>
      .ok (.done (some idx, Int64.ofInt j', m, mDig, max_r, min_r, Int64.ofInt n', Int64.ofInt nDig', ok)) := by
  induction fuel generalizing j n nDig with
  | zero => omega
  | succ f ih =>
    have hmax : i64MaxInt = 9223372036854775807 := rfl
    have hlen : sliceLen pat = .ok (Int64.ofInt pat.size) := sliceLen_ok pat (by omega)
    have hj_toInt : (Int64.ofInt (j : Int)).toInt = j := int64_toInt_ofInt_nonneg (by omega)
    have hsz_toInt : (Int64.ofInt (pat.size : Int)).toInt = pat.size := int64_toInt_ofInt_nonneg (by omega)
    have hlt_iff : (Int64.ofInt (j : Int) < Int64.ofInt (pat.size : Int)) ↔ j < pat.size := by
      rw [int64_lt_iff_toInt, hj_toInt, hsz_toInt]; omega
    unfold whileLoop
    rw [parseDigitsAux_unfold]
    by_cases hjlt : j < pat.size
    · have hget : sliceGet pat (Int64.ofInt j) = .ok (pat[j]'hjlt) :=
        sliceGet_ok pat j hjlt (by omega)
      simp only [hlen, hlt_iff.mpr hjlt, ite_true, hget, hjlt, dite_true,
        res_bind_ok, res_bind_ub, res_pure_eq]
      generalize pat[j]'hjlt = c
      by_cases hdigc : (48 : U8) ≤ c ∧ c ≤ (57 : U8)
      · have hge48 : decide (c ≥ (48 : U8)) = true := decide_eq_true hdigc.1
        have hle57 : decide (c ≤ (57 : U8)) = true := decide_eq_true hdigc.2
        have hsub : (c - (48 : U8)).toNat = c.toNat - 48 := u8_sub48_toNat hdigc.1
        have hc_lt10 : (c - (48 : U8)).toNat < 10 := by
          have : c.toNat ≤ 57 := hdigc.2; omega
        have hn'_nat : (Int64.ofInt (n : Int) * (10 : I64) + u8ToI64 (c - (48 : U8))) =
            Int64.ofInt ((n * 10 + (c - (48 : U8)).toNat : Nat) : Int) := by
          have hu_eq : u8ToI64 (c - (48 : U8)) = Int64.ofInt ((c - (48 : U8)).toNat : Int) := rfl
          rw [hu_eq]
          exact int64_mul10_add_digit hn hc_lt10
        have hndig' : Int64.ofInt (nDig : Int) + (1 : I64) = Int64.ofInt ((nDig + 1 : Nat) : Int) :=
          int64_ofInt_add_one (by omega)
        have hj' : Int64.ofInt (j : Int) + (1 : I64) = Int64.ofInt ((j + 1 : Nat) : Int) :=
          int64_ofInt_add_one (by omega)
        have hgt254_iff : (Int64.ofInt ((n * 10 + (c - (48 : U8)).toNat : Nat) : Int) > (254 : I64)) ↔
            (n * 10 + (c - (48 : U8)).toNat > 254) := by
          rw [gt_iff_lt, int64_lt_iff_toInt, int64_toInt_ofInt_nonneg (by omega)]
          have h254 : (254 : I64).toInt = 254 := rfl
          rw [h254]; omega
        simp only [hge48, hle57, hdigc.1, hdigc.2, decide_true, Bool.and_self, Bool.not_true,
          Bool.false_eq_true, ite_false, ite_true, hn'_nat, hndig', hj']
        by_cases hov : n * 10 + (c - (48 : U8)).toNat > 254
        · rw [if_pos (hgt254_iff.mpr hov), if_pos hov]; rfl
        · rw [if_neg (fun h => hov (hgt254_iff.mp h)), if_neg hov]
          simp only [res_bind_ok, res_pure_eq]
          simpa [hlen, res_bind_ok, res_pure_eq] using
            ih (j + 1) (n * 10 + (c - (48 : U8)).toNat) (nDig + 1)
              (by omega) (by omega) (by omega) (by omega)
      · by_cases h1 : (48 : U8) ≤ c
        · have h2 : ¬ (c ≤ (57 : U8)) := fun h2 => hdigc ⟨h1, h2⟩
          have hge : decide (c ≥ (48 : U8)) = true := decide_eq_true h1
          have hle : decide (c ≤ (57 : U8)) = false := decide_eq_false h2
          simp only [h1, h2, hge, hle, decide_true, decide_false, Bool.and_false,
            Bool.not_false, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
        · have hge : decide (c ≥ (48 : U8)) = false := decide_eq_false h1
          simp only [h1, hge, decide_false, Bool.false_and,
            Bool.not_false, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
    · have hnotlt : ¬ (Int64.ofInt (j : Int) < Int64.ofInt (pat.size : Int)) :=
        fun h => hjlt (hlt_iff.mp h)
      simp [hlen, hnotlt, hjlt, res_bind_ok, res_bind_ub, res_pure_eq]

/-- Theorem 16: Universal exact correspondence between captured `parse_brace_quant` and `parseBraceQuantSpec` for ALL `idx : I64` (including negative and past-end indices!). -/
theorem parse_brace_quant_exact
    (fuel : Nat) (pat : OdinString) (idx : I64)
    (hs : (pat.size : Int) ≤ i64MaxInt - 1)
    (hfuel : pat.size + 1 ≤ fuel) :
    parse_brace_quant fuel pat (some idx) = .ok (parseBraceQuantSpec pat idx) := by
  have hlen : sliceLen pat = .ok (Int64.ofInt pat.size) := sliceLen_ok pat (by omega)
  have hsz_toInt : (Int64.ofInt (pat.size : Int)).toInt = pat.size := int64_toInt_ofInt_nonneg (by omega)
  have h0i_val : (0 : I64).toInt = 0 := rfl
  unfold parse_brace_quant parseBraceQuantSpec
  simp only [derefMut, hlen, res_bind_ok, res_bind_ub, res_pure_eq]
  by_cases hneg : idx.toInt < 0
  · have hlt0 : idx < (0 : I64) := int64_lt_iff_toInt.mpr (by omega)
    simp only [hneg, hlt0, ite_true, res_bind_ok, res_pure_eq]
  have hnlt0 : ¬ (idx < (0 : I64)) := fun h => hneg (by have := int64_lt_iff_toInt.mp h; omega)
  simp only [hneg, hnlt0, ite_false, res_bind_ok, res_pure_eq]
  by_cases hge_sz : (pat.size : Int) ≤ idx.toInt
  · have hge0 : decide (idx ≥ Int64.ofInt pat.size) = true :=
      decide_eq_true (ge_iff_le.mpr (int64_le_iff_toInt.mpr (by rw [hsz_toInt]; omega)))
    have h0' : ¬ (idx.toInt.toNat < pat.size) := by omega
    simp only [hge0, h0', dite_false, ite_true, res_bind_ok, res_pure_eq]
  have hidx0 : 0 ≤ idx.toInt := by omega
  have hidx_le : idx.toInt ≤ pat.size := by omega
  let j0 := idx.toInt.toNat
  have hj0_eq : Int64.ofInt (j0 : Int) = idx := by
    apply Int64.toInt_inj.mp
    rw [int64_toInt_ofInt_nonneg (by omega)]
    omega
  have h0 : j0 < pat.size := by omega
  have h0' : idx.toInt.toNat < pat.size := h0
  have hge0 : decide (idx ≥ Int64.ofInt pat.size) = false :=
    decide_eq_false (fun h => hge_sz (by have := int64_le_iff_toInt.mp (ge_iff_le.mp h); rw [hsz_toInt] at this; omega))
  have hget0 : sliceGet pat idx = .ok (pat[j0]'h0) := by
    rw [← hj0_eq]; exact sliceGet_ok pat j0 h0 (by omega)
  simp only [h0, h0', dite_true, hge0, Bool.false_eq_true, ite_false, hget0, res_bind_ok, res_bind_ub, res_pure_eq]
  · by_cases hlbrace : pat[j0]'h0 == (123 : U8)
    · have hne_lbrace : (pat[j0]'h0 != (123 : U8)) = false := by simp only [bne, hlbrace, Bool.not_true]
      have hne_lbrace' : (pat[idx.toInt.toNat]'h0' != (123 : U8)) = false := hne_lbrace
      simp only [hne_lbrace, hne_lbrace', Bool.false_eq_true, ite_false]
      have hj1 : idx + (1 : I64) = Int64.ofInt ((j0 + 1 : Nat) : Int) := by
        rw [← hj0_eq]; exact int64_ofInt_add_one (by omega)
      rw [hj1]
      have h0i : (0 : I64) = Int64.ofInt (0 : Nat) := rfl
      have hloop1 := parse_brace_digit_loop1 pat idx 0 0 false hs fuel (j0 + 1) 0 0
        (by omega) (by decide) (by omega) (by omega)
      simp only [hlen, ← h0i, res_bind_ok, res_bind_ub, res_pure_eq] at hloop1
      have hbounds1 := parseDigitsAux_bounds pat (j0 + 1) 0 0 (by omega) (by decide)
      cases hpd1 : parseDigitsAux pat (j0 + 1) 0 0 with
      | none =>
        rw [hpd1] at hloop1
        simp only [hloop1, res_bind_ok, res_pure_eq]
      | some t1 =>
        rcases t1 with ⟨j1, m, mDig⟩
        rw [hpd1] at hloop1 hbounds1
        rcases hbounds1 with ⟨hj1_ge, hj1_le, hm_le, _, hmdig_eq⟩
        rw [hloop1]
        simp only [res_bind_ok, res_bind_ub, res_pure_eq]
        have hj1_toInt : (Int64.ofInt (j1 : Int)).toInt = j1 := int64_toInt_ofInt_nonneg (by omega)
        by_cases h1 : j1 < pat.size
        · have hge1 : ¬ (Int64.ofInt (j1 : Int) ≥ Int64.ofInt pat.size) := by
            rw [ge_iff_le, int64_le_iff_toInt, hj1_toInt, hsz_toInt]; omega
          have hget1 : sliceGet pat (Int64.ofInt j1) = .ok (pat[j1]'h1) :=
            sliceGet_ok pat j1 h1 (by omega)
          simp only [h1, dite_true, hge1, ite_false, hget1, res_bind_ok, res_bind_ub, res_pure_eq]
          have hm_toInt : (Int64.ofInt (m : Int)).toInt = m :=
            int64_toInt_ofInt_nonneg (by have : i64MaxInt = 9223372036854775807 := rfl; omega)
          have hmdig_toInt : (Int64.ofInt (mDig : Int)).toInt = mDig :=
            int64_toInt_ofInt_nonneg (by omega)
          have hmdig0_iff : (Int64.ofInt (mDig : Int) == (0 : I64)) = (mDig == 0) := by
            by_cases hz : mDig = 0
            · subst hz; rfl
            · have hne : Int64.ofInt (mDig : Int) ≠ (0 : I64) := by
                intro heq; have := congrArg Int64.toInt heq; rw [hmdig_toInt] at this
                have h0i : (0 : I64).toInt = 0 := rfl; omega
              simp [hz, beq_false_of_ne hne]
          have hm0_iff : (Int64.ofInt (m : Int) == (0 : I64)) = (m == 0) := by
            by_cases hz : m = 0
            · subst hz; rfl
            · have hne : Int64.ofInt (m : Int) ≠ (0 : I64) := by
                intro heq; have := congrArg Int64.toInt heq; rw [hm_toInt] at this
                have h0i : (0 : I64).toInt = 0 := rfl; omega
              simp [hz, beq_false_of_ne hne]
          by_cases hrbrace1 : pat[j1]'h1 == (125 : U8)
          · simp only [hrbrace1, ite_true, hmdig0_iff, hm0_iff]
            by_cases hbad : (mDig == 0 || m == 0) = true
            · simp [hbad]
            · simp only [hbad, ite_false]
              have hj2 : Int64.ofInt (j1 : Int) + (1 : I64) = Int64.ofInt ((j1 + 1 : Nat) : Int) :=
                int64_ofInt_add_one (by omega)
              rw [hj2]
              have hj2_toInt : (Int64.ofInt ((j1 + 1 : Nat) : Int)).toInt = j1 + 1 :=
                int64_toInt_ofInt_nonneg (by omega)
              have hu8m : i64ToU8 (Int64.ofInt m) = UInt8.ofNat m := i64ToU8_ofNat_small (by omega)
              by_cases h2 : j1 + 1 < pat.size
              · have hlt2 : Int64.ofInt ((j1 + 1 : Nat) : Int) < Int64.ofInt pat.size := by
                  rw [int64_lt_iff_toInt, hj2_toInt, hsz_toInt]; omega
                have hget2 : sliceGet pat (Int64.ofInt ((j1 + 1 : Nat) : Int)) = .ok (pat[j1 + 1]'h2) :=
                  sliceGet_ok pat (j1 + 1) h2 (by omega)
                simp only [h2, dite_true, hlt2, ite_true, hget2, res_bind_ok, res_bind_ub, res_pure_eq, derefMut_some, hu8m]
                cases (pat[j1 + 1]'h2 == (63 : U8)) <;> simp only [Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
              · have hnot2 : ¬ (Int64.ofInt ((j1 + 1 : Nat) : Int) < Int64.ofInt pat.size) := by
                  rw [int64_lt_iff_toInt, hj2_toInt, hsz_toInt]; omega
                simp only [h2, dite_false, hnot2, Bool.false_eq_true, ite_false, derefMut_some, hu8m, res_bind_ok, res_bind_ub, res_pure_eq]
          · simp only [hrbrace1, ite_false]
            by_cases hcomma : pat[j1]'h1 == (44 : U8)
            · have hne_comma : (pat[j1]'h1 != (44 : U8)) = false := by simp [bne, hcomma]
              simp only [hne_comma, Bool.false_eq_true, ite_false]
              have hj2 : Int64.ofInt (j1 : Int) + (1 : I64) = Int64.ofInt ((j1 + 1 : Nat) : Int) :=
                int64_ofInt_add_one (by omega)
              rw [hj2]
              have hj2_toInt : (Int64.ofInt ((j1 + 1 : Nat) : Int)).toInt = j1 + 1 :=
                int64_toInt_ofInt_nonneg (by omega)
              by_cases h2 : j1 + 1 < pat.size
              · have hge2 : ¬ (Int64.ofInt ((j1 + 1 : Nat) : Int) ≥ Int64.ofInt pat.size) := by
                  rw [ge_iff_le, int64_le_iff_toInt, hj2_toInt, hsz_toInt]; omega
                have hget2 : sliceGet pat (Int64.ofInt ((j1 + 1 : Nat) : Int)) = .ok (pat[j1 + 1]'h2) :=
                  sliceGet_ok pat (j1 + 1) h2 (by omega)
                simp only [h2, dite_true, hge2, ite_false, hget2, res_bind_ok, res_bind_ub, res_pure_eq]
                by_cases hrbrace2 : pat[j1 + 1]'h2 == (125 : U8)
                · simp only [hrbrace2, ite_true, hmdig0_iff]
                  by_cases hmd0 : (mDig == 0) = true
                  · simp [hmd0]
                  · simp only [hmd0, ite_false]
                    have hj3 : Int64.ofInt ((j1 + 1 : Nat) : Int) + (1 : I64) =
                        Int64.ofInt ((j1 + 2 : Nat) : Int) := int64_ofInt_add_one (by omega)
                    rw [hj3]
                    have hj3_toInt : (Int64.ofInt ((j1 + 2 : Nat) : Int)).toInt = j1 + 2 :=
                      int64_toInt_ofInt_nonneg (by omega)
                    have hu8m : i64ToU8 (Int64.ofInt m) = UInt8.ofNat m := i64ToU8_ofNat_small (by omega)
                    by_cases h3 : j1 + 2 < pat.size
                    · have hlt3 : Int64.ofInt ((j1 + 2 : Nat) : Int) < Int64.ofInt pat.size := by
                        rw [int64_lt_iff_toInt, hj3_toInt, hsz_toInt]; omega
                      have hget3 : sliceGet pat (Int64.ofInt ((j1 + 2 : Nat) : Int)) = .ok (pat[j1 + 2]'h3) :=
                        sliceGet_ok pat (j1 + 2) h3 (by omega)
                      simp only [h3, dite_true, hlt3, ite_true, hget3, res_bind_ok, res_bind_ub, res_pure_eq, derefMut_some, hu8m]
                      cases (pat[j1 + 2]'h3 == (63 : U8)) <;> simp only [Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
                    · have hnot3 : ¬ (Int64.ofInt ((j1 + 2 : Nat) : Int) < Int64.ofInt pat.size) := by
                        rw [int64_lt_iff_toInt, hj3_toInt, hsz_toInt]; omega
                      simp only [h3, dite_false, hnot3, Bool.false_eq_true, ite_false, derefMut_some, hu8m, res_bind_ok, res_bind_ub, res_pure_eq]
                · simp only [hrbrace2, Bool.false_eq_true, ite_false]
                  have hloop2 := parse_brace_digit_loop2 pat idx (Int64.ofInt m) (Int64.ofInt mDig)
                    0 0 false hs fuel (j1 + 1) 0 0 (by omega) (by decide) (by omega) (by omega)
                  simp only [hlen, ← h0i, res_bind_ok, res_bind_ub, res_pure_eq] at hloop2
                  have hbounds2 := parseDigitsAux_bounds pat (j1 + 1) 0 0 (by omega) (by decide)
                  cases hpd2 : parseDigitsAux pat (j1 + 1) 0 0 with
                  | none =>
                    rw [hpd2] at hloop2
                    simp only [hloop2, Bool.false_eq_true, ite_false, res_bind_ok, res_pure_eq]
                  | some t2 =>
                    rcases t2 with ⟨j3, n, nDig⟩
                    rw [hpd2] at hloop2 hbounds2
                    rcases hbounds2 with ⟨hj3_ge, hj3_le, hn_le, _, hndig_eq⟩
                    rw [hloop2]
                    simp only [res_bind_ok, res_bind_ub, res_pure_eq]
                    have hn_toInt : (Int64.ofInt (n : Int)).toInt = n :=
                      int64_toInt_ofInt_nonneg (by have : i64MaxInt = 9223372036854775807 := rfl; omega)
                    have hndig_toInt : (Int64.ofInt (nDig : Int)).toInt = nDig :=
                      int64_toInt_ofInt_nonneg (by omega)
                    have hj3_toInt : (Int64.ofInt (j3 : Int)).toInt = j3 :=
                      int64_toInt_ofInt_nonneg (by omega)
                    have hndig0_iff : (Int64.ofInt (nDig : Int) == (0 : I64)) = (nDig == 0) := by
                      by_cases hz : nDig = 0
                      · subst hz; rfl
                      · have hne : Int64.ofInt (nDig : Int) ≠ (0 : I64) := by
                          intro heq; have := congrArg Int64.toInt heq; rw [hndig_toInt] at this
                          have h0i : (0 : I64).toInt = 0 := rfl; omega
                        simp [hz, beq_false_of_ne hne]
                    have hn0_iff : (Int64.ofInt (n : Int) == (0 : I64)) = (n == 0) := by
                      by_cases hz : n = 0
                      · subst hz; rfl
                      · have hne : Int64.ofInt (n : Int) ≠ (0 : I64) := by
                          intro heq; have := congrArg Int64.toInt heq; rw [hn_toInt] at this
                          have h0i : (0 : I64).toInt = 0 := rfl; omega
                        simp [hz, beq_false_of_ne hne]
                    have hnltm_iff : decide (Int64.ofInt (n : Int) < Int64.ofInt (m : Int)) = decide (n < m) := by
                      by_cases hlt : n < m
                      · have : Int64.ofInt (n : Int) < Int64.ofInt (m : Int) := by
                          rw [int64_lt_iff_toInt, hn_toInt, hm_toInt]; omega
                        simp [hlt, this]
                      · have : ¬ (Int64.ofInt (n : Int) < Int64.ofInt (m : Int)) := by
                          rw [int64_lt_iff_toInt, hn_toInt, hm_toInt]; omega
                        simp [hlt, this]
                    by_cases h3 : j3 < pat.size
                    · have hge3 : ¬ (Int64.ofInt (j3 : Int) ≥ Int64.ofInt pat.size) := by
                        rw [ge_iff_le, int64_le_iff_toInt, hj3_toInt, hsz_toInt]; omega
                      have hget3 : sliceGet pat (Int64.ofInt j3) = .ok (pat[j3]'h3) :=
                        sliceGet_ok pat j3 h3 (by omega)
                      simp only [h3, dite_true, hndig0_iff, hn0_iff, hnltm_iff]
                      by_cases hbad1 : (nDig == 0 || n == 0 || decide (n < m)) = true
                      · simp [hbad1]
                      · simp only [hbad1, Bool.false_eq_true, ite_false, hge3, hget3, res_bind_ok, res_bind_ub, res_pure_eq]
                        by_cases hrbrace3 : pat[j3]'h3 == (125 : U8)
                        · have hne3 : (pat[j3]'h3 != (125 : U8)) = false := by simp [bne, hrbrace3]
                          simp only [hne3, Bool.false_eq_true, ite_false, Bool.or_false]
                          have hj4 : Int64.ofInt (j3 : Int) + (1 : I64) = Int64.ofInt ((j3 + 1 : Nat) : Int) :=
                            int64_ofInt_add_one (by omega)
                          rw [hj4]
                          have hj4_toInt : (Int64.ofInt ((j3 + 1 : Nat) : Int)).toInt = j3 + 1 :=
                            int64_toInt_ofInt_nonneg (by omega)
                          have hu8m : i64ToU8 (Int64.ofInt m) = UInt8.ofNat m := i64ToU8_ofNat_small (by omega)
                          have hu8n : i64ToU8 (Int64.ofInt n) = UInt8.ofNat n := i64ToU8_ofNat_small (by omega)
                          by_cases h4 : j3 + 1 < pat.size
                          · have hlt4 : Int64.ofInt ((j3 + 1 : Nat) : Int) < Int64.ofInt pat.size := by
                              rw [int64_lt_iff_toInt, hj4_toInt, hsz_toInt]; omega
                            have hget4 : sliceGet pat (Int64.ofInt ((j3 + 1 : Nat) : Int)) = .ok (pat[j3 + 1]'h4) :=
                              sliceGet_ok pat (j3 + 1) h4 (by omega)
                            simp only [h4, dite_true, hlt4, ite_true, hget4, decide_false, Bool.false_eq_true, ite_false,
                              res_bind_ok, res_bind_ub, res_pure_eq, derefMut_some, hu8m, hu8n]
                            cases (pat[j3 + 1]'h4 == (63 : U8)) <;> simp only [Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
                          · have hnot4 : ¬ (Int64.ofInt ((j3 + 1 : Nat) : Int) < Int64.ofInt pat.size) := by
                              rw [int64_lt_iff_toInt, hj4_toInt, hsz_toInt]; omega
                            simp only [h4, dite_false, hnot4, decide_false, Bool.false_eq_true, ite_false, derefMut_some, hu8m, hu8n, res_bind_ok, res_bind_ub, res_pure_eq]
                        · have hne3 : (pat[j3]'h3 != (125 : U8)) = true := by simp [bne, hrbrace3]
                          simp only [hne3, Bool.or_true, decide_false, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_bind_ub, res_pure_eq]
                    · have hge3 : Int64.ofInt (j3 : Int) ≥ Int64.ofInt pat.size := by
                        rw [ge_iff_le, int64_le_iff_toInt, hj3_toInt, hsz_toInt]; omega
                      have hge3d : decide (Int64.ofInt (j3 : Int) ≥ Int64.ofInt pat.size) = true :=
                        decide_eq_true hge3
                      simp only [h3, dite_false, hndig0_iff, hn0_iff, hnltm_iff]
                      by_cases hbad1 : (nDig == 0 || n == 0 || decide (n < m)) = true
                      · simp only [hbad1, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_bind_ub, res_pure_eq]
                      · simp only [hbad1, decide_false, decide_true, Bool.false_eq_true, ite_false, hge3, hge3d, ite_true, res_bind_ok, res_bind_ub, res_pure_eq]
              · have hge2 : Int64.ofInt ((j1 + 1 : Nat) : Int) ≥ Int64.ofInt pat.size := by
                  rw [ge_iff_le, int64_le_iff_toInt, hj2_toInt, hsz_toInt]; omega
                simp only [h2, dite_false, hge2, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_bind_ub, res_pure_eq]
            · have hne_comma : (pat[j1]'h1 != (44 : U8)) = true := by simp [bne, hcomma]
              simp only [hne_comma, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_bind_ub, res_pure_eq]
        · have hge1 : Int64.ofInt (j1 : Int) ≥ Int64.ofInt pat.size := by
            rw [ge_iff_le, int64_le_iff_toInt, hj1_toInt, hsz_toInt]; omega
          simp only [h1, dite_false, hge1, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_bind_ub, res_pure_eq]
    · have hne_lbrace : (pat[idx.toInt.toNat]'h0 != (123 : U8)) = true := by
        cases heq : (pat[idx.toInt.toNat]'h0 == (123 : U8))
        · simp only [bne, heq, Bool.not_false]
        · exact absurd heq hlbrace
      have hne_lbrace' : (pat[j0]'h0 != (123 : U8)) = true := hne_lbrace
      simp only [hne_lbrace, hne_lbrace', ite_true, res_bind_ok, res_bind_ub, res_pure_eq]

/-- Theorem 17: Universal cursor monotonicity, bounds safety, non-laziness, and `u8` range invariants of `parse_brace_quant`. -/
theorem parse_brace_quant_cursor_and_bounds_invariants
    (pat : OdinString) (idx : I64) (minR maxR : U8) (ok : Bool) (idxOut : Option I64)
    (hidx0 : 0 ≤ idx.toInt) (hidx_le : idx.toInt ≤ pat.size)
    (hs : (pat.size : Int) ≤ i64MaxInt - 1)
    (hres : parseBraceQuantSpec pat idx = ((minR, maxR, ok), idxOut)) :
    (ok = false → minR = 0 ∧ maxR = 0 ∧ idxOut = some idx) ∧
    (ok = true → ∃ j : I64,
      idxOut = some j ∧
      idx.toInt + 3 ≤ j.toInt ∧ j.toInt ≤ pat.size ∧
      minR.toNat ≤ 254 ∧ 1 ≤ maxR.toNat ∧ minR.toNat ≤ maxR.toNat ∧
      (∀ hj : j.toInt.toNat < pat.size, pat[j.toInt.toNat]'hj ≠ (63 : U8))) := by
  unfold parseBraceQuantSpec at hres
  have hnotneg : ¬ (idx.toInt < 0) := by omega
  simp only [hnotneg, ite_false] at hres
  by_cases h0 : idx.toInt.toNat < pat.size
  · simp only [h0, dite_true] at hres
    by_cases hne0 : (pat[idx.toInt.toNat]'h0 != (123 : U8)) = true
    · simp only [hne0, ite_true] at hres
      cases hres; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
    · simp only [hne0, ite_false] at hres
      have hb1 := parseDigitsAux_bounds pat (idx.toInt.toNat + 1) 0 0 (by omega) (by decide)
      cases hpd1 : parseDigitsAux pat (idx.toInt.toNat + 1) 0 0 with
      | none =>
        rw [hpd1] at hres; cases hres
        exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
      | some t1 =>
        rcases t1 with ⟨j1, m, mDig⟩
        rw [hpd1] at hres hb1
        rcases hb1 with ⟨hj1_ge, hj1_le, hm_le, _, hmdig_eq⟩
        dsimp only at hres
        by_cases h1 : j1 < pat.size
        · simp only [h1, dite_true] at hres
          by_cases hrb1 : (pat[j1]'h1 == (125 : U8)) = true
          · simp only [hrb1, ite_true] at hres
            by_cases hbad : (mDig == 0 || m == 0) = true
            · simp only [hbad, ite_true] at hres
              cases hres; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
            · simp only [hbad, ite_false] at hres
              have hgood : mDig ≠ 0 ∧ m ≠ 0 := by
                simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad; exact hbad
              by_cases h2 : j1 + 1 < pat.size
              · simp only [h2, dite_true] at hres
                by_cases hq : (pat[j1 + 1]'h2 == (63 : U8)) = true
                · simp only [hq, ite_true] at hres
                  cases hres; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
                · simp only [hq, ite_false] at hres
                  cases hres
                  refine ⟨fun h => by contradiction, fun _ => ⟨Int64.ofInt (j1 + 1 : Nat), rfl, ?_⟩⟩
                  have hj2_toInt : (Int64.ofInt ((j1 + 1 : Nat) : Int)).toInt = j1 + 1 :=
                    int64_toInt_ofInt_nonneg (by omega)
                  have hm_u8 : (UInt8.ofNat m).toNat = m := by
                    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
                  intro hj
                  have hne : pat[j1 + 1]'h2 ≠ (63 : U8) := fun heq => hq (beq_iff_eq.mpr heq)
                  have heqi : (Int64.ofInt ((j1 + 1 : Nat) : Int)).toInt.toNat = j1 + 1 := by omega
                  rw [array_get_congr pat hj h2 heqi]; exact hne
              · simp only [h2, dite_false] at hres
                cases hres
                refine ⟨fun h => by contradiction, fun _ => ⟨Int64.ofInt (j1 + 1 : Nat), rfl, ?_⟩⟩
                have hj2_toInt : (Int64.ofInt ((j1 + 1 : Nat) : Int)).toInt = j1 + 1 :=
                  int64_toInt_ofInt_nonneg (by omega)
                have hm_u8 : (UInt8.ofNat m).toNat = m := by
                  rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
                intro hj; omega
          · simp only [hrb1, ite_false] at hres
            by_cases hnc : (pat[j1]'h1 != (44 : U8)) = true
            · simp only [hnc, ite_true] at hres
              cases hres; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
            · simp only [hnc, ite_false] at hres
              by_cases h2 : j1 + 1 < pat.size
              · simp only [h2, dite_true] at hres
                by_cases hrb2 : (pat[j1 + 1]'h2 == (125 : U8)) = true
                · simp only [hrb2, ite_true] at hres
                  by_cases hmd0 : (mDig == 0) = true
                  · simp only [hmd0, ite_true] at hres
                    cases hres; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
                  · simp only [hmd0, ite_false] at hres
                    have hmdig_pos : mDig ≠ 0 := fun hz => hmd0 (beq_iff_eq.mpr hz)
                    by_cases h3 : j1 + 2 < pat.size
                    · simp only [h3, dite_true] at hres
                      by_cases hq : (pat[j1 + 2]'h3 == (63 : U8)) = true
                      · simp only [hq, ite_true] at hres
                        cases hres; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
                      · simp only [hq, ite_false] at hres
                        cases hres
                        refine ⟨fun h => by contradiction, fun _ => ⟨Int64.ofInt (j1 + 2 : Nat), rfl, ?_⟩⟩
                        have hj3_toInt : (Int64.ofInt ((j1 + 2 : Nat) : Int)).toInt = j1 + 2 :=
                          int64_toInt_ofInt_nonneg (by omega)
                        have hm_u8 : (UInt8.ofNat m).toNat = m := by
                          rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                        have h255 : (255 : U8).toNat = 255 := rfl
                        refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
                        intro hj
                        have hne : pat[j1 + 2]'h3 ≠ (63 : U8) := fun heq => hq (beq_iff_eq.mpr heq)
                        have heqi : (Int64.ofInt ((j1 + 2 : Nat) : Int)).toInt.toNat = j1 + 2 := by omega
                        rw [array_get_congr pat hj h3 heqi]; exact hne
                    · simp only [h3, dite_false] at hres
                      cases hres
                      refine ⟨fun h => by contradiction, fun _ => ⟨Int64.ofInt (j1 + 2 : Nat), rfl, ?_⟩⟩
                      have hj3_toInt : (Int64.ofInt ((j1 + 2 : Nat) : Int)).toInt = j1 + 2 :=
                        int64_toInt_ofInt_nonneg (by omega)
                      have hm_u8 : (UInt8.ofNat m).toNat = m := by
                        rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                      have h255 : (255 : U8).toNat = 255 := rfl
                      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
                      intro hj; omega
                · simp only [hrb2, ite_false] at hres
                  have hb2 := parseDigitsAux_bounds pat (j1 + 1) 0 0 (by omega) (by decide)
                  cases hpd2 : parseDigitsAux pat (j1 + 1) 0 0 with
                  | none =>
                    rw [hpd2] at hres; cases hres
                    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
                  | some t2 =>
                    rcases t2 with ⟨j3, n, nDig⟩
                    rw [hpd2] at hres hb2
                    rcases hb2 with ⟨hj3_ge, hj3_le, hn_le, _, hndig_eq⟩
                    dsimp only at hres
                    by_cases h3 : j3 < pat.size
                    · simp only [h3, dite_true] at hres
                      by_cases hbad2 : (nDig == 0 || n == 0 || decide (n < m) || pat[j3]'h3 != (125 : U8)) = true
                      · simp only [hbad2, ite_true] at hres
                        cases hres; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
                      · simp only [hbad2, ite_false] at hres
                        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad2
                        by_cases h4 : j3 + 1 < pat.size
                        · simp only [h4, dite_true] at hres
                          by_cases hq : (pat[j3 + 1]'h4 == (63 : U8)) = true
                          · simp only [hq, ite_true] at hres
                            cases hres; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
                          · simp only [hq, ite_false] at hres
                            cases hres
                            refine ⟨fun h => by contradiction, fun _ => ⟨Int64.ofInt (j3 + 1 : Nat), rfl, ?_⟩⟩
                            have hj4_toInt : (Int64.ofInt ((j3 + 1 : Nat) : Int)).toInt = j3 + 1 :=
                              int64_toInt_ofInt_nonneg (by omega)
                            have hm_u8 : (UInt8.ofNat m).toNat = m := by
                              rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                            have hn_u8 : (UInt8.ofNat n).toNat = n := by
                              rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                            refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
                            intro hj
                            have hne : pat[j3 + 1]'h4 ≠ (63 : U8) := fun heq => hq (beq_iff_eq.mpr heq)
                            have heqi : (Int64.ofInt ((j3 + 1 : Nat) : Int)).toInt.toNat = j3 + 1 := by omega
                            rw [array_get_congr pat hj h4 heqi]; exact hne
                        · simp only [h4, dite_false] at hres
                          cases hres
                          refine ⟨fun h => by contradiction, fun _ => ⟨Int64.ofInt (j3 + 1 : Nat), rfl, ?_⟩⟩
                          have hj4_toInt : (Int64.ofInt ((j3 + 1 : Nat) : Int)).toInt = j3 + 1 :=
                            int64_toInt_ofInt_nonneg (by omega)
                          have hm_u8 : (UInt8.ofNat m).toNat = m := by
                            rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                          have hn_u8 : (UInt8.ofNat n).toNat = n := by
                            rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                          refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
                          intro hj; omega
                    · simp only [h3, dite_false] at hres
                      cases hres; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
              · simp only [h2, dite_false] at hres
                cases hres; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
        · simp only [h1, dite_false] at hres
          cases hres; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩
  · simp only [h0, dite_false] at hres
    cases hres; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by contradiction⟩

/-- Theorem 18: Concrete valid brace quantifiers `{3}`, `{0,}`, `{2,}`, `{1,4}`, `{0,3}`, `{254}`, `{0,254}`, and leading zeros `{0003}`. -/
theorem parse_brace_quant_valid_forms :
    parse_brace_quant 16 wBraceExact3 (some 0) = .ok ((3, 3, true), some 3) ∧
    parse_brace_quant 16 wBraceAtLeast0 (some 0) = .ok ((0, 255, true), some 4) ∧
    parse_brace_quant 16 wBraceAtLeast2 (some 0) = .ok ((2, 255, true), some 4) ∧
    parse_brace_quant 16 wBraceRange14 (some 0) = .ok ((1, 4, true), some 5) ∧
    parse_brace_quant 16 wBraceRange03 (some 0) = .ok ((0, 3, true), some 5) ∧
    parse_brace_quant 16 wBraceMax254 (some 0) = .ok ((254, 254, true), some 5) ∧
    parse_brace_quant 16 wBraceRange0254 (some 0) = .ok ((0, 254, true), some 7) ∧
    parse_brace_quant 16 wBraceLeadingZero (some 0) = .ok ((3, 3, true), some 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [parse_brace_quant_exact _ _ _ (by decide) (by decide)]; decide)

/-- Theorem 19: `parse_brace_quant` rejects inverted bounds `{3,2}`, `u8` cap/overflow `{255}`/`{256}`/`{1,256}`, unclosed braces, empty `{}`, and lazy `{m,n}?`. -/
theorem parse_brace_quant_rejects_malformed_and_overflow :
    parse_brace_quant 16 wBraceInv32 (some 0) = .ok ((0, 0, false), some 0) ∧
    parse_brace_quant 16 wBraceInv51 (some 0) = .ok ((0, 0, false), some 0) ∧
    parse_brace_quant 16 wBraceCap255 (some 0) = .ok ((0, 0, false), some 0) ∧
    parse_brace_quant 16 wBraceOverflow256 (some 0) = .ok ((0, 0, false), some 0) ∧
    parse_brace_quant 16 wBraceMaxOverflow (some 0) = .ok ((0, 0, false), some 0) ∧
    parse_brace_quant 16 wBraceMaxOverflow256 (some 0) = .ok ((0, 0, false), some 0) ∧
    parse_brace_quant 16 wBraceUnclosed1 (some 0) = .ok ((0, 0, false), some 0) ∧
    parse_brace_quant 16 wBraceUnclosed2 (some 0) = .ok ((0, 0, false), some 0) ∧
    parse_brace_quant 16 wBraceUnclosed3 (some 0) = .ok ((0, 0, false), some 0) ∧
    parse_brace_quant 16 wBraceEmpty (some 0) = .ok ((0, 0, false), some 0) ∧
    parse_brace_quant 16 wBraceLazyExact (some 0) = .ok ((0, 0, false), some 0) ∧
    parse_brace_quant 16 wBraceLazyOpen (some 0) = .ok ((0, 0, false), some 0) ∧
    parse_brace_quant 16 wBraceLazyRange (some 0) = .ok ((0, 0, false), some 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [parse_brace_quant_exact _ _ _ (by decide) (by decide)]; decide)

/-- Theorem 20: Fix-correctness for patched `parse_brace_quant`:
    (1) Negative `idx^ < 0` OOB UB completely eliminated — universally returns `.ok ((0, 0, false), some idx)` without modifying `idx`;
    (2) Past-end `idx^ ≥ len(pat)` universally returns `.ok ((0, 0, false), some idx)`;
    (3) Nil `idx = none` traps nil pointer dereference UB;
    (4) Preserves exact `core:text/regex` NFA parity on `{0}`, `{0,0}` (rejected) and `{,3}` (accepted as `{0,3}`). -/
theorem parse_brace_quant_bugfixes :
    (∀ fuel pat (idx : I64), idx.toInt < 0 → (pat.size : Int) ≤ i64MaxInt - 1 → pat.size + 1 ≤ fuel →
      parse_brace_quant fuel pat (some idx) = .ok ((0, 0, false), some idx)) ∧
    (∀ fuel pat (idx : I64), (pat.size : Int) ≤ idx.toInt → (pat.size : Int) ≤ i64MaxInt - 1 → pat.size + 1 ≤ fuel →
      parse_brace_quant fuel pat (some idx) = .ok ((0, 0, false), some idx)) ∧
    (∀ fuel pat, parse_brace_quant fuel pat none = .ub "nil pointer dereference") ∧
    (parse_brace_quant 16 wBraceZero (some 0) = .ok ((0, 0, false), some 0) ∧
     parse_brace_quant 16 wBraceZeroZero (some 0) = .ok ((0, 0, false), some 0)) ∧
    (parse_brace_quant 16 wBraceNoMin (some 0) = .ok ((0, 3, true), some 4)) ∧
    (parse_brace_quant 16 wBraceExact3 (some (-1 : I64)) = .ok ((0, 0, false), some (-1 : I64))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fuel pat idx hneg hs hfuel
    rw [parse_brace_quant_exact fuel pat idx hs hfuel]
    unfold parseBraceQuantSpec
    simp [hneg]
  · intro fuel pat idx hge hs hfuel
    rw [parse_brace_quant_exact fuel pat idx hs hfuel]
    unfold parseBraceQuantSpec
    have hnn : ¬ (idx.toInt < 0) := by omega
    have hnlt : ¬ (idx.toInt.toNat < pat.size) := by omega
    simp only [hnn, hnlt, ite_false, dite_false]
  · intro fuel pat
    unfold parse_brace_quant
    simp [derefMut]
  · constructor <;>
      (rw [parse_brace_quant_exact _ _ _ (by decide) (by decide)]; decide)
  · rw [parse_brace_quant_exact _ _ _ (by decide) (by decide)]; decide
  · rw [parse_brace_quant_exact _ _ _ (by decide) (by decide)]; decide

/-! ### Section 5: Bracket Class Parser (`parse_bracket_class`, Theorems 21–26) -/

private theorem rangeLoopNatU8_bracket_bs
    {α β ρ : Type} (cur rem : Nat) (a : α) (bs : ByteSet) (b : β)
    (hbound : cur + rem ≤ 256) :
    rangeLoopNatU8 (ρ := ρ) cur rem (a, bs, b)
      (fun (c : U8) (st : α × ByteSet × β) => do
        let (av, bsv, bv) := st
        let u ← bset_set (some bsv) c
        let bsv' ← derefMut u
        return LoopStep.cont (av, bsv', bv)) =
    .ok (.done (a, bsetSetRangeSpec.go cur rem bs, b)) := by
  induction rem generalizing cur bs with
  | zero => simp [rangeLoopNatU8, bsetSetRangeSpec.go]
  | succ k ih =>
    simp only [rangeLoopNatU8, bsetSetRangeSpec.go, res_bind_ok, res_bind_ub, res_pure_eq]
    rw [bset_set_some_eq]
    simp only [derefMut, res_bind_ok, res_bind_ub, res_pure_eq]
    exact ih (cur + 1) (bsetSetSpec bs (UInt8.ofNat cur)) (by omega)

private theorem rangeLoopU8Incl_bracket_esc
    {ρ : Type} (lo hi : U8) (b2 : U8) (bs : ByteSet) (eb : U8) (empty : Bool) (idx : Option I64) (j : I64) (neg ok : Bool) :
    rangeLoopU8Incl (ρ := ρ) lo hi (b2, bs, eb, empty, idx, j, neg, ok)
      (fun (c : U8) (__bst_94 : (U8 × (Vector U64 4) × U8 × OdinBool × (Option I64) × I64 × OdinBool × OdinBool)) => do
        let (__bst_94_b2, __bst_94_bs, __bst_94_eb, __bst_94_empty, __bst_94_idx, __bst_94_j, __bst_94_neg, __bst_94_ok) := __bst_94
        let mut b2 : U8 := __bst_94_b2
        let mut bs : (Vector U64 4) := __bst_94_bs
        let mut eb : U8 := __bst_94_eb
        let mut empty : OdinBool := __bst_94_empty
        let mut idx : (Option I64) := __bst_94_idx
        let mut j : I64 := __bst_94_j
        let mut neg : OdinBool := __bst_94_neg
        let mut ok : OdinBool := __bst_94_ok
        let __mupd_95 := (← bset_set ((some bs)) (c))
        bs := (← derefMut (__mupd_95))
        return LoopStep.cont (b2, bs, eb, empty, idx, j, neg, ok)) =
    .ok (.done (b2, bsetSetRangeSpec bs lo.toNat hi.toNat, eb, empty, idx, j, neg, ok)) := by
  unfold rangeLoopU8Incl bsetSetRangeSpec
  split
  · rename_i hle
    have hhi : hi.toNat < 256 := hi.toNat_lt
    have hgen : ∀ (cur rem : Nat) (bs0 : ByteSet), cur + rem ≤ 256 →
        rangeLoopNatU8 (ρ := ρ) cur rem (b2, bs0, eb, empty, idx, j, neg, ok)
          (fun (c : U8) (st : U8 × ByteSet × U8 × OdinBool × Option I64 × I64 × OdinBool × OdinBool) => do
            let u ← bset_set (some st.2.1) c
            let bs' ← derefMut u
            pure (LoopStep.cont (st.1, bs', st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2))) =
        .ok (.done (b2, bsetSetRangeSpec.go cur rem bs0, eb, empty, idx, j, neg, ok)) := by
      intro cur rem bs0 hb
      induction rem generalizing cur bs0 with
      | zero => simp [rangeLoopNatU8, bsetSetRangeSpec.go]
      | succ k ih =>
        simp only [rangeLoopNatU8, bsetSetRangeSpec.go, res_bind_ok, res_bind_ub, res_pure_eq]
        rw [bset_set_some_eq]
        simp only [derefMut_some, res_bind_ok, res_bind_ub, res_pure_eq]
        exact ih (cur + 1) (bsetSetSpec bs0 (UInt8.ofNat cur)) (by omega)
    exact hgen lo.toNat (hi.toNat - lo.toNat + 1) bs (by omega)
  · rfl

private theorem rangeLoopU8Incl_bracket_plain
    {ρ : Type} (lo hi : U8) (b1 b2 : U8) (bs : ByteSet) (empty : Bool) (idx : Option I64) (j : I64) (neg ok : Bool) :
    rangeLoopU8Incl (ρ := ρ) lo hi (b1, b2, bs, empty, idx, j, neg, ok)
      (fun (c : U8) (__bst_112 : (U8 × U8 × (Vector U64 4) × OdinBool × (Option I64) × I64 × OdinBool × OdinBool)) => do
        let (__bst_112_b1, __bst_112_b2, __bst_112_bs, __bst_112_empty, __bst_112_idx, __bst_112_j, __bst_112_neg, __bst_112_ok) := __bst_112
        let mut b1 : U8 := __bst_112_b1
        let mut b2 : U8 := __bst_112_b2
        let mut bs : (Vector U64 4) := __bst_112_bs
        let mut empty : OdinBool := __bst_112_empty
        let mut idx : (Option I64) := __bst_112_idx
        let mut j : I64 := __bst_112_j
        let mut neg : OdinBool := __bst_112_neg
        let mut ok : OdinBool := __bst_112_ok
        let __mupd_113 := (← bset_set ((some bs)) (c))
        bs := (← derefMut (__mupd_113))
        return LoopStep.cont (b1, b2, bs, empty, idx, j, neg, ok)) =
    .ok (.done (b1, b2, bsetSetRangeSpec bs lo.toNat hi.toNat, empty, idx, j, neg, ok)) := by
  unfold rangeLoopU8Incl bsetSetRangeSpec
  split
  · rename_i hle
    have hhi : hi.toNat < 256 := hi.toNat_lt
    have hgen : ∀ (cur rem : Nat) (bs0 : ByteSet), cur + rem ≤ 256 →
        rangeLoopNatU8 (ρ := ρ) cur rem (b1, b2, bs0, empty, idx, j, neg, ok)
          (fun (c : U8) (st : U8 × U8 × ByteSet × OdinBool × Option I64 × I64 × OdinBool × OdinBool) => do
            let u ← bset_set (some st.2.2.1) c
            let bs' ← derefMut u
            pure (LoopStep.cont (st.1, st.2.1, bs', st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2))) =
        .ok (.done (b1, b2, bsetSetRangeSpec.go cur rem bs0, empty, idx, j, neg, ok)) := by
      intro cur rem bs0 hb
      induction rem generalizing cur bs0 with
      | zero => simp [rangeLoopNatU8, bsetSetRangeSpec.go]
      | succ k ih =>
        simp only [rangeLoopNatU8, bsetSetRangeSpec.go, res_bind_ok, res_bind_ub, res_pure_eq]
        rw [bset_set_some_eq]
        simp only [derefMut_some, res_bind_ok, res_bind_ub, res_pure_eq]
        exact ih (cur + 1) (bsetSetSpec bs0 (UInt8.ofNat cur)) (by omega)
    exact hgen lo.toNat (hi.toNat - lo.toNat + 1) bs (by omega)
  · rfl

private theorem parseBracketStep_advances (pat : OdinString) (idx : I64) (neg : Bool)
    (j : Nat) (empty : Bool) (bs : ByteSet) (j' : Nat) (bs' : ByteSet)
    (h : parseBracketStep pat idx neg j empty bs = .inr (j', bs')) :
    j < j' ∧ j' ≤ pat.size := by
  unfold parseBracketStep at h
  by_cases hlt : j < pat.size
  · simp only [hlt, dite_true] at h
    by_cases hcl : (pat[j]'hlt == (93 : U8) && !empty) = true
    · simp only [hcl, ite_true] at h; cases h
    · simp only [hcl, ite_false] at h
      by_cases hbs : (pat[j]'hlt == (92 : U8)) = true
      · simp only [hbs, ite_true] at h
        by_cases h1 : j + 1 < pat.size
        · simp only [h1, dite_true] at h
          by_cases hsh : isShorthandEsc (pat[j + 1]'h1) = true
          · simp only [hsh, ite_true] at h; cases h; omega
          · simp only [hsh, ite_false] at h
            by_cases hesc : (!isEscapedLitSpec (pat[j + 1]'h1)) = true
            · simp only [hesc, ite_true] at h; cases h
            · simp only [hesc, ite_false] at h
              by_cases h2 : j + 2 + 1 < pat.size
              · simp only [h2, dite_true] at h
                by_cases hrng : (pat[j + 2]'(by omega) == (45 : U8) && pat[j + 2 + 1]'h2 != (93 : U8)) = true
                · simp only [hrng, ite_true] at h
                  by_cases hb2bs : (pat[j + 2 + 1]'h2 == (92 : U8)) = true
                  · simp only [hb2bs, ite_true] at h
                    by_cases h3 : j + 2 + 1 + 1 < pat.size
                    · simp only [h3, dite_true] at h
                      by_cases hesc2 : (!isEscapedLitSpec (pat[j + 2 + 1 + 1]'h3)) = true
                      · simp only [hesc2, ite_true] at h; cases h
                      · simp only [hesc2, ite_false] at h
                        by_cases hgt : pat[j + 1]'h1 > pat[j + 2 + 1 + 1]'h3
                        · simp only [hgt, ite_true] at h; cases h
                        · simp only [hgt, ite_false] at h; cases h; omega
                    · simp only [h3, dite_false] at h; cases h
                  · simp only [hb2bs, Bool.false_eq_true, ite_false] at h
                    by_cases hgt : pat[j + 1]'h1 > pat[j + 2 + 1]'h2
                    · simp only [hgt, ite_true] at h; cases h
                    · simp only [hgt, ite_false] at h; cases h; omega
                · simp only [hrng, ite_false] at h; cases h; omega
              · simp only [h2, dite_false] at h; cases h; omega
        · simp only [h1, dite_false] at h; cases h
      · simp only [hbs, ite_false] at h
        by_cases h2 : j + 1 + 1 < pat.size
        · simp only [h2, dite_true] at h
          by_cases hrng : (pat[j + 1]'(by omega) == (45 : U8) && pat[j + 1 + 1]'h2 != (93 : U8)) = true
          · simp only [hrng, ite_true] at h
            by_cases hb2bs : (pat[j + 1 + 1]'h2 == (92 : U8)) = true
            · simp only [hb2bs, ite_true] at h
              by_cases h3 : j + 1 + 1 + 1 < pat.size
              · simp only [h3, dite_true] at h
                by_cases hesc2 : (!isEscapedLitSpec (pat[j + 1 + 1 + 1]'h3)) = true
                · simp only [hesc2, ite_true] at h; cases h
                · simp only [hesc2, ite_false] at h
                  by_cases hgt : pat[j]'hlt > pat[j + 1 + 1 + 1]'h3
                  · simp only [hgt, ite_true] at h; cases h
                  · simp only [hgt, ite_false] at h; cases h; omega
              · simp only [h3, dite_false] at h; cases h
            · simp only [hb2bs, Bool.false_eq_true, ite_false] at h
              by_cases hgt : pat[j]'hlt > pat[j + 1 + 1]'h2
              · simp only [hgt, ite_true] at h; cases h
              · simp only [hgt, ite_false] at h; cases h; omega
          · simp only [hrng, ite_false] at h; cases h; omega
        · simp only [h2, dite_false] at h; cases h; omega
  · simp only [hlt, dite_false] at h; cases h

private theorem parseBracketLoopGo_eq_of_ge (pat : OdinString) (idx : I64) (neg : Bool)
    (r1 r2 : Nat) :
    ∀ (j : Nat) (empty : Bool) (bs : ByteSet),
      pat.size - j ≤ r1 → pat.size - j ≤ r2 →
      parseBracketLoopGo pat idx neg j empty bs r1 =
        parseBracketLoopGo pat idx neg j empty bs r2 := by
  induction r1 generalizing r2 with
  | zero =>
    intro j empty bs h1 h2
    have hnlt : ¬ (j < pat.size) := by omega
    have hst : parseBracketStep pat idx neg j empty bs = .inl ((bs, false), some idx) := by
      unfold parseBracketStep; simp only [hnlt, dite_false]
    cases r2 with
    | zero => rfl
    | succ r2' => rw [parseBracketLoopGo.eq_1, parseBracketLoopGo.eq_2, hst]
  | succ r1' ih =>
    intro j empty bs h1 h2
    cases r2 with
    | zero =>
      have hnlt : ¬ (j < pat.size) := by omega
      have hst : parseBracketStep pat idx neg j empty bs = .inl ((bs, false), some idx) := by
        unfold parseBracketStep; simp only [hnlt, dite_false]
      rw [parseBracketLoopGo.eq_1, parseBracketLoopGo.eq_2, hst]
    | succ r2' =>
      rw [parseBracketLoopGo.eq_2, parseBracketLoopGo.eq_2]
      cases hst : parseBracketStep pat idx neg j empty bs with
      | inl res => rfl
      | inr nxt =>
        have hadv := parseBracketStep_advances pat idx neg j empty bs nxt.1 nxt.2 hst
        exact ih r2' nxt.1 false nxt.2 (by omega) (by omega)

private theorem parseBracketLoopSpec_unfold (pat : OdinString) (idx : I64) (neg : Bool)
    (j : Nat) (empty : Bool) (bs : ByteSet) :
    parseBracketLoopSpec pat idx neg j empty bs =
      match parseBracketStep pat idx neg j empty bs with
      | .inl res => res
      | .inr (j', bs') => parseBracketLoopSpec pat idx neg j' false bs' := by
  unfold parseBracketLoopSpec
  by_cases hlt : j < pat.size
  · have hrem : pat.size - j = (pat.size - j - 1) + 1 := by omega
    conv => lhs; rw [hrem, parseBracketLoopGo.eq_2]
    cases hst : parseBracketStep pat idx neg j empty bs with
    | inl res => rfl
    | inr nxt =>
      have hadv := parseBracketStep_advances pat idx neg j empty bs nxt.1 nxt.2 hst
      exact parseBracketLoopGo_eq_of_ge pat idx neg _ _ nxt.1 false nxt.2 (by omega) (Nat.le_refl _)
  · have hrem : pat.size - j = 0 := by omega
    have hst : parseBracketStep pat idx neg j empty bs = .inl ((bs, false), some idx) := by
      unfold parseBracketStep; simp only [hlt, dite_false]
    rw [hrem, parseBracketLoopGo.eq_1, hst]

private theorem parse_bracket_step_body_exact
    (pat : OdinString) (idx : I64) (neg : Bool)
    (hs : (pat.size : Int) ≤ i64MaxInt - 2)
    (j : Nat) (empty : Bool) (bs : ByteSet) (hjlt : j < pat.size) :
    (fun (__bst_74 : ((Vector U64 4) × OdinBool × (Option I64) × I64 × OdinBool × OdinBool)) => do
      let (__bst_74_bs, __bst_74_empty, __bst_74_idx, __bst_74_j, __bst_74_neg, __bst_74_ok) := __bst_74
      let mut bs : (Vector U64 4) := __bst_74_bs
      let mut empty : OdinBool := __bst_74_empty
      let mut idx : (Option I64) := __bst_74_idx
      let mut j : I64 := __bst_74_j
      let mut neg : OdinBool := __bst_74_neg
      let mut ok : OdinBool := __bst_74_ok
      if (((← sliceGet (pat) (j)) == (93 : U8)) && (!(empty))) then do
        if neg then do
          let __mupd_75 := (← bset_invert ((some bs)))
          bs := (← derefMut (__mupd_75))
        let __asgn_76 : I64 := (j + (1 : I64))
        let __deref_77 : I64 := (← derefMut (idx))
        idx := (some (__asgn_76))
        return LoopStep.ret (((bs, true), idx))
      let __asgn_78 : OdinBool := false
      empty := __asgn_78
      if ((← sliceGet (pat) (j)) == (92 : U8)) then do
        if ((j + (1 : I64)) >= (← sliceLen (pat))) then do
          return LoopStep.ret (((bs, ok), idx))
        let __init_79 : U8 := (← sliceGet (pat) ((j + (1 : I64))))
        let mut eb : U8 := __init_79
        let __mcall_80 := (← bset_add_shorthand ((some bs)) (eb))
        bs := (← derefMut (__mcall_80.2))
        if __mcall_80.1 then do
          let __asgn_81 : I64 := (2 : I64)
          let __upd_82 : I64 := (j + __asgn_81)
          j := __upd_82
          return LoopStep.cont (bs, empty, idx, j, neg, ok)
        if (!((← fast_is_escaped_lit (eb)))) then do
          return LoopStep.ret (((bs, ok), idx))
        let __asgn_83 : I64 := (2 : I64)
        let __upd_84 : I64 := (j + __asgn_83)
        j := __upd_84
        if (← (if (← (if ((j + (1 : I64)) < (← sliceLen (pat))) then (do pure (((← sliceGet (pat) (j)) == (45 : U8)))) else pure false)) then (do pure (((← sliceGet (pat) ((j + (1 : I64)))) != (93 : U8)))) else pure false)) then do
          let __asgn_85 : I64 := (1 : I64)
          let __upd_86 : I64 := (j + __asgn_85)
          j := __upd_86
          let __init_87 : U8 := (← sliceGet (pat) (j))
          let mut b2 : U8 := __init_87
          if (b2 == (92 : U8)) then do
            if ((j + (1 : I64)) >= (← sliceLen (pat))) then do
              return LoopStep.ret (((bs, ok), idx))
            let __asgn_88 : U8 := (← sliceGet (pat) ((j + (1 : I64))))
            b2 := __asgn_88
            if (!((← fast_is_escaped_lit (b2)))) then do
              return LoopStep.ret (((bs, ok), idx))
            let __asgn_89 : I64 := (2 : I64)
            let __upd_90 : I64 := (j + __asgn_89)
            j := __upd_90
          else do
            let __asgn_91 : I64 := (1 : I64)
            let __upd_92 : I64 := (j + __asgn_91)
            j := __upd_92
          if (eb > b2) then do
            return LoopStep.ret (((bs, ok), idx))
          match ← rangeLoopU8Incl (eb) (b2) (b2, bs, eb, empty, idx, j, neg, ok)
            (fun (c : U8) (__bst_94 : (U8 × (Vector U64 4) × U8 × OdinBool × (Option I64) × I64 × OdinBool × OdinBool)) => do
              let (__bst_94_b2, __bst_94_bs, __bst_94_eb, __bst_94_empty, __bst_94_idx, __bst_94_j, __bst_94_neg, __bst_94_ok) := __bst_94
              let mut b2 : U8 := __bst_94_b2
              let mut bs : (Vector U64 4) := __bst_94_bs
              let mut eb : U8 := __bst_94_eb
              let mut empty : OdinBool := __bst_94_empty
              let mut idx : (Option I64) := __bst_94_idx
              let mut j : I64 := __bst_94_j
              let mut neg : OdinBool := __bst_94_neg
              let mut ok : OdinBool := __bst_94_ok
              let __mupd_95 := (← bset_set ((some bs)) (c))
              bs := (← derefMut (__mupd_95))
              return LoopStep.cont (b2, bs, eb, empty, idx, j, neg, ok)) with
          | .ret __lret_96 => return LoopStep.ret __lret_96
          | .done __ldone_97 => do
            let (__ldone_97_b2, __ldone_97_bs, __ldone_97_eb, __ldone_97_empty, __ldone_97_idx, __ldone_97_j, __ldone_97_neg, __ldone_97_ok) := __ldone_97
            b2 := __ldone_97_b2
            bs := __ldone_97_bs
            eb := __ldone_97_eb
            empty := __ldone_97_empty
            idx := __ldone_97_idx
            j := __ldone_97_j
            neg := __ldone_97_neg
            ok := __ldone_97_ok
          return LoopStep.cont (bs, empty, idx, j, neg, ok)
        let __mupd_98 := (← bset_set ((some bs)) (eb))
        bs := (← derefMut (__mupd_98))
        return LoopStep.cont (bs, empty, idx, j, neg, ok)
      let __init_99 : U8 := (← sliceGet (pat) (j))
      let mut b1 : U8 := __init_99
      let __asgn_100 : I64 := (1 : I64)
      let __upd_101 : I64 := (j + __asgn_100)
      j := __upd_101
      if (← (if (← (if ((j + (1 : I64)) < (← sliceLen (pat))) then (do pure (((← sliceGet (pat) (j)) == (45 : U8)))) else pure false)) then (do pure (((← sliceGet (pat) ((j + (1 : I64)))) != (93 : U8)))) else pure false)) then do
        let __asgn_102 : I64 := (1 : I64)
        let __upd_103 : I64 := (j + __asgn_102)
        j := __upd_103
        let __init_104 : U8 := (← sliceGet (pat) (j))
        let mut __b2_105 : U8 := __init_104
        if (__b2_105 == (92 : U8)) then do
          if ((j + (1 : I64)) >= (← sliceLen (pat))) then do
            return LoopStep.ret (((bs, ok), idx))
          let __asgn_106 : U8 := (← sliceGet (pat) ((j + (1 : I64))))
          __b2_105 := __asgn_106
          if (!((← fast_is_escaped_lit (__b2_105)))) then do
            return LoopStep.ret (((bs, ok), idx))
          let __asgn_107 : I64 := (2 : I64)
          let __upd_108 : I64 := (j + __asgn_107)
          j := __upd_108
        else do
          let __asgn_109 : I64 := (1 : I64)
          let __upd_110 : I64 := (j + __asgn_109)
          j := __upd_110
        if (b1 > __b2_105) then do
          return LoopStep.ret (((bs, ok), idx))
        match ← rangeLoopU8Incl (b1) (__b2_105) (b1, __b2_105, bs, empty, idx, j, neg, ok)
          (fun (c : U8) (__bst_112 : (U8 × U8 × (Vector U64 4) × OdinBool × (Option I64) × I64 × OdinBool × OdinBool)) => do
            let (__bst_112_b1, __bst_112_b2, __bst_112_bs, __bst_112_empty, __bst_112_idx, __bst_112_j, __bst_112_neg, __bst_112_ok) := __bst_112
            let mut b1 : U8 := __bst_112_b1
            let mut b2 : U8 := __bst_112_b2
            let mut bs : (Vector U64 4) := __bst_112_bs
            let mut empty : OdinBool := __bst_112_empty
            let mut idx : (Option I64) := __bst_112_idx
            let mut j : I64 := __bst_112_j
            let mut neg : OdinBool := __bst_112_neg
            let mut ok : OdinBool := __bst_112_ok
            let __mupd_113 := (← bset_set ((some bs)) (c))
            bs := (← derefMut (__mupd_113))
            return LoopStep.cont (b1, b2, bs, empty, idx, j, neg, ok)) with
        | .ret __lret_114 => return LoopStep.ret __lret_114
        | .done __ldone_115 => do
          let (__ldone_115_b1, __ldone_115_b2, __ldone_115_bs, __ldone_115_empty, __ldone_115_idx, __ldone_115_j, __ldone_115_neg, __ldone_115_ok) := __ldone_115
          b1 := __ldone_115_b1
          __b2_105 := __ldone_115_b2
          bs := __ldone_115_bs
          empty := __ldone_115_empty
          idx := __ldone_115_idx
          j := __ldone_115_j
          neg := __ldone_115_neg
          ok := __ldone_115_ok
        return LoopStep.cont (bs, empty, idx, j, neg, ok)
      let __mupd_116 := (← bset_set ((some bs)) (b1))
      bs := (← derefMut (__mupd_116))
      return LoopStep.cont (bs, empty, idx, j, neg, ok))
      (bs, empty, some idx, Int64.ofInt j, neg, false) =
    match parseBracketStep pat idx neg j empty bs with
    | .inl res => .ok (.ret res)
    | .inr (j', bs') => .ok (.cont (bs', false, some idx, Int64.ofInt j', neg, false)) := by
  have hlen : sliceLen pat = .ok (Int64.ofInt pat.size) := sliceLen_ok pat (by omega)
  have hsz_toInt : (Int64.ofInt (pat.size : Int)).toInt = pat.size := int64_toInt_ofInt_nonneg (by omega)
  have hget : sliceGet pat (Int64.ofInt j) = .ok (pat[j]'hjlt) := sliceGet_ok pat j hjlt (by omega)
  unfold parseBracketStep
  simp only [hjlt, dite_true, hget, res_bind_ok, res_bind_ub, res_pure_eq]
  by_cases hclose : (pat[j]'hjlt == (93 : U8) && !empty) = true
  · simp only [hclose, ite_true]
    have hj1 : Int64.ofInt (j : Int) + (1 : I64) = Int64.ofInt ((j : Int) + 1) := by
      have h := int64_ofInt_add_one (a := j) (by omega)
      rwa [Int.natCast_add] at h
    cases neg
    · simp only [Bool.false_eq_true, ite_false, derefMut_some, hj1, res_bind_ok, res_bind_ub, res_pure_eq]
    · simp only [ite_true, bset_invert_some_eq, derefMut_some, hj1, res_bind_ok, res_bind_ub, res_pure_eq]
  · simp only [hclose, Bool.false_eq_true, ite_false]
    by_cases hbslash : (pat[j]'hjlt == (92 : U8)) = true
    · simp only [hbslash, ite_true]
      have hj1 : Int64.ofInt (j : Int) + (1 : I64) = Int64.ofInt ((j + 1 : Nat) : Int) :=
        int64_ofInt_add_one (by omega)
      have hj1_toInt : (Int64.ofInt ((j + 1 : Nat) : Int)).toInt = j + 1 :=
        int64_toInt_ofInt_nonneg (by omega)
      rw [hj1, hlen]
      simp only [res_bind_ok, res_bind_ub, res_pure_eq]
      by_cases h1 : j + 1 < pat.size
      · have hnotge1 : ¬ (Int64.ofInt ((j + 1 : Nat) : Int) ≥ Int64.ofInt pat.size) := by
          rw [ge_iff_le, int64_le_iff_toInt, hj1_toInt, hsz_toInt]; omega
        have hget1 : sliceGet pat (Int64.ofInt ((j + 1 : Nat) : Int)) = .ok (pat[j + 1]'h1) :=
          sliceGet_ok pat (j + 1) h1 (by omega)
        simp only [h1, dite_true, hnotge1, ite_false, hget1, bset_add_shorthand_some_eq,
          derefMut_some, res_bind_ok, res_bind_ub, res_pure_eq]
        by_cases hsh : isShorthandEsc (pat[j + 1]'h1) = true
        · simp only [hsh, ite_true]
          have hj2 : Int64.ofInt (j : Int) + (2 : I64) = Int64.ofInt ((j + 2 : Nat) : Int) :=
            int64_ofInt_add_two (by omega)
          rw [hj2]
        · simp only [hsh, ite_false, fast_is_escaped_lit_and_meta_exact.1,
            res_bind_ok, res_bind_ub, res_pure_eq]
          have hbs_eq : bsetAddShorthandSpec bs (pat[j + 1]'h1) = bs := by
            unfold bsetAddShorthandSpec; simp only [hsh, Bool.false_eq_true, ite_false]
          rw [hbs_eq]
          by_cases hesc : isEscapedLitSpec (pat[j + 1]'h1) = true
          · simp only [hesc, Bool.not_true, Bool.false_eq_true, ite_false]
            have hj2 : Int64.ofInt (j : Int) + (2 : I64) = Int64.ofInt ((j + 2 : Nat) : Int) :=
              int64_ofInt_add_two (by omega)
            have hj3 : Int64.ofInt ((j + 2 : Nat) : Int) + (1 : I64) = Int64.ofInt ((j + 3 : Nat) : Int) :=
              int64_ofInt_add_one (by omega)
            rw [hj2]
            by_cases h2 : j + 2 + 1 < pat.size
            · have hj3_toInt : (Int64.ofInt ((j + 3 : Nat) : Int)).toInt = j + 3 :=
                int64_toInt_ofInt_nonneg (by omega)
              have hlt3 : Int64.ofInt ((j + 3 : Nat) : Int) < Int64.ofInt pat.size := by
                rw [int64_lt_iff_toInt, hj3_toInt, hsz_toInt]; omega
              have hget2 : sliceGet pat (Int64.ofInt ((j + 2 : Nat) : Int)) = .ok (pat[j + 2]'(by omega)) :=
                sliceGet_ok pat (j + 2) (by omega) (by omega)
              have hget3 : sliceGet pat (Int64.ofInt ((j + 3 : Nat) : Int)) = .ok (pat[j + 3]'h2) :=
                sliceGet_ok pat (j + 3) h2 (by omega)
              simp only [h2, dite_true, hj3, hlt3, ite_true, hget2, hget3,
                res_bind_ok, res_bind_ub, res_pure_eq]
              by_cases hrng : (pat[j + 2]'(by omega) == (45 : U8)) = true ∧
                  (pat[j + 3]'h2 != (93 : U8)) = true
              · simp only [hrng.1, hrng.2, Bool.and_self, ite_true]
                by_cases hb2bs : (pat[j + 3]'h2 == (92 : U8)) = true
                · simp only [hb2bs, ite_true]
                  have hj4 : Int64.ofInt ((j + 3 : Nat) : Int) + (1 : I64) = Int64.ofInt ((j + 4 : Nat) : Int) :=
                    int64_ofInt_add_one (by omega)
                  rw [hj4]
                  by_cases h3 : j + 2 + 1 + 1 < pat.size
                  · have hj4_toInt : (Int64.ofInt ((j + 4 : Nat) : Int)).toInt = j + 4 :=
                      int64_toInt_ofInt_nonneg (by omega)
                    have hnotge4 : ¬ (Int64.ofInt ((j + 4 : Nat) : Int) ≥ Int64.ofInt pat.size) := by
                      rw [ge_iff_le, int64_le_iff_toInt, hj4_toInt, hsz_toInt]; omega
                    have hget4 : sliceGet pat (Int64.ofInt ((j + 4 : Nat) : Int)) = .ok (pat[j + 4]'h3) :=
                      sliceGet_ok pat (j + 4) h3 (by omega)
                    simp only [h3, dite_true, hnotge4, ite_false, hget4,
                      fast_is_escaped_lit_and_meta_exact.1, res_bind_ok, res_bind_ub, res_pure_eq]
                    by_cases hesc2 : isEscapedLitSpec (pat[j + 4]'h3) = true
                    · simp only [hesc2, Bool.not_true, Bool.false_eq_true, ite_false]
                      have hj5 : Int64.ofInt ((j + 3 : Nat) : Int) + (2 : I64) =
                          Int64.ofInt ((j + 5 : Nat) : Int) := int64_ofInt_add_two (by omega)
                      rw [hj5]
                      by_cases hgt : pat[j + 1]'h1 > pat[j + 4]'h3
                      · simp only [hgt, ite_true, res_bind_ok, res_bind_ub, res_pure_eq]
                      · have hrl := rangeLoopU8Incl_bracket_esc
                          (ρ := (ByteSet × OdinBool) × Option I64)
                          (pat[j + 1]'h1) (pat[j + 4]'h3) (pat[j + 4]'h3) bs (pat[j + 1]'h1)
                          false (some idx) (Int64.ofInt ((j + 5 : Nat) : Int)) neg false
                        simp only [res_bind_ok, res_bind_ub, res_pure_eq] at hrl
                        simp only [hgt, ite_false, hrl, res_bind_ok, res_bind_ub, res_pure_eq]; rfl
                    · simp only [hesc2, Bool.not_false, ite_true, res_bind_ok, res_bind_ub, res_pure_eq]
                  · have hj4_toInt : (Int64.ofInt ((j + 4 : Nat) : Int)).toInt = j + 4 :=
                      int64_toInt_ofInt_nonneg (by omega)
                    have hge4 : Int64.ofInt ((j + 4 : Nat) : Int) ≥ Int64.ofInt pat.size := by
                      rw [ge_iff_le, int64_le_iff_toInt, hj4_toInt, hsz_toInt]; omega
                    simp only [h3, dite_false, hge4, ite_true, res_bind_ok, res_bind_ub, res_pure_eq]
                · simp only [hb2bs, Bool.false_eq_true, ite_false]
                  have hj4 : Int64.ofInt ((j + 3 : Nat) : Int) + (1 : I64) =
                      Int64.ofInt ((j + 4 : Nat) : Int) := int64_ofInt_add_one (by omega)
                  rw [hj4]
                  by_cases hgt : pat[j + 1]'h1 > pat[j + 3]'h2
                  · simp only [hgt, ite_true, res_bind_ok, res_bind_ub, res_pure_eq]
                  · have hrl := rangeLoopU8Incl_bracket_esc
                      (ρ := (ByteSet × OdinBool) × Option I64)
                      (pat[j + 1]'h1) (pat[j + 3]'h2) (pat[j + 3]'h2) bs (pat[j + 1]'h1)
                      false (some idx) (Int64.ofInt ((j + 4 : Nat) : Int)) neg false
                    simp only [res_bind_ok, res_bind_ub, res_pure_eq] at hrl
                    simp only [hgt, ite_false, hrl, res_bind_ok, res_bind_ub, res_pure_eq]; rfl
              · have hfcond : (if (pat[j + 2]'(by omega) == (45 : U8)) = true then
                    Result.ok (pat[j + 3]'h2 != (93 : U8)) else Result.ok false) = Result.ok false := by
                  cases hA : (pat[j + 2]'(by omega) == (45 : U8))
                  · rfl
                  · cases hB : (pat[j + 3]'h2 != (93 : U8))
                    · rfl
                    · exact absurd ⟨hA, hB⟩ hrng
                have hfspec : ((pat[j + 2]'(by omega) == (45 : U8)) &&
                    (pat[j + 3]'h2 != (93 : U8))) = false := by
                  cases hA : (pat[j + 2]'(by omega) == (45 : U8))
                  · rfl
                  · cases hB : (pat[j + 3]'h2 != (93 : U8))
                    · rfl
                    · exact absurd ⟨hA, hB⟩ hrng
                simp only [hfcond, hfspec, Bool.false_eq_true, ite_false,
                  bset_set_some_eq, derefMut_some, res_bind_ok, res_bind_ub, res_pure_eq]
            · have hj3_toInt : (Int64.ofInt ((j + 3 : Nat) : Int)).toInt = j + 3 :=
                int64_toInt_ofInt_nonneg (by omega)
              have hnotlt3 : ¬ (Int64.ofInt ((j + 3 : Nat) : Int) < Int64.ofInt pat.size) := by
                rw [int64_lt_iff_toInt, hj3_toInt, hsz_toInt]; omega
              simp only [h2, dite_false, hj3, hnotlt3, ite_false, Bool.false_eq_true,
                bset_set_some_eq, derefMut_some, res_bind_ok, res_bind_ub, res_pure_eq]
          · simp only [hesc, Bool.not_false, ite_true, res_bind_ok, res_bind_ub, res_pure_eq]; rfl
      · have hge1 : Int64.ofInt ((j + 1 : Nat) : Int) ≥ Int64.ofInt pat.size := by
          rw [ge_iff_le, int64_le_iff_toInt, hj1_toInt, hsz_toInt]; omega
        simp only [h1, dite_false, hge1, ite_true, res_bind_ok, res_bind_ub, res_pure_eq]
    · simp only [hbslash, Bool.false_eq_true, ite_false]
      have hj1 : Int64.ofInt (j : Int) + (1 : I64) = Int64.ofInt ((j + 1 : Nat) : Int) :=
        int64_ofInt_add_one (by omega)
      have hj2 : Int64.ofInt ((j + 1 : Nat) : Int) + (1 : I64) = Int64.ofInt ((j + 2 : Nat) : Int) :=
        int64_ofInt_add_one (by omega)
      rw [hj1, hlen]
      simp only [res_bind_ok, res_bind_ub, res_pure_eq]
      by_cases h2 : j + 1 + 1 < pat.size
      · have hj2_toInt : (Int64.ofInt ((j + 2 : Nat) : Int)).toInt = j + 2 :=
          int64_toInt_ofInt_nonneg (by omega)
        have hlt2 : Int64.ofInt ((j + 2 : Nat) : Int) < Int64.ofInt pat.size := by
          rw [int64_lt_iff_toInt, hj2_toInt, hsz_toInt]; omega
        have hget1 : sliceGet pat (Int64.ofInt ((j + 1 : Nat) : Int)) = .ok (pat[j + 1]'(by omega)) :=
          sliceGet_ok pat (j + 1) (by omega) (by omega)
        have hget2 : sliceGet pat (Int64.ofInt ((j + 2 : Nat) : Int)) = .ok (pat[j + 2]'h2) :=
          sliceGet_ok pat (j + 2) h2 (by omega)
        simp only [h2, dite_true, hj2, hlt2, ite_true, hget1, hget2,
          res_bind_ok, res_bind_ub, res_pure_eq]
        by_cases hrng : (pat[j + 1]'(by omega) == (45 : U8)) = true ∧
            (pat[j + 2]'h2 != (93 : U8)) = true
        · simp only [hrng.1, hrng.2, Bool.and_self, ite_true, res_bind_ok, res_pure_eq]
          by_cases hb2bs : (pat[j + 2]'h2 == (92 : U8)) = true
          · simp only [hb2bs, ite_true]
            have hj3 : Int64.ofInt ((j + 2 : Nat) : Int) + (1 : I64) =
                Int64.ofInt ((j + 3 : Nat) : Int) := int64_ofInt_add_one (by omega)
            rw [hj3]
            by_cases h3 : j + 1 + 1 + 1 < pat.size
            · have hj3_toInt : (Int64.ofInt ((j + 3 : Nat) : Int)).toInt = j + 3 :=
                int64_toInt_ofInt_nonneg (by omega)
              have hnotge3 : ¬ (Int64.ofInt ((j + 3 : Nat) : Int) ≥ Int64.ofInt pat.size) := by
                rw [ge_iff_le, int64_le_iff_toInt, hj3_toInt, hsz_toInt]; omega
              have hget3 : sliceGet pat (Int64.ofInt ((j + 3 : Nat) : Int)) = .ok (pat[j + 3]'h3) :=
                sliceGet_ok pat (j + 3) h3 (by omega)
              simp only [h3, dite_true, hnotge3, ite_false, hget3,
                fast_is_escaped_lit_and_meta_exact.1, res_bind_ok, res_bind_ub, res_pure_eq]
              by_cases hesc2 : isEscapedLitSpec (pat[j + 3]'h3) = true
              · simp only [hesc2, Bool.not_true, Bool.false_eq_true, ite_false]
                have hj4 : Int64.ofInt ((j + 2 : Nat) : Int) + (2 : I64) =
                    Int64.ofInt ((j + 4 : Nat) : Int) := int64_ofInt_add_two (by omega)
                rw [hj4]
                by_cases hgt : pat[j]'hjlt > pat[j + 3]'h3
                · simp only [hgt, ite_true, res_bind_ok, res_bind_ub, res_pure_eq]
                · have hrl := rangeLoopU8Incl_bracket_plain
                    (ρ := (ByteSet × OdinBool) × Option I64)
                    (pat[j]'hjlt) (pat[j + 3]'h3) (pat[j]'hjlt) (pat[j + 3]'h3) bs
                    false (some idx) (Int64.ofInt ((j + 4 : Nat) : Int)) neg false
                  simp only [res_bind_ok, res_bind_ub, res_pure_eq] at hrl
                  simp only [hgt, ite_true, ite_false, hrl, res_bind_ok, res_bind_ub, res_pure_eq]
              · simp only [hesc2, Bool.not_false, ite_true, res_bind_ok, res_bind_ub, res_pure_eq]
            · have hj3_toInt : (Int64.ofInt ((j + 3 : Nat) : Int)).toInt = j + 3 :=
                int64_toInt_ofInt_nonneg (by omega)
              have hge3 : Int64.ofInt ((j + 3 : Nat) : Int) ≥ Int64.ofInt pat.size := by
                rw [ge_iff_le, int64_le_iff_toInt, hj3_toInt, hsz_toInt]; omega
              simp only [h3, dite_false, hge3, ite_true, res_bind_ok, res_bind_ub, res_pure_eq]
          · simp only [hb2bs, Bool.false_eq_true, ite_false]
            have hj3 : Int64.ofInt ((j + 2 : Nat) : Int) + (1 : I64) =
                Int64.ofInt ((j + 3 : Nat) : Int) := int64_ofInt_add_one (by omega)
            rw [hj3]
            by_cases hgt : pat[j]'hjlt > pat[j + 2]'h2
            · simp only [hgt, ite_true, res_bind_ok, res_bind_ub, res_pure_eq]
            · have hrl := rangeLoopU8Incl_bracket_plain
                (ρ := (ByteSet × OdinBool) × Option I64)
                (pat[j]'hjlt) (pat[j + 2]'h2) (pat[j]'hjlt) (pat[j + 2]'h2) bs
                false (some idx) (Int64.ofInt ((j + 3 : Nat) : Int)) neg false
              simp only [res_bind_ok, res_bind_ub, res_pure_eq] at hrl
              simp only [hgt, ite_true, ite_false, hrl, res_bind_ok, res_bind_ub, res_pure_eq]
        · have hfcond : (if (pat[j + 1]'(by omega) == (45 : U8)) = true then
              Result.ok (pat[j + 2]'h2 != (93 : U8)) else Result.ok false) = Result.ok false := by
            cases hA : (pat[j + 1]'(by omega) == (45 : U8))
            · rfl
            · cases hB : (pat[j + 2]'h2 != (93 : U8))
              · rfl
              · exact absurd ⟨hA, hB⟩ hrng
          have hfspec : ((pat[j + 1]'(by omega) == (45 : U8)) &&
              (pat[j + 2]'h2 != (93 : U8))) = false := by
            cases hA : (pat[j + 1]'(by omega) == (45 : U8))
            · rfl
            · cases hB : (pat[j + 2]'h2 != (93 : U8))
              · rfl
              · exact absurd ⟨hA, hB⟩ hrng
          simp only [hfcond, hfspec, Bool.false_eq_true, ite_false,
            bset_set_some_eq, derefMut_some, res_bind_ok, res_bind_ub, res_pure_eq]
      · have hj2_toInt : (Int64.ofInt ((j + 2 : Nat) : Int)).toInt = j + 2 :=
          int64_toInt_ofInt_nonneg (by omega)
        have hnotlt2 : ¬ (Int64.ofInt ((j + 2 : Nat) : Int) < Int64.ofInt pat.size) := by
          rw [int64_lt_iff_toInt, hj2_toInt, hsz_toInt]; omega
        simp only [h2, dite_false, hj2, hnotlt2, ite_false, Bool.false_eq_true,
          bset_set_some_eq, derefMut_some, res_bind_ok, res_bind_ub, res_pure_eq]

private theorem whileLoop_succ {σ ρ : Type} (f : Nat) (cond : σ → Result Bool)
    (body : σ → Result (LoopStep σ ρ)) (s : σ) :
    whileLoop (f + 1) cond body s =
      (do
        if !(← cond s) then
          .ok (.done s)
        else
          match ← body s with
          | .cont s' => whileLoop f cond body s'
          | .brk s' => .ok (.done s')
          | .ret r => .ok (.ret r)) := rfl

private theorem whileLoop_succ_step_ret {σ ρ : Type} {f : Nat} {cond : σ → Result Bool}
    {body : σ → Result (LoopStep σ ρ)} {s : σ} {r : ρ}
    (hc : cond s = .ok true) (hb : body s = .ok (.ret r)) :
    whileLoop (f + 1) cond body s = .ok (.ret r) := by
  rw [whileLoop_succ, hc, hb]; rfl

private theorem whileLoop_succ_step_cont {σ ρ : Type} {f : Nat} {cond : σ → Result Bool}
    {body : σ → Result (LoopStep σ ρ)} {s s' : σ}
    (hc : cond s = .ok true) (hb : body s = .ok (.cont s')) :
    whileLoop (f + 1) cond body s = whileLoop f cond body s' := by
  rw [whileLoop_succ, hc, hb]; rfl

private theorem whileLoop_succ_stop {σ ρ : Type} {f : Nat} {cond : σ → Result Bool}
    {body : σ → Result (LoopStep σ ρ)} {s : σ}
    (hc : cond s = .ok false) :
    whileLoop (f + 1) cond body s = .ok (.done s) := by
  rw [whileLoop_succ, hc]; rfl

private theorem parse_bracket_loop_exact
    (pat : OdinString) (idx : I64) (neg : Bool)
    (hs : (pat.size : Int) ≤ i64MaxInt - 2)
    (fuel j : Nat) (empty : Bool) (bs : ByteSet)
    (hj : j ≤ pat.size) (hfuel : pat.size - j + 1 ≤ fuel) :
    (do
      match ← (whileLoop fuel
        (fun (__cst_73 : ((Vector U64 4) × OdinBool × (Option I64) × I64 × OdinBool × OdinBool)) => do
          let (_, _, _, __cst_73_j, _, _) := __cst_73
          let j : I64 := __cst_73_j
          pure ((j < (← sliceLen (pat)))))
        (fun (__bst_74 : ((Vector U64 4) × OdinBool × (Option I64) × I64 × OdinBool × OdinBool)) => do
          let (__bst_74_bs, __bst_74_empty, __bst_74_idx, __bst_74_j, __bst_74_neg, __bst_74_ok) := __bst_74
          let mut bs : (Vector U64 4) := __bst_74_bs
          let mut empty : OdinBool := __bst_74_empty
          let mut idx : (Option I64) := __bst_74_idx
          let mut j : I64 := __bst_74_j
          let mut neg : OdinBool := __bst_74_neg
          let mut ok : OdinBool := __bst_74_ok
          if (((← sliceGet (pat) (j)) == (93 : U8)) && (!(empty))) then do
            if neg then do
              let __mupd_75 := (← bset_invert ((some bs)))
              bs := (← derefMut (__mupd_75))
            let __asgn_76 : I64 := (j + (1 : I64))
            let __deref_77 : I64 := (← derefMut (idx))
            idx := (some (__asgn_76))
            return LoopStep.ret (((bs, true), idx))
          let __asgn_78 : OdinBool := false
          empty := __asgn_78
          if ((← sliceGet (pat) (j)) == (92 : U8)) then do
            if ((j + (1 : I64)) >= (← sliceLen (pat))) then do
              return LoopStep.ret (((bs, ok), idx))
            let __init_79 : U8 := (← sliceGet (pat) ((j + (1 : I64))))
            let mut eb : U8 := __init_79
            let __mcall_80 := (← bset_add_shorthand ((some bs)) (eb))
            bs := (← derefMut (__mcall_80.2))
            if __mcall_80.1 then do
              let __asgn_81 : I64 := (2 : I64)
              let __upd_82 : I64 := (j + __asgn_81)
              j := __upd_82
              return LoopStep.cont (bs, empty, idx, j, neg, ok)
            if (!((← fast_is_escaped_lit (eb)))) then do
              return LoopStep.ret (((bs, ok), idx))
            let __asgn_83 : I64 := (2 : I64)
            let __upd_84 : I64 := (j + __asgn_83)
            j := __upd_84
            if (← (if (← (if ((j + (1 : I64)) < (← sliceLen (pat))) then (do pure (((← sliceGet (pat) (j)) == (45 : U8)))) else pure false)) then (do pure (((← sliceGet (pat) ((j + (1 : I64)))) != (93 : U8)))) else pure false)) then do
              let __asgn_85 : I64 := (1 : I64)
              let __upd_86 : I64 := (j + __asgn_85)
              j := __upd_86
              let __init_87 : U8 := (← sliceGet (pat) (j))
              let mut b2 : U8 := __init_87
              if (b2 == (92 : U8)) then do
                if ((j + (1 : I64)) >= (← sliceLen (pat))) then do
                  return LoopStep.ret (((bs, ok), idx))
                let __asgn_88 : U8 := (← sliceGet (pat) ((j + (1 : I64))))
                b2 := __asgn_88
                if (!((← fast_is_escaped_lit (b2)))) then do
                  return LoopStep.ret (((bs, ok), idx))
                let __asgn_89 : I64 := (2 : I64)
                let __upd_90 : I64 := (j + __asgn_89)
                j := __upd_90
              else do
                let __asgn_91 : I64 := (1 : I64)
                let __upd_92 : I64 := (j + __asgn_91)
                j := __upd_92
              if (eb > b2) then do
                return LoopStep.ret (((bs, ok), idx))
              match ← rangeLoopU8Incl (eb) (b2) (b2, bs, eb, empty, idx, j, neg, ok)
                (fun (c : U8) (__bst_94 : (U8 × (Vector U64 4) × U8 × OdinBool × (Option I64) × I64 × OdinBool × OdinBool)) => do
                  let (__bst_94_b2, __bst_94_bs, __bst_94_eb, __bst_94_empty, __bst_94_idx, __bst_94_j, __bst_94_neg, __bst_94_ok) := __bst_94
                  let mut b2 : U8 := __bst_94_b2
                  let mut bs : (Vector U64 4) := __bst_94_bs
                  let mut eb : U8 := __bst_94_eb
                  let mut empty : OdinBool := __bst_94_empty
                  let mut idx : (Option I64) := __bst_94_idx
                  let mut j : I64 := __bst_94_j
                  let mut neg : OdinBool := __bst_94_neg
                  let mut ok : OdinBool := __bst_94_ok
                  let __mupd_95 := (← bset_set ((some bs)) (c))
                  bs := (← derefMut (__mupd_95))
                  return LoopStep.cont (b2, bs, eb, empty, idx, j, neg, ok)) with
              | .ret __lret_96 => return LoopStep.ret __lret_96
              | .done __ldone_97 => do
                let (__ldone_97_b2, __ldone_97_bs, __ldone_97_eb, __ldone_97_empty, __ldone_97_idx, __ldone_97_j, __ldone_97_neg, __ldone_97_ok) := __ldone_97
                b2 := __ldone_97_b2
                bs := __ldone_97_bs
                eb := __ldone_97_eb
                empty := __ldone_97_empty
                idx := __ldone_97_idx
                j := __ldone_97_j
                neg := __ldone_97_neg
                ok := __ldone_97_ok
              return LoopStep.cont (bs, empty, idx, j, neg, ok)
            let __mupd_98 := (← bset_set ((some bs)) (eb))
            bs := (← derefMut (__mupd_98))
            return LoopStep.cont (bs, empty, idx, j, neg, ok)
          let __init_99 : U8 := (← sliceGet (pat) (j))
          let mut b1 : U8 := __init_99
          let __asgn_100 : I64 := (1 : I64)
          let __upd_101 : I64 := (j + __asgn_100)
          j := __upd_101
          if (← (if (← (if ((j + (1 : I64)) < (← sliceLen (pat))) then (do pure (((← sliceGet (pat) (j)) == (45 : U8)))) else pure false)) then (do pure (((← sliceGet (pat) ((j + (1 : I64)))) != (93 : U8)))) else pure false)) then do
            let __asgn_102 : I64 := (1 : I64)
            let __upd_103 : I64 := (j + __asgn_102)
            j := __upd_103
            let __init_104 : U8 := (← sliceGet (pat) (j))
            let mut __b2_105 : U8 := __init_104
            if (__b2_105 == (92 : U8)) then do
              if ((j + (1 : I64)) >= (← sliceLen (pat))) then do
                return LoopStep.ret (((bs, ok), idx))
              let __asgn_106 : U8 := (← sliceGet (pat) ((j + (1 : I64))))
              __b2_105 := __asgn_106
              if (!((← fast_is_escaped_lit (__b2_105)))) then do
                return LoopStep.ret (((bs, ok), idx))
              let __asgn_107 : I64 := (2 : I64)
              let __upd_108 : I64 := (j + __asgn_107)
              j := __upd_108
            else do
              let __asgn_109 : I64 := (1 : I64)
              let __upd_110 : I64 := (j + __asgn_109)
              j := __upd_110
            if (b1 > __b2_105) then do
              return LoopStep.ret (((bs, ok), idx))
            match ← rangeLoopU8Incl (b1) (__b2_105) (b1, __b2_105, bs, empty, idx, j, neg, ok)
              (fun (c : U8) (__bst_112 : (U8 × U8 × (Vector U64 4) × OdinBool × (Option I64) × I64 × OdinBool × OdinBool)) => do
                let (__bst_112_b1, __bst_112_b2, __bst_112_bs, __bst_112_empty, __bst_112_idx, __bst_112_j, __bst_112_neg, __bst_112_ok) := __bst_112
                let mut b1 : U8 := __bst_112_b1
                let mut b2 : U8 := __bst_112_b2
                let mut bs : (Vector U64 4) := __bst_112_bs
                let mut empty : OdinBool := __bst_112_empty
                let mut idx : (Option I64) := __bst_112_idx
                let mut j : I64 := __bst_112_j
                let mut neg : OdinBool := __bst_112_neg
                let mut ok : OdinBool := __bst_112_ok
                let __mupd_113 := (← bset_set ((some bs)) (c))
                bs := (← derefMut (__mupd_113))
                return LoopStep.cont (b1, b2, bs, empty, idx, j, neg, ok)) with
            | .ret __lret_114 => return LoopStep.ret __lret_114
            | .done __ldone_115 => do
              let (__ldone_115_b1, __ldone_115_b2, __ldone_115_bs, __ldone_115_empty, __ldone_115_idx, __ldone_115_j, __ldone_115_neg, __ldone_115_ok) := __ldone_115
              b1 := __ldone_115_b1
              __b2_105 := __ldone_115_b2
              bs := __ldone_115_bs
              empty := __ldone_115_empty
              idx := __ldone_115_idx
              j := __ldone_115_j
              neg := __ldone_115_neg
              ok := __ldone_115_ok
            return LoopStep.cont (bs, empty, idx, j, neg, ok)
          let __mupd_116 := (← bset_set ((some bs)) (b1))
          bs := (← derefMut (__mupd_116))
          return LoopStep.cont (bs, empty, idx, j, neg, ok))
        (bs, empty, some idx, Int64.ofInt j, neg, false)) with
      | .ret r => pure r
      | .done d => pure ((d.1, d.2.2.2.2.2), d.2.2.1)) =
    .ok (parseBracketLoopSpec pat idx neg j empty bs) := by
  induction fuel generalizing j empty bs with
  | zero => omega
  | succ f ih =>
    have hlen : sliceLen pat = .ok (Int64.ofInt pat.size) := sliceLen_ok pat (by omega)
    have hsz_toInt : (Int64.ofInt (pat.size : Int)).toInt = pat.size := int64_toInt_ofInt_nonneg (by omega)
    have hj_toInt : (Int64.ofInt (j : Int)).toInt = j := int64_toInt_ofInt_nonneg (by omega)
    have hlt_iff : (Int64.ofInt (j : Int) < Int64.ofInt pat.size) ↔ j < pat.size := by
      rw [int64_lt_iff_toInt, hj_toInt, hsz_toInt]; omega
    rw [parseBracketLoopSpec_unfold]
    by_cases hjlt : j < pat.size
    · have hc :
          (fun (__cst_73 : ((Vector U64 4) × OdinBool × (Option I64) × I64 × OdinBool × OdinBool)) => do
            let (_, _, _, __cst_73_j, _, _) := __cst_73
            let j : I64 := __cst_73_j
            pure (decide (j < (← sliceLen (pat))))) (bs, empty, some idx, Int64.ofInt j, neg, false) =
          .ok true := by
        dsimp only; rw [hlen]; simp only [res_bind_ok, res_pure_eq, hlt_iff.mpr hjlt, decide_true]
      have hb := parse_bracket_step_body_exact pat idx neg hs j empty bs hjlt
      cases hst : parseBracketStep pat idx neg j empty bs with
      | inl res =>
        rw [hst] at hb
        rw [whileLoop_succ_step_ret (r := res)]
        · rfl
        · exact hc
        · exact hb
      | inr nxt =>
        rcases nxt with ⟨j', bs'⟩
        rw [hst] at hb
        have hadv := parseBracketStep_advances pat idx neg j empty bs j' bs' hst
        rw [whileLoop_succ_step_cont]
        · exact ih j' false bs' hadv.2 (by omega)
        · exact hc
        · exact hb
    · have hc :
          (fun (__cst_73 : ((Vector U64 4) × OdinBool × (Option I64) × I64 × OdinBool × OdinBool)) => do
            let (_, _, _, __cst_73_j, _, _) := __cst_73
            let j : I64 := __cst_73_j
            pure (decide (j < (← sliceLen (pat))))) (bs, empty, some idx, Int64.ofInt j, neg, false) =
          .ok false := by
        dsimp only; rw [hlen]
        have hnlt : ¬ (Int64.ofInt (j : Int) < Int64.ofInt pat.size) := fun hm => hjlt (hlt_iff.mp hm)
        simp only [res_bind_ok, res_pure_eq, hnlt, decide_false]
      have hst : parseBracketStep pat idx neg j empty bs = .inl ((bs, false), some idx) := by
        unfold parseBracketStep; simp only [hjlt, dite_false]
      rw [hst, whileLoop_succ_stop]
      · rfl
      · exact hc

/-- Theorem 21: Universal exact correspondence between captured `parse_bracket_class` and `parseBracketClassSpec`. -/
theorem parse_bracket_class_exact
    (fuel : Nat) (pat : OdinString) (idx : I64)
    (hidx0 : 0 ≤ idx.toInt) (hidx_le : idx.toInt ≤ pat.size)
    (hs : (pat.size : Int) ≤ i64MaxInt - 2)
    (hfuel : pat.size + 1 ≤ fuel) :
    parse_bracket_class fuel pat (some idx) = .ok (parseBracketClassSpec pat idx) := by
  have hlen : sliceLen pat = .ok (Int64.ofInt pat.size) := sliceLen_ok pat (by omega)
  have hsz_toInt : (Int64.ofInt (pat.size : Int)).toInt = pat.size := int64_toInt_ofInt_nonneg (by omega)
  let j0 := idx.toInt.toNat
  have hj0_eq : Int64.ofInt (j0 : Int) = idx := by
    apply Int64.toInt_inj.mp
    rw [int64_toInt_ofInt_nonneg (by omega)]; omega
  unfold parse_bracket_class parseBracketClassSpec
  dsimp only
  simp only [derefMut_some, res_bind_ok]
  conv => lhs; arg 1; rw [hlen]
  simp only [res_bind_ok]
  by_cases h0 : j0 < pat.size
  · have h0' : idx.toInt.toNat < pat.size := h0
    have hge0 : ¬ (idx ≥ Int64.ofInt pat.size) := by
      rw [ge_iff_le, int64_le_iff_toInt, hsz_toInt]; omega
    have hget0 : sliceGet pat idx = .ok (pat[j0]'h0) := by
      rw [← hj0_eq]; exact sliceGet_ok pat j0 h0 (by omega)
    simp only [h0, h0', dite_true, hge0, ite_false]
    conv => lhs; arg 1; rw [hget0]
    simp only [res_bind_ok, res_pure_eq]
    by_cases hlbrack : pat[j0]'h0 == (91 : U8)
    · have hne0 : (pat[j0]'h0 != (91 : U8)) = false := by simp only [bne, hlbrack, Bool.not_true]
      have hne0' : (pat[idx.toInt.toNat]'h0' != (91 : U8)) = false := hne0
      simp only [hne0, hne0', Bool.false_eq_true, ite_false]
      have hj1 : idx + (1 : I64) = Int64.ofInt ((j0 + 1 : Nat) : Int) := by
        rw [← hj0_eq]; exact int64_ofInt_add_one (by omega)
      have hj1_toInt : (Int64.ofInt ((j0 + 1 : Nat) : Int)).toInt = j0 + 1 :=
        int64_toInt_ofInt_nonneg (by omega)
      rw [hj1]
      conv => lhs; arg 1; rw [hlen]
      simp only [res_bind_ok]
      by_cases h1 : j0 + 1 < pat.size
      · have h1' : idx.toInt.toNat + 1 < pat.size := h1
        have hlt1 : Int64.ofInt ((j0 + 1 : Nat) : Int) < Int64.ofInt pat.size := by
          rw [int64_lt_iff_toInt, hj1_toInt, hsz_toInt]; omega
        have hget1 : sliceGet pat (Int64.ofInt ((j0 + 1 : Nat) : Int)) = .ok (pat[j0 + 1]'h1) :=
          sliceGet_ok pat (j0 + 1) h1 (by omega)
        simp only [h1, h1', dite_true, hlt1, ite_true]
        conv => lhs; arg 1; rw [hget1]
        simp only [res_bind_ok, res_pure_eq]
        by_cases hcaret : pat[j0 + 1]'h1 == (94 : U8)
        · have hcaret' : pat[idx.toInt.toNat + 1]'h1' == (94 : U8) := hcaret
          simp only [hcaret, hcaret', ite_true]
          have hj2 : Int64.ofInt ((j0 + 1 : Nat) : Int) + (1 : I64) =
              Int64.ofInt ((j0 + 2 : Nat) : Int) := int64_ofInt_add_one (by omega)
          rw [hj2]
          exact parse_bracket_loop_exact pat idx true hs fuel (j0 + 2) true emptyByteSet (by omega) (by omega)
        · have hcaret' : ¬ ((pat[idx.toInt.toNat + 1]'h1' == (94 : U8)) = true) := hcaret
          simp only [hcaret, hcaret', ite_false]
          exact parse_bracket_loop_exact pat idx false hs fuel (j0 + 1) true emptyByteSet (by omega) (by omega)
      · have h1' : ¬ (idx.toInt.toNat + 1 < pat.size) := h1
        have hnotlt1 : ¬ (Int64.ofInt ((j0 + 1 : Nat) : Int) < Int64.ofInt pat.size) := by
          rw [int64_lt_iff_toInt, hj1_toInt, hsz_toInt]; omega
        simp only [h1, h1', dite_false, hnotlt1, ite_false, res_bind_ok, res_pure_eq, Bool.false_eq_true]
        exact parse_bracket_loop_exact pat idx false hs fuel (j0 + 1) true emptyByteSet (by omega) (by omega)
    · have hne0 : (pat[j0]'h0 != (91 : U8)) = true := by
        cases heq : (pat[j0]'h0 == (91 : U8))
        · simp only [bne, heq, Bool.not_false]
        · exact absurd heq hlbrack
      have hne0' : (pat[idx.toInt.toNat]'h0' != (91 : U8)) = true := hne0
      simp only [hne0, hne0', ite_true, emptyByteSet, res_bind_ok, res_bind_ub, res_pure_eq]
  · have h0' : ¬ (idx.toInt.toNat < pat.size) := h0
    have hge0 : idx ≥ Int64.ofInt pat.size := by
      rw [ge_iff_le, int64_le_iff_toInt, hsz_toInt]; omega
    simp only [h0, h0', dite_false, hge0, ite_true, emptyByteSet, res_bind_ok, res_bind_ub, res_pure_eq]

private theorem parseBracketStep_inl_invariants
    (pat : OdinString) (idx : I64) (neg : Bool) (j : Nat) (empty : Bool) (bs : ByteSet)
    (res : (ByteSet × Bool) × Option I64)
    (h : parseBracketStep pat idx neg j empty bs = .inl res) :
    (res.1.2 = false → res.2 = some idx) ∧
    (res.1.2 = true → ∃ k : Nat,
      res.2 = some (Int64.ofInt (k : Int)) ∧
      (if empty then j + 2 else j + 1) ≤ k ∧ k ≤ pat.size ∧
      pat[k - 1]? = some (93 : U8)) := by
  unfold parseBracketStep at h
  by_cases hlt : j < pat.size
  · simp only [hlt, dite_true] at h
    by_cases hcl : (pat[j]'hlt == (93 : U8) && !empty) = true
    · simp only [hcl, ite_true] at h; cases h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcl
      refine ⟨fun hc => (by cases hc), fun _ => ⟨j + 1, rfl, ?_, by omega, ?_⟩⟩
      · simp [hcl.2]
      · simp [hlt, hcl.1]
    · simp only [hcl, ite_false] at h
      by_cases hbs : (pat[j]'hlt == (92 : U8)) = true
      · simp only [hbs, ite_true] at h
        by_cases h1 : j + 1 < pat.size
        · simp only [h1, dite_true] at h
          by_cases hsh : isShorthandEsc (pat[j + 1]'h1) = true
          · simp only [hsh, ite_true] at h; cases h
          · simp only [hsh, ite_false] at h
            by_cases hesc : (!isEscapedLitSpec (pat[j + 1]'h1)) = true
            · simp only [hesc, ite_true] at h; cases h; exact ⟨fun _ => rfl, fun hc => by cases hc⟩
            · simp only [hesc, ite_false] at h
              by_cases h2 : j + 2 + 1 < pat.size
              · simp only [h2, dite_true] at h
                by_cases hrng : (pat[j + 2]'(by omega) == (45 : U8) && pat[j + 2 + 1]'h2 != (93 : U8)) = true
                · simp only [hrng, ite_true] at h
                  by_cases hb2bs : (pat[j + 2 + 1]'h2 == (92 : U8)) = true
                  · simp only [hb2bs, ite_true] at h
                    by_cases h3 : j + 2 + 1 + 1 < pat.size
                    · simp only [h3, dite_true] at h
                      by_cases hesc2 : (!isEscapedLitSpec (pat[j + 2 + 1 + 1]'h3)) = true
                      · simp only [hesc2, ite_true] at h; cases h; exact ⟨fun _ => rfl, fun hc => by cases hc⟩
                      · simp only [hesc2, ite_false] at h
                        by_cases hgt : pat[j + 1]'h1 > pat[j + 2 + 1 + 1]'h3
                        · simp only [hgt, ite_true] at h; cases h; exact ⟨fun _ => rfl, fun hc => by cases hc⟩
                        · simp only [hgt, ite_false] at h; cases h
                    · simp only [h3, dite_false] at h; cases h; exact ⟨fun _ => rfl, fun hc => by cases hc⟩
                  · simp only [hb2bs, Bool.false_eq_true, ite_false] at h
                    by_cases hgt : pat[j + 1]'h1 > pat[j + 2 + 1]'h2
                    · simp only [hgt, ite_true] at h; cases h; exact ⟨fun _ => rfl, fun hc => by cases hc⟩
                    · simp only [hgt, ite_false] at h; cases h
                · simp only [hrng, ite_false] at h; cases h
              · simp only [h2, dite_false] at h; cases h
        · simp only [h1, dite_false] at h; cases h; exact ⟨fun _ => rfl, fun hc => by cases hc⟩
      · simp only [hbs, ite_false] at h
        by_cases h2 : j + 1 + 1 < pat.size
        · simp only [h2, dite_true] at h
          by_cases hrng : (pat[j + 1]'(by omega) == (45 : U8) && pat[j + 1 + 1]'h2 != (93 : U8)) = true
          · simp only [hrng, ite_true] at h
            by_cases hb2bs : (pat[j + 1 + 1]'h2 == (92 : U8)) = true
            · simp only [hb2bs, ite_true] at h
              by_cases h3 : j + 1 + 1 + 1 < pat.size
              · simp only [h3, dite_true] at h
                by_cases hesc2 : (!isEscapedLitSpec (pat[j + 1 + 1 + 1]'h3)) = true
                · simp only [hesc2, ite_true] at h; cases h; exact ⟨fun _ => rfl, fun hc => by cases hc⟩
                · simp only [hesc2, ite_false] at h
                  by_cases hgt : pat[j]'hlt > pat[j + 1 + 1 + 1]'h3
                  · simp only [hgt, ite_true] at h; cases h; exact ⟨fun _ => rfl, fun hc => by cases hc⟩
                  · simp only [hgt, ite_false] at h; cases h
              · simp only [h3, dite_false] at h; cases h; exact ⟨fun _ => rfl, fun hc => by cases hc⟩
            · simp only [hb2bs, Bool.false_eq_true, ite_false] at h
              by_cases hgt : pat[j]'hlt > pat[j + 1 + 1]'h2
              · simp only [hgt, ite_true] at h; cases h; exact ⟨fun _ => rfl, fun hc => by cases hc⟩
              · simp only [hgt, ite_false] at h; cases h
          · simp only [hrng, ite_false] at h; cases h
        · simp only [h2, dite_false] at h; cases h
  · simp only [hlt, dite_false] at h; cases h; exact ⟨fun _ => rfl, fun hc => by cases hc⟩

private theorem parseBracketLoopGo_invariants
    (pat : OdinString) (idx : I64) (neg : Bool)
    (hs : (pat.size : Int) ≤ i64MaxInt - 2)
    (rem : Nat) :
    ∀ (j : Nat) (empty : Bool) (bs : ByteSet),
      j ≤ pat.size →
      let r := parseBracketLoopGo pat idx neg j empty bs rem
      (r.1.2 = false → r.2 = some idx) ∧
      (r.1.2 = true → ∃ k : Nat,
        r.2 = some (Int64.ofInt (k : Int)) ∧
        (if empty then j + 2 else j + 1) ≤ k ∧ k ≤ pat.size ∧
        pat[k - 1]? = some (93 : U8)) := by
  induction rem with
  | zero =>
    intro j empty bs _
    exact ⟨fun _ => rfl, fun h => by cases h⟩
  | succ rem' ih =>
    intro j empty bs hj
    rw [parseBracketLoopGo.eq_2]
    cases hst : parseBracketStep pat idx neg j empty bs with
    | inl res => exact parseBracketStep_inl_invariants pat idx neg j empty bs res hst
    | inr nxt =>
      have hadv := parseBracketStep_advances pat idx neg j empty bs nxt.1 nxt.2 hst
      have hih := ih nxt.1 false nxt.2 hadv.2
      refine ⟨hih.1, fun hok => ?_⟩
      rcases hih.2 hok with ⟨k, hk1, hk2, hk3, hk4⟩
      refine ⟨k, hk1, ?_, hk3, hk4⟩
      cases empty <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hk2 ⊢ <;> omega

private theorem parseBracketLoopSpec_invariants
    (pat : OdinString) (idx : I64) (neg : Bool) (j : Nat) (empty : Bool) (bs : ByteSet)
    (hs : (pat.size : Int) ≤ i64MaxInt - 2)
    (hj : j ≤ pat.size) :
    let r := parseBracketLoopSpec pat idx neg j empty bs
    (r.1.2 = false → r.2 = some idx) ∧
    (r.1.2 = true → ∃ k : Nat,
      r.2 = some (Int64.ofInt (k : Int)) ∧
      (if empty then j + 2 else j + 1) ≤ k ∧ k ≤ pat.size ∧
      pat[k - 1]? = some (93 : U8)) :=
  parseBracketLoopGo_invariants pat idx neg hs (pat.size - j) j empty bs hj

/-- Theorem 22: Universal cursor monotonicity & delimiter invariants of `parse_bracket_class` (`idx' = idx` on failure; `idx + 3 ≤ idx' ≤ len(pat)` with `pat[idx] = '['` and `pat[idx' - 1] = ']'` on success). -/
theorem parse_bracket_class_cursor_and_bounds_invariants
    (pat : OdinString) (idx : I64) (bs : ByteSet) (ok : Bool) (idxOut : Option I64)
    (hidx0 : 0 ≤ idx.toInt) (hidx_le : idx.toInt ≤ pat.size)
    (hs : (pat.size : Int) ≤ i64MaxInt - 2)
    (hres : parseBracketClassSpec pat idx = ((bs, ok), idxOut)) :
    (ok = false → idxOut = some idx) ∧
    (ok = true → ∃ j : I64,
      idxOut = some j ∧
      idx.toInt + 3 ≤ j.toInt ∧ j.toInt ≤ pat.size ∧
      pat[idx.toInt.toNat]? = some (91 : U8) ∧
      pat[j.toInt.toNat - 1]? = some (93 : U8)) := by
  unfold parseBracketClassSpec at hres
  dsimp only at hres
  split at hres
  · rename_i h0
    split at hres
    · cases hres; exact ⟨fun _ => rfl, fun h => by cases h⟩
    · rename_i hlbrack
      have hopen : pat[idx.toInt.toNat]? = some (91 : U8) := by
        have h91 : pat[idx.toInt.toNat]'h0 = (91 : U8) := by
          cases heq : (pat[idx.toInt.toNat]'h0 == (91 : U8))
          · exfalso; exact hlbrack (by simp only [bne, heq, Bool.not_false])
          · exact beq_iff_eq.mp heq
        simp only [Array.getElem?_eq_getElem h0, h91]
      split at hres
      · rename_i h1
        split at hres
        · have hinv := parseBracketLoopSpec_invariants pat idx true (idx.toInt.toNat + 1 + 1) true emptyByteSet hs (by omega)
          rw [hres] at hinv
          refine ⟨hinv.1, fun hok => ?_⟩
          rcases hinv.2 hok with ⟨k, hk1, hk2, hk3, hk4⟩
          have hk_toInt : (Int64.ofInt (k : Int)).toInt = k := int64_toInt_ofInt_nonneg (by omega)
          have hk_toNat : (Int64.ofInt (k : Int)).toInt.toNat = k := by omega
          refine ⟨Int64.ofInt (k : Int), hk1, ?_, ?_, hopen, ?_⟩
          · simp only [ite_true] at hk2; omega
          · omega
          · rw [hk_toNat]; exact hk4
        · have hinv := parseBracketLoopSpec_invariants pat idx false (idx.toInt.toNat + 1) true emptyByteSet hs (by omega)
          rw [hres] at hinv
          refine ⟨hinv.1, fun hok => ?_⟩
          rcases hinv.2 hok with ⟨k, hk1, hk2, hk3, hk4⟩
          have hk_toInt : (Int64.ofInt (k : Int)).toInt = k := int64_toInt_ofInt_nonneg (by omega)
          have hk_toNat : (Int64.ofInt (k : Int)).toInt.toNat = k := by omega
          refine ⟨Int64.ofInt (k : Int), hk1, ?_, ?_, hopen, ?_⟩
          · simp only [ite_true] at hk2; omega
          · omega
          · rw [hk_toNat]; exact hk4
      · have hinv := parseBracketLoopSpec_invariants pat idx false (idx.toInt.toNat + 1) true emptyByteSet hs (by omega)
        rw [hres] at hinv
        refine ⟨hinv.1, fun hok => ?_⟩
        rcases hinv.2 hok with ⟨k, hk1, hk2, hk3, hk4⟩
        have hk_toInt : (Int64.ofInt (k : Int)).toInt = k := int64_toInt_ofInt_nonneg (by omega)
        have hk_toNat : (Int64.ofInt (k : Int)).toInt.toNat = k := by omega
        refine ⟨Int64.ofInt (k : Int), hk1, ?_, ?_, hopen, ?_⟩
        · simp only [ite_true] at hk2; omega
        · omega
        · rw [hk_toNat]; exact hk4
  · cases hres; exact ⟨fun _ => rfl, fun h => by cases h⟩

private theorem parseBracketStep_neg_duality
    (pat : OdinString) (idx : I64) (j : Nat) (empty : Bool) (bs : ByteSet) :
    (∀ res, parseBracketStep pat idx false j empty bs = .inl res →
      ∃ res', parseBracketStep pat idx true j empty bs = .inl res' ∧
        res'.1.2 = res.1.2 ∧ res'.2 = res.2 ∧
        (res.1.2 = true → res'.1.1 = bsetInvertSpec res.1.1)) ∧
    (∀ nxt, parseBracketStep pat idx false j empty bs = .inr nxt →
      parseBracketStep pat idx true j empty bs = .inr nxt) := by
  unfold parseBracketStep
  by_cases hlt : j < pat.size
  · simp only [hlt, dite_true]
    by_cases hcl : (pat[j]'hlt == (93 : U8) && !empty) = true
    · simp only [hcl, ite_true, ite_false]
      exact ⟨fun res h => by cases h; exact ⟨_, rfl, rfl, rfl, fun _ => rfl⟩, fun nxt h => by cases h⟩
    · simp only [hcl, ite_false]
      exact ⟨fun res h => ⟨res, h, rfl, rfl, fun hok => by
        exfalso
        have hinv := (parseBracketStep_inl_invariants pat idx false j empty bs res (by
          unfold parseBracketStep; simp only [hlt, dite_true, hcl, ite_false]; exact h))
        -- impossible: non-closing inl always has ok = false
        unfold parseBracketStep at *
        have hfalse : res.1.2 = false := by
          -- check directly: every inl branch after hcl=false returns ok=false
          by_cases hbs : (pat[j]'hlt == (92 : U8)) = true
          · simp only [hbs, ite_true] at h
            by_cases h1 : j + 1 < pat.size
            · simp only [h1, dite_true] at h
              by_cases hsh : isShorthandEsc (pat[j + 1]'h1) = true
              · simp only [hsh, ite_true] at h; cases h
              · simp only [hsh, ite_false] at h
                by_cases hesc : (!isEscapedLitSpec (pat[j + 1]'h1)) = true
                · simp only [hesc, ite_true] at h; cases h; rfl
                · simp only [hesc, ite_false] at h
                  by_cases h2 : j + 2 + 1 < pat.size
                  · simp only [h2, dite_true] at h
                    by_cases hrng : (pat[j + 2]'(by omega) == (45 : U8) && pat[j + 2 + 1]'h2 != (93 : U8)) = true
                    · simp only [hrng, ite_true] at h
                      by_cases hb2bs : (pat[j + 2 + 1]'h2 == (92 : U8)) = true
                      · simp only [hb2bs, ite_true] at h
                        by_cases h3 : j + 2 + 1 + 1 < pat.size
                        · simp only [h3, dite_true] at h
                          by_cases hesc2 : (!isEscapedLitSpec (pat[j + 2 + 1 + 1]'h3)) = true
                          · simp only [hesc2, ite_true] at h; cases h; rfl
                          · simp only [hesc2, ite_false] at h
                            by_cases hgt : pat[j + 1]'h1 > pat[j + 2 + 1 + 1]'h3
                            · simp only [hgt, ite_true] at h; cases h; rfl
                            · simp only [hgt, ite_false] at h; cases h
                        · simp only [h3, dite_false] at h; cases h; rfl
                      · simp only [hb2bs, Bool.false_eq_true, ite_false] at h
                        by_cases hgt : pat[j + 1]'h1 > pat[j + 2 + 1]'h2
                        · simp only [hgt, ite_true] at h; cases h; rfl
                        · simp only [hgt, ite_false] at h; cases h
                    · simp only [hrng, ite_false] at h; cases h
                  · simp only [h2, dite_false] at h; cases h
            · simp only [h1, dite_false] at h; cases h; rfl
          · simp only [hbs, ite_false] at h
            by_cases h2 : j + 1 + 1 < pat.size
            · simp only [h2, dite_true] at h
              by_cases hrng : (pat[j + 1]'(by omega) == (45 : U8) && pat[j + 1 + 1]'h2 != (93 : U8)) = true
              · simp only [hrng, ite_true] at h
                by_cases hb2bs : (pat[j + 1 + 1]'h2 == (92 : U8)) = true
                · simp only [hb2bs, ite_true] at h
                  by_cases h3 : j + 1 + 1 + 1 < pat.size
                  · simp only [h3, dite_true] at h
                    by_cases hesc2 : (!isEscapedLitSpec (pat[j + 1 + 1 + 1]'h3)) = true
                    · simp only [hesc2, ite_true] at h; cases h; rfl
                    · simp only [hesc2, ite_false] at h
                      by_cases hgt : pat[j]'hlt > pat[j + 1 + 1 + 1]'h3
                      · simp only [hgt, ite_true] at h; cases h; rfl
                      · simp only [hgt, ite_false] at h; cases h
                  · simp only [h3, dite_false] at h; cases h; rfl
                · simp only [hb2bs, Bool.false_eq_true, ite_false] at h
                  by_cases hgt : pat[j]'hlt > pat[j + 1 + 1]'h2
                  · simp only [hgt, ite_true] at h; cases h; rfl
                  · simp only [hgt, ite_false] at h; cases h
              · simp only [hrng, ite_false] at h; cases h
            · simp only [h2, dite_false] at h; cases h
        rw [hfalse] at hok; cases hok⟩, fun nxt h => h⟩
  · simp only [hlt, dite_false]
    exact ⟨fun res h => by cases h; exact ⟨_, rfl, rfl, rfl, fun hc => by cases hc⟩, fun nxt h => by cases h⟩

private theorem parseBracketLoopGo_neg_duality
    (pat : OdinString) (idx : I64) (rem : Nat) :
    ∀ (j : Nat) (empty : Bool) (bs : ByteSet),
      let rPos := parseBracketLoopGo pat idx false j empty bs rem
      let rNeg := parseBracketLoopGo pat idx true j empty bs rem
      rNeg.1.2 = rPos.1.2 ∧
      rNeg.2 = rPos.2 ∧
      (rPos.1.2 = true → rNeg.1.1 = bsetInvertSpec rPos.1.1) := by
  induction rem with
  | zero => intro j empty bs; simp only [parseBracketLoopGo.eq_1, true_and]; intro h; cases h
  | succ rem' ih =>
    intro j empty bs
    dsimp only
    rw [parseBracketLoopGo.eq_2, parseBracketLoopGo.eq_2]
    have hstep := parseBracketStep_neg_duality pat idx j empty bs
    cases hst : parseBracketStep pat idx false j empty bs with
    | inl res =>
      rcases hstep.1 res hst with ⟨res', hst', h1, h2, h3⟩
      rw [hst']; exact ⟨h1, h2, h3⟩
    | inr nxt =>
      rw [hstep.2 nxt hst]
      exact ih nxt.1 false nxt.2

private theorem parseBracketLoopSpec_neg_duality
    (pat : OdinString) (idx : I64) (j : Nat) (empty : Bool) (bs : ByteSet) :
    let rPos := parseBracketLoopSpec pat idx false j empty bs
    let rNeg := parseBracketLoopSpec pat idx true j empty bs
    rNeg.1.2 = rPos.1.2 ∧
    rNeg.2 = rPos.2 ∧
    (rPos.1.2 = true → rNeg.1.1 = bsetInvertSpec rPos.1.1) :=
  parseBracketLoopGo_neg_duality pat idx (pat.size - j) j empty bs

private theorem parseBracketStep_shift
    (pat1 pat2 : OdinString) (idx1 idx2 : I64) (neg : Bool)
    (j1 j2 : Nat) (empty : Bool) (bs : ByteSet)
    (hrem : pat1.size - j1 = pat2.size - j2)
    (heq : ∀ (k : Nat) (h1 : j1 + k < pat1.size) (h2 : j2 + k < pat2.size),
      pat1[j1 + k]'h1 = pat2[j2 + k]'h2) :
    (∀ res1, parseBracketStep pat1 idx1 neg j1 empty bs = .inl res1 →
      ∃ res2, parseBracketStep pat2 idx2 neg j2 empty bs = .inl res2 ∧ res1.1 = res2.1) ∧
    (∀ j1' bs', parseBracketStep pat1 idx1 neg j1 empty bs = .inr (j1', bs') →
      ∃ d : Nat, j1' = j1 + d ∧ parseBracketStep pat2 idx2 neg j2 empty bs = .inr (j2 + d, bs')) := by
  unfold parseBracketStep
  by_cases hlt1 : j1 < pat1.size
  · have hlt2 : j2 < pat2.size := by omega
    have hb0 : pat1[j1]'hlt1 = pat2[j2]'hlt2 := heq 0 hlt1 hlt2
    simp only [hlt1, hlt2, dite_true, hb0]
    by_cases hcl : (pat2[j2]'hlt2 == (93 : U8) && !empty) = true
    · simp only [hcl, ite_true]
      exact ⟨fun r h => (by cases h; exact ⟨_, rfl, rfl⟩), fun _ _ h => (by cases h)⟩
    · simp only [hcl, ite_false]
      by_cases hbs : (pat2[j2]'hlt2 == (92 : U8)) = true
      · simp only [hbs, ite_true]
        by_cases h1 : j1 + 1 < pat1.size
        · have h1' : j2 + 1 < pat2.size := by omega
          have hb1 : pat1[j1 + 1]'h1 = pat2[j2 + 1]'h1' := heq 1 h1 h1'
          simp only [h1, h1', dite_true, hb1]
          by_cases hsh : isShorthandEsc (pat2[j2 + 1]'h1') = true
          · simp only [hsh, ite_true]
            exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h; exact ⟨2, rfl, rfl⟩)⟩
          · simp only [hsh, ite_false]
            by_cases hesc : (!isEscapedLitSpec (pat2[j2 + 1]'h1')) = true
            · simp only [hesc, ite_true]
              exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl⟩), fun _ _ h => (by cases h)⟩
            · simp only [hesc, ite_false]
              by_cases h2 : j1 + 2 + 1 < pat1.size
              · have h2' : j2 + 2 + 1 < pat2.size := by omega
                have hb2 : pat1[j1 + 2]'(by omega) = pat2[j2 + 2]'(by omega) := heq 2 (by omega) (by omega)
                have hb3 : pat1[j1 + 2 + 1]'h2 = pat2[j2 + 2 + 1]'h2' := heq 3 h2 h2'
                simp only [h2, h2', dite_true, hb2, hb3]
                by_cases hrng : (pat2[j2 + 2]'(by omega) == (45 : U8) && pat2[j2 + 2 + 1]'h2' != (93 : U8)) = true
                · simp only [hrng, ite_true]
                  by_cases hb2bs : (pat2[j2 + 2 + 1]'h2' == (92 : U8)) = true
                  · simp only [hb2bs, ite_true]
                    by_cases h3 : j1 + 2 + 1 + 1 < pat1.size
                    · have h3' : j2 + 2 + 1 + 1 < pat2.size := by omega
                      have hb4 : pat1[j1 + 2 + 1 + 1]'h3 = pat2[j2 + 2 + 1 + 1]'h3' := heq 4 h3 h3'
                      simp only [h3, h3', dite_true, hb4]
                      by_cases hesc2 : (!isEscapedLitSpec (pat2[j2 + 2 + 1 + 1]'h3')) = true
                      · simp only [hesc2, ite_true]
                        exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl⟩), fun _ _ h => (by cases h)⟩
                      · simp only [hesc2, ite_false]
                        by_cases hgt : pat2[j2 + 1]'h1' > pat2[j2 + 2 + 1 + 1]'h3'
                        · simp only [hgt, ite_true]
                          exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl⟩), fun _ _ h => (by cases h)⟩
                        · simp only [hgt, ite_false]
                          exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h; exact ⟨5, rfl, rfl⟩)⟩
                    · have h3' : ¬ (j2 + 2 + 1 + 1 < pat2.size) := by omega
                      simp only [h3, h3', dite_false]
                      exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl⟩), fun _ _ h => (by cases h)⟩
                  · simp only [hb2bs, Bool.false_eq_true, ite_false]
                    by_cases hgt : pat2[j2 + 1]'h1' > pat2[j2 + 2 + 1]'h2'
                    · simp only [hgt, ite_true]
                      exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl⟩), fun _ _ h => (by cases h)⟩
                    · simp only [hgt, ite_false]
                      exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h; exact ⟨4, rfl, rfl⟩)⟩
                · simp only [hrng, ite_false]
                  exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h; exact ⟨2, rfl, rfl⟩)⟩
              · have h2' : ¬ (j2 + 2 + 1 < pat2.size) := by omega
                simp only [h2, h2', dite_false]
                exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h; exact ⟨2, rfl, rfl⟩)⟩
        · have h1' : ¬ (j2 + 1 < pat2.size) := by omega
          simp only [h1, h1', dite_false]
          exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl⟩), fun _ _ h => (by cases h)⟩
      · simp only [hbs, ite_false]
        by_cases h2 : j1 + 1 + 1 < pat1.size
        · have h2' : j2 + 1 + 1 < pat2.size := by omega
          have hb1 : pat1[j1 + 1]'(by omega) = pat2[j2 + 1]'(by omega) := heq 1 (by omega) (by omega)
          have hb2 : pat1[j1 + 1 + 1]'h2 = pat2[j2 + 1 + 1]'h2' := heq 2 h2 h2'
          simp only [h2, h2', dite_true, hb1, hb2]
          by_cases hrng : (pat2[j2 + 1]'(by omega) == (45 : U8) && pat2[j2 + 1 + 1]'h2' != (93 : U8)) = true
          · simp only [hrng, ite_true]
            by_cases hb2bs : (pat2[j2 + 1 + 1]'h2' == (92 : U8)) = true
            · simp only [hb2bs, ite_true]
              by_cases h3 : j1 + 1 + 1 + 1 < pat1.size
              · have h3' : j2 + 1 + 1 + 1 < pat2.size := by omega
                have hb3 : pat1[j1 + 1 + 1 + 1]'h3 = pat2[j2 + 1 + 1 + 1]'h3' := heq 3 h3 h3'
                simp only [h3, h3', dite_true, hb3]
                by_cases hesc2 : (!isEscapedLitSpec (pat2[j2 + 1 + 1 + 1]'h3')) = true
                · simp only [hesc2, ite_true]
                  exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl⟩), fun _ _ h => (by cases h)⟩
                · simp only [hesc2, ite_false]
                  by_cases hgt : pat2[j2]'hlt2 > pat2[j2 + 1 + 1 + 1]'h3'
                  · simp only [hgt, ite_true]
                    exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl⟩), fun _ _ h => (by cases h)⟩
                  · simp only [hgt, ite_false]
                    exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h; exact ⟨4, rfl, rfl⟩)⟩
              · have h3' : ¬ (j2 + 1 + 1 + 1 < pat2.size) := by omega
                simp only [h3, h3', dite_false]
                exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl⟩), fun _ _ h => (by cases h)⟩
            · simp only [hb2bs, Bool.false_eq_true, ite_false]
              by_cases hgt : pat2[j2]'hlt2 > pat2[j2 + 1 + 1]'h2'
              · simp only [hgt, ite_true]
                exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl⟩), fun _ _ h => (by cases h)⟩
              · simp only [hgt, ite_false]
                exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h; exact ⟨3, rfl, rfl⟩)⟩
          · simp only [hrng, ite_false]
            exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h; exact ⟨1, rfl, rfl⟩)⟩
        · have h2' : ¬ (j2 + 1 + 1 < pat2.size) := by omega
          simp only [h2, h2', dite_false]
          exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h; exact ⟨1, rfl, rfl⟩)⟩
  · have hlt2 : ¬ (j2 < pat2.size) := by omega
    simp only [hlt1, hlt2, dite_false]
    exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl⟩), fun _ _ h => (by cases h)⟩

private theorem parseBracketLoopGo_shift
    (pat1 pat2 : OdinString) (idx1 idx2 : I64) (neg : Bool) (rem : Nat) :
    ∀ (j1 j2 : Nat) (empty : Bool) (bs : ByteSet),
      pat1.size - j1 = pat2.size - j2 →
      (∀ (k : Nat) (h1 : j1 + k < pat1.size) (h2 : j2 + k < pat2.size),
        pat1[j1 + k]'h1 = pat2[j2 + k]'h2) →
      (parseBracketLoopGo pat1 idx1 neg j1 empty bs rem).1 =
        (parseBracketLoopGo pat2 idx2 neg j2 empty bs rem).1 := by
  induction rem with
  | zero => intro j1 j2 empty bs _ _; rfl
  | succ rem' ih =>
    intro j1 j2 empty bs hrem heq
    rw [parseBracketLoopGo.eq_2, parseBracketLoopGo.eq_2]
    have hstep := parseBracketStep_shift pat1 pat2 idx1 idx2 neg j1 j2 empty bs hrem heq
    cases hst : parseBracketStep pat1 idx1 neg j1 empty bs with
    | inl res1 =>
      rcases hstep.1 res1 hst with ⟨res2, hst2, hres⟩
      rw [hst2]; exact hres
    | inr nxt =>
      rcases nxt with ⟨j1', bs'⟩
      rcases hstep.2 j1' bs' hst with ⟨d, rfl, hst2⟩
      rw [hst2]
      exact ih (j1 + d) (j2 + d) false bs' (by omega)
        (fun k hk1 hk2 => by
          have hk1' : j1 + (d + k) < pat1.size := by omega
          have hk2' : j2 + (d + k) < pat2.size := by omega
          have hdk := heq (d + k) hk1' hk2'
          rw [array_get_congr pat1 hk1 hk1' (by omega),
              array_get_congr pat2 hk2 hk2' (by omega)]
          exact hdk)

private theorem parseBracketLoopSpec_shift
    (pat1 pat2 : OdinString) (idx1 idx2 : I64) (neg : Bool)
    (j1 j2 : Nat) (empty : Bool) (bs : ByteSet)
    (hrem : pat1.size - j1 = pat2.size - j2)
    (heq : ∀ (k : Nat) (h1 : j1 + k < pat1.size) (h2 : j2 + k < pat2.size),
      pat1[j1 + k]'h1 = pat2[j2 + k]'h2) :
    (parseBracketLoopSpec pat1 idx1 neg j1 empty bs).1 =
      (parseBracketLoopSpec pat2 idx2 neg j2 empty bs).1 := by
  unfold parseBracketLoopSpec
  rw [hrem]
  exact parseBracketLoopGo_shift pat1 pat2 idx1 idx2 neg (pat2.size - j2) j1 j2 empty bs hrem heq

/-- Theorem 23: Negation duality of `parse_bracket_class`: for any non-caret-leading body `body`,
    parsing `"[^" ++ body` succeeds iff `"[" ++ body` succeeds, and produces the exact bitwise complement `bsetInvertSpec bs`! -/
theorem parse_bracket_class_negation_duality
    (body : OdinString) (hne : ∀ h : 0 < body.size, body[0]'h ≠ (94 : U8)) :
    let pos := parseBracketClassSpec (#[(91 : U8)] ++ body) (0 : I64)
    let neg := parseBracketClassSpec (#[(91 : U8), (94 : U8)] ++ body) (0 : I64)
    neg.1.2 = pos.1.2 ∧
    (pos.1.2 = true → neg.1.1 = bsetInvertSpec pos.1.1) := by
  have hpos_eq : (parseBracketClassSpec (#[(91 : U8)] ++ body) (0 : I64)).1 =
      (parseBracketLoopSpec (#[(91 : U8)] ++ body) (0 : I64) false 1 true emptyByteSet).1 := by
    unfold parseBracketClassSpec
    have h0 : 0 < (#[(91 : U8)] ++ body).size := by simp; omega
    simp only [show ((0 : I64).toInt.toNat = 0) by rfl, h0, dite_true,
      show (#[(91 : U8)] ++ body)[0]'h0 = (91 : U8) by simp, bne_self_eq_false,
      Bool.false_eq_true, ite_false]
    by_cases h1 : 1 < (#[(91 : U8)] ++ body).size
    · have h0b : 0 < body.size := by simp at h1; omega
      have hget1 : (#[(91 : U8)] ++ body)[1]'h1 = body[0]'h0b := by simp
      have hnc : (body[0]'h0b == (94 : U8)) = false := beq_false_of_ne (hne h0b)
      simp only [h1, dite_true, hget1, hnc, Bool.false_eq_true, ite_false]
    · simp only [h1, dite_false]
  have hneg_eq : (parseBracketClassSpec (#[(91 : U8), (94 : U8)] ++ body) (0 : I64)).1 =
      (parseBracketLoopSpec (#[(91 : U8), (94 : U8)] ++ body) (0 : I64) true 2 true emptyByteSet).1 := by
    unfold parseBracketClassSpec
    have h0 : 0 < (#[(91 : U8), (94 : U8)] ++ body).size := by simp; omega
    have h1 : 1 < (#[(91 : U8), (94 : U8)] ++ body).size := by simp; omega
    have hg0 : (#[(91 : U8), (94 : U8)] ++ body)[0]'h0 = (91 : U8) := by simp
    have hg1 : (#[(91 : U8), (94 : U8)] ++ body)[1]'h1 = (94 : U8) := by simp
    simp only [show ((0 : I64).toInt.toNat = 0) by rfl, h0, h1, dite_true, hg0, hg1,
      bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
  have hshift := parseBracketLoopSpec_shift
    (#[(91 : U8)] ++ body) (#[(91 : U8), (94 : U8)] ++ body)
    (0 : I64) (0 : I64) false 1 2 true emptyByteSet
    (by simp)
    (fun k hk1 hk2 => by
      have hk' : k < body.size := by simp at hk1; omega
      simp [Array.getElem_append_right, hk'])
  have hdual := parseBracketLoopSpec_neg_duality
    (#[(91 : U8), (94 : U8)] ++ body) (0 : I64) 2 true emptyByteSet
  dsimp only at hdual ⊢
  rw [hpos_eq, hneg_eq, hshift]
  exact ⟨hdual.1, hdual.2.2⟩

/-- Theorem 24: Concrete valid bracket classes `[a-z]`, `[^0-9]`, `[\d_]`, `[]a]`, `[^]]`, `[a-]`, and `[\--0]`. -/
theorem parse_bracket_class_valid_classes :
    (parse_bracket_class 16 wClsAz (some 0) =
      .ok ((bsetSetRangeSpec emptyByteSet 97 122, true), some 5)) ∧
    (parse_bracket_class 16 wClsNegDigits (some 0) =
      .ok ((bsetInvertSpec digitByteSet, true), some 6)) ∧
    (parse_bracket_class 16 wClsShorthand (some 0) =
      .ok ((bsetSetSpec digitByteSet (95 : U8), true), some 5)) ∧
    (parse_bracket_class 16 wClsLeadingRbrack (some 0) =
      .ok ((bsetSetSpec (bsetSetSpec emptyByteSet (93 : U8)) (97 : U8), true), some 4)) ∧
    (parse_bracket_class 16 wClsNegRbrack (some 0) =
      .ok ((bsetInvertSpec (bsetSetSpec emptyByteSet (93 : U8)), true), some 4)) ∧
    (parse_bracket_class 16 wClsTrailingDash (some 0) =
      .ok ((bsetSetSpec (bsetSetSpec emptyByteSet (97 : U8)) (45 : U8), true), some 4)) ∧
    (parse_bracket_class 16 wClsEscRange (some 0) =
      .ok ((bsetSetRangeSpec emptyByteSet 45 48, true), some 6)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [parse_bracket_class_exact _ _ _ (by decide) (by decide) (by decide) (by decide)]; decide)

/-- Theorem 25: `parse_bracket_class` rejects inverted ranges (`[z-a]`, `[\--+]`), unclosed classes (`[abc`, `[^]`, `[]`), trailing backslash (`[a\`), unsupported escapes (`[\n]`), and shorthand range endpoint (`[a-\d]`). -/
theorem parse_bracket_class_rejects_malformed :
    ((parseBracketClassSpec wClsInvZa 0).1.2 = false ∧ (parseBracketClassSpec wClsInvZa 0).2 = some 0) ∧
    ((parseBracketClassSpec wClsInvEsc 0).1.2 = false ∧ (parseBracketClassSpec wClsInvEsc 0).2 = some 0) ∧
    ((parseBracketClassSpec wClsUnclosed 0).1.2 = false ∧ (parseBracketClassSpec wClsUnclosed 0).2 = some 0) ∧
    ((parseBracketClassSpec wClsNegEmptyUnclosed 0).1.2 = false ∧ (parseBracketClassSpec wClsNegEmptyUnclosed 0).2 = some 0) ∧
    ((parseBracketClassSpec wClsEmptyUnclosed 0).1.2 = false ∧ (parseBracketClassSpec wClsEmptyUnclosed 0).2 = some 0) ∧
    ((parseBracketClassSpec wClsTrailBackslash 0).1.2 = false ∧ (parseBracketClassSpec wClsTrailBackslash 0).2 = some 0) ∧
    ((parseBracketClassSpec wClsBadEscNewline 0).1.2 = false ∧ (parseBracketClassSpec wClsBadEscNewline 0).2 = some 0) ∧
    ((parseBracketClassSpec wClsBadRangeShorthand 0).1.2 = false ∧ (parseBracketClassSpec wClsBadRangeShorthand 0).2 = some 0) := by
  decide

/-- Theorem 26: Real bugs in `parse_bracket_class`:
    (1) Negative `idx^ < 0` panics with OOB UB;
    (2) Nil `idx = none` traps nil pointer dereference UB;
    (3) Dirty partial `bs` leak on error: `[a-z9-0]` and `[ab\` return `ok = false` with non-zero partial `bs` containing already-parsed bits (`'a'`, `'b'`, etc.) instead of `emptyByteSet`;
    (4) Shorthand followed by `-` (`[\d-z]`) silently accepts `'-'` and `'z'` as literals rather than rejecting an invalid range. -/
theorem parse_bracket_class_real_bugs :
    (∀ fuel pat (idx : I64), idx.toInt < 0 → (pat.size : Int) ≤ i64MaxInt →
      parse_bracket_class fuel pat (some idx) = .ub "slice index negative") ∧
    (∀ fuel pat, parse_bracket_class fuel pat none = .ub "nil pointer dereference") ∧
    (parse_bracket_class 16 wClsBugDirtyInverted (some 0) =
      .ok ((bsetSetRangeSpec emptyByteSet 97 122, false), some 0) ∧
     bsetSetRangeSpec emptyByteSet 97 122 ≠ emptyByteSet) ∧
    (parse_bracket_class 16 wClsBugDirtyTrailBs (some 0) =
      .ok ((bsetSetSpec (bsetSetSpec emptyByteSet (97 : U8)) (98 : U8), false), some 0) ∧
     bsetSetSpec (bsetSetSpec emptyByteSet (97 : U8)) (98 : U8) ≠ emptyByteSet) ∧
    (parse_bracket_class 16 wClsBugShorthandDash (some 0) =
      .ok ((bsetSetSpec (bsetSetSpec digitByteSet (45 : U8)) (122 : U8), true), some 6)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro fuel pat idx hneg hs
    have hlen : sliceLen pat = .ok (Int64.ofInt pat.size) := sliceLen_ok pat hs
    have hsz : (Int64.ofInt (pat.size : Int)).toInt = pat.size := int64_toInt_ofInt_nonneg hs
    have hnotge : ¬ (idx ≥ Int64.ofInt pat.size) := by
      rw [ge_iff_le, int64_le_iff_toInt, hsz]; omega
    unfold parse_bracket_class
    simp [derefMut, hlen, hnotge, sliceGet, hneg, res_bind_ok, res_bind_ub, res_pure_eq]
  · intro fuel pat
    unfold parse_bracket_class
    simp [derefMut, res_bind_ok, res_bind_ub, res_pure_eq]
  · constructor
    · rw [parse_bracket_class_exact _ _ _ (by decide) (by decide) (by decide) (by decide)]; decide
    · decide
  · constructor
    · rw [parse_bracket_class_exact _ _ _ (by decide) (by decide) (by decide) (by decide)]; decide
    · decide
  · rw [parse_bracket_class_exact _ _ _ (by decide) (by decide) (by decide) (by decide)]; decide

/-! ### Section 6: Replacement Templates (`re_write_repl_caps`, `re_write_repl`, `full_match_repl`, Theorems 27–32) -/

private theorem replCapsLoopGo_eq_of_ge (repl s : OdinString) (caps : OdinSlice (Vector I64 2))
    (nCaps : I64) (r1 r2 : Nat) :
    ∀ (i : Nat) (acc : OdinString),
      repl.size - i ≤ r1 → repl.size - i ≤ r2 →
      replCapsLoopGo repl s caps nCaps i acc r1 =
        replCapsLoopGo repl s caps nCaps i acc r2 := by
  induction r1 generalizing r2 with
  | zero =>
    intro i acc h1 h2
    have hnlt : ¬ (i < repl.size) := by omega
    cases r2 with
    | zero => rfl
    | succ r2' => dsimp only [replCapsLoopGo]; simp only [hnlt, dite_false]
  | succ r1' ih =>
    intro i acc h1 h2
    cases r2 with
    | zero =>
      have hnlt : ¬ (i < repl.size) := by omega
      dsimp only [replCapsLoopGo]; simp only [hnlt, dite_false]
    | succ r2' =>
      dsimp only [replCapsLoopGo]
      split
      · split
        · split
          · exact ih r2' _ _ (by omega) (by omega)
          · split
            · exact ih r2' _ _ (by omega) (by omega)
            · exact ih r2' _ _ (by omega) (by omega)
        · exact ih r2' _ _ (by omega) (by omega)
      · rfl

private theorem replCapsLoopSpec_unfold (repl s : OdinString) (caps : OdinSlice (Vector I64 2))
    (nCaps : I64) (i : Nat) (acc : OdinString) :
    replCapsLoopSpec repl s caps nCaps i acc =
      if h : i < repl.size then
        let ci := repl[i]'h
        if h1 : (ci == 92 || ci == 36) ∧ i + 1 < repl.size then
          let nx := repl[i + 1]'h1.2
          if (48 : U8) ≤ nx && nx ≤ (57 : U8) then
            let gid := (nx - (48 : U8)).toNat
            let acc' :=
              if hg : (gid : Int) < nCaps.toInt ∧ gid < caps.size then
                acc ++ capSliceSpec s (caps[gid]'hg.2)
              else
                acc
            replCapsLoopSpec repl s caps nCaps (i + 2) acc'
          else if ci == 92 && nx == 92 then
            replCapsLoopSpec repl s caps nCaps (i + 2) (acc.push 92)
          else
            replCapsLoopSpec repl s caps nCaps (i + 1) (acc.push ci)
        else
          replCapsLoopSpec repl s caps nCaps (i + 1) (acc.push ci)
      else
        acc := by
  unfold replCapsLoopSpec
  by_cases hlt : i < repl.size
  · have hrem : repl.size - i = (repl.size - i - 1) + 1 := by omega
    conv => lhs; rw [hrem]
    dsimp only [replCapsLoopGo]
    simp only [hlt, dite_true]
    split
    · split
      · exact replCapsLoopGo_eq_of_ge repl s caps nCaps _ _ _ _ (by omega) (Nat.le_refl _)
      · split
        · exact replCapsLoopGo_eq_of_ge repl s caps nCaps _ _ _ _ (by omega) (Nat.le_refl _)
        · exact replCapsLoopGo_eq_of_ge repl s caps nCaps _ _ _ _ (by omega) (Nat.le_refl _)
    · exact replCapsLoopGo_eq_of_ge repl s caps nCaps _ _ _ _ (by omega) (Nat.le_refl _)
  · have hrem : repl.size - i = 0 := by omega
    rw [hrem]
    dsimp only [replCapsLoopGo]
    simp only [hlt, dite_false]

private theorem replGroupsLoopGo_eq_of_ge (repl : OdinString) (groups : OdinSlice OdinString)
    (r1 r2 : Nat) :
    ∀ (i : Nat) (acc : OdinString),
      repl.size - i ≤ r1 → repl.size - i ≤ r2 →
      replGroupsLoopGo repl groups i acc r1 =
        replGroupsLoopGo repl groups i acc r2 := by
  induction r1 generalizing r2 with
  | zero =>
    intro i acc h1 h2
    have hnlt : ¬ (i < repl.size) := by omega
    cases r2 with
    | zero => rfl
    | succ r2' => dsimp only [replGroupsLoopGo]; simp only [hnlt, dite_false]
  | succ r1' ih =>
    intro i acc h1 h2
    cases r2 with
    | zero =>
      have hnlt : ¬ (i < repl.size) := by omega
      dsimp only [replGroupsLoopGo]; simp only [hnlt, dite_false]
    | succ r2' =>
      dsimp only [replGroupsLoopGo]
      split
      · split
        · split
          · exact ih r2' _ _ (by omega) (by omega)
          · split
            · exact ih r2' _ _ (by omega) (by omega)
            · exact ih r2' _ _ (by omega) (by omega)
        · exact ih r2' _ _ (by omega) (by omega)
      · rfl

private theorem replGroupsLoopSpec_unfold (repl : OdinString) (groups : OdinSlice OdinString)
    (i : Nat) (acc : OdinString) :
    replGroupsLoopSpec repl groups i acc =
      if h : i < repl.size then
        let ci := repl[i]'h
        if h1 : (ci == 92 || ci == 36) ∧ i + 1 < repl.size then
          let nx := repl[i + 1]'h1.2
          if (48 : U8) ≤ nx && nx ≤ (57 : U8) then
            let gid := (nx - (48 : U8)).toNat
            let acc' :=
              if hg : gid < groups.size then
                acc ++ groups[gid]'hg
              else
                acc
            replGroupsLoopSpec repl groups (i + 2) acc'
          else if ci == 92 && nx == 92 then
            replGroupsLoopSpec repl groups (i + 2) (acc.push 92)
          else
            replGroupsLoopSpec repl groups (i + 1) (acc.push ci)
        else
          replGroupsLoopSpec repl groups (i + 1) (acc.push ci)
      else
        acc := by
  unfold replGroupsLoopSpec
  by_cases hlt : i < repl.size
  · have hrem : repl.size - i = (repl.size - i - 1) + 1 := by omega
    conv => lhs; rw [hrem]
    dsimp only [replGroupsLoopGo]
    simp only [hlt, dite_true]
    split
    · split
      · exact replGroupsLoopGo_eq_of_ge repl groups _ _ _ _ (by omega) (Nat.le_refl _)
      · split
        · exact replGroupsLoopGo_eq_of_ge repl groups _ _ _ _ (by omega) (Nat.le_refl _)
        · exact replGroupsLoopGo_eq_of_ge repl groups _ _ _ _ (by omega) (Nat.le_refl _)
    · exact replGroupsLoopGo_eq_of_ge repl groups _ _ _ _ (by omega) (Nat.le_refl _)
  · have hrem : repl.size - i = 0 := by omega
    rw [hrem]
    dsimp only [replGroupsLoopGo]
    simp only [hlt, dite_false]

private theorem replCapsLoopGo_append (repl s : OdinString) (caps : OdinSlice (Vector I64 2))
    (nCaps : I64) (rem : Nat) :
    ∀ (i : Nat) (pref acc : OdinString),
      replCapsLoopGo repl s caps nCaps i (pref ++ acc) rem =
        pref ++ replCapsLoopGo repl s caps nCaps i acc rem := by
  induction rem with
  | zero => intro i pref acc; rfl
  | succ rem' ih =>
    intro i pref acc
    dsimp only [replCapsLoopGo]
    split
    · split
      · split
        · split
          · rw [Array.append_assoc]
            exact ih (i + 2) pref _
          · exact ih (i + 2) pref acc
        · split
          · rw [Array.push_append]
            exact ih (i + 2) pref (acc.push 92)
          · rw [Array.push_append]
            exact ih (i + 1) pref (acc.push _)
      · rw [Array.push_append]
        exact ih (i + 1) pref (acc.push _)
    · rfl

private theorem replCapsLoopSpec_append (repl s : OdinString) (caps : OdinSlice (Vector I64 2))
    (nCaps : I64) (i : Nat) (pref acc : OdinString) :
    replCapsLoopSpec repl s caps nCaps i (pref ++ acc) =
      pref ++ replCapsLoopSpec repl s caps nCaps i acc :=
  replCapsLoopGo_append repl s caps nCaps (repl.size - i) i pref acc

private theorem replGroupsLoopGo_append (repl : OdinString) (groups : OdinSlice OdinString)
    (rem : Nat) :
    ∀ (i : Nat) (pref acc : OdinString),
      replGroupsLoopGo repl groups i (pref ++ acc) rem =
        pref ++ replGroupsLoopGo repl groups i acc rem := by
  induction rem with
  | zero => intro i pref acc; rfl
  | succ rem' ih =>
    intro i pref acc
    dsimp only [replGroupsLoopGo]
    split
    · split
      · split
        · split
          · rw [Array.append_assoc]
            exact ih (i + 2) pref _
          · exact ih (i + 2) pref acc
        · split
          · rw [Array.push_append]
            exact ih (i + 2) pref (acc.push 92)
          · rw [Array.push_append]
            exact ih (i + 1) pref (acc.push _)
      · rw [Array.push_append]
        exact ih (i + 1) pref (acc.push _)
    · rfl

private theorem replGroupsLoopSpec_append (repl : OdinString) (groups : OdinSlice OdinString)
    (i : Nat) (pref acc : OdinString) :
    replGroupsLoopSpec repl groups i (pref ++ acc) =
      pref ++ replGroupsLoopSpec repl groups i acc :=
  replGroupsLoopGo_append repl groups (repl.size - i) i pref acc

private theorem odinMinI64_toInt (a b : I64) :
    (odinMinI64 a b).toInt = min a.toInt b.toInt := by
  unfold odinMinI64
  by_cases h : a ≤ b
  · have hi : a.toInt ≤ b.toInt := int64_le_iff_toInt.mp h
    simp only [h, ite_true]; omega
  · have hi : ¬ (a.toInt ≤ b.toInt) := fun h1 => h (int64_le_iff_toInt.mpr h1)
    simp only [h, ite_false]; omega

private theorem cap_write_step_cont_eq (s : OdinString) (hs : (s.size : Int) ≤ i64MaxInt)
    (acc : OdinString) (p : Vector I64 2) (i2 n : I64) :
    (do
      if (← (if (← (if ((← fixedGetI64 p 0) >= (0 : I64)) then (do pure (decide ((← fixedGetI64 p 1) >= (← fixedGetI64 p 0)))) else pure false)) then (do pure (decide ((← fixedGetI64 p 1) <= (← sliceLen s)))) else pure false)) then do
        let sb ← derefMut (some acc)
        pure (LoopStep.cont (ρ := Option OdinString) (some (sb ++ (← sliceSub s (← fixedGetI64 p 0) (← fixedGetI64 p 1))), i2, n))
      else
        pure (LoopStep.cont (ρ := Option OdinString) (some acc, i2, n))) =
    .ok (LoopStep.cont (ρ := Option OdinString) (some (acc ++ capSliceSpec s p), i2, n)) := by
  have hlen : sliceLen s = .ok (Int64.ofInt s.size) := sliceLen_ok s hs
  have hsz : (Int64.ofInt (s.size : Int)).toInt = s.size := int64_toInt_ofInt_nonneg hs
  have h0 : fixedGetI64 p (0 : I64) = .ok p[0] := by unfold fixedGetI64; simp
  have h1 : fixedGetI64 p (1 : I64) = .ok p[1] := by unfold fixedGetI64; simp
  simp only [h0, h1, hlen, derefMut, res_bind_ok, res_bind_ub, res_pure_eq]
  unfold capSliceSpec
  dsimp only
  by_cases hvalid : (0 : Int) ≤ p[0].toInt ∧ p[0].toInt ≤ p[1].toInt ∧ p[1].toInt ≤ s.size
  · have hc1 : p[0] ≥ (0 : I64) := by rw [ge_iff_le, int64_le_iff_toInt]; exact hvalid.1
    have hc2 : p[1] ≥ p[0] := by rw [ge_iff_le, int64_le_iff_toInt]; exact hvalid.2.1
    have hc3 : p[1] ≤ Int64.ofInt s.size := by rw [int64_le_iff_toInt, hsz]; exact hvalid.2.2
    have hsub : sliceSub s p[0] p[1] = .ok (s.extract p[0].toInt.toNat p[1].toInt.toNat) := by
      unfold sliceSub
      have hn1 : ¬ (p[0].toInt < 0) := by omega
      have hn2 : ¬ (p[0].toInt > p[1].toInt) := by omega
      have hn3 : ¬ (p[1].toInt.toNat > s.size) := by omega
      simp only [hn1, hn2, hn3, ite_false]
    have hd2 : decide (p[1] ≥ p[0]) = true := decide_eq_true hc2
    have hd3 : decide (p[1] ≤ Int64.ofInt s.size) = true := decide_eq_true hc3
    simp only [hc1, hd2, hd3, ite_true, hvalid, and_self, hsub, res_bind_ok, res_bind_ub, res_pure_eq]
  · rw [if_neg hvalid, Array.append_empty]
    by_cases c1 : p[0] ≥ (0 : I64)
    · by_cases c2 : p[1] ≥ p[0]
      · have c3 : ¬ (p[1] ≤ Int64.ofInt s.size) := by
          intro h3; rw [int64_le_iff_toInt, hsz] at h3
          have hc1' : (0 : Int) ≤ p[0].toInt := int64_le_iff_toInt.mp c1
          have hc2' : p[0].toInt ≤ p[1].toInt := int64_le_iff_toInt.mp c2
          exact hvalid ⟨hc1', hc2', h3⟩
        have hd2 : decide (p[1] ≥ p[0]) = true := decide_eq_true c2
        have hd3 : decide (p[1] ≤ Int64.ofInt s.size) = false := decide_eq_false c3
        simp only [c1, hd2, hd3, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
      · have hd2 : decide (p[1] ≥ p[0]) = false := decide_eq_false c2
        simp only [c1, hd2, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
    · simp only [c1, Bool.false_eq_true, ite_false, res_bind_ok, res_pure_eq]

private theorem re_write_repl_caps_step_body_exact
    (repl s : OdinString) (caps : OdinSlice (Vector I64 2)) (nCaps : I64)
    (hrepl : (repl.size : Int) ≤ i64MaxInt - 2)
    (hs : (s.size : Int) ≤ i64MaxInt)
    (hcaps : (caps.size : Int) ≤ i64MaxInt)
    (i : Nat) (acc : OdinString) (hilt : i < repl.size) :
    let nVal : I64 := odinMinI64 nCaps (Int64.ofInt caps.size)
    (fun (__bst_166 : ((Option OdinString) × I64 × I64)) => do
      let (__bst_166_b, __bst_166_i, __bst_166_n) := __bst_166
      let mut b : (Option OdinString) := __bst_166_b
      let mut i : I64 := __bst_166_i
      let mut n : I64 := __bst_166_n
      if (← (if ((← (if ((← sliceGet (repl) (i)) == (92 : U8)) then pure true else (do pure (((← sliceGet (repl) (i)) == (36 : U8))))))) then (do pure (decide (((i + (1 : I64)) < (← sliceLen (repl)))))) else pure false)) then do
        let __init_167 : U8 := (← sliceGet (repl) ((i + (1 : I64))))
        let mut nx : U8 := __init_167
        if ((nx >= (48 : U8)) && (nx <= (57 : U8))) then do
          let __init_168 : I64 := (u8ToI64 ((nx - (48 : U8))))
          let mut gid : I64 := __init_168
          if (gid < n) then do
            let __init_169 : (Vector I64 2) := (← sliceGet (caps) (gid))
            let mut p : (Vector I64 2) := __init_169
            if (← (if (← (if ((← fixedGetI64 (p) ((0 : I64))) >= (0 : I64)) then (do pure (decide (((← fixedGetI64 (p) ((1 : I64))) >= (← fixedGetI64 (p) ((0 : I64))))))) else pure false)) then (do pure (decide (((← fixedGetI64 (p) ((1 : I64))) <= (← sliceLen (s)))))) else pure false)) then do
              let __sb_170 : OdinString := (← derefMut (b))
              b := (some (__sb_170 ++ ((← sliceSub (s) ((← fixedGetI64 (p) ((0 : I64)))) ((← fixedGetI64 (p) ((1 : I64))))))))
          let __asgn_171 : I64 := (2 : I64)
          let __upd_172 : I64 := (i + __asgn_171)
          i := __upd_172
          return LoopStep.cont (b, i, n)
        if (((← sliceGet (repl) (i)) == (92 : U8)) && (nx == (92 : U8))) then do
          let __sb_173 : OdinString := (← derefMut (b))
          b := (some (__sb_173.push ((92 : U8))))
          let __asgn_174 : I64 := (2 : I64)
          let __upd_175 : I64 := (i + __asgn_174)
          i := __upd_175
          return LoopStep.cont (b, i, n)
      let __sb_176 : OdinString := (← derefMut (b))
      b := (some (__sb_176.push ((← sliceGet (repl) (i)))))
      let __asgn_177 : I64 := (1 : I64)
      let __upd_178 : I64 := (i + __asgn_177)
      i := __upd_178
      return LoopStep.cont (b, i, n))
      (some acc, Int64.ofInt i, nVal) =
    (if h1 : (repl[i]'hilt == 92 || repl[i]'hilt == 36) ∧ i + 1 < repl.size then
      let nx := repl[i + 1]'h1.2
      if (48 : U8) ≤ nx && nx ≤ (57 : U8) then
        let gid := (nx - (48 : U8)).toNat
        let acc' :=
          if hg : (gid : Int) < nCaps.toInt ∧ gid < caps.size then
            acc ++ capSliceSpec s (caps[gid]'hg.2)
          else
            acc
        .ok (.cont (some acc', Int64.ofInt ((i + 2 : Nat) : Int), nVal))
      else if repl[i]'hilt == 92 && nx == 92 then
        .ok (.cont (some (acc.push 92), Int64.ofInt ((i + 2 : Nat) : Int), nVal))
      else
        .ok (.cont (some (acc.push (repl[i]'hilt)), Int64.ofInt ((i + 1 : Nat) : Int), nVal))
    else
      .ok (.cont (some (acc.push (repl[i]'hilt)), Int64.ofInt ((i + 1 : Nat) : Int), nVal)) :
      Result (LoopStep (Option OdinString × I64 × I64) (Option OdinString))) := by
  intro nVal
  have hlen : sliceLen repl = .ok (Int64.ofInt repl.size) := sliceLen_ok repl (by omega)
  have hsz : (Int64.ofInt (repl.size : Int)).toInt = repl.size := int64_toInt_ofInt_nonneg (by omega)
  have hcaps_sz : (Int64.ofInt (caps.size : Int)).toInt = caps.size := int64_toInt_ofInt_nonneg hcaps
  have hnval_toInt : nVal.toInt = min nCaps.toInt (caps.size : Int) := by
    show (odinMinI64 nCaps (Int64.ofInt caps.size)).toInt = _
    rw [odinMinI64_toInt, hcaps_sz]
  have hget : sliceGet repl (Int64.ofInt i) = .ok (repl[i]'hilt) := sliceGet_ok repl i hilt (by omega)
  have hi1 : Int64.ofInt (i : Int) + (1 : I64) = Int64.ofInt ((i + 1 : Nat) : Int) := int64_ofInt_add_one (by omega)
  have hi1_toInt : (Int64.ofInt ((i + 1 : Nat) : Int)).toInt = i + 1 := int64_toInt_ofInt_nonneg (by omega)
  simp only [hlen, hget, res_bind_ok, res_bind_ub, res_pure_eq]
  by_cases hmeta : (repl[i]'hilt == (92 : U8) || repl[i]'hilt == (36 : U8)) = true ∧ i + 1 < repl.size
  · have hor_cond : (if (repl[i]'hilt == (92 : U8)) = true then Result.ok true else Result.ok (repl[i]'hilt == (36 : U8))) = Result.ok true := by
      cases hA : (repl[i]'hilt == (92 : U8)) <;> simp_all
    have hlt1 : Int64.ofInt ((i + 1 : Nat) : Int) < Int64.ofInt repl.size := by
      rw [int64_lt_iff_toInt, hi1_toInt, hsz]; exact Int.ofNat_lt.mpr hmeta.2
    have hget1 : sliceGet repl (Int64.ofInt ((i + 1 : Nat) : Int)) = .ok (repl[i + 1]'hmeta.2) :=
      sliceGet_ok repl (i + 1) hmeta.2 (by omega)
    simp only [hmeta, and_self, dite_true, hor_cond, ite_true, hi1, hlt1, decide_true, hget1,
      res_bind_ok, res_bind_ub, res_pure_eq]
    by_cases hdig : (48 : U8) ≤ repl[i + 1]'hmeta.2 ∧ repl[i + 1]'hmeta.2 ≤ (57 : U8)
    · have hge48 : (repl[i + 1]'hmeta.2 ≥ (48 : U8)) := hdig.1
      have hle57 : (repl[i + 1]'hmeta.2 ≤ (57 : U8)) := hdig.2
      have hi2 : Int64.ofInt (i : Int) + (2 : I64) = Int64.ofInt ((i + 2 : Nat) : Int) := int64_ofInt_add_two (by omega)
      have hgid_lt10 : (repl[i + 1]'hmeta.2 - (48 : U8)).toNat < 10 := by
        have hs48 := u8_sub48_toNat hdig.1
        have : (repl[i + 1]'hmeta.2).toNat ≤ 57 := hdig.2; omega
      have hgid_toInt : (u8ToI64 (repl[i + 1]'hmeta.2 - (48 : U8))).toInt =
          (repl[i + 1]'hmeta.2 - (48 : U8)).toNat := by
        unfold u8ToI64
        have : Int64.ofNat (repl[i + 1]'hmeta.2 - (48 : U8)).toNat =
            Int64.ofInt ((repl[i + 1]'hmeta.2 - (48 : U8)).toNat : Int) := rfl
        rw [this]
        exact int64_toInt_ofInt_nonneg (by have : i64MaxInt = 9223372036854775807 := rfl; omega)
      simp only [hge48, hle57, decide_true, Bool.and_self, ite_true, hi2]
      by_cases hgid : ((repl[i + 1]'hmeta.2 - (48 : U8)).toNat : Int) < nCaps.toInt ∧
          (repl[i + 1]'hmeta.2 - (48 : U8)).toNat < caps.size
      · have hgid_cap : (repl[i + 1]'hmeta.2 - (48 : U8)).toNat < caps.size := hgid.2
        have hgid_lt : u8ToI64 (repl[i + 1]'hmeta.2 - (48 : U8)) < nVal := by
          rw [int64_lt_iff_toInt, hgid_toInt, hnval_toInt]; omega
        have hget_cap : sliceGet caps (u8ToI64 (repl[i + 1]'hmeta.2 - (48 : U8))) =
            .ok (caps[(repl[i + 1]'hmeta.2 - (48 : U8)).toNat]'hgid_cap) := by
          unfold sliceGet
          have hneg : ¬ ((u8ToI64 (repl[i + 1]'hmeta.2 - (48 : U8))).toInt < 0) := by omega
          have hnat : (u8ToI64 (repl[i + 1]'hmeta.2 - (48 : U8))).toInt.toNat =
              (repl[i + 1]'hmeta.2 - (48 : U8)).toNat := by omega
          rw [dif_neg hneg]; dsimp only; rw [dif_pos (by rw [hnat]; exact hgid_cap)]
          exact congrArg Result.ok (array_get_congr caps _ hgid_cap hnat)
        simp only [hgid_lt, ite_true, hgid, and_self, dite_true, hget_cap,
          res_bind_ok, res_bind_ub, res_pure_eq]
        have hstep := cap_write_step_cont_eq s hs acc
          (caps[(repl[i + 1]'hmeta.2 - (48 : U8)).toNat]'hgid_cap) (Int64.ofInt ((i + 2 : Nat) : Int)) nVal
        simp only [res_bind_ok, res_bind_ub, res_pure_eq] at hstep
        exact hstep
      · have hnotlt : ¬ (u8ToI64 (repl[i + 1]'hmeta.2 - (48 : U8)) < nVal) := by
          rw [int64_lt_iff_toInt, hgid_toInt, hnval_toInt]; omega
        simp only [hnotlt, ite_false, hgid, dite_false, res_bind_ok, res_bind_ub, res_pure_eq]
    · have hfdig : ((48 : U8) ≤ repl[i + 1]'hmeta.2 && repl[i + 1]'hmeta.2 ≤ (57 : U8)) = false := by
        by_cases h1 : (48 : U8) ≤ repl[i + 1]'hmeta.2
        · have h2 : ¬ (repl[i + 1]'hmeta.2 ≤ (57 : U8)) := fun h2 => hdig ⟨h1, h2⟩; simp [h1, h2]
        · simp [h1]
      have hfdig' : (decide (repl[i + 1]'hmeta.2 ≥ (48 : U8)) && decide (repl[i + 1]'hmeta.2 ≤ (57 : U8))) = false := by
        simpa using hfdig
      simp only [hfdig, hfdig', Bool.false_eq_true, ite_false]
      by_cases hbs2 : (repl[i]'hilt == (92 : U8) && repl[i + 1]'hmeta.2 == (92 : U8)) = true
      · have hi2 : Int64.ofInt (i : Int) + (2 : I64) = Int64.ofInt ((i + 2 : Nat) : Int) := int64_ofInt_add_two (by omega)
        simp only [hbs2, ite_true, derefMut_some, hi2, res_bind_ok, res_bind_ub, res_pure_eq]
      · simp only [hbs2, Bool.false_eq_true, ite_false, derefMut_some, hi1, res_bind_ok, res_bind_ub, res_pure_eq]
  · by_cases h1 : (repl[i]'hilt == (92 : U8) || repl[i]'hilt == (36 : U8)) = true
    · have hnotlt : ¬ (i + 1 < repl.size) := fun h2 => hmeta ⟨h1, h2⟩
      have hnotlt' : ¬ (Int64.ofInt ((i + 1 : Nat) : Int) < Int64.ofInt repl.size) := by
        rw [int64_lt_iff_toInt, hi1_toInt, hsz]; omega
      have hor_t : (if (repl[i]'hilt == (92 : U8)) = true then Result.ok true else Result.ok (repl[i]'hilt == (36 : U8))) = Result.ok true := by
        cases hA : (repl[i]'hilt == (92 : U8)) <;> simp_all
      simp only [hmeta, dite_false, hi1, hor_t, hnotlt', decide_false, Bool.false_eq_true,
        ite_true, ite_false, derefMut_some, res_bind_ok, res_bind_ub, res_pure_eq]
    · have hor_f : (if (repl[i]'hilt == (92 : U8)) = true then Result.ok true else Result.ok (repl[i]'hilt == (36 : U8))) = Result.ok false := by
        cases hA : (repl[i]'hilt == (92 : U8)) <;> cases hB : (repl[i]'hilt == (36 : U8)) <;> simp_all
      simp only [hmeta, dite_false, hi1, hor_f, Bool.false_eq_true,
        ite_false, derefMut_some, res_bind_ok, res_bind_ub, res_pure_eq]

private theorem re_write_repl_caps_loop_exact
    (repl s : OdinString) (caps : OdinSlice (Vector I64 2)) (nCaps : I64)
    (hrepl : (repl.size : Int) ≤ i64MaxInt - 2)
    (hs : (s.size : Int) ≤ i64MaxInt)
    (hcaps : (caps.size : Int) ≤ i64MaxInt)
    (fuel i : Nat) (acc : OdinString)
    (hi : i ≤ repl.size) (hfuel : repl.size - i + 1 ≤ fuel) :
    let nVal : I64 := odinMinI64 nCaps (Int64.ofInt caps.size)
    (do
      match ← (whileLoop fuel
        (fun (__cst_165 : ((Option OdinString) × I64 × I64)) => do
          let (_, __cst_165_i, _) := __cst_165
          let i : I64 := __cst_165_i
          pure ((i < (← sliceLen (repl)))))
        (fun (__bst_166 : ((Option OdinString) × I64 × I64)) => do
          let (__bst_166_b, __bst_166_i, __bst_166_n) := __bst_166
          let mut b : (Option OdinString) := __bst_166_b
          let mut i : I64 := __bst_166_i
          let mut n : I64 := __bst_166_n
          if (← (if ((← (if ((← sliceGet (repl) (i)) == (92 : U8)) then pure true else (do pure (((← sliceGet (repl) (i)) == (36 : U8))))))) then (do pure (decide (((i + (1 : I64)) < (← sliceLen (repl)))))) else pure false)) then do
            let __init_167 : U8 := (← sliceGet (repl) ((i + (1 : I64))))
            let mut nx : U8 := __init_167
            if ((nx >= (48 : U8)) && (nx <= (57 : U8))) then do
              let __init_168 : I64 := (u8ToI64 ((nx - (48 : U8))))
              let mut gid : I64 := __init_168
              if (gid < n) then do
                let __init_169 : (Vector I64 2) := (← sliceGet (caps) (gid))
                let mut p : (Vector I64 2) := __init_169
                if (← (if (← (if ((← fixedGetI64 (p) ((0 : I64))) >= (0 : I64)) then (do pure (decide (((← fixedGetI64 (p) ((1 : I64))) >= (← fixedGetI64 (p) ((0 : I64))))))) else pure false)) then (do pure (decide (((← fixedGetI64 (p) ((1 : I64))) <= (← sliceLen (s)))))) else pure false)) then do
                  let __sb_170 : OdinString := (← derefMut (b))
                  b := (some (__sb_170 ++ ((← sliceSub (s) ((← fixedGetI64 (p) ((0 : I64)))) ((← fixedGetI64 (p) ((1 : I64))))))))
              let __asgn_171 : I64 := (2 : I64)
              let __upd_172 : I64 := (i + __asgn_171)
              i := __upd_172
              return LoopStep.cont (b, i, n)
            if (((← sliceGet (repl) (i)) == (92 : U8)) && (nx == (92 : U8))) then do
              let __sb_173 : OdinString := (← derefMut (b))
              b := (some (__sb_173.push ((92 : U8))))
              let __asgn_174 : I64 := (2 : I64)
              let __upd_175 : I64 := (i + __asgn_174)
              i := __upd_175
              return LoopStep.cont (b, i, n)
          let __sb_176 : OdinString := (← derefMut (b))
          b := (some (__sb_176.push ((← sliceGet (repl) (i)))))
          let __asgn_177 : I64 := (1 : I64)
          let __upd_178 : I64 := (i + __asgn_177)
          i := __upd_178
          return LoopStep.cont (b, i, n))
        (some acc, Int64.ofInt i, nVal)) with
      | .ret r => pure r
      | .done d => pure d.1) =
    .ok (some (replCapsLoopSpec repl s caps nCaps i acc)) := by
  intro nVal
  induction fuel generalizing i acc with
  | zero => omega
  | succ f ih =>
    have hlen : sliceLen repl = .ok (Int64.ofInt repl.size) := sliceLen_ok repl (by omega)
    have hsz : (Int64.ofInt (repl.size : Int)).toInt = repl.size := int64_toInt_ofInt_nonneg (by omega)
    have hi_toInt : (Int64.ofInt (i : Int)).toInt = i := int64_toInt_ofInt_nonneg (by omega)
    have hlt_iff : (Int64.ofInt (i : Int) < Int64.ofInt repl.size) ↔ i < repl.size := by
      rw [int64_lt_iff_toInt, hi_toInt, hsz]; omega
    rw [replCapsLoopSpec_unfold]
    by_cases hilt : i < repl.size
    · have hc :
          (fun (__cst_165 : ((Option OdinString) × I64 × I64)) => do
            let (_, __cst_165_i, _) := __cst_165
            let i : I64 := __cst_165_i
            pure (decide (i < (← sliceLen (repl))))) (some acc, Int64.ofInt i, nVal) =
          .ok true := by
        dsimp only; rw [hlen]; simp only [res_bind_ok, res_pure_eq, hlt_iff.mpr hilt, decide_true]
      have hb := re_write_repl_caps_step_body_exact repl s caps nCaps hrepl hs hcaps i acc hilt
      simp only [hilt, dite_true]
      by_cases h1 : (repl[i]'hilt == 92 || repl[i]'hilt == 36) ∧ i + 1 < repl.size
      · simp only [h1, dite_true] at hb ⊢
        by_cases hdig : ((48 : U8) ≤ repl[i + 1]'h1.2 && repl[i + 1]'h1.2 ≤ (57 : U8)) = true
        · simp only [hdig, ite_true] at hb ⊢
          rw [whileLoop_succ_step_cont]
          · exact ih (i + 2) _ (by omega) (by omega)
          · exact hc
          · exact hb
        · simp only [hdig, Bool.false_eq_true, ite_false] at hb ⊢
          by_cases hbs2 : (repl[i]'hilt == 92 && repl[i + 1]'h1.2 == 92) = true
          · simp only [hbs2, ite_true] at hb ⊢
            rw [whileLoop_succ_step_cont]
            · exact ih (i + 2) _ (by omega) (by omega)
            · exact hc
            · exact hb
          · simp only [hbs2, Bool.false_eq_true, ite_false] at hb ⊢
            rw [whileLoop_succ_step_cont]
            · exact ih (i + 1) _ (by omega) (by omega)
            · exact hc
            · exact hb
      · simp only [h1, dite_false] at hb ⊢
        rw [whileLoop_succ_step_cont]
        · exact ih (i + 1) _ (by omega) (by omega)
        · exact hc
        · exact hb
    · have hc :
          (fun (__cst_165 : ((Option OdinString) × I64 × I64)) => do
            let (_, __cst_165_i, _) := __cst_165
            let i : I64 := __cst_165_i
            pure (decide (i < (← sliceLen (repl))))) (some acc, Int64.ofInt i, nVal) =
          .ok false := by
        dsimp only; rw [hlen]
        have hnlt : ¬ (Int64.ofInt (i : Int) < Int64.ofInt repl.size) := fun hm => hilt (hlt_iff.mp hm)
        simp only [res_bind_ok, res_pure_eq, hnlt, decide_false]
      simp only [hilt, dite_false]
      rw [whileLoop_succ_stop]
      · rfl
      · exact hc

/-- Theorem 27: Universal exact correspondence & append-only prefix preservation of `re_write_repl_caps` for ALL `nCaps : I64` (including `nCaps > len(caps)` and `nCaps < 0`, zero OOB UB!). -/
theorem re_write_repl_caps_exact
    (fuel : Nat) (pref repl s : OdinString) (caps : OdinSlice (Vector I64 2)) (nCaps : I64)
    (hrepl : (repl.size : Int) ≤ i64MaxInt - 2)
    (hs : (s.size : Int) ≤ i64MaxInt)
    (hcaps : (caps.size : Int) ≤ i64MaxInt)
    (hfuel : repl.size + 1 ≤ fuel) :
    re_write_repl_caps fuel (some pref) repl s caps nCaps =
      .ok (some (pref ++ replCapsSpec repl s caps nCaps)) := by
  have hclen : sliceLen caps = .ok (Int64.ofInt caps.size) := sliceLen_ok caps hcaps
  unfold re_write_repl_caps replCapsSpec
  simp only [hclen, res_bind_ok]
  have h0 : (0 : I64) = Int64.ofInt (0 : Nat) := rfl
  rw [h0]
  have hloop := re_write_repl_caps_loop_exact repl s caps nCaps hrepl hs hcaps fuel 0 pref
    (Nat.zero_le _) (by omega)
  have happ : replCapsLoopSpec repl s caps nCaps 0 pref =
      pref ++ replCapsLoopSpec repl s caps nCaps 0 #[] := by
    simpa using replCapsLoopSpec_append repl s caps nCaps 0 pref #[]
  rw [happ] at hloop
  exact hloop

private theorem re_write_repl_step_body_exact
    (repl : OdinString) (groups : OdinSlice OdinString)
    (hrepl : (repl.size : Int) ≤ i64MaxInt - 2)
    (hgrp : (groups.size : Int) ≤ i64MaxInt)
    (i : Nat) (acc : OdinString) (hilt : i < repl.size) :
    (fun (__bst_182 : ((Option OdinString) × I64)) => do
      let (__bst_182_b, __bst_182_i) := __bst_182
      let mut b : (Option OdinString) := __bst_182_b
      let mut i : I64 := __bst_182_i
      if (← (if ((← (if ((← sliceGet (repl) (i)) == (92 : U8)) then pure true else (do pure (((← sliceGet (repl) (i)) == (36 : U8))))))) then (do pure (decide (((i + (1 : I64)) < (← sliceLen (repl)))))) else pure false)) then do
        let __init_183 : U8 := (← sliceGet (repl) ((i + (1 : I64))))
        let mut nx : U8 := __init_183
        if ((nx >= (48 : U8)) && (nx <= (57 : U8))) then do
          let __init_184 : I64 := (u8ToI64 ((nx - (48 : U8))))
          let mut gid : I64 := __init_184
          if (gid < (← sliceLen (groups))) then do
            let __sb_185 : OdinString := (← derefMut (b))
            b := (some (__sb_185 ++ ((← sliceGet (groups) (gid)))))
          let __asgn_186 : I64 := (2 : I64)
          let __upd_187 : I64 := (i + __asgn_186)
          i := __upd_187
          return LoopStep.cont (b, i)
        if (((← sliceGet (repl) (i)) == (92 : U8)) && (nx == (92 : U8))) then do
          let __sb_188 : OdinString := (← derefMut (b))
          b := (some (__sb_188.push ((92 : U8))))
          let __asgn_189 : I64 := (2 : I64)
          let __upd_190 : I64 := (i + __asgn_189)
          i := __upd_190
          return LoopStep.cont (b, i)
      let __sb_191 : OdinString := (← derefMut (b))
      b := (some (__sb_191.push ((← sliceGet (repl) (i)))))
      let __asgn_192 : I64 := (1 : I64)
      let __upd_193 : I64 := (i + __asgn_192)
      i := __upd_193
      return LoopStep.cont (b, i))
      (some acc, Int64.ofInt i) =
    (if h1 : (repl[i]'hilt == 92 || repl[i]'hilt == 36) ∧ i + 1 < repl.size then
      let nx := repl[i + 1]'h1.2
      if (48 : U8) ≤ nx && nx ≤ (57 : U8) then
        let gid := (nx - (48 : U8)).toNat
        let acc' :=
          if hg : gid < groups.size then
            acc ++ groups[gid]'hg
          else
            acc
        .ok (.cont (some acc', Int64.ofInt ((i + 2 : Nat) : Int)))
      else if repl[i]'hilt == 92 && nx == 92 then
        .ok (.cont (some (acc.push 92), Int64.ofInt ((i + 2 : Nat) : Int)))
      else
        .ok (.cont (some (acc.push (repl[i]'hilt)), Int64.ofInt ((i + 1 : Nat) : Int)))
    else
      .ok (.cont (some (acc.push (repl[i]'hilt)), Int64.ofInt ((i + 1 : Nat) : Int))) :
      Result (LoopStep (Option OdinString × I64) (Option OdinString))) := by
  have hlen : sliceLen repl = .ok (Int64.ofInt repl.size) := sliceLen_ok repl (by omega)
  have hglen : sliceLen groups = .ok (Int64.ofInt groups.size) := sliceLen_ok groups hgrp
  have hsz : (Int64.ofInt (repl.size : Int)).toInt = repl.size := int64_toInt_ofInt_nonneg (by omega)
  have hgsz : (Int64.ofInt (groups.size : Int)).toInt = groups.size := int64_toInt_ofInt_nonneg hgrp
  have hget : sliceGet repl (Int64.ofInt i) = .ok (repl[i]'hilt) := sliceGet_ok repl i hilt (by omega)
  have hi1 : Int64.ofInt (i : Int) + (1 : I64) = Int64.ofInt ((i + 1 : Nat) : Int) := int64_ofInt_add_one (by omega)
  have hi1_toInt : (Int64.ofInt ((i + 1 : Nat) : Int)).toInt = i + 1 := int64_toInt_ofInt_nonneg (by omega)
  simp only [hlen, hget, res_bind_ok, res_bind_ub, res_pure_eq]
  by_cases hmeta : (repl[i]'hilt == (92 : U8) || repl[i]'hilt == (36 : U8)) = true ∧ i + 1 < repl.size
  · have hor_cond : (if (repl[i]'hilt == (92 : U8)) = true then Result.ok true else Result.ok (repl[i]'hilt == (36 : U8))) = Result.ok true := by
      cases hA : (repl[i]'hilt == (92 : U8)) <;> simp_all
    have hlt1 : Int64.ofInt ((i + 1 : Nat) : Int) < Int64.ofInt repl.size := by
      rw [int64_lt_iff_toInt, hi1_toInt, hsz]; exact Int.ofNat_lt.mpr hmeta.2
    have hget1 : sliceGet repl (Int64.ofInt ((i + 1 : Nat) : Int)) = .ok (repl[i + 1]'hmeta.2) :=
      sliceGet_ok repl (i + 1) hmeta.2 (by omega)
    simp only [hmeta, and_self, dite_true, hor_cond, ite_true, hi1, hlt1, decide_true, hget1,
      res_bind_ok, res_bind_ub, res_pure_eq]
    by_cases hdig : (48 : U8) ≤ repl[i + 1]'hmeta.2 ∧ repl[i + 1]'hmeta.2 ≤ (57 : U8)
    · have hge48 : (repl[i + 1]'hmeta.2 ≥ (48 : U8)) := hdig.1
      have hle57 : (repl[i + 1]'hmeta.2 ≤ (57 : U8)) := hdig.2
      have hi2 : Int64.ofInt (i : Int) + (2 : I64) = Int64.ofInt ((i + 2 : Nat) : Int) := int64_ofInt_add_two (by omega)
      have hgid_lt10 : (repl[i + 1]'hmeta.2 - (48 : U8)).toNat < 10 := by
        have hs48 := u8_sub48_toNat hdig.1
        have : (repl[i + 1]'hmeta.2).toNat ≤ 57 := hdig.2; omega
      have hgid_toInt : (u8ToI64 (repl[i + 1]'hmeta.2 - (48 : U8))).toInt =
          (repl[i + 1]'hmeta.2 - (48 : U8)).toNat := by
        unfold u8ToI64
        have : Int64.ofNat (repl[i + 1]'hmeta.2 - (48 : U8)).toNat =
            Int64.ofInt ((repl[i + 1]'hmeta.2 - (48 : U8)).toNat : Int) := rfl
        rw [this]
        exact int64_toInt_ofInt_nonneg (by have : i64MaxInt = 9223372036854775807 := rfl; omega)
      simp only [hge48, hle57, decide_true, Bool.and_self, ite_true, hglen, hi2, res_bind_ok, res_bind_ub, res_pure_eq]
      by_cases hgid : (repl[i + 1]'hmeta.2 - (48 : U8)).toNat < groups.size
      · have hgid_lt : u8ToI64 (repl[i + 1]'hmeta.2 - (48 : U8)) < Int64.ofInt groups.size := by
          rw [int64_lt_iff_toInt, hgid_toInt, hgsz]; exact Int.ofNat_lt.mpr hgid
        have hget_g : sliceGet groups (u8ToI64 (repl[i + 1]'hmeta.2 - (48 : U8))) =
            .ok (groups[(repl[i + 1]'hmeta.2 - (48 : U8)).toNat]'hgid) := by
          have hu : u8ToI64 (repl[i + 1]'hmeta.2 - (48 : U8)) =
              Int64.ofInt ((repl[i + 1]'hmeta.2 - (48 : U8)).toNat : Int) := rfl
          rw [hu]
          exact sliceGet_ok groups _ hgid (by have : i64MaxInt = 9223372036854775807 := rfl; omega)
        simp only [hgid_lt, ite_true, hgid, dite_true, derefMut_some, hget_g,
          res_bind_ok, res_bind_ub, res_pure_eq]
      · have hnotlt : ¬ (u8ToI64 (repl[i + 1]'hmeta.2 - (48 : U8)) < Int64.ofInt groups.size) := by
          rw [int64_lt_iff_toInt, hgid_toInt, hgsz]; omega
        simp only [hnotlt, ite_false, hgid, dite_false, res_bind_ok, res_bind_ub, res_pure_eq]
    · have hfdig : ((48 : U8) ≤ repl[i + 1]'hmeta.2 && repl[i + 1]'hmeta.2 ≤ (57 : U8)) = false := by
        by_cases h1 : (48 : U8) ≤ repl[i + 1]'hmeta.2
        · have h2 : ¬ (repl[i + 1]'hmeta.2 ≤ (57 : U8)) := fun h2 => hdig ⟨h1, h2⟩; simp [h1, h2]
        · simp [h1]
      have hfdig' : (decide (repl[i + 1]'hmeta.2 ≥ (48 : U8)) && decide (repl[i + 1]'hmeta.2 ≤ (57 : U8))) = false := by
        simpa using hfdig
      simp only [hfdig, hfdig', Bool.false_eq_true, ite_false]
      by_cases hbs2 : (repl[i]'hilt == (92 : U8) && repl[i + 1]'hmeta.2 == (92 : U8)) = true
      · have hi2 : Int64.ofInt (i : Int) + (2 : I64) = Int64.ofInt ((i + 2 : Nat) : Int) := int64_ofInt_add_two (by omega)
        simp only [hbs2, ite_true, derefMut_some, hi2, res_bind_ok, res_bind_ub, res_pure_eq]
      · simp only [hbs2, Bool.false_eq_true, ite_false, derefMut_some, hi1, res_bind_ok, res_bind_ub, res_pure_eq]
  · by_cases h1 : (repl[i]'hilt == (92 : U8) || repl[i]'hilt == (36 : U8)) = true
    · have hnotlt : ¬ (i + 1 < repl.size) := fun h2 => hmeta ⟨h1, h2⟩
      have hnotlt' : ¬ (Int64.ofInt ((i + 1 : Nat) : Int) < Int64.ofInt repl.size) := by
        rw [int64_lt_iff_toInt, hi1_toInt, hsz]; omega
      have hor_t : (if (repl[i]'hilt == (92 : U8)) = true then Result.ok true else Result.ok (repl[i]'hilt == (36 : U8))) = Result.ok true := by
        cases hA : (repl[i]'hilt == (92 : U8)) <;> simp_all
      simp only [hmeta, dite_false, hi1, hor_t, hnotlt', decide_false, Bool.false_eq_true,
        ite_true, ite_false, derefMut_some, res_bind_ok, res_bind_ub, res_pure_eq]
    · have hor_f : (if (repl[i]'hilt == (92 : U8)) = true then Result.ok true else Result.ok (repl[i]'hilt == (36 : U8))) = Result.ok false := by
        cases hA : (repl[i]'hilt == (92 : U8)) <;> cases hB : (repl[i]'hilt == (36 : U8)) <;> simp_all
      simp only [hmeta, dite_false, hi1, hor_f, Bool.false_eq_true,
        ite_false, derefMut_some, res_bind_ok, res_bind_ub, res_pure_eq]

private theorem re_write_repl_loop_exact
    (repl : OdinString) (groups : OdinSlice OdinString)
    (hrepl : (repl.size : Int) ≤ i64MaxInt - 2)
    (hgrp : (groups.size : Int) ≤ i64MaxInt)
    (fuel i : Nat) (acc : OdinString)
    (hi : i ≤ repl.size) (hfuel : repl.size - i + 1 ≤ fuel) :
    (do
      match ← (whileLoop fuel
        (fun (__cst_181 : ((Option OdinString) × I64)) => do
          let (_, __cst_181_i) := __cst_181
          let i : I64 := __cst_181_i
          pure ((i < (← sliceLen (repl)))))
        (fun (__bst_182 : ((Option OdinString) × I64)) => do
          let (__bst_182_b, __bst_182_i) := __bst_182
          let mut b : (Option OdinString) := __bst_182_b
          let mut i : I64 := __bst_182_i
          if (← (if ((← (if ((← sliceGet (repl) (i)) == (92 : U8)) then pure true else (do pure (((← sliceGet (repl) (i)) == (36 : U8))))))) then (do pure (decide (((i + (1 : I64)) < (← sliceLen (repl)))))) else pure false)) then do
            let __init_183 : U8 := (← sliceGet (repl) ((i + (1 : I64))))
            let mut nx : U8 := __init_183
            if ((nx >= (48 : U8)) && (nx <= (57 : U8))) then do
              let __init_184 : I64 := (u8ToI64 ((nx - (48 : U8))))
              let mut gid : I64 := __init_184
              if (gid < (← sliceLen (groups))) then do
                let __sb_185 : OdinString := (← derefMut (b))
                b := (some (__sb_185 ++ ((← sliceGet (groups) (gid)))))
              let __asgn_186 : I64 := (2 : I64)
              let __upd_187 : I64 := (i + __asgn_186)
              i := __upd_187
              return LoopStep.cont (b, i)
            if (((← sliceGet (repl) (i)) == (92 : U8)) && (nx == (92 : U8))) then do
              let __sb_188 : OdinString := (← derefMut (b))
              b := (some (__sb_188.push ((92 : U8))))
              let __asgn_189 : I64 := (2 : I64)
              let __upd_190 : I64 := (i + __asgn_189)
              i := __upd_190
              return LoopStep.cont (b, i)
          let __sb_191 : OdinString := (← derefMut (b))
          b := (some (__sb_191.push ((← sliceGet (repl) (i)))))
          let __asgn_192 : I64 := (1 : I64)
          let __upd_193 : I64 := (i + __asgn_192)
          i := __upd_193
          return LoopStep.cont (b, i))
        (some acc, Int64.ofInt i)) with
      | .ret r => pure r
      | .done d => pure d.1) =
    .ok (some (replGroupsLoopSpec repl groups i acc)) := by
  induction fuel generalizing i acc with
  | zero => omega
  | succ f ih =>
    have hlen : sliceLen repl = .ok (Int64.ofInt repl.size) := sliceLen_ok repl (by omega)
    have hsz : (Int64.ofInt (repl.size : Int)).toInt = repl.size := int64_toInt_ofInt_nonneg (by omega)
    have hi_toInt : (Int64.ofInt (i : Int)).toInt = i := int64_toInt_ofInt_nonneg (by omega)
    have hlt_iff : (Int64.ofInt (i : Int) < Int64.ofInt repl.size) ↔ i < repl.size := by
      rw [int64_lt_iff_toInt, hi_toInt, hsz]; omega
    rw [replGroupsLoopSpec_unfold]
    by_cases hilt : i < repl.size
    · have hc :
          (fun (__cst_181 : ((Option OdinString) × I64)) => do
            let (_, __cst_181_i) := __cst_181
            let i : I64 := __cst_181_i
            pure (decide (i < (← sliceLen (repl))))) (some acc, Int64.ofInt i) =
          .ok true := by
        dsimp only; rw [hlen]; simp only [res_bind_ok, res_pure_eq, hlt_iff.mpr hilt, decide_true]
      have hb := re_write_repl_step_body_exact repl groups hrepl hgrp i acc hilt
      simp only [hilt, dite_true]
      by_cases h1 : (repl[i]'hilt == 92 || repl[i]'hilt == 36) ∧ i + 1 < repl.size
      · simp only [h1, dite_true] at hb ⊢
        by_cases hdig : ((48 : U8) ≤ repl[i + 1]'h1.2 && repl[i + 1]'h1.2 ≤ (57 : U8)) = true
        · simp only [hdig, ite_true] at hb ⊢
          rw [whileLoop_succ_step_cont]
          · exact ih (i + 2) _ (by omega) (by omega)
          · exact hc
          · exact hb
        · simp only [hdig, Bool.false_eq_true, ite_false] at hb ⊢
          by_cases hbs2 : (repl[i]'hilt == 92 && repl[i + 1]'h1.2 == 92) = true
          · simp only [hbs2, ite_true] at hb ⊢
            rw [whileLoop_succ_step_cont]
            · exact ih (i + 2) _ (by omega) (by omega)
            · exact hc
            · exact hb
          · simp only [hbs2, Bool.false_eq_true, ite_false] at hb ⊢
            rw [whileLoop_succ_step_cont]
            · exact ih (i + 1) _ (by omega) (by omega)
            · exact hc
            · exact hb
      · simp only [h1, dite_false] at hb ⊢
        rw [whileLoop_succ_step_cont]
        · exact ih (i + 1) _ (by omega) (by omega)
        · exact hc
        · exact hb
    · have hc :
          (fun (__cst_181 : ((Option OdinString) × I64)) => do
            let (_, __cst_181_i) := __cst_181
            let i : I64 := __cst_181_i
            pure (decide (i < (← sliceLen (repl))))) (some acc, Int64.ofInt i) =
          .ok false := by
        dsimp only; rw [hlen]
        have hnlt : ¬ (Int64.ofInt (i : Int) < Int64.ofInt repl.size) := fun hm => hilt (hlt_iff.mp hm)
        simp only [res_bind_ok, res_pure_eq, hnlt, decide_false]
      simp only [hilt, dite_false]
      rw [whileLoop_succ_stop]
      · rfl
      · exact hc

/-- Theorem 28: Universal exact correspondence & append-only prefix preservation of `re_write_repl`. -/
theorem re_write_repl_exact
    (fuel : Nat) (pref repl : OdinString) (groups : OdinSlice OdinString)
    (hrepl : (repl.size : Int) ≤ i64MaxInt - 2)
    (hgrp : (groups.size : Int) ≤ i64MaxInt)
    (hfuel : repl.size + 1 ≤ fuel) :
    re_write_repl fuel (some pref) repl groups =
      .ok (some (pref ++ replGroupsSpec repl groups)) := by
  unfold re_write_repl replGroupsSpec
  have h0 : (0 : I64) = Int64.ofInt (0 : Nat) := rfl
  rw [h0]
  have hloop := re_write_repl_loop_exact repl groups hrepl hgrp fuel 0 pref
    (Nat.zero_le _) (by omega)
  have happ : replGroupsLoopSpec repl groups 0 pref =
      pref ++ replGroupsLoopSpec repl groups 0 #[] := by
    simpa using replGroupsLoopSpec_append repl groups 0 pref #[]
  rw [happ] at hloop
  exact hloop

private theorem replCaps_eq_replGroups_go
    (repl s : OdinString) (caps : OdinSlice (Vector I64 2)) (nCaps : I64)
    (groups : OdinSlice OdinString)
    (hn0 : 0 ≤ nCaps.toInt) (hncap : nCaps.toInt ≤ caps.size)
    (hsize : (groups.size : Int) = nCaps.toInt)
    (hmatch : ∀ (k : Nat) (hk : k < groups.size) (hkc : k < caps.size),
      groups[k]'hk = capSliceSpec s (caps[k]'hkc))
    (rem : Nat) :
    ∀ (i : Nat) (acc : OdinString),
      replCapsLoopGo repl s caps nCaps i acc rem = replGroupsLoopGo repl groups i acc rem := by
  induction rem with
  | zero => intro i acc; rfl
  | succ rem' ih =>
    intro i acc
    dsimp only [replCapsLoopGo, replGroupsLoopGo]
    split
    · split
      · split
        · rename_i hlt hmeta hdig
          by_cases hg : (repl[i + 1]'hmeta.2 - (48 : U8)).toNat < groups.size
          · have hcap : ((repl[i + 1]'hmeta.2 - (48 : U8)).toNat : Int) < nCaps.toInt ∧
                (repl[i + 1]'hmeta.2 - (48 : U8)).toNat < caps.size := by omega
            simp only [hcap, hg, dite_true, hmatch _ hg hcap.2]
            exact ih (i + 2) _
          · have hnc : ¬ (((repl[i + 1]'hmeta.2 - (48 : U8)).toNat : Int) < nCaps.toInt ∧
                (repl[i + 1]'hmeta.2 - (48 : U8)).toNat < caps.size) := by omega
            simp only [hnc, hg, dite_false]
            exact ih (i + 2) acc
        · split
          · exact ih (i + 2) _
          · exact ih (i + 1) _
      · exact ih (i + 1) _
    · rfl

private theorem replCaps_eq_replGroups_loop
    (repl s : OdinString) (caps : OdinSlice (Vector I64 2)) (nCaps : I64)
    (groups : OdinSlice OdinString)
    (hn0 : 0 ≤ nCaps.toInt) (hncap : nCaps.toInt ≤ caps.size)
    (hsize : (groups.size : Int) = nCaps.toInt)
    (hmatch : ∀ (k : Nat) (hk : k < groups.size) (hkc : k < caps.size),
      groups[k]'hk = capSliceSpec s (caps[k]'hkc))
    (i : Nat) (acc : OdinString) :
    replCapsLoopSpec repl s caps nCaps i acc = replGroupsLoopSpec repl groups i acc :=
  replCaps_eq_replGroups_go repl s caps nCaps groups hn0 hncap hsize hmatch (repl.size - i) i acc

/-- Theorem 29: Cross-procedure equivalence: whenever `groups` materializes the `n_caps` slices of `caps` over `s`,
    `re_write_repl_caps` and `re_write_repl` produce identical output for ALL templates `repl` and prefixes `pref`! -/
theorem re_write_repl_caps_groups_equivalence
    (fuel : Nat) (pref repl s : OdinString)
    (caps : OdinSlice (Vector I64 2)) (nCaps : I64) (groups : OdinSlice OdinString)
    (hrepl : (repl.size : Int) ≤ i64MaxInt - 2)
    (hs : (s.size : Int) ≤ i64MaxInt)
    (hcaps : (caps.size : Int) ≤ i64MaxInt)
    (hn0 : 0 ≤ nCaps.toInt) (hncap : nCaps.toInt ≤ caps.size)
    (hsize : (groups.size : Int) = nCaps.toInt)
    (hgrp : (groups.size : Int) ≤ i64MaxInt)
    (hmatch : ∀ (k : Nat) (hk : k < groups.size) (hkc : k < caps.size),
      groups[k]'hk = capSliceSpec s (caps[k]'hkc))
    (hfuel : repl.size + 1 ≤ fuel) :
    re_write_repl_caps fuel (some pref) repl s caps nCaps =
      re_write_repl fuel (some pref) repl groups := by
  rw [re_write_repl_caps_exact fuel pref repl s caps nCaps hrepl hs hcaps hfuel,
      re_write_repl_exact fuel pref repl groups hrepl hgrp hfuel]
  unfold replCapsSpec replGroupsSpec
  rw [replCaps_eq_replGroups_loop repl s caps nCaps groups hn0 hncap hsize hmatch 0 #[]]

private theorem containsAny_bs_dollar (repl : OdinString) :
    odinStringContainsAny repl (#[(92 : U8), (36 : U8)] : OdinString) =
      .ok (hasBackslashOrDollar repl) := by
  unfold odinStringContainsAny hasBackslashOrDollar
  have hascii : (#[(92 : U8), (36 : U8)] : OdinString).any (fun b => b >= (128 : U8)) = false := by
    cases h : (#[(92 : U8), (36 : U8)] : OdinString).any (fun b => b >= (128 : U8))
    · rfl
    · rw [Array.any_eq_true] at h
      rcases h with ⟨i, hi, hge⟩
      have hcases : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hcases with rfl | rfl <;> simp at hge
  simp only [hascii, Bool.false_eq_true, ite_false]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [Array.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hc⟩
    refine ⟨repl[i]'hi, ?_, ?_⟩
    · exact Array.getElem_mem_toList hi
    · have hc' : (#[(92 : U8), (36 : U8)] : Array U8).any (fun x => repl[i]'hi == x) = true := hc
      rw [Array.any_eq_true] at hc'
      rcases hc' with ⟨j, hj, heq⟩
      have hcases : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases hcases with rfl | rfl <;> simp at heq ⊢ <;> simp [heq]
  · rintro ⟨b, hmem, hbd⟩
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, rfl⟩
    have hi' : i < repl.size := by simpa using hi
    refine ⟨i, hi', ?_⟩
    change (#[(92 : U8), (36 : U8)] : Array U8).any (fun x => repl[i]'hi' == x) = true
    rw [Array.any_eq_true]
    simp only [Bool.or_eq_true, beq_iff_eq] at hbd
    rcases hbd with h92 | h36
    · exact ⟨0, by decide, by rw [Array.getElem_toList] at h92; simp [h92]⟩
    · exact ⟨1, by decide, by rw [Array.getElem_toList] at h36; simp [h36]⟩

private theorem replCapsLoopGo_no_meta
    (repl s : OdinString) (caps : OdinSlice (Vector I64 2)) (nCaps : I64)
    (hno : ∀ (j : Nat) (hj : j < repl.size), repl[j]'hj ≠ (92 : U8) ∧ repl[j]'hj ≠ (36 : U8))
    (rem : Nat) :
    ∀ (i : Nat) (acc : OdinString),
      i ≤ repl.size → repl.size - i ≤ rem →
      replCapsLoopGo repl s caps nCaps i acc rem = acc ++ repl.extract i repl.size := by
  induction rem with
  | zero =>
    intro i acc hi hrem
    have heq : i = repl.size := by omega
    subst heq
    simp [replCapsLoopGo]
  | succ rem' ih =>
    intro i acc hi hrem
    dsimp only [replCapsLoopGo]
    by_cases hilt : i < repl.size
    · have hni := hno i hilt
      have hnf : ¬ ((repl[i]'hilt == (92 : U8) || repl[i]'hilt == (36 : U8)) = true ∧ i + 1 < repl.size) := by
        intro ⟨hor, _⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hor
        rcases hor with h1 | h2
        · exact hni.1 h1
        · exact hni.2 h2
      simp only [hilt, dite_true, hnf, dite_false]
      rw [ih (i + 1) (acc.push (repl[i]'hilt)) (by omega) (by omega)]
      apply Array.ext_getElem?
      intro k
      by_cases hk : k < acc.size
      · simp [Array.getElem?_append, Array.size_push, Array.getElem?_push, Array.getElem_push, hk, show k < acc.size + 1 by omega]
      · by_cases hk0 : k = acc.size
        · subst hk0
          simp [Array.getElem?_append, Array.size_push, Array.getElem?_push, Array.getElem_push, Array.getElem?_extract, hilt]; omega
        · have h1 : ¬ (k < acc.size + 1) := by omega
          simp only [Array.getElem?_append, Array.size_push, hk, h1, ite_false,
            Array.getElem?_extract]
          have hidx : i + (k - acc.size) = (i + 1) + (k - (acc.size + 1)) := by omega
          by_cases hlt1 : k - (acc.size + 1) < repl.size - (i + 1)
          · have hlt2 : k - acc.size < repl.size - i := by omega
            simp [hlt1, hlt2, hidx]
          · have hlt2 : ¬ (k - acc.size < repl.size - i) := by omega
            simp [hlt1, hlt2]
    · have heq : i = repl.size := by omega
      subst heq
      simp [hilt]

private theorem replCapsLoopSpec_no_meta
    (repl s : OdinString) (caps : OdinSlice (Vector I64 2)) (nCaps : I64)
    (hno : ∀ (j : Nat) (hj : j < repl.size), repl[j]'hj ≠ (92 : U8) ∧ repl[j]'hj ≠ (36 : U8))
    (i : Nat) (hi : i ≤ repl.size) (acc : OdinString) :
    replCapsLoopSpec repl s caps nCaps i acc = acc ++ repl.extract i repl.size :=
  replCapsLoopGo_no_meta repl s caps nCaps hno (repl.size - i) i acc hi (Nat.le_refl _)

/-- Theorem 30: Universal exactness of `full_match_repl` for ALL `nCaps : I64` (including `nCaps > len(caps)`, zero OOB UB!) AND cross-procedure fast-path soundness:
    whenever `full_match_repl` takes the direct fast path (`direct = true`), its output matches `re_write_repl_caps` identically! -/
theorem full_match_repl_exact_and_sound :
    (∀ repl s caps nCaps,
      (repl.size : Int) ≤ i64MaxInt → (s.size : Int) ≤ i64MaxInt → (caps.size : Int) ≤ i64MaxInt →
      full_match_repl repl s caps nCaps = .ok (fullMatchReplSpec repl s caps nCaps)) ∧
    (∀ repl s caps nCaps out,
      (repl.size : Int) ≤ i64MaxInt - 2 → (s.size : Int) ≤ i64MaxInt → (caps.size : Int) ≤ i64MaxInt →
      fullMatchReplSpec repl s caps nCaps = (out, true) →
      re_write_repl_caps (repl.size + 1) (some #[]) repl s caps nCaps = .ok (some out)) := by
  have hexact : ∀ repl s caps nCaps,
      (repl.size : Int) ≤ i64MaxInt → (s.size : Int) ≤ i64MaxInt → (caps.size : Int) ≤ i64MaxInt →
      full_match_repl repl s caps nCaps = .ok (fullMatchReplSpec repl s caps nCaps) := by
    intro repl s caps nCaps hrepl hs hcaps
    have hlen : sliceLen repl = .ok (Int64.ofInt repl.size) := sliceLen_ok repl hrepl
    have hslen : sliceLen s = .ok (Int64.ofInt s.size) := sliceLen_ok s hs
    have hclen : sliceLen caps = .ok (Int64.ofInt caps.size) := sliceLen_ok caps hcaps
    have hsz : (Int64.ofInt (repl.size : Int)).toInt = repl.size := int64_toInt_ofInt_nonneg hrepl
    have hssz : (Int64.ofInt (s.size : Int)).toInt = s.size := int64_toInt_ofInt_nonneg hs
    have hcsz : (Int64.ofInt (caps.size : Int)).toInt = caps.size := int64_toInt_ofInt_nonneg hcaps
    have hmin_toInt : (odinMinI64 nCaps (Int64.ofInt caps.size)).toInt = min nCaps.toInt (caps.size : Int) := by
      rw [odinMinI64_toInt, hcsz]
    unfold full_match_repl fullMatchReplSpec
    simp only [hlen, containsAny_bs_dollar, res_bind_ok, res_bind_ub, res_pure_eq]
    by_cases h2 : repl.size = 2
    · have heq2 : (Int64.ofInt (repl.size : Int) == (2 : I64)) = true := by
        rw [beq_iff_eq, int64_eq_iff_toInt, hsz, h2]; rfl
      have h0lt : 0 < repl.size := by omega
      have h1lt : 1 < repl.size := by omega
      have hget0 : sliceGet repl (0 : I64) = .ok (repl[0]'h0lt) := sliceGet_ok repl 0 h0lt hrepl
      have hget1 : sliceGet repl (1 : I64) = .ok (repl[1]'h1lt) := sliceGet_ok repl 1 h1lt hrepl
      simp only [h2, dite_true, heq2, ite_true, hget0, hget1, res_bind_ok, res_bind_ub, res_pure_eq]
      by_cases hpat : (((repl[0]'h0lt == (92 : U8) || repl[0]'h0lt == (36 : U8)) && (48 : U8) ≤ repl[1]'h1lt) && repl[1]'h1lt ≤ (57 : U8)) = true
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpat
        rcases hpat with ⟨⟨hc0, hc1_lo⟩, hc1_hi⟩
        have hc0_ite : (if (repl[0]'h0lt == (92 : U8)) = true then Result.ok true else Result.ok (repl[0]'h0lt == (36 : U8))) = Result.ok true := by
          rcases hc0 with h | h <;> simp [h]
        have hc0_or : (repl[0]'h0lt == (92 : U8) || repl[0]'h0lt == (36 : U8)) = true := by
          rcases hc0 with h | h <;> simp [h]
        have hc1_ge : repl[1]'h1lt ≥ (48 : U8) := hc1_lo
        have hc1_le : repl[1]'h1lt ≤ (57 : U8) := hc1_hi
        have heq2' : (Int64.ofInt (2 : Nat) == (2 : I64)) = true := rfl
        simp only [heq2', hc0_ite, hc0_or, hc1_ge, hc1_le, hclen, decide_true, Bool.and_self, ite_true, res_bind_ok, res_pure_eq]
        have hgid_lt10 : (repl[1]'h1lt - (48 : U8)).toNat < 10 := by
          have hs48 := u8_sub48_toNat hc1_lo
          have : (repl[1]'h1lt).toNat ≤ 57 := hc1_hi; omega
        have hgid_toInt : (u8ToI64 (repl[1]'h1lt - (48 : U8))).toInt =
            (repl[1]'h1lt - (48 : U8)).toNat := by
          unfold u8ToI64
          have : Int64.ofNat (repl[1]'h1lt - (48 : U8)).toNat =
              Int64.ofInt ((repl[1]'h1lt - (48 : U8)).toNat : Int) := rfl
          rw [this]
          exact int64_toInt_ofInt_nonneg (by have : i64MaxInt = 9223372036854775807 := rfl; omega)
        by_cases hgid : ((repl[1]'h1lt - (48 : U8)).toNat : Int) < nCaps.toInt ∧
            (repl[1]'h1lt - (48 : U8)).toNat < caps.size
        · have hgid_cap : (repl[1]'h1lt - (48 : U8)).toNat < caps.size := hgid.2
          have hnotge : ¬ (u8ToI64 (repl[1]'h1lt - (48 : U8)) ≥ odinMinI64 nCaps (Int64.ofInt caps.size)) := by
            rw [ge_iff_le, int64_le_iff_toInt, hgid_toInt, hmin_toInt]; omega
          have hget_cap : sliceGet caps (u8ToI64 (repl[1]'h1lt - (48 : U8))) =
              .ok (caps[(repl[1]'h1lt - (48 : U8)).toNat]'hgid_cap) := by
            unfold sliceGet
            have hneg : ¬ ((u8ToI64 (repl[1]'h1lt - (48 : U8))).toInt < 0) := by omega
            have hnat : (u8ToI64 (repl[1]'h1lt - (48 : U8))).toInt.toNat =
                (repl[1]'h1lt - (48 : U8)).toNat := by omega
            rw [dif_neg hneg]; dsimp only; rw [dif_pos (by rw [hnat]; exact hgid_cap)]
            exact congrArg Result.ok (array_get_congr caps _ hgid_cap hnat)
          simp only [hnotge, ite_false, hgid, and_self, dite_true, hget_cap,
            res_bind_ok, res_bind_ub, res_pure_eq]
          generalize caps[(repl[1]'h1lt - (48 : U8)).toNat]'hgid_cap = p
          have hp0 : fixedGetI64 p (0 : I64) = .ok p[0] := by unfold fixedGetI64; simp
          have hp1 : fixedGetI64 p (1 : I64) = .ok p[1] := by unfold fixedGetI64; simp
          simp only [hp0, hp1, hslen, res_bind_ok, res_bind_ub, res_pure_eq]
          unfold capSliceSpec
          dsimp only
          by_cases hvalid : (0 : Int) ≤ p[0].toInt ∧ p[0].toInt ≤ p[1].toInt ∧ p[1].toInt ≤ s.size
          · have hnb1 : ¬ (p[0] < (0 : I64)) := by
              have h0i : (0 : I64).toInt = 0 := rfl
              rw [int64_lt_iff_toInt, h0i]; omega
            have hnb2 : ¬ (p[1] < p[0]) := by rw [int64_lt_iff_toInt]; omega
            have hnb3 : ¬ (p[1] > Int64.ofInt s.size) := by
              rw [gt_iff_lt, int64_lt_iff_toInt, hssz]; omega
            have hsub : sliceSub s p[0] p[1] = .ok (s.extract p[0].toInt.toNat p[1].toInt.toNat) := by
              unfold sliceSub
              have hn1 : ¬ (p[0].toInt < 0) := by omega
              have hn2 : ¬ (p[0].toInt > p[1].toInt) := by omega
              have hn3 : ¬ (p[1].toInt.toNat > s.size) := by omega
              simp only [hn1, hn2, hn3, ite_false]
            have hd2 : decide (p[1] < p[0]) = false := decide_eq_false hnb2
            have hd3 : decide (p[1] > Int64.ofInt s.size) = false := decide_eq_false hnb3
            simp only [hnb1, hd2, hd3, Bool.false_eq_true, ite_false, hvalid, and_self, ite_true,
              hsub, res_bind_ok, res_bind_ub, res_pure_eq]
          · rw [if_neg hvalid]
            by_cases b1 : p[0] < (0 : I64)
            · simp only [b1, ite_true, res_bind_ok, res_pure_eq]
            · by_cases b2 : p[1] < p[0]
              · have hd2 : decide (p[1] < p[0]) = true := decide_eq_true b2
                simp only [b1, hd2, ite_true, ite_false, res_bind_ok, res_pure_eq]
              · have b3 : p[1] > Int64.ofInt s.size := by
                  rw [gt_iff_lt, int64_lt_iff_toInt, hssz]
                  rw [int64_lt_iff_toInt] at b1 b2
                  have h0i : (0 : I64).toInt = 0 := rfl
                  omega
                have hd2 : decide (p[1] < p[0]) = false := decide_eq_false b2
                have hd3 : decide (p[1] > Int64.ofInt s.size) = true := decide_eq_true b3
                simp only [b1, hd2, hd3, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
        · have hge : u8ToI64 (repl[1]'h1lt - (48 : U8)) ≥ odinMinI64 nCaps (Int64.ofInt caps.size) := by
            rw [ge_iff_le, int64_le_iff_toInt, hgid_toInt, hmin_toInt]; omega
          simp only [hge, ite_true, hgid, dite_false, res_bind_ok, res_bind_ub, res_pure_eq]
      · have heq2' : (Int64.ofInt (2 : Nat) == (2 : I64)) = true := rfl
        by_cases hc0 : (repl[0]'h0lt == (92 : U8) || repl[0]'h0lt == (36 : U8)) = true
        · have hc0_t : (if (repl[0]'h0lt == (92 : U8)) = true then Result.ok true else Result.ok (repl[0]'h0lt == (36 : U8))) = Result.ok true := by
            cases hA : (repl[0]'h0lt == (92 : U8)) <;> simp_all
          by_cases hc1 : repl[1]'h1lt ≥ (48 : U8)
          · have hc2 : ¬ (repl[1]'h1lt ≤ (57 : U8)) := by
              intro hle
              have htrue : (((repl[0]'h0lt == (92 : U8) || repl[0]'h0lt == (36 : U8)) && (48 : U8) ≤ repl[1]'h1lt) && repl[1]'h1lt ≤ (57 : U8)) = true := by
                simp [hc0, hc1, hle]
              exact hpat htrue
            have hd1 : decide (repl[1]'h1lt ≥ (48 : U8)) = true := decide_eq_true hc1
            have hd2 : decide (repl[1]'h1lt ≤ (57 : U8)) = false := decide_eq_false hc2
            simp only [heq2', hc0_t, hd1, hd2, hpat, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
            cases hasBackslashOrDollar repl <;> simp
          · have hd1 : decide (repl[1]'h1lt ≥ (48 : U8)) = false := decide_eq_false hc1
            simp only [heq2', hc0_t, hd1, hpat, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
            cases hasBackslashOrDollar repl <;> simp
        · have hc0_f : (if (repl[0]'h0lt == (92 : U8)) = true then Result.ok true else Result.ok (repl[0]'h0lt == (36 : U8))) = Result.ok false := by
            cases hA : (repl[0]'h0lt == (92 : U8)) <;> cases hB : (repl[0]'h0lt == (36 : U8)) <;> simp_all
          simp only [heq2', hc0_f, hpat, Bool.false_eq_true, ite_true, ite_false, res_bind_ok, res_pure_eq]
          cases hasBackslashOrDollar repl <;> simp
    · have hne2 : (Int64.ofInt (repl.size : Int) == (2 : I64)) = false := by
        apply beq_false_of_ne
        intro heq
        have := congrArg Int64.toInt heq
        rw [hsz] at this
        have h2i : (2 : I64).toInt = 2 := rfl
        omega
      simp only [h2, dite_false, hne2, Bool.false_eq_true, ite_false]
      cases hasBackslashOrDollar repl <;> simp
  refine ⟨hexact, ?_⟩
  intro repl s caps nCaps out hrepl hs hcaps hdirect
  rw [re_write_repl_caps_exact (repl.size + 1) #[] repl s caps nCaps hrepl hs hcaps (Nat.le_refl _)]
  simp only [Array.empty_append]
  congr 2
  unfold fullMatchReplSpec at hdirect
  by_cases h2 : repl.size = 2
  · simp only [h2, dite_true] at hdirect
    have h0lt : 0 < repl.size := by omega
    have h1lt : 1 < repl.size := by omega
    by_cases hpat : (((repl[0]'h0lt == (92 : U8) || repl[0]'h0lt == (36 : U8)) && (48 : U8) ≤ repl[1]'h1lt) && repl[1]'h1lt ≤ (57 : U8)) = true
    · simp only [hpat, ite_true] at hdirect
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpat
      rcases hpat with ⟨⟨hc0, hc1_lo⟩, hc1_hi⟩
      have hc0_or : (repl[0]'h0lt == (92 : U8) || repl[0]'h0lt == (36 : U8)) = true := by rcases hc0 with h | h <;> simp [h]
      unfold replCapsSpec
      rw [replCapsLoopSpec_unfold]
      have h2nlt : ¬ (2 < repl.size) := by omega
      simp only [h0lt, dite_true, hc0_or, h1lt, and_self, hc1_lo, hc1_hi, decide_true, Bool.and_self, ite_true]
      split at hdirect
      · rename_i hg
        cases hdirect
        simp only [hg, dite_true, Array.empty_append]
        rw [replCapsLoopSpec_unfold]
        simp [h2nlt]
      · rename_i hng
        cases hdirect
        simp only [hng, dite_false]
        rw [replCapsLoopSpec_unfold]
        simp [h2nlt]
    · simp only [hpat, Bool.false_eq_true, ite_false] at hdirect
      split at hdirect
      · rename_i hno
        cases hdirect
        have hno_all : ∀ (j : Nat) (hj : j < repl.size), repl[j]'hj ≠ (92 : U8) ∧ repl[j]'hj ≠ (36 : U8) := by
          intro j hj
          have hany : repl.toList.any (fun b => b == (92 : U8) || b == (36 : U8)) = false := by
            unfold hasBackslashOrDollar at hno
            cases h : repl.toList.any (fun b => b == (92 : U8) || b == (36 : U8)) <;> simp [h] at hno ⊢
          have hall : ∀ (i : Nat) (hi : i < repl.size), ¬ ((repl[i]'hi == (92 : U8) || repl[i]'hi == (36 : U8)) = true) := by
            intro i hi htrue
            have : repl.toList.any (fun b => b == (92 : U8) || b == (36 : U8)) = true :=
              List.any_eq_true.mpr ⟨repl[i]'hi, Array.getElem_mem_toList hi, htrue⟩
            rw [this] at hany; cases hany
          have hni := hall j hj
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hni
          exact hni
        unfold replCapsSpec
        rw [replCapsLoopSpec_no_meta repl s caps nCaps hno_all 0 (Nat.zero_le _) #[]]
        simp
      · cases hdirect
  · simp only [h2, dite_false] at hdirect
    split at hdirect
    · rename_i hno
      cases hdirect
      have hno_all : ∀ (j : Nat) (hj : j < repl.size), repl[j]'hj ≠ (92 : U8) ∧ repl[j]'hj ≠ (36 : U8) := by
        intro j hj
        have hany : repl.toList.any (fun b => b == (92 : U8) || b == (36 : U8)) = false := by
          unfold hasBackslashOrDollar at hno
          cases h : repl.toList.any (fun b => b == (92 : U8) || b == (36 : U8)) <;> simp [h] at hno ⊢
        have hall : ∀ (i : Nat) (hi : i < repl.size), ¬ ((repl[i]'hi == (92 : U8) || repl[i]'hi == (36 : U8)) = true) := by
          intro i hi htrue
          have : repl.toList.any (fun b => b == (92 : U8) || b == (36 : U8)) = true :=
            List.any_eq_true.mpr ⟨repl[i]'hi, Array.getElem_mem_toList hi, htrue⟩
          rw [this] at hany; cases hany
        have hni := hall j hj
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hni
        exact hni
      unfold replCapsSpec
      rw [replCapsLoopSpec_no_meta repl s caps nCaps hno_all 0 (Nat.zero_le _) #[]]
      simp
    · cases hdirect

/-- Theorem 31: Concrete template substitution verification: `\0`–`\9` and `$0`–`$9` equivalence, `\\1` escaping, trailing `\`/`$`, out-of-range `$9`, unset `{-1, -1}` capture, and `full_match_repl` fast paths. -/
theorem repl_template_features_and_edge_cases :
    let caps : OdinSlice (Vector I64 2) := #[#v[(0 : I64), (6 : I64)], #v[(2 : I64), (4 : I64)], #v[(-1 : I64), (-1 : I64)]]
    (re_write_repl_caps 16 (some #[]) wReplMixed wSampleSrc caps 3 = .ok (some wOutMixed)) ∧
    (re_write_repl_caps 8 (some #[]) wReplDollar1 wSampleSrc caps 3 =
      re_write_repl_caps 8 (some #[]) wReplBack1 wSampleSrc caps 3) ∧
    (re_write_repl_caps 8 (some #[]) wReplEscBs1 wSampleSrc caps 3 = .ok (some wOutBs1)) ∧
    (re_write_repl_caps 8 (some #[]) wReplTrailBs wSampleSrc caps 3 = .ok (some wReplTrailBs)) ∧
    (re_write_repl_caps 8 (some #[]) wReplTrailDollar wSampleSrc caps 3 = .ok (some wReplTrailDollar)) ∧
    (re_write_repl_caps 8 (some #[]) wReplDollar9 wSampleSrc caps 3 = .ok (some #[])) ∧
    (full_match_repl wReplPlain wSampleSrc caps 3 = .ok (wReplPlain, true)) ∧
    (full_match_repl wReplDollar1 wSampleSrc caps 3 = .ok (#[99, 100], true)) ∧
    (full_match_repl wReplDollar9 wSampleSrc caps 3 = .ok (#[], true)) ∧
    (full_match_repl (#[36, 50] : OdinString) wSampleSrc caps 3 = .ok (#[], true)) := by
  intro caps
  have hm1 : (-1 : I64).toInt = -1 := by decide
  have hc0 : capSliceSpec wSampleSrc #v[(0 : I64), (6 : I64)] = wSampleSrc := by decide
  have hc1 : capSliceSpec wSampleSrc #v[(2 : I64), (4 : I64)] = #[99, 100] := by decide
  have hc2 : capSliceSpec wSampleSrc #v[(-1 : I64), (-1 : I64)] = #[] := by
    unfold capSliceSpec; simp [hm1]
  dsimp only [caps]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [re_write_repl_caps_exact _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
    simp [replCapsSpec, replCapsLoopSpec, replCapsLoopGo, wReplMixed, wOutMixed, hc0, hc1, hc2]
    decide
  · rw [re_write_repl_caps_exact _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
        re_write_repl_caps_exact _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
    simp [replCapsSpec, replCapsLoopSpec, replCapsLoopGo, wReplDollar1, wReplBack1, hc1]
  · rw [re_write_repl_caps_exact _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]; decide
  · rw [re_write_repl_caps_exact _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]; decide
  · rw [re_write_repl_caps_exact _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]; decide
  · rw [re_write_repl_caps_exact _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]; decide
  · rw [full_match_repl_exact_and_sound.1 _ _ _ _ (by decide) (by decide) (by decide)]; decide
  · rw [full_match_repl_exact_and_sound.1 _ _ _ _ (by decide) (by decide) (by decide)]; decide
  · rw [full_match_repl_exact_and_sound.1 _ _ _ _ (by decide) (by decide) (by decide)]; decide
  · rw [full_match_repl_exact_and_sound.1 _ _ _ _ (by decide) (by decide) (by decide)]
    unfold fullMatchReplSpec; simp [hc2]

/-- Theorem 32: Fix-correctness for patched replacement templates (`re_write_repl_caps`, `full_match_repl`):
    (1) CRITICAL OOB UB on `n_caps > len(caps)` is completely eliminated in BOTH `full_match_repl` AND `re_write_repl_caps`:
        for ALL `s`, ALL `caps` with `caps.size = 1`, and ANY `nCaps ≥ 2` (or arbitrary `nCaps`), `"$1"` returns `.ok (#[], true)` / `.ok (some #[])` with ZERO OOB UB!
    (2) Universally, for ANY `nCaps > len(caps)`, `full_match_repl` and `re_write_repl_caps` behave identically to clamping `nCaps` to `len(caps)`.
    (3) Existing template behavior and nil-builder semantics remain preserved. -/
theorem repl_bugfixes :
    (∀ s (caps : OdinSlice (Vector I64 2)) (nCaps : I64),
      caps.size = 1 → (s.size : Int) ≤ i64MaxInt →
      full_match_repl wReplDollar1 s caps nCaps = .ok (#[], true) ∧
      re_write_repl_caps 4 (some #[]) wReplDollar1 s caps nCaps = .ok (some #[])) ∧
    (∀ repl s (caps : OdinSlice (Vector I64 2)) (nCaps : I64),
      (repl.size : Int) ≤ i64MaxInt - 2 → (s.size : Int) ≤ i64MaxInt →
      (caps.size : Int) ≤ i64MaxInt → (caps.size : Int) ≤ nCaps.toInt →
      full_match_repl repl s caps nCaps = full_match_repl repl s caps (Int64.ofInt caps.size) ∧
      re_write_repl_caps (repl.size + 1) (some #[]) repl s caps nCaps =
        re_write_repl_caps (repl.size + 1) (some #[]) repl s caps (Int64.ofInt caps.size)) ∧
    (re_write_repl 4 none #[] #[] = .ok none ∧
     re_write_repl 4 none wReplDollar9 #[] = .ok none ∧
     re_write_repl 4 none wReplA #[] = .ub "nil pointer dereference") := by
  refine ⟨?_, ?_, ?_⟩
  · intro s caps nCaps hsz hs
    have hcsz : (caps.size : Int) ≤ i64MaxInt := by unfold i64MaxInt; omega
    constructor
    · rw [full_match_repl_exact_and_sound.1 wReplDollar1 s caps nCaps (by decide) hs hcsz]
      unfold fullMatchReplSpec wReplDollar1
      simp [hsz]
    · rw [re_write_repl_caps_exact 4 #[] wReplDollar1 s caps nCaps (by decide) hs hcsz (by decide)]
      unfold replCapsSpec replCapsLoopSpec replCapsLoopGo wReplDollar1
      have hnot : ¬ ((1 : Int) < nCaps.toInt ∧ 1 < caps.size) := by omega
      simp [hnot, replCapsLoopGo]
  · intro repl s caps nCaps hrepl hs hcaps hge
    have hcsz : (Int64.ofInt (caps.size : Int)).toInt = caps.size := int64_toInt_ofInt_nonneg hcaps
    have hiff : ∀ g : Nat, (((g : Int) < nCaps.toInt ∧ g < caps.size) ↔
        ((g : Int) < (Int64.ofInt (caps.size : Int)).toInt ∧ g < caps.size)) := by
      intro g; rw [hcsz]; omega
    constructor
    · rw [full_match_repl_exact_and_sound.1 repl s caps nCaps (by omega) hs hcaps,
          full_match_repl_exact_and_sound.1 repl s caps (Int64.ofInt caps.size) (by omega) hs hcaps]
      congr 1
      unfold fullMatchReplSpec
      by_cases h2 : repl.size = 2
      · simp only [h2, dite_true]
        split
        · simp only [hiff]
        · rfl
      · simp only [h2, dite_false]
    · rw [re_write_repl_caps_exact _ #[] repl s caps nCaps hrepl hs hcaps (Nat.le_refl _),
          re_write_repl_caps_exact _ #[] repl s caps (Int64.ofInt caps.size) hrepl hs hcaps (Nat.le_refl _)]
      congr 2; congr 1
      unfold replCapsSpec replCapsLoopSpec
      have hgo : ∀ rem i acc,
          replCapsLoopGo repl s caps nCaps i acc rem =
          replCapsLoopGo repl s caps (Int64.ofInt caps.size) i acc rem := by
        intro rem
        induction rem with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro i acc
          unfold replCapsLoopGo
          by_cases h : i < repl.size
          · simp only [h, dite_true]
            by_cases h1 : (repl[i]'h == 92 || repl[i]'h == 36) = true ∧ i + 1 < repl.size
            · simp only [h1, dite_true]
              by_cases hdig : ((48 : U8) ≤ repl[i + 1]'h1.2 && repl[i + 1]'h1.2 ≤ (57 : U8)) = true
              · simp only [hdig, ite_true, hiff]
                exact ih _ _
              · simp only [hdig, ite_false]
                by_cases hbs : (repl[i]'h == 92 && repl[i + 1]'h1.2 == 92) = true
                · simp only [hbs, ite_true]; exact ih _ _
                · simp only [hbs, ite_false]; exact ih _ _
            · simp only [h1, dite_false]; exact ih _ _
          · simp only [h, dite_false]
      exact hgo repl.size 0 #[]
  · refine ⟨?_, ?_, ?_⟩
    · unfold re_write_repl; unfold whileLoop
      have hlen0 : sliceLen (#[] : OdinString) = .ok (0 : I64) := by decide
      simp only [hlen0, res_bind_ok, res_bind_ub, res_pure_eq]; decide
    · unfold re_write_repl wReplDollar9
      have hlen2 : sliceLen (#[36, 57] : OdinString) = .ok (2 : I64) := by decide
      have hlen0 : sliceLen (#[] : OdinSlice OdinString) = .ok (0 : I64) := by decide
      have hg0 : sliceGet (#[36, 57] : OdinString) (0 : I64) = .ok (36 : U8) := by decide
      have hg1 : sliceGet (#[36, 57] : OdinString) (1 : I64) = .ok (57 : U8) := by decide
      have hu9 : u8ToI64 ((57 : U8) - (48 : U8)) = (9 : I64) := by decide
      unfold whileLoop
      simp only [hlen2, hlen0, hg0, hg1, hu9, res_bind_ok, res_bind_ub, res_pure_eq]
      unfold whileLoop
      simp only [hlen2, res_bind_ok, res_bind_ub, res_pure_eq]; decide
    · unfold re_write_repl wReplA
      have hlen1 : sliceLen (#[97] : OdinString) = .ok (1 : I64) := by decide
      have hg0 : sliceGet (#[97] : OdinString) (0 : I64) = .ok (97 : U8) := by decide
      unfold whileLoop
      simp only [hlen1, hg0, derefMut, res_bind_ok, res_bind_ub, res_pure_eq]; decide

end TinyQueryVerified.Stage25RegexpProof
