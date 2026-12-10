import TinyQueryVerified.Stage9.ReadBitsCaptured
import TinyQueryVerified.Stage9.ReadBitsSpec
import LeadinTheory

namespace TinyQueryVerified.Stage9.ReadBitsProof

open LeadinTrusted
open TinyQueryVerified.Stage9.ReadBitsCaptured
open TinyQueryVerified.Stage9.ReadBitsSpec

-- ============================================================
-- Private helpers (none of these appear in exported statements)
-- ============================================================

private theorem i64_ofInt_toInt_of_bounds {x : Int} (h0 : 0 ≤ x)
    (h1 : x ≤ i64MaxInt) : (Int64.ofInt x).toInt = x := by
  apply int64_toInt_ofInt_of_range
  · omega
  · unfold i64MaxInt at h1
    omega

private theorem i64_add_toInt {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hmod : (Int64.ofInt (a.toInt + b.toInt)).toInt = a.toInt + b.toInt :=
    int64_toInt_ofInt_of_range hlo hhi
  have hadd : a + b = Int64.ofInt (a.toInt + b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_add]
    simpa [Int64.toInt_ofInt] using hmod.symm
  rw [hadd]
  exact hmod

private theorem i64_add_const_toInt {a : I64} {c : Int} {b : I64}
    (hb : b.toInt = c)
    (hlo : i64MinInt ≤ a.toInt + c)
    (hhi : a.toInt + c ≤ i64MaxInt) :
    (a + b).toInt = a.toInt + c := by
  have h := i64_add_toInt (a := a) (b := b)
    (by unfold i64MinInt at hlo; omega) (by unfold i64MaxInt at hhi; omega)
  omega

private theorem i64_add_toInt_of_max {a b : I64}
    (hlo : i64MinInt ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt ≤ i64MaxInt) :
    (a + b).toInt = a.toInt + b.toInt :=
  i64_add_toInt (by unfold i64MinInt at hlo; omega)
    (by unfold i64MaxInt at hhi; omega)

private theorem i64_mul8_ofInt_toInt {s : Nat} (hs : s ≤ 7) :
    (((8 : I64) * (Int64.ofInt (s : Int))).toInt) = 8 * (s : Int) := by
  have h1 : (Int64.ofInt (s : Int)).toInt = (s : Int) :=
    Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hprod : (Int64.ofInt (8 * (s : Int))).toInt = 8 * (s : Int) :=
    Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hadd : (8 : I64) * (Int64.ofInt (s : Int)) = Int64.ofInt (8 * (s : Int)) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_mul, h1, hprod]
    have h8 : ((8 : I64).toInt) = (8 : Int) := rfl
    rw [h8]
    apply Int.bmod_eq_of_le <;> omega
  rw [hadd]
  exact hprod

private theorem i64ToU64_toNat_of_nonneg {x : I64} (hx0 : 0 ≤ x.toInt) (hx1 : x.toInt < 2 ^ 63) :
    (i64ToU64 x).toNat = x.toInt.toNat := by
  have hbv : x.toUInt64.toBitVec = x.toBitVec := rfl
  have h1 : x.toUInt64.toNat = x.toBitVec.toNat := by
    rw [← UInt64.toNat_toBitVec, hbv]
  have h2 : x.toInt = x.toBitVec.toInt := rfl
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

private theorem bv_toNat_of_nonneg {a : I64} (ha : 0 <= a.toInt) :
    a.toBitVec.toNat = a.toInt.toNat := by
  have hlt : 2 * a.toBitVec.toNat < 2 ^ 64 := by
    by_cases h : 2 * a.toBitVec.toNat < 2 ^ 64
    · exact h
    · exfalso
      have hge : a.toBitVec.toInt < 0 := by
        rw [BitVec.toInt_eq_toNat_cond]
        simp only [h, ↓reduceIte]
        have := a.toBitVec.isLt
        omega
      have h2 : a.toInt = a.toBitVec.toInt := rfl
      omega
  have e : a.toInt = a.toBitVec.toInt := rfl
  rw [e, BitVec.toInt_eq_toNat_cond]
  simp only [hlt, ↓reduceIte, Int.toNat_natCast]

private theorem i64_shr3_toInt {a : I64} : (a >>> (3 : I64)).toInt = a.toInt / 8 := by
  have h2 : (a >>> (3 : I64)).toInt =
      (a.toBitVec.sshiftRight' ((3 : I64).toBitVec.smod 64)).toInt := rfl
  rw [h2, BitVec.toInt_sshiftRight']
  have h3 : (((3 : I64).toBitVec.smod 64).toNat) = 3 := by decide
  rw [h3, Int.shiftRight_eq_div_pow]
  have h8 : (((2 ^ 3 : Nat) : Int)) = (8 : Int) := by decide
  rw [h8]
  rfl

private theorem i64_and7_toInt {a : I64} (ha : 0 <= a.toInt) :
    (a &&& (7 : I64)).toInt = a.toInt % 8 := by
  have hnat : ((a &&& (7 : I64)).toBitVec).toNat = a.toInt.toNat % 8 := by
    rw [Int64.toBitVec_and, BitVec.toNat_and]
    have h7 : ((7 : I64).toBitVec).toNat = 7 := by decide
    rw [h7, bv_toNat_of_nonneg ha]
    exact Nat.and_two_pow_sub_one_eq_mod a.toInt.toNat 3
  have hlt8 : ((a &&& (7 : I64)).toBitVec).toNat < 8 := by
    rw [hnat]; exact Nat.mod_lt _ (by omega)
  have htoInt : (a &&& (7 : I64)).toInt = (((a &&& (7 : I64)).toBitVec).toNat : Int) := by
    have e : (a &&& (7 : I64)).toInt = (a &&& (7 : I64)).toBitVec.toInt := rfl
    rw [e, BitVec.toInt_eq_toNat_cond]
    have hlt : 2 * ((a &&& (7 : I64)).toBitVec).toNat < 2 ^ 64 := by omega
    simp only [hlt, ↓reduceIte]
  rw [htoInt, hnat]
  omega

private theorem u64ToI64_ofNat_toInt {k : Nat} (hk : k < 2 ^ 63) :
    (u64ToI64 (UInt64.ofNat k)).toInt = (k : Int) := by
  have e : u64ToI64 (UInt64.ofNat k) = Int64.ofNat k := rfl
  rw [e]
  exact Int64.toInt_ofNat_of_lt hk

private theorem ofNat_toNat_of_lt {s : Nat} (hs : s < 2 ^ 64) :
    (UInt64.ofNat s).toNat = s := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hs

private theorem lt_two_pow_64_of_le_64 {x : Nat} (hx : x <= 64) : x < 2 ^ 64 := by
  have h64 : (64 : Nat) < 2 ^ 64 := by decide
  omega

private theorem u8ToU64_toNat (b : U8) : (u8ToU64 b).toNat = b.toNat := by
  simp [u8ToU64]

private theorem sliceLen_ok {α : Type u} (s : Array α) (h : (s.size : Int) <= i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  simp only [show ¬ ((s.size : Int) > i64MaxInt) by omega, ↓reduceIte]

private theorem sliceGet_ok {α : Type u} (s : Array α) (idx : I64)
    (h0 : 0 <= idx.toInt) (h1 : idx.toInt.toNat < s.size) :
    sliceGet s idx = .ok (s[idx.toInt.toNat]'h1) := by
  unfold sliceGet
  simp only [show ¬ idx.toInt < 0 by omega, h1, ↓reduceDIte]

private theorem u64Shl_ok (a b : U64) (hb : b.toNat < 64) : u64Shl a b = .ok (a <<< b) := by
  unfold u64Shl
  simp only [show ¬ b.toNat >= 64 by omega, ↓reduceIte]

private theorem u64Shr_ok (a b : U64) (hb : b.toNat < 64) : u64Shr a b = .ok (a >>> b) := by
  unfold u64Shr
  simp only [show ¬ b.toNat >= 64 by omega, ↓reduceIte]

private theorem i64Shr3_ok (a : I64) : i64Shr a (3 : I64) = .ok (a >>> (3 : I64)) := by
  unfold i64Shr
  simp only [show (((3 : I64).toInt < 0) || ((3 : I64).toInt >= 64)) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  rw [show Int64.ofInt ((3 : I64).toInt) = (3 : I64) by decide]

-- ============================================================
-- Little-endian partial sums at the Nat level
-- ============================================================

/-- Byte value at `idx` as a Nat, zero out of bounds. -/
private def byteNat (data : OdinSlice U8) (idx : Nat) : Nat :=
  if h : idx < data.size then (data[idx]'h).toNat else 0

private theorem byteNat_eq_byteOrZero (data : OdinSlice U8) (idx : Nat) :
    byteNat data idx = (byteOrZero data idx).toNat := by
  by_cases h : idx < data.size <;> simp [byteNat, byteOrZero, h]

private theorem byteNat_lt (data : OdinSlice U8) (idx : Nat) : byteNat data idx < 256 := by
  unfold byteNat
  split
  · exact UInt8.toNat_lt _
  · omega

/-- Sum of the first `k` bytes starting at `n`, little-endian. -/
private def lePartial (data : OdinSlice U8) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => lePartial data n k + byteNat data (n + k) * 256 ^ k

private theorem pow256_eq (k : Nat) : (256 : Nat) ^ k = 2 ^ (8 * k) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl]
  exact (Nat.pow_mul 2 8 k).symm

private theorem lePartial_lt (data : OdinSlice U8) (n k : Nat) :
    lePartial data n k < 256 ^ k := by
  induction k with
  | zero => simp [lePartial]
  | succ k ih =>
    have hb := byteNat_lt data (n + k)
    have hpos : 0 < (256 : Nat) ^ k := Nat.pow_pos (by omega)
    have hle : byteNat data (n + k) * 256 ^ k ≤ 255 * 256 ^ k :=
      Nat.mul_le_mul_right _ (by omega)
    have hsucc : (256 : Nat) ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k
    show lePartial data n (k + 1) < 256 ^ (k + 1)
    rw [show lePartial data n (k + 1) =
      lePartial data n k + byteNat data (n + k) * 256 ^ k from rfl, hsucc]
    omega

private theorem lePartial_testBit (data : OdinSlice U8) (n k j : Nat) (hj : j < 8 * k) :
    Nat.testBit (lePartial data n k) j =
      Nat.testBit (byteNat data (n + j / 8)) (j % 8) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    have hlt : lePartial data n k < 2 ^ (8 * k) := by
      rw [← pow256_eq k]; exact lePartial_lt data n k
    have hsucc : lePartial data n (k + 1) =
        2 ^ (8 * k) * byteNat data (n + k) + lePartial data n k := by
      show lePartial data n k + byteNat data (n + k) * 256 ^ k = _
      rw [pow256_eq k, Nat.add_comm, Nat.mul_comm]
    rw [hsucc, Nat.testBit_two_pow_mul_add _ hlt]
    split
    · rename_i hjk
      rw [ih j (by omega)]
    · rename_i hjk
      have hdiv : j / 8 = k := by omega
      have hmod : j % 8 = j - 8 * k := by omega
      rw [hdiv, hmod]

private theorem lePartial8_eq (data : OdinSlice U8) (n : Nat) (hn : n + 8 <= data.size) :
    lePartial data n 8 =
      ((data[n]'(by omega)).toNat) + ((data[n + 1]'(by omega)).toNat) * 256 +
      ((data[n + 2]'(by omega)).toNat) * 65536 + ((data[n + 3]'(by omega)).toNat) * 16777216 +
      ((data[n + 4]'(by omega)).toNat) * 4294967296 +
      ((data[n + 5]'(by omega)).toNat) * 1099511627776 +
      ((data[n + 6]'(by omega)).toNat) * 281474976710656 +
      ((data[n + 7]'(by omega)).toNat) * 72057594037927936 := by
  have hb : ∀ i (h : n + i < data.size),
      byteNat data (n + i) = ((data[n + i]'h).toNat) := by
    intro i h
    unfold byteNat
    split
    · rfl
    · omega
  have hb0 := hb 0 (by omega)
  have hb1 := hb 1 (by omega)
  have hb2 := hb 2 (by omega)
  have hb3 := hb 3 (by omega)
  have hb4 := hb 4 (by omega)
  have hb5 := hb 5 (by omega)
  have hb6 := hb 6 (by omega)
  have hb7 := hb 7 (by omega)
  show ((((0 + byteNat data (n + 0) * 256 ^ 0) + byteNat data (n + 1) * 256 ^ 1) +
      byteNat data (n + 2) * 256 ^ 2) + byteNat data (n + 3) * 256 ^ 3) +
    byteNat data (n + 4) * 256 ^ 4 + byteNat data (n + 5) * 256 ^ 5 +
    byteNat data (n + 6) * 256 ^ 6 + byteNat data (n + 7) * 256 ^ 7 = _
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  simp only [Nat.add_zero]
  omega

private theorem or_shiftLeft {S b m : Nat} (hS : S < 2 ^ m) :
    S ||| (b <<< m) = S + b * 2 ^ m := by
  have h := Nat.shiftLeft_add_eq_or_of_lt hS b
  rw [Nat.shiftLeft_eq] at h
  rw [Nat.shiftLeft_eq, Nat.or_comm, ← h, Nat.add_comm]

private theorem testBit_false_of_ge {x m j : Nat} (hx : x < 2 ^ m) (hjm : m <= j) :
    Nat.testBit x j = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hle : (2 : Nat) ^ m <= 2 ^ j := Nat.pow_le_pow_right (by omega) hjm
  have hlt : x < 2 ^ j := by omega
  rw [Nat.div_eq_of_lt hlt]
  simp

private theorem maskU64_toNat {s : U64} (hs : s.toNat < 64) :
    (((1 : U64) <<< s) - 1).toNat = 2 ^ s.toNat - 1 := by
  rw [UInt64.toNat_sub, UInt64.toNat_shiftLeft]
  have h1 : ((1 : U64)).toNat = 1 := rfl
  rw [h1]
  have hmod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs
  rw [hmod]
  have hlt : (1 : Nat) <<< s.toNat < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have h2 : (2 : Nat) ^ s.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    omega
  have h64 : (64 : Nat) < 2 ^ 64 := by decide
  have hlt' : (2 : Nat) ^ s.toNat < 2 ^ 64 := by
    have h2 : (2 : Nat) ^ s.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    omega
  have e : (1 : Nat) <<< s.toNat = 2 ^ s.toNat := by rw [Nat.shiftLeft_eq]; omega
  rw [e, Nat.mod_eq_of_lt hlt']
  have hX1 : 1 ≤ (2 : Nat) ^ s.toNat := Nat.pow_pos (by omega)
  have hX2 : (2 : Nat) ^ s.toNat < 2 ^ 64 := hlt'
  calc (2 ^ 64 - 1 + 2 ^ s.toNat) % 2 ^ 64 = ((2 ^ s.toNat - 1) + 2 ^ 64) % 2 ^ 64 := by
        congr 1; omega
    _ = (2 ^ s.toNat - 1) % 2 ^ 64 := Nat.add_mod_right _ _
    _ = 2 ^ s.toNat - 1 := Nat.mod_eq_of_lt (by omega)

private theorem shrU_toNat {x : U64} {s : Nat} (hs : s < 64) :
    (x >>> UInt64.ofNat s).toNat = x.toNat >>> s := by
  rw [UInt64.toNat_shiftRight]
  have h64 : (64 : Nat) < 2 ^ 64 := by decide
  have h1 : (UInt64.ofNat s).toNat = s := ofNat_toNat_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt hs]

private theorem shlU_toNat {x : U64} {s : Nat} (hs : s < 64) :
    (x <<< UInt64.ofNat s).toNat = (x.toNat <<< s) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft]
  have h64 : (64 : Nat) < 2 ^ 64 := by decide
  have h1 : (UInt64.ofNat s).toNat = s := ofNat_toNat_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt hs]

-- ============================================================
-- The padded loader: loop characterization
-- ============================================================

/-- The loop body of captured `load_u64_padded`, factored out
(definitionally equal to the captured lambda). -/
private def padBody (data : OdinSlice U8) (off : I64) (i : I64) (acc : U64) :
    Result (LoopStep U64 U64) := do
  let mut v : U64 := acc
  if ((off + i) < (← sliceLen (data))) then do
    let __asgn_4 : U64 := (← u64Shl ((u8ToU64 ((← sliceGet (data) ((off + i))))))
      ((i64ToU64 (((8 : I64) * i)))))
    let __upd_5 : U64 := (v ||| __asgn_4)
    v := __upd_5
  return LoopStep.cont v

private theorem padLoopAux {data : OdinSlice U8} {off : I64}
    (hsize : (data.size : Int) <= i64MaxInt) (hoff0 : 0 <= off.toInt)
    (hoff8 : off.toInt + 8 <= i64MaxInt) :
    ∀ (rem : Nat) (cur : Int) (s : Nat) (acc : U64),
      cur = (s : Int) → s + rem = 8 →
      acc.toNat = lePartial data off.toInt.toNat s →
      ∃ acc', rangeLoopNat cur rem acc (padBody data off) = .ok (.done acc') ∧
        acc'.toNat = lePartial data off.toInt.toNat 8 := by
  intro rem
  induction rem with
  | zero =>
    intro cur s acc hcur hs hacc
    have hs8 : s = 8 := by omega
    subst hs8
    exact ⟨acc, rfl, hacc⟩
  | succ rem ih =>
    intro cur s acc hcur hs hacc
    have hs7 : s ≤ 7 := by omega
    have hcur0 : 0 <= cur := by omega
    have hcurInt : (Int64.ofInt cur).toInt = cur :=
      i64_ofInt_toInt_of_bounds (by omega) (by unfold i64MaxInt; omega)
    have hidxInt : (off + Int64.ofInt cur).toInt = off.toInt + cur := by
      have h := i64_add_toInt_of_max (a := off) (b := Int64.ofInt cur)
        (by rw [hcurInt]; unfold i64MinInt; omega)
        (by rw [hcurInt]; omega)
      rw [hcurInt] at h
      exact h
    have hbyteidx : (off.toInt + cur).toNat = off.toInt.toNat + s := by omega
    -- One loop step.
    have hstep : ∃ acc1, padBody data off (Int64.ofInt cur) acc = .ok (.cont acc1) ∧
        acc1.toNat = lePartial data off.toInt.toNat (s + 1) := by
      have hlen := sliceLen_ok data hsize
      have hlenInt : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
        i64_ofInt_toInt_of_bounds (by omega) hsize
      by_cases hlt : off.toInt + cur < (data.size : Int)
      · have hidxlt : off.toInt.toNat + s < data.size := by omega
        have hcond : (off + Int64.ofInt cur) < (Int64.ofInt (data.size : Int)) := by
          rw [Int64.lt_iff_toInt_lt, hidxInt, hlenInt]; exact hlt
        have h1lt : (off + Int64.ofInt cur).toInt.toNat < data.size := by
          rw [hidxInt, hbyteidx]; exact hidxlt
        have hget : sliceGet data (off + Int64.ofInt cur) =
            .ok (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt) :=
          sliceGet_ok data (off + Int64.ofInt cur) (by rw [hidxInt]; omega) h1lt
        have hshiftEq : i64ToU64 (((8 : I64) * Int64.ofInt cur)) = UInt64.ofNat (8 * s) := by
          have hm8 := i64_mul8_ofInt_toInt (s := s) hs7
          rw [hcur]
          apply UInt64.toNat_inj.mp
          rw [i64ToU64_toNat_of_nonneg (by rw [hm8]; omega) (by rw [hm8]; omega), hm8,
            ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega))]
          omega
        have hshl : u64Shl (u8ToU64 (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt))
            (i64ToU64 (((8 : I64) * Int64.ofInt cur))) =
            .ok ((u8ToU64 (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt)) <<<
              UInt64.ofNat (8 * s)) := by
          rw [hshiftEq]
          exact u64Shl_ok _ _ (by
            rw [ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega))]; omega)
        refine ⟨acc ||| ((u8ToU64 (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt)) <<<
          UInt64.ofNat (8 * s)), ?_, ?_⟩
        · unfold padBody
          simp only [hlen, LeadinTheory.result_bind_ok, hcond, ↓reduceIte, hget, hshl,
            LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
        · have hshlNat : ((u8ToU64 (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt)) <<<
              UInt64.ofNat (8 * s)).toNat =
              byteNat data (off.toInt.toNat + s) * 256 ^ s := by
            rw [shlU_toNat (by omega : 8 * s < 64), u8ToU64_toNat, Nat.shiftLeft_eq]
            have hbnd : (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt).toNat *
                2 ^ (8 * s) < 2 ^ 64 := by
              have hb1 : (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt).toNat ≤ 255 := by
                have := UInt8.toNat_lt (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt); omega
              have hb2 : (2 : Nat) ^ (8 * s) ≤ 2 ^ 56 :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hb3 : (255 : Nat) * 2 ^ 56 < 2 ^ 64 := by decide
              have := Nat.mul_le_mul hb1 hb2
              omega
            rw [Nat.mod_eq_of_lt hbnd, ← pow256_eq s]
            have hbEq : byteNat data (off + Int64.ofInt cur).toInt.toNat =
                (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt).toNat := by
              unfold byteNat
              rw [dif_pos h1lt]
            rw [← hbEq, show (off + Int64.ofInt cur).toInt.toNat = off.toInt.toNat + s by
              rw [hidxInt, hbyteidx]]
          rw [UInt64.toNat_or, hacc, hshlNat]
          have hSlt : lePartial data off.toInt.toNat s < 2 ^ (8 * s) := by
            rw [← pow256_eq s]; exact lePartial_lt data off.toInt.toNat s
          show lePartial data off.toInt.toNat s |||
              byteNat data (off.toInt.toNat + s) * 256 ^ s =
            lePartial data off.toInt.toNat (s + 1)
          rw [show lePartial data off.toInt.toNat (s + 1) =
            lePartial data off.toInt.toNat s +
              byteNat data (off.toInt.toNat + s) * 256 ^ s from rfl, pow256_eq s,
            ← Nat.shiftLeft_eq, or_shiftLeft hSlt, Nat.shiftLeft_eq]
      · have hcond : ¬ ((off + Int64.ofInt cur) < (Int64.ofInt (data.size : Int))) := by
          rw [Int64.lt_iff_toInt_lt, hidxInt, hlenInt]; exact hlt
        have hbyte : byteNat data (off.toInt.toNat + s) = 0 := by
          unfold byteNat
          rw [dif_neg (by omega : ¬ (off.toInt.toNat + s < data.size))]
        refine ⟨acc, ?_, ?_⟩
        · unfold padBody
          simp only [hlen, LeadinTheory.result_bind_ok, hcond, ↓reduceIte,
            LeadinTheory.result_pure_eq]
        · rw [hacc]
          show lePartial data off.toInt.toNat s =
            lePartial data off.toInt.toNat (s + 1)
          rw [show lePartial data off.toInt.toNat (s + 1) =
            lePartial data off.toInt.toNat s +
              byteNat data (off.toInt.toNat + s) * 256 ^ s from rfl, hbyte]
          simp
    obtain ⟨acc1, hbody, hacc1⟩ := hstep
    obtain ⟨acc', hloop, hacc'⟩ := ih (cur + 1) (s + 1) acc1 (by omega) (by omega) hacc1
    refine ⟨acc', ?_, hacc'⟩
    unfold rangeLoopNat
    simp only [hbody, LeadinTheory.result_bind_ok]
    exact hloop

private theorem load_u64_padded_auxform (data : OdinSlice U8) (off : I64) :
    load_u64_padded data off = (do
      match ← rangeLoop (0 : I64) (8 : I64) (0 : U64) (padBody data off) with
      | .ret r => return r
      | .done v => return v) := by
  unfold load_u64_padded
  rfl

private theorem load_u64_padded_eq {data : OdinSlice U8} {off : I64}
    (hsize : (data.size : Int) <= i64MaxInt) (hoff0 : 0 <= off.toInt)
    (hoff8 : off.toInt + 8 <= i64MaxInt) :
    load_u64_padded data off =
      .ok (UInt64.ofNat (lePartial data off.toInt.toNat 8)) := by
  obtain ⟨acc', hloopNat, hacc'⟩ := padLoopAux hsize hoff0 hoff8 8 0 0 (0 : U64)
    (by simp) (by omega) (by simp [lePartial])
  have hloop : rangeLoop (0 : I64) (8 : I64) (0 : U64) (padBody data off) =
      .ok (.done acc') := by
    unfold rangeLoop
    simp only [show ((0 : I64).toInt < (8 : I64).toInt) from by decide, ↓reduceIte,
      show ((0 : I64).toInt) = (0 : Int) from rfl,
      show ((8 : I64).toInt) = (8 : Int) from rfl,
      show ((8 : Int) - (0 : Int)).toNat = 8 from rfl]
    exact hloopNat
  rw [load_u64_padded_auxform, hloop]
  simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  have hlt64 : lePartial data off.toInt.toNat 8 < 2 ^ 64 := by
    have h := lePartial_lt data off.toInt.toNat 8
    rw [pow256_eq 8] at h
    exact h
  have haccEq : acc' = UInt64.ofNat (lePartial data off.toInt.toNat 8) := by
    apply UInt64.toNat_inj.mp
    rw [hacc', ofNat_toNat_of_lt hlt64]
  rw [haccEq]

private theorem load_u64_le_eq {data : OdinSlice U8} {off : I64}
    (hoff0 : 0 <= off.toInt) (hoff8 : off.toInt + 8 <= (data.size : Int)) :
    load_u64_le data off =
      .ok (UInt64.ofNat (lePartial data off.toInt.toNat 8)) := by
  have h2 : off.toInt.toNat + 8 <= data.size := by omega
  unfold load_u64_le sliceLoadU64LE
  simp only [show ¬ off.toInt < 0 by omega, ↓reduceIte, h2, ↓reduceDIte]
  rw [lePartial8_eq data off.toInt.toNat h2]

-- ============================================================
-- The bit reader: closed-form value
-- ============================================================

/-- The value computed by `read_bits_u64` under well-formed inputs, in
closed form: the padded little-endian word at `m / 8` shifted right by
`m % 8`, spliced with byte `m / 8 + 8` when the field crosses the word
boundary, and masked to `w` bits when `w < 64`. -/
private def readBitsVal (data : OdinSlice U8) (m w : Nat) : U64 :=
  let L : U64 := UInt64.ofNat (lePartial data (m / 8) 8)
  let v1 : U64 := L >>> UInt64.ofNat (m % 8)
  let v2 : U64 := if m % 8 + w > 64 then
    v1 ||| (u8ToU64 (byteOrZero data (m / 8 + 8)) <<< UInt64.ofNat (64 - m % 8))
    else v1
  if w < 64 then v2 &&& (((1 : U64) <<< UInt64.ofNat w) - 1) else v2

private theorem read_bits_u64_eq {data : OdinSlice U8} {bit_pos width : I64}
    (hsize : (data.size : Int) <= i64MaxInt)
    (hbp0 : 0 <= bit_pos.toInt) (hw0 : 0 <= width.toInt)
    (hw64 : width.toInt <= 64)
    (hbound : (bit_pos.toInt + width.toInt + 7) / 8 <= (data.size : Int))
    (hbp8 : bit_pos.toInt / 8 + 8 <= i64MaxInt) :
    read_bits_u64 data bit_pos width =
      .ok (readBitsVal data bit_pos.toInt.toNat width.toInt.toNat) := by
  generalize hPdef : bit_pos.toInt = P
  generalize hWdef : width.toInt = W
  generalize hmdef : P.toNat = m
  generalize hwdef : W.toNat = w
  have hPeq : ((m : Int)) = P := by omega
  have hWeq : ((w : Int)) = W := by omega
  have hMaxEq : i64MaxInt = 2 ^ 63 - 1 := rfl
  have hMinEq : i64MinInt = -(2 ^ 63) := rfl
  have hPmem : P ≤ i64MaxInt := by
    have hmem := (int64_toInt_mem bit_pos).2
    omega
  have hB0 : (0 : Int) ≤ P / 8 := by omega
  have hBmax : P / 8 ≤ i64MaxInt := by omega
  have hbp8' : P / 8 + 8 ≤ i64MaxInt := by omega
  have hdiv8 : ((m / 8 : Nat) : Int) = P / 8 := by omega
  have hmod8 : ((m % 8 : Nat) : Int) = P % 8 := by omega
  by_cases hwz : width.toInt = 0
  · -- width = 0: early return 0; the closed form also masks to 0.
    have hwidthEq : width = (0 : I64) := Int64.toInt_inj.mp hwz
    have hw0nat : w = 0 := by omega
    unfold read_bits_u64
    simp only [hwidthEq]
    simp only [show ((0 : I64) == (0 : I64)) = true from rfl, ↓reduceIte,
      LeadinTheory.result_pure_eq]
    unfold readBitsVal
    rw [hw0nat]
    simp only [show (0 : Nat) < 64 by omega, ↓reduceIte]
    have hmask0 : (((1 : U64) <<< UInt64.ofNat 0) - 1) = 0 := by decide
    rw [hmask0]
    simp
  · -- Common step values.
    have hShr3 : i64Shr bit_pos (3 : I64) = .ok (Int64.ofInt (P / 8)) := by
      rw [i64Shr3_ok]
      congr 1
      apply Int64.toInt_inj.mp
      rw [i64_shr3_toInt, hPdef, i64_ofInt_toInt_of_bounds hB0 hBmax]
    have hAnd7 : (bit_pos &&& (7 : I64)) = Int64.ofInt (P % 8) := by
      apply Int64.toInt_inj.mp
      rw [i64_and7_toInt hbp0, hPdef,
        i64_ofInt_toInt_of_bounds (by omega) (by unfold i64MaxInt; omega)]
    have hShEq : i64ToU64 (bit_pos &&& (7 : I64)) = UInt64.ofNat (m % 8) := by
      rw [hAnd7]
      apply UInt64.toNat_inj.mp
      have hof : (Int64.ofInt (P % 8)).toInt = P % 8 :=
        i64_ofInt_toInt_of_bounds (by omega) (by unfold i64MaxInt; omega)
      rw [i64ToU64_toNat_of_nonneg (by rw [hof]; omega) (by rw [hof]; omega), hof,
        ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega))]
      omega
    have hLen := sliceLen_ok data hsize
    have hLenInt : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
      i64_ofInt_toInt_of_bounds (by omega) hsize
    have hAdd8 : Int64.ofInt (P / 8) + (8 : I64) = Int64.ofInt (P / 8 + 8) := by
      apply Int64.toInt_inj.mp
      have hofB : (Int64.ofInt (P / 8)).toInt = P / 8 :=
        i64_ofInt_toInt_of_bounds hB0 hBmax
      have hofB8 : (Int64.ofInt (P / 8 + 8)).toInt = P / 8 + 8 :=
        i64_ofInt_toInt_of_bounds (by omega) hbp8'
      rw [i64_add_const_toInt (a := Int64.ofInt (P / 8)) (c := 8) (b := (8 : I64)) rfl
        (by rw [hofB]; unfold i64MinInt; omega)
        (by rw [hofB]; omega),
        hofB, hofB8]
    have hByteI_toInt : (Int64.ofInt (P / 8)).toInt = P / 8 :=
      i64_ofInt_toInt_of_bounds hB0 hBmax
    have hByteI_toNat : (Int64.ofInt (P / 8)).toInt.toNat = m / 8 := by
      rw [hByteI_toInt]; omega
    -- Splice condition equivalence (Int64 form ↔ Nat form).
    have hU64toI64 : u64ToI64 (UInt64.ofNat (m % 8)) = Int64.ofInt ((m % 8 : Nat) : Int) := by
      apply Int64.toInt_inj.mp
      rw [u64ToI64_ofNat_toInt (by omega),
        i64_ofInt_toInt_of_bounds (by omega) (by unfold i64MaxInt; omega)]
    have hSpliceInt : (u64ToI64 (UInt64.ofNat (m % 8)) + width).toInt =
        ((m % 8 : Nat) : Int) + W := by
      have hofmod : (Int64.ofInt ((m % 8 : Nat) : Int)).toInt = ((m % 8 : Nat) : Int) :=
        i64_ofInt_toInt_of_bounds (by omega) (by unfold i64MaxInt; omega)
      rw [hU64toI64]
      have hlo : i64MinInt ≤ (Int64.ofInt ((m % 8 : Nat) : Int)).toInt + width.toInt := by
        rw [hofmod]; unfold i64MinInt; omega
      have hhi : (Int64.ofInt ((m % 8 : Nat) : Int)).toInt + width.toInt ≤ i64MaxInt := by
        rw [hofmod]; omega
      have h := i64_add_toInt_of_max (a := Int64.ofInt ((m % 8 : Nat) : Int)) (b := width)
        hlo hhi
      rw [hofmod, hWdef] at h
      exact h
    have hLoadLeOf : P / 8 + 8 <= (data.size : Int) →
        load_u64_le data (Int64.ofInt (P / 8)) =
          .ok (UInt64.ofNat (lePartial data (m / 8) 8)) := by
      intro hleB
      have h := load_u64_le_eq (data := data) (off := Int64.ofInt (P / 8))
        (by rw [hByteI_toInt]; exact hB0) (by rw [hByteI_toInt]; exact hleB)
      rwa [hByteI_toNat] at h
    have hLoadPadOf : load_u64_padded data (Int64.ofInt (P / 8)) =
        .ok (UInt64.ofNat (lePartial data (m / 8) 8)) := by
      have h := load_u64_padded_eq (data := data) (off := Int64.ofInt (P / 8)) hsize
        (by rw [hByteI_toInt]; exact hB0) (by rw [hByteI_toInt]; exact hbp8')
      rwa [hByteI_toNat] at h
    have hLoadIff : (Int64.ofInt (P / 8 + 8) <= Int64.ofInt (data.size : Int)) ↔
        (P / 8 + 8 <= (data.size : Int)) := by
      rw [Int64.le_iff_toInt_le, i64_ofInt_toInt_of_bounds (by omega) hbp8', hLenInt]
    have hShrOk : u64Shr (UInt64.ofNat (lePartial data (m / 8) 8)) (UInt64.ofNat (m % 8)) =
        .ok ((UInt64.ofNat (lePartial data (m / 8) 8)) >>> UInt64.ofNat (m % 8)) :=
      u64Shr_ok _ _ (by
        rw [ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega))]; omega)
    have hSpliceIff : ((u64ToI64 (UInt64.ofNat (m % 8)) + width) > (64 : I64)) ↔
        (m % 8 + w > 64) := by
      rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hSpliceInt,
        show ((64 : I64).toInt) = (64 : Int) from rfl]
      omega
    have hgetOf : m % 8 + w > 64 → sliceGet data (Int64.ofInt (P / 8 + 8)) =
        .ok (byteOrZero data (m / 8 + 8)) := by
      intro hsp
      have hidxlt : m / 8 + 8 < data.size := by omega
      have eidx : (Int64.ofInt (P / 8 + 8)).toInt.toNat = m / 8 + 8 := by
        rw [i64_ofInt_toInt_of_bounds (by omega) hbp8']; omega
      rw [sliceGet_ok data (Int64.ofInt (P / 8 + 8))
        (by rw [i64_ofInt_toInt_of_bounds (by omega) hbp8']; omega)
        (by rw [eidx]; exact hidxlt)]
      unfold byteOrZero
      rw [dif_pos hidxlt]
      congr
    have hshiftEqSplice : ((64 : U64) - UInt64.ofNat (m % 8)) =
        UInt64.ofNat (64 - m % 8) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub, ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega))]
      have h64 : (64 : Nat) < 2 ^ 64 := by decide
      rw [ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega))]
      calc (2 ^ 64 - m % 8 + 64) % 2 ^ 64 = ((64 - m % 8) + 2 ^ 64) % 2 ^ 64 := by
            congr 1; omega
        _ = (64 - m % 8) % 2 ^ 64 := Nat.add_mod_right _ _
        _ = 64 - m % 8 := Nat.mod_eq_of_lt (by omega)
    have hshlOf : m % 8 + w > 64 →
        u64Shl (u8ToU64 (byteOrZero data (m / 8 + 8)))
          ((64 : U64) - UInt64.ofNat (m % 8)) =
          .ok ((u8ToU64 (byteOrZero data (m / 8 + 8))) <<< UInt64.ofNat (64 - m % 8)) := by
      intro hsp
      rw [hshiftEqSplice]
      exact u64Shl_ok _ _ (by
        rw [ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega))]; omega)
    have hMaskIff : (width < (64 : I64)) ↔ (w < 64) := by
      rw [Int64.lt_iff_toInt_lt, show ((64 : I64).toInt) = (64 : Int) from rfl]
      omega
    have hshiftEqMask : i64ToU64 width = UInt64.ofNat w := by
      apply UInt64.toNat_inj.mp
      rw [i64ToU64_toNat_of_nonneg hw0 (by
        have hmem := (int64_toInt_mem width).2; omega),
        ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega))]
      omega
    have hshlMaskOf : w < 64 → u64Shl (1 : U64) (i64ToU64 width) =
        .ok ((1 : U64) <<< UInt64.ofNat w) := by
      intro hw64nat
      rw [hshiftEqMask]
      exact u64Shl_ok _ _ (by
        rw [ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega))]; omega)
    -- Main unfolding.
    unfold read_bits_u64 readBitsVal
    simp only [show ¬ ((width == (0 : I64)) = true) from by
      intro hh
      apply hwz
      have h1 : (width == (0 : I64)) = decide (width = 0) := rfl
      rw [h1] at hh
      have h2 : width = 0 := of_decide_eq_true hh
      rw [h2]
      rfl, ↓reduceIte]
    simp only [hShr3, hShEq, hLen, LeadinTheory.result_bind_ok, hAdd8,
      LeadinTheory.result_pure_eq]
    by_cases hleB : P / 8 + 8 <= (data.size : Int) <;>
      simp only [hLoadIff, hleB, ↓reduceIte, hLoadLeOf, hLoadPadOf, hByteI_toNat,
        LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] <;>
      simp only [hShrOk, LeadinTheory.result_bind_ok] <;>
      (by_cases hsp : m % 8 + w > 64 <;>
        simp only [hSpliceIff, hsp, ↓reduceIte, hgetOf, hshlOf,
          LeadinTheory.result_bind_ok]) <;>
      (by_cases hw64nat : w < 64 <;>
        simp only [hMaskIff, hw64nat, ↓reduceIte, hshlMaskOf, Bool.false_eq_true,
          LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq])

-- ============================================================
-- Bit-exactness of the closed form
-- ============================================================

private theorem readBitsVal_testBit (data : OdinSlice U8) (m w j : Nat)
    (hw : w <= 64) (hj : j < 64) :
    Nat.testBit (readBitsVal data m w).toNat j =
      (decide (j < w) && sliceBitAt data (m + j)) := by
  generalize hBdef : m / 8 = B
  generalize hsdef : m % 8 = s
  have hm : m = 8 * B + s := by omega
  have hs7 : s < 8 := by omega
  have hLlt : lePartial data B 8 < 2 ^ 64 := by
    have h := lePartial_lt data B 8
    rw [pow256_eq 8] at h
    exact h
  have hLtoNat : (UInt64.ofNat (lePartial data B 8)).toNat = lePartial data B 8 :=
    ofNat_toNat_of_lt hLlt
  have htL : ∀ t : Nat, t < 64 →
      Nat.testBit (lePartial data B 8) t = sliceBitAt data (8 * B + t) := by
    intro t ht
    have h1 := lePartial_testBit data B 8 t (by omega)
    have e1 : (8 * B + t) / 8 = B + t / 8 := by omega
    have e2 : (8 * B + t) % 8 = t % 8 := by omega
    unfold sliceBitAt
    rw [e1, e2, ← byteNat_eq_byteOrZero]
    exact h1
  have hv1bit_of_lt : s + j < 64 →
      Nat.testBit ((UInt64.ofNat (lePartial data B 8)) >>> UInt64.ofNat s).toNat j =
        sliceBitAt data (m + j) := by
    intro hlt
    rw [shrU_toNat (by omega : s < 64), hLtoNat, Nat.testBit_shiftRight, htL (s + j) hlt,
      show 8 * B + (s + j) = m + j by omega]
  have hv1bit_false : 64 ≤ s + j →
      Nat.testBit ((UInt64.ofNat (lePartial data B 8)) >>> UInt64.ofNat s).toNat j = false := by
    intro hge
    rw [shrU_toNat (by omega : s < 64), hLtoNat, Nat.testBit_shiftRight]
    exact testBit_false_of_ge hLlt hge
  unfold readBitsVal
  simp only [hBdef, hsdef]
  by_cases hjw : j < w
  · have hd : decide (j < w) = true := decide_eq_true hjw
    -- The masked-off case analysis shows the v2 bit equals the slice bit.
    have hv2 : Nat.testBit
        ((if s + w > 64 then
          ((UInt64.ofNat (lePartial data B 8)) >>> UInt64.ofNat s) |||
            ((u8ToU64 (byteOrZero data (B + 8))) <<< UInt64.ofNat (64 - s))
          else (UInt64.ofNat (lePartial data B 8)) >>> UInt64.ofNat s).toNat) j =
        sliceBitAt data (m + j) := by
      by_cases hsp : s + w > 64
      · simp only [hsp, ↓reduceIte]
        rw [UInt64.toNat_or, Nat.testBit_or]
        by_cases hlt : s + j < 64
        · have hfalse : Nat.testBit
              ((u8ToU64 (byteOrZero data (B + 8))) <<< UInt64.ofNat (64 - s)).toNat j = false := by
            have hs1 : 1 <= s := by omega
            rw [shlU_toNat (by omega : 64 - s < 64), u8ToU64_toNat, Nat.testBit_mod_two_pow,
              Nat.testBit_shiftLeft]
            simp [hj, show ¬ (j ≥ 64 - s) by omega]
          rw [hv1bit_of_lt hlt, hfalse]
          simp
        · have hge : 64 ≤ s + j := by omega
          have hs1 : 1 <= s := by omega
          have hspbit : Nat.testBit
              ((u8ToU64 (byteOrZero data (B + 8))) <<< UInt64.ofNat (64 - s)).toNat j =
              sliceBitAt data (m + j) := by
            rw [shlU_toNat (by omega : 64 - s < 64), u8ToU64_toNat, Nat.testBit_mod_two_pow,
              Nat.testBit_shiftLeft]
            have hslice : sliceBitAt data (m + j) =
                Nat.testBit (byteOrZero data (B + 8)).toNat (j - (64 - s)) := by
              unfold sliceBitAt
              have e1 : (m + j) / 8 = B + 8 := by omega
              have e2 : (m + j) % 8 = j - (64 - s) := by omega
              rw [e1, e2]
            rw [hslice]
            simp [hj, show (j ≥ 64 - s) by omega]
          rw [hv1bit_false hge, hspbit]
          simp
      · simp only [hsp, ↓reduceIte]
        have hlt : s + j < 64 := by omega
        exact hv1bit_of_lt hlt
    by_cases hw64 : w < 64
    · simp only [hw64, ↓reduceIte, hd, Bool.true_and]
      rw [UInt64.toNat_and, Nat.testBit_and, maskU64_toNat (s := UInt64.ofNat w) (by
        rw [ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega))]; omega),
        Nat.testBit_two_pow_sub_one,
        ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega)), hd,
        Bool.and_true]
      exact hv2
    · simp only [hw64, ↓reduceIte, hd, Bool.true_and]
      exact hv2
  · have hd : decide (j < w) = false := decide_eq_false hjw
    have hw64 : w < 64 := by omega
    simp only [hw64, ↓reduceIte, hd, Bool.false_and]
    rw [UInt64.toNat_and, Nat.testBit_and, maskU64_toNat (s := UInt64.ofNat w) (by
      rw [ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega))]; omega),
      Nat.testBit_two_pow_sub_one,
      ofNat_toNat_of_lt (lt_two_pow_64_of_le_64 (by omega)), hd,
      Bool.and_false]

-- ============================================================
-- Exported theorems
-- ============================================================

theorem load_u64_le_eq_padded_of_in_bounds :
    ∀ (data : OdinSlice U8) (off : I64), (data.size : Int) ≤ i64MaxInt →
      0 ≤ off.toInt → off.toInt + 8 ≤ (data.size : Int) →
      load_u64_le data off = load_u64_padded data off := by
  intro data off hsize hoff0 hoff8
  rw [load_u64_le_eq hoff0 hoff8,
    load_u64_padded_eq hsize hoff0 (by omega)]

theorem load_u64_padded_no_ub :
    ∀ (data : OdinSlice U8) (off : I64), (data.size : Int) ≤ i64MaxInt →
      0 ≤ off.toInt → off.toInt + 8 ≤ i64MaxInt →
      ∃ v, load_u64_padded data off = .ok v := by
  intro data off hsize hoff0 hoff8
  exact ⟨_, load_u64_padded_eq hsize hoff0 hoff8⟩

theorem read_bits_u64_width_zero :
    ∀ (data : OdinSlice U8) (bit_pos : I64),
      read_bits_u64 data bit_pos (0 : I64) = .ok (0 : U64) := by
  intro data bit_pos
  unfold read_bits_u64
  simp only [show ((0 : I64) == (0 : I64)) = true from rfl, ↓reduceIte,
    LeadinTheory.result_pure_eq]

theorem read_bits_u64_no_ub :
    ∀ (data : OdinSlice U8) (bit_pos width : I64), (data.size : Int) ≤ i64MaxInt →
      0 ≤ bit_pos.toInt → 0 ≤ width.toInt → width.toInt ≤ 64 →
      (bit_pos.toInt + width.toInt + 7) / 8 ≤ (data.size : Int) →
      bit_pos.toInt / 8 + 8 ≤ i64MaxInt →
      ∃ v, read_bits_u64 data bit_pos width = .ok v := by
  intro data bit_pos width hsize hbp0 hw0 hw64 hbound hbp8
  exact ⟨_, read_bits_u64_eq hsize hbp0 hw0 hw64 hbound hbp8⟩

theorem read_bits_u64_bound :
    ∀ (data : OdinSlice U8) (bit_pos width : I64) (v : U64),
      0 ≤ width.toInt → width.toInt < 64 →
      read_bits_u64 data bit_pos width = .ok v → v.toNat < 2 ^ width.toInt.toNat := by
  intro data bit_pos width v hw0 hw64 h
  unfold read_bits_u64 at h
  cases hb0 : (width == (0 : I64)) with
  | true =>
    simp only [hb0, ↓reduceIte, LeadinTheory.result_pure_eq,
      LeadinTheory.result_ok_inj] at h
    rw [← h]
    simp only [show ((0 : U64).toNat) = 0 from rfl]
    exact Nat.pow_pos (by omega)
  | false =>
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h
    cases h1 : i64Shr bit_pos (3 : I64) with
    | ub msg => simp [h1] at h
    | ok byte_i =>
      simp only [h1, LeadinTheory.result_bind_ok] at h
      cases hlen : sliceLen data with
      | ub msg => simp [hlen] at h
      | ok lenv =>
        simp only [hlen, LeadinTheory.result_bind_ok] at h
        by_cases hcond : (byte_i + (8 : I64)) <= lenv
        · simp only [hcond, ↓reduceIte, LeadinTheory.result_pure_eq,
            LeadinTheory.result_bind_ok] at h
          cases hload : load_u64_le data byte_i with
          | ub msg => simp [hload] at h
          | ok lv =>
            cases hshr : u64Shr lv (i64ToU64 (bit_pos &&& (7 : I64))) with
            | ub msg => simp [hload, hshr] at h
            | ok v1 =>
              simp only [hload, hshr, LeadinTheory.result_bind_ok] at h
              -- splice + mask
              by_cases hsp : (u64ToI64 (i64ToU64 (bit_pos &&& (7 : I64))) + width) > (64 : I64)
              · simp only [hsp, ↓reduceIte] at h
                cases hget : sliceGet data (byte_i + (8 : I64)) with
                | ub msg => simp [hget] at h
                | ok bv =>
                  simp only [hget, LeadinTheory.result_bind_ok] at h
                  cases hshl : u64Shl (u8ToU64 bv)
                      (((64 : U64) - i64ToU64 (bit_pos &&& (7 : I64)))) with
                  | ub msg => simp [hshl] at h
                  | ok v2 =>
                    simp only [hshl, LeadinTheory.result_bind_ok,
                      LeadinTheory.result_pure_eq] at h
                    have hmask : width < (64 : I64) := by
                      rw [Int64.lt_iff_toInt_lt]
                      have h64 : ((64 : I64).toInt) = (64 : Int) := rfl
                      rw [h64]; exact hw64
                    simp only [hmask, ↓reduceIte] at h
                    cases hshl2 : u64Shl (1 : U64) (i64ToU64 width) with
                    | ub msg => simp [hshl2] at h
                    | ok mv =>
                      simp only [hshl2, LeadinTheory.result_bind_ok,
                        LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj] at h
                      have hmv : mv = (1 : U64) <<< i64ToU64 width := by
                        have := u64Shl_ok (1 : U64) (i64ToU64 width) (by
                          rw [i64ToU64_toNat_of_nonneg hw0 (by
                            have hm := (int64_toInt_mem width).2
                            unfold i64MaxInt at hm; omega)]
                          omega)
                        rw [hshl2] at this
                        exact Result.ok.inj this
                      rw [← h, hmv, UInt64.toNat_and,
                        maskU64_toNat (s := i64ToU64 width) (by
                          rw [i64ToU64_toNat_of_nonneg hw0 (by
                            have hm := (int64_toInt_mem width).2
                            unfold i64MaxInt at hm; omega)]
                          omega),
                        i64ToU64_toNat_of_nonneg hw0 (by
                          have hm := (int64_toInt_mem width).2
                          unfold i64MaxInt at hm; omega)]
                      have hle : ((v1 ||| v2).toNat) &&& (2 ^ width.toInt.toNat - 1) ≤
                          2 ^ width.toInt.toNat - 1 := Nat.and_le_right
                      have hpos : 0 < 2 ^ width.toInt.toNat := Nat.pow_pos (by omega)
                      omega
              · simp only [hsp, ↓reduceIte] at h
                have hmask : width < (64 : I64) := by
                  rw [Int64.lt_iff_toInt_lt]
                  have h64 : ((64 : I64).toInt) = (64 : Int) := rfl
                  rw [h64]; exact hw64
                simp only [hmask, ↓reduceIte] at h
                cases hshl2 : u64Shl (1 : U64) (i64ToU64 width) with
                | ub msg => simp [hshl2] at h
                | ok mv =>
                  simp only [hshl2, LeadinTheory.result_bind_ok,
                    LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj] at h
                  have hmv : mv = (1 : U64) <<< i64ToU64 width := by
                    have := u64Shl_ok (1 : U64) (i64ToU64 width) (by
                      rw [i64ToU64_toNat_of_nonneg hw0 (by
                        have hm := (int64_toInt_mem width).2
                        unfold i64MaxInt at hm; omega)]
                      omega)
                    rw [hshl2] at this
                    exact Result.ok.inj this
                  rw [← h, hmv, UInt64.toNat_and,
                    maskU64_toNat (s := i64ToU64 width) (by
                      rw [i64ToU64_toNat_of_nonneg hw0 (by
                        have hm := (int64_toInt_mem width).2
                        unfold i64MaxInt at hm; omega)]
                      omega),
                    i64ToU64_toNat_of_nonneg hw0 (by
                      have hm := (int64_toInt_mem width).2
                      unfold i64MaxInt at hm; omega)]
                  have hle : (v1.toNat) &&& (2 ^ width.toInt.toNat - 1) ≤
                      2 ^ width.toInt.toNat - 1 := Nat.and_le_right
                  have hpos : 0 < 2 ^ width.toInt.toNat := Nat.pow_pos (by omega)
                  omega
        · simp only [hcond, ↓reduceIte, LeadinTheory.result_pure_eq,
            LeadinTheory.result_bind_ok] at h
          cases hload : load_u64_padded data byte_i with
          | ub msg => simp [hload] at h
          | ok lv =>
            cases hshr : u64Shr lv (i64ToU64 (bit_pos &&& (7 : I64))) with
            | ub msg => simp [hload, hshr] at h
            | ok v1 =>
              simp only [hload, hshr, LeadinTheory.result_bind_ok] at h
              by_cases hsp : (u64ToI64 (i64ToU64 (bit_pos &&& (7 : I64))) + width) > (64 : I64)
              · simp only [hsp, ↓reduceIte] at h
                cases hget : sliceGet data (byte_i + (8 : I64)) with
                | ub msg => simp [hget] at h
                | ok bv =>
                  simp only [hget, LeadinTheory.result_bind_ok] at h
                  cases hshl : u64Shl (u8ToU64 bv)
                      (((64 : U64) - i64ToU64 (bit_pos &&& (7 : I64)))) with
                  | ub msg => simp [hshl] at h
                  | ok v2 =>
                    simp only [hshl, LeadinTheory.result_bind_ok,
                      LeadinTheory.result_pure_eq] at h
                    have hmask : width < (64 : I64) := by
                      rw [Int64.lt_iff_toInt_lt]
                      have h64 : ((64 : I64).toInt) = (64 : Int) := rfl
                      rw [h64]; exact hw64
                    simp only [hmask, ↓reduceIte] at h
                    cases hshl2 : u64Shl (1 : U64) (i64ToU64 width) with
                    | ub msg => simp [hshl2] at h
                    | ok mv =>
                      simp only [hshl2, LeadinTheory.result_bind_ok,
                        LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj] at h
                      have hmv : mv = (1 : U64) <<< i64ToU64 width := by
                        have := u64Shl_ok (1 : U64) (i64ToU64 width) (by
                          rw [i64ToU64_toNat_of_nonneg hw0 (by
                            have hm := (int64_toInt_mem width).2
                            unfold i64MaxInt at hm; omega)]
                          omega)
                        rw [hshl2] at this
                        exact Result.ok.inj this
                      rw [← h, hmv, UInt64.toNat_and,
                        maskU64_toNat (s := i64ToU64 width) (by
                          rw [i64ToU64_toNat_of_nonneg hw0 (by
                            have hm := (int64_toInt_mem width).2
                            unfold i64MaxInt at hm; omega)]
                          omega),
                        i64ToU64_toNat_of_nonneg hw0 (by
                          have hm := (int64_toInt_mem width).2
                          unfold i64MaxInt at hm; omega)]
                      have hle : ((v1 ||| v2).toNat) &&& (2 ^ width.toInt.toNat - 1) ≤
                          2 ^ width.toInt.toNat - 1 := Nat.and_le_right
                      have hpos : 0 < 2 ^ width.toInt.toNat := Nat.pow_pos (by omega)
                      omega
              · simp only [hsp, ↓reduceIte] at h
                have hmask : width < (64 : I64) := by
                  rw [Int64.lt_iff_toInt_lt]
                  have h64 : ((64 : I64).toInt) = (64 : Int) := rfl
                  rw [h64]; exact hw64
                simp only [hmask, ↓reduceIte] at h
                cases hshl2 : u64Shl (1 : U64) (i64ToU64 width) with
                | ub msg => simp [hshl2] at h
                | ok mv =>
                  simp only [hshl2, LeadinTheory.result_bind_ok,
                    LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj] at h
                  have hmv : mv = (1 : U64) <<< i64ToU64 width := by
                    have := u64Shl_ok (1 : U64) (i64ToU64 width) (by
                      rw [i64ToU64_toNat_of_nonneg hw0 (by
                        have hm := (int64_toInt_mem width).2
                        unfold i64MaxInt at hm; omega)]
                      omega)
                    rw [hshl2] at this
                    exact Result.ok.inj this
                  rw [← h, hmv, UInt64.toNat_and,
                    maskU64_toNat (s := i64ToU64 width) (by
                      rw [i64ToU64_toNat_of_nonneg hw0 (by
                        have hm := (int64_toInt_mem width).2
                        unfold i64MaxInt at hm; omega)]
                      omega),
                    i64ToU64_toNat_of_nonneg hw0 (by
                      have hm := (int64_toInt_mem width).2
                      unfold i64MaxInt at hm; omega)]
                  have hle : (v1.toNat) &&& (2 ^ width.toInt.toNat - 1) ≤
                      2 ^ width.toInt.toNat - 1 := Nat.and_le_right
                  have hpos : 0 < 2 ^ width.toInt.toNat := Nat.pow_pos (by omega)
                  omega

theorem read_bits_u64_bit_exact :
    ∀ (data : OdinSlice U8) (bit_pos width : I64) (v : U64),
      (data.size : Int) ≤ i64MaxInt → 0 ≤ bit_pos.toInt → 0 ≤ width.toInt →
      width.toInt ≤ 64 →
      (bit_pos.toInt + width.toInt + 7) / 8 ≤ (data.size : Int) →
      bit_pos.toInt / 8 + 8 ≤ i64MaxInt →
      read_bits_u64 data bit_pos width = .ok v →
      ∀ j : Nat, j < 64 →
        Nat.testBit v.toNat j =
          (decide (j < width.toInt.toNat) &&
            sliceBitAt data (bit_pos.toInt.toNat + j)) := by
  intro data bit_pos width v hsize hbp0 hw0 hw64 hbound hbp8 hr j hj
  have hval : v = readBitsVal data bit_pos.toInt.toNat width.toInt.toNat := by
    have h := read_bits_u64_eq hsize hbp0 hw0 hw64 hbound hbp8
    rw [hr] at h
    exact Result.ok.inj h
  rw [hval]
  exact readBitsVal_testBit data bit_pos.toInt.toNat width.toInt.toNat j (by omega) hj

end TinyQueryVerified.Stage9.ReadBitsProof
