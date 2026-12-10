import TinyQueryVerified.Stage4.ParquetVarintCaptured
import TinyQueryVerified.Stage4.ParquetVarintSpec
import LeadinTheory

namespace TinyQueryVerified.Stage4.ParquetVarintProof

open LeadinTrusted
open TinyQueryVerified.Stage4.ParquetVarintCaptured
open TinyQueryVerified.Stage4.ParquetVarintSpec

/-- The loop body of captured `uvarint`, factored out (definitionally equal
to the captured lambda). -/
private def varintBody (b : U8) (i : I64) (acc : U64) : Result (LoopStep U64 (U64 × I64)) := do
  let shift : I64 := i * (7 : I64)
  if shift > (63 : I64) then do
    return LoopStep.ret (((0 : U64), (0 : I64)))
  let x : U64 := ← u64Shl (u8ToU64 (b &&& (127 : U8))) (i64ToU64 shift)
  let out : U64 := acc ||| x
  if b < (128 : U8) then do
    return LoopStep.ret ((out, (i + (1 : I64))))
  return LoopStep.cont out

private theorem i64_add_toInt_of_bounds {a b : I64} (ha0 : 0 ≤ a.toInt) (hb0 : 0 ≤ b.toInt)
    (hsum : a.toInt + b.toInt < 2 ^ 63) : (a + b).toInt = a.toInt + b.toInt := by
  have hadd : a + b = Int64.ofInt (a.toInt + b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_add, Int64.toInt_ofInt_of_le (by omega) (by omega)]
    apply Int.bmod_eq_of_le <;> omega
  rw [hadd, Int64.toInt_ofInt_of_le (by omega) (by omega)]

private theorem i64_mul7_toInt (k : Nat) (hk : k ≤ 10) :
    ((Int64.ofInt (k : Int)) * (7 : I64)).toInt = (k : Int) * 7 := by
  have hkInt : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
    Int64.toInt_ofInt_of_le (by omega) (by omega)
  have h7Int : ((7 : I64).toInt) = 7 := rfl
  have hprodInt : (Int64.ofInt ((k : Int) * 7)).toInt = (k : Int) * 7 :=
    Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hadd : (Int64.ofInt (k : Int)) * (7 : I64) = Int64.ofInt ((k : Int) * 7) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_mul, hkInt, h7Int, hprodInt]
    apply Int.bmod_eq_of_le <;> omega
  rw [hadd, Int64.toInt_ofInt_of_le (by omega) (by omega)]

private theorem i64_ofInt_add_one_toInt {k : Nat} (hk : k ≤ 10) :
    ((Int64.ofInt (k : Int)) + (1 : I64)).toInt = (k : Int) + 1 := by
  have hkInt : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
    Int64.toInt_ofInt_of_le (by omega) (by omega)
  have h1Int : ((1 : I64).toInt) = (1 : Int) := rfl
  have h := i64_add_toInt_of_bounds (a := Int64.ofInt (k : Int)) (b := (1 : I64))
    (by omega) (by omega) (by omega)
  omega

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

private theorem i64ToU64_mul7_toNat {k : Nat} (hk : k ≤ 9) :
    (i64ToU64 ((Int64.ofInt (k : Int)) * (7 : I64))).toNat = k * 7 := by
  have hshift := i64_mul7_toInt k (by omega)
  rw [i64ToU64_toNat_of_nonneg (x := (Int64.ofInt (k : Int)) * (7 : I64))
    (by omega) (by omega), hshift]
  omega

private theorem varintBody_eval_le9 {b : U8} {k : Nat} {acc : U64} (hk : k ≤ 9) :
    varintBody b (Int64.ofInt (k : Int)) acc =
      .ok (if b < (128 : U8) then
        LoopStep.ret ((acc ||| (u8ToU64 (b &&& (127 : U8)) <<<
          i64ToU64 ((Int64.ofInt (k : Int)) * (7 : I64)))), (Int64.ofInt (k : Int)) + (1 : I64))
      else LoopStep.cont (acc ||| (u8ToU64 (b &&& (127 : U8)) <<<
          i64ToU64 ((Int64.ofInt (k : Int)) * (7 : I64))))) := by
  have hshift : ((Int64.ofInt (k : Int)) * (7 : I64)).toInt = (k : Int) * 7 :=
    i64_mul7_toInt k (by omega)
  have h63 : ((63 : I64).toInt) = (63 : Int) := rfl
  have hnotgt : ¬ ((Int64.ofInt (k : Int)) * (7 : I64) > (63 : I64)) := by
    intro hgt
    rw [gt_iff_lt, Int64.lt_iff_toInt_lt, h63, hshift] at hgt
    omega
  have hshl : u64Shl (u8ToU64 (b &&& (127 : U8)))
        (i64ToU64 ((Int64.ofInt (k : Int)) * (7 : I64))) =
      .ok (u8ToU64 (b &&& (127 : U8)) <<<
        i64ToU64 ((Int64.ofInt (k : Int)) * (7 : I64))) := by
    unfold u64Shl
    simp only [show ¬ (64 ≤ (i64ToU64 ((Int64.ofInt (k : Int)) * (7 : I64))).toNat) by
      rw [i64ToU64_mul7_toNat hk]; omega, ↓reduceIte]
  unfold varintBody
  simp only [hnotgt, ↓reduceIte, hshl, LeadinTheory.result_bind_ok,
    LeadinTheory.result_pure_eq]
  by_cases hb : b < (128 : U8) <;> simp [hb]

private theorem varintBody_eval_eq10 {b : U8} {acc : U64} :
    varintBody b (Int64.ofInt ((10 : Nat) : Int)) acc =
      .ok (.ret ((0 : U64), (0 : I64))) := by
  have hshift : ((Int64.ofInt ((10 : Nat) : Int)) * (7 : I64)).toInt =
      ((10 : Nat) : Int) * 7 := i64_mul7_toInt 10 (by omega)
  have h63 : ((63 : I64).toInt) = (63 : Int) := rfl
  have hgt : (Int64.ofInt ((10 : Nat) : Int)) * (7 : I64) > (63 : I64) := by
    rw [gt_iff_lt, Int64.lt_iff_toInt_lt, h63, hshift]
    omega
  unfold varintBody
  simp only [hgt, ↓reduceIte, LeadinTheory.result_pure_eq]

private theorem sliceLoopAux_varintBody_char :
    ∀ (fuel : Nat) (s : Array U8) (idx : Nat) (acc : U64),
      s.size - idx < fuel → idx ≤ 10 →
      ∃ out, sliceLoopAux s idx acc varintBody = .ok out ∧
        ∀ r, out = .ret r →
          (r.1 = 0 ∧ r.2.toInt = 0) ∨
            (0 < r.2.toInt ∧ r.2.toInt ≤ 10 ∧ r.2.toInt ≤ (s.size : Int)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s idx acc hlt _
    omega
  | succ fuel ih =>
    intro s idx acc hlt hidx
    unfold sliceLoopAux
    split
    · rename_i hlt_size
      by_cases hk10 : idx = 10
      · subst hk10
        have hb : ∀ a : U64, varintBody s[10] (Int64.ofInt ((10 : Nat) : Int)) a =
            .ok (.ret ((0 : U64), (0 : I64))) := fun _ => varintBody_eval_eq10
        simp only [hb, LeadinTheory.result_bind_ok]
        refine ⟨.ret ((0 : U64), (0 : I64)), rfl, ?_⟩
        intro r hr
        left
        have hr' : r = ((0 : U64), (0 : I64)) := by
          cases hr
          rfl
        subst hr'
        exact ⟨rfl, rfl⟩
      · have hk9 : idx ≤ 9 := by omega
        have hb : ∀ a : U64, varintBody s[idx] (Int64.ofInt (idx : Int)) a =
            .ok (if s[idx] < (128 : U8) then
              LoopStep.ret ((a ||| (u8ToU64 (s[idx] &&& (127 : U8)) <<<
                i64ToU64 ((Int64.ofInt (idx : Int)) * (7 : I64)))),
                (Int64.ofInt (idx : Int)) + (1 : I64))
            else LoopStep.cont (a ||| (u8ToU64 (s[idx] &&& (127 : U8)) <<<
                i64ToU64 ((Int64.ofInt (idx : Int)) * (7 : I64))))) :=
          fun a => varintBody_eval_le9 hk9
        simp only [hb, LeadinTheory.result_bind_ok]
        by_cases hblt : s[idx] < (128 : U8)
        · simp only [hblt, ↓reduceIte]
          refine ⟨.ret ((acc ||| (u8ToU64 (s[idx] &&& (127 : U8)) <<<
              i64ToU64 ((Int64.ofInt (idx : Int)) * (7 : I64)))),
            (Int64.ofInt (idx : Int)) + (1 : I64)), rfl, ?_⟩
          intro r hr
          right
          have hr' : r = ((acc ||| (u8ToU64 (s[idx] &&& (127 : U8)) <<<
                i64ToU64 ((Int64.ofInt (idx : Int)) * (7 : I64)))),
              (Int64.ofInt (idx : Int)) + (1 : I64)) := by
            cases hr
            rfl
          subst hr'
          have htoInt := i64_ofInt_add_one_toInt (k := idx) (by omega)
          simp only []
          refine ⟨by omega, by omega, by omega⟩
        · simp only [hblt, ↓reduceIte]
          have hlt' : s.size - (idx + 1) < fuel := by omega
          obtain ⟨out, hout, hchar⟩ := ih s (idx + 1)
            (acc ||| (u8ToU64 (s[idx] &&& (127 : U8)) <<<
              i64ToU64 ((Int64.ofInt (idx : Int)) * (7 : I64)))) hlt' (by omega)
          exact ⟨out, hout, hchar⟩
    · refine ⟨.done acc, rfl, ?_⟩
      intro r hr
      cases hr

private theorem uvarint_eq_auxform (data : OdinSlice U8)
    (hsize : (data.size : Int) ≤ i64MaxInt) :
    uvarint data = (do
      match ← sliceLoopAux data 0 (0 : U64) varintBody with
      | .ret r => return r
      | .done _ => return ((0 : U64), (0 : I64))) := by
  unfold uvarint sliceLoop
  simp only [show ¬ ((data.size : Int) > i64MaxInt) by omega]
  rfl

theorem uvarint_no_ub (data : OdinSlice U8) (hsize : (data.size : Int) ≤ i64MaxInt) :
    ∃ v n, uvarint data = .ok (v, n) := by
  obtain ⟨out, hout, _⟩ := sliceLoopAux_varintBody_char (data.size + 1) data 0 (0 : U64)
    (by omega) (by omega)
  rw [uvarint_eq_auxform data hsize, hout]
  cases out with
  | ret r => exact ⟨r.1, r.2, rfl⟩
  | done _ => exact ⟨0, 0, rfl⟩

theorem uvarint_consumed_bounds (data : OdinSlice U8)
    (hsize : (data.size : Int) ≤ i64MaxInt) (v : U64) (n : I64)
    (h : uvarint data = .ok (v, n)) :
    0 ≤ n.toInt ∧ n.toInt ≤ 10 ∧ n.toInt ≤ (data.size : Int) ∧ (n = 0 → v = 0) := by
  obtain ⟨out, hout, hchar⟩ := sliceLoopAux_varintBody_char (data.size + 1) data 0 (0 : U64)
    (by omega) (by omega)
  rw [uvarint_eq_auxform data hsize, hout] at h
  have h0Int : ((0 : I64).toInt) = (0 : Int) := rfl
  cases out with
  | ret r =>
    have hr : r = (v, n) := by
      simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
        LeadinTheory.result_ok_inj] at h
      exact h
    obtain (h1 | h2) := hchar r rfl
    · subst hr
      have hv : v = 0 := h1.1
      have hn : n.toInt = 0 := h1.2
      refine ⟨by omega, by omega, by omega, fun _ => hv⟩
    · subst hr
      have h2a : 0 < n.toInt := h2.1
      have h2b : n.toInt ≤ (10 : Int) := h2.2.1
      have h2c : n.toInt ≤ (data.size : Int) := h2.2.2
      refine ⟨by omega, h2b, h2c, ?_⟩
      intro hn0
      subst hn0
      omega
  | done _ =>
    simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
      LeadinTheory.result_ok_inj] at h
    have hv : v = 0 := (congrArg Prod.fst h).symm
    have hn : n = 0 := (congrArg Prod.snd h).symm
    subst hv
    subst hn
    exact ⟨by omega, by omega, by omega, fun _ => rfl⟩

private theorem u8_and_127_of_lt {b : U8} (hb : b < (128 : U8)) :
    b &&& (127 : U8) = b := by
  have hbNat : b.toNat < 128 := hb
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and, show ((127 : U8).toNat) = 127 from rfl,
    show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hbNat]

theorem uvarint_single_byte (data : OdinSlice U8) (hsize1 : 1 ≤ data.size)
    (hsize : (data.size : Int) ≤ i64MaxInt) (h0lt : data[0] < (128 : U8)) :
    uvarint data = .ok (u8ToU64 data[0], (1 : I64)) := by
  have hamt : i64ToU64 ((Int64.ofInt ((0 : Nat) : Int)) * (7 : I64)) = (0 : U64) := by decide
  have hn : (Int64.ofInt ((0 : Nat) : Int)) + (1 : I64) = (1 : I64) := by decide
  rw [uvarint_eq_auxform data hsize]
  unfold sliceLoopAux
  split
  · rename_i _
    have hb : ∀ a : U64, varintBody data[0] (Int64.ofInt ((0 : Nat) : Int)) a =
        .ok (if data[0] < (128 : U8) then
          LoopStep.ret ((a ||| (u8ToU64 (data[0] &&& (127 : U8)) <<<
            i64ToU64 ((Int64.ofInt ((0 : Nat) : Int)) * (7 : I64)))),
            (Int64.ofInt ((0 : Nat) : Int)) + (1 : I64))
        else LoopStep.cont (a ||| (u8ToU64 (data[0] &&& (127 : U8)) <<<
            i64ToU64 ((Int64.ofInt ((0 : Nat) : Int)) * (7 : I64))))) :=
      fun a => varintBody_eval_le9 (by omega)
    simp only [hb, LeadinTheory.result_bind_ok, h0lt, ↓reduceIte,
      LeadinTheory.result_pure_eq, hamt, hn]
    simp [u8_and_127_of_lt h0lt]
  · exfalso
    omega

theorem uvarint_two_bytes (data : OdinSlice U8) (hsize2 : 2 ≤ data.size)
    (hsize : (data.size : Int) ≤ i64MaxInt)
    (h0ge : (128 : U8) ≤ data[0]'(Nat.le_trans (Nat.le_succ 1) hsize2))
    (h1lt : data[1]'hsize2 < (128 : U8)) :
    uvarint data = .ok
      (u8ToU64 (data[0]'(Nat.le_trans (Nat.le_succ 1) hsize2) &&& (127 : U8)) |||
        (u8ToU64 (data[1]'hsize2 &&& (127 : U8)) <<< (7 : U64)), (2 : I64)) := by
  have hamt0 : i64ToU64 ((Int64.ofInt ((0 : Nat) : Int)) * (7 : I64)) = (0 : U64) := by decide
  have hamt1 : i64ToU64 ((Int64.ofInt ((1 : Nat) : Int)) * (7 : I64)) = (7 : U64) := by decide
  have hn1 : (Int64.ofInt ((1 : Nat) : Int)) + (1 : I64) = (2 : I64) := by decide
  have hnot0 : ¬ data[0] < (128 : U8) := by
    intro h
    have h1 : data[0].toNat < 128 := UInt8.lt_iff_toNat_lt.mp h
    have h2 : 128 ≤ data[0].toNat := UInt8.le_iff_toNat_le.mp h0ge
    omega
  rw [uvarint_eq_auxform data hsize]
  unfold sliceLoopAux
  split
  · rename_i _
    have hb0 : ∀ a : U64, varintBody data[0] (Int64.ofInt ((0 : Nat) : Int)) a =
        .ok (if data[0] < (128 : U8) then
          LoopStep.ret ((a ||| (u8ToU64 (data[0] &&& (127 : U8)) <<<
            i64ToU64 ((Int64.ofInt ((0 : Nat) : Int)) * (7 : I64)))),
            (Int64.ofInt ((0 : Nat) : Int)) + (1 : I64))
        else LoopStep.cont (a ||| (u8ToU64 (data[0] &&& (127 : U8)) <<<
            i64ToU64 ((Int64.ofInt ((0 : Nat) : Int)) * (7 : I64))))) :=
      fun a => varintBody_eval_le9 (by omega)
    simp only [hb0, LeadinTheory.result_bind_ok, hnot0, ↓reduceIte]
    unfold sliceLoopAux
    split
    · rename_i _
      have hb1 : ∀ a : U64, varintBody data[1] (Int64.ofInt ((1 : Nat) : Int)) a =
          .ok (if data[1] < (128 : U8) then
            LoopStep.ret ((a ||| (u8ToU64 (data[1] &&& (127 : U8)) <<<
              i64ToU64 ((Int64.ofInt ((1 : Nat) : Int)) * (7 : I64)))),
              (Int64.ofInt ((1 : Nat) : Int)) + (1 : I64))
          else LoopStep.cont (a ||| (u8ToU64 (data[1] &&& (127 : U8)) <<<
              i64ToU64 ((Int64.ofInt ((1 : Nat) : Int)) * (7 : I64))))) :=
        fun a => varintBody_eval_le9 (by omega)
      simp only [hb1, LeadinTheory.result_bind_ok, h1lt, ↓reduceIte,
        LeadinTheory.result_pure_eq, hamt0, hamt1, hn1]
      simp
    · exfalso
      omega
  · exfalso
    omega

private theorem sliceLen_eq {data : OdinSlice U8} (hsize : (data.size : Int) ≤ i64MaxInt) :
    sliceLen data = .ok (Int64.ofInt (data.size : Int)) := by
  unfold sliceLen
  simp only [show ¬ ((data.size : Int) > i64MaxInt) by omega, ↓reduceIte]

private theorem sliceSub_eq {data : OdinSlice U8} {p : I64}
    (hp0 : 0 ≤ p.toInt) (hple : p.toInt ≤ (data.size : Int))
    (hsize : (data.size : Int) ≤ i64MaxInt) :
    sliceSub data p (Int64.ofInt (data.size : Int)) =
      .ok (data.extract p.toInt.toNat data.size) := by
  have hsize2 : (data.size : Int) < 2 ^ 63 := by
    have h := hsize
    unfold i64MaxInt at h
    omega
  have hhi : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
    Int64.toInt_ofInt_of_le (by omega) hsize2
  have h1 : ¬ p.toInt < 0 := by omega
  have h2 : ¬ p.toInt > (data.size : Int) := by omega
  unfold sliceSub
  simp [h1, h2, hhi]

private theorem extract_size_le {data : OdinSlice U8} {p : I64}
    (hp0 : 0 ≤ p.toInt) (hple : p.toInt ≤ (data.size : Int))
    (hsize : (data.size : Int) ≤ i64MaxInt) :
    ((data.extract p.toInt.toNat data.size).size : Int) ≤ i64MaxInt ∧
      ((data.extract p.toInt.toNat data.size).size : Int) = (data.size : Int) - p.toInt := by
  have hle : p.toInt.toNat ≤ data.size := by omega
  rw [Array.size_extract]
  simp only [Nat.min_self]
  constructor
  · have hsub : ((data.size - p.toInt.toNat : Nat) : Int) ≤ (data.size : Int) := by
      exact_mod_cast Nat.sub_le _ _
    omega
  · omega

private theorem read_uvarint_at_some_eq {data : OdinSlice U8} {p : I64} {v : U64} {n : I64}
    (hp0 : 0 ≤ p.toInt) (hple : p.toInt ≤ (data.size : Int))
    (hsize : (data.size : Int) ≤ i64MaxInt)
    (huv : uvarint (data.extract p.toInt.toNat data.size) = .ok (v, n)) :
    read_uvarint_at data (some p) =
      if n = 0 then .ok (((0 : U64), false), some p)
      else .ok ((v, true), some (p + n)) := by
  have hderef : ∀ x : I64, derefMut (some x) = .ok x := fun _ => rfl
  unfold read_uvarint_at
  simp only [hderef, sliceLen_eq hsize, sliceSub_eq hp0 hple hsize, huv,
    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  by_cases hn : n = 0 <;> simp [hn]

theorem read_uvarint_at_nil_ub (data : OdinSlice U8) :
    read_uvarint_at data none = .ub "nil pointer dereference" := by
  unfold read_uvarint_at derefMut
  rfl

theorem read_uvarint_at_no_ub_and_monotone (data : OdinSlice U8) (pos : I64)
    (hsize : (data.size : Int) ≤ i64MaxInt) (hpos0 : 0 ≤ pos.toInt)
    (hposle : pos.toInt ≤ (data.size : Int)) :
    ∃ v ok pos', read_uvarint_at data (some pos) = .ok ((v, ok), some pos') ∧
      (ok = false → pos' = pos ∧ v = 0) ∧
      (ok = true → pos.toInt < pos'.toInt ∧ pos'.toInt ≤ pos.toInt + 10 ∧
        pos'.toInt ≤ (data.size : Int)) := by
  obtain ⟨hexsize, hexeq⟩ := extract_size_le hpos0 hposle hsize
  obtain ⟨v, n, huv⟩ := uvarint_no_ub _ hexsize
  have hb := uvarint_consumed_bounds _ hexsize v n huv
  have hnsize : n.toInt ≤ (data.size : Int) - pos.toInt := by
    rw [← hexeq]
    exact hb.2.2.1
  have hsize2 : (data.size : Int) < 2 ^ 63 := by
    have h := hsize
    unfold i64MaxInt at h
    omega
  rw [read_uvarint_at_some_eq hpos0 hposle hsize huv]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    refine ⟨0, false, pos, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro hbad
    cases hbad
  · simp only [hn, ↓reduceIte]
    refine ⟨v, true, pos + n, rfl, ?_, fun _ => ?_⟩
    · intro hbad
      cases hbad
    · have hadd := i64_add_toInt_of_bounds (a := pos) (b := n) hpos0 hb.1 (by omega)
      have hnInt : n.toInt ≠ 0 := by
        intro h0
        apply hn
        apply Int64.toInt_inj.mp
        rw [h0]
        rfl
      refine ⟨by omega, by omega, by omega⟩

private theorem u64ToI64_toInt_of_lt {x : U64} (hx : x.toNat < 2 ^ 63) :
    (u64ToI64 x).toInt = ((x.toNat : Nat) : Int) := by
  have hbv : (u64ToI64 x).toBitVec = x.toBitVec := rfl
  have hint : (u64ToI64 x).toInt = (u64ToI64 x).toBitVec.toInt := rfl
  rw [hint, hbv, BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec]
  have hlt : 2 * x.toNat < 2 ^ 64 := by
    have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
    omega
  simp only [hlt, ↓reduceIte]

private theorem zigzagDecodeSpec_toInt (u : U64) :
    (zigzagDecodeSpec u).toInt = zigzagDecodeInt u := by
  have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
  have hu : u.toNat < 2 ^ 64 := UInt64.toNat_lt u
  have hshr : (u >>> (1 : U64)).toNat = u.toNat / 2 := by
    rw [UInt64.toNat_shiftRight,
      show ((1 : U64).toNat) = 1 from rfl, Nat.shiftRight_eq_div_pow]
  have hq63 : u.toNat / 2 < 2 ^ 63 := by omega
  have hx : (u64ToI64 (u >>> (1 : U64))).toInt = ((u.toNat / 2 : Nat) : Int) := by
    rw [u64ToI64_toInt_of_lt (x := u >>> (1 : U64)) (by rw [hshr]; exact hq63), hshr]
  have hand : (u &&& (1 : U64)).toNat = u.toNat % 2 := by
    rw [UInt64.toNat_and, show ((1 : U64).toNat) = 1 from rfl, Nat.and_one_is_mod]
  unfold zigzagDecodeSpec zigzagDecodeInt
  by_cases heven : u.toNat % 2 = 0
  · have hand0 : u &&& (1 : U64) = 0 := UInt64.toNat_inj.mp (by
      rw [hand, heven]
      rfl)
    have hm0 : u64ToI64 (0 : U64) = (0 : I64) := by decide
    rw [hand0, hm0]
    simp [heven, hx]
  · have hodd : u.toNat % 2 = 1 := by
      have h2 := Nat.mod_lt u.toNat (show 0 < 2 by omega)
      omega
    have hand1 : u &&& (1 : U64) = 1 := UInt64.toNat_inj.mp (by
      rw [hand, hodd]
      rfl)
    have hm1 : u64ToI64 (1 : U64) = (1 : I64) := by decide
    rw [hand1, hm1]
    have hz : ((u64ToI64 (u >>> (1 : U64))) ^^^ (-(1 : I64))).toInt =
        -(((u.toNat / 2 : Nat) : Int)) - 1 := by
      have hbx : (u64ToI64 (u >>> (1 : U64))).toBitVec.toNat = u.toNat / 2 := by
        have heq : (u64ToI64 (u >>> (1 : U64))).toBitVec = (u >>> (1 : U64)).toBitVec := rfl
        rw [heq, UInt64.toNat_toBitVec, hshr]
      have hneg1 : ((-(1 : I64)).toBitVec) = BitVec.allOnes 64 := by
        simp [Int64.toBitVec_neg]
      have hzbv : (((u64ToI64 (u >>> (1 : U64))) ^^^ (-(1 : I64)))).toBitVec =
          ~~~((u64ToI64 (u >>> (1 : U64))).toBitVec) := by
        rw [Int64.toBitVec_xor, hneg1, BitVec.xor_allOnes]
      have hint : (((u64ToI64 (u >>> (1 : U64))) ^^^ (-(1 : I64)))).toInt =
          ((((u64ToI64 (u >>> (1 : U64))) ^^^ (-(1 : I64)))).toBitVec).toInt := rfl
      rw [hint, hzbv, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not, hbx]
      have hcond : ¬ 2 * (2 ^ 64 - 1 - u.toNat / 2) < 2 ^ 64 := by omega
      simp only [hcond, ↓reduceIte]
      omega
    rw [hz]
    simp only [heven, ↓reduceIte]
    omega

theorem read_zigzag_at_nil_ub (data : OdinSlice U8) :
    read_zigzag_at data none = .ub "nil pointer dereference" := by
  unfold read_zigzag_at read_uvarint_at derefMut
  rfl

theorem read_zigzag_at_matches_spec (data : OdinSlice U8) (pos : I64)
    (_hsize : (data.size : Int) ≤ i64MaxInt) (_hpos0 : 0 ≤ pos.toInt)
    (_hposle : pos.toInt ≤ (data.size : Int)) (u : U64) (ok : OdinBool) (pos' : I64)
    (hru : read_uvarint_at data (some pos) = .ok ((u, ok), some pos')) :
    (ok = false → read_zigzag_at data (some pos) = .ok (((0 : I64), false), some pos')) ∧
      (ok = true → ∃ z, read_zigzag_at data (some pos) = .ok ((z, true), some pos') ∧
        z.toInt = zigzagDecodeInt u) := by
  have hshrU : u64Shr u (1 : U64) = .ok (u >>> (1 : U64)) := by
    unfold u64Shr
    simp only [show ¬ ((1 : U64).toNat ≥ 64) by decide, ↓reduceIte]
  constructor
  · intro hok
    unfold read_zigzag_at
    simp only [hru, LeadinTheory.result_bind_ok, hok,
      LeadinTheory.result_pure_eq]
    rfl
  · intro hok
    refine ⟨zigzagDecodeSpec u, ?_, zigzagDecodeSpec_toInt u⟩
    unfold read_zigzag_at zigzagDecodeSpec
    simp only [hru, LeadinTheory.result_bind_ok, hshrU, hok, ↓reduceIte,
      LeadinTheory.result_pure_eq]

end TinyQueryVerified.Stage4.ParquetVarintProof
