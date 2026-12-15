import TinyQueryVerified.Stage19DeltaCaptured
import TinyQueryVerified.Stage19DeltaSpec
import LeadinTheory

namespace TinyQueryVerified.Stage19DeltaProof

open LeadinTrusted
open TinyQueryVerified.Stage19DeltaCaptured
open TinyQueryVerified.Stage19DeltaSpec

-- ============================================================
-- Part A: Arithmetic, SepHeap, and captured helper lemmas
-- ============================================================

private theorem i64_ofInt_toInt_of_bounds {x : Int} (h0 : i64MinInt ≤ x) (h1 : x ≤ i64MaxInt) :
    (Int64.ofInt x).toInt = x :=
  int64_toInt_ofInt_of_range (by unfold i64MinInt at h0; omega) (by unfold i64MaxInt at h1; omega)

private theorem i64_ofInt_nonneg {x : Int} (h0 : 0 ≤ x) (h1 : x ≤ i64MaxInt) :
    (Int64.ofInt x).toInt = x :=
  i64_ofInt_toInt_of_bounds (by unfold i64MinInt; omega) h1

private theorem i64_add_toInt {a b : I64}
    (hlo : i64MinInt ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt ≤ i64MaxInt) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hmod : (Int64.ofInt (a.toInt + b.toInt)).toInt = a.toInt + b.toInt :=
    i64_ofInt_toInt_of_bounds hlo hhi
  have hadd : a + b = Int64.ofInt (a.toInt + b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_add]
    simp
  rw [hadd, hmod]

private theorem i64_sub_toInt {a b : I64}
    (hlo : i64MinInt ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt ≤ i64MaxInt) :
    (a - b).toInt = a.toInt - b.toInt := by
  have hmod : (Int64.ofInt (a.toInt - b.toInt)).toInt = a.toInt - b.toInt :=
    i64_ofInt_toInt_of_bounds hlo hhi
  have hsub : a - b = Int64.ofInt (a.toInt - b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_sub]
    simp
  rw [hsub, hmod]

private theorem i64_mul_toInt {a b : I64}
    (hlo : i64MinInt ≤ a.toInt * b.toInt) (hhi : a.toInt * b.toInt ≤ i64MaxInt) :
    (a * b).toInt = a.toInt * b.toInt := by
  have hmod : (Int64.ofInt (a.toInt * b.toInt)).toInt = a.toInt * b.toInt :=
    i64_ofInt_toInt_of_bounds hlo hhi
  have hmul : a * b = Int64.ofInt (a.toInt * b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_mul]
    simp
  rw [hmul, hmod]

private theorem i64_div_ok {a b : I64} (hb : b.toInt > 0) :
    i64Div a b = .ok (Int64.ofInt (Int.tdiv a.toInt b.toInt)) := by
  unfold i64Div
  have hbne : b ≠ (0 : I64) := by
    intro h; subst h; exact absurd hb (by decide)
  have hb1 : (b.toInt == (-1 : Int)) = false := by
    apply beq_eq_false_iff_ne.mpr; omega
  simp only [show (b == (0 : I64)) = false from beq_eq_false_iff_ne.mpr hbne,
    hb1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem i64_rem_ok {a b : I64} (hb : b.toInt > 0) :
    i64Rem a b = .ok (Int64.ofInt (Int.tmod a.toInt b.toInt)) := by
  unfold i64Rem
  have hbne : b ≠ (0 : I64) := by
    intro h; subst h; exact absurd hb (by decide)
  have hb1 : (b.toInt == (-1 : Int)) = false := by
    apply beq_eq_false_iff_ne.mpr; omega
  simp only [show (b == (0 : I64)) = false from beq_eq_false_iff_ne.mpr hbne,
    hb1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem i64ToU64_toNat_of_nonneg {x : I64} (hx0 : 0 ≤ x.toInt) :
    (i64ToU64 x).toNat = x.toInt.toNat := by
  have hbv : x.toUInt64.toBitVec = x.toBitVec := rfl
  have h1 : x.toUInt64.toNat = x.toBitVec.toNat := by rw [← UInt64.toNat_toBitVec, hbv]
  have h2 : x.toInt = x.toBitVec.toInt := rfl
  show x.toUInt64.toNat = x.toInt.toNat
  rw [h1, h2, BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * x.toBitVec.toNat < 2 ^ 64 := by
    by_cases h : 2 * x.toBitVec.toNat < 2 ^ 64
    · exact h
    · exfalso
      have hge : x.toBitVec.toInt < 0 := by
        rw [BitVec.toInt_eq_toNat_cond]; simp only [h, ↓reduceIte]
        have := x.toBitVec.isLt; omega
      rw [← h2] at hge; omega
  simp [hlt]

private theorem u64ToI64_toInt_of_le {u : U64} (hu : u.toNat ≤ i64MaxInt.toNat) :
    (u64ToI64 u).toInt = (u.toNat : Int) := by
  have h1 : u64ToI64 u = Int64.ofNat u.toNat := by
    apply Int64.toBitVec_inj.mp
    show u.toBitVec = BitVec.ofNat 64 u.toNat
    simp
  rw [h1]
  have hlt : u.toNat < 2 ^ 63 := by
    have : i64MaxInt.toNat = 2 ^ 63 - 1 := by decide
    omega
  exact Int64.toInt_ofNat_of_lt hlt

private theorem u8ToI64_toInt (b : U8) : (u8ToI64 b).toInt = (b.toNat : Int) := by
  unfold u8ToI64
  have hlt : b.toNat < 2 ^ 63 := by have := UInt8.toNat_lt b; omega
  exact Int64.toInt_ofNat_of_lt hlt

private theorem ofNat_u64_toNat_of_lt {s : Nat} (hs : s < 2 ^ 64) :
    (UInt64.ofNat s).toNat = s := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hs

private theorem sliceLen_ok {α : Type u} (s : Array α) (h : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  simp only [show ¬ ((s.size : Int) > i64MaxInt) by omega, ↓reduceIte]

private theorem sliceGet_ok {α : Type u} (s : Array α) (idx : I64)
    (h0 : 0 ≤ idx.toInt) (h1 : idx.toInt.toNat < s.size) :
    sliceGet s idx = .ok (s[idx.toInt.toNat]'h1) := by
  unfold sliceGet
  simp only [show ¬ idx.toInt < 0 by omega, h1, ↓reduceDIte]

private theorem sliceSub_ok {α : Type u} (s : Array α) (lo hi : I64)
    (hlo : 0 ≤ lo.toInt) (hle : lo.toInt ≤ hi.toInt) (hhi : hi.toInt.toNat ≤ s.size) :
    sliceSub s lo hi = .ok (s.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold sliceSub
  simp only [show ¬ lo.toInt < 0 by omega, show ¬ lo.toInt > hi.toInt by omega,
    show ¬ hi.toInt.toNat > s.size by omega, ↓reduceIte]

private theorem u64Shl_ok (a b : U64) (hb : b.toNat < 64) : u64Shl a b = .ok (a <<< b) := by
  unfold u64Shl; simp only [show ¬ b.toNat ≥ 64 by omega, ↓reduceIte]

private theorem u64Shr_ok (a b : U64) (hb : b.toNat < 64) : u64Shr a b = .ok (a >>> b) := by
  unfold u64Shr; simp only [show ¬ b.toNat ≥ 64 by omega, ↓reduceIte]

-- ============================================================
-- SepHeap helpers for pos (^int), out ([]i64), and bws ([1024]u8)
-- ============================================================

private theorem readI64LE_congr {h1 h2 : SepHeap} {p : Ptr} (hl : h1 p.alloc = h2 p.alloc) :
    readI64LE h1 p = readI64LE h2 p := by
  unfold readI64LE
  rw [readU64LE_congr hl]

private theorem writeI64LE_ok_of_read {h : SepHeap} {p : Ptr} {old v : I64}
    (hr : readI64LE h p = .ok old) :
    ∃ h', writeI64LE h p v = .ok h' ∧
      readI64LE h' p = .ok v ∧
      ∀ k, k ≠ p.alloc → h' k = h k := by
  unfold readI64LE at hr
  cases hru : readU64LE h p with
  | ub m => simp [hru] at hr
  | ok u =>
    obtain ⟨blk, hle, hl, hnn, _⟩ := exists_of_readU64LE_eq_ok hru
    have hw : writeU64LE h p v.toUInt64 =
        .ok (fun k => if k = p.alloc then some (writeU64Block blk p.offset.toInt.toNat v.toUInt64) else h k) :=
      writeU64LE_of_lookup hl hnn hle
    refine ⟨_, hw, ?_, ?_⟩
    · unfold readI64LE
      rw [readU64LE_writeU64LE hw]
      simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
        LeadinTheory.result_ok_inj]
      exact Int64.toInt_inj.mp (by rfl)
    · intro k hk
      exact writeU64LE_preserves_other_alloc hw hk

private theorem writeSliceI64LE_ok {h : SepHeap} {out : Ptr × I64} {idx : I64} {v : I64}
    (hout : outSliceReady h out) (hi0 : 0 ≤ idx.toInt) (hhi : idx.toInt < out.2.toInt) :
    ∃ h', writeSliceI64LE h out.1 out.2 idx v = .ok h' ∧
      outSliceReady h' out ∧
      readSliceI64LE h' out.1 out.2 idx = .ok v ∧
      (∀ k, k ≠ out.1.alloc → h' k = h k) ∧
      (∀ j : I64, 0 ≤ j.toInt → j.toInt < out.2.toInt → j.toInt ≠ idx.toInt →
        readSliceI64LE h' out.1 out.2 j = readSliceI64LE h out.1 out.2 j) := by
  obtain ⟨h2nn, hoff0, hmax, blk, hblk, hsz⟩ := hout
  have hmul8 : idx.toInt * 8 ≤ i64MaxInt := by omega
  have hmul8_toInt : (Int64.ofInt (idx.toInt * 8)).toInt = idx.toInt * 8 :=
    i64_ofInt_nonneg (by omega) hmul8
  have hsum_lo : i64MinInt ≤ out.1.offset.toInt + (Int64.ofInt (idx.toInt * 8)).toInt := by
    rw [hmul8_toInt]; unfold i64MinInt; omega
  have hsum_hi : out.1.offset.toInt + (Int64.ofInt (idx.toInt * 8)).toInt ≤ i64MaxInt := by
    rw [hmul8_toInt]; omega
  have hptr := ptrAdd_of_in_range (p := out.1) (delta := Int64.ofInt (idx.toInt * 8)) hsum_lo hsum_hi
  let q : Ptr := { alloc := out.1.alloc, offset := Int64.ofInt (out.1.offset.toInt + (Int64.ofInt (idx.toInt * 8)).toInt) }
  have hqoff : q.offset.toInt = out.1.offset.toInt + idx.toInt * 8 := by
    show (Int64.ofInt (out.1.offset.toInt + (Int64.ofInt (idx.toInt * 8)).toInt)).toInt = _
    rw [i64_ofInt_toInt_of_bounds hsum_lo hsum_hi, hmul8_toInt]
  have hqnn : 0 ≤ q.offset.toInt := by omega
  have hqle : q.offset.toInt.toNat + 8 ≤ blk.size := by omega
  have hwU := writeU64LE_of_lookup (h := h) (p := q) (blk := blk) (v := v.toUInt64) hblk hqnn hqle
  let h' : SepHeap := fun k => if k = q.alloc then some (writeU64Block blk q.offset.toInt.toNat v.toUInt64) else h k
  have hwrite : writeSliceI64LE h out.1 out.2 idx v = .ok h' := by
    unfold writeSliceI64LE writeI64LE
    simp only [show (idx.toInt < 0 || idx.toInt ≥ out.2.toInt) = false by
      simp [show ¬ idx.toInt < 0 by omega, show ¬ idx.toInt ≥ out.2.toInt by omega],
      show ¬ (idx.toInt * 8 > i64MaxInt) by omega, Bool.false_eq_true, ↓reduceIte,
      hptr, LeadinTheory.result_bind_ok]
    exact hwU
  refine ⟨h', hwrite, ?_, ?_, ?_, ?_⟩
  · refine ⟨h2nn, hoff0, hmax, writeU64Block blk q.offset.toInt.toNat v.toUInt64, ?_, ?_⟩
    · simp [h', q]
    · rw [writeU64Block_size]; exact hsz
  · unfold readSliceI64LE readI64LE
    simp only [show (idx.toInt < 0 || idx.toInt ≥ out.2.toInt) = false by
      simp [show ¬ idx.toInt < 0 by omega, show ¬ idx.toInt ≥ out.2.toInt by omega],
      show ¬ (idx.toInt * 8 > i64MaxInt) by omega, Bool.false_eq_true, ↓reduceIte,
      hptr, LeadinTheory.result_bind_ok]
    have hrw := readU64LE_writeU64LE hwU
    rw [hrw]
    simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
      LeadinTheory.result_ok_inj]
    exact Int64.toInt_inj.mp (by rfl)
  · intro k hk
    exact writeU64LE_preserves_other_alloc hwU (by simpa [q] using hk)
  · intro j hj0 hjhi hjne
    have hjmul : j.toInt * 8 ≤ i64MaxInt := by omega
    have hjmul_toInt : (Int64.ofInt (j.toInt * 8)).toInt = j.toInt * 8 :=
      i64_ofInt_nonneg (by omega) hjmul
    have hjs_lo : i64MinInt ≤ out.1.offset.toInt + (Int64.ofInt (j.toInt * 8)).toInt := by
      rw [hjmul_toInt]; unfold i64MinInt; omega
    have hjs_hi : out.1.offset.toInt + (Int64.ofInt (j.toInt * 8)).toInt ≤ i64MaxInt := by
      rw [hjmul_toInt]; omega
    have hjptr := ptrAdd_of_in_range (p := out.1) (delta := Int64.ofInt (j.toInt * 8)) hjs_lo hjs_hi
    let qj : Ptr := { alloc := out.1.alloc, offset := Int64.ofInt (out.1.offset.toInt + (Int64.ofInt (j.toInt * 8)).toInt) }
    have hqjoff : qj.offset.toInt = out.1.offset.toInt + j.toInt * 8 := by
      show (Int64.ofInt (out.1.offset.toInt + (Int64.ofInt (j.toInt * 8)).toInt)).toInt = _
      rw [i64_ofInt_toInt_of_bounds hjs_lo hjs_hi, hjmul_toInt]
    have hqjnn : 0 ≤ qj.offset.toInt := by omega
    have hqjle : qj.offset.toInt.toNat + 8 ≤ blk.size := by omega
    have hblk' : h' qj.alloc = some (writeU64Block blk q.offset.toInt.toNat v.toUInt64) := by
      simp [h', q, qj]
    have hqjle' : qj.offset.toInt.toNat + 8 ≤ (writeU64Block blk q.offset.toInt.toNat v.toUInt64).size := by
      rw [writeU64Block_size]; exact hqjle
    have hbyte_eq : ∀ b : Nat, (hb : b < 8) →
        (writeU64Block blk q.offset.toInt.toNat v.toUInt64)[qj.offset.toInt.toNat + b]'(by omega) =
        blk[qj.offset.toInt.toNat + b]'(by omega) := by
      intro b hb
      exact writeU64Block_getElem_outside (by omega) (by omega)
    unfold readSliceI64LE readI64LE
    simp only [show (j.toInt < 0 || j.toInt ≥ out.2.toInt) = false by
      simp [show ¬ j.toInt < 0 by omega, show ¬ j.toInt ≥ out.2.toInt by omega],
      show ¬ (j.toInt * 8 > i64MaxInt) by omega, Bool.false_eq_true, ↓reduceIte,
      hjptr, LeadinTheory.result_bind_ok]
    rw [readU64LE_of_lookup hblk' hqjnn hqjle', readU64LE_of_lookup (h := h) (p := qj) hblk hqjnn hqjle]
    have hb0 := hbyte_eq 0 (by omega)
    have hb1 := hbyte_eq 1 (by omega)
    have hb2 := hbyte_eq 2 (by omega)
    have hb3 := hbyte_eq 3 (by omega)
    have hb4 := hbyte_eq 4 (by omega)
    have hb5 := hbyte_eq 5 (by omega)
    have hb6 := hbyte_eq 6 (by omega)
    have hb7 := hbyte_eq 7 (by omega)
    simp only [Nat.add_zero] at hb0
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

private theorem readSliceI64LE_congr {h1 h2 : SepHeap} {out : Ptr × I64} {idx : I64}
    (hl : h1 out.1.alloc = h2 out.1.alloc) :
    readSliceI64LE h1 out.1 out.2 idx = readSliceI64LE h2 out.1 out.2 idx := by
  unfold readSliceI64LE
  by_cases h1c : (idx.toInt < 0 || idx.toInt ≥ out.2.toInt) = true
  · simp [h1c]
  · simp only [h1c]
    by_cases h2c : idx.toInt * 8 > i64MaxInt
    · simp [h2c]
    · simp only [h2c, ↓reduceIte]
      cases hptr : ptrAdd out.1 (Int64.ofInt (idx.toInt * 8)) with
      | ub m => rfl
      | ok q =>
        have hqa : q.alloc = out.1.alloc := LeadinTheory.ptrAdd_alloc_of_ok hptr
        simp only [LeadinTheory.result_bind_ok]
        exact readI64LE_congr (by rw [hqa]; exact hl)

-- ============================================================
-- Captured `uvarint`, `read_uvarint_at`, `read_zigzag_at` ↔ Spec
-- ============================================================

private def uvarintBody (b : U8) (i : I64) (acc : U64) : Result (LoopStep U64 (U64 × I64)) := do
  let shift : I64 := i * (7 : I64)
  if shift > (63 : I64) then do
    return LoopStep.ret (((0 : U64), (0 : I64)))
  let x : U64 := ← u64Shl (u8ToU64 (b &&& (127 : U8))) (i64ToU64 shift)
  let out : U64 := acc ||| x
  if b < (128 : U8) then do
    return LoopStep.ret ((out, (i + (1 : I64))))
  return LoopStep.cont out

private theorem i64_mul7_toInt {k : Nat} (hk : k ≤ 10) :
    ((Int64.ofInt (k : Int)) * (7 : I64)).toInt = (k : Int) * 7 := by
  have hkI : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
    i64_ofInt_nonneg (by omega) (by unfold i64MaxInt; omega)
  have h := i64_mul_toInt (a := Int64.ofInt (k : Int)) (b := (7 : I64))
    (by rw [hkI]; unfold i64MinInt; show -(2^63 : Int) ≤ (k : Int) * 7; omega)
    (by rw [hkI]; unfold i64MaxInt; show (k : Int) * 7 ≤ 2^63 - 1; omega)
  rw [hkI] at h; exact h

private theorem i64ToU64_mul7_eq {k : Nat} (hk : k ≤ 9) :
    i64ToU64 ((Int64.ofInt (k : Int)) * (7 : I64)) = UInt64.ofNat (k * 7) := by
  apply UInt64.toNat_inj.mp
  have h := i64_mul7_toInt (k := k) (by omega)
  rw [i64ToU64_toNat_of_nonneg (by omega), h, ofNat_u64_toNat_of_lt (by omega)]
  omega

private theorem sliceLoopAux_uvarint_eq_ref (data : OdinSlice U8) (pos : Nat)
    (hpos : pos ≤ data.size) :
    ∀ (k : Nat) (acc : U64), k ≤ 10 →
      (do
        match ← sliceLoopAux (data.extract pos data.size) k acc uvarintBody with
        | .ret r => return r
        | .done _ => return ((0 : U64), (0 : I64))) =
      .ok (match decodeUvarintAux data pos k acc with
        | none => ((0 : U64), (0 : I64))
        | some (v, nextPos) => (v, Int64.ofInt ((nextPos - pos : Nat) : Int))) := by
  intro k
  -- Strong downward induction from k = 10 down to 0 via rem = 10 - k
  have haux : ∀ (rem : Nat) (k : Nat) (acc : U64), 10 - k = rem → k ≤ 10 →
      (do
        match ← sliceLoopAux (data.extract pos data.size) k acc uvarintBody with
        | .ret r => return r
        | .done _ => return ((0 : U64), (0 : I64))) =
      .ok (match decodeUvarintAux data pos k acc with
        | none => ((0 : U64), (0 : I64))
        | some (v, nextPos) => (v, Int64.ofInt ((nextPos - pos : Nat) : Int))) := by
    intro rem
    induction rem with
    | zero =>
      intro k acc hrem hk
      have hk10 : k = 10 := by omega
      subst hk10
      rw [decodeUvarintAux.eq_def]
      simp only [show ¬ (10 < 10) by omega, ↓reduceDIte]
      unfold sliceLoopAux
      by_cases hlt : 10 < (data.extract pos data.size).size
      · simp only [hlt, ↓reduceDIte]
        have hgt : (Int64.ofInt ((10 : Nat) : Int)) * (7 : I64) > (63 : I64) := by
          rw [gt_iff_lt, Int64.lt_iff_toInt_lt, i64_mul7_toInt (k := 10) (by omega)]
          decide
        unfold uvarintBody
        simp only [hgt, ↓reduceIte, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      · simp only [hlt, ↓reduceDIte, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    | succ rem ih =>
      intro k acc hrem hk
      have hk9 : k < 10 := by omega
      rw [decodeUvarintAux.eq_def]
      simp only [hk9, ↓reduceDIte]
      have hextsz : (data.extract pos data.size).size = data.size - pos := by
        simp [Array.size_extract]
      unfold sliceLoopAux
      by_cases hlt : pos + k < data.size
      · have hlt' : k < (data.extract pos data.size).size := by omega
        have helem : (data.extract pos data.size)[k]'hlt' = data[pos + k]'hlt := by
          simp [Array.getElem_extract]
        have hnotgt : ¬ ((Int64.ofInt (k : Int)) * (7 : I64) > (63 : I64)) := by
          rw [gt_iff_lt, Int64.lt_iff_toInt_lt, i64_mul7_toInt (by omega)]
          show ¬ ((63 : Int) < (k : Int) * 7); omega
        have hshlEq := i64ToU64_mul7_eq (k := k) (by omega)
        have hshlOk : u64Shl (u8ToU64 ((data[pos + k]'hlt) &&& (127 : U8)))
            (i64ToU64 ((Int64.ofInt (k : Int)) * (7 : I64))) =
            .ok (u8ToU64 ((data[pos + k]'hlt) &&& (127 : U8)) <<< UInt64.ofNat (k * 7)) := by
          rw [hshlEq]
          exact u64Shl_ok _ _ (by rw [ofNat_u64_toNat_of_lt (by omega)]; omega)
        simp only [hlt, hlt', ↓reduceDIte, helem]
        have hbody : uvarintBody (data[pos + k]'hlt) (Int64.ofInt (k : Int)) acc =
            .ok (if data[pos + k]'hlt < (128 : U8) then
              LoopStep.ret (acc ||| (u8ToU64 ((data[pos + k]'hlt) &&& (127 : U8)) <<< UInt64.ofNat (k * 7)),
                Int64.ofInt (k : Int) + (1 : I64))
            else
              LoopStep.cont (acc ||| (u8ToU64 ((data[pos + k]'hlt) &&& (127 : U8)) <<< UInt64.ofNat (k * 7)))) := by
          unfold uvarintBody
          simp only [hnotgt, ↓reduceIte, hshlOk, LeadinTheory.result_bind_ok,
            LeadinTheory.result_pure_eq]
          by_cases hb : data[pos + k]'hlt < (128 : U8) <;> simp [hb]
        rw [hbody]
        simp only [LeadinTheory.result_bind_ok]
        by_cases hb : data[pos + k]'hlt < (128 : U8)
        · simp only [hb, ↓reduceIte, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
            LeadinTheory.result_ok_inj, Prod.mk.injEq, true_and]
          apply Int64.toInt_inj.mp
          have hkI : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
            i64_ofInt_nonneg (by omega) (by unfold i64MaxInt; omega)
          rw [i64_add_toInt (by rw [hkI]; unfold i64MinInt; show -(2^63 : Int) ≤ (k : Int) + 1; omega)
              (by rw [hkI]; unfold i64MaxInt; show (k : Int) + 1 ≤ 2^63 - 1; omega), hkI,
              i64_ofInt_nonneg (by omega) (by unfold i64MaxInt; omega)]
          show (k : Int) + 1 = ((pos + k + 1 - pos : Nat) : Int)
          omega
        · simp only [hb, ↓reduceIte]
          exact ih (k + 1) _ (by omega) (by omega)
      · have hlt' : ¬ (k < (data.extract pos data.size).size) := by omega
        simp only [hlt, hlt', ↓reduceDIte, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  intro acc hk
  exact haux (10 - k) k acc rfl hk

private theorem decodeUvarintAux_bounds (data : OdinSlice U8) (pos : Nat) :
    ∀ (rem k : Nat) (acc : U64) (v : U64) (nextPos : Nat),
      10 - k = rem → k ≤ 10 →
      decodeUvarintAux data pos k acc = some (v, nextPos) →
      pos + k < nextPos ∧ nextPos ≤ pos + 10 ∧ nextPos ≤ data.size := by
  intro rem
  induction rem with
  | zero =>
    intro k acc v nextPos hrem hk h
    have hk10 : k = 10 := by omega
    subst hk10
    rw [decodeUvarintAux.eq_def] at h; simp at h
  | succ rem ih =>
    intro k acc v nextPos hrem hk h
    have hk9 : k < 10 := by omega
    rw [decodeUvarintAux.eq_def] at h
    simp only [hk9, ↓reduceDIte] at h
    split at h
    · rename_i hp
      split at h
      · injection h with hpair
        have hnp : nextPos = pos + k + 1 := (Prod.mk.inj hpair).2.symm
        omega
      · have hb := ih (k + 1) _ v nextPos (by omega) (by omega) h
        omega
    · cases h

private theorem decodeUvarintAt_bounds {data : OdinSlice U8} {pos : Nat} {v : U64} {nextPos : Nat}
    (h : decodeUvarintAt data pos = some (v, nextPos)) :
    pos < nextPos ∧ nextPos ≤ pos + 10 ∧ nextPos ≤ data.size := by
  have hb := decodeUvarintAux_bounds data pos 10 0 0 v nextPos rfl (by omega) h
  omega

theorem read_uvarint_at_eq_ref {h : SepHeap} {data : OdinSlice U8} {posPtr : Ptr}
    {posVal : I64} (hsize : (data.size : Int) ≤ i64MaxInt)
    (hpos : readI64LE h posPtr = .ok posVal)
    (hp0 : 0 ≤ posVal.toInt) (hpLe : posVal.toInt ≤ (data.size : Int)) :
    (decodeUvarintAt data posVal.toInt.toNat = none →
      read_uvarint_at h data posPtr = .ok (((0 : U64), false), h)) ∧
    (∀ v nextPos, decodeUvarintAt data posVal.toInt.toNat = some (v, nextPos) →
      ∃ h', read_uvarint_at h data posPtr = .ok ((v, true), h') ∧
        readI64LE h' posPtr = .ok (Int64.ofInt (nextPos : Int)) ∧
        ∀ k, k ≠ posPtr.alloc → h' k = h k) := by
  suffices hmatch :
      match decodeUvarintAt data posVal.toInt.toNat with
      | none => read_uvarint_at h data posPtr = .ok (((0 : U64), false), h)
      | some (v, nextPos) =>
        ∃ h', read_uvarint_at h data posPtr = .ok ((v, true), h') ∧
          readI64LE h' posPtr = .ok (Int64.ofInt (nextPos : Int)) ∧
          ∀ k, k ≠ posPtr.alloc → h' k = h k by
    constructor
    · intro hd; rw [hd] at hmatch; exact hmatch
    · intro v nextPos hd; rw [hd] at hmatch; exact hmatch
  have hlen := sliceLen_ok data hsize
  have hlenI : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
    i64_ofInt_nonneg (by omega) hsize
  have hsub : sliceSub data posVal (Int64.ofInt (data.size : Int)) =
      .ok (data.extract posVal.toInt.toNat data.size) := by
    rw [sliceSub_ok data posVal (Int64.ofInt (data.size : Int)) hp0 (by rw [hlenI]; omega)
      (by rw [hlenI]; omega), hlenI]
    simp
  have hsubSz : ((data.extract posVal.toInt.toNat data.size).size : Int) ≤ i64MaxInt := by
    simp [Array.size_extract]; omega
  have huv : uvarint (data.extract posVal.toInt.toNat data.size) =
      .ok (match decodeUvarintAt data posVal.toInt.toNat with
        | none => ((0 : U64), (0 : I64))
        | some (v, nextPos) => (v, Int64.ofInt ((nextPos - posVal.toInt.toNat : Nat) : Int))) := by
    have h1 := sliceLoopAux_uvarint_eq_ref data posVal.toInt.toNat (by omega) 0 (0 : U64) (by omega)
    unfold uvarint sliceLoop
    simp only [show ¬ (((data.extract posVal.toInt.toNat data.size).size : Int) > i64MaxInt) by omega,
      ↓reduceIte]
    exact h1
  unfold read_uvarint_at
  simp only [hpos, hlen, hsub, huv, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  cases hdec : decodeUvarintAt data posVal.toInt.toNat with
  | none =>
    simp
  | some p =>
    obtain ⟨v, nextPos⟩ := p
    have hbd := decodeUvarintAt_bounds hdec
    have hdiff_pos : 0 < nextPos - posVal.toInt.toNat := by omega
    have hdiff_le : ((nextPos - posVal.toInt.toNat : Nat) : Int) ≤ i64MaxInt := by
      unfold i64MaxInt; omega
    have hdiff_toInt : (Int64.ofInt ((nextPos - posVal.toInt.toNat : Nat) : Int)).toInt =
        ((nextPos - posVal.toInt.toNat : Nat) : Int) :=
      i64_ofInt_nonneg (by omega) hdiff_le
    have hne0 : (Int64.ofInt ((nextPos - posVal.toInt.toNat : Nat) : Int) == (0 : I64)) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      have := congrArg Int64.toInt heq
      rw [hdiff_toInt] at this
      exact absurd this (by show ((nextPos - posVal.toInt.toNat : Nat) : Int) ≠ 0; omega)
    have hsum : posVal + Int64.ofInt ((nextPos - posVal.toInt.toNat : Nat) : Int) =
        Int64.ofInt (nextPos : Int) := by
      apply Int64.toInt_inj.mp
      rw [i64_add_toInt (by rw [hdiff_toInt]; unfold i64MinInt; omega)
          (by rw [hdiff_toInt]; omega), hdiff_toInt,
          i64_ofInt_nonneg (by omega) (by omega)]
      omega
    obtain ⟨h', hwr, hrd', hfr⟩ := writeI64LE_ok_of_read (v := Int64.ofInt (nextPos : Int)) hpos
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hsum, hwr,
      LeadinTheory.result_bind_ok]
    exact ⟨h', rfl, hrd', hfr⟩

theorem read_zigzag_at_eq_ref {h : SepHeap} {data : OdinSlice U8} {posPtr : Ptr}
    {posVal : I64} (hsize : (data.size : Int) ≤ i64MaxInt)
    (hpos : readI64LE h posPtr = .ok posVal)
    (hp0 : 0 ≤ posVal.toInt) (hpLe : posVal.toInt ≤ (data.size : Int)) :
    (decodeZigzagAt data posVal.toInt.toNat = none →
      read_zigzag_at h data posPtr = .ok (((0 : I64), false), h)) ∧
    (∀ z nextPos, decodeZigzagAt data posVal.toInt.toNat = some (z, nextPos) →
      ∃ h', read_zigzag_at h data posPtr = .ok ((z, true), h') ∧
        readI64LE h' posPtr = .ok (Int64.ofInt (nextPos : Int)) ∧
        ∀ k, k ≠ posPtr.alloc → h' k = h k) := by
  suffices hmatch :
      match decodeZigzagAt data posVal.toInt.toNat with
      | none => read_zigzag_at h data posPtr = .ok (((0 : I64), false), h)
      | some (z, nextPos) =>
        ∃ h', read_zigzag_at h data posPtr = .ok ((z, true), h') ∧
          readI64LE h' posPtr = .ok (Int64.ofInt (nextPos : Int)) ∧
          ∀ k, k ≠ posPtr.alloc → h' k = h k by
    constructor
    · intro hd; rw [hd] at hmatch; exact hmatch
    · intro z nextPos hd; rw [hd] at hmatch; exact hmatch
  have huv := read_uvarint_at_eq_ref hsize hpos hp0 hpLe
  unfold decodeZigzagAt read_zigzag_at
  cases hdec : decodeUvarintAt data posVal.toInt.toNat with
  | none =>
    simp [huv.1 hdec]
  | some p =>
    obtain ⟨u, nextPos⟩ := p
    obtain ⟨h', hru, hrd', hfr⟩ := huv.2 u nextPos hdec
    have hshr1 : u64Shr u (1 : U64) = .ok (u >>> (1 : U64)) :=
      u64Shr_ok u (1 : U64) (by decide)
    refine ⟨h', ?_, hrd', hfr⟩
    simp only [hru, hshr1, ↓reduceIte, LeadinTheory.result_bind_ok, zigzagDecode]
    rfl

-- ============================================================
-- Captured `read_bits_u64` ↔ `readBitsRef`
-- ============================================================

private theorem pow256_eq (k : Nat) : (256 : Nat) ^ k = 2 ^ (8 * k) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl]
  exact (Nat.pow_mul 2 8 k).symm

private theorem byteNat_lt (data : OdinSlice U8) (idx : Nat) : byteNat data idx < 256 := by
  by_cases h : idx < data.size
  · unfold byteNat; simp only [h, ↓reduceDIte]; exact UInt8.toNat_lt _
  · unfold byteNat; simp [h]

private theorem lePartial_lt (data : OdinSlice U8) (n k : Nat) :
    lePartial data n k < 256 ^ k := by
  induction k with
  | zero => simp [lePartial]
  | succ k ih =>
    have hb := byteNat_lt data (n + k)
    have hle : byteNat data (n + k) * 256 ^ k ≤ 255 * 256 ^ k :=
      Nat.mul_le_mul_right _ (by omega)
    have hsucc : (256 : Nat) ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k
    show lePartial data n k + byteNat data (n + k) * 256 ^ k < 256 ^ (k + 1)
    rw [hsucc]; omega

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
    · rename_i hjk; exact ih j (by omega)
    · rename_i hjk
      have hdiv : j / 8 = k := by omega
      have hmod : j % 8 = j - 8 * k := by omega
      rw [hdiv, hmod]

private theorem or_shiftLeft {S b m : Nat} (hS : S < 2 ^ m) :
    S ||| (b <<< m) = S + b * 2 ^ m := by
  have h := Nat.shiftLeft_add_eq_or_of_lt hS b
  rw [Nat.shiftLeft_eq] at h
  rw [Nat.shiftLeft_eq, Nat.or_comm, ← h, Nat.add_comm]

private theorem testBit_false_of_ge {x m j : Nat} (hx : x < 2 ^ m) (hjm : m ≤ j) :
    Nat.testBit x j = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hle : (2 : Nat) ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hjm
  rw [Nat.div_eq_of_lt (by omega : x < 2 ^ j)]; simp

private theorem readBitsRefAux_testBit (data : OdinSlice U8) (bitPos : Nat) :
    ∀ (w j : Nat), w ≤ 64 → j < 64 →
      Nat.testBit (readBitsRefAux data bitPos w).toNat j =
        (decide (j < w) && sliceBitAt data (bitPos + j)) := by
  intro w
  induction w with
  | zero =>
    intro j _ _
    simp [readBitsRefAux]
  | succ w ih =>
    intro j hw hj
    unfold readBitsRefAux
    have hwlt : w < 64 := by omega
    have hshl : ((1 : U64) <<< UInt64.ofNat w).toNat = 2 ^ w := by
      rw [UInt64.toNat_shiftLeft, ofNat_u64_toNat_of_lt (by omega), Nat.mod_eq_of_lt hwlt]
      show (1 <<< w) % 2 ^ 64 = 2 ^ w
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hle : 2 ^ w ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
      have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
      exact Nat.mod_eq_of_lt (by omega)
    by_cases hbit : sliceBitAt data (bitPos + w) = true
    · simp only [hbit, ↓reduceIte]
      rw [UInt64.toNat_or, Nat.testBit_or, ih j (by omega) hj, hshl, Nat.testBit_two_pow]
      by_cases hjw : j = w
      · subst hjw
        simp [hbit]
      · have hne : decide (w = j) = false := decide_eq_false (Ne.symm hjw)
        simp only [hne, Bool.or_false]
        have hiff : (j < w) ↔ (j < w + 1) := by omega
        by_cases h1 : j < w <;> simp [h1, show (j < w + 1) ↔ (j < w) from hiff.symm]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      rw [ih j (by omega) hj]
      by_cases hjw : j = w
      · subst hjw
        have hbf : sliceBitAt data (bitPos + j) = false := Bool.eq_false_iff.mpr hbit
        simp [hbf]
      · have hiff : (j < w) ↔ (j < w + 1) := by omega
        by_cases h1 : j < w <;> simp [h1, show (j < w + 1) ↔ (j < w) from hiff.symm]

private theorem u64_eq_of_testBit {a b : U64}
    (h : ∀ j : Nat, j < 64 → Nat.testBit a.toNat j = Nat.testBit b.toNat j) : a = b := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · exact h j hj
  · rw [testBit_false_of_ge (UInt64.toNat_lt a) (by omega),
        testBit_false_of_ge (UInt64.toNat_lt b) (by omega)]

private def padBody (data : OdinSlice U8) (off : I64) (i : I64) (acc : U64) :
    Result (LoopStep U64 U64) := do
  let mut v : U64 := acc
  if ((off + i) < (← sliceLen (data))) then do
    let __asgn_18 : U64 := (← u64Shl ((u8ToU64 ((← sliceGet (data) ((off + i))))))
      ((i64ToU64 (((8 : I64) * i)))))
    let __upd_19 : U64 := (v ||| __asgn_18)
    v := __upd_19
  return LoopStep.cont v

private theorem i64_mul8_toInt {s : Nat} (hs : s ≤ 7) :
    ((8 : I64) * Int64.ofInt (s : Int)).toInt = 8 * (s : Int) := by
  have hsI : (Int64.ofInt (s : Int)).toInt = (s : Int) :=
    i64_ofInt_nonneg (by omega) (by unfold i64MaxInt; omega)
  have h := i64_mul_toInt (a := (8 : I64)) (b := Int64.ofInt (s : Int))
    (by rw [hsI]; unfold i64MinInt; show -(2^63 : Int) ≤ 8 * (s : Int); omega)
    (by rw [hsI]; unfold i64MaxInt; show 8 * (s : Int) ≤ 2^63 - 1; omega)
  rw [hsI] at h; exact h

private theorem padLoopAux {data : OdinSlice U8} {off : I64}
    (hsize : (data.size : Int) ≤ i64MaxInt) (hoff0 : 0 ≤ off.toInt)
    (hoff8 : off.toInt + 8 ≤ i64MaxInt) :
    ∀ (rem : Nat) (cur : Int) (s : Nat) (acc : U64),
      cur = (s : Int) → s + rem = 8 →
      acc.toNat = lePartial data off.toInt.toNat s →
      ∃ acc', rangeLoopNat cur rem acc (padBody data off) = .ok (.done acc') ∧
        acc'.toNat = lePartial data off.toInt.toNat 8 := by
  intro rem
  induction rem with
  | zero =>
    intro cur s acc _ hs hacc
    have hs8 : s = 8 := by omega
    subst hs8; exact ⟨acc, rfl, hacc⟩
  | succ rem ih =>
    intro cur s acc hcur hs hacc
    have hs7 : s ≤ 7 := by omega
    have hcurInt : (Int64.ofInt cur).toInt = cur :=
      i64_ofInt_nonneg (by omega) (by unfold i64MaxInt; omega)
    have hidxInt : (off + Int64.ofInt cur).toInt = off.toInt + cur := by
      have h := i64_add_toInt (a := off) (b := Int64.ofInt cur)
        (by rw [hcurInt]; unfold i64MinInt; omega) (by rw [hcurInt]; omega)
      rw [hcurInt] at h; exact h
    have hlen := sliceLen_ok data hsize
    have hlenInt : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
      i64_ofInt_nonneg (by omega) hsize
    have hstep : ∃ acc1, padBody data off (Int64.ofInt cur) acc = .ok (.cont acc1) ∧
        acc1.toNat = lePartial data off.toInt.toNat (s + 1) := by
      by_cases hlt : off.toInt + cur < (data.size : Int)
      · have h1lt : (off + Int64.ofInt cur).toInt.toNat < data.size := by rw [hidxInt]; omega
        have hcond : (off + Int64.ofInt cur) < Int64.ofInt (data.size : Int) := by
          rw [Int64.lt_iff_toInt_lt, hidxInt, hlenInt]; exact hlt
        have hget := sliceGet_ok data (off + Int64.ofInt cur) (by rw [hidxInt]; omega) h1lt
        have hshiftEq : i64ToU64 ((8 : I64) * Int64.ofInt cur) = UInt64.ofNat (8 * s) := by
          have hm8 := i64_mul8_toInt hs7
          rw [hcur]
          apply UInt64.toNat_inj.mp
          rw [i64ToU64_toNat_of_nonneg (by rw [hm8]; omega), hm8,
              ofNat_u64_toNat_of_lt (by omega)]
          omega
        have hshl : u64Shl (u8ToU64 (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt))
            (i64ToU64 ((8 : I64) * Int64.ofInt cur)) =
            .ok (u8ToU64 (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt) <<< UInt64.ofNat (8 * s)) := by
          rw [hshiftEq]
          exact u64Shl_ok _ _ (by rw [ofNat_u64_toNat_of_lt (by omega)]; omega)
        refine ⟨acc ||| (u8ToU64 (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt) <<< UInt64.ofNat (8 * s)),
          ?_, ?_⟩
        · unfold padBody
          simp only [hlen, LeadinTheory.result_bind_ok, hcond, ↓reduceIte, hget, hshl,
            LeadinTheory.result_pure_eq]
        · have hshlNat : (u8ToU64 (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt) <<<
              UInt64.ofNat (8 * s)).toNat = byteNat data (off.toInt.toNat + s) * 256 ^ s := by
            have hu8 : (u8ToU64 (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt)).toNat =
                (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt).toNat := by simp [u8ToU64]
            rw [UInt64.toNat_shiftLeft, ofNat_u64_toNat_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega : 8 * s < 64), hu8, Nat.shiftLeft_eq]
            have hbnd : (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt).toNat * 2 ^ (8 * s) < 2 ^ 64 := by
              have hb1 : (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt).toNat ≤ 255 := by
                have := UInt8.toNat_lt (data[(off + Int64.ofInt cur).toInt.toNat]'h1lt); omega
              have hb2 : (2 : Nat) ^ (8 * s) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
              have hb3 : (255 : Nat) * 2 ^ 56 < 2 ^ 64 := by decide
              have := Nat.mul_le_mul hb1 hb2; omega
            rw [Nat.mod_eq_of_lt hbnd, ← pow256_eq s]
            have hidxEq : (off + Int64.ofInt cur).toInt.toNat = off.toInt.toNat + s := by
              rw [hidxInt]; omega
            have hltS : off.toInt.toNat + s < data.size := by omega
            have hbnEq : byteNat data (off.toInt.toNat + s) = (data[off.toInt.toNat + s]'hltS).toNat := by
              unfold byteNat; simp only [hltS, ↓reduceDIte]
            rw [hbnEq]
            congr 1
            exact congrArg UInt8.toNat (array_getElem_eq_of_index_eq hidxEq h1lt hltS)
          rw [UInt64.toNat_or, hacc, hshlNat]
          have hSlt : lePartial data off.toInt.toNat s < 2 ^ (8 * s) := by
            rw [← pow256_eq s]; exact lePartial_lt data off.toInt.toNat s
          show lePartial data off.toInt.toNat s ||| byteNat data (off.toInt.toNat + s) * 256 ^ s =
            lePartial data off.toInt.toNat s + byteNat data (off.toInt.toNat + s) * 256 ^ s
          rw [pow256_eq s, ← Nat.shiftLeft_eq, or_shiftLeft hSlt, Nat.shiftLeft_eq]
      · have hcond : ¬ ((off + Int64.ofInt cur) < Int64.ofInt (data.size : Int)) := by
          rw [Int64.lt_iff_toInt_lt, hidxInt, hlenInt]; exact hlt
        have hbyte : byteNat data (off.toInt.toNat + s) = 0 := by
          unfold byteNat; simp only [show ¬ (off.toInt.toNat + s < data.size) by omega, ↓reduceDIte]
        refine ⟨acc, ?_, ?_⟩
        · unfold padBody
          simp only [hlen, LeadinTheory.result_bind_ok, hcond, ↓reduceIte, LeadinTheory.result_pure_eq]
        · rw [hacc]
          show lePartial data off.toInt.toNat s =
            lePartial data off.toInt.toNat s + byteNat data (off.toInt.toNat + s) * 256 ^ s
          rw [hbyte]; omega
    obtain ⟨acc1, hbody, hacc1⟩ := hstep
    obtain ⟨acc', hloop, hacc'⟩ := ih (cur + 1) (s + 1) acc1 (by omega) (by omega) hacc1
    refine ⟨acc', ?_, hacc'⟩
    unfold rangeLoopNat; simp only [hbody, LeadinTheory.result_bind_ok]; exact hloop

theorem load_u64_padded_eq {data : OdinSlice U8} {off : I64}
    (hsize : (data.size : Int) ≤ i64MaxInt) (hoff0 : 0 ≤ off.toInt)
    (hoff8 : off.toInt + 8 ≤ i64MaxInt) :
    load_u64_padded data off = .ok (UInt64.ofNat (lePartial data off.toInt.toNat 8)) := by
  obtain ⟨acc', hloopNat, hacc'⟩ := padLoopAux hsize hoff0 hoff8 8 0 0 (0 : U64) rfl rfl (by simp [lePartial])
  have hloop : rangeLoop (0 : I64) (8 : I64) (0 : U64) (padBody data off) = .ok (.done acc') := by
    unfold rangeLoop
    simp only [show ((0 : I64).toInt) = (0 : Int) from rfl, show ((8 : I64).toInt) = (8 : Int) from rfl,
      show ((8 : Int) - (0 : Int)).toNat = 8 from rfl, show ((0 : Int) < (8 : Int)) by decide, ↓reduceIte]
    exact hloopNat
  have hform : load_u64_padded data off = (do
      match ← rangeLoop (0 : I64) (8 : I64) (0 : U64) (padBody data off) with
      | .ret r => return r
      | .done v => return v) := rfl
  rw [hform, hloop]
  simp only [LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj]
  have hlt64 : lePartial data off.toInt.toNat 8 < 2 ^ 64 := by
    have h := lePartial_lt data off.toInt.toNat 8; rw [pow256_eq 8] at h; exact h
  apply UInt64.toNat_inj.mp
  rw [hacc', ofNat_u64_toNat_of_lt hlt64]

theorem load_u64_le_eq {data : OdinSlice U8} {off : I64}
    (hoff0 : 0 ≤ off.toInt) (hoff8 : off.toInt + 8 ≤ (data.size : Int)) :
    load_u64_le data off = .ok (UInt64.ofNat (lePartial data off.toInt.toNat 8)) := by
  have h2 : off.toInt.toNat + 8 ≤ data.size := by omega
  unfold load_u64_le sliceLoadU64LE
  simp only [show ¬ off.toInt < 0 by omega, ↓reduceIte, h2, ↓reduceDIte]
  congr 1; congr 1
  have hb : ∀ i (hi : off.toInt.toNat + i < data.size),
      byteNat data (off.toInt.toNat + i) = (data[off.toInt.toNat + i]'hi).toNat := by
    intro i hi; unfold byteNat; simp only [hi, ↓reduceDIte]
  show _ = ((((0 + byteNat data (off.toInt.toNat + 0) * 256 ^ 0) +
      byteNat data (off.toInt.toNat + 1) * 256 ^ 1) +
      byteNat data (off.toInt.toNat + 2) * 256 ^ 2) +
      byteNat data (off.toInt.toNat + 3) * 256 ^ 3) +
      byteNat data (off.toInt.toNat + 4) * 256 ^ 4 +
      byteNat data (off.toInt.toNat + 5) * 256 ^ 5 +
      byteNat data (off.toInt.toNat + 6) * 256 ^ 6 +
      byteNat data (off.toInt.toNat + 7) * 256 ^ 7
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  simp only [Nat.add_zero]; omega

private theorem i64_shr3_toInt {a : I64} : (a >>> (3 : I64)).toInt = a.toInt / 8 := by
  have h2 : (a >>> (3 : I64)).toInt =
      (a.toBitVec.sshiftRight' ((3 : I64).toBitVec.smod 64)).toInt := rfl
  rw [h2, BitVec.toInt_sshiftRight']
  have h3 : (((3 : I64).toBitVec.smod 64).toNat) = 3 := by decide
  rw [h3, Int.shiftRight_eq_div_pow]
  have h8 : (((2 ^ 3 : Nat) : Int)) = (8 : Int) := by decide
  rw [h8]; rfl

private theorem i64_and7_toInt {a : I64} (ha : 0 ≤ a.toInt) :
    (a &&& (7 : I64)).toInt = a.toInt % 8 := by
  have hbvNat : a.toBitVec.toNat = a.toInt.toNat := by
    have h1 := i64ToU64_toNat_of_nonneg ha
    have h2 : (i64ToU64 a).toNat = a.toBitVec.toNat := by
      show a.toUInt64.toNat = a.toBitVec.toNat; rw [← UInt64.toNat_toBitVec]; rfl
    omega
  have hnat : ((a &&& (7 : I64)).toBitVec).toNat = a.toInt.toNat % 8 := by
    rw [Int64.toBitVec_and, BitVec.toNat_and, show ((7 : I64).toBitVec).toNat = 7 by decide, hbvNat]
    exact Nat.and_two_pow_sub_one_eq_mod a.toInt.toNat 3
  have hlt8 : ((a &&& (7 : I64)).toBitVec).toNat < 8 := by rw [hnat]; exact Nat.mod_lt _ (by omega)
  have htoInt : (a &&& (7 : I64)).toInt = (((a &&& (7 : I64)).toBitVec).toNat : Int) := by
    have e : (a &&& (7 : I64)).toInt = (a &&& (7 : I64)).toBitVec.toInt := rfl
    rw [e, BitVec.toInt_eq_toNat_cond]
    have hlt : 2 * ((a &&& (7 : I64)).toBitVec).toNat < 2 ^ 64 := by omega
    simp only [hlt, ↓reduceIte]
  rw [htoInt, hnat]; omega

theorem read_bits_u64_eq_ref {data : OdinSlice U8} {bit_pos width : I64}
    (hsize : (data.size : Int) ≤ i64MaxInt)
    (hbp0 : 0 ≤ bit_pos.toInt) (hw0 : 0 ≤ width.toInt) (hw64 : width.toInt ≤ 64)
    (hbound : (bit_pos.toInt + width.toInt + 7) / 8 ≤ (data.size : Int))
    (hbp8 : bit_pos.toInt / 8 + 8 ≤ i64MaxInt) :
    read_bits_u64 data bit_pos width =
      .ok (readBitsRef data bit_pos.toInt.toNat width.toInt.toNat) := by
  by_cases hwz : width.toInt = 0
  · have hw0e : width = (0 : I64) := Int64.toInt_inj.mp hwz
    have hwN : width.toInt.toNat = 0 := by omega
    unfold read_bits_u64 readBitsRef
    rw [hwN, hw0e]
    simp [readBitsRefAux]
  · let m := bit_pos.toInt.toNat
    let w := width.toInt.toNat
    let B := m / 8
    let s := m % 8
    have hm : (m : Int) = bit_pos.toInt := by omega
    have hw : (w : Int) = width.toInt := by omega
    have hBInt : (B : Int) = bit_pos.toInt / 8 := by omega
    have hsInt : (s : Int) = bit_pos.toInt % 8 := by omega
    have hB_toInt : (Int64.ofInt (B : Int)).toInt = (B : Int) :=
      i64_ofInt_nonneg (by omega) (by omega)
    have hB8_toInt : (Int64.ofInt ((B : Int) + 8)).toInt = (B : Int) + 8 :=
      i64_ofInt_nonneg (by omega) (by omega)
    have hShr3 : i64Shr bit_pos (3 : I64) = .ok (Int64.ofInt (B : Int)) := by
      unfold i64Shr
      simp only [show (((3 : I64).toInt < 0) || ((3 : I64).toInt ≥ 64)) = false by decide,
        Bool.false_eq_true, ↓reduceIte, show Int64.ofInt ((3 : I64).toInt) = (3 : I64) by decide]
      congr 1; apply Int64.toInt_inj.mp; rw [i64_shr3_toInt, hB_toInt, hBInt]
    have hShEq : i64ToU64 (bit_pos &&& (7 : I64)) = UInt64.ofNat s := by
      apply UInt64.toNat_inj.mp
      rw [i64ToU64_toNat_of_nonneg (by rw [i64_and7_toInt hbp0]; omega),
          i64_and7_toInt hbp0, ofNat_u64_toNat_of_lt (by omega)]
      omega
    have hLen := sliceLen_ok data hsize
    have hLenI : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
      i64_ofInt_nonneg (by omega) hsize
    have hAdd8 : Int64.ofInt (B : Int) + (8 : I64) = Int64.ofInt ((B : Int) + 8) := by
      apply Int64.toInt_inj.mp
      rw [i64_add_toInt (by rw [hB_toInt]; unfold i64MinInt; show -(2^63 : Int) ≤ (B : Int) + 8; omega)
          (by rw [hB_toInt]; show (B : Int) + 8 ≤ i64MaxInt; omega), hB_toInt, hB8_toInt]
      rfl
    have hLoadLe : (B : Int) + 8 ≤ (data.size : Int) →
        load_u64_le data (Int64.ofInt (B : Int)) = .ok (UInt64.ofNat (lePartial data B 8)) := by
      intro hle
      have h := load_u64_le_eq (data := data) (off := Int64.ofInt (B : Int))
        (by rw [hB_toInt]; omega) (by rw [hB_toInt]; exact hle)
      simpa [hB_toInt] using h
    have hLoadPad : load_u64_padded data (Int64.ofInt (B : Int)) =
        .ok (UInt64.ofNat (lePartial data B 8)) := by
      have h := load_u64_padded_eq (data := data) (off := Int64.ofInt (B : Int)) hsize
        (by rw [hB_toInt]; omega) (by rw [hB_toInt]; omega)
      simpa [hB_toInt] using h
    have hLoadIff : (Int64.ofInt ((B : Int) + 8) ≤ Int64.ofInt (data.size : Int)) ↔
        ((B : Int) + 8 ≤ (data.size : Int)) := by
      rw [Int64.le_iff_toInt_le, hB8_toInt, hLenI]
    have hShrOk : u64Shr (UInt64.ofNat (lePartial data B 8)) (UInt64.ofNat s) =
        .ok (UInt64.ofNat (lePartial data B 8) >>> UInt64.ofNat s) :=
      u64Shr_ok _ _ (by rw [ofNat_u64_toNat_of_lt (by omega)]; omega)
    have hU64I : (u64ToI64 (UInt64.ofNat s)).toInt = (s : Int) := by
      rw [u64ToI64_toInt_of_le (by rw [ofNat_u64_toNat_of_lt (by omega)]; unfold i64MaxInt; omega),
          ofNat_u64_toNat_of_lt (by omega)]
    have hSpliceIff : (u64ToI64 (UInt64.ofNat s) + width > (64 : I64)) ↔ (s + w > 64) := by
      rw [gt_iff_lt, Int64.lt_iff_toInt_lt,
          i64_add_toInt (by rw [hU64I]; unfold i64MinInt; omega)
            (by rw [hU64I]; unfold i64MaxInt; omega), hU64I]
      show ((64 : Int) < (s : Int) + width.toInt) ↔ s + w > 64; omega
    have hGetOf : s + w > 64 →
        sliceGet data (Int64.ofInt ((B : Int) + 8)) = .ok (byteOrZero data (B + 8)) := by
      intro hsp
      have hlt : B + 8 < data.size := by omega
      have htoNat : (Int64.ofInt ((B : Int) + 8)).toInt.toNat = B + 8 := by rw [hB8_toInt]; omega
      rw [sliceGet_ok data (Int64.ofInt ((B : Int) + 8)) (by rw [hB8_toInt]; omega)
          (by rw [htoNat]; exact hlt)]
      unfold byteOrZero; simp only [hlt, ↓reduceDIte]
      congr 1; exact array_getElem_eq_of_index_eq htoNat _ _
    have hSub64 : (64 : U64) - UInt64.ofNat s = UInt64.ofNat (64 - s) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub, ofNat_u64_toNat_of_lt (by omega), ofNat_u64_toNat_of_lt (by omega)]
      show (2 ^ 64 - s + 64) % 2 ^ 64 = 64 - s
      have h64 : (64 : Nat) < 2 ^ 64 := by decide
      calc (2 ^ 64 - s + 64) % 2 ^ 64 = ((64 - s) + 2 ^ 64) % 2 ^ 64 := by congr 1; omega
        _ = (64 - s) % 2 ^ 64 := Nat.add_mod_right _ _
        _ = 64 - s := Nat.mod_eq_of_lt (by omega)
    have hShlOf : s + w > 64 →
        u64Shl (u8ToU64 (byteOrZero data (B + 8))) ((64 : U64) - UInt64.ofNat s) =
          .ok (u8ToU64 (byteOrZero data (B + 8)) <<< UInt64.ofNat (64 - s)) := by
      intro hsp; rw [hSub64]
      exact u64Shl_ok _ _ (by rw [ofNat_u64_toNat_of_lt (by omega)]; omega)
    have hMaskIff : (width < (64 : I64)) ↔ (w < 64) := by
      rw [Int64.lt_iff_toInt_lt]; show width.toInt < 64 ↔ w < 64; omega
    have hWCast : i64ToU64 width = UInt64.ofNat w := by
      apply UInt64.toNat_inj.mp
      rw [i64ToU64_toNat_of_nonneg hw0, ofNat_u64_toNat_of_lt (by omega)]
    have hShlMask : w < 64 → u64Shl (1 : U64) (i64ToU64 width) = .ok ((1 : U64) <<< UInt64.ofNat w) := by
      intro hwlt; rw [hWCast]
      exact u64Shl_ok _ _ (by rw [ofNat_u64_toNat_of_lt (by omega)]; omega)
    have hwNe0 : (width == (0 : I64)) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro h; apply hwz; rw [h]; rfl
    let L := UInt64.ofNat (lePartial data B 8)
    let v1 := L >>> UInt64.ofNat s
    let v2 := if s + w > 64 then v1 ||| (u8ToU64 (byteOrZero data (B + 8)) <<< UInt64.ofNat (64 - s)) else v1
    let vFinal := if w < 64 then v2 &&& (((1 : U64) <<< UInt64.ofNat w) - (1 : U64)) else v2
    have heval : read_bits_u64 data bit_pos width = .ok vFinal := by
      unfold read_bits_u64
      simp only [hwNe0, Bool.false_eq_true, ↓reduceIte, hShr3, hShEq, hLen, hAdd8,
        LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      by_cases hleB : (B : Int) + 8 ≤ (data.size : Int)
      · simp only [hLoadIff, hleB, ↓reduceIte, hLoadLe hleB, hShrOk, LeadinTheory.result_bind_ok]
        by_cases hsp : s + w > 64 <;>
          simp only [hSpliceIff, hsp, ↓reduceIte, hGetOf, hShlOf, LeadinTheory.result_bind_ok] <;>
          (by_cases hwlt : w < 64 <;>
            simp only [hMaskIff, hwlt, hsp, ↓reduceIte, hShlMask, LeadinTheory.result_bind_ok, vFinal, v2, v1, L])
      · simp only [hLoadIff, hleB, ↓reduceIte, hLoadPad, hShrOk, LeadinTheory.result_bind_ok]
        by_cases hsp : s + w > 64 <;>
          simp only [hSpliceIff, hsp, ↓reduceIte, hGetOf, hShlOf, LeadinTheory.result_bind_ok] <;>
          (by_cases hwlt : w < 64 <;>
            simp only [hMaskIff, hwlt, hsp, ↓reduceIte, hShlMask, LeadinTheory.result_bind_ok, vFinal, v2, v1, L])
    rw [heval]
    congr 1
    -- Show `vFinal = readBitsRef data m w` via bit-by-bit extensionality!
    apply u64_eq_of_testBit
    intro j hj
    unfold readBitsRef
    rw [readBitsRefAux_testBit data m w j (by omega) hj]
    have hLlt : lePartial data B 8 < 2 ^ 64 := by
      have h := lePartial_lt data B 8; rw [pow256_eq 8] at h; exact h
    have hLtoNat : L.toNat = lePartial data B 8 := ofNat_u64_toNat_of_lt hLlt
    have hbn : ∀ idx, byteNat data idx = (byteOrZero data idx).toNat := by
      intro idx; by_cases h : idx < data.size <;> simp [byteNat, byteOrZero, h]
    have htL : ∀ t, t < 64 → Nat.testBit (lePartial data B 8) t = sliceBitAt data (8 * B + t) := by
      intro t ht
      rw [lePartial_testBit data B 8 t (by omega), hbn]
      unfold sliceBitAt
      rw [show (8 * B + t) / 8 = B + t / 8 by omega, show (8 * B + t) % 8 = t % 8 by omega]
    have hsToNat : (UInt64.ofNat s).toNat = s := ofNat_u64_toNat_of_lt (by omega)
    have hv1_lt : s + j < 64 → Nat.testBit v1.toNat j = sliceBitAt data (m + j) := by
      intro hlt
      show Nat.testBit (L >>> UInt64.ofNat s).toNat j = _
      rw [UInt64.toNat_shiftRight, hsToNat, Nat.mod_eq_of_lt (by omega : s < 64), hLtoNat,
          Nat.testBit_shiftRight, htL (s + j) hlt, show 8 * B + (s + j) = m + j by omega]
    have hv1_ge : 64 ≤ s + j → Nat.testBit v1.toNat j = false := by
      intro hge
      show Nat.testBit (L >>> UInt64.ofNat s).toNat j = false
      rw [UInt64.toNat_shiftRight, hsToNat, Nat.mod_eq_of_lt (by omega : s < 64), hLtoNat,
          Nat.testBit_shiftRight]
      exact testBit_false_of_ge hLlt hge
    have hmask : w < 64 → (((1 : U64) <<< UInt64.ofNat w) - (1 : U64)).toNat = 2 ^ w - 1 := by
      intro hwlt
      rw [UInt64.toNat_sub, UInt64.toNat_shiftLeft, ofNat_u64_toNat_of_lt (by omega),
          Nat.mod_eq_of_lt hwlt]
      show (2 ^ 64 - 1 + (1 <<< w) % 2 ^ 64) % 2 ^ 64 = 2 ^ w - 1
      have hpow : (1 <<< w) = 2 ^ w := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hlt2 : 2 ^ w < 2 ^ 64 := by
        have h1 : 2 ^ w ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
        omega
      have hpos : 1 ≤ 2 ^ w := Nat.pow_pos (by omega)
      rw [hpow, Nat.mod_eq_of_lt hlt2]
      calc (2 ^ 64 - 1 + 2 ^ w) % 2 ^ 64 = ((2 ^ w - 1) + 2 ^ 64) % 2 ^ 64 := by congr 1; omega
        _ = (2 ^ w - 1) % 2 ^ 64 := Nat.add_mod_right _ _
        _ = 2 ^ w - 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hjw : j < w
    · have hv2_eq : Nat.testBit v2.toNat j = sliceBitAt data (m + j) := by
        by_cases hsp : s + w > 64
        · simp only [v2, hsp, ↓reduceIte, UInt64.toNat_or, Nat.testBit_or]
          have hu8sp : (u8ToU64 (byteOrZero data (B + 8))).toNat = (byteOrZero data (B + 8)).toNat := by
            simp [u8ToU64]
          have hshlSp : (u8ToU64 (byteOrZero data (B + 8)) <<< UInt64.ofNat (64 - s)).toNat =
              ((byteOrZero data (B + 8)).toNat <<< (64 - s)) % 2 ^ 64 := by
            rw [UInt64.toNat_shiftLeft, ofNat_u64_toNat_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega : 64 - s < 64), hu8sp]
          by_cases hlt : s + j < 64
          · rw [hv1_lt hlt, hshlSp, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
            simp [hj, show ¬ (j ≥ 64 - s) by omega]
          · rw [hv1_ge (by omega), hshlSp, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
            unfold sliceBitAt
            rw [show (m + j) / 8 = B + 8 by omega, show (m + j) % 8 = j - (64 - s) by omega]
            simp [hj, show j ≥ 64 - s by omega]
        · simp only [v2, hsp, ↓reduceIte]
          exact hv1_lt (by omega)
      by_cases hwlt : w < 64
      · simp only [vFinal, hwlt, ↓reduceIte, UInt64.toNat_and, Nat.testBit_and, hmask hwlt,
          Nat.testBit_two_pow_sub_one, decide_eq_true hjw, Bool.and_true, Bool.true_and]
        exact hv2_eq
      · simp only [vFinal, hwlt, ↓reduceIte, decide_eq_true hjw, Bool.true_and]
        exact hv2_eq
    · have hwlt : w < 64 := by omega
      simp only [vFinal, hwlt, ↓reduceIte, UInt64.toNat_and, Nat.testBit_and, hmask hwlt,
        Nat.testBit_two_pow_sub_one, decide_eq_false hjw, Bool.and_false, Bool.false_and]

-- ============================================================
-- Part B: Exact equivalence of `decode_delta_binary_packed_raw` ↔ `decodeDeltaRef`
-- ============================================================

private theorem i64ToU32_i32ToI64_u32ToI32 (x : U32) :
    i64ToU32 (i32ToI64 (u32ToI32 x)) = x := by
  unfold i64ToU32 i32ToI64 u32ToI32
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro i hi
  show ((x.toBitVec.signExtend 64).setWidth 32)[i] = x.toBitVec[i]
  rw [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

private theorem i64ToU64_u64ToI64 (x : U64) : i64ToU64 (u64ToI64 x) = x := by
  unfold i64ToU64 u64ToI64
  apply UInt64.toBitVec_inj.mp
  rfl

private theorem u64ToI64_i64ToU64 (x : I64) : u64ToI64 (i64ToU64 x) = x := by
  unfold u64ToI64 i64ToU64
  apply Int64.toBitVec_inj.mp
  rfl

private theorem i32ToI64_u32ToI32_i64ToU32 (x : I64) :
    i32ToI64 (u32ToI32 (i64ToU32 x)) = i32ToI64 (i64ToI32 x) := by
  have h : u32ToI32 (i64ToU32 x) = i64ToI32 x := by
    unfold u32ToI32 i64ToU32 i64ToI32
    apply Int32.toBitVec_inj.mp
    rw [UInt32.toBitVec_toInt32, UInt64.toBitVec_toUInt32, Int64.toBitVec_toUInt64,
        Int64.toBitVec_toInt32]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [BitVec.getElem_setWidth, BitVec.getElem_signExtend]
    simp [show i < 64 by omega]
  rw [h]

/-- Helper: `out[0..acc.size-1]` in `h` equals `acc`. -/
private def outMatchesArr (h : SepHeap) (out : Ptr × I64) (acc : Array I64) : Prop :=
  ∀ i : Nat, (hi : i < acc.size) →
    readSliceI64LE h out.1 out.2 (Int64.ofInt (i : Int)) = .ok (acc[i]'hi)

/-- Helper: `out[j]` for `j ≥ lo` in `h'` matches `h0`. -/
private def outTailUnchanged (h' h0 : SepHeap) (out : Ptr × I64) (lo : Nat) : Prop :=
  ∀ j : Nat, lo ≤ j → (j : Int) < out.2.toInt →
    readSliceI64LE h' out.1 out.2 (Int64.ofInt (j : Int)) =
    readSliceI64LE h0 out.1 out.2 (Int64.ofInt (j : Int))

/-- Helper: `bws` scratch block at `stackBase` has size 1024 and matches `bwsArr` on `0..bwsArr.size-1`. -/
private def bwsMatchesArr (h : SepHeap) (stackBase : AllocId) (bwsArr : Array U8) : Prop :=
  (∃ blk, h stackBase = some blk ∧ blk.size = 1024) ∧
  ∀ i : Nat, (hi : i < bwsArr.size) →
    readArrByte h { alloc := stackBase, offset := (0 : I64) } 1024 (Int64.ofInt (i : Int)) =
      .ok (bwsArr[i]'hi)

private theorem writeArrByte_bws_ok {h : SepHeap} {stackBase : AllocId} {blk : Block}
    {m : Nat} {bw : U8} (hblk : h stackBase = some blk) (hsz : blk.size = 1024) (hm : m < 1024) :
    ∃ h', writeArrByte h { alloc := stackBase, offset := (0 : I64) } 1024 (Int64.ofInt (m : Int)) bw = .ok h' ∧
      (∃ blk', h' stackBase = some blk' ∧ blk'.size = 1024) ∧
      readArrByte h' { alloc := stackBase, offset := (0 : I64) } 1024 (Int64.ofInt (m : Int)) = .ok bw ∧
      (∀ k, k ≠ stackBase → h' k = h k) ∧
      (∀ j : Nat, j < 1024 → j ≠ m →
        readArrByte h' { alloc := stackBase, offset := (0 : I64) } 1024 (Int64.ofInt (j : Int)) =
        readArrByte h { alloc := stackBase, offset := (0 : I64) } 1024 (Int64.ofInt (j : Int))) := by
  have hmI : (Int64.ofInt (m : Int)).toInt = (m : Int) :=
    i64_ofInt_nonneg (by omega) (by unfold i64MaxInt; omega)
  have hptr : ptrAdd { alloc := stackBase, offset := (0 : I64) } (Int64.ofInt (m : Int)) =
      .ok { alloc := stackBase, offset := Int64.ofInt (m : Int) } := by
    have h := ptrAdd_of_in_range (p := { alloc := stackBase, offset := (0 : I64) })
      (delta := Int64.ofInt (m : Int))
      (by rw [hmI]; unfold i64MinInt; show -(2^63 : Int) ≤ (0 : Int) + (m : Int); omega)
      (by rw [hmI]; unfold i64MaxInt; show (0 : Int) + (m : Int) ≤ 2^63 - 1; omega)
    simpa [hmI] using h
  have hwB : writeByte h { alloc := stackBase, offset := Int64.ofInt (m : Int) } bw =
      .ok (fun k => if k = stackBase then some (blk.set (Int64.ofInt (m : Int)).toInt.toNat bw (by rw [hmI]; omega)) else h k) :=
    writeByte_of_lookup hblk (by rw [hmI]; omega) (by rw [hmI]; omega)
  let h' : SepHeap := fun k => if k = stackBase then some (blk.set (Int64.ofInt (m : Int)).toInt.toNat bw (by rw [hmI]; omega)) else h k
  have hwa : writeArrByte h { alloc := stackBase, offset := (0 : I64) } 1024 (Int64.ofInt (m : Int)) bw = .ok h' := by
    unfold writeArrByte
    simp only [show ((Int64.ofInt (m : Int)).toInt < 0 || (Int64.ofInt (m : Int)).toInt ≥ (1024 : Nat)) = false by
      rw [hmI]; simp [show ¬ (m : Int) < 0 by omega, show ¬ (m : Int) ≥ (1024 : Int) by omega],
      Bool.false_eq_true, ↓reduceIte, hptr, LeadinTheory.result_bind_ok]
    exact hwB
  refine ⟨h', hwa, ?_, ?_, ?_, ?_⟩
  · refine ⟨blk.set (Int64.ofInt (m : Int)).toInt.toNat bw (by rw [hmI]; omega), ?_, ?_⟩
    · simp only [h', ↓reduceIte]
    · simp only [Array.size_set, hsz]
  · unfold readArrByte
    simp only [show ((Int64.ofInt (m : Int)).toInt < 0 || (Int64.ofInt (m : Int)).toInt ≥ (1024 : Nat)) = false by
      rw [hmI]; simp [show ¬ (m : Int) < 0 by omega, show ¬ (m : Int) ≥ (1024 : Int) by omega],
      Bool.false_eq_true, ↓reduceIte, hptr, LeadinTheory.result_bind_ok]
    exact readByte_writeByte_self hwB
  · intro k hk; simp [h', hk]
  · intro j hj hjne
    have hjI : (Int64.ofInt (j : Int)).toInt = (j : Int) :=
      i64_ofInt_nonneg (by omega) (by unfold i64MaxInt; omega)
    have hjptr : ptrAdd { alloc := stackBase, offset := (0 : I64) } (Int64.ofInt (j : Int)) =
        .ok { alloc := stackBase, offset := Int64.ofInt (j : Int) } := by
      have h := ptrAdd_of_in_range (p := { alloc := stackBase, offset := (0 : I64) })
        (delta := Int64.ofInt (j : Int))
        (by rw [hjI]; unfold i64MinInt; show -(2^63 : Int) ≤ (0 : Int) + (j : Int); omega)
        (by rw [hjI]; unfold i64MaxInt; show (0 : Int) + (j : Int) ≤ 2^63 - 1; omega)
      simpa [hjI] using h
    unfold readArrByte
    simp only [show ((Int64.ofInt (j : Int)).toInt < 0 || (Int64.ofInt (j : Int)).toInt ≥ (1024 : Nat)) = false by
      rw [hjI]; simp [show ¬ (j : Int) < 0 by omega, show ¬ (j : Int) ≥ (1024 : Int) by omega],
      Bool.false_eq_true, ↓reduceIte, hjptr, LeadinTheory.result_bind_ok]
    have hoffNe : (Int64.ofInt (j : Int)).toInt ≠ (Int64.ofInt (m : Int)).toInt := by
      rw [hjI, hmI]; omega
    exact readByte_writeByte_other_off hwB rfl hoffNe

private theorem readArrByte_congr {h1 h2 : SepHeap} {p : Ptr} {n : Nat} {idx : I64}
    (hl : h1 p.alloc = h2 p.alloc) :
    readArrByte h1 p n idx = readArrByte h2 p n idx := by
  unfold readArrByte
  by_cases hc : (idx.toInt < 0 || idx.toInt ≥ n) = true
  · simp [hc]
  · simp [hc]
    cases hptr : ptrAdd p idx with
    | ub m => rfl
    | ok q =>
      have hqa : q.alloc = p.alloc := LeadinTheory.ptrAdd_alloc_of_ok hptr
      simp only [LeadinTheory.result_bind_ok]
      exact readByte_congr (by rw [hqa]; exact hl)

private theorem freeBlock_ok_of_some {h : SepHeap} {id : AllocId} {blk : Block}
    (hs : h id = some blk) :
    freeBlock h id = .ok (fun k => if k = id then none else h k) := by
  unfold freeBlock; simp [hs]

private theorem allocBlock_ok_of_none {h : SepHeap} {id : AllocId} (n : Nat)
    (hn : h id = none) :
    allocBlock h id n = .ok (fun k => if k = id then some (Array.replicate n (0 : U8)) else h k) := by
  unfold allocBlock; simp [hn]

private theorem decodeMiniAux_size (isI32 : Bool) (minDelta : I64) (mini : OdinSlice U8)
    (w take : Nat) :
    ∀ (rem k : Nat) (cur : I64) (acc : Array I64), take - k = rem → k ≤ take →
      (decodeMiniAux isI32 minDelta mini w take k cur acc).2.size = acc.size + rem := by
  intro rem
  induction rem with
  | zero =>
    intro k cur acc hrem hk
    rw [decodeMiniAux.eq_def]
    simp [show ¬ (k < take) by omega]
  | succ rem ih =>
    intro k cur acc hrem hk
    rw [decodeMiniAux.eq_def]
    simp only [show k < take by omega, ↓reduceIte]
    have h := ih (k + 1) (stepDelta isI32 cur minDelta (readBitsRef mini (k * w) w))
      (acc.push (stepDelta isI32 cur minDelta (readBitsRef mini (k * w) w))) (by omega) (by omega)
    simp only [Array.size_push] at h
    omega

-- State type abbreviations matching `Stage19DeltaCaptured.decode_delta_binary_packed_raw`
private abbrev OuterSt :=
  I64 × U64 × I64 × I64 × I64 × SepHeap × I64 × I64 × U64 × OdinBool × OdinBool × OdinBool × OdinBool × U64 × I64

private abbrev BlockSt :=
  I64 × U64 × I64 × I64 × I64 × SepHeap × I64 × I64 × I64 × U64 × OdinBool × OdinBool × OdinBool × OdinBool × OdinBool × U64 × I64

private abbrev Inner32St :=
  I64 × U64 × U32 × I64 × I64 × I64 × SepHeap × I64 × U32 × I64 × (OdinSlice U8) × I64 × I64 × U64 × OdinBool × OdinBool × OdinBool × OdinBool × OdinBool × I64 × U64 × I64 × I64

private abbrev Inner64St :=
  I64 × U64 × U64 × I64 × I64 × I64 × SepHeap × I64 × U64 × I64 × (OdinSlice U8) × I64 × I64 × U64 × OdinBool × OdinBool × OdinBool × OdinBool × OdinBool × I64 × U64 × I64 × I64

-- Factor out the 4 captured loop bodies (definitionally equal to the lambdas in Captured).
private def inner32Body (out : Ptr × I64) (k : I64) (st : Inner32St) :
    Result (LoopStep Inner32St (OdinBool × SepHeap)) := do
  let (block_size, block_size_u, c32, cur, emitted, first_val, h, max_bw, md32, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w) := st
  let mut c32 : U32 := c32
  let mut h : SepHeap := h
  let __asgn_78 : U32 := (md32 + (u64ToU32 ((← read_bits_u64 (mini) ((k * w)) (w)))))
  let __upd_79 : U32 := (c32 + __asgn_78)
  c32 := __upd_79
  let __asgn_80 : I64 := (i32ToI64 ((u32ToI32 (c32))))
  let __hst_81 : SepHeap := (← writeSliceI64LE h (out).1 (out).2 ((emitted + k)) (__asgn_80))
  h := __hst_81
  return LoopStep.cont (block_size, block_size_u, c32, cur, emitted, first_val, h, max_bw, md32, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w)

private def inner64Body (out : Ptr × I64) (k : I64) (st : Inner64St) :
    Result (LoopStep Inner64St (OdinBool × SepHeap)) := do
  let (block_size, block_size_u, c64, cur, emitted, first_val, h, max_bw, md64, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w) := st
  let mut c64 : U64 := c64
  let mut h : SepHeap := h
  let __asgn_89 : U64 := (md64 + (← read_bits_u64 (mini) ((k * w)) (w)))
  let __upd_90 : U64 := (c64 + __asgn_89)
  c64 := __upd_90
  let __asgn_91 : I64 := (u64ToI64 (c64))
  let __hst_92 : SepHeap := (← writeSliceI64LE h (out).1 (out).2 ((emitted + k)) (__asgn_91))
  h := __hst_92
  return LoopStep.cont (block_size, block_size_u, c64, cur, emitted, first_val, h, max_bw, md64, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w)

private def bwReadBody (stackBase : AllocId) (data : OdinSlice U8) (pos : Ptr)
    (m : I64) (st : BlockSt) : Result (LoopStep BlockSt (OdinBool × SepHeap)) := do
  let (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini) := st
  let mut h : SepHeap := h
  let bws : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  let __init_54 : U8 := (← sliceGet (data) (((← readI64LE h (pos)) + m)))
  let mut bw : U8 := __init_54
  if ((u8ToI64 (bw)) > max_bw) then do
    let __ret_55 : OdinBool := false
    let __free_56 : SepHeap := (← freeBlock h (stackBase + 0))
    h := __free_56
    return LoopStep.ret ((__ret_55, h))
  let __hst_57 : SepHeap := (← writeArrByte h (bws) 1024 (m) (bw))
  h := __hst_57
  return LoopStep.cont (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)

private def miniDecodeBody (stackBase : AllocId) (data : OdinSlice U8) (pos : Ptr)
    (want : I64) (is_i32 : OdinBool) (out : Ptr × I64)
    (m : I64) (st : BlockSt) : Result (LoopStep BlockSt (OdinBool × SepHeap)) := do
  let (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini) := st
  let mut block_size : I64 := block_size
  let mut block_size_u : U64 := block_size_u
  let mut cur : I64 := cur
  let mut emitted : I64 := emitted
  let mut first_val : I64 := first_val
  let mut h : SepHeap := h
  let mut max_bw : I64 := max_bw
  let mut min_delta : I64 := min_delta
  let mut mini_count : I64 := mini_count
  let mut mini_count_u : U64 := mini_count_u
  let mut ok1 : OdinBool := ok1
  let mut ok2 : OdinBool := ok2
  let mut ok3 : OdinBool := ok3
  let mut ok4 : OdinBool := ok4
  let mut ok_md : OdinBool := ok_md
  let mut total_u : U64 := total_u
  let mut vals_per_mini : I64 := vals_per_mini
  let bws : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  if (emitted >= want) then do
    return LoopStep.brk (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)
  let __init_65 : I64 := (u8ToI64 ((← readArrByte h (bws) 1024 (m))))
  let mut w : I64 := __init_65
  let __init_66 : I64 := (← i64Div (((vals_per_mini * w))) ((8 : I64)))
  let mut mini_bytes : I64 := __init_66
  if (((← readI64LE h (pos)) + mini_bytes) > (← sliceLen (data))) then do
    let __ret_67 : OdinBool := false
    let __free_68 : SepHeap := (← freeBlock h (stackBase + 0))
    h := __free_68
    return LoopStep.ret ((__ret_67, h))
  let __init_69 : (OdinSlice U8) := (← sliceSub (data) ((← readI64LE h (pos))) (((← readI64LE h (pos)) + mini_bytes)))
  let mut mini : (OdinSlice U8) := __init_69
  let __asgn_70 : I64 := mini_bytes
  let __hold_71 : I64 := (← readI64LE h (pos))
  let __hst_72 : SepHeap := (← writeI64LE h (pos) ((__hold_71 + __asgn_70)))
  h := __hst_72
  let __init_73 : I64 := (odinMinI64 (vals_per_mini) ((want - emitted)))
  let mut take : I64 := __init_73
  if is_i32 then do
    let __init_74 : U32 := (i64ToU32 (min_delta))
    let __init_75 : U32 := (i64ToU32 (cur))
    let mut md32 : U32 := __init_74
    let mut c32 : U32 := __init_75
    match ← rangeLoop ((0 : I64)) (take)
      (block_size, block_size_u, c32, cur, emitted, first_val, h, max_bw, md32, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w)
      (inner32Body out) with
    | .ret __lret_82 => return LoopStep.ret __lret_82
    | .done __ldone_83 => do
      let (__ldone_83_block_size, __ldone_83_block_size_u, __ldone_83_c32, __ldone_83_cur, __ldone_83_emitted, __ldone_83_first_val, __ldone_83_h, __ldone_83_max_bw, __ldone_83_md32, __ldone_83_min_delta, __ldone_83_mini, __ldone_83_mini_bytes, __ldone_83_mini_count, __ldone_83_mini_count_u, __ldone_83_ok1, __ldone_83_ok2, __ldone_83_ok3, __ldone_83_ok4, __ldone_83_ok_md, __ldone_83_take, __ldone_83_total_u, __ldone_83_vals_per_mini, __ldone_83_w) := __ldone_83
      block_size := __ldone_83_block_size
      block_size_u := __ldone_83_block_size_u
      c32 := __ldone_83_c32
      cur := __ldone_83_cur
      emitted := __ldone_83_emitted
      first_val := __ldone_83_first_val
      h := __ldone_83_h
      max_bw := __ldone_83_max_bw
      md32 := __ldone_83_md32
      min_delta := __ldone_83_min_delta
      mini := __ldone_83_mini
      mini_bytes := __ldone_83_mini_bytes
      mini_count := __ldone_83_mini_count
      mini_count_u := __ldone_83_mini_count_u
      ok1 := __ldone_83_ok1
      ok2 := __ldone_83_ok2
      ok3 := __ldone_83_ok3
      ok4 := __ldone_83_ok4
      ok_md := __ldone_83_ok_md
      take := __ldone_83_take
      total_u := __ldone_83_total_u
      vals_per_mini := __ldone_83_vals_per_mini
      w := __ldone_83_w
    let __asgn_84 : I64 := (i32ToI64 ((u32ToI32 (c32))))
    cur := __asgn_84
  else do
    let __init_85 : U64 := (i64ToU64 (min_delta))
    let __init_86 : U64 := (i64ToU64 (cur))
    let mut md64 : U64 := __init_85
    let mut c64 : U64 := __init_86
    match ← rangeLoop ((0 : I64)) (take)
      (block_size, block_size_u, c64, cur, emitted, first_val, h, max_bw, md64, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w)
      (inner64Body out) with
    | .ret __lret_93 => return LoopStep.ret __lret_93
    | .done __ldone_94 => do
      let (__ldone_94_block_size, __ldone_94_block_size_u, __ldone_94_c64, __ldone_94_cur, __ldone_94_emitted, __ldone_94_first_val, __ldone_94_h, __ldone_94_max_bw, __ldone_94_md64, __ldone_94_min_delta, __ldone_94_mini, __ldone_94_mini_bytes, __ldone_94_mini_count, __ldone_94_mini_count_u, __ldone_94_ok1, __ldone_94_ok2, __ldone_94_ok3, __ldone_94_ok4, __ldone_94_ok_md, __ldone_94_take, __ldone_94_total_u, __ldone_94_vals_per_mini, __ldone_94_w) := __ldone_94
      block_size := __ldone_94_block_size
      block_size_u := __ldone_94_block_size_u
      c64 := __ldone_94_c64
      cur := __ldone_94_cur
      emitted := __ldone_94_emitted
      first_val := __ldone_94_first_val
      h := __ldone_94_h
      max_bw := __ldone_94_max_bw
      md64 := __ldone_94_md64
      min_delta := __ldone_94_min_delta
      mini := __ldone_94_mini
      mini_bytes := __ldone_94_mini_bytes
      mini_count := __ldone_94_mini_count
      mini_count_u := __ldone_94_mini_count_u
      ok1 := __ldone_94_ok1
      ok2 := __ldone_94_ok2
      ok3 := __ldone_94_ok3
      ok4 := __ldone_94_ok4
      ok_md := __ldone_94_ok_md
      take := __ldone_94_take
      total_u := __ldone_94_total_u
      vals_per_mini := __ldone_94_vals_per_mini
      w := __ldone_94_w
    let __asgn_95 : I64 := (u64ToI64 (c64))
    cur := __asgn_95
  let __asgn_96 : I64 := take
  let __upd_97 : I64 := (emitted + __asgn_96)
  emitted := __upd_97
  return LoopStep.cont (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)

private def outerCond (want : I64) (st : OuterSt) : Result OdinBool :=
  pure (st.2.2.2.1 < want)

private def outerBody (stackBase : AllocId) (data : OdinSlice U8) (pos : Ptr)
    (want : I64) (is_i32 : OdinBool) (out : Ptr × I64)
    (st : OuterSt) : Result (LoopStep OuterSt (OdinBool × SepHeap)) := do
  let (block_size, block_size_u, cur, emitted, first_val, h, max_bw, mini_count, mini_count_u, ok1, ok2, ok3, ok4, total_u, vals_per_mini) := st
  let mut block_size : I64 := block_size
  let mut block_size_u : U64 := block_size_u
  let mut cur : I64 := cur
  let mut emitted : I64 := emitted
  let mut first_val : I64 := first_val
  let mut h : SepHeap := h
  let mut max_bw : I64 := max_bw
  let mut mini_count : I64 := mini_count
  let mut mini_count_u : U64 := mini_count_u
  let mut ok1 : OdinBool := ok1
  let mut ok2 : OdinBool := ok2
  let mut ok3 : OdinBool := ok3
  let mut ok4 : OdinBool := ok4
  let mut total_u : U64 := total_u
  let mut vals_per_mini : I64 := vals_per_mini
  let __mcall_48 := (← read_zigzag_at h (data) (pos))
  h := __mcall_48.2
  let __tup_49 := __mcall_48.1
  let mut min_delta : I64 := __tup_49.1
  let mut ok_md : OdinBool := __tup_49.2
  if (← (if (!(ok_md)) then pure true else (do pure ((((← readI64LE h (pos)) + mini_count) > (← sliceLen (data))))))) then do
    let __ret_50 : OdinBool := false
    let __free_51 : SepHeap := (← freeBlock h (stackBase + 0))
    h := __free_51
    return LoopStep.ret ((__ret_50, h))
  match ← rangeLoop ((0 : I64)) (mini_count)
    (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)
    (bwReadBody stackBase data pos) with
  | .ret __lret_58 => return LoopStep.ret __lret_58
  | .done __ldone_59 => do
    let (__ldone_59_block_size, __ldone_59_block_size_u, __ldone_59_cur, __ldone_59_emitted, __ldone_59_first_val, __ldone_59_h, __ldone_59_max_bw, __ldone_59_min_delta, __ldone_59_mini_count, __ldone_59_mini_count_u, __ldone_59_ok1, __ldone_59_ok2, __ldone_59_ok3, __ldone_59_ok4, __ldone_59_ok_md, __ldone_59_total_u, __ldone_59_vals_per_mini) := __ldone_59
    block_size := __ldone_59_block_size
    block_size_u := __ldone_59_block_size_u
    cur := __ldone_59_cur
    emitted := __ldone_59_emitted
    first_val := __ldone_59_first_val
    h := __ldone_59_h
    max_bw := __ldone_59_max_bw
    min_delta := __ldone_59_min_delta
    mini_count := __ldone_59_mini_count
    mini_count_u := __ldone_59_mini_count_u
    ok1 := __ldone_59_ok1
    ok2 := __ldone_59_ok2
    ok3 := __ldone_59_ok3
    ok4 := __ldone_59_ok4
    ok_md := __ldone_59_ok_md
    total_u := __ldone_59_total_u
    vals_per_mini := __ldone_59_vals_per_mini
  let __asgn_60 : I64 := mini_count
  let __hold_61 : I64 := (← readI64LE h (pos))
  let __hst_62 : SepHeap := (← writeI64LE h (pos) ((__hold_61 + __asgn_60)))
  h := __hst_62
  match ← rangeLoop ((0 : I64)) (mini_count)
    (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)
    (miniDecodeBody stackBase data pos want is_i32 out) with
  | .ret __lret_98 => return LoopStep.ret __lret_98
  | .done __ldone_99 => do
    let (__ldone_99_block_size, __ldone_99_block_size_u, __ldone_99_cur, __ldone_99_emitted, __ldone_99_first_val, __ldone_99_h, __ldone_99_max_bw, __ldone_99_min_delta, __ldone_99_mini_count, __ldone_99_mini_count_u, __ldone_99_ok1, __ldone_99_ok2, __ldone_99_ok3, __ldone_99_ok4, __ldone_99_ok_md, __ldone_99_total_u, __ldone_99_vals_per_mini) := __ldone_99
    block_size := __ldone_99_block_size
    block_size_u := __ldone_99_block_size_u
    cur := __ldone_99_cur
    emitted := __ldone_99_emitted
    first_val := __ldone_99_first_val
    h := __ldone_99_h
    max_bw := __ldone_99_max_bw
    min_delta := __ldone_99_min_delta
    mini_count := __ldone_99_mini_count
    mini_count_u := __ldone_99_mini_count_u
    ok1 := __ldone_99_ok1
    ok2 := __ldone_99_ok2
    ok3 := __ldone_99_ok3
    ok4 := __ldone_99_ok4
    ok_md := __ldone_99_ok_md
    total_u := __ldone_99_total_u
    vals_per_mini := __ldone_99_vals_per_mini
  return LoopStep.cont (block_size, block_size_u, cur, emitted, first_val, h, max_bw, mini_count, mini_count_u, ok1, ok2, ok3, ok4, total_u, vals_per_mini)

-- Verify definitional equality of inner32Body loop characterization
private theorem inner32Loop_eq
    (out : Ptr × I64) (block_size : I64) (block_size_u : U64) (cur0 emitted first_val max_bw min_delta : I64)
    (mini : OdinSlice U8) (mini_bytes mini_count : I64) (mini_count_u : U64)
    (ok1 ok2 ok3 ok4 ok_md : OdinBool) (take : I64) (total_u : U64) (vals_per_mini w : I64)
    (hminiSz : (mini.size : Int) ≤ i64MaxInt)
    (hw0 : 0 ≤ w.toInt) (hw32 : w.toInt ≤ 32)
    (htake0 : 0 ≤ take.toInt) (hem0 : 0 ≤ emitted.toInt)
    (hfit : emitted.toInt + take.toInt ≤ out.2.toInt)
    (hbitMax : take.toInt * w.toInt ≤ i64MaxInt)
    (hminiBits : take.toInt * w.toInt ≤ (mini.size : Int) * 8)
    (hbp8Max : take.toInt * w.toInt / 8 + 8 ≤ i64MaxInt)
    (h0 : SepHeap) :
    ∀ (rem k : Nat) (cur : I64) (c32 : U32) (h : SepHeap) (acc : Array I64),
      take.toInt.toNat - k = rem →
      k ≤ take.toInt.toNat →
      acc.size = emitted.toInt.toNat + k →
      i64ToU32 cur = c32 →
      outSliceReady h out →
      outMatchesArr h out acc →
      outTailUnchanged h h0 out acc.size →
      let res := decodeMiniAux true min_delta mini w.toInt.toNat take.toInt.toNat k cur acc
      ∃ h' c32',
        rangeLoopNat (k : Int) rem
          (block_size, block_size_u, c32, cur0, emitted, first_val, h, max_bw, i64ToU32 min_delta, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w)
          (inner32Body out) =
        .ok (.done (block_size, block_size_u, c32', cur0, emitted, first_val, h', max_bw, i64ToU32 min_delta, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w)) ∧
        i32ToI64 (u32ToI32 c32') = (if rem = 0 then i32ToI64 (u32ToI32 c32) else res.1) ∧
        (rem > 0 → i32ToI64 (u32ToI32 c32') = res.1) ∧
        outSliceReady h' out ∧
        outMatchesArr h' out res.2 ∧
        outTailUnchanged h' h0 out res.2.size ∧
        (∀ a, a ≠ out.1.alloc → h' a = h a) := by
  intro rem
  induction rem with
  | zero =>
    intro k cur c32 h acc hrem hk hsz hc32 hout hmatch htail
    have hkeq : k = take.toInt.toNat := by omega
    rw [decodeMiniAux.eq_def]
    simp only [show ¬ (k < take.toInt.toNat) by omega, ↓reduceIte]
    exact ⟨h, c32, rfl, rfl, by omega, hout, hmatch, htail, fun _ _ => rfl⟩
  | succ rem ih =>
    intro k cur c32 h acc hrem hk hsz hc32 hout hmatch htail
    have hklt : k < take.toInt.toNat := by omega
    have hkI : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
      i64_ofInt_nonneg (by omega) (by have := (int64_toInt_mem take).2; omega)
    have hkw_le : (k : Int) * w.toInt ≤ take.toInt * w.toInt := by
      have : (k : Int) ≤ take.toInt := by omega
      exact Int.mul_le_mul_of_nonneg_right this hw0
    have hkw_nonneg : 0 ≤ (k : Int) * w.toInt := Int.mul_nonneg (by omega) hw0
    have hkw_toInt : (Int64.ofInt (k : Int) * w).toInt = (k : Int) * w.toInt := by
      have h := i64_mul_toInt (a := Int64.ofInt (k : Int)) (b := w)
        (by rw [hkI]; unfold i64MinInt; omega) (by rw [hkI]; omega)
      rw [hkI] at h; exact h
    have hkw1_le : (k : Int) * w.toInt + w.toInt ≤ take.toInt * w.toInt := by
      have h1 : ((k : Int) + 1) * w.toInt ≤ take.toInt * w.toInt :=
        Int.mul_le_mul_of_nonneg_right (by omega) hw0
      have h2 : ((k : Int) + 1) * w.toInt = (k : Int) * w.toInt + w.toInt := by
        rw [Int.add_mul, Int.one_mul]
      omega
    have hrb := read_bits_u64_eq_ref (data := mini) (bit_pos := Int64.ofInt (k : Int) * w) (width := w)
      hminiSz (by rw [hkw_toInt]; exact hkw_nonneg) hw0 (by omega)
      (by rw [hkw_toInt]; omega)
      (by rw [hkw_toInt]; omega)
    have hkwNat : (Int64.ofInt (k : Int) * w).toInt.toNat = k * w.toInt.toNat := by
      rw [hkw_toInt]
      have hEq : (k : Int) * w.toInt = ((k * w.toInt.toNat : Nat) : Int) := by
        rw [Int.natCast_mul]; congr 1; omega
      rw [hEq, Int.toNat_natCast]
    rw [hkwNat] at hrb
    let rawBits := readBitsRef mini (k * w.toInt.toNat) w.toInt.toNat
    let c32_1 : U32 := c32 + (i64ToU32 min_delta + u64ToU32 rawBits)
    let cur1 : I64 := i32ToI64 (u32ToI32 c32_1)
    have hstepEq : stepDelta true cur min_delta rawBits = cur1 := by
      unfold stepDelta; simp [hc32, c32_1, cur1]
    have hemk_toInt : (emitted + Int64.ofInt (k : Int)).toInt = emitted.toInt + (k : Int) := by
      have h := i64_add_toInt (a := emitted) (b := Int64.ofInt (k : Int))
        (by rw [hkI]; unfold i64MinInt; omega)
        (by rw [hkI]; have := (int64_toInt_mem out.2).2; omega)
      rw [hkI] at h; exact h
    obtain ⟨h1, hwr1, hout1, hrd1, hfr1, hother1⟩ :=
      writeSliceI64LE_ok (idx := emitted + Int64.ofInt (k : Int)) (v := cur1) hout
        (by rw [hemk_toInt]; omega) (by rw [hemk_toInt]; omega)
    have hmatch1 : outMatchesArr h1 out (acc.push cur1) := by
      intro i hi
      simp only [Array.size_push] at hi
      have hiI : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
        i64_ofInt_nonneg (by omega) (by have := (int64_toInt_mem out.2).2; omega)
      by_cases hieq : i = acc.size
      · subst hieq
        have hidxEq : Int64.ofInt (acc.size : Int) = emitted + Int64.ofInt (k : Int) := by
          apply Int64.toInt_inj.mp; rw [hiI, hemk_toInt]; omega
        rw [hidxEq, hrd1]
        simp
      · have hilt : i < acc.size := by omega
        rw [hother1 (Int64.ofInt (i : Int)) (by rw [hiI]; omega) (by rw [hiI]; omega)
            (by rw [hiI, hemk_toInt]; omega), hmatch i hilt]
        simp [Array.getElem_push_lt hilt]
    have htail1 : outTailUnchanged h1 h0 out (acc.push cur1).size := by
      intro j hjlo hjhi
      simp only [Array.size_push] at hjlo
      have hjI : (Int64.ofInt (j : Int)).toInt = (j : Int) :=
        i64_ofInt_nonneg (by omega) (by have := (int64_toInt_mem out.2).2; omega)
      rw [hother1 (Int64.ofInt (j : Int)) (by rw [hjI]; omega) (by rw [hjI]; exact hjhi)
          (by rw [hjI, hemk_toInt]; omega)]
      exact htail j (by omega) hjhi
    have hbody : inner32Body out (Int64.ofInt (k : Int))
        (block_size, block_size_u, c32, cur0, emitted, first_val, h, max_bw, i64ToU32 min_delta, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w) =
        .ok (.cont (block_size, block_size_u, c32_1, cur0, emitted, first_val, h1, max_bw, i64ToU32 min_delta, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w)) := by
      unfold inner32Body
      simp only [hrb, LeadinTheory.result_bind_ok, hwr1, LeadinTheory.result_pure_eq,
        rawBits, c32_1, cur1]
    have hih := ih (k + 1) cur1 c32_1 h1 (acc.push cur1) (by omega) (by omega)
      (by simp [hsz]; omega) (i64ToU32_i32ToI64_u32ToI32 c32_1) hout1 hmatch1 htail1
    obtain ⟨h', c32', hloop, hcEq, hcPos, hout', hmatch', htail', hfr'⟩ := hih
    have hrefEq : decodeMiniAux true min_delta mini w.toInt.toNat take.toInt.toNat k cur acc =
        decodeMiniAux true min_delta mini w.toInt.toNat take.toInt.toNat (k + 1) cur1 (acc.push cur1) := by
      rw [decodeMiniAux.eq_def]
      simp only [hklt, ↓reduceIte]
      have hs : stepDelta true cur min_delta (readBitsRef mini (k * w.toInt.toNat) w.toInt.toNat) = cur1 := hstepEq
      rw [hs]
    refine ⟨h', c32', ?_, ?_, ?_, hout', ?_, ?_, ?_⟩
    · unfold rangeLoopNat
      simp only [hbody, LeadinTheory.result_bind_ok]
      rw [show ((k : Int) + 1) = ((k + 1 : Nat) : Int) by omega]
      exact hloop
    · simp only [Nat.succ_ne_zero, ↓reduceIte, hrefEq]
      cases rem with
      | zero =>
        rw [decodeMiniAux.eq_def]
        simp only [show ¬ (k + 1 < take.toInt.toNat) by omega, ↓reduceIte]
        exact hcEq
      | succ r => exact hcPos (by omega)
    · intro _
      rw [hrefEq]
      cases rem with
      | zero =>
        rw [decodeMiniAux.eq_def]
        simp only [show ¬ (k + 1 < take.toInt.toNat) by omega, ↓reduceIte]
        exact hcEq
      | succ r => exact hcPos (by omega)
    · rw [hrefEq]; exact hmatch'
    · rw [hrefEq]; exact htail'
    · intro a ha; rw [hfr' a ha, hfr1 a ha]

private theorem inner64Loop_eq
    (out : Ptr × I64) (block_size : I64) (block_size_u : U64) (cur0 emitted first_val max_bw min_delta : I64)
    (mini : OdinSlice U8) (mini_bytes mini_count : I64) (mini_count_u : U64)
    (ok1 ok2 ok3 ok4 ok_md : OdinBool) (take : I64) (total_u : U64) (vals_per_mini w : I64)
    (hminiSz : (mini.size : Int) ≤ i64MaxInt)
    (hw0 : 0 ≤ w.toInt) (hw64 : w.toInt ≤ 64)
    (htake0 : 0 ≤ take.toInt) (hem0 : 0 ≤ emitted.toInt)
    (hfit : emitted.toInt + take.toInt ≤ out.2.toInt)
    (hbitMax : take.toInt * w.toInt ≤ i64MaxInt)
    (hminiBits : take.toInt * w.toInt ≤ (mini.size : Int) * 8)
    (hbp8Max : take.toInt * w.toInt / 8 + 8 ≤ i64MaxInt)
    (h0 : SepHeap) :
    ∀ (rem k : Nat) (cur : I64) (c64 : U64) (h : SepHeap) (acc : Array I64),
      take.toInt.toNat - k = rem →
      k ≤ take.toInt.toNat →
      acc.size = emitted.toInt.toNat + k →
      i64ToU64 cur = c64 →
      outSliceReady h out →
      outMatchesArr h out acc →
      outTailUnchanged h h0 out acc.size →
      let res := decodeMiniAux false min_delta mini w.toInt.toNat take.toInt.toNat k cur acc
      ∃ h' c64',
        rangeLoopNat (k : Int) rem
          (block_size, block_size_u, c64, cur0, emitted, first_val, h, max_bw, i64ToU64 min_delta, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w)
          (inner64Body out) =
        .ok (.done (block_size, block_size_u, c64', cur0, emitted, first_val, h', max_bw, i64ToU64 min_delta, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w)) ∧
        u64ToI64 c64' = res.1 ∧
        outSliceReady h' out ∧
        outMatchesArr h' out res.2 ∧
        outTailUnchanged h' h0 out res.2.size ∧
        (∀ a, a ≠ out.1.alloc → h' a = h a) := by
  intro rem
  induction rem with
  | zero =>
    intro k cur c64 h acc hrem hk hsz hc64 hout hmatch htail
    rw [decodeMiniAux.eq_def]
    simp only [show ¬ (k < take.toInt.toNat) by omega, ↓reduceIte]
    exact ⟨h, c64, rfl, by rw [← hc64, u64ToI64_i64ToU64], hout, hmatch, htail, fun _ _ => rfl⟩
  | succ rem ih =>
    intro k cur c64 h acc hrem hk hsz hc64 hout hmatch htail
    have hklt : k < take.toInt.toNat := by omega
    have hkI : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
      i64_ofInt_nonneg (by omega) (by have := (int64_toInt_mem take).2; omega)
    have hkw_le : (k : Int) * w.toInt ≤ take.toInt * w.toInt :=
      Int.mul_le_mul_of_nonneg_right (by omega) hw0
    have hkw_nonneg : 0 ≤ (k : Int) * w.toInt := Int.mul_nonneg (by omega) hw0
    have hkw_toInt : (Int64.ofInt (k : Int) * w).toInt = (k : Int) * w.toInt := by
      have h := i64_mul_toInt (a := Int64.ofInt (k : Int)) (b := w)
        (by rw [hkI]; unfold i64MinInt; omega) (by rw [hkI]; omega)
      rw [hkI] at h; exact h
    have hkw1_le : (k : Int) * w.toInt + w.toInt ≤ take.toInt * w.toInt := by
      have h1 : ((k : Int) + 1) * w.toInt ≤ take.toInt * w.toInt :=
        Int.mul_le_mul_of_nonneg_right (by omega) hw0
      have h2 : ((k : Int) + 1) * w.toInt = (k : Int) * w.toInt + w.toInt := by
        rw [Int.add_mul, Int.one_mul]
      omega
    have hrb := read_bits_u64_eq_ref (data := mini) (bit_pos := Int64.ofInt (k : Int) * w) (width := w)
      hminiSz (by rw [hkw_toInt]; exact hkw_nonneg) hw0 hw64
      (by rw [hkw_toInt]; omega)
      (by rw [hkw_toInt]; omega)
    have hkwNat : (Int64.ofInt (k : Int) * w).toInt.toNat = k * w.toInt.toNat := by
      rw [hkw_toInt]
      have hEq : (k : Int) * w.toInt = ((k * w.toInt.toNat : Nat) : Int) := by
        rw [Int.natCast_mul]; congr 1; omega
      rw [hEq, Int.toNat_natCast]
    rw [hkwNat] at hrb
    let rawBits := readBitsRef mini (k * w.toInt.toNat) w.toInt.toNat
    let c64_1 : U64 := c64 + (i64ToU64 min_delta + rawBits)
    let cur1 : I64 := u64ToI64 c64_1
    have hstepEq : stepDelta false cur min_delta rawBits = cur1 := by
      unfold stepDelta; simp [hc64, c64_1, cur1]
    have hemk_toInt : (emitted + Int64.ofInt (k : Int)).toInt = emitted.toInt + (k : Int) := by
      have h := i64_add_toInt (a := emitted) (b := Int64.ofInt (k : Int))
        (by rw [hkI]; unfold i64MinInt; omega)
        (by rw [hkI]; have := (int64_toInt_mem out.2).2; omega)
      rw [hkI] at h; exact h
    obtain ⟨h1, hwr1, hout1, hrd1, hfr1, hother1⟩ :=
      writeSliceI64LE_ok (idx := emitted + Int64.ofInt (k : Int)) (v := cur1) hout
        (by rw [hemk_toInt]; omega) (by rw [hemk_toInt]; omega)
    have hmatch1 : outMatchesArr h1 out (acc.push cur1) := by
      intro i hi
      simp only [Array.size_push] at hi
      have hiI : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
        i64_ofInt_nonneg (by omega) (by have := (int64_toInt_mem out.2).2; omega)
      by_cases hieq : i = acc.size
      · subst hieq
        have hidxEq : Int64.ofInt (acc.size : Int) = emitted + Int64.ofInt (k : Int) := by
          apply Int64.toInt_inj.mp; rw [hiI, hemk_toInt]; omega
        rw [hidxEq, hrd1]; simp
      · have hilt : i < acc.size := by omega
        rw [hother1 (Int64.ofInt (i : Int)) (by rw [hiI]; omega) (by rw [hiI]; omega)
            (by rw [hiI, hemk_toInt]; omega), hmatch i hilt]
        simp [Array.getElem_push_lt hilt]
    have htail1 : outTailUnchanged h1 h0 out (acc.push cur1).size := by
      intro j hjlo hjhi
      simp only [Array.size_push] at hjlo
      have hjI : (Int64.ofInt (j : Int)).toInt = (j : Int) :=
        i64_ofInt_nonneg (by omega) (by have := (int64_toInt_mem out.2).2; omega)
      rw [hother1 (Int64.ofInt (j : Int)) (by rw [hjI]; omega) (by rw [hjI]; exact hjhi)
          (by rw [hjI, hemk_toInt]; omega)]
      exact htail j (by omega) hjhi
    have hbody : inner64Body out (Int64.ofInt (k : Int))
        (block_size, block_size_u, c64, cur0, emitted, first_val, h, max_bw, i64ToU64 min_delta, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w) =
        .ok (.cont (block_size, block_size_u, c64_1, cur0, emitted, first_val, h1, max_bw, i64ToU64 min_delta, min_delta, mini, mini_bytes, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, take, total_u, vals_per_mini, w)) := by
      unfold inner64Body
      simp only [hrb, LeadinTheory.result_bind_ok, hwr1, LeadinTheory.result_pure_eq,
        rawBits, c64_1, cur1]
    have hih := ih (k + 1) cur1 c64_1 h1 (acc.push cur1) (by omega) (by omega)
      (by simp [hsz]; omega) (i64ToU64_u64ToI64 c64_1) hout1 hmatch1 htail1
    obtain ⟨h', c64', hloop, hcEq, hout', hmatch', htail', hfr'⟩ := hih
    have hrefEq : decodeMiniAux false min_delta mini w.toInt.toNat take.toInt.toNat k cur acc =
        decodeMiniAux false min_delta mini w.toInt.toNat take.toInt.toNat (k + 1) cur1 (acc.push cur1) := by
      rw [decodeMiniAux.eq_def]
      simp only [hklt, ↓reduceIte]
      have hs : stepDelta false cur min_delta (readBitsRef mini (k * w.toInt.toNat) w.toInt.toNat) = cur1 := hstepEq
      rw [hs]
    refine ⟨h', c64', ?_, ?_, hout', ?_, ?_, ?_⟩
    · unfold rangeLoopNat
      simp only [hbody, LeadinTheory.result_bind_ok]
      rw [show ((k : Int) + 1) = ((k + 1 : Nat) : Int) by omega]
      exact hloop
    · rw [hrefEq]; exact hcEq
    · rw [hrefEq]; exact hmatch'
    · rw [hrefEq]; exact htail'
    · intro a ha; rw [hfr' a ha, hfr1 a ha]

-- ============================================================
-- Bitwidth-reading loop (`for m in 0 ..< mini_count`)
-- ============================================================

private theorem bwReadLoop_eq
    (stackBase : AllocId) (data : OdinSlice U8) (pos : Ptr)
    (block_size : I64) (block_size_u : U64) (cur emitted first_val max_bw min_delta mini_count : I64)
    (mini_count_u : U64) (ok1 ok2 ok3 ok4 ok_md : OdinBool) (total_u : U64) (vals_per_mini : I64)
    (posVal : I64)
    (hsize : (data.size : Int) ≤ i64MaxInt)
    (hpos0 : 0 ≤ posVal.toInt)
    (_hmc0 : 0 < mini_count.toInt) (_hmc1024 : mini_count.toInt ≤ 1024)
    (hposMc : posVal.toInt + mini_count.toInt ≤ (data.size : Int))
    (hmaxBw0 : 0 ≤ max_bw.toInt) (hmaxBw64 : max_bw.toInt ≤ 64)
    (hnePosStack : pos.alloc ≠ stackBase) :
    ∀ (rem m : Nat) (h : SepHeap) (bwsArr : Array U8),
      mini_count.toInt.toNat - m = rem →
      m ≤ mini_count.toInt.toNat →
      bwsArr.size = m →
      (∀ i (hi : i < bwsArr.size), (bwsArr[i]'hi).toNat ≤ max_bw.toInt.toNat) →
      readI64LE h pos = .ok posVal →
      bwsMatchesArr h stackBase bwsArr →
      match readBitWidthsAux data posVal.toInt.toNat mini_count.toInt.toNat max_bw.toInt.toNat m bwsArr with
      | none =>
        ∃ h', rangeLoopNat (m : Int) rem
          (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)
          (bwReadBody stackBase data pos) = .ok (.ret (false, h')) ∧
          h' stackBase = none ∧
          (∀ k, k ≠ stackBase → h' k = h k)
      | some bwsFull =>
        ∃ h', rangeLoopNat (m : Int) rem
          (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)
          (bwReadBody stackBase data pos) =
          .ok (.done (block_size, block_size_u, cur, emitted, first_val, h', max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)) ∧
          bwsMatchesArr h' stackBase bwsFull ∧
          bwsFull.size = mini_count.toInt.toNat ∧
          (∀ i (hi : i < bwsFull.size), (bwsFull[i]'hi).toNat ≤ max_bw.toInt.toNat) ∧
          readI64LE h' pos = .ok posVal ∧
          (∀ k, k ≠ stackBase → h' k = h k) := by
  intro rem
  induction rem with
  | zero =>
    intro m h bwsArr hrem hm hsz hall hpos hbws
    rw [readBitWidthsAux.eq_def]
    simp only [show ¬ (m < mini_count.toInt.toNat) by omega, ↓reduceIte]
    exact ⟨h, rfl, hbws, by omega, hall, hpos, fun _ _ => rfl⟩
  | succ rem ih =>
    intro m h bwsArr hrem hm hsz hall hpos hbws
    have hmlt : m < mini_count.toInt.toNat := by omega
    have hm1024 : m < 1024 := by omega
    have hmI : (Int64.ofInt (m : Int)).toInt = (m : Int) :=
      i64_ofInt_nonneg (by omega) (by unfold i64MaxInt; omega)
    have hpmI : (posVal + Int64.ofInt (m : Int)).toInt = posVal.toInt + (m : Int) := by
      have h1 := i64_add_toInt (a := posVal) (b := Int64.ofInt (m : Int))
        (by rw [hmI]; unfold i64MinInt; omega) (by rw [hmI]; omega)
      rw [hmI] at h1; exact h1
    have hpmLt : posVal.toInt.toNat + m < data.size := by omega
    have hpmNat : (posVal + Int64.ofInt (m : Int)).toInt.toNat = posVal.toInt.toNat + m := by
      rw [hpmI]; omega
    have hget : sliceGet data (posVal + Int64.ofInt (m : Int)) = .ok (data[posVal.toInt.toNat + m]'hpmLt) := by
      rw [sliceGet_ok data (posVal + Int64.ofInt (m : Int)) (by rw [hpmI]; omega) (by rw [hpmNat]; exact hpmLt)]
      congr 1; exact array_getElem_eq_of_index_eq hpmNat _ hpmLt
    let bw : U8 := data[posVal.toInt.toNat + m]'hpmLt
    have hgtIff : (u8ToI64 bw > max_bw) ↔ (bw.toNat > max_bw.toInt.toNat) := by
      rw [gt_iff_lt, Int64.lt_iff_toInt_lt, u8ToI64_toInt]; omega
    obtain ⟨⟨blk, hblk, hblksz⟩, hbwsGet⟩ := hbws
    rw [readBitWidthsAux.eq_def]
    simp only [hmlt, hpmLt, ↓reduceIte, ↓reduceDIte]
    by_cases hbwGt : bw.toNat > max_bw.toInt.toNat
    · have hgt : u8ToI64 bw > max_bw := hgtIff.mpr hbwGt
      have hfree := freeBlock_ok_of_some (h := h) (id := stackBase + 0) (blk := blk) (by simpa using hblk)
      have hbody : bwReadBody stackBase data pos (Int64.ofInt (m : Int))
          (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini) =
          .ok (.ret (false, fun k => if k = stackBase + 0 then none else h k)) := by
        unfold bwReadBody
        simp only [hpos, hget, hgt, ↓reduceIte, hfree, LeadinTheory.result_bind_ok,
          LeadinTheory.result_pure_eq, bw]
      simp only [show (data[posVal.toInt.toNat + m]'hpmLt).toNat > max_bw.toInt.toNat from hbwGt, ↓reduceIte]
      refine ⟨fun k => if k = stackBase + 0 then none else h k, ?_, by simp, fun k hk => by simp [hk]⟩
      unfold rangeLoopNat
      simp only [hbody, LeadinTheory.result_bind_ok]
    · have hnotgt : ¬ (u8ToI64 bw > max_bw) := fun hh => hbwGt (hgtIff.mp hh)
      obtain ⟨h1, hwa1, hblk1, hrd1, hfr1, hother1⟩ :=
        writeArrByte_bws_ok hblk hblksz hm1024 (bw := bw)
      have hbody : bwReadBody stackBase data pos (Int64.ofInt (m : Int))
          (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini) =
          .ok (.cont (block_size, block_size_u, cur, emitted, first_val, h1, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)) := by
        unfold bwReadBody
        simp only [hpos, hget, hnotgt, ↓reduceIte, LeadinTheory.result_bind_ok,
          LeadinTheory.result_pure_eq, bw, Nat.add_zero, hwa1]
      have hpos1 : readI64LE h1 pos = .ok posVal := by
        rw [readI64LE_congr (hfr1 pos.alloc hnePosStack)]; exact hpos
      have hbws1 : bwsMatchesArr h1 stackBase (bwsArr.push bw) := by
        refine ⟨hblk1, ?_⟩
        intro i hi
        simp only [Array.size_push] at hi
        by_cases hieq : i = bwsArr.size
        · subst hieq
          simp only [Array.getElem_push_eq]
          rw [hsz]; exact hrd1
        · have hilt : i < bwsArr.size := by omega
          rw [hother1 i (by omega) (by omega), hbwsGet i hilt]
          simp [Array.getElem_push_lt hilt]
      have hall1 : ∀ i (hi : i < (bwsArr.push bw).size), ((bwsArr.push bw)[i]'hi).toNat ≤ max_bw.toInt.toNat := by
        intro i hi
        simp only [Array.size_push] at hi
        by_cases hieq : i = bwsArr.size
        · subst hieq; simp only [Array.getElem_push_eq]; omega
        · have hilt : i < bwsArr.size := by omega
          simp only [Array.getElem_push_lt hilt]; exact hall i hilt
      simp only [show ¬ ((data[posVal.toInt.toNat + m]'hpmLt).toNat > max_bw.toInt.toNat) from hbwGt, ↓reduceIte]
      have hih := ih (m + 1) h1 (bwsArr.push bw) (by omega) (by omega) (by simp [hsz]) hall1 hpos1 hbws1
      cases hrec : readBitWidthsAux data posVal.toInt.toNat mini_count.toInt.toNat max_bw.toInt.toNat (m + 1) (bwsArr.push bw) with
      | none =>
        rw [hrec] at hih
        obtain ⟨h', hloop, hnone, hfr'⟩ := hih
        refine ⟨h', ?_, hnone, fun k hk => by rw [hfr' k hk, hfr1 k hk]⟩
        unfold rangeLoopNat
        simp only [hbody, LeadinTheory.result_bind_ok]
        rw [show ((m : Int) + 1) = ((m + 1 : Nat) : Int) by omega]
        exact hloop
      | some bwsFull =>
        rw [hrec] at hih
        obtain ⟨h', hloop, hbws', hsz', hall', hpos', hfr'⟩ := hih
        refine ⟨h', ?_, hbws', hsz', hall', hpos', fun k hk => by rw [hfr' k hk, hfr1 k hk]⟩
        unfold rangeLoopNat
        simp only [hbody, LeadinTheory.result_bind_ok]
        rw [show ((m : Int) + 1) = ((m + 1 : Nat) : Int) by omega]
        exact hloop

-- ============================================================
-- Miniblock-decoding loop (`for m in 0 ..< mini_count`)
-- ============================================================

private theorem miniDecodeLoop_eq
    (stackBase : AllocId) (data : OdinSlice U8) (pos : Ptr)
    (want : I64) (is_i32 : OdinBool) (out : Ptr × I64)
    (block_size : I64) (block_size_u : U64) (first_val max_bw min_delta mini_count : I64)
    (mini_count_u : U64) (ok1 ok2 ok3 ok4 ok_md : OdinBool) (total_u : U64) (vals_per_mini : I64)
    (bwsFull : Array U8) (h0 : SepHeap)
    (hsize : (data.size : Int) ≤ i64MaxInt)
    (hwant0 : 0 < want.toInt) (hwantOut : want.toInt ≤ out.2.toInt)
    (_hmc0 : 0 < mini_count.toInt) (_hmc1024 : mini_count.toInt ≤ 1024)
    (hvpm0 : 0 < vals_per_mini.toInt) (hvpm8 : vals_per_mini.toInt % 8 = 0)
    (hbwsSz : bwsFull.size = mini_count.toInt.toNat)
    (hbwsBound : ∀ i (hi : i < bwsFull.size), (bwsFull[i]'hi).toNat ≤ (if is_i32 then 32 else 64))
    (hvpmMax : vals_per_mini.toInt * (if is_i32 then (32 : Int) else 64) ≤ i64MaxInt)
    (hdataMax : (data.size : Int) + (vals_per_mini.toInt * (if is_i32 then (32 : Int) else 64)) / 8 + 1024 ≤ i64MaxInt)
    (hnePosOut : pos.alloc ≠ out.1.alloc)
    (hnePosStack : pos.alloc ≠ stackBase)
    (hneOutStack : out.1.alloc ≠ stackBase) :
    ∀ (rem m : Nat) (posVal : I64) (cur emitted : I64) (h : SepHeap) (acc : Array I64),
      mini_count.toInt.toNat - m = rem →
      m ≤ mini_count.toInt.toNat →
      0 ≤ posVal.toInt →
      posVal.toInt ≤ (data.size : Int) →
      1 ≤ emitted.toInt →
      emitted.toInt ≤ want.toInt →
      acc.size = emitted.toInt.toNat →
      cur = normalizeVal is_i32 cur →
      readI64LE h pos = .ok posVal →
      outSliceReady h out →
      outMatchesArr h out acc →
      outTailUnchanged h h0 out acc.size →
      bwsMatchesArr h stackBase bwsFull →
      match decodeBlockMinis data is_i32 want.toInt.toNat vals_per_mini.toInt.toNat mini_count.toInt.toNat min_delta bwsFull m posVal.toInt.toNat cur acc with
      | none =>
        ∃ h', rangeLoopNat (m : Int) rem
          (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)
          (miniDecodeBody stackBase data pos want is_i32 out) = .ok (.ret (false, h')) ∧
          h' stackBase = none ∧
          (∀ k, k ≠ pos.alloc → k ≠ out.1.alloc → k ≠ stackBase → h' k = h k)
      | some (posEnd, curEnd, accEnd) =>
        ∃ h', rangeLoopNat (m : Int) rem
          (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)
          (miniDecodeBody stackBase data pos want is_i32 out) =
          .ok (.done (block_size, block_size_u, curEnd, Int64.ofInt (accEnd.size : Int), first_val, h', max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)) ∧
          readI64LE h' pos = .ok (Int64.ofInt (posEnd : Int)) ∧
          posEnd ≤ data.size ∧
          outSliceReady h' out ∧
          outMatchesArr h' out accEnd ∧
          outTailUnchanged h' h0 out accEnd.size ∧
          bwsMatchesArr h' stackBase bwsFull ∧
          acc.size ≤ accEnd.size ∧
          accEnd.size ≤ want.toInt.toNat ∧
          (rem > 0 → acc.size < want.toInt.toNat → acc.size < accEnd.size) ∧
          curEnd = normalizeVal is_i32 curEnd ∧
          (∀ k, k ≠ pos.alloc → k ≠ out.1.alloc → h' k = h k) := by
  intro rem
  induction rem with
  | zero =>
    intro m posVal cur emitted h acc hrem hm hp0 hpLe hem1 hemW hsz hnorm hpos hout hmatch htail hbws
    rw [decodeBlockMinis.eq_def]
    simp only [show ¬ (m < mini_count.toInt.toNat) by omega, ↓reduceIte]
    have hposEq : Int64.ofInt (posVal.toInt.toNat : Int) = posVal := by
      apply Int64.toInt_inj.mp; rw [i64_ofInt_nonneg (by omega) (by omega)]; omega
    have hemEq : Int64.ofInt (acc.size : Int) = emitted := by
      apply Int64.toInt_inj.mp
      rw [i64_ofInt_nonneg (by omega) (by have := (int64_toInt_mem want).2; omega)]; omega
    refine ⟨h, ?_, by rw [hposEq]; exact hpos, by omega, hout, hmatch, htail, hbws,
      Nat.le_refl _, by omega, by omega, hnorm, fun _ _ _ => rfl⟩
    rw [hemEq]; rfl
  | succ rem ih =>
    intro m posVal cur emitted h acc hrem hm hp0 hpLe hem1 hemW hsz hnorm hpos hout hmatch htail hbws
    have hmlt : m < mini_count.toInt.toNat := by omega
    rw [decodeBlockMinis.eq_def]
    simp only [hmlt, ↓reduceIte]
    by_cases hdone : acc.size ≥ want.toInt.toNat
    · have hge : emitted ≥ want := by
        rw [ge_iff_le, Int64.le_iff_toInt_le]; omega
      have hbody : miniDecodeBody stackBase data pos want is_i32 out (Int64.ofInt (m : Int))
          (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini) =
          .ok (.brk (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)) := by
        unfold miniDecodeBody; simp [hge]
      have hposEq : Int64.ofInt (posVal.toInt.toNat : Int) = posVal := by
        apply Int64.toInt_inj.mp; rw [i64_ofInt_nonneg (by omega) (by omega)]; omega
      have hemEq : Int64.ofInt (acc.size : Int) = emitted := by
        apply Int64.toInt_inj.mp
        rw [i64_ofInt_nonneg (by omega) (by have := (int64_toInt_mem want).2; omega)]; omega
      simp only [hdone, ↓reduceIte]
      refine ⟨h, ?_, by rw [hposEq]; exact hpos, by omega, hout, hmatch, htail, hbws,
        Nat.le_refl _, by omega, by omega, hnorm, fun _ _ _ => rfl⟩
      unfold rangeLoopNat
      simp only [hbody, LeadinTheory.result_bind_ok, hemEq]
    · have hnotge : ¬ (emitted ≥ want) := by
        rw [ge_iff_le, Int64.le_iff_toInt_le]; omega
      have hmBw : m < bwsFull.size := by omega
      let bwU8 : U8 := bwsFull[m]'hmBw
      let wNat : Nat := bwU8.toNat
      let wI64 : I64 := u8ToI64 bwU8
      have hwToInt : wI64.toInt = (wNat : Int) := u8ToI64_toInt bwU8
      have hwMax : wNat ≤ (if is_i32 then 32 else 64) := hbwsBound m hmBw
      have hreadBw : readArrByte h { alloc := stackBase + 0, offset := (0 : I64) } 1024 (Int64.ofInt (m : Int)) = .ok bwU8 := by
        simpa using hbws.2 m hmBw
      have hvpmW_le : vals_per_mini.toInt * wI64.toInt ≤
          vals_per_mini.toInt * (if is_i32 then (32 : Int) else 64) := by
        have hwLe : wI64.toInt ≤ (if is_i32 then (32 : Int) else 64) := by
          rw [hwToInt]; cases is_i32 <;> simp at hwMax ⊢ <;> omega
        exact Int.mul_le_mul_of_nonneg_left hwLe (by omega)
      have hvpmW_nn : 0 ≤ vals_per_mini.toInt * wI64.toInt := Int.mul_nonneg (by omega) (by rw [hwToInt]; omega)
      have hvpmW_toInt : (vals_per_mini * wI64).toInt = vals_per_mini.toInt * wI64.toInt :=
        i64_mul_toInt (by unfold i64MinInt; omega) (by omega)
      have hdiv8 : i64Div (vals_per_mini * wI64) (8 : I64) =
          .ok (Int64.ofInt (Int.tdiv (vals_per_mini.toInt * wI64.toInt) 8)) := by
        rw [i64_div_ok (by decide : (8 : I64).toInt > 0), hvpmW_toInt]; rfl
      let miniBytesNat : Nat := (vals_per_mini.toInt.toNat * wNat) / 8
      have hmbEq : Int.tdiv (vals_per_mini.toInt * wI64.toInt) 8 = (miniBytesNat : Int) := by
        rw [Int.tdiv_eq_ediv_of_nonneg hvpmW_nn, hwToInt]
        have hmul : vals_per_mini.toInt * (wNat : Int) = ((vals_per_mini.toInt.toNat * wNat : Nat) : Int) := by
          rw [Int.natCast_mul]; congr 1; omega
        rw [hmul]; exact Int.natCast_ediv _ 8 |>.symm
      let miniBytesI64 : I64 := Int64.ofInt (miniBytesNat : Int)
      have hmb_le : (miniBytesNat : Int) ≤ (vals_per_mini.toInt * (if is_i32 then (32 : Int) else 64)) / 8 := by
        rw [← hmbEq, Int.tdiv_eq_ediv_of_nonneg hvpmW_nn]
        exact Int.ediv_le_ediv (by omega) hvpmW_le
      have hmb_toInt : miniBytesI64.toInt = (miniBytesNat : Int) :=
        i64_ofInt_nonneg (by omega) (by omega)
      have hdiv8' : i64Div (vals_per_mini * wI64) (8 : I64) = .ok miniBytesI64 := by
        rw [hdiv8, hmbEq]
      have hposAdd_toInt : (posVal + miniBytesI64).toInt = posVal.toInt + (miniBytesNat : Int) := by
        have h1 := i64_add_toInt (a := posVal) (b := miniBytesI64)
          (by rw [hmb_toInt]; unfold i64MinInt; omega) (by rw [hmb_toInt]; omega)
        rw [hmb_toInt] at h1; exact h1
      have hlen := sliceLen_ok data hsize
      have hlenI : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
        i64_ofInt_nonneg (by omega) hsize
      have htruncIff : (posVal + miniBytesI64 > Int64.ofInt (data.size : Int)) ↔
          (posVal.toInt.toNat + miniBytesNat > data.size) := by
        rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hposAdd_toInt, hlenI]; omega
      simp only [hdone, hmBw, ↓reduceIte, ↓reduceDIte]
      by_cases htrunc : posVal.toInt.toNat + miniBytesNat > data.size
      · have hgt : posVal + miniBytesI64 > Int64.ofInt (data.size : Int) := htruncIff.mpr htrunc
        obtain ⟨blk, hblk, _⟩ := hbws.1
        have hfree := freeBlock_ok_of_some (h := h) (id := stackBase + 0) (blk := blk) (by simpa using hblk)
        have hbody : miniDecodeBody stackBase data pos want is_i32 out (Int64.ofInt (m : Int))
            (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini) =
            .ok (.ret (false, fun k => if k = stackBase + 0 then none else h k)) := by
          unfold miniDecodeBody
          simp only [hnotge, ↓reduceIte, hreadBw, hdiv8', hpos, hlen, hgt, hfree,
            LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, wI64, miniBytesI64]
        simp only [show posVal.toInt.toNat + (vals_per_mini.toInt.toNat * (bwsFull[m]'hmBw).toNat) / 8 > data.size from htrunc, ↓reduceIte]
        refine ⟨fun k => if k = stackBase + 0 then none else h k, ?_, by simp,
          fun k _ _ hks => by simp [hks]⟩
        unfold rangeLoopNat
        simp only [hbody, LeadinTheory.result_bind_ok]
      · have hnotgt : ¬ (posVal + miniBytesI64 > Int64.ofInt (data.size : Int)) := fun hh => htrunc (htruncIff.mp hh)
        let posNextNat : Nat := posVal.toInt.toNat + miniBytesNat
        have hsub : sliceSub data posVal (posVal + miniBytesI64) =
            .ok (data.extract posVal.toInt.toNat posNextNat) := by
          rw [sliceSub_ok data posVal (posVal + miniBytesI64) hp0 (by rw [hposAdd_toInt]; omega)
              (by rw [hposAdd_toInt]; omega)]
          have e1 : (posVal + miniBytesI64).toInt.toNat = posNextNat := by rw [hposAdd_toInt]; omega
          rw [e1]
        let mini : OdinSlice U8 := data.extract posVal.toInt.toNat posNextNat
        have hminiSz : mini.size = miniBytesNat := by
          simp only [mini, Array.size_extract, posNextNat]; omega
        obtain ⟨h1, hwrPos, hpos1, hfrPos⟩ :=
          writeI64LE_ok_of_read (v := posVal + miniBytesI64) hpos
        have hpos1Eq : posVal + miniBytesI64 = Int64.ofInt (posNextNat : Int) := by
          apply Int64.toInt_inj.mp
          rw [hposAdd_toInt, i64_ofInt_nonneg (by omega) (by omega)]; omega
        rw [hpos1Eq] at hpos1
        have hout1 : outSliceReady h1 out := by
          obtain ⟨a, b, c, blk, hblk, hszb⟩ := hout
          exact ⟨a, b, c, blk, by rw [hfrPos out.1.alloc hnePosOut.symm]; exact hblk, hszb⟩
        have hmatch1 : outMatchesArr h1 out acc := by
          intro i hi; rw [readSliceI64LE_congr (hfrPos out.1.alloc hnePosOut.symm)]; exact hmatch i hi
        have htail1 : outTailUnchanged h1 h0 out acc.size := by
          intro j hjlo hjhi; rw [readSliceI64LE_congr (hfrPos out.1.alloc hnePosOut.symm)]; exact htail j hjlo hjhi
        have hbws1 : bwsMatchesArr h1 stackBase bwsFull := by
          refine ⟨?_, ?_⟩
          · obtain ⟨blk, hblk, hszb⟩ := hbws.1
            exact ⟨blk, by rw [hfrPos stackBase hnePosStack.symm]; exact hblk, hszb⟩
          · intro i hi
            rw [readArrByte_congr (hfrPos stackBase hnePosStack.symm)]
            exact hbws.2 i hi
        have hsubWE_toInt : (want - emitted).toInt = want.toInt - emitted.toInt :=
          i64_sub_toInt (by unfold i64MinInt; omega) (by have := (int64_toInt_mem want).2; omega)
        let takeI64 : I64 := odinMinI64 vals_per_mini (want - emitted)
        let takeNat : Nat := min vals_per_mini.toInt.toNat (want.toInt.toNat - acc.size)
        have htake_toInt : takeI64.toInt = (takeNat : Int) := by
          unfold takeI64 odinMinI64
          by_cases hle : vals_per_mini ≤ want - emitted
          · simp only [hle, ↓reduceIte]
            rw [Int64.le_iff_toInt_le, hsubWE_toInt] at hle
            omega
          · simp only [hle, ↓reduceIte, hsubWE_toInt]
            rw [Int64.le_iff_toInt_le, hsubWE_toInt] at hle
            omega
        have htakePos : 0 < takeNat := by omega
        have htakeLeVpm : takeI64.toInt ≤ vals_per_mini.toInt := by rw [htake_toInt]; omega
        have htakeW_le : takeI64.toInt * wI64.toInt ≤ vals_per_mini.toInt * wI64.toInt :=
          Int.mul_le_mul_of_nonneg_right htakeLeVpm (by rw [hwToInt]; omega)
        have h8mb : vals_per_mini.toInt * wI64.toInt = (miniBytesNat : Int) * 8 := by
          have hdiv : vals_per_mini.toInt = (vals_per_mini.toInt / 8) * 8 := by omega
          have hmb2 : (miniBytesNat : Int) = (vals_per_mini.toInt * wI64.toInt) / 8 := by
            rw [← hmbEq, Int.tdiv_eq_ediv_of_nonneg hvpmW_nn]
          rw [hmb2]
          have hmod0 : (vals_per_mini.toInt * wI64.toInt) % 8 = 0 := by
            rw [hdiv, Int.mul_assoc, Int.mul_comm 8 wI64.toInt, ← Int.mul_assoc]
            exact Int.mul_emod_left _ 8
          omega
        have htakeNatEq : takeI64.toInt.toNat = takeNat := by rw [htake_toInt]; exact Int.toNat_natCast takeNat
        have hwNatEq : wI64.toInt.toNat = wNat := by rw [hwToInt]; exact Int.toNat_natCast wNat
        -- Run either inner32Loop_eq or inner64Loop_eq
        have hinner :
            let res := decodeMiniAux is_i32 min_delta mini wNat takeNat 0 cur acc
            ∃ h2,
              miniDecodeBody stackBase data pos want is_i32 out (Int64.ofInt (m : Int))
                (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini) =
              .ok (.cont (block_size, block_size_u, res.1, emitted + takeI64, first_val, h2, max_bw, min_delta, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)) ∧
              readI64LE h2 pos = .ok (Int64.ofInt (posNextNat : Int)) ∧
              outSliceReady h2 out ∧
              outMatchesArr h2 out res.2 ∧
              outTailUnchanged h2 h0 out res.2.size ∧
              bwsMatchesArr h2 stackBase bwsFull ∧
              res.1 = normalizeVal is_i32 res.1 ∧
              (∀ k, k ≠ pos.alloc → k ≠ out.1.alloc → h2 k = h k) := by
          cases his : is_i32 with
          | true =>
            have hw32 : wI64.toInt ≤ 32 := by rw [hwToInt]; simp only [his, ↓reduceIte] at hwMax; omega
            have hvpmW_le' : vals_per_mini.toInt * wI64.toInt ≤ vals_per_mini.toInt * 32 := by
              rw [his] at hvpmW_le; exact hvpmW_le
            have hvpmMax' : vals_per_mini.toInt * 32 ≤ i64MaxInt := by rw [his] at hvpmMax; exact hvpmMax
            have hdataMax' : (data.size : Int) + (vals_per_mini.toInt * 32) / 8 + 1024 ≤ i64MaxInt := by
              rw [his] at hdataMax; exact hdataMax
            have hbitMax : takeI64.toInt * wI64.toInt ≤ i64MaxInt := by omega
            have hbp8Max : takeI64.toInt * wI64.toInt / 8 + 8 ≤ i64MaxInt := by omega
            obtain ⟨h2, c32', hloop, _, hcPos, hout2, hmatch2, htail2, hfr2⟩ :=
              inner32Loop_eq out block_size block_size_u cur emitted first_val max_bw min_delta
                mini miniBytesI64 mini_count mini_count_u ok1 ok2 ok3 ok4 ok_md takeI64 total_u vals_per_mini wI64
                (by rw [hminiSz]; omega) (by rw [hwToInt]; omega) hw32 (by rw [htake_toInt]; omega)
                (by omega) (by rw [htake_toInt]; omega) hbitMax (by rw [hminiSz]; omega) hbp8Max h0
                takeNat 0 cur (i64ToU32 cur) h1 acc (by rw [htakeNatEq]; omega) (by omega)
                (by omega) rfl hout1 hmatch1 htail1
            have hrange : rangeLoop (0 : I64) takeI64
                (block_size, block_size_u, i64ToU32 cur, cur, emitted, first_val, h1, max_bw, i64ToU32 min_delta, min_delta, mini, miniBytesI64, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, takeI64, total_u, vals_per_mini, wI64)
                (inner32Body out) =
                .ok (.done (block_size, block_size_u, c32', cur, emitted, first_val, h2, max_bw, i64ToU32 min_delta, min_delta, mini, miniBytesI64, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, takeI64, total_u, vals_per_mini, wI64)) := by
              unfold rangeLoop
              have hlt0 : (0 : I64).toInt < takeI64.toInt := by rw [htake_toInt]; show (0 : Int) < (takeNat : Int); omega
              have hremEq : (takeI64.toInt - (0 : I64).toInt).toNat = takeNat := by
                rw [htake_toInt]; show ((takeNat : Int) - 0).toNat = takeNat; omega
              simp only [hlt0, ↓reduceIte, hremEq]
              exact hloop
            have hcEq : i32ToI64 (u32ToI32 c32') =
                (decodeMiniAux true min_delta mini wNat takeNat 0 cur acc).1 := by
              have h := hcPos htakePos
              rwa [hwNatEq, htakeNatEq] at h
            have hnorm2 : (decodeMiniAux true min_delta mini wNat takeNat 0 cur acc).1 =
                normalizeVal true (decodeMiniAux true min_delta mini wNat takeNat 0 cur acc).1 := by
              rw [← hcEq]; unfold normalizeVal
              simp only [↓reduceIte, ← i32ToI64_u32ToI32_i64ToU32, i64ToU32_i32ToI64_u32ToI32]
            refine ⟨h2, ?_, ?_, hout2, by rwa [hwNatEq, htakeNatEq] at hmatch2,
              by rwa [hwNatEq, htakeNatEq] at htail2, ?_, hnorm2, ?_⟩
            · unfold miniDecodeBody
              simp only [hnotge, ↓reduceIte, hreadBw, hdiv8', hpos, hlen, hnotgt, hsub, hwrPos,
                hrange, hcEq, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
                wI64, miniBytesI64, mini, takeI64]
            · rw [readI64LE_congr (hfr2 pos.alloc hnePosOut)]; exact hpos1
            · refine ⟨?_, ?_⟩
              · obtain ⟨blk, hblk, hszb⟩ := hbws1.1
                exact ⟨blk, by rw [hfr2 stackBase hneOutStack.symm]; exact hblk, hszb⟩
              · intro i hi; rw [readArrByte_congr (hfr2 stackBase hneOutStack.symm)]; exact hbws1.2 i hi
            · intro k hkp hko; rw [hfr2 k hko, hfrPos k hkp]
          | false =>
            have hw64 : wI64.toInt ≤ 64 := by rw [hwToInt]; simp only [his, Bool.false_eq_true, ↓reduceIte] at hwMax; omega
            have hvpmW_le' : vals_per_mini.toInt * wI64.toInt ≤ vals_per_mini.toInt * 64 := by
              rw [his] at hvpmW_le; exact hvpmW_le
            have hvpmMax' : vals_per_mini.toInt * 64 ≤ i64MaxInt := by rw [his] at hvpmMax; exact hvpmMax
            have hdataMax' : (data.size : Int) + (vals_per_mini.toInt * 64) / 8 + 1024 ≤ i64MaxInt := by
              rw [his] at hdataMax; exact hdataMax
            have hbitMax : takeI64.toInt * wI64.toInt ≤ i64MaxInt := by omega
            have hbp8Max : takeI64.toInt * wI64.toInt / 8 + 8 ≤ i64MaxInt := by omega
            obtain ⟨h2, c64', hloop, hcEq, hout2, hmatch2, htail2, hfr2⟩ :=
              inner64Loop_eq out block_size block_size_u cur emitted first_val max_bw min_delta
                mini miniBytesI64 mini_count mini_count_u ok1 ok2 ok3 ok4 ok_md takeI64 total_u vals_per_mini wI64
                (by rw [hminiSz]; omega) (by rw [hwToInt]; omega) hw64 (by rw [htake_toInt]; omega)
                (by omega) (by rw [htake_toInt]; omega) hbitMax (by rw [hminiSz]; omega) hbp8Max h0
                takeNat 0 cur (i64ToU64 cur) h1 acc (by rw [htakeNatEq]; omega) (by omega)
                (by omega) rfl hout1 hmatch1 htail1
            have hrange : rangeLoop (0 : I64) takeI64
                (block_size, block_size_u, i64ToU64 cur, cur, emitted, first_val, h1, max_bw, i64ToU64 min_delta, min_delta, mini, miniBytesI64, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, takeI64, total_u, vals_per_mini, wI64)
                (inner64Body out) =
                .ok (.done (block_size, block_size_u, c64', cur, emitted, first_val, h2, max_bw, i64ToU64 min_delta, min_delta, mini, miniBytesI64, mini_count, mini_count_u, ok1, ok2, ok3, ok4, ok_md, takeI64, total_u, vals_per_mini, wI64)) := by
              unfold rangeLoop
              have hlt0 : (0 : I64).toInt < takeI64.toInt := by rw [htake_toInt]; show (0 : Int) < (takeNat : Int); omega
              have hremEq : (takeI64.toInt - (0 : I64).toInt).toNat = takeNat := by
                rw [htake_toInt]; show ((takeNat : Int) - 0).toNat = takeNat; omega
              simp only [hlt0, ↓reduceIte, hremEq]
              exact hloop
            rw [hwNatEq, htakeNatEq] at hcEq hmatch2 htail2
            refine ⟨h2, ?_, ?_, hout2, hmatch2, htail2, ?_, rfl, ?_⟩
            · unfold miniDecodeBody
              simp only [hnotge, Bool.false_eq_true, ↓reduceIte, hreadBw, hdiv8', hpos, hlen, hnotgt, hsub, hwrPos,
                hrange, hcEq, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
                wI64, miniBytesI64, mini, takeI64]
            · rw [readI64LE_congr (hfr2 pos.alloc hnePosOut)]; exact hpos1
            · refine ⟨?_, ?_⟩
              · obtain ⟨blk, hblk, hszb⟩ := hbws1.1
                exact ⟨blk, by rw [hfr2 stackBase hneOutStack.symm]; exact hblk, hszb⟩
              · intro i hi; rw [readArrByte_congr (hfr2 stackBase hneOutStack.symm)]; exact hbws1.2 i hi
            · intro k hkp hko; rw [hfr2 k hko, hfrPos k hkp]
        obtain ⟨h2, hbody, hpos2, hout2, hmatch2, htail2, hbws2, hnorm2, hfr2⟩ := hinner
        let res := decodeMiniAux is_i32 min_delta mini wNat takeNat 0 cur acc
        have hresSz : res.2.size = acc.size + takeNat := by
          have := decodeMiniAux_size is_i32 min_delta mini wNat takeNat takeNat 0 cur acc (by omega) (by omega)
          exact this
        have hem2_toInt : (emitted + takeI64).toInt = emitted.toInt + (takeNat : Int) := by
          have h1 := i64_add_toInt (a := emitted) (b := takeI64)
            (by rw [htake_toInt]; unfold i64MinInt; omega)
            (by rw [htake_toInt]; have := (int64_toInt_mem want).2; omega)
          rw [htake_toInt] at h1; exact h1
        have hposNext_toInt : (Int64.ofInt (posNextNat : Int)).toInt = (posNextNat : Int) :=
          i64_ofInt_nonneg (by omega) (by omega)
        have hih := ih (m + 1) (Int64.ofInt (posNextNat : Int)) res.1 (emitted + takeI64) h2 res.2
          (by omega) (by omega) (by rw [hposNext_toInt]; omega) (by rw [hposNext_toInt]; omega)
          (by rw [hem2_toInt]; omega) (by rw [hem2_toInt]; omega)
          (by rw [hem2_toInt, hresSz]; omega) hnorm2 hpos2 hout2 hmatch2 htail2 hbws2
        have hposNextNatEq : (Int64.ofInt (posNextNat : Int)).toInt.toNat = posNextNat := by
          rw [hposNext_toInt]; exact Int.toNat_natCast posNextNat
        rw [hposNextNatEq] at hih
        simp only [show ¬ (posVal.toInt.toNat + (vals_per_mini.toInt.toNat * (bwsFull[m]'hmBw).toNat) / 8 > data.size) from htrunc, ↓reduceIte]
        cases hrec : decodeBlockMinis data is_i32 want.toInt.toNat vals_per_mini.toInt.toNat mini_count.toInt.toNat min_delta bwsFull (m + 1) posNextNat res.1 res.2 with
        | none =>
          rw [hrec] at hih
          obtain ⟨h', hloop, hnone, hfr'⟩ := hih
          refine ⟨h', ?_, hnone, fun k hkp hko hks => by rw [hfr' k hkp hko hks, hfr2 k hkp hko]⟩
          unfold rangeLoopNat
          simp only [hbody, LeadinTheory.result_bind_ok]
          rw [show ((m : Int) + 1) = ((m + 1 : Nat) : Int) by omega]
          exact hloop
        | some triple =>
          obtain ⟨posEnd, curEnd, accEnd⟩ := triple
          rw [hrec] at hih
          obtain ⟨h', hloop, hpos', hpEnd, hout', hmatch', htail', hbws', hleAcc, hleWant, _, hnorm', hfr'⟩ := hih
          refine ⟨h', ?_, hpos', hpEnd, hout', hmatch', htail', hbws',
            by omega, hleWant, fun _ _ => by omega, hnorm', fun k hkp hko => by rw [hfr' k hkp hko, hfr2 k hkp hko]⟩
          unfold rangeLoopNat
          simp only [hbody, LeadinTheory.result_bind_ok]
          rw [show ((m : Int) + 1) = ((m + 1 : Nat) : Int) by omega]
          exact hloop

-- ============================================================
-- Outer block while-loop (`for emitted < want`)
-- ============================================================

private theorem outerLoop_eq
    (stackBase : AllocId) (data : OdinSlice U8) (pos : Ptr)
    (want : I64) (is_i32 : OdinBool) (out : Ptr × I64)
    (block_size : I64) (block_size_u : U64) (first_val : I64) (mini_count : I64)
    (mini_count_u : U64) (ok1 ok2 ok3 ok4 : OdinBool) (total_u : U64) (vals_per_mini : I64)
    (h0 : SepHeap)
    (hsize : (data.size : Int) ≤ i64MaxInt)
    (hwant0 : 0 < want.toInt) (hwantOut : want.toInt ≤ out.2.toInt)
    (hmc0 : 0 < mini_count.toInt) (hmc1024 : mini_count.toInt ≤ 1024)
    (hvpm0 : 0 < vals_per_mini.toInt) (hvpm8 : vals_per_mini.toInt % 8 = 0)
    (hvpmMax : vals_per_mini.toInt * (if is_i32 then (32 : Int) else 64) ≤ i64MaxInt)
    (hdataMax : (data.size : Int) + (vals_per_mini.toInt * (if is_i32 then (32 : Int) else 64)) / 8 + 1024 ≤ i64MaxInt)
    (hnePosOut : pos.alloc ≠ out.1.alloc)
    (hnePosStack : pos.alloc ≠ stackBase)
    (hneOutStack : out.1.alloc ≠ stackBase) :
    ∀ (rem fuel : Nat) (posVal cur emitted : I64) (h : SepHeap) (acc : Array I64),
      want.toInt.toNat - acc.size ≤ rem →
      rem < fuel →
      0 ≤ posVal.toInt →
      posVal.toInt ≤ (data.size : Int) →
      1 ≤ emitted.toInt →
      emitted.toInt ≤ want.toInt →
      acc.size = emitted.toInt.toNat →
      cur = normalizeVal is_i32 cur →
      readI64LE h pos = .ok posVal →
      outSliceReady h out →
      outMatchesArr h out acc →
      outTailUnchanged h h0 out acc.size →
      (∃ blk, h stackBase = some blk ∧ blk.size = 1024) →
      match decodeBlocksAux data is_i32 want.toInt.toNat vals_per_mini.toInt.toNat mini_count.toInt.toNat rem posVal.toInt.toNat cur acc with
      | none =>
        ∃ h', whileLoop fuel (outerCond want) (outerBody stackBase data pos want is_i32 out)
          (block_size, block_size_u, cur, emitted, first_val, h, (if is_i32 then (32 : I64) else (64 : I64)), mini_count, mini_count_u, ok1, ok2, ok3, ok4, total_u, vals_per_mini) =
          .ok (.ret (false, h')) ∧
          h' stackBase = none ∧
          (∀ k, k ≠ pos.alloc → k ≠ out.1.alloc → k ≠ stackBase → h' k = h k)
      | some (finalAcc, endPos) =>
        ∃ h' curEnd, whileLoop fuel (outerCond want) (outerBody stackBase data pos want is_i32 out)
          (block_size, block_size_u, cur, emitted, first_val, h, (if is_i32 then (32 : I64) else (64 : I64)), mini_count, mini_count_u, ok1, ok2, ok3, ok4, total_u, vals_per_mini) =
          .ok (.done (block_size, block_size_u, curEnd, Int64.ofInt (finalAcc.size : Int), first_val, h', (if is_i32 then (32 : I64) else (64 : I64)), mini_count, mini_count_u, ok1, ok2, ok3, ok4, total_u, vals_per_mini)) ∧
          finalAcc.size = want.toInt.toNat ∧
          readI64LE h' pos = .ok (Int64.ofInt (endPos : Int)) ∧
          endPos ≤ data.size ∧
          outSliceReady h' out ∧
          outMatchesArr h' out finalAcc ∧
          outTailUnchanged h' h0 out want.toInt.toNat ∧
          (∃ blk, h' stackBase = some blk ∧ blk.size = 1024) ∧
          (∀ k, k ≠ pos.alloc → k ≠ out.1.alloc → k ≠ stackBase → h' k = h k) := by
  intro rem
  induction rem with
  | zero =>
    intro fuel posVal cur emitted h acc hle hfuel hp0 hpLe hem1 hemW hsz hnorm hpos hout hmatch htail hstk
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hge : acc.size ≥ want.toInt.toNat := by omega
      have hnotlt : ¬ (emitted < want) := by rw [Int64.lt_iff_toInt_lt]; omega
      have hposEq : Int64.ofInt (posVal.toInt.toNat : Int) = posVal := by
        apply Int64.toInt_inj.mp; rw [i64_ofInt_nonneg (by omega) (by omega)]; omega
      have hemEq : Int64.ofInt (acc.size : Int) = emitted := by
        apply Int64.toInt_inj.mp
        rw [i64_ofInt_nonneg (by omega) (by have := (int64_toInt_mem want).2; omega)]; omega
      unfold decodeBlocksAux
      simp only [hge, ↓reduceIte]
      refine ⟨h, cur, ?_, by omega, by rw [hposEq]; exact hpos, by omega, hout, hmatch,
        by rwa [show want.toInt.toNat = acc.size by omega], hstk, fun _ _ _ _ => rfl⟩
      unfold whileLoop outerCond
      simp only [decide_eq_false hnotlt, Bool.not_false, ↓reduceIte,
        LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, hemEq]
  | succ rem ih =>
    intro fuel posVal cur emitted h acc hle hfuel hp0 hpLe hem1 hemW hsz hnorm hpos hout hmatch htail hstk
    cases fuel with
    | zero => omega
    | succ fuel' =>
      let max_bw : I64 := if is_i32 then (32 : I64) else (64 : I64)
      have hmaxBw_toInt : max_bw.toInt = (if is_i32 then (32 : Int) else 64) := by
        cases is_i32 <;> rfl
      have hmaxBw_toNat : max_bw.toInt.toNat = (if is_i32 then 32 else 64) := by
        cases is_i32 <;> rfl
      unfold decodeBlocksAux
      by_cases hge : acc.size ≥ want.toInt.toNat
      · have hnotlt : ¬ (emitted < want) := by rw [Int64.lt_iff_toInt_lt]; omega
        have hposEq : Int64.ofInt (posVal.toInt.toNat : Int) = posVal := by
          apply Int64.toInt_inj.mp; rw [i64_ofInt_nonneg (by omega) (by omega)]; omega
        have hemEq : Int64.ofInt (acc.size : Int) = emitted := by
          apply Int64.toInt_inj.mp
          rw [i64_ofInt_nonneg (by omega) (by have := (int64_toInt_mem want).2; omega)]; omega
        simp only [hge, ↓reduceIte]
        refine ⟨h, cur, ?_, by omega, by rw [hposEq]; exact hpos, by omega, hout, hmatch,
          by rwa [show want.toInt.toNat = acc.size by omega], hstk, fun _ _ _ _ => rfl⟩
        unfold whileLoop outerCond
        simp only [decide_eq_false hnotlt, Bool.not_false, ↓reduceIte,
          LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, hemEq]
      · have hlt : emitted < want := by rw [Int64.lt_iff_toInt_lt]; omega
        simp only [hge, ↓reduceIte]
        have hzz := read_zigzag_at_eq_ref hsize hpos hp0 hpLe
        cases hdecZz : decodeZigzagAt data posVal.toInt.toNat with
        | none =>
          dsimp only
          have hzzN := hzz.1 hdecZz
          obtain ⟨blk, hblk, _⟩ := hstk
          have hfree := freeBlock_ok_of_some (h := h) (id := stackBase + 0) (blk := blk) (by simpa using hblk)
          have hbody : outerBody stackBase data pos want is_i32 out
              (block_size, block_size_u, cur, emitted, first_val, h, max_bw, mini_count, mini_count_u, ok1, ok2, ok3, ok4, total_u, vals_per_mini) =
              .ok (.ret (false, fun k => if k = stackBase + 0 then none else h k)) := by
            unfold outerBody
            simp only [hzzN, Bool.not_false, ↓reduceIte, hfree,
              LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
          refine ⟨fun k => if k = stackBase + 0 then none else h k, ?_, by simp,
            fun k _ _ hks => by simp [hks]⟩
          unfold whileLoop outerCond
          simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
          rw [hbody]; rfl
        | some mdPair =>
          dsimp only
          obtain ⟨minDelta, pos1⟩ := mdPair
          obtain ⟨h1, hrz, hpos1, hfr1⟩ := hzz.2 minDelta pos1 hdecZz
          have hpos1Bd : pos1 ≤ data.size := by
            unfold decodeZigzagAt at hdecZz
            cases huv : decodeUvarintAt data posVal.toInt.toNat with
            | none => rw [huv] at hdecZz; cases hdecZz
            | some up =>
              rw [huv] at hdecZz; injection hdecZz with hpeq
              have := decodeUvarintAt_bounds huv
              have : up.2 = pos1 := (Prod.mk.inj hpeq).2
              omega
          have hpos1_toInt : (Int64.ofInt (pos1 : Int)).toInt = (pos1 : Int) :=
            i64_ofInt_nonneg (by omega) (by omega)
          have hpos1Add : (Int64.ofInt (pos1 : Int) + mini_count).toInt = (pos1 : Int) + mini_count.toInt := by
            have h := i64_add_toInt (a := Int64.ofInt (pos1 : Int)) (b := mini_count)
              (by rw [hpos1_toInt]; unfold i64MinInt; omega)
              (by rw [hpos1_toInt]; cases is_i32 <;> simp at hdataMax <;> omega)
            rw [hpos1_toInt] at h; exact h
          have hlen := sliceLen_ok data hsize
          have hlenI : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
            i64_ofInt_nonneg (by omega) hsize
          have htruncIff : (Int64.ofInt (pos1 : Int) + mini_count > Int64.ofInt (data.size : Int)) ↔
              (pos1 + mini_count.toInt.toNat > data.size) := by
            rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hpos1Add, hlenI]; omega
          have hstk1 : ∃ blk, h1 stackBase = some blk ∧ blk.size = 1024 := by
            obtain ⟨blk, hblk, hszb⟩ := hstk
            exact ⟨blk, by rw [hfr1 stackBase hnePosStack.symm]; exact hblk, hszb⟩
          by_cases htruncMc : pos1 + mini_count.toInt.toNat > data.size
          · have hgt : Int64.ofInt (pos1 : Int) + mini_count > Int64.ofInt (data.size : Int) := htruncIff.mpr htruncMc
            obtain ⟨blk, hblk1, _⟩ := hstk1
            have hfree := freeBlock_ok_of_some (h := h1) (id := stackBase + 0) (blk := blk) (by simpa using hblk1)
            have hbody : outerBody stackBase data pos want is_i32 out
                (block_size, block_size_u, cur, emitted, first_val, h, max_bw, mini_count, mini_count_u, ok1, ok2, ok3, ok4, total_u, vals_per_mini) =
                .ok (.ret (false, fun k => if k = stackBase + 0 then none else h1 k)) := by
              unfold outerBody
              simp only [hrz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpos1, hlen,
                decide_eq_true hgt, hfree, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            simp only [htruncMc, ↓reduceIte]
            refine ⟨fun k => if k = stackBase + 0 then none else h1 k, ?_, by simp,
              fun k hkp _ hks => by simp [hks, hfr1 k hkp]⟩
            unfold whileLoop outerCond
            simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            rw [hbody]; rfl
          · have hnotgt : ¬ (Int64.ofInt (pos1 : Int) + mini_count > Int64.ofInt (data.size : Int)) :=
              fun hh => htruncMc (htruncIff.mp hh)
            simp only [htruncMc, ↓reduceIte]
            have hbwLoop := bwReadLoop_eq stackBase data pos block_size block_size_u cur emitted first_val
              max_bw minDelta mini_count mini_count_u ok1 ok2 ok3 ok4 true total_u vals_per_mini
              (Int64.ofInt (pos1 : Int)) hsize (by rw [hpos1_toInt]; omega) hmc0 hmc1024
              (by rw [hpos1_toInt]; omega) (by rw [hmaxBw_toInt]; cases is_i32 <;> simp)
              (by rw [hmaxBw_toInt]; cases is_i32 <;> simp) hnePosStack
              mini_count.toInt.toNat 0 h1 #[] (by omega) (by omega) rfl (fun _ hi => by simp at hi)
              hpos1 ⟨hstk1, fun _ hi => by simp at hi⟩
            have hpos1NatEq : (Int64.ofInt (pos1 : Int)).toInt.toNat = pos1 := by
              rw [hpos1_toInt]; exact Int.toNat_natCast pos1
            rw [hpos1NatEq, hmaxBw_toNat] at hbwLoop
            have hrangeMc : ∀ {α β : Type} (s0 : α) (body : I64 → α → Result (LoopStep α β)),
                rangeLoop (0 : I64) mini_count s0 body = rangeLoopNat ((0 : Nat) : Int) mini_count.toInt.toNat s0 body := by
              intro α β s0 body
              unfold rangeLoop
              have hlt0 : (0 : I64).toInt < mini_count.toInt := by show (0 : Int) < mini_count.toInt; omega
              have hrem : (mini_count.toInt - (0 : I64).toInt).toNat = mini_count.toInt.toNat := by
                show (mini_count.toInt - 0).toNat = mini_count.toInt.toNat; omega
              simp only [hlt0, ↓reduceIte, hrem]; rfl
            cases hreadBw : readBitWidthsAux data pos1 mini_count.toInt.toNat (if is_i32 then 32 else 64) 0 #[] with
            | none =>
              dsimp only
              rw [hreadBw] at hbwLoop
              obtain ⟨h2, hloopBw, hnone2, hfr2⟩ := hbwLoop
              have hbody : outerBody stackBase data pos want is_i32 out
                  (block_size, block_size_u, cur, emitted, first_val, h, max_bw, mini_count, mini_count_u, ok1, ok2, ok3, ok4, total_u, vals_per_mini) =
                  .ok (.ret (false, h2)) := by
                unfold outerBody
                simp only [hrz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpos1, hlen,
                  decide_eq_false hnotgt, hrangeMc, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
                rw [hloopBw]; rfl
              refine ⟨h2, ?_, hnone2, fun k hkp _ hks => by rw [hfr2 k hks, hfr1 k hkp]⟩
              unfold whileLoop outerCond
              simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
              rw [hbody]; rfl
            | some bwsFull =>
              dsimp only
              rw [hreadBw] at hbwLoop
              obtain ⟨h2, hloopBw, hbws2, hbwsSz, hbwsBd, hpos2, hfr2⟩ := hbwLoop
              let pos2 : Nat := pos1 + mini_count.toInt.toNat
              obtain ⟨h3, hwrPos2, hpos3, hfr3⟩ :=
                writeI64LE_ok_of_read (v := Int64.ofInt (pos1 : Int) + mini_count) hpos2
              have hpos2Eq : Int64.ofInt (pos1 : Int) + mini_count = Int64.ofInt (pos2 : Int) := by
                apply Int64.toInt_inj.mp
                rw [hpos1Add, i64_ofInt_nonneg (by omega) (by omega)]; omega
              rw [hpos2Eq] at hpos3
              have hpos2_toInt : (Int64.ofInt (pos2 : Int)).toInt = (pos2 : Int) :=
                i64_ofInt_nonneg (by omega) (by omega)
              have hfr13 : ∀ k, k ≠ pos.alloc → k ≠ stackBase → h3 k = h k := by
                intro k hkp hks; rw [hfr3 k hkp, hfr2 k hks, hfr1 k hkp]
              have hout3 : outSliceReady h3 out := by
                obtain ⟨a, b, c, blk, hblk, hszb⟩ := hout
                exact ⟨a, b, c, blk, by rw [hfr13 out.1.alloc hnePosOut.symm hneOutStack]; exact hblk, hszb⟩
              have hmatch3 : outMatchesArr h3 out acc := by
                intro i hi
                rw [readSliceI64LE_congr (hfr13 out.1.alloc hnePosOut.symm hneOutStack)]
                exact hmatch i hi
              have htail3 : outTailUnchanged h3 h0 out acc.size := by
                intro j hjlo hjhi
                rw [readSliceI64LE_congr (hfr13 out.1.alloc hnePosOut.symm hneOutStack)]
                exact htail j hjlo hjhi
              have hbws3 : bwsMatchesArr h3 stackBase bwsFull := by
                refine ⟨?_, ?_⟩
                · obtain ⟨blk, hblk, hszb⟩ := hbws2.1
                  exact ⟨blk, by rw [hfr3 stackBase hnePosStack.symm]; exact hblk, hszb⟩
                · intro i hi
                  rw [readArrByte_congr (hfr3 stackBase hnePosStack.symm)]
                  exact hbws2.2 i hi
              have hminiLoop := miniDecodeLoop_eq stackBase data pos want is_i32 out
                block_size block_size_u first_val max_bw minDelta mini_count mini_count_u
                ok1 ok2 ok3 ok4 true total_u vals_per_mini bwsFull h0
                hsize hwant0 hwantOut hmc0 hmc1024 hvpm0 hvpm8 hbwsSz hbwsBd hvpmMax hdataMax
                hnePosOut hnePosStack hneOutStack
                mini_count.toInt.toNat 0 (Int64.ofInt (pos2 : Int)) cur emitted h3 acc
                (by omega) (by omega) (by rw [hpos2_toInt]; omega) (by rw [hpos2_toInt]; omega)
                hem1 hemW hsz hnorm hpos3 hout3 hmatch3 htail3 hbws3
              have hpos2NatEq : (Int64.ofInt (pos2 : Int)).toInt.toNat = pos2 := by
                rw [hpos2_toInt]; exact Int.toNat_natCast pos2
              rw [hpos2NatEq] at hminiLoop
              cases hdecMinis : decodeBlockMinis data is_i32 want.toInt.toNat vals_per_mini.toInt.toNat mini_count.toInt.toNat minDelta bwsFull 0 pos2 cur acc with
              | none =>
                dsimp only
                rw [hdecMinis] at hminiLoop
                obtain ⟨h4, hloopM, hnone4, hfr4⟩ := hminiLoop
                have hbody : outerBody stackBase data pos want is_i32 out
                    (block_size, block_size_u, cur, emitted, first_val, h, max_bw, mini_count, mini_count_u, ok1, ok2, ok3, ok4, total_u, vals_per_mini) =
                    .ok (.ret (false, h4)) := by
                  unfold outerBody
                  simp only [hrz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpos1, hlen,
                    decide_eq_false hnotgt, hrangeMc, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
                  rw [hloopBw]
                  simp only [LeadinTheory.result_bind_ok, hpos2, hwrPos2, hrangeMc]
                  rw [hloopM]; rfl
                refine ⟨h4, ?_, hnone4, fun k hkp hko hks => by rw [hfr4 k hkp hko hks, hfr13 k hkp hks]⟩
                unfold whileLoop outerCond
                simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
                rw [hbody]; rfl
              | some triple =>
                dsimp only
                obtain ⟨pos3, cur3, acc3⟩ := triple
                rw [hdecMinis] at hminiLoop
                obtain ⟨h4, hloopM, hpos4, hp3Le, hout4, hmatch4, htail4, hbws4, hleAcc, hleWant, hprog, hnorm4, hfr4⟩ := hminiLoop
                have hstrict : acc.size < acc3.size := hprog (by omega) (by omega)
                have hbody : outerBody stackBase data pos want is_i32 out
                    (block_size, block_size_u, cur, emitted, first_val, h, max_bw, mini_count, mini_count_u, ok1, ok2, ok3, ok4, total_u, vals_per_mini) =
                    .ok (.cont (block_size, block_size_u, cur3, Int64.ofInt (acc3.size : Int), first_val, h4, max_bw, mini_count, mini_count_u, ok1, ok2, ok3, ok4, total_u, vals_per_mini)) := by
                  unfold outerBody
                  simp only [hrz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpos1, hlen,
                    decide_eq_false hnotgt, hrangeMc, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
                  rw [hloopBw]
                  simp only [LeadinTheory.result_bind_ok, hpos2, hwrPos2, hrangeMc]
                  rw [hloopM]; rfl
                have hpos3_toInt : (Int64.ofInt (pos3 : Int)).toInt = (pos3 : Int) :=
                  i64_ofInt_nonneg (by omega) (by omega)
                have hacc3_toInt : (Int64.ofInt (acc3.size : Int)).toInt = (acc3.size : Int) :=
                  i64_ofInt_nonneg (by omega) (by have := (int64_toInt_mem want).2; omega)
                have hih := ih fuel' (Int64.ofInt (pos3 : Int)) cur3 (Int64.ofInt (acc3.size : Int)) h4 acc3
                  (by omega) (by omega) (by rw [hpos3_toInt]; omega) (by rw [hpos3_toInt]; omega)
                  (by rw [hacc3_toInt]; omega) (by rw [hacc3_toInt]; omega)
                  (by rw [hacc3_toInt]; exact (Int.toNat_natCast _).symm)
                  hnorm4 hpos4 hout4 hmatch4 htail4 hbws4.1
                have hpos3NatEq : (Int64.ofInt (pos3 : Int)).toInt.toNat = pos3 := by
                  rw [hpos3_toInt]; exact Int.toNat_natCast pos3
                rw [hpos3NatEq] at hih
                cases hrec : decodeBlocksAux data is_i32 want.toInt.toNat vals_per_mini.toInt.toNat mini_count.toInt.toNat rem pos3 cur3 acc3 with
                | none =>
                  dsimp only
                  rw [hrec] at hih
                  obtain ⟨h', hwl, hnone', hfr'⟩ := hih
                  refine ⟨h', ?_, hnone', fun k hkp hko hks => by rw [hfr' k hkp hko hks, hfr4 k hkp hko, hfr13 k hkp hks]⟩
                  unfold whileLoop outerCond
                  simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
                  rw [hbody]; simp only [LeadinTheory.result_bind_ok]; exact hwl
                | some resPair =>
                  dsimp only
                  obtain ⟨finalAcc, endPos⟩ := resPair
                  rw [hrec] at hih
                  obtain ⟨h', curEnd, hwl, hfinSz, hpos', hendLe, hout', hmatch', htail', hstk', hfr'⟩ := hih
                  refine ⟨h', curEnd, ?_, hfinSz, hpos', hendLe, hout', hmatch', htail', hstk',
                    fun k hkp hko hks => by rw [hfr' k hkp hko hks, hfr4 k hkp hko, hfr13 k hkp hks]⟩
                  unfold whileLoop outerCond
                  simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
                  rw [hbody]; simp only [LeadinTheory.result_bind_ok]; exact hwl

-- ============================================================
-- Exported Part B Theorems
-- ============================================================

/-- Theorem 1: Negative `want` or short output slice (`len(out) < want`) is
rejected immediately with `.ok (false, h)` and zero heap modification. -/
theorem decode_delta_rejects_invalid_want_or_short_out
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (data : OdinSlice U8)
    (pos : Ptr) (want : I64) (is_i32 : OdinBool) (out : Ptr × I64)
    (hbad : want.toInt < 0 ∨ out.2.toInt < want.toInt) :
    decode_delta_binary_packed_raw fuel h stackBase data pos want is_i32 out = .ok (false, h) := by
  have hcond : (decide (want < (0 : I64)) || decide (out.2 < want)) = true := by
    cases hbad with
    | inl hlt =>
      have : want < (0 : I64) := by rw [Int64.lt_iff_toInt_lt]; exact hlt
      simp [this]
    | inr hlt =>
      have : out.2 < want := by rw [Int64.lt_iff_toInt_lt]; exact hlt
      simp [this]
  unfold decode_delta_binary_packed_raw
  simp only [hcond, ↓reduceIte, LeadinTheory.result_pure_eq]

/-- Helper: definitional unfolding of `decode_delta_binary_packed_raw` after header validation. -/
private theorem decode_delta_raw_eq_factored
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (data : OdinSlice U8)
    (pos : Ptr) (want : I64) (is_i32 : OdinBool) (out : Ptr × I64) :
    decode_delta_binary_packed_raw fuel h stackBase data pos want is_i32 out =
    (do
      let mut h : SepHeap := h
      if ((want < (0 : I64)) || ((out).2 < want)) then do
        return (false, h)
      let __mcall_29 := (← read_uvarint_at h (data) (pos))
      h := __mcall_29.2
      let block_size_u : U64 := __mcall_29.1.1
      let ok1 : OdinBool := __mcall_29.1.2
      let __mcall_31 := (← read_uvarint_at h (data) (pos))
      h := __mcall_31.2
      let mini_count_u : U64 := __mcall_31.1.1
      let ok2 : OdinBool := __mcall_31.1.2
      let __mcall_33 := (← read_uvarint_at h (data) (pos))
      h := __mcall_33.2
      let total_u : U64 := __mcall_33.1.1
      let ok3 : OdinBool := __mcall_33.1.2
      let __mcall_35 := (← read_zigzag_at h (data) (pos))
      h := __mcall_35.2
      let first_val : I64 := __mcall_35.1.1
      let ok4 : OdinBool := __mcall_35.1.2
      if (((((((!(ok1)) || (!(ok2))) || (!(ok3))) || (!(ok4))) || (block_size_u == (0 : U64))) || (mini_count_u == (0 : U64))) || (mini_count_u > (1024 : U64))) then do
        return (false, h)
      let block_size : I64 := (u64ToI64 (block_size_u))
      let mini_count : I64 := (u64ToI64 (mini_count_u))
      if (((← i64Rem (block_size) (mini_count)) != (0 : I64)) || ((u64ToI64 (total_u)) != want)) then do
        return (false, h)
      let vals_per_mini : I64 := (← i64Div (block_size) (mini_count))
      if (← (if (vals_per_mini == (0 : I64)) then pure true else (do pure (((← i64Rem (vals_per_mini) ((8 : I64))) != (0 : I64)))))) then do
        return (false, h)
      if (want == (0 : I64)) then do
        return (true, h)
      let cur : I64 := (if is_i32 then (i32ToI64 ((i64ToI32 (first_val)))) else first_val)
      h := (← writeSliceI64LE h (out).1 (out).2 ((0 : I64)) cur)
      let emitted : I64 := (1 : I64)
      let max_bw : I64 := (if is_i32 then (32 : I64) else (64 : I64))
      h := (← allocBlock h (stackBase + 0) 1024)
      match ← whileLoop fuel (outerCond want) (outerBody stackBase data pos want is_i32 out)
        (block_size, block_size_u, cur, emitted, first_val, h, max_bw, mini_count, mini_count_u, ok1, ok2, ok3, ok4, total_u, vals_per_mini) with
      | .ret r => return r
      | .done st => do
        h := (← freeBlock st.2.2.2.2.2.1 (stackBase + 0))
        return (true, h)) := rfl

/-- Theorem 2 (Main Equivalence, Truncation Safety, Zero-UB & Heap Framing):
On any byte buffer `data` with safe header arithmetic (`safeHeaderRange`) and
disjoint separation-heap state (`deltaHeapInv`), unmodified TinyQuery
`decode_delta_binary_packed_raw` is completely UB-free (discharging all 3
`#no_bounds_check` sites at `encodings.odin:36,81,85`), returns `.ok (ok, h')`
where `ok` agrees with the reference Parquet `DELTA_BINARY_PACKED` decoder
`decodeDeltaRef`, writes the exact decoded values into `out[0..want-1]`,
advances `pos^` to the exact end offset, frees the `[1024]u8` scratch array,
and preserves every unrelated heap allocation and `out[want..]`. -/
theorem decode_delta_eq_ref
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (data : OdinSlice U8)
    (pos : Ptr) (want : I64) (is_i32 : OdinBool) (out : Ptr × I64) (posVal : I64)
    (hsize : (data.size : Int) ≤ i64MaxInt)
    (hinv : deltaHeapInv h stackBase pos out posVal)
    (hp0 : 0 ≤ posVal.toInt) (hpLe : posVal.toInt ≤ (data.size : Int))
    (hw0 : 0 ≤ want.toInt) (hwOut : want.toInt ≤ out.2.toInt)
    (hsafe : safeHeaderRange data posVal.toInt.toNat is_i32)
    (hfuel : want.toInt.toNat < fuel) :
    (decodeDeltaRef data posVal.toInt.toNat want.toInt.toNat is_i32 = none →
      ∃ h', decode_delta_binary_packed_raw fuel h stackBase data pos want is_i32 out = .ok (false, h') ∧
        h' stackBase = none ∧
        (∀ k, k ≠ pos.alloc → k ≠ out.1.alloc → h' k = h k)) ∧
    (∀ expected endPos,
      decodeDeltaRef data posVal.toInt.toNat want.toInt.toNat is_i32 = some (expected, endPos) →
      ∃ h', decode_delta_binary_packed_raw fuel h stackBase data pos want is_i32 out = .ok (true, h') ∧
        expected.size = want.toInt.toNat ∧
        readI64LE h' pos = .ok (Int64.ofInt (endPos : Int)) ∧
        (∀ i : Nat, (hi : i < expected.size) →
          readSliceI64LE h' out.1 out.2 (Int64.ofInt (i : Int)) = .ok (expected[i]'hi)) ∧
        (∀ j : Nat, want.toInt.toNat ≤ j → (j : Int) < out.2.toInt →
          readSliceI64LE h' out.1 out.2 (Int64.ofInt (j : Int)) =
          readSliceI64LE h out.1 out.2 (Int64.ofInt (j : Int))) ∧
        h' stackBase = none ∧
        (∀ k, k ≠ pos.alloc → k ≠ out.1.alloc → h' k = h k)) := by
  suffices hmatch :
      match decodeDeltaRef data posVal.toInt.toNat want.toInt.toNat is_i32 with
      | none =>
        ∃ h', decode_delta_binary_packed_raw fuel h stackBase data pos want is_i32 out = .ok (false, h') ∧
          h' stackBase = none ∧
          (∀ k, k ≠ pos.alloc → k ≠ out.1.alloc → h' k = h k)
      | some (expected, endPos) =>
        ∃ h', decode_delta_binary_packed_raw fuel h stackBase data pos want is_i32 out = .ok (true, h') ∧
          expected.size = want.toInt.toNat ∧
          readI64LE h' pos = .ok (Int64.ofInt (endPos : Int)) ∧
          (∀ i : Nat, (hi : i < expected.size) →
            readSliceI64LE h' out.1 out.2 (Int64.ofInt (i : Int)) = .ok (expected[i]'hi)) ∧
          (∀ j : Nat, want.toInt.toNat ≤ j → (j : Int) < out.2.toInt →
            readSliceI64LE h' out.1 out.2 (Int64.ofInt (j : Int)) =
            readSliceI64LE h out.1 out.2 (Int64.ofInt (j : Int))) ∧
          h' stackBase = none ∧
          (∀ k, k ≠ pos.alloc → k ≠ out.1.alloc → h' k = h k) by
    constructor
    · intro hd; rw [hd] at hmatch; exact hmatch
    · intro expected endPos hd; rw [hd] at hmatch; exact hmatch
  obtain ⟨hpos, hout, hnePosOut, hnePosStack, hneOutStack, hstkNone⟩ := hinv
  have hnotBad : ((want < (0 : I64)) || (out.2 < want)) = false := by
    have h1 : ¬ (want < (0 : I64)) := by rw [Int64.lt_iff_toInt_lt]; show ¬ (want.toInt < 0); omega
    have h2 : ¬ (out.2 < want) := by rw [Int64.lt_iff_toInt_lt]; omega
    simp [h1, h2]
  rw [decode_delta_raw_eq_factored]
  simp only [hnotBad, Bool.false_eq_true, ↓reduceIte]
  unfold decodeDeltaRef
  unfold safeHeaderRange at hsafe
  -- Helper to absorb subsequent zigzag read when an earlier header read failed
  have hzzAny : ∀ (hX : SepHeap) (pX : I64),
      readI64LE hX pos = .ok pX → 0 ≤ pX.toInt → pX.toInt ≤ (data.size : Int) →
      (∃ z ok h1, read_zigzag_at hX data pos = .ok ((z, ok), h1) ∧
        ∀ k, k ≠ pos.alloc → h1 k = hX k) := by
    intro hX pX hpX h0X hleX
    have hr := read_zigzag_at_eq_ref hsize hpX h0X hleX
    cases hd : decodeZigzagAt data pX.toInt.toNat with
    | none => exact ⟨0, false, hX, hr.1 hd, fun _ _ => rfl⟩
    | some pr =>
      obtain ⟨h1, hrz, _, hfr1⟩ := hr.2 pr.1 pr.2 hd
      exact ⟨pr.1, true, h1, hrz, hfr1⟩
  -- Header read 1: block_size_u
  have hr1 := read_uvarint_at_eq_ref hsize hpos hp0 hpLe
  cases hd1 : decodeUvarintAt data posVal.toInt.toNat with
  | none =>
    dsimp only
    have hr1N := hr1.1 hd1
    obtain ⟨z4, ok4, h4, hr4, hfr4⟩ := hzzAny h posVal hpos hp0 hpLe
    refine ⟨h4, ?_, by rw [hfr4 stackBase hnePosStack.symm]; exact hstkNone,
      fun k hkp _ => hfr4 k hkp⟩
    simp only [hr1N, hr4, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
      Bool.not_false, Bool.true_or, ↓reduceIte]
  | some p1pair =>
    dsimp only at hsafe ⊢
    obtain ⟨bsU, p1⟩ := p1pair
    rw [hd1] at hsafe
    dsimp only at hsafe
    obtain ⟨h1, hru1, hpos1, hfr1⟩ := hr1.2 bsU p1 hd1
    have hb1 := decodeUvarintAt_bounds hd1
    have hp1I : (Int64.ofInt (p1 : Int)).toInt = (p1 : Int) := i64_ofInt_nonneg (by omega) (by omega)
    have hp1Nat : (Int64.ofInt (p1 : Int)).toInt.toNat = p1 := by rw [hp1I]; exact Int.toNat_natCast p1
    -- Header read 2: mini_count_u
    have hr2 := read_uvarint_at_eq_ref hsize hpos1 (by rw [hp1I]; omega) (by rw [hp1I]; omega)
    rw [hp1Nat] at hr2
    cases hd2 : decodeUvarintAt data p1 with
    | none =>
      dsimp only
      have hr2N := hr2.1 hd2
      obtain ⟨z4, ok4, h4, hr4, hfr4⟩ :=
        hzzAny h1 (Int64.ofInt (p1 : Int)) hpos1 (by rw [hp1I]; omega) (by rw [hp1I]; omega)
      refine ⟨h4, ?_, by rw [hfr4 stackBase hnePosStack.symm, hfr1 stackBase hnePosStack.symm]; exact hstkNone,
        fun k hkp _ => by rw [hfr4 k hkp, hfr1 k hkp]⟩
      simp only [hru1, LeadinTheory.result_bind_ok]
      simp only [hr2N, hr4, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
        Bool.not_false, Bool.or_true, Bool.true_or, ↓reduceIte]
    | some p2pair =>
      dsimp only at hsafe ⊢
      obtain ⟨mcU, p2⟩ := p2pair
      rw [hd2] at hsafe
      dsimp only at hsafe
      obtain ⟨h2, hru2, hpos2, hfr2⟩ := hr2.2 mcU p2 hd2
      have hb2 := decodeUvarintAt_bounds hd2
      have hp2I : (Int64.ofInt (p2 : Int)).toInt = (p2 : Int) := i64_ofInt_nonneg (by omega) (by omega)
      have hp2Nat : (Int64.ofInt (p2 : Int)).toInt.toNat = p2 := by rw [hp2I]; exact Int.toNat_natCast p2
      -- Header read 3: total_u
      have hr3 := read_uvarint_at_eq_ref hsize hpos2 (by rw [hp2I]; omega) (by rw [hp2I]; omega)
      rw [hp2Nat] at hr3
      cases hd3 : decodeUvarintAt data p2 with
      | none =>
        dsimp only
        have hr3N := hr3.1 hd3
        obtain ⟨z4, ok4, h4, hr4, hfr4⟩ :=
          hzzAny h2 (Int64.ofInt (p2 : Int)) hpos2 (by rw [hp2I]; omega) (by rw [hp2I]; omega)
        refine ⟨h4, ?_, by rw [hfr4 stackBase hnePosStack.symm, hfr2 stackBase hnePosStack.symm, hfr1 stackBase hnePosStack.symm]; exact hstkNone,
          fun k hkp _ => by rw [hfr4 k hkp, hfr2 k hkp, hfr1 k hkp]⟩
        simp only [hru1, LeadinTheory.result_bind_ok]
        simp only [hru2, LeadinTheory.result_bind_ok]
        simp only [hr3N, LeadinTheory.result_bind_ok]
        simp only [hr4, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
          Bool.not_false, Bool.or_true, Bool.true_or, ↓reduceIte]
      | some p3pair =>
        dsimp only
        obtain ⟨totU, p3⟩ := p3pair
        obtain ⟨h3, hru3, hpos3, hfr3⟩ := hr3.2 totU p3 hd3
        have hb3 := decodeUvarintAt_bounds hd3
        have hp3I : (Int64.ofInt (p3 : Int)).toInt = (p3 : Int) := i64_ofInt_nonneg (by omega) (by omega)
        have hp3Nat : (Int64.ofInt (p3 : Int)).toInt.toNat = p3 := by rw [hp3I]; exact Int.toNat_natCast p3
        -- Header read 4: first_val
        have hr4 := read_zigzag_at_eq_ref hsize hpos3 (by rw [hp3I]; omega) (by rw [hp3I]; omega)
        rw [hp3Nat] at hr4
        cases hd4 : decodeZigzagAt data p3 with
        | none =>
          dsimp only
          have hr4N := hr4.1 hd4
          refine ⟨h3, ?_, by rw [hfr3 stackBase hnePosStack.symm, hfr2 stackBase hnePosStack.symm, hfr1 stackBase hnePosStack.symm]; exact hstkNone,
            fun k hkp _ => by rw [hfr3 k hkp, hfr2 k hkp, hfr1 k hkp]⟩
          simp only [hru1, LeadinTheory.result_bind_ok]
          simp only [hru2, LeadinTheory.result_bind_ok]
          simp only [hru3, LeadinTheory.result_bind_ok]
          simp only [hr4N, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
            Bool.not_false, Bool.or_true, Bool.true_or, ↓reduceIte]
        | some p4pair =>
          dsimp only
          obtain ⟨firstVal, p4⟩ := p4pair
          obtain ⟨h4, hrz4, hpos4, hfr4⟩ := hr4.2 firstVal p4 hd4
          have hfr14 : ∀ k, k ≠ pos.alloc → h4 k = h k := by
            intro k hkp; rw [hfr4 k hkp, hfr3 k hkp, hfr2 k hkp, hfr1 k hkp]
          have hp4Le : p4 ≤ data.size := by
            unfold decodeZigzagAt at hd4
            cases huv : decodeUvarintAt data p3 with
            | none => rw [huv] at hd4; cases hd4
            | some up =>
              rw [huv] at hd4; injection hd4 with hpeq
              have := decodeUvarintAt_bounds huv
              have : up.2 = p4 := (Prod.mk.inj hpeq).2
              omega
          have hp4I : (Int64.ofInt (p4 : Int)).toInt = (p4 : Int) := i64_ofInt_nonneg (by omega) (by omega)
          have hp4Nat : (Int64.ofInt (p4 : Int)).toInt.toNat = p4 := by rw [hp4I]; exact Int.toNat_natCast p4
          have hhdrStep : ∀ {α : Type} (cont : U64 → U64 → U64 → I64 → SepHeap → Result α),
              (do
                let __mcall_29 ← read_uvarint_at h data pos
                let __mcall_31 ← read_uvarint_at __mcall_29.2 data pos
                let __mcall_33 ← read_uvarint_at __mcall_31.2 data pos
                let __mcall_35 ← read_zigzag_at __mcall_33.2 data pos
                cont __mcall_29.1.1 __mcall_31.1.1 __mcall_33.1.1 __mcall_35.1.1 __mcall_35.2) =
              cont bsU mcU totU firstVal h4 := by
            intro α cont
            simp only [hru1, LeadinTheory.result_bind_ok]
            simp only [hru2, LeadinTheory.result_bind_ok]
            simp only [hru3, LeadinTheory.result_bind_ok]
            simp only [hrz4, LeadinTheory.result_bind_ok]
          -- Collapse the 4 header reads cleanly once!
          simp only [hru1, LeadinTheory.result_bind_ok]
          simp only [hru2, LeadinTheory.result_bind_ok]
          simp only [hru3, LeadinTheory.result_bind_ok]
          simp only [hrz4, LeadinTheory.result_bind_ok]
          clear hhdrStep
          by_cases hhdrBad : (bsU == 0 || mcU == 0 || mcU > 1024) = true
          · simp only [hhdrBad, ↓reduceIte]
            refine ⟨h4, ?_, by rw [hfr14 stackBase hnePosStack.symm]; exact hstkNone,
              fun k hkp _ => hfr14 k hkp⟩
            have hcondTrue : (((((((!true) || (!true)) || (!true)) || (!true)) || (bsU == (0 : U64))) ||
                (mcU == (0 : U64))) || decide (mcU > (1024 : U64))) = true := by
              simpa [Bool.not_true, Bool.false_or] using hhdrBad
            simp only [hcondTrue, ↓reduceIte, LeadinTheory.result_pure_eq]
          · simp only [hhdrBad, Bool.false_eq_true, ↓reduceIte]
            have hcondFalse : (((((((!true) || (!true)) || (!true)) || (!true)) || (bsU == (0 : U64))) ||
                (mcU == (0 : U64))) || decide (mcU > (1024 : U64))) = false := by
              have h1 := Bool.eq_false_iff.mpr hhdrBad
              simpa [Bool.not_true, Bool.false_or] using h1
            have hbsPos : 0 < bsU.toNat := by
              apply Classical.byContradiction; intro hc; apply hhdrBad
              have : bsU = 0 := UInt64.toNat_inj.mp (by show bsU.toNat = 0; omega)
              simp [this]
            have hmcPos : 0 < mcU.toNat := by
              apply Classical.byContradiction; intro hc; apply hhdrBad
              have : mcU = 0 := UInt64.toNat_inj.mp (by show mcU.toNat = 0; omega)
              simp [this]
            have hmc1024 : mcU.toNat ≤ 1024 := by
              apply Classical.byContradiction; intro hc; apply hhdrBad
              have : mcU > 1024 := by
                rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; show 1024 < mcU.toNat; omega
              simp [this]
            obtain ⟨hbsSafe, hvpmSafeFn⟩ := hsafe
            obtain ⟨hvpmMaxNat, hdataMaxNat⟩ := hvpmSafeFn hmcPos
            have hi64MaxNat : i64MaxInt.toNat = 2^63 - 1 := by decide
            have hbs_toInt : (u64ToI64 bsU).toInt = (bsU.toNat : Int) := u64ToI64_toInt_of_le hbsSafe
            have hmc_toInt : (u64ToI64 mcU).toInt = (mcU.toNat : Int) :=
              u64ToI64_toInt_of_le (by omega)
            have hremOk : i64Rem (u64ToI64 bsU) (u64ToI64 mcU) =
                .ok (Int64.ofInt ((bsU.toNat % mcU.toNat : Nat) : Int)) := by
              rw [i64_rem_ok (by rw [hmc_toInt]; omega), hbs_toInt, hmc_toInt,
                  Int.tmod_eq_emod_of_nonneg (by omega), ← Int.natCast_emod]
            have hrem_toInt : (Int64.ofInt ((bsU.toNat % mcU.toNat : Nat) : Int)).toInt =
                ((bsU.toNat % mcU.toNat : Nat) : Int) :=
              i64_ofInt_nonneg (by omega) (by have := Nat.mod_lt bsU.toNat hmcPos; unfold i64MaxInt; omega)
            have hremNeIff : (Int64.ofInt ((bsU.toNat % mcU.toNat : Nat) : Int) != (0 : I64)) = true ↔
                bsU.toNat % mcU.toNat ≠ 0 := by
              rw [bne_iff_ne, ne_eq, ← Int64.toInt_inj, hrem_toInt]
              show ¬ (((bsU.toNat % mcU.toNat : Nat) : Int) = 0) ↔ bsU.toNat % mcU.toNat ≠ 0; omega
            have htotNeIff : (u64ToI64 totU != want) = true ↔ (u64ToI64 totU).toInt ≠ (want.toInt.toNat : Int) := by
              rw [bne_iff_ne, ne_eq, ← Int64.toInt_inj]; omega
            by_cases hremOrTot : bsU.toNat % mcU.toNat ≠ 0 ∨ (u64ToI64 totU).toInt ≠ (want.toInt.toNat : Int)
            · have hcond2 : ((Int64.ofInt ((bsU.toNat % mcU.toNat : Nat) : Int) != (0 : I64)) ||
                  (u64ToI64 totU != want)) = true := by
                cases hremOrTot with
                | inl h => rw [hremNeIff.mpr h]; rfl
                | inr h => rw [htotNeIff.mpr h]; exact Bool.or_true _
              have hspecCond2 : (decide (bsU.toNat % mcU.toNat ≠ 0) ||
                  decide ((u64ToI64 totU).toInt ≠ (want.toInt.toNat : Int))) = true := by
                cases hremOrTot with
                | inl h => simp [h]
                | inr h => rw [decide_eq_true h]; exact Bool.or_true _
              simp only [hspecCond2, ↓reduceIte]
              refine ⟨h4, ?_, by rw [hfr14 stackBase hnePosStack.symm]; exact hstkNone,
                fun k hkp _ => hfr14 k hkp⟩
              simp only [hcondFalse, Bool.false_eq_true, ↓reduceIte,
                hremOk, hcond2, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            · have hremEq0 : bsU.toNat % mcU.toNat = 0 := by
                apply Classical.byContradiction; intro hc; exact hremOrTot (Or.inl hc)
              have htotEq : (u64ToI64 totU).toInt = (want.toInt.toNat : Int) := by
                apply Classical.byContradiction; intro hc; exact hremOrTot (Or.inr hc)
              have hcond2 : ((Int64.ofInt ((bsU.toNat % mcU.toNat : Nat) : Int) != (0 : I64)) ||
                  (u64ToI64 totU != want)) = false := by
                have h1 : (Int64.ofInt ((bsU.toNat % mcU.toNat : Nat) : Int) != (0 : I64)) = false := by
                  apply Bool.eq_false_iff.mpr; intro hh; exact (hremNeIff.mp hh) hremEq0
                have h2 : (u64ToI64 totU != want) = false := by
                  apply Bool.eq_false_iff.mpr; intro hh; exact (htotNeIff.mp hh) htotEq
                rw [h1, h2]; rfl
              have hspecCond2 : (decide (bsU.toNat % mcU.toNat ≠ 0) ||
                  decide ((u64ToI64 totU).toInt ≠ (want.toInt.toNat : Int))) = false := by
                simp [hremEq0, htotEq]
              simp only [hspecCond2, Bool.false_eq_true, ↓reduceIte]
              let vpmNat := bsU.toNat / mcU.toNat
              have hvpmLe : vpmNat ≤ i64MaxInt.toNat := by
                have := Nat.div_le_self bsU.toNat mcU.toNat; omega
              have hdivOk : i64Div (u64ToI64 bsU) (u64ToI64 mcU) = .ok (Int64.ofInt (vpmNat : Int)) := by
                rw [i64_div_ok (by rw [hmc_toInt]; omega), hbs_toInt, hmc_toInt,
                    Int.tdiv_eq_ediv_of_nonneg (by omega), ← Int.natCast_ediv]
              have hvpm_toInt : (Int64.ofInt (vpmNat : Int)).toInt = (vpmNat : Int) :=
                i64_ofInt_nonneg (Int.natCast_nonneg vpmNat) (by unfold i64MaxInt; omega)
              have hrem8Ok : i64Rem (Int64.ofInt (vpmNat : Int)) (8 : I64) =
                  .ok (Int64.ofInt ((vpmNat % 8 : Nat) : Int)) := by
                rw [i64_rem_ok (by decide : (8 : I64).toInt > 0), hvpm_toInt,
                    Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg vpmNat)]
                exact congrArg Result.ok (congrArg Int64.ofInt (Int.natCast_emod vpmNat 8).symm)
              have hrem8_toInt : (Int64.ofInt ((vpmNat % 8 : Nat) : Int)).toInt = ((vpmNat % 8 : Nat) : Int) :=
                i64_ofInt_nonneg (by omega) (by unfold i64MaxInt; omega)
              by_cases hvpmBad : vpmNat = 0 ∨ vpmNat % 8 ≠ 0
              · have hvpmCond : (if (Int64.ofInt (vpmNat : Int) == (0 : I64)) then pure true else
                    (do pure ((← i64Rem (Int64.ofInt (vpmNat : Int)) (8 : I64)) != (0 : I64)))) = Result.ok true := by
                  cases hvpmBad with
                  | inl hv0 =>
                    have heq : (Int64.ofInt (vpmNat : Int) == (0 : I64)) = true := by
                      apply beq_iff_eq.mpr; apply Int64.toInt_inj.mp; rw [hvpm_toInt, hv0]; rfl
                    simp [heq]
                  | inr hne8 =>
                    by_cases hv0 : Int64.ofInt (vpmNat : Int) == (0 : I64)
                    · simp [hv0]
                    · simp only [hv0, Bool.false_eq_true, ↓reduceIte, hrem8Ok,
                        LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, LeadinTheory.result_ok_inj]
                      apply bne_iff_ne.mpr
                      intro heq
                      have h0 : (Int64.ofInt ((vpmNat % 8 : Nat) : Int)).toInt = (0 : I64).toInt :=
                        congrArg Int64.toInt heq
                      rw [hrem8_toInt] at h0
                      have h0' : ((vpmNat % 8 : Nat) : Int) = 0 := h0
                      exact hne8 (by omega)
                have hvpmBadSpec : (vpmNat == 0 || decide (vpmNat % 8 ≠ 0)) = true := by
                  cases hvpmBad with
                  | inl h => simp [h]
                  | inr h => rw [decide_eq_true h]; exact Bool.or_true _
                simp only [show (bsU.toNat / mcU.toNat == 0 || decide (bsU.toNat / mcU.toNat % 8 ≠ 0)) = true from hvpmBadSpec, ↓reduceIte]
                refine ⟨h4, ?_, by rw [hfr14 stackBase hnePosStack.symm]; exact hstkNone,
                  fun k hkp _ => hfr14 k hkp⟩
                simp only [hcondFalse, Bool.false_eq_true, ↓reduceIte,
                  hremOk, hcond2, hdivOk, LeadinTheory.result_bind_ok]
                rw [hvpmCond]
                simp only [LeadinTheory.result_bind_ok, ↓reduceIte, LeadinTheory.result_pure_eq]
              · have hvpmPos : 0 < vpmNat := Nat.pos_of_ne_zero (fun h0 => hvpmBad (Or.inl h0))
                have hvpm8 : vpmNat % 8 = 0 := Classical.byContradiction (fun hne => hvpmBad (Or.inr hne))
                have hvpmNe0 : (Int64.ofInt (vpmNat : Int) == (0 : I64)) = false := by
                  apply beq_eq_false_iff_ne.mpr; intro heq
                  have h0 : (Int64.ofInt (vpmNat : Int)).toInt = (0 : I64).toInt := congrArg Int64.toInt heq
                  rw [hvpm_toInt] at h0
                  have h0' : (vpmNat : Int) = 0 := h0
                  omega
                have hrem8Eq0 : (Int64.ofInt ((vpmNat % 8 : Nat) : Int) != (0 : I64)) = false := by
                  apply Bool.eq_false_iff.mpr; intro hne
                  apply (bne_iff_ne.mp hne)
                  apply Int64.toInt_inj.mp; rw [hrem8_toInt, hvpm8]; rfl
                have hvpmCondFalse : (if (Int64.ofInt (vpmNat : Int) == (0 : I64)) then pure true else
                    (do pure ((← i64Rem (Int64.ofInt (vpmNat : Int)) (8 : I64)) != (0 : I64)))) = Result.ok false := by
                  simp only [hvpmNe0, Bool.false_eq_true, ↓reduceIte, hrem8Ok, hrem8Eq0,
                    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
                have hvpmBadSpec : (bsU.toNat / mcU.toNat == 0 || decide (bsU.toNat / mcU.toNat % 8 ≠ 0)) = false := by
                  have h1 : (bsU.toNat / mcU.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by dsimp [vpmNat] at hvpmPos; omega)
                  have h2 : decide (bsU.toNat / mcU.toNat % 8 ≠ 0) = false := decide_eq_false (by dsimp [vpmNat] at hvpm8; omega)
                  rw [h1, h2]; rfl
                simp only [hvpmBadSpec, Bool.false_eq_true, ↓reduceIte]
                by_cases hwant0 : want.toInt.toNat = 0
                · have hwEq0 : (want == (0 : I64)) = true := by
                    apply beq_iff_eq.mpr; apply Int64.toInt_inj.mp; show want.toInt = 0; omega
                  simp only [hwant0, beq_self_eq_true, ↓reduceIte]
                  refine ⟨h4, ?_, by simp, hpos4, fun _ hi => by simp at hi,
                    fun j _ _ => readSliceI64LE_congr (hfr14 out.1.alloc hnePosOut.symm),
                    by rw [hfr14 stackBase hnePosStack.symm]; exact hstkNone,
                    fun k hkp _ => hfr14 k hkp⟩
                  simp only [hcondFalse, Bool.false_eq_true, ↓reduceIte,
                    hremOk, hcond2, hdivOk, LeadinTheory.result_bind_ok]
                  rw [hvpmCondFalse]
                  simp only [LeadinTheory.result_bind_ok, Bool.false_eq_true, ↓reduceIte,
                    hwEq0, LeadinTheory.result_pure_eq]
                · have hwNe0 : (want == (0 : I64)) = false := by
                    apply beq_eq_false_iff_ne.mpr; intro heq
                    have h0 : want.toInt = (0 : I64).toInt := congrArg Int64.toInt heq
                    have h0' : want.toInt = 0 := h0
                    exact hwant0 (by omega)
                  have hwSpec0 : (want.toInt.toNat == 0) = false := beq_eq_false_iff_ne.mpr hwant0
                  simp only [hwSpec0, Bool.false_eq_true, ↓reduceIte]
                  let cur0 : I64 := normalizeVal is_i32 firstVal
                  have hout4 : outSliceReady h4 out := by
                    obtain ⟨a, b, c, blk, hblk, hszb⟩ := hout
                    exact ⟨a, b, c, blk, by rw [hfr14 out.1.alloc hnePosOut.symm]; exact hblk, hszb⟩
                  obtain ⟨h5, hwr0, hout5, hrd0, hfr5, hother5⟩ :=
                    writeSliceI64LE_ok (idx := (0 : I64)) (v := cur0) hout4 (by decide) (by show (0 : Int) < out.2.toInt; omega)
                  have hstk5None : h5 (stackBase + 0) = none := by
                    rw [Nat.add_zero, hfr5 stackBase hneOutStack.symm, hfr14 stackBase hnePosStack.symm]
                    exact hstkNone
                  have halloc := allocBlock_ok_of_none (h := h5) (id := stackBase + 0) 1024 hstk5None
                  let h6 : SepHeap := fun k => if k = stackBase + 0 then some (Array.replicate 1024 (0 : U8)) else h5 k
                  have hfr46 : ∀ k, k ≠ pos.alloc → k ≠ out.1.alloc → k ≠ stackBase → h6 k = h k := by
                    intro k hkp hko hks
                    have hks0 : k ≠ stackBase + 0 := by omega
                    simp only [h6, hks0, ↓reduceIte]
                    rw [hfr5 k hko, hfr14 k hkp]
                  have hpos6 : readI64LE h6 pos = .ok (Int64.ofInt (p4 : Int)) := by
                    have heq : h6 pos.alloc = h4 pos.alloc := by
                      have hne0 : pos.alloc ≠ stackBase + 0 := by omega
                      simp only [h6, hne0, ↓reduceIte]; exact hfr5 pos.alloc hnePosOut
                    rw [readI64LE_congr heq]; exact hpos4
                  have hout6 : outSliceReady h6 out := by
                    obtain ⟨a, b, c, blk, hblk, hszb⟩ := hout5
                    refine ⟨a, b, c, blk, ?_, hszb⟩
                    have hne0 : out.1.alloc ≠ stackBase + 0 := by omega
                    simp only [h6, hne0, ↓reduceIte]; exact hblk
                  have hmatch6 : outMatchesArr h6 out #[cur0] := by
                    intro i hi
                    have hi0 : i = 0 := by simp at hi; omega
                    subst hi0
                    have heq : h6 out.1.alloc = h5 out.1.alloc := by
                      have hne0 : out.1.alloc ≠ stackBase + 0 := by omega
                      simp only [h6, hne0, ↓reduceIte]
                    rw [readSliceI64LE_congr heq]; exact hrd0
                  have htail6 : outTailUnchanged h6 h out 1 := by
                    intro j hj1 hjlt
                    have hjI : (Int64.ofInt (j : Int)).toInt = (j : Int) :=
                      i64_ofInt_nonneg (by omega) (by have := (int64_toInt_mem out.2).2; omega)
                    have heq : h6 out.1.alloc = h5 out.1.alloc := by
                      have hne0 : out.1.alloc ≠ stackBase + 0 := by omega
                      simp only [h6, hne0, ↓reduceIte]
                    rw [readSliceI64LE_congr heq]
                    rw [hother5 (Int64.ofInt (j : Int)) (by rw [hjI]; omega) (by rw [hjI]; exact hjlt)
                        (by rw [hjI]; show (j : Int) ≠ 0; omega)]
                    exact readSliceI64LE_congr (hfr14 out.1.alloc hnePosOut.symm)
                  have hstk6 : ∃ blk, h6 stackBase = some blk ∧ blk.size = 1024 :=
                    ⟨Array.replicate 1024 (0 : U8), by simp [h6], by simp⟩
                  have hnorm0 : cur0 = normalizeVal is_i32 cur0 := by
                    cases is_i32 with
                    | false => rfl
                    | true =>
                      unfold cur0 normalizeVal
                      simp only [↓reduceIte, ← i32ToI64_u32ToI32_i64ToU32, i64ToU32_i32ToI64_u32ToI32]
                  have hvpmMaxI : (Int64.ofInt (vpmNat : Int)).toInt * (if is_i32 then (32 : Int) else 64) ≤ i64MaxInt := by
                    rw [hvpm_toInt]; unfold i64MaxInt
                    cases is_i32 <;> simp at hvpmMaxNat ⊢ <;> omega
                  have hdataMaxI : (data.size : Int) + ((Int64.ofInt (vpmNat : Int)).toInt * (if is_i32 then (32 : Int) else 64)) / 8 + 1024 ≤ i64MaxInt := by
                    rw [hvpm_toInt]; unfold i64MaxInt
                    cases is_i32 <;> simp at hdataMaxNat ⊢ <;> omega
                  have houter := outerLoop_eq stackBase data pos want is_i32 out
                    (u64ToI64 bsU) bsU firstVal (u64ToI64 mcU) mcU true true true true totU (Int64.ofInt (vpmNat : Int))
                    h hsize (by omega) hwOut (by rw [hmc_toInt]; omega) (by rw [hmc_toInt]; omega)
                    (by rw [hvpm_toInt]; omega) (by rw [hvpm_toInt]; omega) hvpmMaxI hdataMaxI
                    hnePosOut hnePosStack hneOutStack
                    want.toInt.toNat fuel (Int64.ofInt (p4 : Int)) cur0 (1 : I64) h6 #[cur0]
                    (by show want.toInt.toNat - 1 ≤ want.toInt.toNat; omega) hfuel (by rw [hp4I]; omega) (by rw [hp4I]; omega)
                    (by decide) (by show (1 : Int) ≤ want.toInt; omega) (by show #[cur0].size = (1 : I64).toInt.toNat; rfl)
                    hnorm0 hpos6 hout6 hmatch6 htail6 hstk6
                  have hvpmNatEq : (Int64.ofInt (vpmNat : Int)).toInt.toNat = vpmNat := by
                    rw [hvpm_toInt]; exact Int.toNat_natCast vpmNat
                  have hmcNatEq : (u64ToI64 mcU).toInt.toNat = mcU.toNat := by
                    rw [hmc_toInt]; exact Int.toNat_natCast mcU.toNat
                  rw [hp4Nat, hvpmNatEq, hmcNatEq] at houter
                  have hcur0Eq : (if is_i32 = true then i32ToI64 (i64ToI32 firstVal) else firstVal) = cur0 := rfl
                  cases hblks : decodeBlocksAux data is_i32 want.toInt.toNat vpmNat mcU.toNat want.toInt.toNat p4 cur0 #[cur0] with
                  | none =>
                    dsimp only
                    rw [hblks] at houter
                    obtain ⟨h', hwl, hnone', hfr'⟩ := houter
                    refine ⟨h', ?_, hnone', fun k hkp hko => ?_⟩
                    · simp only [hcondFalse, Bool.false_eq_true, ↓reduceIte,
                        hremOk, hcond2, hdivOk, LeadinTheory.result_bind_ok]
                      rw [hvpmCondFalse]
                      simp only [LeadinTheory.result_bind_ok, Bool.false_eq_true, ↓reduceIte,
                        hwNe0, hcur0Eq, hwr0, halloc, LeadinTheory.result_pure_eq]
                      rw [show (fun k => if k = stackBase + 0 then some (Array.replicate 1024 (0 : U8)) else h5 k) = h6 from rfl, hwl]
                      rfl
                    · by_cases hks : k = stackBase
                      · subst hks; rw [hnone', hstkNone]
                      · rw [hfr' k hkp hko hks, hfr46 k hkp hko hks]
                  | some finalPair =>
                    dsimp only
                    obtain ⟨finalAcc, endPos⟩ := finalPair
                    rw [hblks] at houter
                    obtain ⟨h', curEnd, hwl, hfinSz, hpos', _, _, hmatch', htail', ⟨blk', hblk', _⟩, hfr'⟩ := houter
                    have hfree := freeBlock_ok_of_some (h := h') (id := stackBase + 0) (blk := blk') (by simpa using hblk')
                    let hFinal : SepHeap := fun k => if k = stackBase + 0 then none else h' k
                    refine ⟨hFinal, ?_, hfinSz, ?_, ?_, ?_, by simp [hFinal], fun k hkp hko => ?_⟩
                    · simp only [hcondFalse, Bool.false_eq_true, ↓reduceIte,
                        hremOk, hcond2, hdivOk, LeadinTheory.result_bind_ok]
                      rw [hvpmCondFalse]
                      simp only [LeadinTheory.result_bind_ok, Bool.false_eq_true, ↓reduceIte,
                        hwNe0, hcur0Eq, hwr0, halloc, LeadinTheory.result_pure_eq]
                      rw [show (fun k => if k = stackBase + 0 then some (Array.replicate 1024 (0 : U8)) else h5 k) = h6 from rfl, hwl]
                      simp only [LeadinTheory.result_bind_ok, hfree, hFinal]
                    · have heq : hFinal pos.alloc = h' pos.alloc := by
                        have hne0 : pos.alloc ≠ stackBase + 0 := by omega
                        simp only [hFinal, hne0, ↓reduceIte]
                      rw [readI64LE_congr heq]; exact hpos'
                    · intro i hi
                      have heq : hFinal out.1.alloc = h' out.1.alloc := by
                        have hne0 : out.1.alloc ≠ stackBase + 0 := by omega
                        simp only [hFinal, hne0, ↓reduceIte]
                      rw [readSliceI64LE_congr heq]; exact hmatch' i hi
                    · intro j hjlo hjhi
                      have heq : hFinal out.1.alloc = h' out.1.alloc := by
                        have hne0 : out.1.alloc ≠ stackBase + 0 := by omega
                        simp only [hFinal, hne0, ↓reduceIte]
                      rw [readSliceI64LE_congr heq]; exact htail' j hjlo hjhi
                    · by_cases hks : k = stackBase
                      · subst hks; simp [hFinal, hstkNone]
                      · have hks0 : k ≠ stackBase + 0 := by omega
                        simp only [hFinal, hks0, ↓reduceIte]
                        rw [hfr' k hkp hko hks, hfr46 k hkp hko hks]

-- ============================================================
-- Part C: Reference Encoder–Decoder Round-Trip (`i64` & `i32`)
-- ============================================================

private theorem array_append_left_cancel {α : Type} {a b c : Array α} (h : a ++ b = a ++ c) : b = c := by
  apply Array.ext
  · have hsz := congrArg Array.size h; simp at hsz; omega
  · intro i hi1 hi2
    have hidx1 : a.size + i < (a ++ b).size := by simp; omega
    have hidx2 : a.size + i < (a ++ c).size := by simp; omega
    have hg : (a ++ b)[a.size + i]'hidx1 = (a ++ c)[a.size + i]'hidx2 := by simp only [h]
    rw [Array.getElem_append_right (Nat.le_add_right _ _),
        Array.getElem_append_right (Nat.le_add_right _ _)] at hg
    simpa using hg

private theorem extract_append_mid {α : Type} (a b c : Array α) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    rw [Array.getElem_extract, Array.getElem_append_left (by simp; omega),
        Array.getElem_append_right (by omega)]
    simp

private theorem getElem_append_mid {α : Type} (a b c : Array α) (i : Nat) (hi : i < b.size)
    (hbd : a.size + i < (a ++ b ++ c).size) :
    (a ++ b ++ c)[a.size + i]'hbd = b[i]'hi := by
  rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by omega)]
  simp

private theorem u64_shiftLeft_testBit (x : U64) (s i : Nat) (hs : s < 64) (hi : i < 64) :
    Nat.testBit (x <<< UInt64.ofNat s).toNat i =
      if i < s then false else Nat.testBit x.toNat (i - s) := by
  rw [UInt64.toNat_shiftLeft, ofNat_u64_toNat_of_lt (by omega), Nat.mod_eq_of_lt hs]
  rw [Nat.testBit_mod_two_pow]
  simp only [show i < 64 from hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft]
  by_cases hlt : i < s
  · simp [hlt, show ¬ (s ≤ i) by omega]
  · simp [hlt, show s ≤ i by omega]

private theorem u64ToU8_and_127_toNat (v : U64) :
    (u64ToU8 (v &&& (0x7F : U64))).toNat = v.toNat % 128 := by
  unfold u64ToU8
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and]
  have h127 : (0x7F : U64).toNat = 2^7 - 1 := by decide
  rw [h127, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : v.toNat % 2^7 < 128 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem u64_or_u8_rest_eq (v : U64) (k : Nat) (hk : k ≤ 8) :
    (u8ToU64 (u64ToU8 (v &&& (0x7F : U64))) <<< UInt64.ofNat (k * 7)) |||
      ((v >>> (7 : U64)) <<< UInt64.ofNat ((k + 1) * 7)) =
    v <<< UInt64.ofNat (k * 7) := by
  apply u64_eq_of_testBit
  intro i hi
  rw [UInt64.toNat_or, Nat.testBit_or,
      u64_shiftLeft_testBit _ (k * 7) i (by omega) hi,
      u64_shiftLeft_testBit _ ((k + 1) * 7) i (by omega) hi,
      u64_shiftLeft_testBit _ (k * 7) i (by omega) hi]
  have hloNat : (u8ToU64 (u64ToU8 (v &&& (0x7F : U64)))).toNat = v.toNat % 128 := by
    unfold u8ToU64; rw [UInt8.toNat_toUInt64, u64ToU8_and_127_toNat]
  have hrestNat : (v >>> (7 : U64)).toNat = v.toNat / 128 := by
    rw [UInt64.toNat_shiftRight]
    have h7 : (7 : U64).toNat % 64 = 7 := by decide
    rw [h7, Nat.shiftRight_eq_div_pow]
  by_cases h1 : i < k * 7
  · simp [h1, show i < (k + 1) * 7 by omega]
  · by_cases h2 : i < (k + 1) * 7
    · simp only [h1, h2, ↓reduceIte, Bool.or_false]
      rw [hloNat, show (128 : Nat) = 2 ^ 7 by rfl, Nat.testBit_mod_two_pow]
      simp [show i - k * 7 < 7 by omega]
    · simp only [h1, h2, ↓reduceIte]
      have hloFalse : Nat.testBit (u8ToU64 (u64ToU8 (v &&& (0x7F : U64)))).toNat (i - k * 7) = false := by
        rw [hloNat]
        exact testBit_false_of_ge (m := 7) (Nat.mod_lt _ (by decide)) (by omega)
      rw [hloFalse, Bool.false_or, hrestNat, show (128 : Nat) = 2 ^ 7 by rfl,
          Nat.testBit_div_two_pow]
      congr 1; omega

private theorem decodeUvarintAux_encodeUvarintAux_append (fuel : Nat) :
    ∀ (k pos : Nat) (v acc : U64) (pref suff : Array U8),
      1 ≤ fuel →
      k + fuel = 10 →
      pos + k = pref.size →
      v.toNat < 2 ^ (64 - 7 * k) →
      decodeUvarintAux (pref ++ (encodeUvarintAux fuel v).toArray ++ suff) pos k acc =
        some (acc ||| (v <<< UInt64.ofNat (k * 7)), pos + k + (encodeUvarintAux fuel v).length) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ f ih =>
    intro k pos v acc pref suff _ hkf hpos hv
    have hk10 : k < 10 := by omega
    unfold encodeUvarintAux
    dsimp only
    let lo : U8 := u64ToU8 (v &&& (0x7F : U64))
    let rest : U64 := v >>> (7 : U64)
    have hrestNat : (v >>> (7 : U64)).toNat = v.toNat / 128 := by
      rw [UInt64.toNat_shiftRight]
      have h7 : (7 : U64).toNat % 64 = 7 := by decide
      rw [h7, Nat.shiftRight_eq_div_pow]
    have hloNat : lo.toNat = v.toNat % 128 := u64ToU8_and_127_toNat v
    by_cases hrest0 : ((v >>> (7 : U64)) == (0 : U64)) = true
    · simp only [hrest0, ↓reduceIte]
      have hv128 : v.toNat < 128 := by
        have h0 : (v >>> (7 : U64)).toNat = 0 := congrArg UInt64.toNat (beq_iff_eq.mp hrest0)
        omega
      have hloLt : lo < (128 : U8) := by
        rw [UInt8.lt_iff_toNat_lt]; show lo.toNat < 128; omega
      have hloAnd : u8ToU64 (lo &&& (127 : U8)) = v := by
        apply UInt64.toNat_inj.mp
        unfold u8ToU64
        rw [UInt8.toNat_toUInt64, UInt8.toNat_and]
        have h127 : (127 : U8).toNat = 2^7 - 1 := by decide
        rw [h127, Nat.and_two_pow_sub_one_eq_mod, hloNat, Nat.mod_eq_of_lt hv128,
            Nat.mod_eq_of_lt (by omega)]
      rw [decodeUvarintAux]
      have hp : pos + k < (pref ++ [lo].toArray ++ suff).size := by simp; omega
      simp only [hk10, ↓reduceDIte]
      have hp' : pos + k < (pref ++ [u64ToU8 (v &&& (0x7F : U64))].toArray ++ suff).size := hp
      simp only [hp', ↓reduceDIte]
      have hget : (pref ++ [u64ToU8 (v &&& (0x7F : U64))].toArray ++ suff)[pos + k]'hp' = lo := by
        rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by omega)]
        simp [hpos, lo]
      rw [hget]
      simp only [hloLt, ↓reduceIte, hloAnd, List.length_singleton]
    · simp only [hrest0, Bool.false_eq_true, ↓reduceIte]
      have hrestPos : (v >>> (7 : U64)).toNat > 0 := by
        apply Nat.pos_of_ne_zero; intro h0; apply hrest0
        exact beq_iff_eq.mpr (UInt64.toNat_inj.mp h0)
      have hvGe128 : 128 ≤ v.toNat := by omega
      have hk8 : k ≤ 8 := by
        apply Classical.byContradiction; intro hc
        have hk9 : k = 9 := by omega
        subst hk9; simp at hv; omega
      have hf1 : 1 ≤ f := by omega
      let b : U8 := lo ||| (0x80 : U8)
      have hbNat : b.toNat = lo.toNat + 128 := by
        dsimp only [b]; rw [UInt8.toNat_or]
        have h128 : (0x80 : U8).toNat = 128 := by decide
        rw [h128]
        have hloLt : lo.toNat < 128 := by omega
        have := or_shiftLeft (S := lo.toNat) (b := 1) (m := 7) (by omega)
        simpa using this
      have hbGe : ¬ (b < (128 : U8)) := by
        rw [UInt8.lt_iff_toNat_lt]; show ¬ (b.toNat < 128); omega
      have hbAnd : b &&& (127 : U8) = lo := by
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_and]
        have h127 : (127 : U8).toNat = 2^7 - 1 := by decide
        rw [h127, Nat.and_two_pow_sub_one_eq_mod, hbNat]
        have hloLt : lo.toNat < 128 := by omega
        rw [show (lo.toNat + 128) % 2^7 = lo.toNat by omega]
      have hArrEq :
          pref ++ (b :: encodeUvarintAux f rest).toArray ++ suff =
          pref.push b ++ (encodeUvarintAux f rest).toArray ++ suff := by
        apply Array.ext
        · simp [Nat.add_comm]
        · intro i hi1 hi2
          by_cases hlt : i < pref.size
          · rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_left hlt,
                Array.getElem_append_left (by simp; omega), Array.getElem_append_left (by simp; omega),
                Array.getElem_push_lt hlt]
          · by_cases heq : i = pref.size
            · subst i
              rw [Array.getElem_append_left (by simp), Array.getElem_append_right (Nat.le_refl _)]
              rw [Array.getElem_append_left (by simp), Array.getElem_append_left (by simp)]
              simp [Array.getElem_push_eq]
            · have hgt : pref.size < i := by omega
              by_cases hmid : i < pref.size + (b :: encodeUvarintAux f rest).length
              · rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by omega),
                    Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by simp; omega)]
                have hidx : i - pref.size = (i - (pref.size + 1)) + 1 := by omega
                simp [hidx]
              · have hge1 : (pref ++ (b :: encodeUvarintAux f rest).toArray).size ≤ i := by
                  simp at hmid ⊢; omega
                have hge2 : (pref.push b ++ (encodeUvarintAux f rest).toArray).size ≤ i := by
                  simp at hmid ⊢; omega
                rw [Array.getElem_append_right hge1, Array.getElem_append_right hge2]
                congr 1; simp
      rw [decodeUvarintAux]
      have hp : pos + k < (pref ++ ((u64ToU8 (v &&& (0x7F : U64)) ||| (0x80 : U8)) :: encodeUvarintAux f (v >>> (7 : U64))).toArray ++ suff).size := by
        simp; omega
      simp only [hk10, ↓reduceDIte, hp]
      have hget : (pref ++ ((u64ToU8 (v &&& (0x7F : U64)) ||| (0x80 : U8)) :: encodeUvarintAux f (v >>> (7 : U64))).toArray ++ suff)[pos + k]'hp = b := by
        rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by omega)]
        simp [hpos, b, lo]
      rw [hget]
      simp only [hbGe, ↓reduceIte, hbAnd]
      have hArrEq' :
          pref ++ ((u64ToU8 (v &&& (0x7F : U64)) ||| (0x80 : U8)) :: encodeUvarintAux f (v >>> (7 : U64))).toArray ++ suff =
          pref.push b ++ (encodeUvarintAux f rest).toArray ++ suff := hArrEq
      rw [hArrEq']
      have hrestBound : rest.toNat < 2 ^ (64 - 7 * (k + 1)) := by
        rw [hrestNat]
        have hpow : 2 ^ (64 - 7 * k) = 128 * 2 ^ (64 - 7 * (k + 1)) := by
          rw [show (128 : Nat) = 2 ^ 7 by rfl, ← Nat.pow_add]; congr 1; omega
        rw [hpow] at hv
        exact Nat.div_lt_of_lt_mul hv
      have hrec := ih (k + 1) pos rest (acc ||| (u8ToU64 lo <<< UInt64.ofNat (k * 7)))
        (pref.push b) suff hf1 (by omega) (by simp; omega) hrestBound
      rw [hrec]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, by dsimp only [rest]; simp; omega⟩
      rw [UInt64.or_assoc]
      exact congrArg (acc ||| ·) (u64_or_u8_rest_eq v k hk8)

theorem decodeUvarintAt_encodeUvarint_append (pref suff : Array U8) (v : U64) :
    decodeUvarintAt (pref ++ encodeUvarint v ++ suff) pref.size =
      some (v, pref.size + (encodeUvarint v).size) := by
  unfold decodeUvarintAt encodeUvarint
  have h := decodeUvarintAux_encodeUvarintAux_append 10 0 pref.size v (0 : U64) pref suff
    (by decide) (by decide) (by omega) (UInt64.toNat_lt v)
  rw [h]
  simp only [Nat.zero_mul, Nat.add_zero, List.size_toArray]
  congr 1
  refine Prod.ext ?_ rfl
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  simp

theorem zigzagDecode_zigzagEncode (n : I64) : zigzagDecode (zigzagEncode n) = n := by
  unfold zigzagDecode zigzagEncode
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let u : U64 := (i64ToU64 n <<< (1 : U64)) ^^^ (i64ToU64 (n >>> (63 : I64)))
  have hshAny : ∀ j, j < 64 → (n >>> (63 : I64)).toBitVec.getLsbD j = n.toBitVec.getLsbD 63 := by
    intro j hj
    change (BitVec.sshiftRight n.toBitVec ((63 : I64).toBitVec.toNat % 64)).getLsbD j = n.toBitVec.getLsbD 63
    have h63 : (63 : I64).toBitVec.toNat % 64 = 63 := by decide
    rw [h63, BitVec.getLsbD_sshiftRight]
    by_cases h0 : 63 + j < 64
    · have hj0 : j = 0 := by omega
      subst hj0; simp
    · simp [h0, show ¬ (64 ≤ j) by omega, BitVec.msb_eq_getLsbD_last]
  have huBit : ∀ j, j < 64 →
      u.toBitVec.getLsbD j =
        if j = 0 then n.toBitVec.getLsbD 63
        else (n.toBitVec.getLsbD (j - 1) ^^ n.toBitVec.getLsbD 63) := by
    intro j hj
    dsimp only [u]
    rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor, UInt64.toBitVec_shiftLeft]
    have h1 : (1 : U64).toBitVec % 64 = (1 : BitVec 64) := by decide
    rw [h1]
    change (((i64ToU64 n).toBitVec <<< (1 : Nat)).getLsbD j ^^ (i64ToU64 (n >>> (63 : I64))).toBitVec.getLsbD j) = _
    rw [BitVec.getLsbD_shiftLeft]
    unfold i64ToU64
    rw [Int64.toBitVec_toUInt64, Int64.toBitVec_toUInt64, hshAny j hj]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp [hj, hj0, show ¬ (j < 1) by omega]
  have hu0 : (u &&& (1 : U64)) = if n.toBitVec.getLsbD 63 then (1 : U64) else (0 : U64) := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
    by_cases hj0 : j = 0
    · subst hj0
      rw [huBit 0 (by decide)]
      simp only [↓reduceIte]
      cases n.toBitVec.getLsbD 63 <;> decide
    · have h1j : (1 : U64).toBitVec.getLsbD j = false := by
        change Nat.testBit 1 j = false
        exact testBit_false_of_ge (m := 1) (by decide) (by omega)
      rw [h1j, Bool.and_false]
      cases n.toBitVec.getLsbD 63
      · change false = Nat.testBit 0 j; simp
      · change false = Nat.testBit 1 j
        exact (testBit_false_of_ge (m := 1) (by decide) (by omega)).symm
  change ((u64ToI64 (u >>> (1 : U64))).toBitVec ^^^ (-(u64ToI64 (u &&& (1 : U64)))).toBitVec).getLsbD i =
    n.toBitVec.getLsbD i
  rw [BitVec.getLsbD_xor, hu0]
  have hshr : (u64ToI64 (u >>> (1 : U64))).toBitVec.getLsbD i =
      if i + 1 < 64 then u.toBitVec.getLsbD (i + 1) else false := by
    have h1 : (1 : U64).toBitVec % 64 = (1 : BitVec 64) := by decide
    change (u.toBitVec >>> ((1 : U64).toBitVec % 64)).getLsbD i = _
    rw [h1]
    change (u.toBitVec >>> (1 : Nat)).getLsbD i = _
    rw [BitVec.getLsbD_ushiftRight]
    by_cases hlt : i + 1 < 64
    · simp [hlt, Nat.add_comm]
    · simp only [hlt, ↓reduceIte]
      exact BitVec.getLsbD_of_ge _ _ (by omega)
  rw [hshr]
  cases hmsb : n.toBitVec.getLsbD 63 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hneg0 : (-(u64ToI64 (0 : U64))).toBitVec.getLsbD i = false := by
      change Nat.testBit 0 i = false; simp
    rw [hneg0, Bool.xor_false]
    by_cases hlt : i + 1 < 64
    · simp only [hlt, ↓reduceIte]
      rw [huBit (i + 1) hlt]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hmsb, Bool.xor_false]
    · simp only [hlt, ↓reduceIte]
      have hi63 : i = 63 := by omega
      subst hi63; exact hmsb.symm
  | true =>
    simp only [↓reduceIte]
    have hneg1 : (-(u64ToI64 (1 : U64))).toBitVec.getLsbD i = true := by
      change (BitVec.allOnes 64).getLsbD i = true
      rw [BitVec.getLsbD_allOnes]; simp [hi]
    rw [hneg1]
    by_cases hlt : i + 1 < 64
    · simp only [hlt, ↓reduceIte]
      rw [huBit (i + 1) hlt]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hmsb, Bool.xor_true, Bool.not_not]
    · simp only [hlt, ↓reduceIte]
      have hi63 : i = 63 := by omega
      subst hi63; exact hmsb.symm

theorem decodeZigzagAt_encodeZigzag_append (pref suff : Array U8) (n : I64) :
    decodeZigzagAt (pref ++ encodeZigzag n ++ suff) pref.size =
      some (n, pref.size + (encodeZigzag n).size) := by
  unfold decodeZigzagAt encodeZigzag
  rw [decodeUvarintAt_encodeUvarint_append]
  dsimp only
  rw [zigzagDecode_zigzagEncode]

-- Bit-width & bit-packing round-trip

private theorem bitWidthU64Aux_le (v : U64) : ∀ n, bitWidthU64Aux v n ≤ n
  | 0 => by simp [bitWidthU64Aux]
  | n + 1 => by
    unfold bitWidthU64Aux
    split
    · omega
    · have := bitWidthU64Aux_le v n; omega

private theorem bitWidthU64Aux_lt (v : U64) :
    ∀ n, n ≤ 64 → v.toNat < 2 ^ n → v.toNat < 2 ^ (bitWidthU64Aux v n)
  | 0, _, hv => by simpa [bitWidthU64Aux] using hv
  | n + 1, hn, hv => by
    unfold bitWidthU64Aux
    by_cases hnz : ((v >>> UInt64.ofNat n) != (0 : U64)) = true
    · simp only [hnz, ↓reduceIte]; exact hv
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
      have h0 : (v >>> UInt64.ofNat n) = (0 : U64) := by
        apply Classical.byContradiction; intro hne
        exact hnz (bne_iff_ne.mpr hne)
      have hdiv0 : v.toNat / 2 ^ n = 0 := by
        have h := congrArg UInt64.toNat h0
        rw [UInt64.toNat_shiftRight, ofNat_u64_toNat_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow] at h
        exact h
      have hlt : v.toNat < 2 ^ n := by
        by_cases hc : v.toNat < 2 ^ n
        · exact hc
        · have hge : 1 ≤ v.toNat / 2 ^ n := Nat.div_pos (by omega) (Nat.two_pow_pos n)
          omega
      exact bitWidthU64Aux_lt v n (by omega) hlt

private theorem bitWidthU64Aux_eq_of_lt (v : U64) (m : Nat) :
    ∀ n, m ≤ n → n ≤ 64 → v.toNat < 2 ^ m → bitWidthU64Aux v n = bitWidthU64Aux v m
  | 0, hmn, _, _ => by rw [show m = 0 by omega]
  | n + 1, hmn, hn, hv => by
    by_cases heq : m = n + 1
    · rw [heq]
    · have hmn' : m ≤ n := by omega
      rw [bitWidthU64Aux]
      have hsh0 : (v >>> UInt64.ofNat n) = (0 : U64) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_shiftRight, ofNat_u64_toNat_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hmn'
        exact Nat.div_eq_of_lt (by omega)
      simp only [hsh0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bitWidthU64Aux_eq_of_lt v m n hmn' (by omega) hv

private theorem bitWidthU64_spec (v : U64) :
    bitWidthU64 v ≤ 64 ∧ v.toNat < 2 ^ (bitWidthU64 v) :=
  ⟨bitWidthU64Aux_le v 64, bitWidthU64Aux_lt v 64 (Nat.le_refl _) (UInt64.toNat_lt v)⟩

private theorem bitWidthU64_u32 (v : U64) (hv : v.toNat < 2 ^ 32) :
    bitWidthU64 v ≤ 32 := by
  unfold bitWidthU64
  rw [bitWidthU64Aux_eq_of_lt v 32 64 (by decide) (by decide) hv]
  exact bitWidthU64Aux_le v 32

private theorem ofNat_u8_toNat_of_lt {n : Nat} (hn : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  change n % 256 = n
  exact Nat.mod_eq_of_lt hn

private theorem packByteBitsAux_testBit (deltas : Array U64) (w byteIdx : Nat) :
    ∀ n b, n ≤ 8 → b < 8 →
      Nat.testBit (packByteBitsAux deltas w byteIdx n).toNat b =
        (decide (b < n) &&
          if w = 0 then false
          else
            if hk : (8 * byteIdx + b) / w < deltas.size then
              Nat.testBit (deltas[(8 * byteIdx + b) / w]'hk).toNat ((8 * byteIdx + b) % w)
            else false)
  | 0, b, _, _ => by simp [packByteBitsAux]
  | n + 1, b, hn, hb => by
    unfold packByteBitsAux
    dsimp only
    have ih := packByteBitsAux_testBit deltas w byteIdx n b (by omega) hb
    have hbitPow : ((1 : U8) <<< UInt8.ofNat n).toNat = 2 ^ n := by
      rw [UInt8.toNat_shiftLeft, ofNat_u8_toNat_of_lt (by omega),
          Nat.mod_eq_of_lt (show n < 8 by omega), show (1 : U8).toNat = 1 from rfl,
          Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (show 2 ^ n < 256 from Nat.pow_lt_pow_right (a := 2) (by decide) (show n < 8 by omega))
    by_cases hbn : b = n
    · subst hbn
      have hprevF : Nat.testBit (packByteBitsAux deltas w byteIdx b).toNat b = false := by
        rw [ih]; simp
      cases hset : (if w = 0 then false else if hk : (8 * byteIdx + b) / w < deltas.size then Nat.testBit (deltas[(8 * byteIdx + b) / w]'hk).toNat ((8 * byteIdx + b) % w) else false) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hprevF, show b < b + 1 by omega, decide_true, Bool.true_and]
      | true =>
        simp only [↓reduceIte, UInt8.toNat_or, Nat.testBit_or, hprevF, Bool.false_or,
          hbitPow, Nat.testBit_two_pow_self, show b < b + 1 by omega, decide_true, Bool.true_and]
    · have hpowF : Nat.testBit ((1 : U8) <<< UInt8.ofNat n).toNat b = false := by
        rw [hbitPow, Nat.testBit_two_pow]; simp [Ne.symm hbn]
      have hltIff : decide (b < n + 1) = decide (b < n) := by
        by_cases hlt : b < n
        · simp [hlt, show b < n + 1 by omega]
        · simp [hlt, show ¬ (b < n + 1) by omega]
      cases hset : (if w = 0 then false else if hk : (8 * byteIdx + n) / w < deltas.size then Nat.testBit (deltas[(8 * byteIdx + n) / w]'hk).toNat ((8 * byteIdx + n) % w) else false) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih, hltIff]
      | true =>
        simp only [↓reduceIte, UInt8.toNat_or, Nat.testBit_or, hpowF, Bool.or_false]
        rw [ih, hltIff]

private theorem readBitsRef_packMiniblockBits (deltas : Array U64) (valsPerMini w k : Nat)
    (hw : w ≤ 64) (hvpm8 : valsPerMini % 8 = 0) (hsz : deltas.size ≤ valsPerMini)
    (hk : k < deltas.size) (hfit : (deltas[k]'hk).toNat < 2 ^ w) :
    readBitsRef (packMiniblockBits deltas valsPerMini w) (k * w) w = deltas[k]'hk := by
  unfold readBitsRef
  apply u64_eq_of_testBit
  intro j hj
  rw [readBitsRefAux_testBit _ _ w j hw hj]
  by_cases hjw : j < w
  · simp only [hjw, decide_true, Bool.true_and]
    unfold sliceBitAt byteOrZero packMiniblockBits
    have hbyteLt : (k * w + j) / 8 < (valsPerMini * w) / 8 := by
      have hmul : k * w + j < valsPerMini * w := by
        have h1 : (k + 1) * w ≤ valsPerMini * w := Nat.mul_le_mul_right w (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have h8 : 8 ∣ valsPerMini * w := by
        obtain ⟨q, hq⟩ : ∃ q, valsPerMini = 8 * q := ⟨valsPerMini / 8, by omega⟩
        exact ⟨q * w, by rw [hq, Nat.mul_assoc]⟩
      obtain ⟨t, ht⟩ := h8
      rw [ht, Nat.mul_div_cancel_left t (by decide)]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hszFn : (Array.ofFn (n := (valsPerMini * w) / 8) fun i => packMiniblockByte deltas w i.val).size =
        (valsPerMini * w) / 8 := Array.size_ofFn
    simp only [hszFn, hbyteLt, ↓reduceDIte, Array.getElem_ofFn]
    unfold packMiniblockByte
    rw [packByteBitsAux_testBit deltas w ((k * w + j) / 8) 8 ((k * w + j) % 8) (Nat.le_refl _) (Nat.mod_lt _ (by decide))]
    have hmod8 : (k * w + j) % 8 < 8 := Nat.mod_lt _ (by decide)
    have hwNe0 : w ≠ 0 := by omega
    have hrecon : 8 * ((k * w + j) / 8) + (k * w + j) % 8 = k * w + j := Nat.div_add_mod (k * w + j) 8
    have hdivW : (k * w + j) / w = k := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left j k (by omega), Nat.div_eq_of_lt hjw, Nat.zero_add]
    have hmodW : (k * w + j) % w = j := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjw]
    simp only [hmod8, decide_true, Bool.true_and, hwNe0, ↓reduceIte, hrecon, hdivW, hmodW, hk, ↓reduceDIte]
  · simp only [hjw, decide_false, Bool.false_and]
    exact (testBit_false_of_ge hfit (by omega)).symm

-- Step & delta cancellation

private theorem stepDelta_adjDelta (isI32 : Bool) (md prev cur : I64) :
    stepDelta isI32 (normalizeVal isI32 prev) md (adjDelta isI32 md prev cur) =
      normalizeVal isI32 cur := by
  cases isI32 with
  | false =>
    unfold stepDelta adjDelta normalizeVal
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcancel : i64ToU64 prev + (i64ToU64 md + ((i64ToU64 cur - i64ToU64 prev) - i64ToU64 md)) =
        i64ToU64 cur := by
      apply UInt64.eq_of_toBitVec_eq
      simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
      bv_omega
    rw [hcancel, u64ToI64_i64ToU64]
  | true =>
    unfold stepDelta adjDelta normalizeVal
    simp only [↓reduceIte]
    have hprev32 : i64ToU32 (i32ToI64 (i64ToI32 prev)) = i64ToU32 prev := by
      rw [← i32ToI64_u32ToI32_i64ToU32 prev, i64ToU32_i32ToI64_u32ToI32]
    have hu6432 : ∀ x : U32, u64ToU32 (u32ToU64 x) = x := by
      intro x; apply UInt32.toNat_inj.mp
      unfold u64ToU32 u32ToU64
      rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (UInt32.toNat_lt x)]
    rw [hprev32, hu6432]
    have hcancel : i64ToU32 prev + (i64ToU32 md + ((i64ToU32 cur - i64ToU32 prev) - i64ToU32 md)) =
        i64ToU32 cur := by
      apply UInt32.eq_of_toBitVec_eq
      simp only [UInt32.toBitVec_add, UInt32.toBitVec_sub]
      bv_omega
    rw [hcancel, i32ToI64_u32ToI32_i64ToU32]

-- Miniblock & block encoder–decoder agreement

private theorem extract_push_map (isI32 : Bool) (vals : Array I64) (i : Nat) (hi : i < vals.size) :
    ((vals.extract 0 i).map (normalizeVal isI32)).push (normalizeVal isI32 (vals[i]'hi)) =
    (vals.extract 0 (i + 1)).map (normalizeVal isI32) := by
  apply Array.ext
  · simp; omega
  · intro j hj1 hj2
    by_cases hlt : j < i
    · rw [Array.getElem_push_lt (by simp; omega), Array.getElem_map, Array.getElem_map,
          Array.getElem_extract, Array.getElem_extract]
    · have hjEq : j = i := by simp at hj1; omega
      subst j
      simp [Array.getElem_push, Array.getElem_extract]

private theorem collectMiniDeltasAux_size (isI32 : Bool) (md : I64) (vals : Array I64) (stop : Nat)
    (hstop : stop ≤ vals.size) :
    ∀ (rem i : Nat) (prev : I64) (acc : Array U64) (maxW : Nat),
      stop - i ≤ rem → i ≤ stop →
      (collectMiniDeltasAux isI32 md vals stop i prev acc maxW).2.1.size = acc.size + (stop - i) := by
  intro rem
  induction rem with
  | zero =>
    intro i prev acc maxW hrem hi
    have heq : i = stop := by omega
    subst heq; rw [collectMiniDeltasAux]; simp
  | succ r ih =>
    intro i prev acc maxW hrem hi
    by_cases hilt : i < stop
    · rw [collectMiniDeltasAux]
      simp only [hilt, show i < vals.size by omega, and_self, ↓reduceDIte]
      have hrec := ih (i + 1) (vals[i]'(by omega))
        (acc.push (adjDelta isI32 md prev (vals[i]'(by omega))))
        (max maxW (bitWidthU64 (adjDelta isI32 md prev (vals[i]'(by omega))))) (by omega) (by omega)
      simp at hrec; omega
    · have heq : i = stop := by omega
      subst heq; rw [collectMiniDeltasAux]; simp

private theorem collectMiniDeltasAux_spec (isI32 : Bool) (md : I64) (vals : Array I64) (stop : Nat)
    (hstop : stop ≤ vals.size) :
    ∀ (rem i : Nat) (prev : I64) (acc : Array U64) (maxW : Nat),
      stop - i ≤ rem →
      i ≤ stop →
      maxW ≤ (if isI32 then 32 else 64) →
      (∀ k (hk : k < acc.size), (acc[k]'hk).toNat < 2 ^ maxW) →
      let res := collectMiniDeltasAux isI32 md vals stop i prev acc maxW
      res.2.2 ≤ (if isI32 then 32 else 64) ∧
      (∀ k (hk : k < res.2.1.size), (res.2.1[k]'hk).toNat < 2 ^ res.2.2) ∧
      (∀ k (hk : k < acc.size) (hk' : k < res.2.1.size), res.2.1[k]'hk' = acc[k]'hk) ∧
      (∀ k (hk : k < stop - i) (hk' : acc.size + k < res.2.1.size),
        res.2.1[acc.size + k]'hk' =
          adjDelta isI32 md (if h0 : k = 0 then prev else vals[i + k - 1]'(by omega)) (vals[i + k]'(by omega))) ∧
      res.1 = (if h : i < stop then vals[stop - 1]'(by omega) else prev) := by
  intro rem
  induction rem with
  | zero =>
    intro i prev acc maxW hrem hi hmaxW hfit
    have heq : i = stop := by omega
    subst heq
    rw [collectMiniDeltasAux]
    simp only [Nat.lt_irrefl, false_and, ↓reduceDIte]
    exact ⟨hmaxW, hfit, fun _ _ _ => trivial, fun _ hk _ => absurd hk (by omega), by simp⟩
  | succ r ih =>
    intro i prev acc maxW hrem hi hmaxW hfit
    by_cases hilt : i < stop
    · have hiVal : i < vals.size := by omega
      rw [collectMiniDeltasAux]
      simp only [hilt, hiVal, and_self, ↓reduceDIte]
      let v := vals[i]'hiVal
      let adj := adjDelta isI32 md prev v
      let w := max maxW (bitWidthU64 adj)
      have hwBound : w ≤ (if isI32 then 32 else 64) := by
        have hbw : bitWidthU64 adj ≤ (if isI32 then 32 else 64) := by
          cases isI32 with
          | false => exact (bitWidthU64_spec adj).1
          | true =>
            apply bitWidthU64_u32
            dsimp only [adj, adjDelta]
            simp only [↓reduceIte]
            unfold u32ToU64
            rw [UInt32.toNat_toUInt64]
            exact UInt32.toNat_lt _
        exact Nat.max_le.mpr ⟨hmaxW, hbw⟩
      have hfit' : ∀ k (hk : k < (acc.push adj).size), ((acc.push adj)[k]'hk).toNat < 2 ^ w := by
        intro k hk
        by_cases hklt : k < acc.size
        · rw [Array.getElem_push_lt hklt]
          exact Nat.lt_of_lt_of_le (hfit k hklt) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
        · have hkEq : k = acc.size := by simp at hk; omega
          subst hkEq
          rw [Array.getElem_push_eq]
          exact Nat.lt_of_lt_of_le (bitWidthU64_spec adj).2 (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
      have hrec := ih (i + 1) v (acc.push adj) w (by omega) (by omega) hwBound hfit'
      obtain ⟨hwMax, hfitRes, hpref, hsuff, hprev⟩ := hrec
      refine ⟨hwMax, hfitRes, ?_, ?_, ?_⟩
      · intro k hk hk'
        rw [hpref k (by simp; omega) hk', Array.getElem_push_lt hk]
      · intro k hk hk'
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Nat.add_zero, ↓reduceDIte]
          rw [hpref acc.size (by simp) hk', Array.getElem_push_eq]
        · have hk1 : k - 1 < stop - (i + 1) := by omega
          have hidx : acc.size + k = (acc.push adj).size + (k - 1) := by simp; omega
          have hs := hsuff (k - 1) hk1 (by rw [← hidx]; exact hk')
          have heqGet : (collectMiniDeltasAux isI32 md vals stop (i + 1) v (acc.push adj) w).2.1[acc.size + k]'hk' =
              (collectMiniDeltasAux isI32 md vals stop (i + 1) v (acc.push adj) w).2.1[(acc.push adj).size + (k - 1)]'(by rw [← hidx]; exact hk') := by
            congr 1
          rw [heqGet, hs]
          by_cases hkEq1 : k = 1
          · subst hkEq1
            simp only [Nat.sub_self, ↓reduceDIte, show (1 : Nat) ≠ 0 by decide,
              show i + 1 - 1 = i by omega, Nat.add_zero]
            rfl
          · simp only [show k - 1 ≠ 0 by omega, ↓reduceDIte, hk0]
            congr 1 <;> (congr 1; omega)
      · rw [hprev]
        by_cases hlt1 : i + 1 < stop
        · simp [hlt1]
        · have hEq : i = stop - 1 := by omega
          simp [v, hEq]
    · have heq : i = stop := by omega
      subst heq
      rw [collectMiniDeltasAux]
      simp only [Nat.lt_irrefl, false_and, ↓reduceDIte]
      exact ⟨hmaxW, hfit, fun _ _ _ => trivial, fun _ hk _ => absurd hk (by omega), by simp⟩

private theorem decodeMiniAux_packMiniblockBits (isI32 : Bool) (md : I64) (vals : Array I64)
    (vpm w idx stop : Nat) (prev : I64) (deltas : Array U64)
    (hw : w ≤ 64) (hvpm8 : vpm % 8 = 0) (hstop : stop ≤ vals.size) (hidx : idx ≤ stop)
    (htake : stop - idx ≤ vpm) (hdsz : deltas.size = stop - idx)
    (hfit : ∀ k (hk : k < deltas.size), (deltas[k]'hk).toNat < 2 ^ w)
    (hdEq : ∀ k (hk : k < stop - idx) (hk' : k < deltas.size),
      deltas[k]'hk' =
        adjDelta isI32 md (if h0 : k = 0 then prev else vals[idx + k - 1]'(by omega)) (vals[idx + k]'(by omega))) :
    ∀ (rem k : Nat),
      (stop - idx) - k ≤ rem →
      (hk : k ≤ stop - idx) →
      decodeMiniAux isI32 md (packMiniblockBits deltas vpm w) w (stop - idx) k
        (normalizeVal isI32 (if h0 : k = 0 then prev else vals[idx + k - 1]'(by omega)))
        ((vals.extract 0 (idx + k)).map (normalizeVal isI32)) =
      (normalizeVal isI32 (if h : idx < stop then vals[stop - 1]'(by omega) else prev),
       (vals.extract 0 stop).map (normalizeVal isI32)) := by
  intro rem
  induction rem with
  | zero =>
    intro k hrem hk
    have hkEq : k = stop - idx := by omega
    subst hkEq
    rw [decodeMiniAux]
    simp only [Nat.lt_irrefl, ↓reduceIte, show idx + (stop - idx) = stop by omega]
    by_cases hlt : idx < stop
    · simp only [hlt, ↓reduceDIte, show stop - idx ≠ 0 by omega]
    · have heq : stop = idx := by omega
      subst heq; simp
  | succ r ih =>
    intro k hrem hk
    by_cases hklt : k < stop - idx
    · rw [decodeMiniAux]
      simp only [hklt, ↓reduceIte]
      have hkD : k < deltas.size := by omega
      have hrb := readBitsRef_packMiniblockBits deltas vpm w k hw hvpm8 (by omega) hkD (hfit k hkD)
      rw [hrb, hdEq k hklt hkD, stepDelta_adjDelta]
      have hpush := extract_push_map isI32 vals (idx + k) (by omega)
      rw [hpush, show idx + k + 1 = idx + (k + 1) by omega]
      have hrec := ih (k + 1) (by omega) (by omega)
      simp only [show k + 1 ≠ 0 by omega, ↓reduceDIte, show idx + (k + 1) - 1 = idx + k by omega] at hrec
      exact hrec
    · have hkEq : k = stop - idx := by omega
      subst hkEq
      rw [decodeMiniAux]
      simp only [Nat.lt_irrefl, ↓reduceIte, show idx + (stop - idx) = stop by omega]
      by_cases hlt : idx < stop
      · simp only [hlt, ↓reduceDIte, show stop - idx ≠ 0 by omega]
      · have heq : stop = idx := by omega
        subst heq; simp

private theorem readBitWidthsAux_append (pref bws suff : Array U8) (maxBw : Nat)
    (hb : ∀ i (hi : i < bws.size), (bws[i]'hi).toNat ≤ maxBw) :
    ∀ (rem m : Nat),
      bws.size - m ≤ rem →
      m ≤ bws.size →
      readBitWidthsAux (pref ++ bws ++ suff) pref.size bws.size maxBw m (bws.extract 0 m) = some bws := by
  intro rem
  induction rem with
  | zero =>
    intro m hrem hm
    have hmEq : m = bws.size := by omega
    subst hmEq
    rw [readBitWidthsAux]
    simp only [Nat.lt_irrefl, ↓reduceIte, Array.extract_eq_self_of_le (Nat.le_refl _)]
  | succ r ih =>
    intro m hrem hm
    by_cases hmlt : m < bws.size
    · rw [readBitWidthsAux]
      have hp : pref.size + m < (pref ++ bws ++ suff).size := by simp; omega
      simp only [hmlt, ↓reduceIte, hp, ↓reduceDIte]
      have hget := getElem_append_mid pref bws suff m hmlt hp
      rw [hget]
      have hnotGt : ¬ ((bws[m]'hmlt).toNat > maxBw) := by have := hb m hmlt; omega
      simp only [hnotGt, ↓reduceIte]
      have hpush : (bws.extract 0 m).push (bws[m]'hmlt) = bws.extract 0 (m + 1) := by
        apply Array.ext
        · simp [Nat.min_eq_left hmlt]
        · intro j hj1 hj2
          by_cases hlt : j < m
          · rw [Array.getElem_push_lt (by simp; omega), Array.getElem_extract, Array.getElem_extract]
          · have hjEq : j = m := by simp at hj1; omega
            subst j
            simp [Array.getElem_extract]
      rw [hpush]
      exact ih (m + 1) (by omega) (by omega)
    · have hmEq : m = bws.size := by omega
      subst hmEq
      rw [readBitWidthsAux]
      simp only [Nat.lt_irrefl, ↓reduceIte, Array.extract_eq_self_of_le (Nat.le_refl _)]

private theorem encodeBlockMinisAux_bws_mono (isI32 : Bool) (md : I64) (vals : Array I64)
    (vpm mc idx0 : Nat) :
    ∀ (rem m idx : Nat) (prev : I64) (bws pay : Array U8),
      mc - m ≤ rem →
      bws.size = m →
      (hm : idx0 < bws.size) →
      (h1 : idx0 < (encodeBlockMinisAux isI32 md vals vpm mc m idx prev bws pay).1.size) →
      (encodeBlockMinisAux isI32 md vals vpm mc m idx prev bws pay).1[idx0]'h1 = bws[idx0]'hm := by
  intro rem
  induction rem with
  | zero =>
    intro m idx prev bws pay hrem hbs hm h1
    by_cases hmlt : m < mc
    · omega
    · unfold encodeBlockMinisAux; simp [hmlt]
  | succ r ih =>
    intro m idx prev bws pay hrem hbs hm h1
    by_cases hmlt : m < mc
    · unfold encodeBlockMinisAux at h1 ⊢
      simp only [hmlt, ↓reduceIte] at h1 ⊢
      by_cases hdone : idx ≥ vals.size
      · simp only [hdone, ↓reduceIte] at h1 ⊢
        rw [ih (m + 1) idx prev (bws.push 0) pay (by omega) (by simp; omega) (by simp; omega) h1,
            Array.getElem_push_lt hm]
      · simp only [hdone, ↓reduceIte] at h1 ⊢
        let c := collectMiniDeltasAux isI32 md vals (min (idx + vpm) vals.size) idx prev #[] 0
        rw [ih (m + 1) (min (idx + vpm) vals.size) c.1 (bws.push (UInt8.ofNat c.2.2))
            (pay ++ packMiniblockBits c.2.1 vpm c.2.2) (by omega) (by simp; omega) (by simp; omega) h1,
            Array.getElem_push_lt hm]
    · unfold encodeBlockMinisAux; simp [hmlt]

private theorem encodeBlockMinisAux_spec (isI32 : Bool) (md : I64) (vals : Array I64)
    (vpm mc : Nat) (hvpm0 : 0 < vpm) (hvpm8 : vpm % 8 = 0) :
    ∀ (rem m idx : Nat) (prev : I64) (bws payload : Array U8),
      mc - m ≤ rem →
      m ≤ mc →
      idx ≤ vals.size →
      bws.size = m →
      (∀ i (hi : i < bws.size), (bws[i]'hi).toNat ≤ (if isI32 then 32 else 64)) →
      let res := encodeBlockMinisAux isI32 md vals vpm mc m idx prev bws payload
      res.1.size = mc ∧
      (∀ i (hi : i < res.1.size), (res.1[i]'hi).toNat ≤ (if isI32 then 32 else 64)) ∧
      (∃ extra : Array U8, res.2.1 = payload ++ extra) ∧
      res.2.2.1 = min (idx + (mc - m) * vpm) vals.size ∧
      (∀ (pref suff : Array U8) (extra : Array U8),
        res.2.1 = payload ++ extra →
        decodeBlockMinis (pref ++ extra ++ suff) isI32 vals.size vpm mc md res.1 m pref.size
          (normalizeVal isI32 prev) ((vals.extract 0 idx).map (normalizeVal isI32)) =
        some (pref.size + extra.size, normalizeVal isI32 res.2.2.2,
              (vals.extract 0 res.2.2.1).map (normalizeVal isI32))) := by
  intro rem
  induction rem with
  | zero =>
    intro m idx prev bws payload hrem hm hidx hbwsSz hbwsBd
    have hmEq : m = mc := by omega
    subst hmEq
    rw [encodeBlockMinisAux]
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    refine ⟨hbwsSz, hbwsBd, ⟨#[], by simp⟩, by omega, ?_⟩
    intro pref suff extra hex
    have hexEmpty : extra = #[] := by
      have h1 : payload ++ extra = payload ++ #[] := by simpa using hex.symm
      exact array_append_left_cancel h1
    subst hexEmpty
    rw [decodeBlockMinis]
    simp
  | succ r ih =>
    intro m idx prev bws payload hrem hm hidx hbwsSz hbwsBd
    by_cases hmlt : m < mc
    · rw [encodeBlockMinisAux]
      simp only [hmlt, ↓reduceIte]
      by_cases hdone : idx ≥ vals.size
      · have hidxEq : idx = vals.size := by omega
        subst hidxEq
        simp only [Nat.le_refl, ↓reduceIte]
        have hbwsBd' : ∀ i (hi : i < (bws.push (0 : U8)).size),
            ((bws.push (0 : U8))[i]'hi).toNat ≤ (if isI32 then 32 else 64) := by
          intro i hi
          by_cases hlt : i < bws.size
          · rw [Array.getElem_push_lt hlt]; exact hbwsBd i hlt
          · have hiEq : i = bws.size := by simp at hi; omega
            subst hiEq; rw [Array.getElem_push_eq]; cases isI32 <;> decide
        have hrec := ih (m + 1) vals.size prev (bws.push (0 : U8)) payload (by omega) (by omega)
          (Nat.le_refl _) (by simp; omega) hbwsBd'
        obtain ⟨hsz, hbd, ⟨extra, hex⟩, hnext, hdec⟩ := hrec
        refine ⟨hsz, hbd, ⟨extra, hex⟩, by rw [hnext]; omega, ?_⟩
        intro pref suff extra' hex'
        have hdecStep := hdec pref suff extra' hex'
        have hszAcc : ((vals.extract 0 vals.size).map (normalizeVal isI32)).size = vals.size := by simp
        have hexEmpty : extra' = #[] := by
          rw [decodeBlockMinis] at hdecStep
          by_cases hm1 : m + 1 < mc
          · simp only [hm1, ↓reduceIte, hszAcc, Nat.le_refl] at hdecStep
            injection hdecStep with hpeq
            have hszE : pref.size = pref.size + extra'.size := (Prod.mk.inj hpeq).1
            exact Array.eq_empty_of_size_eq_zero (by omega)
          · simp only [hm1, ↓reduceIte] at hdecStep
            injection hdecStep with hpeq
            have hszE : pref.size = pref.size + extra'.size := (Prod.mk.inj hpeq).1
            exact Array.eq_empty_of_size_eq_zero (by omega)
        subst hexEmpty
        rw [decodeBlockMinis]
        simp only [hmlt, ↓reduceIte, hszAcc, Nat.le_refl, Array.size_empty, Nat.add_zero]
        have hresPrev : normalizeVal isI32 (encodeBlockMinisAux isI32 md vals vpm mc (m + 1) vals.size prev (bws.push 0) payload).2.2.2 =
            normalizeVal isI32 prev := by
          rw [decodeBlockMinis] at hdecStep
          by_cases hm1 : m + 1 < mc
          · simp only [hm1, ↓reduceIte, hszAcc, Nat.le_refl] at hdecStep
            injection hdecStep with hpeq
            exact ((Prod.mk.inj (Prod.mk.inj hpeq).2).1).symm
          · simp only [hm1, ↓reduceIte] at hdecStep
            injection hdecStep with hpeq
            exact ((Prod.mk.inj (Prod.mk.inj hpeq).2).1).symm
        rw [hresPrev, hnext]
        simp [Nat.min_eq_right (Nat.le_add_right _ _)]
      · simp only [hdone, ↓reduceIte]
        let stop := min (idx + vpm) vals.size
        have hstopLe : stop ≤ vals.size := Nat.min_le_right _ _
        have hidxStop : idx ≤ stop := by dsimp [stop]; omega
        have hdsz0 : (collectMiniDeltasAux isI32 md vals stop idx prev #[] 0).2.1.size = stop - idx := by
          have h := collectMiniDeltasAux_size isI32 md vals stop hstopLe (stop - idx) idx prev #[] 0 (Nat.le_refl _) hidxStop
          simpa using h
        have hcoll := collectMiniDeltasAux_spec isI32 md vals stop hstopLe
          (stop - idx) idx prev #[] 0 (Nat.le_refl _) hidxStop (by cases isI32 <;> decide)
          (fun _ hk => by simp at hk)
        dsimp only at hcoll
        let prev' := (collectMiniDeltasAux isI32 md vals stop idx prev #[] 0).1
        let deltas := (collectMiniDeltasAux isI32 md vals stop idx prev #[] 0).2.1
        let w := (collectMiniDeltasAux isI32 md vals stop idx prev #[] 0).2.2
        obtain ⟨hwBd, hfit, _, hdEq, hprev'⟩ := hcoll
        simp only [Array.size_empty, Nat.zero_add] at hdEq
        let packed := packMiniblockBits deltas vpm w
        have hw64 : w ≤ 64 := by dsimp only [w]; cases isI32 <;> simp at hwBd <;> omega
        have hbwsBd' : ∀ i (hi : i < (bws.push (UInt8.ofNat w)).size),
            ((bws.push (UInt8.ofNat w))[i]'hi).toNat ≤ (if isI32 then 32 else 64) := by
          intro i hi
          by_cases hlt : i < bws.size
          · rw [Array.getElem_push_lt hlt]; exact hbwsBd i hlt
          · have hiEq : i = bws.size := by simp at hi; omega
            subst hiEq
            rw [Array.getElem_push_eq, ofNat_u8_toNat_of_lt (by omega)]
            exact hwBd
        have hrec := ih (m + 1) stop prev' (bws.push (UInt8.ofNat w)) (payload ++ packed)
          (by omega) (by omega) hstopLe (by simp; omega) hbwsBd'
        obtain ⟨hsz, hbd, ⟨extra2, hex2⟩, hnext, hdec2⟩ := hrec
        have hnextEq : min (stop + (mc - (m + 1)) * vpm) vals.size = min (idx + (mc - m) * vpm) vals.size := by
          dsimp only [stop]
          have hsub : (mc - m) * vpm = vpm + (mc - (m + 1)) * vpm := by
            rw [show mc - m = 1 + (mc - (m + 1)) by omega, Nat.add_mul, Nat.one_mul]
          rw [hsub]; omega
        have hmInBws : m < (encodeBlockMinisAux isI32 md vals vpm mc (m + 1) stop prev'
            (bws.push (UInt8.ofNat w)) (payload ++ packed)).1.size := by omega
        have hbwsElem : (encodeBlockMinisAux isI32 md vals vpm mc (m + 1) stop prev'
            (bws.push (UInt8.ofNat w)) (payload ++ packed)).1[m]'hmInBws =
            UInt8.ofNat w := by
          have hmPush : m < (bws.push (UInt8.ofNat w)).size := by simp; omega
          rw [encodeBlockMinisAux_bws_mono isI32 md vals vpm mc m (mc - (m + 1)) (m + 1) stop prev'
              (bws.push (UInt8.ofNat w)) (payload ++ packed) (Nat.le_refl _) (by simp; omega) hmPush hmInBws]
          have hmeq : m = bws.size := hbwsSz.symm
          subst hmeq
          exact Array.getElem_push_eq
        refine ⟨hsz, hbd, ⟨packed ++ extra2, by rw [hex2, Array.append_assoc]⟩, by rw [hnext, hnextEq], ?_⟩
        intro pref suff extra hex
        have hexEq : extra = packed ++ extra2 := by
          have h1 : payload ++ extra = payload ++ (packed ++ extra2) := by
            rw [← hex, hex2, Array.append_assoc]
          exact array_append_left_cancel h1
        subst hexEq
        rw [decodeBlockMinis]
        have hnotDoneAcc : ¬ (((vals.extract 0 idx).map (normalizeVal isI32)).size ≥ vals.size) := by
          simp; omega
        simp only [hmlt, ↓reduceIte, hnotDoneAcc]
        have hbwAt : (if hbw : m < (encodeBlockMinisAux isI32 md vals vpm mc (m + 1) stop prev'
            (bws.push (UInt8.ofNat w)) (payload ++ packed)).1.size
            then ((encodeBlockMinisAux isI32 md vals vpm mc (m + 1) stop prev'
              (bws.push (UInt8.ofNat w)) (payload ++ packed)).1[m]'hbw).toNat else 0) = w := by
          simp only [hmInBws, ↓reduceDIte, hbwsElem, ofNat_u8_toNat_of_lt (show w < 256 by omega)]
        change (let w0 := if hbw : m < (encodeBlockMinisAux isI32 md vals vpm mc (m + 1) stop prev'
            (bws.push (UInt8.ofNat w)) (payload ++ packed)).1.size
            then ((encodeBlockMinisAux isI32 md vals vpm mc (m + 1) stop prev'
              (bws.push (UInt8.ofNat w)) (payload ++ packed)).1[m]'hbw).toNat else 0
            let miniBytes := vpm * w0 / 8
            if pref.size + miniBytes > (pref ++ (packed ++ extra2) ++ suff).size then none
            else
              let mini := (pref ++ (packed ++ extra2) ++ suff).extract pref.size (pref.size + miniBytes)
              let take := min vpm (vals.size - ((vals.extract 0 idx).map (normalizeVal isI32)).size)
              let (cur', acc') := decodeMiniAux isI32 md mini w0 take 0 (normalizeVal isI32 prev)
                ((vals.extract 0 idx).map (normalizeVal isI32))
              decodeBlockMinis (pref ++ (packed ++ extra2) ++ suff) isI32 vals.size vpm mc md
                (encodeBlockMinisAux isI32 md vals vpm mc (m + 1) stop prev'
                  (bws.push (UInt8.ofNat w)) (payload ++ packed)).1
                (m + 1) (pref.size + miniBytes) cur' acc') = _
        dsimp only
        rw [hbwAt]
        have hpkSz : packed.size = (vpm * w) / 8 := Array.size_ofFn
        have hnotOob : ¬ (pref.size + (vpm * w) / 8 > (pref ++ (packed ++ extra2) ++ suff).size) := by
          simp [hpkSz]
        simp only [hnotOob, ↓reduceIte]
        have hAssoc : pref ++ (packed ++ extra2) ++ suff = pref ++ packed ++ (extra2 ++ suff) := by
          simp [Array.append_assoc]
        have hExt : (pref ++ (packed ++ extra2) ++ suff).extract pref.size (pref.size + (vpm * w) / 8) = packed := by
          rw [hAssoc, ← hpkSz]; exact extract_append_mid pref packed (extra2 ++ suff)
        rw [hExt]
        have htakeEq : min vpm (vals.size - ((vals.extract 0 idx).map (normalizeVal isI32)).size) = stop - idx := by
          simp [stop]; omega
        rw [htakeEq]
        have hmini := decodeMiniAux_packMiniblockBits isI32 md vals vpm w idx stop prev deltas
          hw64 hvpm8 hstopLe hidxStop (by dsimp [stop]; omega) hdsz0 hfit hdEq (stop - idx) 0 (Nat.le_refl _) (Nat.zero_le _)
        simp only [↓reduceDIte, Nat.add_zero] at hmini
        rw [hmini, ← hprev']
        have hAssoc2 : pref ++ (packed ++ extra2) ++ suff = (pref ++ packed) ++ extra2 ++ suff := by
          simp [Array.append_assoc]
        rw [hAssoc2, show pref.size + (vpm * w) / 8 = (pref ++ packed).size by simp [hpkSz]]
        have hrecDec := hdec2 (pref ++ packed) suff extra2 hex2
        rw [hrecDec]
        simp [Array.size_append, Nat.add_assoc]
        exact ⟨rfl, rfl⟩
    · have hmEq : m = mc := by omega
      subst hmEq
      rw [encodeBlockMinisAux]
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      refine ⟨hbwsSz, hbwsBd, ⟨#[], by simp⟩, by omega, ?_⟩
      intro pref suff extra hex
      have hexEmpty : extra = #[] := by
        have h1 : payload ++ extra = payload ++ #[] := by simpa using hex.symm
        exact array_append_left_cancel h1
      subst hexEmpty
      rw [decodeBlockMinis]; simp

private theorem encodeBlocksAux_spec (isI32 : Bool) (vals : Array I64) (bs vpm mc : Nat)
    (hpos : 0 < vpm) (hvpm8 : vpm % 8 = 0) (hmc0 : 0 < mc) (_hbs : bs = mc * vpm) :
    ∀ (rem idx : Nat) (prev : I64) (out : Array U8),
      vals.size - idx ≤ rem →
      idx ≤ vals.size →
      (∃ extra : Array U8, encodeBlocksAux isI32 vals bs vpm mc rem idx prev out = out ++ extra) ∧
      (∀ (suff : Array U8),
        decodeBlocksAux (encodeBlocksAux isI32 vals bs vpm mc rem idx prev out ++ suff)
          isI32 vals.size vpm mc rem out.size (normalizeVal isI32 prev)
          ((vals.extract 0 idx).map (normalizeVal isI32)) =
        some (vals.map (normalizeVal isI32), (encodeBlocksAux isI32 vals bs vpm mc rem idx prev out).size)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx prev out hrem hidx
    have hEq : idx = vals.size := by omega
    subst hEq
    refine ⟨⟨#[], by simp [encodeBlocksAux]⟩, ?_⟩
    intro suff
    rw [encodeBlocksAux, decodeBlocksAux]
    simp [Array.extract_eq_self_of_le (Nat.le_refl _)]
  | succ r ih =>
    intro idx prev out hrem hidx
    by_cases hdone : idx ≥ vals.size
    · have hEq : idx = vals.size := by omega
      subst hEq
      refine ⟨⟨#[], by simp [encodeBlocksAux]⟩, ?_⟩
      intro suff
      rw [encodeBlocksAux]
      simp only [Nat.le_refl, ↓reduceIte]
      rw [decodeBlocksAux]
      simp [Array.extract_eq_self_of_le (Nat.le_refl _)]
    · rw [encodeBlocksAux]
      simp only [hdone, ↓reduceIte]
      let stop := min (idx + bs) vals.size
      let md := blockMinDelta isI32 vals idx stop prev
      let emRes := encodeBlockMinisAux isI32 md vals vpm mc 0 idx prev #[] #[]
      have hem := encodeBlockMinisAux_spec isI32 md vals vpm mc hpos hvpm8 mc 0 idx prev #[] #[]
        (Nat.le_refl _) (Nat.zero_le _) hidx rfl (fun _ hi => by simp at hi)
      obtain ⟨hbwsSz, hbwsBd, ⟨payload, hpayEq⟩, hidx', hdecMinis⟩ := hem
      have hpaySimp : emRes.2.1 = payload := by simpa [emRes] using hpayEq
      have hstepPos : idx < emRes.2.2.1 := by
        have h1 : 1 ≤ mc * vpm := Nat.mul_pos hmc0 hpos
        rw [hidx']; simp; omega
      have hidx'Le : emRes.2.2.1 ≤ vals.size := by rw [hidx']; exact Nat.min_le_right _ _
      let out1 := out ++ encodeZigzag md ++ emRes.1 ++ emRes.2.1
      have hrec := ih emRes.2.2.1 emRes.2.2.2 out1 (by omega) hidx'Le
      obtain ⟨⟨extraRest, hexRest⟩, hdecRest⟩ := hrec
      refine ⟨⟨encodeZigzag md ++ emRes.1 ++ emRes.2.1 ++ extraRest, by
        rw [hexRest]; dsimp only [out1]; simp [Array.append_assoc]⟩, ?_⟩
      intro suff
      rw [decodeBlocksAux]
      have hnotDoneAcc : ¬ (((vals.extract 0 idx).map (normalizeVal isI32)).size ≥ vals.size) := by
        simp; omega
      simp only [hnotDoneAcc, ↓reduceIte]
      have hFullEq : encodeBlocksAux isI32 vals bs vpm mc r emRes.2.2.1 emRes.2.2.2 out1 ++ suff =
          out ++ encodeZigzag md ++ (emRes.1 ++ emRes.2.1 ++ extraRest ++ suff) := by
        rw [hexRest]; dsimp only [out1]; simp [Array.append_assoc]
      rw [hFullEq, decodeZigzagAt_encodeZigzag_append]
      dsimp only
      have hnotOobBw : ¬ (out.size + (encodeZigzag md).size + mc >
          (out ++ encodeZigzag md ++ (emRes.1 ++ emRes.2.1 ++ extraRest ++ suff)).size) := by
        have hszEm : emRes.1.size = mc := hbwsSz
        simp only [Array.size_append, hszEm]; omega
      simp only [hnotOobBw, ↓reduceIte]
      have hBwAssoc : out ++ encodeZigzag md ++ (emRes.1 ++ emRes.2.1 ++ extraRest ++ suff) =
          (out ++ encodeZigzag md) ++ emRes.1 ++ (emRes.2.1 ++ extraRest ++ suff) := by
        simp [Array.append_assoc]
      rw [hBwAssoc, show out.size + (encodeZigzag md).size = (out ++ encodeZigzag md).size by simp]
      have hrbw := readBitWidthsAux_append (out ++ encodeZigzag md) emRes.1 (emRes.2.1 ++ extraRest ++ suff)
        (if isI32 then 32 else 64) hbwsBd emRes.1.size 0 (Nat.le_refl _) (Nat.zero_le _)
      have hExt0 : emRes.1.extract 0 0 = #[] := by simp
      rw [hExt0, show emRes.1.size = mc from hbwsSz] at hrbw
      rw [hrbw]
      dsimp only
      have hPayAssoc : (out ++ encodeZigzag md) ++ emRes.1 ++ (emRes.2.1 ++ extraRest ++ suff) =
          (out ++ encodeZigzag md ++ emRes.1) ++ payload ++ (extraRest ++ suff) := by
        rw [hpaySimp]; simp [Array.append_assoc]
      rw [hPayAssoc, show (out ++ encodeZigzag md).size + mc = (out ++ encodeZigzag md ++ emRes.1).size by
        have hszEm : emRes.1.size = mc := hbwsSz; simp [hszEm, Nat.add_assoc]]
      have hdm := hdecMinis (out ++ encodeZigzag md ++ emRes.1) (extraRest ++ suff) payload hpayEq
      rw [hdm]
      dsimp only
      have hBackEq : (out ++ encodeZigzag md ++ emRes.1) ++ payload ++ (extraRest ++ suff) =
          encodeBlocksAux isI32 vals bs vpm mc r emRes.2.2.1 emRes.2.2.2 out1 ++ suff := by
        rw [hexRest, ← hpaySimp]; dsimp only [out1]; simp [Array.append_assoc]
      rw [hBackEq, show (out ++ encodeZigzag md ++ emRes.1).size + payload.size = out1.size by
        dsimp only [out1]; rw [hpaySimp]; simp [Array.size_append, Nat.add_assoc]]
      exact hdecRest suff

/-- Pure reference encoder–decoder round-trip for `DELTA_BINARY_PACKED` (both `i32` and `i64`),
including exact consumed byte length with arbitrary trailing `suffix` bytes. -/
theorem decodeDeltaRef_encodeDeltaRef_append
    (blockSize miniCount : Nat) (isI32 : Bool) (vals : Array I64) (suff : Array U8)
    (hp : validDeltaParams blockSize miniCount)
    (hvalsLen : vals.size ≤ i64MaxInt.toNat) :
    decodeDeltaRef (encodeDeltaRef blockSize miniCount isI32 vals ++ suff) 0 vals.size isI32 =
      some (vals.map (normalizeVal isI32), (encodeDeltaRef blockSize miniCount isI32 vals).size) := by
  obtain ⟨hbs0, hmc0, hmc1024, hdiv, hvpm0, hvpm8, hbsMax, _⟩ := hp
  have hi64MaxNat : i64MaxInt.toNat = 2^63 - 1 := by decide
  have hbs64 : blockSize < 2^64 := by omega
  have hmc64 : miniCount < 2^64 := by omega
  have hvs64 : vals.size < 2^64 := by omega
  unfold encodeDeltaRef decodeDeltaRef
  dsimp only
  let firstVal : I64 := if h : 0 < vals.size then vals[0]'h else (0 : I64)
  let e1 := encodeUvarint (UInt64.ofNat blockSize)
  let e2 := encodeUvarint (UInt64.ofNat miniCount)
  let e3 := encodeUvarint (UInt64.ofNat vals.size)
  let e4 := encodeZigzag firstVal
  let hdr := e1 ++ e2 ++ e3 ++ e4
  have hbodyExtra : ∃ bodyTail : Array U8,
      (if 0 < vals.size then
        encodeBlocksAux isI32 vals blockSize (blockSize / miniCount) miniCount vals.size 1 (normalizeVal isI32 firstVal) hdr
      else hdr) = hdr ++ bodyTail := by
    by_cases hv0 : 0 < vals.size
    · simp only [hv0, ↓reduceIte]
      have hbsEq : blockSize = miniCount * (blockSize / miniCount) := by
        have := Nat.div_add_mod blockSize miniCount; rw [hdiv, Nat.add_zero] at this; omega
      exact (encodeBlocksAux_spec isI32 vals blockSize (blockSize / miniCount) miniCount
        hvpm0 hvpm8 hmc0 hbsEq vals.size 1 (normalizeVal isI32 firstVal) hdr (by omega) (by omega)).1
    · simp only [hv0, ↓reduceIte]; exact ⟨#[], by simp⟩
  obtain ⟨bodyTail, hbodyEq⟩ := hbodyExtra
  have hFullHdr :
      (if 0 < vals.size then
        encodeBlocksAux isI32 vals blockSize (blockSize / miniCount) miniCount vals.size 1 (normalizeVal isI32 firstVal) hdr
      else hdr) ++ suff =
      #[] ++ e1 ++ (e2 ++ e3 ++ e4 ++ bodyTail ++ suff) := by
    rw [hbodyEq]; dsimp only [hdr]; simp [Array.append_assoc]
  rw [hFullHdr]
  have hd1 := decodeUvarintAt_encodeUvarint_append #[] (e2 ++ e3 ++ e4 ++ bodyTail ++ suff) (UInt64.ofNat blockSize)
  simp only [Array.size_empty, Nat.zero_add] at hd1
  rw [hd1]; dsimp only
  have h2Assoc : #[] ++ e1 ++ (e2 ++ e3 ++ e4 ++ bodyTail ++ suff) = e1 ++ e2 ++ (e3 ++ e4 ++ bodyTail ++ suff) := by
    simp [Array.append_assoc]
  rw [h2Assoc, decodeUvarintAt_encodeUvarint_append]; dsimp only
  have h3Assoc : e1 ++ e2 ++ (e3 ++ e4 ++ bodyTail ++ suff) = (e1 ++ e2) ++ e3 ++ (e4 ++ bodyTail ++ suff) := by
    simp [Array.append_assoc]
  rw [h3Assoc, show e1.size + e2.size = (e1 ++ e2).size by simp, decodeUvarintAt_encodeUvarint_append]; dsimp only
  have h4Assoc : (e1 ++ e2) ++ e3 ++ (e4 ++ bodyTail ++ suff) = (e1 ++ e2 ++ e3) ++ e4 ++ (bodyTail ++ suff) := by
    simp [Array.append_assoc]
  rw [h4Assoc, show (e1 ++ e2).size + e3.size = (e1 ++ e2 ++ e3).size by simp [Nat.add_assoc],
      decodeZigzagAt_encodeZigzag_append]; dsimp only
  have hbsU : (UInt64.ofNat blockSize).toNat = blockSize := ofNat_u64_toNat_of_lt hbs64
  have hmcU : (UInt64.ofNat miniCount).toNat = miniCount := ofNat_u64_toNat_of_lt hmc64
  have hvsU : (UInt64.ofNat vals.size).toNat = vals.size := ofNat_u64_toNat_of_lt hvs64
  have hhdrOk : ((UInt64.ofNat blockSize == (0 : U64)) || (UInt64.ofNat miniCount == (0 : U64)) ||
      decide (UInt64.ofNat miniCount > (1024 : U64))) = false := by
    have h1 : (UInt64.ofNat blockSize == (0 : U64)) = false := by
      apply beq_eq_false_iff_ne.mpr; intro h; have := congrArg UInt64.toNat h; rw [hbsU] at this; exact absurd this (by show blockSize ≠ 0; omega)
    have h2 : (UInt64.ofNat miniCount == (0 : U64)) = false := by
      apply beq_eq_false_iff_ne.mpr; intro h; have := congrArg UInt64.toNat h; rw [hmcU] at this; exact absurd this (by show miniCount ≠ 0; omega)
    have h3 : decide (UInt64.ofNat miniCount > (1024 : U64)) = false := by
      apply decide_eq_false; rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hmcU]; show ¬ (1024 < miniCount); omega
    rw [h1, h2, h3]; rfl
  simp only [hhdrOk, Bool.false_eq_true, ↓reduceIte, hbsU, hmcU]
  have htotEq : (u64ToI64 (UInt64.ofNat vals.size)).toInt = (vals.size : Int) := by
    rw [u64ToI64_toInt_of_le (by rw [hvsU]; exact hvalsLen), hvsU]
  have hcond2 : (decide (blockSize % miniCount ≠ 0) ||
      decide ((u64ToI64 (UInt64.ofNat vals.size)).toInt ≠ (vals.size : Int))) = false := by
    simp [hdiv, htotEq]
  have hcond3 : ((blockSize / miniCount == 0) || decide (blockSize / miniCount % 8 ≠ 0)) = false := by
    have h1 : (blockSize / miniCount == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h2 : decide (blockSize / miniCount % 8 ≠ 0) = false := decide_eq_false (by omega)
    rw [h1, h2]; rfl
  simp only [hcond2, hcond3, Bool.false_eq_true, ↓reduceIte]
  have hhdrSz : (e1 ++ e2 ++ e3).size + e4.size = hdr.size := by
    dsimp only [hdr]; simp [Array.size_append, Nat.add_assoc]
  rw [hhdrSz]
  by_cases hv0 : vals.size = 0
  · have hEmpty : vals = #[] := Array.eq_empty_of_size_eq_zero hv0
    subst hEmpty
    simp [hdr, e1, e2, e3, e4, firstVal]
  · have hvPos : 0 < vals.size := Nat.pos_of_ne_zero hv0
    have hneq0 : (vals.size == 0) = false := beq_eq_false_iff_ne.mpr hv0
    simp only [hneq0, Bool.false_eq_true, ↓reduceIte]
    have hBack : (e1 ++ e2 ++ e3) ++ e4 ++ (bodyTail ++ suff) =
        encodeBlocksAux isI32 vals blockSize (blockSize / miniCount) miniCount vals.size 1
          (normalizeVal isI32 firstVal) hdr ++ suff := by
      have h1 : encodeBlocksAux isI32 vals blockSize (blockSize / miniCount) miniCount vals.size 1
          (normalizeVal isI32 firstVal) hdr = hdr ++ bodyTail := by
        simpa [hvPos] using hbodyEq
      rw [h1]; dsimp only [hdr]; simp [Array.append_assoc]
    rw [hBack]
    have hnorm0 : normalizeVal isI32 firstVal = normalizeVal isI32 (normalizeVal isI32 firstVal) := by
      cases isI32 with
      | false => rfl
      | true =>
        unfold normalizeVal
        simp only [↓reduceIte, ← i32ToI64_u32ToI32_i64ToU32, i64ToU32_i32ToI64_u32ToI32]
    have harr1 : #[normalizeVal isI32 firstVal] = (vals.extract 0 1).map (normalizeVal isI32) := by
      apply Array.ext
      · simp; omega
      · intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi1; omega
        subst hi0
        simp [firstVal, hvPos, Array.getElem_extract]
    rw [harr1]
    have hbsEq : blockSize = miniCount * (blockSize / miniCount) := by
      have := Nat.div_add_mod blockSize miniCount; rw [hdiv, Nat.add_zero] at this; omega
    have hspec := (encodeBlocksAux_spec isI32 vals blockSize (blockSize / miniCount) miniCount
      hvpm0 hvpm8 hmc0 hbsEq vals.size 1 (normalizeVal isI32 firstVal) hdr (by omega) (by omega)).2 suff
    rw [← hnorm0] at hspec
    rw [hspec]
    congr 1
    simp [hvPos, hdr, e1, e2, e3, e4, firstVal]

private theorem safeHeaderRange_encodeDeltaRef
    (blockSize miniCount : Nat) (isI32 : Bool) (vals : Array I64) (suff : Array U8)
    (hp : validDeltaParams blockSize miniCount)
    (hbuf : (encodeDeltaRef blockSize miniCount isI32 vals ++ suff).size +
      ((blockSize / miniCount) * 64) / 8 + 1024 ≤ i64MaxInt.toNat) :
    safeHeaderRange (encodeDeltaRef blockSize miniCount isI32 vals ++ suff) 0 isI32 := by
  obtain ⟨hbs0, hmc0, hmc1024, hdiv, hvpm0, hvpm8, hbsMax, hvpmMul⟩ := hp
  have hi64MaxNat : i64MaxInt.toNat = 2^63 - 1 := by decide
  unfold safeHeaderRange encodeDeltaRef
  dsimp only
  let firstVal : I64 := if h : 0 < vals.size then vals[0]'h else (0 : I64)
  let e1 := encodeUvarint (UInt64.ofNat blockSize)
  let e2 := encodeUvarint (UInt64.ofNat miniCount)
  let e3 := encodeUvarint (UInt64.ofNat vals.size)
  let e4 := encodeZigzag firstVal
  let hdr := e1 ++ e2 ++ e3 ++ e4
  have hbodyExtra : ∃ bodyTail : Array U8,
      (if 0 < vals.size then
        encodeBlocksAux isI32 vals blockSize (blockSize / miniCount) miniCount vals.size 1 (normalizeVal isI32 firstVal) hdr
      else hdr) = hdr ++ bodyTail := by
    by_cases hv0 : 0 < vals.size
    · simp only [hv0, ↓reduceIte]
      have hbsEq : blockSize = miniCount * (blockSize / miniCount) := by
        have := Nat.div_add_mod blockSize miniCount; rw [hdiv, Nat.add_zero] at this; omega
      exact (encodeBlocksAux_spec isI32 vals blockSize (blockSize / miniCount) miniCount
        hvpm0 hvpm8 hmc0 hbsEq vals.size 1 (normalizeVal isI32 firstVal) hdr (by omega) (by omega)).1
    · simp only [hv0, ↓reduceIte]; exact ⟨#[], by simp⟩
  obtain ⟨bodyTail, hbodyEq⟩ := hbodyExtra
  have h1 : (if 0 < vals.size then
        encodeBlocksAux isI32 vals blockSize (blockSize / miniCount) miniCount vals.size 1 (normalizeVal isI32 firstVal) hdr
      else hdr) ++ suff = #[] ++ e1 ++ (e2 ++ e3 ++ e4 ++ bodyTail ++ suff) := by
    rw [hbodyEq]; dsimp only [hdr]; simp [Array.append_assoc]
  have h2 : #[] ++ e1 ++ (e2 ++ e3 ++ e4 ++ bodyTail ++ suff) =
      e1 ++ e2 ++ (e3 ++ e4 ++ bodyTail ++ suff) := by
    simp [Array.append_assoc]
  rw [h1]
  have hd1 := decodeUvarintAt_encodeUvarint_append #[] (e2 ++ e3 ++ e4 ++ bodyTail ++ suff) (UInt64.ofNat blockSize)
  simp only [Array.size_empty, Nat.zero_add] at hd1
  rw [hd1]; dsimp only
  rw [h2, decodeUvarintAt_encodeUvarint_append]; dsimp only
  have hbsU : (UInt64.ofNat blockSize).toNat = blockSize := ofNat_u64_toNat_of_lt (by omega)
  have hmcU : (UInt64.ofNat miniCount).toNat = miniCount := ofNat_u64_toNat_of_lt (by omega)
  rw [hbsU, hmcU]
  refine ⟨hbsMax, fun _ => ?_⟩
  have hszEq : (e1 ++ e2 ++ (e3 ++ e4 ++ bodyTail ++ suff)).size =
      (encodeDeltaRef blockSize miniCount isI32 vals ++ suff).size := by
    rw [← h2, ← h1]; rfl
  rw [hszEq]
  cases isI32 with
  | false => exact ⟨hvpmMul, hbuf⟩
  | true =>
    simp only [↓reduceIte]
    have hmul32 : (blockSize / miniCount) * 32 ≤ (blockSize / miniCount) * 64 :=
      Nat.mul_le_mul_left _ (by decide)
    have hdiv32 : ((blockSize / miniCount) * 32) / 8 ≤ ((blockSize / miniCount) * 64) / 8 :=
      Nat.div_le_div_right hmul32
    exact ⟨by omega, by omega⟩

/-- Theorem 3 (Full 64-bit Encoder–Decoder Round-Trip on Unmodified `decode_delta_binary_packed_raw`):
For ANY array `vals : Array I64`, ANY valid Parquet geometry (`blockSize`, `miniCount`),
and ANY trailing bytes `suffix`, encoding with `encodeDeltaRef` and running unmodified
TinyQuery `decode_delta_binary_packed_raw` (`is_i32 = false`) succeeds without UB,
recovers every `vals[i]` bit-for-bit into `out[i]`, advances `pos^` to the exact encoded
byte length, frees the `[1024]u8` scratch array, and leaves `out[vals.size..]` and all
unrelated heap allocations untouched. -/
theorem decode_delta_roundtrip_i64
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (blockSize miniCount : Nat) (vals : Array I64) (suff : Array U8)
    (pos : Ptr) (out : Ptr × I64)
    (hp : validDeltaParams blockSize miniCount)
    (hinv : deltaHeapInv h stackBase pos out (0 : I64))
    (hvalsOut : (vals.size : Int) ≤ out.2.toInt)
    (hbuf : (encodeDeltaRef blockSize miniCount false vals ++ suff).size +
      ((blockSize / miniCount) * 64) / 8 + 1024 ≤ i64MaxInt.toNat)
    (hfuel : vals.size < fuel) :
    ∃ h',
      decode_delta_binary_packed_raw fuel h stackBase
        (encodeDeltaRef blockSize miniCount false vals ++ suff) pos
        (Int64.ofInt (vals.size : Int)) false out = .ok (true, h') ∧
      readI64LE h' pos = .ok (Int64.ofInt ((encodeDeltaRef blockSize miniCount false vals).size : Int)) ∧
      (∀ i : Nat, (hi : i < vals.size) →
        readSliceI64LE h' out.1 out.2 (Int64.ofInt (i : Int)) = .ok (vals[i]'hi)) ∧
      (∀ j : Nat, vals.size ≤ j → (j : Int) < out.2.toInt →
        readSliceI64LE h' out.1 out.2 (Int64.ofInt (j : Int)) =
        readSliceI64LE h out.1 out.2 (Int64.ofInt (j : Int))) ∧
      h' stackBase = none ∧
      (∀ k, k ≠ pos.alloc → k ≠ out.1.alloc → h' k = h k) := by
  have hi64MaxNat : i64MaxInt.toNat = 2^63 - 1 := by decide
  have hvalsMax : vals.size ≤ i64MaxInt.toNat := by
    have := (int64_toInt_mem out.2).2; unfold i64MaxInt at this; omega
  have hwantI : (Int64.ofInt (vals.size : Int)).toInt = (vals.size : Int) :=
    i64_ofInt_nonneg (Int.natCast_nonneg _) (by unfold i64MaxInt; omega)
  have hwantNat : (Int64.ofInt (vals.size : Int)).toInt.toNat = vals.size := by
    rw [hwantI]; exact Int.toNat_natCast vals.size
  have hsize : ((encodeDeltaRef blockSize miniCount false vals ++ suff).size : Int) ≤ i64MaxInt := by
    unfold i64MaxInt; omega
  have hsafe := safeHeaderRange_encodeDeltaRef blockSize miniCount false vals suff hp hbuf
  have hmain := (decode_delta_eq_ref fuel h stackBase
    (encodeDeltaRef blockSize miniCount false vals ++ suff) pos
    (Int64.ofInt (vals.size : Int)) false out (0 : I64)
    hsize hinv (by decide) (by show (0 : Int) ≤ _; omega)
    (by rw [hwantI]; omega) (by rw [hwantI]; exact hvalsOut)
    (by simpa using hsafe) (by rw [hwantNat]; exact hfuel)).2
  have hrt := decodeDeltaRef_encodeDeltaRef_append blockSize miniCount false vals suff hp hvalsMax
  have hpos0Nat : (0 : I64).toInt.toNat = 0 := rfl
  rw [hpos0Nat, hwantNat] at hmain
  obtain ⟨h', hrun, _, hpos', hmatch', htail', hstk', hfr'⟩ := hmain _ _ hrt
  refine ⟨h', hrun, hpos', ?_, htail', hstk', hfr'⟩
  intro i hi
  have hm := hmatch' i (by simp; exact hi)
  simpa [normalizeVal] using hm

/-- Theorem 4 (Full 32-bit Sign-Extended Encoder–Decoder Round-Trip on Unmodified
`decode_delta_binary_packed_raw`):
Identical round-trip guarantee with `is_i32 = true`, recovering the exact sign-extended
32-bit value `normalizeVal true vals[i] = i32ToI64 (i64ToI32 vals[i])` for every `i < vals.size`. -/
theorem decode_delta_roundtrip_i32
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (blockSize miniCount : Nat) (vals : Array I64) (suff : Array U8)
    (pos : Ptr) (out : Ptr × I64)
    (hp : validDeltaParams blockSize miniCount)
    (hinv : deltaHeapInv h stackBase pos out (0 : I64))
    (hvalsOut : (vals.size : Int) ≤ out.2.toInt)
    (hbuf : (encodeDeltaRef blockSize miniCount true vals ++ suff).size +
      ((blockSize / miniCount) * 64) / 8 + 1024 ≤ i64MaxInt.toNat)
    (hfuel : vals.size < fuel) :
    ∃ h',
      decode_delta_binary_packed_raw fuel h stackBase
        (encodeDeltaRef blockSize miniCount true vals ++ suff) pos
        (Int64.ofInt (vals.size : Int)) true out = .ok (true, h') ∧
      readI64LE h' pos = .ok (Int64.ofInt ((encodeDeltaRef blockSize miniCount true vals).size : Int)) ∧
      (∀ i : Nat, (hi : i < vals.size) →
        readSliceI64LE h' out.1 out.2 (Int64.ofInt (i : Int)) = .ok (normalizeVal true (vals[i]'hi))) ∧
      (∀ j : Nat, vals.size ≤ j → (j : Int) < out.2.toInt →
        readSliceI64LE h' out.1 out.2 (Int64.ofInt (j : Int)) =
        readSliceI64LE h out.1 out.2 (Int64.ofInt (j : Int))) ∧
      h' stackBase = none ∧
      (∀ k, k ≠ pos.alloc → k ≠ out.1.alloc → h' k = h k) := by
  have hi64MaxNat : i64MaxInt.toNat = 2^63 - 1 := by decide
  have hvalsMax : vals.size ≤ i64MaxInt.toNat := by
    have := (int64_toInt_mem out.2).2; unfold i64MaxInt at this; omega
  have hwantI : (Int64.ofInt (vals.size : Int)).toInt = (vals.size : Int) :=
    i64_ofInt_nonneg (Int.natCast_nonneg _) (by unfold i64MaxInt; omega)
  have hwantNat : (Int64.ofInt (vals.size : Int)).toInt.toNat = vals.size := by
    rw [hwantI]; exact Int.toNat_natCast vals.size
  have hsize : ((encodeDeltaRef blockSize miniCount true vals ++ suff).size : Int) ≤ i64MaxInt := by
    unfold i64MaxInt; omega
  have hsafe := safeHeaderRange_encodeDeltaRef blockSize miniCount true vals suff hp hbuf
  have hmain := (decode_delta_eq_ref fuel h stackBase
    (encodeDeltaRef blockSize miniCount true vals ++ suff) pos
    (Int64.ofInt (vals.size : Int)) true out (0 : I64)
    hsize hinv (by decide) (by show (0 : Int) ≤ _; omega)
    (by rw [hwantI]; omega) (by rw [hwantI]; exact hvalsOut)
    (by simpa using hsafe) (by rw [hwantNat]; exact hfuel)).2
  have hrt := decodeDeltaRef_encodeDeltaRef_append blockSize miniCount true vals suff hp hvalsMax
  have hpos0Nat : (0 : I64).toInt.toNat = 0 := rfl
  rw [hpos0Nat, hwantNat] at hmain
  obtain ⟨h', hrun, _, hpos', hmatch', htail', hstk', hfr'⟩ := hmain _ _ hrt
  refine ⟨h', hrun, hpos', ?_, htail', hstk', hfr'⟩
  intro i hi
  have hm := hmatch' i (by simp; exact hi)
  simpa using hm

-- ============================================================
-- Part D: `is_i32` Wraparound & Machine-Checked Bug Counterexamples
--         for Unmodified TinyQuery `encodings.odin`
-- ============================================================

private theorem result_bind_ub {α β : Type} (m : String) (f : α → Result β) :
    (Result.ub m >>= f) = .ub m := rfl

private theorem decodeUvarintAt_of_split {data pref suff : Array U8} {pos nextPos : Nat} {v : U64}
    (heq : data = pref ++ encodeUvarint v ++ suff) (hpos : pos = pref.size)
    (hnext : nextPos = pref.size + (encodeUvarint v).size) :
    decodeUvarintAt data pos = some (v, nextPos) := by
  subst hpos hnext; rw [heq]; exact decodeUvarintAt_encodeUvarint_append pref suff v

private theorem decodeZigzagAt_of_split {data pref suff : Array U8} {pos nextPos : Nat} {n : I64}
    (heq : data = pref ++ encodeZigzag n ++ suff) (hpos : pos = pref.size)
    (hnext : nextPos = pref.size + (encodeZigzag n).size) :
    decodeZigzagAt data pos = some (n, nextPos) := by
  subst hpos hnext; rw [heq]; exact decodeZigzagAt_encodeZigzag_append pref suff n

private theorem read_uvarint_at_of_split {h : SepHeap} {data pref suff : Array U8}
    {posPtr : Ptr} {p : I64} {nextPos : Nat} {v : U64}
    (hsize : (data.size : Int) ≤ i64MaxInt)
    (hpos : readI64LE h posPtr = .ok p)
    (hp0 : 0 ≤ p.toInt) (hpLe : p.toInt ≤ (data.size : Int))
    (heq : data = pref ++ encodeUvarint v ++ suff)
    (hpEq : p.toInt.toNat = pref.size)
    (hnext : nextPos = pref.size + (encodeUvarint v).size) :
    ∃ h',
      read_uvarint_at h data posPtr = .ok ((v, true), h') ∧
      readI64LE h' posPtr = .ok (Int64.ofInt (nextPos : Int)) ∧
      (∀ k, k ≠ posPtr.alloc → h' k = h k) := by
  have hr := (read_uvarint_at_eq_ref hsize hpos hp0 hpLe).2
  have hd := decodeUvarintAt_of_split heq hpEq hnext
  exact hr v nextPos hd

private theorem read_zigzag_at_of_split {h : SepHeap} {data pref suff : Array U8}
    {posPtr : Ptr} {p : I64} {nextPos : Nat} {n : I64}
    (hsize : (data.size : Int) ≤ i64MaxInt)
    (hpos : readI64LE h posPtr = .ok p)
    (hp0 : 0 ≤ p.toInt) (hpLe : p.toInt ≤ (data.size : Int))
    (heq : data = pref ++ encodeZigzag n ++ suff)
    (hpEq : p.toInt.toNat = pref.size)
    (hnext : nextPos = pref.size + (encodeZigzag n).size) :
    ∃ h',
      read_zigzag_at h data posPtr = .ok ((n, true), h') ∧
      readI64LE h' posPtr = .ok (Int64.ofInt (nextPos : Int)) ∧
      (∀ k, k ≠ posPtr.alloc → h' k = h k) := by
  have hr := (read_zigzag_at_eq_ref hsize hpos hp0 hpLe).2
  have hd := decodeZigzagAt_of_split heq hpEq hnext
  exact hr n nextPos hd

/-- Theorem 5 (`is_i32` Wraparound vs 64-bit Exact Accumulation):
On the concrete 10-byte stream `i32WraparoundStream` (`first_val = 2147483647`,
`min_delta = 1`, `bw = 0`), unmodified `decode_delta_binary_packed_raw` produces
`[2147483647, -2147483648]` when `is_i32 = true` (32-bit two's-complement wraparound
and sign-extension) and `[2147483647, 2147483648]` when `is_i32 = false`. -/
theorem decode_delta_i32_wraparound_vs_i64
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (pos : Ptr) (out : Ptr × I64)
    (hinv : deltaHeapInv h stackBase pos out (0 : I64))
    (hout2 : (2 : Int) ≤ out.2.toInt)
    (hfuel : 2 < fuel) :
    (∃ h32,
      decode_delta_binary_packed_raw fuel h stackBase i32WraparoundStream pos (2 : I64) true out = .ok (true, h32) ∧
      readSliceI64LE h32 out.1 out.2 (0 : I64) = .ok (2147483647 : I64) ∧
      readSliceI64LE h32 out.1 out.2 (1 : I64) = .ok (-2147483648 : I64) ∧
      readI64LE h32 pos = .ok (10 : I64)) ∧
    (∃ h64,
      decode_delta_binary_packed_raw fuel h stackBase i32WraparoundStream pos (2 : I64) false out = .ok (true, h64) ∧
      readSliceI64LE h64 out.1 out.2 (0 : I64) = .ok (2147483647 : I64) ∧
      readSliceI64LE h64 out.1 out.2 (1 : I64) = .ok (2147483648 : I64) ∧
      readI64LE h64 pos = .ok (10 : I64)) := by
  have hsz : (i32WraparoundStream.size : Int) ≤ i64MaxInt := by decide
  have hd1 : decodeUvarintAt i32WraparoundStream 0 = some ((8 : U64), 1) :=
    decodeUvarintAt_of_split (pref := #[]) (suff := #[1, 2, 254, 255, 255, 255, 15, 2, 0]) rfl rfl rfl
  have hd2 : decodeUvarintAt i32WraparoundStream 1 = some ((1 : U64), 2) :=
    decodeUvarintAt_of_split (pref := #[8]) (suff := #[2, 254, 255, 255, 255, 15, 2, 0]) rfl rfl rfl
  have hd3 : decodeUvarintAt i32WraparoundStream 2 = some ((2 : U64), 3) :=
    decodeUvarintAt_of_split (pref := #[8, 1]) (suff := #[254, 255, 255, 255, 15, 2, 0]) rfl rfl rfl
  have hd4 : decodeZigzagAt i32WraparoundStream 3 = some ((2147483647 : I64), 8) :=
    decodeZigzagAt_of_split (pref := #[8, 1, 2]) (suff := #[2, 0]) rfl rfl rfl
  have hdMd : decodeZigzagAt i32WraparoundStream 8 = some ((1 : I64), 9) :=
    decodeZigzagAt_of_split (pref := #[8, 1, 2, 254, 255, 255, 255, 15]) (suff := #[0]) rfl rfl rfl
  have hsafe32 : safeHeaderRange i32WraparoundStream 0 true := by
    unfold safeHeaderRange; rw [hd1]; dsimp only; rw [hd2]; dsimp only
    exact ⟨by decide, fun _ => ⟨by decide, by decide⟩⟩
  have hsafe64 : safeHeaderRange i32WraparoundStream 0 false := by
    unfold safeHeaderRange; rw [hd1]; dsimp only; rw [hd2]; dsimp only
    exact ⟨by decide, fun _ => ⟨by decide, by decide⟩⟩
  have hrbw32 : readBitWidthsAux i32WraparoundStream 9 1 32 0 #[] = some #[(0 : U8)] := by
    rw [readBitWidthsAux.eq_def]
    simp only [show (0 : Nat) < 1 by decide, ↓reduceIte, show 9 + 0 < i32WraparoundStream.size by decide, ↓reduceDIte]
    have hgt : ¬ ((i32WraparoundStream[9]'(by decide)).toNat > 32) := by decide
    simp only [hgt, ↓reduceIte]
    rw [readBitWidthsAux.eq_def]
    simp only [show ¬ ((0 + 1 : Nat) < 1) by decide, ↓reduceIte]
    rfl
  have hrbw64 : readBitWidthsAux i32WraparoundStream 9 1 64 0 #[] = some #[(0 : U8)] := by
    rw [readBitWidthsAux.eq_def]
    simp only [show (0 : Nat) < 1 by decide, ↓reduceIte, show 9 + 0 < i32WraparoundStream.size by decide, ↓reduceDIte]
    have hgt : ¬ ((i32WraparoundStream[9]'(by decide)).toNat > 64) := by decide
    simp only [hgt, ↓reduceIte]
    rw [readBitWidthsAux.eq_def]
    simp only [show ¬ ((0 + 1 : Nat) < 1) by decide, ↓reduceIte]
    rfl
  have hhdrCond : (((8 : U64) == 0 || (1 : U64) == 0 || decide ((1 : U64) > 1024)) = false) := by decide
  have hcond2 : ((decide ((8 : Nat) % 1 ≠ 0) ||
      decide ((u64ToI64 (2 : U64)).toInt ≠ ((2 : Nat) : Int))) = false) := by decide
  have hcond3 : (((8 : Nat) / 1 == 0 ||
      decide ((8 : Nat) / 1 % 8 ≠ 0)) = false) := by decide
  have href32 : decodeDeltaRef i32WraparoundStream 0 2 true =
      some (#[(2147483647 : I64), (-2147483648 : I64)], 10) := by
    unfold decodeDeltaRef
    rw [hd1]; dsimp only; rw [hd2]; dsimp only; rw [hd3]; dsimp only; rw [hd4]; dsimp only
    simp only [hhdrCond, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 : U64).toNat = 8 from rfl, show (1 : U64).toNat = 1 from rfl]
    simp only [hcond2, hcond3, Bool.false_eq_true, ↓reduceIte, show ((2 : Nat) == 0) = false from rfl]
    rw [show normalizeVal true (2147483647 : I64) = (2147483647 : I64) by decide]
    rw [decodeBlocksAux]; dsimp only
    simp only [show ¬ (#[(2147483647 : I64)].size ≥ 2) by decide, ↓reduceIte]
    rw [hdMd]; dsimp only
    simp only [show ¬ (9 + 1 > i32WraparoundStream.size) by decide, ↓reduceIte]
    rw [hrbw32]; dsimp only
    rw [decodeBlockMinis.eq_def]; dsimp only
    simp only [show (0 : Nat) < 1 by decide, ↓reduceIte, show ¬ (#[(2147483647 : I64)].size ≥ 2) by decide,
      show (0 : Nat) < #[(0 : U8)].size by decide, ↓reduceDIte,
      show (#[(0 : U8)][0]'(by decide)) = (0 : U8) from rfl,
      show ¬ (9 + 1 + (8 / 1 * (0 : U8).toNat) / 8 > i32WraparoundStream.size) by decide]
    rw [decodeMiniAux.eq_def]; dsimp only
    simp only [show (0 : Nat) < min (8 / 1) (2 - #[(2147483647 : I64)].size) by decide, ↓reduceIte]
    rw [decodeMiniAux.eq_def]; dsimp only
    simp only [show ¬ (0 + 1 < min (8 / 1) (2 - #[(2147483647 : I64)].size)) by decide, ↓reduceIte]
    rw [decodeBlockMinis.eq_def]; dsimp only
    simp only [show ¬ ((0 + 1 : Nat) < 1) by decide, ↓reduceIte]
    rw [decodeBlocksAux.eq_def]; dsimp only
    have hstep : stepDelta true (2147483647 : I64) (1 : I64) (readBitsRef (Array.extract i32WraparoundStream 10 10) 0 0) = (-2147483648 : I64) := by decide
    simp [hstep]
  have href64 : decodeDeltaRef i32WraparoundStream 0 2 false =
      some (#[(2147483647 : I64), (2147483648 : I64)], 10) := by
    unfold decodeDeltaRef
    rw [hd1]; dsimp only; rw [hd2]; dsimp only; rw [hd3]; dsimp only; rw [hd4]; dsimp only
    simp only [hhdrCond, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 : U64).toNat = 8 from rfl, show (1 : U64).toNat = 1 from rfl]
    simp only [hcond2, hcond3, Bool.false_eq_true, ↓reduceIte, show ((2 : Nat) == 0) = false from rfl]
    rw [show normalizeVal false (2147483647 : I64) = (2147483647 : I64) by decide]
    rw [decodeBlocksAux]; dsimp only
    simp only [show ¬ (#[(2147483647 : I64)].size ≥ 2) by decide, ↓reduceIte]
    rw [hdMd]; dsimp only
    simp only [show ¬ (9 + 1 > i32WraparoundStream.size) by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hrbw64]; dsimp only
    rw [decodeBlockMinis.eq_def]; dsimp only
    simp only [show (0 : Nat) < 1 by decide, ↓reduceIte, show ¬ (#[(2147483647 : I64)].size ≥ 2) by decide,
      show (0 : Nat) < #[(0 : U8)].size by decide, ↓reduceDIte,
      show (#[(0 : U8)][0]'(by decide)) = (0 : U8) from rfl,
      show ¬ (9 + 1 + (8 / 1 * (0 : U8).toNat) / 8 > i32WraparoundStream.size) by decide]
    rw [decodeMiniAux.eq_def]; dsimp only
    simp only [show (0 : Nat) < min (8 / 1) (2 - #[(2147483647 : I64)].size) by decide, ↓reduceIte]
    rw [decodeMiniAux.eq_def]; dsimp only
    simp only [show ¬ (0 + 1 < min (8 / 1) (2 - #[(2147483647 : I64)].size)) by decide, ↓reduceIte]
    rw [decodeBlockMinis.eq_def]; dsimp only
    simp only [show ¬ ((0 + 1 : Nat) < 1) by decide, ↓reduceIte]
    rw [decodeBlocksAux.eq_def]; dsimp only
    have hstep : stepDelta false (2147483647 : I64) (1 : I64) (readBitsRef (Array.extract i32WraparoundStream 10 10) 0 0) = (2147483648 : I64) := by decide
    simp [hstep]
  constructor
  · have hm := (decode_delta_eq_ref fuel h stackBase i32WraparoundStream pos (2 : I64) true out (0 : I64)
      hsz hinv (by decide) (by decide) (by decide) hout2 hsafe32 hfuel).2
    rw [show (0 : I64).toInt.toNat = 0 from rfl, show (2 : I64).toInt.toNat = 2 from rfl] at hm
    obtain ⟨h32, hrun, _, hpos', hmatch, _, _, _⟩ := hm _ _ href32
    exact ⟨h32, hrun, hmatch 0 (by decide), hmatch 1 (by decide), hpos'⟩
  · have hm := (decode_delta_eq_ref fuel h stackBase i32WraparoundStream pos (2 : I64) false out (0 : I64)
      hsz hinv (by decide) (by decide) (by decide) hout2 hsafe64 hfuel).2
    rw [show (0 : I64).toInt.toNat = 0 from rfl, show (2 : I64).toInt.toNat = 2 from rfl] at hm
    obtain ⟨h64, hrun, _, hpos', hmatch, _, _, _⟩ := hm _ _ href64
    exact ⟨h64, hrun, hmatch 0 (by decide), hmatch 1 (by decide), hpos'⟩

-- Helper: execute one single-miniblock `bwReadLoop` (`mini_count = 1`) at concrete byte `bw`
private theorem bwReadLoop_single_ok
    (stackBase : AllocId) (data : OdinSlice U8) (pos : Ptr)
    (block_size : I64) (block_size_u : U64) (cur emitted first_val max_bw min_delta : I64)
    (ok1 ok2 ok3 ok4 ok_md : OdinBool) (total_u : U64) (vals_per_mini : I64)
    (h : SepHeap) (p : I64) (bw : U8) (blk : Block)
    (hget : sliceGet data (p + (0 : I64)) = .ok bw)
    (hnotGt : ¬ (u8ToI64 bw > max_bw))
    (hpos : readI64LE h pos = .ok p)
    (hstk : h stackBase = some blk) (hblksz : blk.size = 1024)
    (hnePosStack : pos.alloc ≠ stackBase) :
    ∃ h1,
      rangeLoop (0 : I64) (1 : I64)
        (block_size, block_size_u, cur, emitted, first_val, h, max_bw, min_delta, (1 : I64), (1 : U64),
         ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)
        (bwReadBody stackBase data pos) =
      .ok (.done (block_size, block_size_u, cur, emitted, first_val, h1, max_bw, min_delta, (1 : I64), (1 : U64),
         ok1, ok2, ok3, ok4, ok_md, total_u, vals_per_mini)) ∧
      readI64LE h1 pos = .ok p ∧
      readArrByte h1 { alloc := stackBase + 0, offset := (0 : I64) } 1024 (0 : I64) = .ok bw ∧
      (∃ blk', h1 stackBase = some blk' ∧ blk'.size = 1024) ∧
      (∀ k, k ≠ stackBase → h1 k = h k) := by
  obtain ⟨hW, hwrBws, ⟨blk', hblk', hsz'⟩, hrdBws, hfrW, _⟩ :=
    writeArrByte_bws_ok (m := 0) (bw := bw) hstk hblksz (by decide)
  have hwrBws0 : writeArrByte h { alloc := stackBase + 0, offset := (0 : I64) } 1024 (0 : I64) bw = .ok hW := by
    simpa using hwrBws
  have hposW : readI64LE hW pos = .ok p := by
    rw [readI64LE_congr (hfrW pos.alloc hnePosStack)]; exact hpos
  have hrdBws0 : readArrByte hW { alloc := stackBase + 0, offset := (0 : I64) } 1024 (0 : I64) = .ok bw := by
    simpa using hrdBws
  refine ⟨hW, ?_, hposW, hrdBws0, ⟨blk', hblk', hsz'⟩, hfrW⟩
  unfold rangeLoop
  have h0lt1 : (0 : I64).toInt < (1 : I64).toInt := by decide
  have hsteps : ((1 : I64).toInt - (0 : I64).toInt).toNat = 1 := rfl
  simp only [h0lt1, ↓reduceIte, hsteps]
  unfold rangeLoopNat bwReadBody
  simp only [show Int64.ofInt (0 : I64).toInt = (0 : I64) from rfl, hpos, hget,
    hnotGt, ↓reduceIte, hwrBws0, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, rangeLoopNat]

/-- Theorem 6 (BUG 1a — Unmodified `encodings.odin:52-56,77` Runtime Slice Bounds Panic):
Because `encodings.odin:52` checks only `block_size_u == 0` and not `block_size_u > i64Max`,
the 15-byte input `bugNegBlockSizeSubsliceInput` (`block_size_u = 2^64 - 8`, so signed
`vals_per_mini = -8`, `mini_count = 1`, `bw = 1`) passes all header validation, computes
`mini_bytes = -1`, bypasses `pos^ + mini_bytes > len(data)` (`15 + (-1) ≤ 15`), and
traps at `data[pos^ : pos^ + mini_bytes]` with `.ub "slice low > high"`. -/
theorem decode_delta_bug_neg_block_size_subslice_ub
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (pos : Ptr) (out : Ptr × I64)
    (hinv : deltaHeapInv h stackBase pos out (0 : I64))
    (hout2 : (2 : Int) ≤ out.2.toInt)
    (hfuel : 1 ≤ fuel) :
    decode_delta_binary_packed_raw fuel h stackBase bugNegBlockSizeSubsliceInput pos (2 : I64) false out =
      .ub "slice low > high" := by
  obtain ⟨hpos, hout, hnePosOut, hnePosStack, hneOutStack, hstkNone⟩ := hinv
  have hnotBad : (((2 : I64) < (0 : I64)) || (out.2 < (2 : I64))) = false := by
    have h1 : ¬ ((2 : I64) < (0 : I64)) := by decide
    have h2 : ¬ (out.2 < (2 : I64)) := by rw [Int64.lt_iff_toInt_lt]; show ¬ (out.2.toInt < 2); omega
    simp [h1, h2]
  rw [decode_delta_raw_eq_factored]
  simp only [hnotBad, Bool.false_eq_true, ↓reduceIte]
  have hsz : (bugNegBlockSizeSubsliceInput.size : Int) ≤ i64MaxInt := by decide
  obtain ⟨h1, hru1, hpos1, hfr1⟩ := read_uvarint_at_of_split (v := (18446744073709551608 : U64))
    (pref := #[]) (suff := #[1, 2, 0, 0, 1]) (nextPos := 10) hsz hpos (by decide) (by decide) rfl rfl rfl
  obtain ⟨h2, hru2, hpos2, hfr2⟩ := read_uvarint_at_of_split (v := (1 : U64))
    (pref := #[248, 255, 255, 255, 255, 255, 255, 255, 255, 1]) (suff := #[2, 0, 0, 1]) (nextPos := 11)
    hsz hpos1 (by decide) (by decide) rfl rfl rfl
  obtain ⟨h3, hru3, hpos3, hfr3⟩ := read_uvarint_at_of_split (v := (2 : U64))
    (pref := #[248, 255, 255, 255, 255, 255, 255, 255, 255, 1, 1]) (suff := #[0, 0, 1]) (nextPos := 12)
    hsz hpos2 (by decide) (by decide) rfl rfl rfl
  obtain ⟨h4, hrz4, hpos4, hfr4⟩ := read_zigzag_at_of_split (n := (0 : I64))
    (pref := #[248, 255, 255, 255, 255, 255, 255, 255, 255, 1, 1, 2]) (suff := #[0, 1]) (nextPos := 13)
    hsz hpos3 (by decide) (by decide) rfl rfl rfl
  have hfr14 : ∀ k, k ≠ pos.alloc → h4 k = h k := fun k hk => by
    rw [hfr4 k hk, hfr3 k hk, hfr2 k hk, hfr1 k hk]
  have hout4 : outSliceReady h4 out := by
    obtain ⟨a, b, c, blk, hblk, hszb⟩ := hout
    exact ⟨a, b, c, blk, by rw [hfr14 out.1.alloc hnePosOut.symm]; exact hblk, hszb⟩
  obtain ⟨h5, hwr0, _, _, hfr5, _⟩ :=
    writeSliceI64LE_ok (idx := (0 : I64)) (v := (0 : I64)) hout4 (by decide) (by show (0 : Int) < out.2.toInt; omega)
  have hstk5None : h5 (stackBase + 0) = none := by
    rw [Nat.add_zero, hfr5 stackBase hneOutStack.symm, hfr14 stackBase hnePosStack.symm]; exact hstkNone
  have halloc := allocBlock_ok_of_none (h := h5) (id := stackBase + 0) 1024 hstk5None
  let h6 : SepHeap := fun k => if k = stackBase + 0 then some (Array.replicate 1024 (0 : U8)) else h5 k
  have hpos6 : readI64LE h6 pos = .ok (13 : I64) := by
    have heq : h6 pos.alloc = h4 pos.alloc := by
      have hne0 : pos.alloc ≠ stackBase + 0 := by omega
      simp only [h6, hne0, ↓reduceIte]; exact hfr5 pos.alloc hnePosOut
    rw [readI64LE_congr heq]; exact hpos4
  obtain ⟨h7, hrzMd, hpos7, hfr7⟩ := read_zigzag_at_of_split (n := (0 : I64))
    (pref := #[248, 255, 255, 255, 255, 255, 255, 255, 255, 1, 1, 2, 0]) (suff := #[1]) (nextPos := 14)
    hsz hpos6 (by decide) (by decide) rfl rfl rfl
  have hpos7' : readI64LE h7 pos = .ok (14 : I64) := hpos7
  have hstk7 : h7 stackBase = some (Array.replicate 1024 (0 : U8)) := by
    rw [hfr7 stackBase hnePosStack.symm]; simp [h6]
  obtain ⟨h8, hbwLoop, hpos8, hrdBw, _, _⟩ :=
    bwReadLoop_single_ok stackBase bugNegBlockSizeSubsliceInput pos (-8 : I64) (18446744073709551608 : U64)
      (0 : I64) (1 : I64) (0 : I64) (64 : I64) (0 : I64) true true true true true (2 : U64) (-8 : I64)
      h7 (14 : I64) (1 : U8) (Array.replicate 1024 (0 : U8))
      (by decide) (by decide) hpos7' hstk7 (by simp) hnePosStack
  obtain ⟨h8p, hwrPos8p, hpos8p, hfr8p⟩ := writeI64LE_ok_of_read (v := (14 : I64) + (1 : I64)) hpos8
  have hrdBw8p : readArrByte h8p { alloc := stackBase + 0, offset := (0 : I64) } 1024 (0 : I64) = .ok (1 : U8) := by
    rw [readArrByte_congr (hfr8p (stackBase + 0) (by rw [Nat.add_zero]; exact hnePosStack.symm))]; exact hrdBw
  cases fuel with
  | zero => omega
  | succ f' =>
    have hhdrEval : (((((((!true) || (!true)) || (!true)) || (!true)) ||
        ((18446744073709551608 : U64) == (0 : U64))) || ((1 : U64) == (0 : U64))) ||
        decide ((1 : U64) > (1024 : U64))) = false := by decide
    have hrem1 : i64Rem (u64ToI64 (18446744073709551608 : U64)) (u64ToI64 (1 : U64)) = .ok (0 : I64) := by decide
    have hdiv1 : i64Div (u64ToI64 (18446744073709551608 : U64)) (u64ToI64 (1 : U64)) = .ok (-8 : I64) := by decide
    have hrem8 : i64Rem (-8 : I64) (8 : I64) = .ok (0 : I64) := by decide
    have hdivMini : i64Div ((-8 : I64) * u8ToI64 (1 : U8)) (8 : I64) = .ok (-1 : I64) := by decide
    have hlen : sliceLen bugNegBlockSizeSubsliceInput = .ok (15 : I64) := rfl
    have hsubUb : sliceSub bugNegBlockSizeSubsliceInput ((14 : I64) + (1 : I64)) (((14 : I64) + (1 : I64)) + (-1 : I64)) =
        .ub "slice low > high" := by decide
    simp only [hru1, hru2, hru3, hrz4, LeadinTheory.result_bind_ok, hhdrEval, Bool.false_eq_true, ↓reduceIte,
      hrem1, hdiv1, hrem8, show (u64ToI64 (2 : U64) != (2 : I64)) = false from rfl,
      show ((-8 : I64) == (0 : I64)) = false from rfl, show ((0 : I64) != (0 : I64)) = false from rfl,
      show ((2 : I64) == (0 : I64)) = false from rfl, Bool.false_or,
      LeadinTheory.result_pure_eq, hwr0, halloc]
    rw [show (fun k => if k = stackBase + 0 then some (Array.replicate 1024 (0 : U8)) else h5 k) = h6 from rfl]
    rw [show u64ToI64 (18446744073709551608 : U64) = (-8 : I64) by decide]
    rw [show u64ToI64 (1 : U64) = (1 : I64) by decide]
    unfold whileLoop outerCond outerBody
    simp only [show decide ((1 : I64) < (2 : I64)) = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, hrzMd, hpos7', hlen,
      show decide ((14 : I64) + (1 : I64) > (15 : I64)) = false from rfl, hbwLoop, hpos8, hwrPos8p]
    unfold rangeLoop
    simp only [show (0 : I64).toInt < (1 : I64).toInt by decide, ↓reduceIte,
      show ((1 : I64).toInt - (0 : I64).toInt).toNat = 1 from rfl]
    unfold rangeLoopNat miniDecodeBody
    simp only [show Int64.ofInt (0 : I64).toInt = (0 : I64) from rfl,
      show ¬ ((1 : I64) ≥ (2 : I64)) by decide, ↓reduceIte,
      hrdBw8p, hdivMini, hpos8p, hlen,
      show ¬ (((14 : I64) + (1 : I64)) + (-1 : I64) > (15 : I64)) by decide,
      hsubUb, LeadinTheory.result_bind_ok, result_bind_ub]

/-- Theorem 7 (BUG 1b — Unmodified `encodings.odin:52-56,81-94` Silent Uninitialized-Output Bypass):
On the 19-byte input `bugNegBlockSizeWrapInput` (`block_size_u = 0xC000000000000000`, so
signed `vals_per_mini = -2^62`, `mini_count = 1`, `total = 2`, `first_val = 42`, followed
by three empty blocks `min_delta = 0, bw = 0`), unmodified `decode_delta_binary_packed_raw`
returns `.ok (true, h')` (for any `fuel ≥ 4`) after wrapping `emitted` mod `2^64`
(`1 → 1 - 2^62 → 1 - 2^63 → 2 = want`) while executing the inner write loop ZERO times,
leaving `out[1]` completely untouched (stale/uninitialized memory)! -/
theorem decode_delta_bug_neg_block_size_wrap_bypass
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (pos : Ptr) (out : Ptr × I64)
    (hinv : deltaHeapInv h stackBase pos out (0 : I64))
    (hout2 : (2 : Int) ≤ out.2.toInt)
    (hfuel : 4 ≤ fuel) :
    ∃ h',
      decode_delta_binary_packed_raw fuel h stackBase bugNegBlockSizeWrapInput pos (2 : I64) false out = .ok (true, h') ∧
      readSliceI64LE h' out.1 out.2 (0 : I64) = .ok (42 : I64) ∧
      readSliceI64LE h' out.1 out.2 (1 : I64) = readSliceI64LE h out.1 out.2 (1 : I64) ∧
      readI64LE h' pos = .ok (19 : I64) ∧
      h' stackBase = none := by
  obtain ⟨hpos, hout, hnePosOut, hnePosStack, hneOutStack, hstkNone⟩ := hinv
  have hnotBad : (((2 : I64) < (0 : I64)) || (out.2 < (2 : I64))) = false := by
    have h1 : ¬ ((2 : I64) < (0 : I64)) := by decide
    have h2 : ¬ (out.2 < (2 : I64)) := by rw [Int64.lt_iff_toInt_lt]; show ¬ (out.2.toInt < 2); omega
    simp [h1, h2]
  rw [decode_delta_raw_eq_factored]
  simp only [hnotBad, Bool.false_eq_true, ↓reduceIte]
  have hsz : (bugNegBlockSizeWrapInput.size : Int) ≤ i64MaxInt := by decide
  obtain ⟨h1, hru1, hpos1, hfr1⟩ := read_uvarint_at_of_split (v := (13835058055282163712 : U64))
    (pref := #[]) (suff := #[1, 2, 84, 0, 0, 0, 0, 0, 0]) (nextPos := 10)
    hsz hpos (by decide) (by decide) rfl rfl rfl
  obtain ⟨h2, hru2, hpos2, hfr2⟩ := read_uvarint_at_of_split (v := (1 : U64))
    (pref := #[128, 128, 128, 128, 128, 128, 128, 128, 192, 1]) (suff := #[2, 84, 0, 0, 0, 0, 0, 0]) (nextPos := 11)
    hsz hpos1 (by decide) (by decide) rfl rfl rfl
  obtain ⟨h3, hru3, hpos3, hfr3⟩ := read_uvarint_at_of_split (v := (2 : U64))
    (pref := #[128, 128, 128, 128, 128, 128, 128, 128, 192, 1, 1]) (suff := #[84, 0, 0, 0, 0, 0, 0]) (nextPos := 12)
    hsz hpos2 (by decide) (by decide) rfl rfl rfl
  obtain ⟨h4, hrz4, hpos4, hfr4⟩ := read_zigzag_at_of_split (n := (42 : I64))
    (pref := #[128, 128, 128, 128, 128, 128, 128, 128, 192, 1, 1, 2]) (suff := #[0, 0, 0, 0, 0, 0]) (nextPos := 13)
    hsz hpos3 (by decide) (by decide) rfl rfl rfl
  have hfr14 : ∀ k, k ≠ pos.alloc → h4 k = h k := fun k hk => by
    rw [hfr4 k hk, hfr3 k hk, hfr2 k hk, hfr1 k hk]
  have hout4 : outSliceReady h4 out := by
    obtain ⟨a, b, c, blk, hblk, hszb⟩ := hout
    exact ⟨a, b, c, blk, by rw [hfr14 out.1.alloc hnePosOut.symm]; exact hblk, hszb⟩
  obtain ⟨h5, hwr0, _, hrd0, hfr5, hother5⟩ :=
    writeSliceI64LE_ok (idx := (0 : I64)) (v := (42 : I64)) hout4 (by decide) (by show (0 : Int) < out.2.toInt; omega)
  have hstk5None : h5 (stackBase + 0) = none := by
    rw [Nat.add_zero, hfr5 stackBase hneOutStack.symm, hfr14 stackBase hnePosStack.symm]; exact hstkNone
  have halloc := allocBlock_ok_of_none (h := h5) (id := stackBase + 0) 1024 hstk5None
  let h6 : SepHeap := fun k => if k = stackBase + 0 then some (Array.replicate 1024 (0 : U8)) else h5 k
  have hpos6 : readI64LE h6 pos = .ok (13 : I64) := by
    have heq : h6 pos.alloc = h4 pos.alloc := by
      have hne0 : pos.alloc ≠ stackBase + 0 := by omega
      simp only [h6, hne0, ↓reduceIte]; exact hfr5 pos.alloc hnePosOut
    rw [readI64LE_congr heq]; exact hpos4
  -- Helper for one empty block (`min_delta = 0, bw = 0`) when `take < 0`
  have hstepEmptyBlock : ∀ (hIn : SepHeap) (pIn pMid emIn takeVal : I64) (blkIn : Block),
      0 ≤ pIn.toInt → pIn.toInt ≤ 19 →
      Int64.ofInt ((pIn.toInt.toNat + 1 : Nat) : Int) = pMid →
      decodeZigzagAt bugNegBlockSizeWrapInput pIn.toInt.toNat = some ((0 : I64), pIn.toInt.toNat + 1) →
      sliceGet bugNegBlockSizeWrapInput (pMid + (0 : I64)) = .ok (0 : U8) →
      decide (pMid + (1 : I64) > (19 : I64)) = false →
      sliceSub bugNegBlockSizeWrapInput (pMid + (1 : I64)) ((pMid + (1 : I64)) + (0 : I64)) = .ok #[] →
      emIn < (2 : I64) →
      odinMinI64 (-4611686018427387904 : I64) ((2 : I64) - emIn) = takeVal →
      ¬ ((0 : I64).toInt < takeVal.toInt) →
      readI64LE hIn pos = .ok pIn →
      hIn stackBase = some blkIn → blkIn.size = 1024 →
      ∃ hOut blkOut,
        outerBody stackBase bugNegBlockSizeWrapInput pos (2 : I64) false out
          ((-4611686018427387904 : I64), (13835058055282163712 : U64), (42 : I64), emIn, (42 : I64), hIn,
           (64 : I64), (1 : I64), (1 : U64), true, true, true, true, (2 : U64), (-4611686018427387904 : I64)) =
        .ok (.cont ((-4611686018427387904 : I64), (13835058055282163712 : U64), (42 : I64), emIn + takeVal, (42 : I64), hOut,
           (64 : I64), (1 : I64), (1 : U64), true, true, true, true, (2 : U64), (-4611686018427387904 : I64))) ∧
        readI64LE hOut pos = .ok (pMid + (1 : I64)) ∧
        hOut stackBase = some blkOut ∧ blkOut.size = 1024 ∧
        hOut out.1.alloc = hIn out.1.alloc := by
    intro hIn pIn pMid emIn takeVal blkIn hp0 hp19 hpMidEq hzz hgetB hnoTr hsubOk hemLt htakeEq hnotPos hposIn hstkIn hblkSzIn
    have hrz := (read_zigzag_at_eq_ref (data := bugNegBlockSizeWrapInput) hsz hposIn hp0 hp19).2 (0 : I64) (pIn.toInt.toNat + 1) hzz
    obtain ⟨hA, hrzA, hposA, hfrA⟩ := hrz
    rw [hpMidEq] at hposA
    have hstkA : hA stackBase = some blkIn := by rw [hfrA stackBase hnePosStack.symm]; exact hstkIn
    obtain ⟨hB, hbwL, hposB, hrdBw, ⟨blkOut, hblkOut, hblkSzOut⟩, hfrB⟩ :=
      bwReadLoop_single_ok stackBase bugNegBlockSizeWrapInput pos (-4611686018427387904 : I64)
        (13835058055282163712 : U64) (42 : I64) emIn (42 : I64) (64 : I64) (0 : I64)
        true true true true true (2 : U64) (-4611686018427387904 : I64)
        hA pMid (0 : U8) blkIn hgetB (by decide) hposA hstkA hblkSzIn hnePosStack
    obtain ⟨hBp, hwrPosBp, hposBp, hfrBp⟩ := writeI64LE_ok_of_read (v := pMid + (1 : I64)) hposB
    have hrdBwBp : readArrByte hBp { alloc := stackBase + 0, offset := (0 : I64) } 1024 (0 : I64) = .ok (0 : U8) := by
      rw [readArrByte_congr (hfrBp (stackBase + 0) (by rw [Nat.add_zero]; exact hnePosStack.symm))]; exact hrdBw
    obtain ⟨hC, hwrPosC, hposC, hfrC⟩ := writeI64LE_ok_of_read (v := (pMid + (1 : I64)) + (0 : I64)) hposBp
    have hposC' : readI64LE hC pos = .ok (pMid + (1 : I64)) := by simpa using hposC
    have hstkC : hC stackBase = some blkOut := by
      rw [hfrC stackBase hnePosStack.symm, hfrBp stackBase hnePosStack.symm]; exact hblkOut
    have houtC : hC out.1.alloc = hIn out.1.alloc := by
      rw [hfrC out.1.alloc hnePosOut.symm, hfrBp out.1.alloc hnePosOut.symm,
          hfrB out.1.alloc hneOutStack, hfrA out.1.alloc hnePosOut.symm]
    have hlen19 : sliceLen bugNegBlockSizeWrapInput = .ok (19 : I64) := rfl
    have hdiv0 : i64Div ((-4611686018427387904 : I64) * u8ToI64 (0 : U8)) (8 : I64) = .ok (0 : I64) := by decide
    have hnotGe : ¬ (emIn ≥ (2 : I64)) := by
      rw [Int64.lt_iff_toInt_lt] at hemLt; rw [ge_iff_le, Int64.le_iff_toInt_le]; omega
    have hnotOob2 : ¬ (((pMid + (1 : I64)) + (0 : I64)) > (19 : I64)) := by
      intro hc
      have hc' : (pMid + (1 : I64)) > (19 : I64) := by simpa using hc
      rw [decide_eq_true hc'] at hnoTr; cases hnoTr
    refine ⟨hC, blkOut, ?_, hposC', hstkC, hblkSzOut, houtC⟩
    unfold outerBody
    simp only [hrzA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hposA, hlen19, hnoTr,
      hbwL, hposB, hwrPosBp, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    unfold rangeLoop
    simp only [show (0 : I64).toInt < (1 : I64).toInt by decide, ↓reduceIte,
      show ((1 : I64).toInt - (0 : I64).toInt).toNat = 1 from rfl]
    unfold rangeLoopNat miniDecodeBody
    simp only [show Int64.ofInt (0 : I64).toInt = (0 : I64) from rfl,
      hnotGe, Bool.false_eq_true, ↓reduceIte, hrdBwBp, hdiv0, hposBp, hlen19,
      hnotOob2, hsubOk, hwrPosC, htakeEq, rangeLoop, hnotPos,
      show u64ToI64 (i64ToU64 (42 : I64)) = (42 : I64) from rfl,
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, rangeLoopNat]
  -- Execute the 3 empty blocks
  have hzz13 : decodeZigzagAt bugNegBlockSizeWrapInput 13 = some ((0 : I64), 14) :=
    decodeZigzagAt_of_split (pref := #[128, 128, 128, 128, 128, 128, 128, 128, 192, 1, 1, 2, 84]) (suff := #[0, 0, 0, 0, 0]) rfl rfl rfl
  have hzz15 : decodeZigzagAt bugNegBlockSizeWrapInput 15 = some ((0 : I64), 16) :=
    decodeZigzagAt_of_split (pref := #[128, 128, 128, 128, 128, 128, 128, 128, 192, 1, 1, 2, 84, 0, 0]) (suff := #[0, 0, 0]) rfl rfl rfl
  have hzz17 : decodeZigzagAt bugNegBlockSizeWrapInput 17 = some ((0 : I64), 18) :=
    decodeZigzagAt_of_split (pref := #[128, 128, 128, 128, 128, 128, 128, 128, 192, 1, 1, 2, 84, 0, 0, 0, 0]) (suff := #[0]) rfl rfl rfl
  obtain ⟨hB1, blk1, hstep1, hposB1, hstkB1, hszB1, houtB1⟩ :=
    hstepEmptyBlock h6 (13 : I64) (14 : I64) (1 : I64) (-4611686018427387904 : I64) (Array.replicate 1024 (0 : U8))
      (by decide) (by decide) rfl hzz13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hpos6 (by simp [h6]) (by simp)
  have hposB1' : readI64LE hB1 pos = .ok (15 : I64) := by simpa using hposB1
  obtain ⟨hB2, blk2, hstep2, hposB2, hstkB2, hszB2, houtB2⟩ :=
    hstepEmptyBlock hB1 (15 : I64) (16 : I64) (-4611686018427387903 : I64) (-4611686018427387904 : I64) blk1
      (by decide) (by decide) rfl hzz15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hposB1' hstkB1 hszB1
  have hposB2' : readI64LE hB2 pos = .ok (17 : I64) := by simpa using hposB2
  obtain ⟨hB3, blk3, hstep3, hposB3, hstkB3, hszB3, houtB3⟩ :=
    hstepEmptyBlock hB2 (17 : I64) (18 : I64) (-9223372036854775807 : I64) (-9223372036854775807 : I64) blk2
      (by decide) (by decide) rfl hzz17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hposB2' hstkB2 hszB2
  have hposB3' : readI64LE hB3 pos = .ok (19 : I64) := by simpa using hposB3
  have hfree := freeBlock_ok_of_some (h := hB3) (id := stackBase + 0) (blk := blk3) (by simpa using hstkB3)
  let hFinal : SepHeap := fun k => if k = stackBase + 0 then none else hB3 k
  have hFinalOutEq : hFinal out.1.alloc = h5 out.1.alloc := by
    have hne0 : out.1.alloc ≠ stackBase + 0 := by omega
    simp only [hFinal, hne0, ↓reduceIte]
    rw [houtB3, houtB2, houtB1]
    simp only [h6, hne0, ↓reduceIte]
  have hFinalPos : readI64LE hFinal pos = .ok (19 : I64) := by
    have heq : hFinal pos.alloc = hB3 pos.alloc := by
      have hne0 : pos.alloc ≠ stackBase + 0 := by omega
      simp only [hFinal, hne0, ↓reduceIte]
    rw [readI64LE_congr heq]; exact hposB3'
  have hFinalOut0 : readSliceI64LE hFinal out.1 out.2 (0 : I64) = .ok (42 : I64) := by
    rw [readSliceI64LE_congr hFinalOutEq]; exact hrd0
  have hFinalOut1 : readSliceI64LE hFinal out.1 out.2 (1 : I64) = readSliceI64LE h out.1 out.2 (1 : I64) := by
    rw [readSliceI64LE_congr hFinalOutEq,
        hother5 (1 : I64) (by decide) (by show (1 : Int) < out.2.toInt; omega) (by decide)]
    exact readSliceI64LE_congr (hfr14 out.1.alloc hnePosOut.symm)
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 4 := ⟨fuel - 4, by omega⟩
  refine ⟨hFinal, ?_, hFinalOut0, hFinalOut1, hFinalPos, by simp [hFinal]⟩
  have hhdrEval : (((((((!true) || (!true)) || (!true)) || (!true)) ||
      ((13835058055282163712 : U64) == (0 : U64))) || ((1 : U64) == (0 : U64))) ||
      decide ((1 : U64) > (1024 : U64))) = false := by decide
  have hrem1 : i64Rem (u64ToI64 (13835058055282163712 : U64)) (u64ToI64 (1 : U64)) = .ok (0 : I64) := by decide
  have hdiv1 : i64Div (u64ToI64 (13835058055282163712 : U64)) (u64ToI64 (1 : U64)) = .ok (-4611686018427387904 : I64) := by decide
  have hrem8 : i64Rem (-4611686018427387904 : I64) (8 : I64) = .ok (0 : I64) := by decide
  simp only [hru1, hru2, hru3, hrz4, LeadinTheory.result_bind_ok, hhdrEval, Bool.false_eq_true, ↓reduceIte,
    hrem1, hdiv1, hrem8, show (u64ToI64 (2 : U64) != (2 : I64)) = false from rfl,
    show ((-4611686018427387904 : I64) == (0 : I64)) = false from rfl, show ((0 : I64) != (0 : I64)) = false from rfl,
    show ((2 : I64) == (0 : I64)) = false from rfl, Bool.false_or,
    LeadinTheory.result_pure_eq, hwr0, halloc]
  rw [show (fun k => if k = stackBase + 0 then some (Array.replicate 1024 (0 : U8)) else h5 k) = h6 from rfl]
  rw [show u64ToI64 (13835058055282163712 : U64) = (-4611686018427387904 : I64) by decide]
  rw [show u64ToI64 (1 : U64) = (1 : I64) by decide]
  have hsum1 : (1 : I64) + (-4611686018427387904 : I64) = (-4611686018427387903 : I64) := by decide
  have hsum2 : (-4611686018427387903 : I64) + (-4611686018427387904 : I64) = (-9223372036854775807 : I64) := by decide
  have hsum3 : (-9223372036854775807 : I64) + (-9223372036854775807 : I64) = (2 : I64) := by decide
  rw [hsum1] at hstep1; rw [hsum2] at hstep2; rw [hsum3] at hstep3
  unfold whileLoop outerCond
  simp only [show decide ((1 : I64) < (2 : I64)) = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, hstep1]
  unfold whileLoop
  simp only [show decide ((-4611686018427387903 : I64) < (2 : I64)) = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    LeadinTheory.result_bind_ok, hstep2]
  unfold whileLoop
  simp only [show decide ((-9223372036854775807 : I64) < (2 : I64)) = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    LeadinTheory.result_bind_ok, hstep3]
  unfold whileLoop
  simp only [show decide ((2 : I64) < (2 : I64)) = false from rfl, Bool.not_false, ↓reduceIte,
    LeadinTheory.result_bind_ok, hfree, hFinal]

/-- Theorem 8 (BUG 2a — REAL `#no_bounds_check` OOB MEMORY READ in Unmodified `encodings.odin:40,75,85`):
Even with strictly positive `block_size = 0x7bdef7bdef7bdef8` (`vals_per_mini = 8925843906633654008 > 0`,
divisible by 8), `mini_count = 1`, `total = 3`, `bw = 62`, and only 2 payload bytes `[0, 0]`,
signed 64-bit multiplication `(vals_per_mini * 62)` wraps mod `2^64` to `+16`, so `mini_bytes = 2`
bypasses `pos^ + mini_bytes > len(data)`! Then at `k = 1`, `read_bits_u64(mini, 62, 62)` executes
`mini[15]` on the 2-byte slice inside `#no_bounds_check`, triggering `.ub "slice index out of bounds"`! -/
theorem decode_delta_bug_mul_overflow_oob_read
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (pos : Ptr) (out : Ptr × I64)
    (hinv : deltaHeapInv h stackBase pos out (0 : I64))
    (hout3 : (3 : Int) ≤ out.2.toInt)
    (hfuel : 1 ≤ fuel) :
    decode_delta_binary_packed_raw fuel h stackBase bugMulOverflowOobReadInput pos (3 : I64) false out =
      .ub "slice index out of bounds" := by
  obtain ⟨hpos, hout, hnePosOut, hnePosStack, hneOutStack, hstkNone⟩ := hinv
  have hnotBad : (((3 : I64) < (0 : I64)) || (out.2 < (3 : I64))) = false := by
    have h1 : ¬ ((3 : I64) < (0 : I64)) := by decide
    have h2 : ¬ (out.2 < (3 : I64)) := by rw [Int64.lt_iff_toInt_lt]; show ¬ (out.2.toInt < 3); omega
    simp [h1, h2]
  rw [decode_delta_raw_eq_factored]
  simp only [hnotBad, Bool.false_eq_true, ↓reduceIte]
  have hsz : (bugMulOverflowOobReadInput.size : Int) ≤ i64MaxInt := by decide
  obtain ⟨h1, hru1, hpos1, hfr1⟩ := read_uvarint_at_of_split (v := (8925843906633654008 : U64))
    (pref := #[]) (suff := #[1, 3, 0, 0, 62, 0, 0]) (nextPos := 9)
    hsz hpos (by decide) (by decide) rfl rfl rfl
  obtain ⟨h2, hru2, hpos2, hfr2⟩ := read_uvarint_at_of_split (v := (1 : U64))
    (pref := #[248, 189, 239, 251, 222, 247, 189, 239, 123]) (suff := #[3, 0, 0, 62, 0, 0]) (nextPos := 10)
    hsz hpos1 (by decide) (by decide) rfl rfl rfl
  obtain ⟨h3, hru3, hpos3, hfr3⟩ := read_uvarint_at_of_split (v := (3 : U64))
    (pref := #[248, 189, 239, 251, 222, 247, 189, 239, 123, 1]) (suff := #[0, 0, 62, 0, 0]) (nextPos := 11)
    hsz hpos2 (by decide) (by decide) rfl rfl rfl
  obtain ⟨h4, hrz4, hpos4, hfr4⟩ := read_zigzag_at_of_split (n := (0 : I64))
    (pref := #[248, 189, 239, 251, 222, 247, 189, 239, 123, 1, 3]) (suff := #[0, 62, 0, 0]) (nextPos := 12)
    hsz hpos3 (by decide) (by decide) rfl rfl rfl
  have hfr14 : ∀ k, k ≠ pos.alloc → h4 k = h k := fun k hk => by
    rw [hfr4 k hk, hfr3 k hk, hfr2 k hk, hfr1 k hk]
  have hout4 : outSliceReady h4 out := by
    obtain ⟨a, b, c, blk, hblk, hszb⟩ := hout
    exact ⟨a, b, c, blk, by rw [hfr14 out.1.alloc hnePosOut.symm]; exact hblk, hszb⟩
  obtain ⟨h5, hwr0, hout5, _, hfr5, _⟩ :=
    writeSliceI64LE_ok (idx := (0 : I64)) (v := (0 : I64)) hout4 (by decide) (by show (0 : Int) < out.2.toInt; omega)
  have hstk5None : h5 (stackBase + 0) = none := by
    rw [Nat.add_zero, hfr5 stackBase hneOutStack.symm, hfr14 stackBase hnePosStack.symm]; exact hstkNone
  have halloc := allocBlock_ok_of_none (h := h5) (id := stackBase + 0) 1024 hstk5None
  let h6 : SepHeap := fun k => if k = stackBase + 0 then some (Array.replicate 1024 (0 : U8)) else h5 k
  have hpos6 : readI64LE h6 pos = .ok (12 : I64) := by
    have heq : h6 pos.alloc = h4 pos.alloc := by
      have hne0 : pos.alloc ≠ stackBase + 0 := by omega
      simp only [h6, hne0, ↓reduceIte]; exact hfr5 pos.alloc hnePosOut
    rw [readI64LE_congr heq]; exact hpos4
  obtain ⟨h7, hrzMd, hpos7, hfr7⟩ := read_zigzag_at_of_split (n := (0 : I64))
    (pref := #[248, 189, 239, 251, 222, 247, 189, 239, 123, 1, 3, 0]) (suff := #[62, 0, 0]) (nextPos := 13)
    hsz hpos6 (by decide) (by decide) rfl rfl rfl
  have hpos7' : readI64LE h7 pos = .ok (13 : I64) := hpos7
  have hstk7 : h7 stackBase = some (Array.replicate 1024 (0 : U8)) := by
    rw [hfr7 stackBase hnePosStack.symm]; simp [h6]
  obtain ⟨h8, hbwLoop, hpos8, hrdBw, _, hfr8⟩ :=
    bwReadLoop_single_ok stackBase bugMulOverflowOobReadInput pos (8925843906633654008 : I64)
      (8925843906633654008 : U64) (0 : I64) (1 : I64) (0 : I64) (64 : I64) (0 : I64)
      true true true true true (3 : U64) (8925843906633654008 : I64)
      h7 (13 : I64) (62 : U8) (Array.replicate 1024 (0 : U8))
      (by decide) (by decide) hpos7' hstk7 (by simp) hnePosStack
  obtain ⟨h8p, hwrPos8p, hpos8p, hfr8p⟩ := writeI64LE_ok_of_read (v := (13 : I64) + (1 : I64)) hpos8
  have hrdBw8p : readArrByte h8p { alloc := stackBase + 0, offset := (0 : I64) } 1024 (0 : I64) = .ok (62 : U8) := by
    rw [readArrByte_congr (hfr8p (stackBase + 0) (by rw [Nat.add_zero]; exact hnePosStack.symm))]; exact hrdBw
  obtain ⟨h9, hwrPos9, _, hfr9⟩ := writeI64LE_ok_of_read (v := ((13 : I64) + (1 : I64)) + (2 : I64)) hpos8p
  have hout9 : outSliceReady h9 out := by
    obtain ⟨a, b, c, blk, hblk, hszb⟩ := hout5
    refine ⟨a, b, c, blk, ?_, hszb⟩
    rw [hfr9 out.1.alloc hnePosOut.symm, hfr8p out.1.alloc hnePosOut.symm,
        hfr8 out.1.alloc hneOutStack, hfr7 out.1.alloc hnePosOut.symm]
    have hne0 : out.1.alloc ≠ stackBase + 0 := by omega
    simp only [h6, hne0, ↓reduceIte]; exact hblk
  obtain ⟨h10, hwr1, _, _, _, _⟩ :=
    writeSliceI64LE_ok (idx := (1 : I64) + (0 : I64)) (v := u64ToI64 ((0 : U64) + ((0 : U64) + (0 : U64))))
      hout9 (by decide) (by have : ((1 : I64) + (0 : I64)).toInt = 1 := rfl; omega)
  cases fuel with
  | zero => omega
  | succ f' =>
    have hhdrEval : (((((((!true) || (!true)) || (!true)) || (!true)) ||
        ((8925843906633654008 : U64) == (0 : U64))) || ((1 : U64) == (0 : U64))) ||
        decide ((1 : U64) > (1024 : U64))) = false := by decide
    have hrem1 : i64Rem (u64ToI64 (8925843906633654008 : U64)) (u64ToI64 (1 : U64)) = .ok (0 : I64) := by decide
    have hdiv1 : i64Div (u64ToI64 (8925843906633654008 : U64)) (u64ToI64 (1 : U64)) = .ok (8925843906633654008 : I64) := by decide
    have hrem8 : i64Rem (8925843906633654008 : I64) (8 : I64) = .ok (0 : I64) := by decide
    have hdivMini : i64Div ((8925843906633654008 : I64) * u8ToI64 (62 : U8)) (8 : I64) = .ok (2 : I64) := by decide
    have hlen : sliceLen bugMulOverflowOobReadInput = .ok (16 : I64) := rfl
    have hsubOk : sliceSub bugMulOverflowOobReadInput ((13 : I64) + (1 : I64)) (((13 : I64) + (1 : I64)) + (2 : I64)) =
        .ok #[(0 : U8), (0 : U8)] := by decide
    have hrb0 : read_bits_u64 #[(0 : U8), (0 : U8)] ((0 : I64) * u8ToI64 (62 : U8)) (u8ToI64 (62 : U8)) = .ok (0 : U64) := by decide
    have hrb1Ub : read_bits_u64 #[(0 : U8), (0 : U8)] ((Int64.ofInt ((0 : I64).toInt + 1)) * u8ToI64 (62 : U8)) (u8ToI64 (62 : U8)) =
        .ub "slice index out of bounds" := by decide
    simp only [hru1, hru2, hru3, hrz4, LeadinTheory.result_bind_ok, hhdrEval, Bool.false_eq_true, ↓reduceIte,
      hrem1, hdiv1, hrem8, show (u64ToI64 (3 : U64) != (3 : I64)) = false from rfl,
      show ((8925843906633654008 : I64) == (0 : I64)) = false from rfl, show ((0 : I64) != (0 : I64)) = false from rfl,
      show ((3 : I64) == (0 : I64)) = false from rfl, Bool.false_or,
      LeadinTheory.result_pure_eq, hwr0, halloc]
    rw [show (fun k => if k = stackBase + 0 then some (Array.replicate 1024 (0 : U8)) else h5 k) = h6 from rfl]
    rw [show u64ToI64 (8925843906633654008 : U64) = (8925843906633654008 : I64) by decide]
    rw [show u64ToI64 (1 : U64) = (1 : I64) by decide]
    unfold whileLoop outerCond outerBody
    simp only [show decide ((1 : I64) < (3 : I64)) = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, hrzMd, hpos7', hlen,
      show decide ((13 : I64) + (1 : I64) > (16 : I64)) = false from rfl, hbwLoop, hpos8, hwrPos8p]
    unfold rangeLoop
    simp only [show (0 : I64).toInt < (1 : I64).toInt by decide, ↓reduceIte,
      show ((1 : I64).toInt - (0 : I64).toInt).toNat = 1 from rfl]
    unfold rangeLoopNat miniDecodeBody
    have htake2 : odinMinI64 (8925843906633654008 : I64) ((3 : I64) - (1 : I64)) = (2 : I64) := by decide
    simp only [show Int64.ofInt (0 : I64).toInt = (0 : I64) from rfl,
      show ¬ ((1 : I64) ≥ (3 : I64)) by decide, Bool.false_eq_true, ↓reduceIte,
      hrdBw8p, hdivMini, hpos8p, hlen,
      show ¬ (((13 : I64) + (1 : I64)) + (2 : I64) > (16 : I64)) by decide,
      hsubOk, hwrPos9, htake2, rangeLoop, show (0 : I64).toInt < (2 : I64).toInt by decide,
      show ((2 : I64).toInt - (0 : I64).toInt).toNat = 2 from rfl,
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    unfold rangeLoopNat inner64Body
    simp only [show Int64.ofInt (0 : I64).toInt = (0 : I64) from rfl,
      hrb0, show i64ToU64 (0 : I64) = (0 : U64) from rfl, hwr1,
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    unfold rangeLoopNat
    simp only [hrb1Ub, result_bind_ub]

/-- Theorem 9 (BUG 2b — SILENT DATA FABRICATION in Unmodified `encodings.odin:75-94`):
On the 14-byte input `bugMulOverflowSilentCorruptInput` (positive `block_size = 2^61`,
`mini_count = 1`, `total = 3`, `first_val = 42`, `min_delta = 10`, `bw = 64`, with ZERO
payload bytes after `bw`), signed 64-bit multiplication `(2^61 * 64)` wraps mod `2^64`
to `0`, so `mini_bytes = 0` bypasses `pos^ + mini_bytes > len(data)`! Unmodified
`decode_delta_binary_packed_raw` returns `.ok (true, h')` (for any `fuel ≥ 2`) and
silently fabricates `[42, 52, 62]` from an empty miniblock! -/
theorem decode_delta_bug_mul_overflow_silent_corrupt
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (pos : Ptr) (out : Ptr × I64)
    (hinv : deltaHeapInv h stackBase pos out (0 : I64))
    (hout3 : (3 : Int) ≤ out.2.toInt)
    (hfuel : 2 ≤ fuel) :
    ∃ h',
      decode_delta_binary_packed_raw fuel h stackBase bugMulOverflowSilentCorruptInput pos (3 : I64) false out =
        .ok (true, h') ∧
      readSliceI64LE h' out.1 out.2 (0 : I64) = .ok (42 : I64) ∧
      readSliceI64LE h' out.1 out.2 (1 : I64) = .ok (52 : I64) ∧
      readSliceI64LE h' out.1 out.2 (2 : I64) = .ok (62 : I64) ∧
      readI64LE h' pos = .ok (14 : I64) ∧
      h' stackBase = none := by
  obtain ⟨hpos, hout, hnePosOut, hnePosStack, hneOutStack, hstkNone⟩ := hinv
  have hnotBad : (((3 : I64) < (0 : I64)) || (out.2 < (3 : I64))) = false := by
    have h1 : ¬ ((3 : I64) < (0 : I64)) := by decide
    have h2 : ¬ (out.2 < (3 : I64)) := by rw [Int64.lt_iff_toInt_lt]; show ¬ (out.2.toInt < 3); omega
    simp [h1, h2]
  rw [decode_delta_raw_eq_factored]
  simp only [hnotBad, Bool.false_eq_true, ↓reduceIte]
  have hsz : (bugMulOverflowSilentCorruptInput.size : Int) ≤ i64MaxInt := by decide
  obtain ⟨h1, hru1, hpos1, hfr1⟩ := read_uvarint_at_of_split (v := (2305843009213693952 : U64))
    (pref := #[]) (suff := #[1, 3, 84, 20, 64]) (nextPos := 9)
    hsz hpos (by decide) (by decide) rfl rfl rfl
  obtain ⟨h2, hru2, hpos2, hfr2⟩ := read_uvarint_at_of_split (v := (1 : U64))
    (pref := #[128, 128, 128, 128, 128, 128, 128, 128, 32]) (suff := #[3, 84, 20, 64]) (nextPos := 10)
    hsz hpos1 (by decide) (by decide) rfl rfl rfl
  obtain ⟨h3, hru3, hpos3, hfr3⟩ := read_uvarint_at_of_split (v := (3 : U64))
    (pref := #[128, 128, 128, 128, 128, 128, 128, 128, 32, 1]) (suff := #[84, 20, 64]) (nextPos := 11)
    hsz hpos2 (by decide) (by decide) rfl rfl rfl
  obtain ⟨h4, hrz4, hpos4, hfr4⟩ := read_zigzag_at_of_split (n := (42 : I64))
    (pref := #[128, 128, 128, 128, 128, 128, 128, 128, 32, 1, 3]) (suff := #[20, 64]) (nextPos := 12)
    hsz hpos3 (by decide) (by decide) rfl rfl rfl
  have hfr14 : ∀ k, k ≠ pos.alloc → h4 k = h k := fun k hk => by
    rw [hfr4 k hk, hfr3 k hk, hfr2 k hk, hfr1 k hk]
  have hout4 : outSliceReady h4 out := by
    obtain ⟨a, b, c, blk, hblk, hszb⟩ := hout
    exact ⟨a, b, c, blk, by rw [hfr14 out.1.alloc hnePosOut.symm]; exact hblk, hszb⟩
  obtain ⟨h5, hwr0, hout5, hrd0, hfr5, _⟩ :=
    writeSliceI64LE_ok (idx := (0 : I64)) (v := (42 : I64)) hout4 (by decide) (by show (0 : Int) < out.2.toInt; omega)
  have hstk5None : h5 (stackBase + 0) = none := by
    rw [Nat.add_zero, hfr5 stackBase hneOutStack.symm, hfr14 stackBase hnePosStack.symm]; exact hstkNone
  have halloc := allocBlock_ok_of_none (h := h5) (id := stackBase + 0) 1024 hstk5None
  let h6 : SepHeap := fun k => if k = stackBase + 0 then some (Array.replicate 1024 (0 : U8)) else h5 k
  have hpos6 : readI64LE h6 pos = .ok (12 : I64) := by
    have heq : h6 pos.alloc = h4 pos.alloc := by
      have hne0 : pos.alloc ≠ stackBase + 0 := by omega
      simp only [h6, hne0, ↓reduceIte]; exact hfr5 pos.alloc hnePosOut
    rw [readI64LE_congr heq]; exact hpos4
  obtain ⟨h7, hrzMd, hpos7, hfr7⟩ := read_zigzag_at_of_split (n := (10 : I64))
    (pref := #[128, 128, 128, 128, 128, 128, 128, 128, 32, 1, 3, 84]) (suff := #[64]) (nextPos := 13)
    hsz hpos6 (by decide) (by decide) rfl rfl rfl
  have hpos7' : readI64LE h7 pos = .ok (13 : I64) := hpos7
  have hstk7 : h7 stackBase = some (Array.replicate 1024 (0 : U8)) := by
    rw [hfr7 stackBase hnePosStack.symm]; simp [h6]
  obtain ⟨h8, hbwLoop, hpos8, hrdBw, ⟨blk8, hblk8, _⟩, hfr8⟩ :=
    bwReadLoop_single_ok stackBase bugMulOverflowSilentCorruptInput pos (2305843009213693952 : I64)
      (2305843009213693952 : U64) (42 : I64) (1 : I64) (42 : I64) (64 : I64) (10 : I64)
      true true true true true (3 : U64) (2305843009213693952 : I64)
      h7 (13 : I64) (64 : U8) (Array.replicate 1024 (0 : U8))
      (by decide) (by decide) hpos7' hstk7 (by simp) hnePosStack
  obtain ⟨h8p, hwrPos8p, hpos8p, hfr8p⟩ := writeI64LE_ok_of_read (v := (13 : I64) + (1 : I64)) hpos8
  have hrdBw8p : readArrByte h8p { alloc := stackBase + 0, offset := (0 : I64) } 1024 (0 : I64) = .ok (64 : U8) := by
    rw [readArrByte_congr (hfr8p (stackBase + 0) (by rw [Nat.add_zero]; exact hnePosStack.symm))]; exact hrdBw
  obtain ⟨h9, hwrPos9, hpos9, hfr9⟩ := writeI64LE_ok_of_read (v := ((13 : I64) + (1 : I64)) + (0 : I64)) hpos8p
  have hOut9Eq5 : h9 out.1.alloc = h5 out.1.alloc := by
    rw [hfr9 out.1.alloc hnePosOut.symm, hfr8p out.1.alloc hnePosOut.symm,
        hfr8 out.1.alloc hneOutStack, hfr7 out.1.alloc hnePosOut.symm]
    have hne0 : out.1.alloc ≠ stackBase + 0 := by omega
    simp only [h6, hne0, ↓reduceIte]
  have hout9 : outSliceReady h9 out := by
    obtain ⟨a, b, c, blk, hblk, hszb⟩ := hout5
    exact ⟨a, b, c, blk, by rw [hOut9Eq5]; exact hblk, hszb⟩
  obtain ⟨h10, hwr1, hout10, hrd1, hfr10, hother10⟩ :=
    writeSliceI64LE_ok (idx := (1 : I64) + (0 : I64)) (v := (52 : I64))
      hout9 (by decide) (by have : ((1 : I64) + (0 : I64)).toInt = 1 := rfl; omega)
  obtain ⟨h11, hwr2, _, hrd2, hfr11, hother11⟩ :=
    writeSliceI64LE_ok (idx := (1 : I64) + Int64.ofInt ((0 : I64).toInt + 1)) (v := (62 : I64))
      hout10 (by decide) (by have : ((1 : I64) + Int64.ofInt ((0 : I64).toInt + 1)).toInt = 2 := rfl; omega)
  have hblk11 : h11 (stackBase + 0) = some blk8 := by
    rw [Nat.add_zero, hfr11 stackBase hneOutStack.symm, hfr10 stackBase hneOutStack.symm,
        hfr9 stackBase hnePosStack.symm, hfr8p stackBase hnePosStack.symm]; exact hblk8
  have hfree := freeBlock_ok_of_some (h := h11) (id := stackBase + 0) (blk := blk8) hblk11
  let hFinal : SepHeap := fun k => if k = stackBase + 0 then none else h11 k
  have hFinalOutEq : hFinal out.1.alloc = h11 out.1.alloc := by
    have hne0 : out.1.alloc ≠ stackBase + 0 := by omega
    simp only [hFinal, hne0, ↓reduceIte]
  have hFinalPos : readI64LE hFinal pos = .ok (14 : I64) := by
    have heq : hFinal pos.alloc = h9 pos.alloc := by
      have hne0 : pos.alloc ≠ stackBase + 0 := by omega
      simp only [hFinal, hne0, ↓reduceIte]
      rw [hfr11 pos.alloc hnePosOut, hfr10 pos.alloc hnePosOut]
    rw [readI64LE_congr heq]; simpa using hpos9
  have hFinalOut0 : readSliceI64LE hFinal out.1 out.2 (0 : I64) = .ok (42 : I64) := by
    rw [readSliceI64LE_congr hFinalOutEq,
        hother11 (0 : I64) (by decide) (by show (0 : Int) < out.2.toInt; omega) (by decide),
        hother10 (0 : I64) (by decide) (by show (0 : Int) < out.2.toInt; omega) (by decide),
        readSliceI64LE_congr hOut9Eq5]
    exact hrd0
  have hFinalOut1 : readSliceI64LE hFinal out.1 out.2 (1 : I64) = .ok (52 : I64) := by
    rw [readSliceI64LE_congr hFinalOutEq,
        hother11 (1 : I64) (by decide) (by show (1 : Int) < out.2.toInt; omega) (by decide)]
    simpa using hrd1
  have hFinalOut2 : readSliceI64LE hFinal out.1 out.2 (2 : I64) = .ok (62 : I64) := by
    rw [readSliceI64LE_congr hFinalOutEq]; simpa using hrd2
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
  refine ⟨hFinal, ?_, hFinalOut0, hFinalOut1, hFinalOut2, hFinalPos, by simp [hFinal]⟩
  have hhdrEval : (((((((!true) || (!true)) || (!true)) || (!true)) ||
      ((2305843009213693952 : U64) == (0 : U64))) || ((1 : U64) == (0 : U64))) ||
      decide ((1 : U64) > (1024 : U64))) = false := by decide
  have hrem1 : i64Rem (u64ToI64 (2305843009213693952 : U64)) (u64ToI64 (1 : U64)) = .ok (0 : I64) := by decide
  have hdiv1 : i64Div (u64ToI64 (2305843009213693952 : U64)) (u64ToI64 (1 : U64)) = .ok (2305843009213693952 : I64) := by decide
  have hrem8 : i64Rem (2305843009213693952 : I64) (8 : I64) = .ok (0 : I64) := by decide
  have hdivMini : i64Div ((2305843009213693952 : I64) * u8ToI64 (64 : U8)) (8 : I64) = .ok (0 : I64) := by decide
  have hlen : sliceLen bugMulOverflowSilentCorruptInput = .ok (14 : I64) := rfl
  have hsubOk : sliceSub bugMulOverflowSilentCorruptInput ((13 : I64) + (1 : I64)) (((13 : I64) + (1 : I64)) + (0 : I64)) =
      .ok #[] := by decide
  have hrb0 : read_bits_u64 #[] ((0 : I64) * u8ToI64 (64 : U8)) (u8ToI64 (64 : U8)) = .ok (0 : U64) := by decide
  have hrb1 : read_bits_u64 #[] ((Int64.ofInt ((0 : I64).toInt + 1)) * u8ToI64 (64 : U8)) (u8ToI64 (64 : U8)) = .ok (0 : U64) := by decide
  have h52 : u64ToI64 (i64ToU64 (42 : I64) + (i64ToU64 (10 : I64) + (0 : U64))) = (52 : I64) := by decide
  have h62 : u64ToI64 (i64ToU64 (42 : I64) + (i64ToU64 (10 : I64) + (0 : U64)) + (i64ToU64 (10 : I64) + (0 : U64))) = (62 : I64) := by decide
  simp only [hru1, hru2, hru3, hrz4, LeadinTheory.result_bind_ok, hhdrEval, Bool.false_eq_true, ↓reduceIte,
    hrem1, hdiv1, hrem8, show (u64ToI64 (3 : U64) != (3 : I64)) = false from rfl,
    show ((2305843009213693952 : I64) == (0 : I64)) = false from rfl, show ((0 : I64) != (0 : I64)) = false from rfl,
    show ((3 : I64) == (0 : I64)) = false from rfl, Bool.false_or,
    LeadinTheory.result_pure_eq, hwr0, halloc]
  rw [show (fun k => if k = stackBase + 0 then some (Array.replicate 1024 (0 : U8)) else h5 k) = h6 from rfl]
  rw [show u64ToI64 (2305843009213693952 : U64) = (2305843009213693952 : I64) by decide]
  rw [show u64ToI64 (1 : U64) = (1 : I64) by decide]
  unfold whileLoop outerCond outerBody
  simp only [show decide ((1 : I64) < (3 : I64)) = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq, hrzMd, hpos7', hlen,
    show decide ((13 : I64) + (1 : I64) > (14 : I64)) = false from rfl, hbwLoop, hpos8, hwrPos8p]
  unfold rangeLoop
  simp only [show (0 : I64).toInt < (1 : I64).toInt by decide, ↓reduceIte,
    show ((1 : I64).toInt - (0 : I64).toInt).toNat = 1 from rfl]
  unfold rangeLoopNat miniDecodeBody
  have htake2 : odinMinI64 (2305843009213693952 : I64) ((3 : I64) - (1 : I64)) = (2 : I64) := by decide
  simp only [show Int64.ofInt (0 : I64).toInt = (0 : I64) from rfl,
    show ¬ ((1 : I64) ≥ (3 : I64)) by decide, Bool.false_eq_true, ↓reduceIte,
    hrdBw8p, hdivMini, hpos8p, hlen,
    show ¬ (((13 : I64) + (1 : I64)) + (0 : I64) > (14 : I64)) by decide,
    hsubOk, hwrPos9, htake2, rangeLoop, show (0 : I64).toInt < (2 : I64).toInt by decide,
    show ((2 : I64).toInt - (0 : I64).toInt).toNat = 2 from rfl,
    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  unfold rangeLoopNat inner64Body
  simp only [show Int64.ofInt (0 : I64).toInt = (0 : I64) from rfl,
    hrb0, h52, hwr1, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  unfold rangeLoopNat
  simp only [hrb1, h62, hwr2, LeadinTheory.result_bind_ok, rangeLoopNat]
  unfold whileLoop
  simp only [show decide ((1 : I64) + (2 : I64) < (3 : I64)) = false from rfl, Bool.not_false, ↓reduceIte,
    LeadinTheory.result_bind_ok, hfree, hFinal]

end TinyQueryVerified.Stage19DeltaProof
