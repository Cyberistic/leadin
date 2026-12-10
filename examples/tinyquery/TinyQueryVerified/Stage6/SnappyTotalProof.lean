import TinyQueryVerified.Stage6.SnappyTotalCaptured
import TinyQueryVerified.Stage6.SnappyTotalSpec
import LeadinTheory

namespace TinyQueryVerified.Stage6.SnappyTotalProof

open LeadinTrusted
open TinyQueryVerified.Stage6.SnappyTotalCaptured
open TinyQueryVerified.Stage6.SnappyTotalSpec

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

private theorem ptr_at_eq {p : Ptr} {off : I64}
    (hlo : i64MinInt ≤ p.offset.toInt + off.toInt)
    (hhi : p.offset.toInt + off.toInt ≤ i64MaxInt) :
    ptr_at p off =
      .ok { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + off.toInt) } := by
  unfold ptr_at
  simp only [ptrAdd_of_in_range hlo hhi, LeadinTheory.result_bind_ok,
    LeadinTheory.result_pure_eq]

private theorem load64_ok_iff {h : SepHeap} {p : Ptr} {v : U64} :
    load64 h p = .ok v ↔ readU64LE h p = .ok v := by
  unfold load64
  cases hr : readU64LE h p with
  | ub m => simp [hr]
  | ok v' => simp [hr]

private theorem store64_ok_iff {h h' : SepHeap} {p : Ptr} {v : U64} :
    store64 h p v = .ok h' ↔ writeU64LE h p v = .ok h' := by
  unfold store64
  cases hw : writeU64LE h p v with
  | ub m => simp [hw]
  | ok h'' => simp [hw]

private theorem load64_frame {h1 h2 : SepHeap} {p : Ptr} {v : U64}
    (hd : SepHeap.disjoint h1 h2) (hl : load64 h1 p = .ok v) :
    load64 (SepHeap.union h1 h2) p = .ok v :=
  load64_ok_iff.mpr (readU64LE_frame hd (load64_ok_iff.mp hl))

private theorem store64_frame {h1 h2 h1' : SepHeap} {p : Ptr} {v : U64}
    (hd : SepHeap.disjoint h1 h2) (hs : store64 h1 p v = .ok h1') :
    SepHeap.disjoint h1' h2 ∧
      store64 (SepHeap.union h1 h2) p v = .ok (SepHeap.union h1' h2) := by
  obtain ⟨hd', hw'⟩ := writeU64LE_frame hd (store64_ok_iff.mp hs)
  exact ⟨hd', store64_ok_iff.mpr hw'⟩

private theorem validBlockRange_shrink {h : SepHeap} {p : Ptr} {off len len' : Int}
    (hv : validBlockRange h p off len) (hlen' : 0 ≤ len') (hle : len' ≤ len) :
    validBlockRange h p off len' := by
  obtain ⟨blk, hblk, h0, hleBlk, hsz, hoff0, _hlen0, hofflen, hmax⟩ := hv
  exact ⟨blk, hblk, h0, by omega, hsz, hoff0, hlen', by omega, by omega⟩

private theorem validBlockRange_shift {h : SepHeap} {p : Ptr} {off shift len : Int}
    (hv : validBlockRange h p off len) (hshift0 : 0 ≤ shift) (hshiftle : shift ≤ len) :
    validBlockRange h p (off + shift) (len - shift) := by
  obtain ⟨blk, hblk, h0, hleBlk, hsz, hoff0, hlen0, hofflen, hmax⟩ := hv
  refine ⟨blk, hblk, by omega, by omega, hsz, by omega, by omega, by omega, by omega⟩

private theorem validBlockRange_transfer_dp {h h' : SepHeap} {dp sp : Ptr}
    {di si n off len : Int}
    (hc : copiedBytesPost h h' dp sp di si n)
    (hv : validBlockRange h dp off len) :
    validBlockRange h' dp off len := by
  obtain ⟨blk, hblk, h0, hleBlk, hsz, hoff0, hlen0, hofflen, hmax⟩ := hv
  obtain ⟨_hother, hsize, _hcopy, _hun⟩ := hc
  obtain ⟨blk', hblk', hszEq⟩ := hsize blk hblk
  have hszEqInt : (blk'.size : Int) = (blk.size : Int) := by exact_mod_cast hszEq
  exact ⟨blk', hblk', h0, by omega, by omega, hoff0, hlen0, hofflen, hmax⟩

private theorem validBlockRange_transfer_sp {h h' : SepHeap} {dp sp : Ptr}
    {di si n off len : Int} (hne : sp.alloc ≠ dp.alloc)
    (hc : copiedBytesPost h h' dp sp di si n)
    (hv : validBlockRange h sp off len) :
    validBlockRange h' sp off len := by
  obtain ⟨blk, hblk, h0, hleBlk, hsz, hoff0, hlen0, hofflen, hmax⟩ := hv
  obtain ⟨hother, _hsize, _hcopy, _hun⟩ := hc
  have hspEq : h' sp.alloc = h sp.alloc := hother sp.alloc hne
  refine ⟨blk, by rw [hspEq]; exact hblk, h0, hleBlk, hsz, hoff0, hlen0, hofflen, hmax⟩

private theorem copiedBytesPost_refl_zero {h : SepHeap} {dp sp : Ptr} {di si : Int} :
    copiedBytesPost h h dp sp di si 0 := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro blk hblk
    exact ⟨blk, hblk, rfl⟩
  · intro j hj0 hjlt
    exfalso
    omega
  · intro _off _hout _h0 _hmax
    rfl

private theorem copiedBytesPost_append {h h1 h2 : SepHeap} {dp sp : Ptr}
    {di si n m : Int} (hne : sp.alloc ≠ dp.alloc) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hd0 : 0 ≤ dp.offset.toInt + di)
    (hbound : dp.offset.toInt + di + (n + m) ≤ i64MaxInt)
    (hc1 : copiedBytesPost h h1 dp sp di si n)
    (hc2 : copiedBytesPost h1 h2 dp sp (di + n) (si + n) m) :
    copiedBytesPost h h2 dp sp di si (n + m) := by
  obtain ⟨hother1, hsize1, hcopy1, hun1⟩ := hc1
  obtain ⟨hother2, hsize2, hcopy2, hun2⟩ := hc2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hother2 k hk, hother1 k hk]
  · intro blk hblk
    obtain ⟨blk1, hblk1, hsz1⟩ := hsize1 blk hblk
    obtain ⟨blk2, hblk2, hsz2⟩ := hsize2 blk1 hblk1
    exact ⟨blk2, hblk2, by omega⟩
  · intro j hj0 hjlt
    by_cases hj : j < n
    · have h1eq := hcopy1 j hj0 hj
      have h2eq := hun2 (dp.offset.toInt + di + j) (Or.inl (by omega)) (by omega) (by omega)
      rw [h2eq, h1eq]
    · have hj2eq := hcopy2 (j - n) (by omega) (by omega)
      have hdstEq : readByte h2 { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + di + j) } = readByte h2 { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + (di + n) + (j - n)) } := by
        rw [show dp.offset.toInt + di + j =
          dp.offset.toInt + (di + n) + (j - n) by omega]
      have hsrcEq : readByte h1 { alloc := sp.alloc, offset := Int64.ofInt (sp.offset.toInt + (si + n) + (j - n)) } = readByte h { alloc := sp.alloc, offset := Int64.ofInt (sp.offset.toInt + si + j) } := by
        rw [show sp.offset.toInt + (si + n) + (j - n) =
          sp.offset.toInt + si + j by omega]
        exact readByte_congr (hother1 sp.alloc hne)
      rw [hdstEq, hj2eq, hsrcEq]
  · intro off hout hoff0 hoffmax
    rcases hout with hlt | hge
    · have e2 := hun2 off (Or.inl (by omega)) hoff0 hoffmax
      have e1 := hun1 off (Or.inl hlt) hoff0 hoffmax
      rw [e2, e1]
    · have e2 := hun2 off (Or.inr (by omega)) hoff0 hoffmax
      have e1 := hun1 off (Or.inr (by omega)) hoff0 hoffmax
      rw [e2, e1]

private theorem copy1_exists {h : SepHeap} {dp sp : Ptr} {di si : I64}
    (hd : validBlockRange h dp di.toInt 1) (hs : validBlockRange h sp si.toInt 1) :
    ∃ h' v qd qs, ptr_at dp di = .ok qd ∧ ptr_at sp si = .ok qs ∧
      readByte h qs = .ok v ∧ writeByte h qd v = .ok h' ∧
      copiedBytesPost h h' dp sp di.toInt si.toInt 1 := by
  obtain ⟨blkD, hblkD, h0D, hleD, _hszD, _hdi0, _hlenD, _hdiLen, hmaxD⟩ := hd
  obtain ⟨blkS, hblkS, h0S, hleS, _hszS, _hsi0, _hlenS, _hsiLen, hmaxS⟩ := hs
  have hqdOff : (Int64.ofInt (dp.offset.toInt + di.toInt)).toInt =
      dp.offset.toInt + di.toInt :=
    i64_ofInt_toInt_of_bounds (by omega) (by omega)
  have hqsOff : (Int64.ofInt (sp.offset.toInt + si.toInt)).toInt =
      sp.offset.toInt + si.toInt :=
    i64_ofInt_toInt_of_bounds (by omega) (by omega)
  have hrHex : ∃ v, readByte h { alloc := sp.alloc, offset := Int64.ofInt (sp.offset.toInt + si.toInt) } = .ok v := by
    refine ⟨_, readByte_of_lookup (blk := blkS) ?_ ?_ ?_⟩
    · exact hblkS
    · rw [hqsOff]; omega
    · rw [hqsOff]; omega
  obtain ⟨v, hr⟩ := hrHex
  have hwHex : ∃ h', writeByte h { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + di.toInt) } v = .ok h' := by
    refine ⟨_, writeByte_of_lookup (blk := blkD) ?_ ?_ ?_⟩
    · exact hblkD
    · rw [hqdOff]; omega
    · rw [hqdOff]; omega
  obtain ⟨h', hw⟩ := hwHex
  obtain ⟨blk0, hlt0, hblk0, _hnn0, hh'⟩ := exists_of_writeByte_eq_ok hw
  have hblkEq : blkD = blk0 := Option.some.inj (hblkD.symm.trans hblk0)
  subst hblkEq
  have hpost : copiedBytesPost h h' dp sp di.toInt si.toInt 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hh']
      simp [hk]
    · intro blk hblkIn
      have hblkEq2 : blkD = blk := Option.some.inj (hblkD.symm.trans hblkIn)
      subst hblkEq2
      have halloc' : h' dp.alloc = some (blkD.set (Int64.ofInt (dp.offset.toInt + di.toInt)).toInt.toNat v hlt0) := by
        rw [hh']
        simp
      exact ⟨_, halloc', Array.size_set hlt0⟩
    · intro j hj0 hj1
      have hjEq : j = 0 := by omega
      subst hjEq
      have e1 := readByte_writeByte_self hw
      simp only [show dp.offset.toInt + di.toInt + (0 : Int) = dp.offset.toInt + di.toInt by omega, show sp.offset.toInt + si.toInt + (0 : Int) = sp.offset.toInt + si.toInt by omega]
      rw [e1, hr]
    · intro off hout hoff0 hoffmax
      have hqOff : (Int64.ofInt off).toInt = off :=
        i64_ofInt_toInt_of_bounds hoff0 hoffmax
      have hoffNe : ({ alloc := dp.alloc, offset := Int64.ofInt off } : Ptr).offset.toInt ≠
          ({ alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + di.toInt) } : Ptr).offset.toInt := by
        intro heq
        simp only [hqOff, hqdOff] at heq
        rcases hout with hlt | hge <;> omega
      exact readByte_writeByte_other_off hw rfl hoffNe
  exact ⟨h', v, { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + di.toInt) }, { alloc := sp.alloc, offset := Int64.ofInt (sp.offset.toInt + si.toInt) }, ptr_at_eq (by unfold i64MinInt; omega) (by omega), ptr_at_eq (by unfold i64MinInt; omega) (by omega), hr, hw, hpost⟩

private theorem copy8_exists {h : SepHeap} {dp sp : Ptr} {di si : I64}
    (hd : validBlockRange h dp di.toInt 8) (hs : validBlockRange h sp si.toInt 8) :
    ∃ h' v qd qs, ptr_at dp di = .ok qd ∧ ptr_at sp si = .ok qs ∧
      load64 h qs = .ok v ∧ store64 h qd v = .ok h' ∧
      copiedBytesPost h h' dp sp di.toInt si.toInt 8 := by
  obtain ⟨blkD, hblkD, h0D, hleD, _hszD, _hdi0, _hlenD, _hdiLen, hmaxD⟩ := hd
  obtain ⟨blkS, hblkS, h0S, hleS, _hszS, _hsi0, _hlenS, _hsiLen, hmaxS⟩ := hs
  have hqdOff : (Int64.ofInt (dp.offset.toInt + di.toInt)).toInt =
      dp.offset.toInt + di.toInt :=
    i64_ofInt_toInt_of_bounds (by omega) (by omega)
  have hqsOff : (Int64.ofInt (sp.offset.toInt + si.toInt)).toInt =
      sp.offset.toInt + si.toInt :=
    i64_ofInt_toInt_of_bounds (by omega) (by omega)
  have hrHex : ∃ v, readU64LE h { alloc := sp.alloc, offset := Int64.ofInt (sp.offset.toInt + si.toInt) } = .ok v := by
    refine ⟨_, readU64LE_of_lookup (blk := blkS) ?_ ?_ ?_⟩
    · exact hblkS
    · rw [hqsOff]; omega
    · rw [hqsOff]; omega
  obtain ⟨v, hr⟩ := hrHex
  have hwHex : ∃ h', writeU64LE h { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + di.toInt) } v = .ok h' := by
    refine ⟨_, writeU64LE_of_lookup (blk := blkD) ?_ ?_ ?_⟩
    · exact hblkD
    · rw [hqdOff]; omega
    · rw [hqdOff]; omega
  obtain ⟨h', hw⟩ := hwHex
  obtain ⟨blk0, _hle0, hblk0, _hnn0, hh'⟩ := exists_of_writeU64LE_eq_ok hw
  have hblkEq : blkD = blk0 := Option.some.inj (hblkD.symm.trans hblk0)
  subst hblkEq
  obtain ⟨hcopied, hun⟩ :=
    LeadinTheory.readU64LE_writeU64LE_copies_8_bytes (sp := { alloc := sp.alloc, offset := Int64.ofInt (sp.offset.toInt + si.toInt) }) (dp := { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + di.toInt) }) (sblk := blkS) hblkS hr hw
  have hpost : copiedBytesPost h h' dp sp di.toInt si.toInt 8 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hh']
      simp [hk]
    · intro blk hblkIn
      have hblkEq2 : blkD = blk := Option.some.inj (hblkD.symm.trans hblkIn)
      subst hblkEq2
      have halloc' : h' dp.alloc = some (writeU64Block blkD (Int64.ofInt (dp.offset.toInt + di.toInt)).toInt.toNat v) := by
        rw [hh']
        simp
      exact ⟨_, halloc', writeU64Block_size blkD _ v⟩
    · intro j hj0 hjlt
      have hqOffJ : (Int64.ofInt (dp.offset.toInt + di.toInt + j)).toInt =
          dp.offset.toInt + di.toInt + j :=
        i64_ofInt_toInt_of_bounds (by omega) (by omega)
      have hrOffJ : (Int64.ofInt (sp.offset.toInt + si.toInt + j)).toInt =
          sp.offset.toInt + si.toInt + j :=
        i64_ofInt_toInt_of_bounds (by omega) (by omega)
      exact (hcopied j.toNat { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + di.toInt + j) } { alloc := sp.alloc, offset := Int64.ofInt (sp.offset.toInt + si.toInt + j) } (by omega) rfl (by show (Int64.ofInt (dp.offset.toInt + di.toInt + j)).toInt = (Int64.ofInt (dp.offset.toInt + di.toInt)).toInt + (j.toNat : Int); rw [hqOffJ, hqdOff]; omega) rfl (by show (Int64.ofInt (sp.offset.toInt + si.toInt + j)).toInt = (Int64.ofInt (sp.offset.toInt + si.toInt)).toInt + (j.toNat : Int); rw [hrOffJ, hqsOff]; omega)).2
    · intro off hout hoff0 hoffmax
      have hqOff : (Int64.ofInt off).toInt = off :=
        i64_ofInt_toInt_of_bounds hoff0 hoffmax
      refine hun _ (Or.inr ⟨rfl, ?_⟩)
      intro jj hjj heq
      simp only [hqOff, hqdOff] at heq
      have hjjInt : (jj : Int) < 8 := by omega
      have hjj0 : (0 : Int) ≤ (jj : Int) := by omega
      rcases hout with hlt | hge <;> omega
  exact ⟨h', v, { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + di.toInt) }, { alloc := sp.alloc, offset := Int64.ofInt (sp.offset.toInt + si.toInt) }, ptr_at_eq (by unfold i64MinInt; omega) (by omega), ptr_at_eq (by unfold i64MinInt; omega) (by omega), load64_ok_iff.mpr hr, store64_ok_iff.mpr hw, hpost⟩

private theorem move16_exists {h : SepHeap} {dp sp : Ptr} {di si : I64}
    (hne : dp.alloc ≠ sp.alloc)
    (hd : validBlockRange h dp di.toInt 16) (hs : validBlockRange h sp si.toInt 16) :
    ∃ h', move16 h dp sp di si = .ok h' ∧
      copiedBytesPost h h' dp sp di.toInt si.toInt 16 := by
  have hdInfo := hd
  obtain ⟨_blkD, _hblkD, h0D, _hleD, _hszD, hdi0, _hlenD, hdiLen, hmaxD⟩ := hdInfo
  have hsInfo := hs
  obtain ⟨_blkS, _hblkS, h0S, _hleS, _hszS, hsi0, _hlenS, hsiLen, hmaxS⟩ := hsInfo
  have haddD8 : (di + (8 : I64)).toInt = di.toInt + 8 :=
    i64_add_const_toInt (c := 8) rfl (by unfold i64MinInt; omega) (by omega)
  have haddS8 : (si + (8 : I64)).toInt = si.toInt + 8 :=
    i64_add_const_toInt (c := 8) rfl (by unfold i64MinInt; omega) (by omega)
  obtain ⟨h1, _v1, _qd1, _qs1, hptrD1, hptrS1, hload1, hstore1, hc1⟩ :=
    copy8_exists (validBlockRange_shrink hd (by omega) (by omega))
      (validBlockRange_shrink hs (by omega) (by omega))
  have hd1 : validBlockRange h1 dp di.toInt 16 :=
    validBlockRange_transfer_dp hc1 hd
  have hs1 : validBlockRange h1 sp si.toInt 16 :=
    validBlockRange_transfer_sp (fun hh => hne hh.symm) hc1 hs
  have hd1_8 : validBlockRange h1 dp (di + (8 : I64)).toInt 8 := by
    rw [haddD8]
    exact validBlockRange_shift hd1 (by omega) (by omega)
  have hs1_8 : validBlockRange h1 sp (si + (8 : I64)).toInt 8 := by
    rw [haddS8]
    exact validBlockRange_shift hs1 (by omega) (by omega)
  obtain ⟨h2, _v2, _qd2, _qs2, hptrD2, hptrS2, hload2, hstore2, hc2⟩ :=
    copy8_exists hd1_8 hs1_8
  rw [haddD8, haddS8] at hc2
  have hcApp := copiedBytesPost_append (fun hh => hne hh.symm) (by omega) (by omega)
    h0D (by omega) hc1 hc2
  refine ⟨h2, ?_, by simpa using hcApp⟩
  unfold move16
  simp only [hptrD1, hptrS1, hload1, hstore1, hptrD2, hptrS2, hload2, hstore2,
    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]

theorem load64_dangling_ub : ∀ p : Ptr,
    load64 SepHeap.empty p = .ub "dangling pointer dereference" := by
  intro p
  have hr : readU64LE SepHeap.empty p = .ub "dangling pointer dereference" := rfl
  unfold load64
  simp [hr]

theorem move16_copies_16_disjoint : ∀ (h : SepHeap) (dp sp : Ptr) (di si : I64),
    dp.alloc ≠ sp.alloc →
    validBlockRange h dp di.toInt 16 →
    validBlockRange h sp si.toInt 16 →
    ∃ h', move16 h dp sp di si = .ok h' ∧
      copiedBytesPost h h' dp sp di.toInt si.toInt 16 := by
  intro h dp sp di si hne hd hs
  exact move16_exists hne hd hs

private theorem move16_frame {h1 h2 : SepHeap} {dp sp : Ptr} {di si : I64}
    {h1' : SepHeap} (hd : SepHeap.disjoint h1 h2)
    (hmove : move16 h1 dp sp di si = .ok h1') :
    SepHeap.disjoint h1' h2 ∧
      move16 (SepHeap.union h1 h2) dp sp di si = .ok (SepHeap.union h1' h2) := by
  unfold move16 at hmove
  cases hpD1 : ptr_at dp di with
  | ub m => simp [hpD1] at hmove
  | ok qd1 =>
    cases hpS1 : ptr_at sp si with
    | ub m => simp [hpD1, hpS1] at hmove
    | ok qs1 =>
      cases hl1 : load64 h1 qs1 with
      | ub m => simp [hpD1, hpS1, hl1] at hmove
      | ok v1 =>
        cases hs1 : store64 h1 qd1 v1 with
        | ub m => simp [hpD1, hpS1, hl1, hs1] at hmove
        | ok hmid =>
          simp only [hpD1, hpS1, hl1, hs1, LeadinTheory.result_bind_ok] at hmove
          cases hpD2 : ptr_at dp (di + (8 : I64)) with
          | ub m => simp [hpD2] at hmove
          | ok qd2 =>
            cases hpS2 : ptr_at sp (si + (8 : I64)) with
            | ub m => simp [hpD2, hpS2] at hmove
            | ok qs2 =>
              cases hl2 : load64 hmid qs2 with
              | ub m => simp [hpD2, hpS2, hl2] at hmove
              | ok v2 =>
                cases hs2 : store64 hmid qd2 v2 with
                | ub m => simp [hpD2, hpS2, hl2, hs2] at hmove
                | ok hfin =>
                  simp only [hpD2, hpS2, hl2, hs2, LeadinTheory.result_bind_ok,
                    LeadinTheory.result_pure_eq] at hmove
                  have hh1 : hfin = h1' := Result.ok.inj hmove
                  subst hh1
                  obtain ⟨hdMid, hs1U⟩ := store64_frame hd hs1
                  have hl1U := load64_frame hd hl1
                  obtain ⟨hdFin, hs2U⟩ := store64_frame hdMid hs2
                  have hl2U := load64_frame hdMid hl2
                  refine ⟨hdFin, ?_⟩
                  unfold move16
                  simp only [hpD1, hpS1, hl1U, hs1U, hpD2, hpS2, hl2U, hs2U,
                    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]

theorem move16_sep_frame : ∀ (h1 h2 : SepHeap) (dp sp : Ptr) (di si : I64)
    (h1' : SepHeap), SepHeap.disjoint h1 h2 →
    move16 h1 dp sp di si = .ok h1' →
    SepHeap.disjoint h1' h2 ∧
      move16 (SepHeap.union h1 h2) dp sp di si = .ok (SepHeap.union h1' h2) := by
  intro h1 h2 dp sp di si h1' hd hmove
  exact move16_frame hd hmove


private theorem loop1_step_aux : ∀ (rem : Nat) (cur : Int) (h0 hcur : SepHeap) (dp sp : Ptr)
    (di si n kcur : I64), dp.alloc ≠ sp.alloc →
    validBlockRange h0 dp di.toInt n.toInt →
    validBlockRange h0 sp si.toInt n.toInt →
    n.toInt + 32 ≤ i64MaxInt →
    di.toInt + n.toInt + 32 ≤ i64MaxInt →
    si.toInt + n.toInt + 32 ≤ i64MaxInt →
    copiedBytesPost h0 hcur dp sp di.toInt si.toInt kcur.toInt →
    0 ≤ kcur.toInt → kcur.toInt ≤ n.toInt →
    cur = kcur.toInt →
    kcur.toInt + (rem : Int) ≤ n.toInt →
    ∃ h' k', @stepLoopNat (SepHeap × I64) SepHeap cur 1 rem (hcur, kcur) (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
        let (__bst_21_h, __bst_21_k) := __bst_21
        let mut h : SepHeap := __bst_21_h
        let mut k : I64 := __bst_21_k
        let __hst_22 : SepHeap := (← writeByte h ((← ptr_at (dp) ((di + k)))) ((← readByte h ((← ptr_at (sp) ((si + k)))))))
        h := __hst_22
        let __asgn_23 : I64 := (1 : I64)
        let __upd_24 : I64 := (k + __asgn_23)
        k := __upd_24
        return LoopStep.cont (h, k)) = .ok (.done (h', k')) ∧
      copiedBytesPost h0 h' dp sp di.toInt si.toInt k'.toInt ∧
      k'.toInt = kcur.toInt + (rem : Int) := by
  intro rem
  induction rem with
  | zero =>
    intro cur h0 hcur dp sp di si n kcur _hne _hd0 _hs0 _hnb _hdb _hsb hcopied
      _hk0 _hkle _hcurEq _hrem
    refine ⟨hcur, kcur, rfl, hcopied, by simp⟩
  | succ rem ih =>
    intro cur h0 hcur dp sp di si n kcur hne hd0 hs0 hnb hdb hsb hcopied hk0 hkle hcurEq hrem
    have hdInfo := hd0
    obtain ⟨_blkD, _hblkD, h0D, _hleD, _hszD, hdi0, _hlenD, _hdiLen, _hmaxD⟩ := hdInfo
    have hsInfo := hs0
    obtain ⟨_blkS, _hblkS, h0S, _hleS, _hszS, hsi0, _hlenS, _hsiLen, _hmaxS⟩ := hsInfo
    have hklt : kcur.toInt < n.toInt := by omega
    have haddDk : (di + kcur).toInt = di.toInt + kcur.toInt :=
      i64_add_toInt_of_max (by unfold i64MinInt; omega) (by omega)
    have haddSk : (si + kcur).toInt = si.toInt + kcur.toInt :=
      i64_add_toInt_of_max (by unfold i64MinInt; omega) (by omega)
    have hdcur : validBlockRange hcur dp di.toInt n.toInt :=
      validBlockRange_transfer_dp hcopied hd0
    have hscur : validBlockRange hcur sp si.toInt n.toInt :=
      validBlockRange_transfer_sp (fun hh => hne hh.symm) hcopied hs0
    have hd1 : validBlockRange hcur dp (di + kcur).toInt 1 := by
      rw [haddDk]
      exact validBlockRange_shrink
        (validBlockRange_shift hdcur hk0 hkle) (by omega) (by omega)
    have hs1 : validBlockRange hcur sp (si + kcur).toInt 1 := by
      rw [haddSk]
      exact validBlockRange_shrink
        (validBlockRange_shift hscur hk0 hkle) (by omega) (by omega)
    obtain ⟨hnext, _v, _qd, _qs, hptrD, hptrS, hread, hwrite, hcseg⟩ :=
      copy1_exists hd1 hs1
    rw [haddDk, haddSk] at hcseg
    have hcopiedNext : copiedBytesPost h0 hnext dp sp di.toInt si.toInt
        (kcur.toInt + 1) :=
      copiedBytesPost_append (fun hh => hne hh.symm) hk0 (by omega) h0D
        (by omega) hcopied hcseg
    have haddK1 : (kcur + (1 : I64)).toInt = kcur.toInt + 1 :=
      i64_add_const_toInt (c := 1) rfl (by unfold i64MinInt; omega) (by omega)
    have hcopiedNext' : copiedBytesPost h0 hnext dp sp di.toInt si.toInt
        (kcur + (1 : I64)).toInt := by
      rw [haddK1]
      exact hcopiedNext
    obtain ⟨hf, kf, hloopEq, hcopiedF, hkfEq⟩ := ih (cur + 1) h0 hnext dp sp di si n
      (kcur + (1 : I64)) hne hd0 hs0 hnb hdb hsb hcopiedNext'
      (by rw [haddK1]; omega) (by rw [haddK1]; omega)
      (by rw [haddK1]; omega) (by rw [haddK1]; omega)
    refine ⟨hf, kf, ?_, hcopiedF, ?_⟩
    · unfold stepLoopNat
      simp only [hptrS, hread, hptrD, hwrite,
        LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      exact hloopEq
    · rw [hkfEq, haddK1]
      omega

private theorem loop1_lt_aux (h0 hcur : SepHeap) (dp sp : Ptr)
    (di si n kcur : I64) (hne : dp.alloc ≠ sp.alloc)
    (hd0 : validBlockRange h0 dp di.toInt n.toInt)
    (hs0 : validBlockRange h0 sp si.toInt n.toInt)
    (hnb : n.toInt + 32 ≤ i64MaxInt)
    (hdb : di.toInt + n.toInt + 32 ≤ i64MaxInt)
    (hsb : si.toInt + n.toInt + 32 ≤ i64MaxInt)
    (hcopied : copiedBytesPost h0 hcur dp sp di.toInt si.toInt kcur.toInt)
    (hk0 : 0 ≤ kcur.toInt) (hkle : kcur.toInt ≤ n.toInt) :
    ∃ hf kf, @stepLoopLt (SepHeap × I64) SepHeap kcur n (1 : I64) (hcur, kcur) (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
        let (__bst_21_h, __bst_21_k) := __bst_21
        let mut h : SepHeap := __bst_21_h
        let mut k : I64 := __bst_21_k
        let __hst_22 : SepHeap := (← writeByte h ((← ptr_at (dp) ((di + k)))) ((← readByte h ((← ptr_at (sp) ((si + k)))))))
        h := __hst_22
        let __asgn_23 : I64 := (1 : I64)
        let __upd_24 : I64 := (k + __asgn_23)
        k := __upd_24
        return LoopStep.cont (h, k)) =
        .ok (.done (hf, kf)) ∧
      copiedBytesPost h0 hf dp sp di.toInt si.toInt kf.toInt ∧
      kf.toInt = n.toInt := by
  by_cases hklt : kcur.toInt < n.toInt
  · have hcast : ((((n.toInt - kcur.toInt - 1) / (1 : I64).toInt + 1).toNat) : Int) =
        n.toInt - kcur.toInt := by
      have h1i : ((1 : I64).toInt) = 1 := rfl
      rw [h1i]
      have heq : (n.toInt - kcur.toInt - 1) / (1 : Int) + 1 = n.toInt - kcur.toInt := by
        omega
      rw [heq]
      exact Int.toNat_of_nonneg (by omega)
    obtain ⟨hf, kf, hloopEq, hcopiedF, hkfEq⟩ := loop1_step_aux
      (((n.toInt - kcur.toInt - 1) / (1 : I64).toInt + 1).toNat) kcur.toInt
      h0 hcur dp sp di si n kcur hne hd0 hs0 hnb hdb hsb hcopied hk0 hkle rfl
      (by rw [hcast]; omega)
    refine ⟨hf, kf, ?_, hcopiedF, by rw [hkfEq, hcast]; omega⟩
    unfold stepLoopLt
    have h1i : ((1 : I64).toInt) = 1 := rfl
    have hstepPos : ¬ ((1 : I64).toInt ≤ 0) := by rw [h1i]; omega
    simp only [hstepPos, hklt, ↓reduceIte]
    exact hloopEq
  · have hkEq : kcur.toInt = n.toInt := by omega
    refine ⟨hcur, kcur, ?_, hcopied, hkEq⟩
    unfold stepLoopLt
    have h1i : ((1 : I64).toInt) = 1 := rfl
    have hstepPos : ¬ ((1 : I64).toInt ≤ 0) := by rw [h1i]; omega
    simp only [hstepPos, hklt, ↓reduceIte]

private theorem loop32_step_aux : ∀ (rem : Nat) (cur : Int) (h0 hcur : SepHeap) (dp sp : Ptr)
    (di si n kcur : I64), dp.alloc ≠ sp.alloc →
    validBlockRange h0 dp di.toInt n.toInt →
    validBlockRange h0 sp si.toInt n.toInt →
    n.toInt + 32 ≤ i64MaxInt →
    di.toInt + n.toInt + 32 ≤ i64MaxInt →
    si.toInt + n.toInt + 32 ≤ i64MaxInt →
    copiedBytesPost h0 hcur dp sp di.toInt si.toInt kcur.toInt →
    0 ≤ kcur.toInt → kcur.toInt ≤ n.toInt →
    cur = kcur.toInt →
    kcur.toInt + 32 * (rem : Int) ≤ n.toInt →
    ∃ h' k', @stepLoopNat (SepHeap × I64) SepHeap cur 32 rem (hcur, kcur) (fun (_step_idx : I64) (__bst_7 : (SepHeap × I64)) => do
        let (__bst_7_h, __bst_7_k) := __bst_7
        let mut h : SepHeap := __bst_7_h
        let mut k : I64 := __bst_7_k
        let __hupd_8 : SepHeap := (← move16 h (dp) (sp) ((di + k)) ((si + k)))
        h := __hupd_8
        let __hupd_9 : SepHeap := (← move16 h (dp) (sp) (((di + k) + (16 : I64))) (((si + k) + (16 : I64))))
        h := __hupd_9
        let __asgn_10 : I64 := (32 : I64)
        let __upd_11 : I64 := (k + __asgn_10)
        k := __upd_11
        return LoopStep.cont (h, k)) = .ok (.done (h', k')) ∧
      copiedBytesPost h0 h' dp sp di.toInt si.toInt k'.toInt ∧
      k'.toInt = kcur.toInt + 32 * (rem : Int) := by
  intro rem
  induction rem with
  | zero =>
    intro cur h0 hcur dp sp di si n kcur _hne _hd0 _hs0 _hnb _hdb _hsb hcopied
      _hk0 _hkle _hcurEq _hrem
    refine ⟨hcur, kcur, rfl, hcopied, by simp⟩
  | succ rem ih =>
    intro cur h0 hcur dp sp di si n kcur hne hd0 hs0 hnb hdb hsb hcopied hk0 hkle hcurEq hrem
    have hdInfo := hd0
    obtain ⟨_blkD, _hblkD, h0D, _hleD, _hszD, hdi0, _hlenD, _hdiLen, _hmaxD⟩ := hdInfo
    have hsInfo := hs0
    obtain ⟨_blkS, _hblkS, h0S, _hleS, _hszS, hsi0, _hlenS, _hsiLen, _hmaxS⟩ := hsInfo
    have hk32 : kcur.toInt + 32 ≤ n.toInt := by omega
    have haddDk : (di + kcur).toInt = di.toInt + kcur.toInt :=
      i64_add_toInt_of_max (by unfold i64MinInt; omega) (by omega)
    have haddSk : (si + kcur).toInt = si.toInt + kcur.toInt :=
      i64_add_toInt_of_max (by unfold i64MinInt; omega) (by omega)
    have haddDk16 : ((di + kcur) + (16 : I64)).toInt = di.toInt + (kcur.toInt + 16) := by
      have hstep : ((di + kcur) + (16 : I64)).toInt = (di + kcur).toInt + 16 :=
        i64_add_const_toInt (c := 16) rfl (by unfold i64MinInt; omega) (by omega)
      omega
    have haddSk16 : ((si + kcur) + (16 : I64)).toInt = si.toInt + (kcur.toInt + 16) := by
      have hstep : ((si + kcur) + (16 : I64)).toInt = (si + kcur).toInt + 16 :=
        i64_add_const_toInt (c := 16) rfl (by unfold i64MinInt; omega) (by omega)
      omega
    have hdcur : validBlockRange hcur dp di.toInt n.toInt :=
      validBlockRange_transfer_dp hcopied hd0
    have hscur : validBlockRange hcur sp si.toInt n.toInt :=
      validBlockRange_transfer_sp (fun hh => hne hh.symm) hcopied hs0
    have hd16 : validBlockRange hcur dp (di + kcur).toInt 16 := by
      rw [haddDk]
      exact validBlockRange_shrink
        (validBlockRange_shift hdcur hk0 hkle) (by omega) (by omega)
    have hs16 : validBlockRange hcur sp (si + kcur).toInt 16 := by
      rw [haddSk]
      exact validBlockRange_shrink
        (validBlockRange_shift hscur hk0 hkle) (by omega) (by omega)
    obtain ⟨hmid, hmove1, hcseg1⟩ := move16_exists hne hd16 hs16
    rw [haddDk, haddSk] at hcseg1
    have hcopiedMid : copiedBytesPost h0 hmid dp sp di.toInt si.toInt
        (kcur.toInt + 16) :=
      copiedBytesPost_append (fun hh => hne hh.symm) hk0 (by omega) h0D
        (by omega) hcopied hcseg1
    have hdmid : validBlockRange hmid dp di.toInt n.toInt :=
      validBlockRange_transfer_dp hcseg1 hdcur
    have hsmid : validBlockRange hmid sp si.toInt n.toInt :=
      validBlockRange_transfer_sp (fun hh => hne hh.symm) hcseg1 hscur
    have hd16_2 : validBlockRange hmid dp ((di + kcur) + (16 : I64)).toInt 16 := by
      rw [haddDk16]
      exact validBlockRange_shrink
        (validBlockRange_shift hdmid (by omega) (by omega)) (by omega) (by omega)
    have hs16_2 : validBlockRange hmid sp ((si + kcur) + (16 : I64)).toInt 16 := by
      rw [haddSk16]
      exact validBlockRange_shrink
        (validBlockRange_shift hsmid (by omega) (by omega)) (by omega) (by omega)
    obtain ⟨hnext, hmove2, hcseg2⟩ := move16_exists hne hd16_2 hs16_2
    rw [haddDk16, haddSk16] at hcseg2
    have hcopiedNext : copiedBytesPost h0 hnext dp sp di.toInt si.toInt
        (kcur.toInt + 32) := by
      have hh := copiedBytesPost_append (fun hh' => hne hh'.symm) (by omega)
        (by omega) h0D (by omega) hcopiedMid hcseg2
      rwa [show (kcur.toInt + 16) + 16 = kcur.toInt + 32 by omega] at hh
    have haddK32 : (kcur + (32 : I64)).toInt = kcur.toInt + 32 :=
      i64_add_const_toInt (c := 32) rfl (by unfold i64MinInt; omega) (by omega)
    have hcopiedNext' : copiedBytesPost h0 hnext dp sp di.toInt si.toInt
        (kcur + (32 : I64)).toInt := by
      rw [haddK32]
      exact hcopiedNext
    obtain ⟨hf, kf, hloopEq, hcopiedF, hkfEq⟩ := ih (cur + 32) h0 hnext dp sp
      di si n (kcur + (32 : I64)) hne hd0 hs0 hnb hdb hsb hcopiedNext'
      (by rw [haddK32]; omega) (by rw [haddK32]; omega)
      (by rw [haddK32]; omega) (by rw [haddK32]; omega)
    refine ⟨hf, kf, ?_, hcopiedF, ?_⟩
    · unfold stepLoopNat
      simp only [hmove1, hmove2,
        LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      exact hloopEq
    · rw [hkfEq, haddK32]
      omega

private theorem loop32_window_aux (h0 : SepHeap) (dp sp : Ptr) (di si n : I64)
    (hne : dp.alloc ≠ sp.alloc)
    (hd0 : validBlockRange h0 dp di.toInt n.toInt)
    (hs0 : validBlockRange h0 sp si.toInt n.toInt)
    (hnb : n.toInt + 32 ≤ i64MaxInt)
    (hdb : di.toInt + n.toInt + 32 ≤ i64MaxInt)
    (hsb : si.toInt + n.toInt + 32 ≤ i64MaxInt) :
    ∃ ha ka, @stepLoopWindow (SepHeap × I64) SepHeap (0 : I64) n 32 32 (h0, (0 : I64)) (fun (_step_idx : I64) (__bst_7 : (SepHeap × I64)) => do
        let (__bst_7_h, __bst_7_k) := __bst_7
        let mut h : SepHeap := __bst_7_h
        let mut k : I64 := __bst_7_k
        let __hupd_8 : SepHeap := (← move16 h (dp) (sp) ((di + k)) ((si + k)))
        h := __hupd_8
        let __hupd_9 : SepHeap := (← move16 h (dp) (sp) (((di + k) + (16 : I64))) (((si + k) + (16 : I64))))
        h := __hupd_9
        let __asgn_10 : I64 := (32 : I64)
        let __upd_11 : I64 := (k + __asgn_10)
        k := __upd_11
        return LoopStep.cont (h, k)) =
        .ok (.done (ha, ka)) ∧
      copiedBytesPost h0 ha dp sp di.toInt si.toInt ka.toInt ∧
      0 ≤ ka.toInt ∧ ka.toInt ≤ n.toInt ∧ n.toInt < ka.toInt + 32 := by
  have hdInfo := hd0
  obtain ⟨_blkD, _hblkD, h0D, _hleD, _hszD, _hdi0, hlen0, _hdiLen, _hmaxD⟩ := hdInfo
  have h0i : ((0 : I64).toInt) = 0 := rfl
  have h32i : ((32 : I64).toInt) = 32 := rfl
  by_cases h32 : 32 ≤ n.toInt
  · have hcast : ((((n.toInt - (32 : I64).toInt - (0 : I64).toInt) /
        (32 : I64).toInt + 1).toNat) : Int) = (n.toInt - 32) / 32 + 1 := by
      rw [h32i, h0i]
      omega
    obtain ⟨ha, ka, hloopEq, hcopiedA, hkfEq⟩ := loop32_step_aux
      (((n.toInt - (32 : I64).toInt - (0 : I64).toInt) / (32 : I64).toInt + 1).toNat)
      ((0 : I64).toInt) h0 h0 dp sp di si n (0 : I64) hne hd0 hs0 hnb hdb hsb
      copiedBytesPost_refl_zero (by simp) (by rw [h0i]; omega) rfl
      (by rw [hcast, h0i]; omega)
    refine ⟨ha, ka, ?_, hcopiedA, ?_, ?_, ?_⟩
    · unfold stepLoopWindow
      have hstepPos : ¬ ((32 : I64).toInt ≤ 0) := by rw [h32i]; omega
      have hcond : (0 : I64).toInt + (32 : I64).toInt ≤ n.toInt := by
        rw [h0i, h32i]; omega
      simp only [hstepPos, hcond, ↓reduceIte]
      exact hloopEq
    · omega
    · rw [hkfEq, hcast, h0i]; omega
    · rw [hkfEq, hcast, h0i]; omega
  · refine ⟨h0, (0 : I64), ?_, copiedBytesPost_refl_zero, by simp, by rw [h0i]; omega, ?_⟩
    · unfold stepLoopWindow
      have hstepPos : ¬ ((32 : I64).toInt ≤ 0) := by rw [h32i]; omega
      have hcond : ¬ ((0 : I64).toInt + (32 : I64).toInt ≤ n.toInt) := by
        rw [h0i, h32i]; omega
      simp only [hstepPos, hcond, ↓reduceIte]
    · rw [h0i]; omega

private theorem tail_after_16_exists (h0 hk : SepHeap)
    (dp sp : Ptr) (di si n kk : I64) (hne : dp.alloc ≠ sp.alloc)
    (hd0 : validBlockRange h0 dp di.toInt n.toInt)
    (hs0 : validBlockRange h0 sp si.toInt n.toInt)
    (hnb : n.toInt + 32 ≤ i64MaxInt)
    (hdb : di.toInt + n.toInt + 32 ≤ i64MaxInt)
    (hsb : si.toInt + n.toInt + 32 ≤ i64MaxInt)
    (hcopied : copiedBytesPost h0 hk dp sp di.toInt si.toInt kk.toInt)
    (hk0 : 0 ≤ kk.toInt) (hkle : kk.toInt ≤ n.toInt) :
    ∃ hf, (do
      let mut h : SepHeap := hk
      let mut k : I64 := kk
      if ((k + (8 : I64)) <= n) then do
        let __hupd_17 : SepHeap := (← store64 h ((← ptr_at (dp) ((di + k)))) ((← load64 h ((← ptr_at (sp) ((si + k)))))))
        h := __hupd_17
        let __asgn_18 : I64 := (8 : I64)
        let __upd_19 : I64 := (k + __asgn_18)
        k := __upd_19
      match ← @stepLoopLt (SepHeap × I64) SepHeap k n (1 : I64) (h, k) (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
        let (__bst_21_h, __bst_21_k) := __bst_21
        let mut h : SepHeap := __bst_21_h
        let mut k : I64 := __bst_21_k
        let __hst_22 : SepHeap := (← writeByte h ((← ptr_at (dp) ((di + k)))) ((← readByte h ((← ptr_at (sp) ((si + k)))))))
        h := __hst_22
        let __asgn_23 : I64 := (1 : I64)
        let __upd_24 : I64 := (k + __asgn_23)
        k := __upd_24
        return LoopStep.cont (h, k)) with
      | .ret __lret_25 => return __lret_25
      | .done __ldone_26 => do
        let (__ldone_26_h, __ldone_26_k) := __ldone_26
        h := __ldone_26_h
        k := __ldone_26_k
      return h) = .ok hf ∧
      copiedBytesPost h0 hf dp sp di.toInt si.toInt n.toInt := by
  have hdInfo := hd0
  obtain ⟨_blkD, _hblkD, h0D, _hleD, _hszD, hdi0, _hlenD, _hdiLen, _hmaxD⟩ := hdInfo
  have hsInfo := hs0
  obtain ⟨_blkS, _hblkS, h0S, _hleS, _hszS, hsi0, _hlenS, _hsiLen, _hmaxS⟩ := hsInfo
  have haddK8 : (kk + (8 : I64)).toInt = kk.toInt + 8 :=
    i64_add_const_toInt (c := 8) rfl (by unfold i64MinInt; omega) (by omega)
  by_cases hk8 : kk.toInt + 8 ≤ n.toInt
  · have hle8 : (kk + (8 : I64)) ≤ n :=
      Int64.le_iff_toInt_le.mpr (by rw [haddK8]; exact hk8)
    have haddDk : (di + kk).toInt = di.toInt + kk.toInt :=
      i64_add_toInt_of_max (by unfold i64MinInt; omega) (by omega)
    have haddSk : (si + kk).toInt = si.toInt + kk.toInt :=
      i64_add_toInt_of_max (by unfold i64MinInt; omega) (by omega)
    have hdcur : validBlockRange hk dp di.toInt n.toInt :=
      validBlockRange_transfer_dp hcopied hd0
    have hscur : validBlockRange hk sp si.toInt n.toInt :=
      validBlockRange_transfer_sp (fun hh => hne hh.symm) hcopied hs0
    have hd8 : validBlockRange hk dp (di + kk).toInt 8 := by
      rw [haddDk]
      exact validBlockRange_shrink
        (validBlockRange_shift hdcur hk0 hkle) (by omega) (by omega)
    have hs8 : validBlockRange hk sp (si + kk).toInt 8 := by
      rw [haddSk]
      exact validBlockRange_shrink
        (validBlockRange_shift hscur hk0 hkle) (by omega) (by omega)
    obtain ⟨hk8heap, _v, _qd, _qs, hptrD, hptrS, hload, hstore, hcseg⟩ :=
      copy8_exists hd8 hs8
    rw [haddDk, haddSk] at hcseg
    have hcopied8 : copiedBytesPost h0 hk8heap dp sp di.toInt si.toInt
        (kk.toInt + 8) :=
      copiedBytesPost_append (fun hh => hne hh.symm) hk0 (by omega) h0D
        (by omega) hcopied hcseg
    have hcopied8' : copiedBytesPost h0 hk8heap dp sp di.toInt si.toInt
        (kk + (8 : I64)).toInt := by
      rw [haddK8]
      exact hcopied8
    obtain ⟨hf, kf, hloopEq, hcopiedF, hkfEq⟩ := loop1_lt_aux h0 hk8heap dp sp
      di si n (kk + (8 : I64)) hne hd0 hs0 hnb hdb hsb hcopied8'
      (by rw [haddK8]; omega) (by rw [haddK8]; omega)
    refine ⟨hf, ?_, by rw [hkfEq] at hcopiedF; exact hcopiedF⟩
    simp only [hle8, ↓reduceIte, hptrS, hload, hptrD, hstore,
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    rw [show @stepLoopLt (SepHeap × I64) SepHeap (kk + (8 : I64)) n (1 : I64) (hk8heap, kk + (8 : I64)) (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (di + __bst_21.snd)
          let __do_lift_1 ← ptr_at sp (si + __bst_21.snd)
          let __do_lift_2 ← readByte __bst_21.fst __do_lift_1
          let __do_lift ← writeByte __bst_21.fst __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_21.snd + 1))) =
        .ok (.done (hf, kf)) from hloopEq]
    rfl
  · have hnot8 : ¬ (kk + (8 : I64)) ≤ n := by
      intro hle
      exact hk8 (by
        have hh := Int64.le_iff_toInt_le.mp hle
        rwa [haddK8] at hh)
    obtain ⟨hf, kf, hloopEq, hcopiedF, hkfEq⟩ := loop1_lt_aux h0 hk dp sp
      di si n kk hne hd0 hs0 hnb hdb hsb hcopied hk0 hkle
    refine ⟨hf, ?_, by rw [hkfEq] at hcopiedF; exact hcopiedF⟩
    simp only [hnot8, ↓reduceIte,
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    rw [show @stepLoopLt (SepHeap × I64) SepHeap kk n (1 : I64) (hk, kk) (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (di + __bst_21.snd)
          let __do_lift_1 ← ptr_at sp (si + __bst_21.snd)
          let __do_lift_2 ← readByte __bst_21.fst __do_lift_1
          let __do_lift ← writeByte __bst_21.fst __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_21.snd + 1))) =
        .ok (.done (hf, kf)) from hloopEq]
    rfl

theorem copy_literal_total_wide_copies_16 : ∀ (h : SepHeap) (dp sp : Ptr)
    (di si n : I64), n.toInt ≤ 16 → dp.alloc ≠ sp.alloc →
    validBlockRange h dp di.toInt 16 →
    validBlockRange h sp si.toInt 16 →
    ∃ h', copy_literal h dp sp di si n true = .ok h' ∧
      copiedBytesPost h h' dp sp di.toInt si.toInt 16 := by
  intro h dp sp di si n hnle hne hd hs
  obtain ⟨h', hmove, hc⟩ := move16_exists hne hd hs
  refine ⟨h', ?_, hc⟩
  have hnleI64 : n ≤ (16 : I64) := Int64.le_iff_toInt_le.mpr hnle
  simp [copy_literal, hnleI64, hmove]

theorem copy_literal_total_exact_bytes : ∀ (h : SepHeap) (dp sp : Ptr)
    (di si n : I64), dp.alloc ≠ sp.alloc →
    validBlockRange h dp di.toInt n.toInt →
    validBlockRange h sp si.toInt n.toInt →
    n.toInt + 32 ≤ i64MaxInt →
    di.toInt + n.toInt + 32 ≤ i64MaxInt →
    si.toInt + n.toInt + 32 ≤ i64MaxInt →
    ∃ h', copy_literal h dp sp di si n false = .ok h' ∧
      copiedBytesPost h h' dp sp di.toInt si.toInt n.toInt := by
  intro h dp sp di si n hne hd hs hnb hdb hsb
  have hdInfo := hd
  obtain ⟨_blkD, _hblkD, h0D, _hleD, _hszD, hdi0, _hlenD, _hdiLen, hmaxD⟩ := hdInfo
  have hsInfo := hs
  obtain ⟨_blkS, _hblkS, h0S, _hleS, _hszS, hsi0, hlen0, _hsiLen, hmaxS⟩ := hsInfo
  obtain ⟨ha, ka, hloopWinEq, hcopiedA, hk0, hkle, _hklt32⟩ :=
    loop32_window_aux h dp sp di si n hne hd hs hnb hdb hsb
  have haddK16 : (ka + (16 : I64)).toInt = ka.toInt + 16 :=
    i64_add_const_toInt (c := 16) rfl (by unfold i64MinInt; omega) (by omega)
  have hmainEq : copy_literal h dp sp di si n false =
      (do
        match ← stepLoopWindow (0 : I64) n (32 : I64) (32 : I64) (h, (0 : I64)) (fun (_step_idx : I64) (__bst_7 : (SepHeap × I64)) => do
        let (__bst_7_h, __bst_7_k) := __bst_7
        let mut h : SepHeap := __bst_7_h
        let mut k : I64 := __bst_7_k
        let __hupd_8 : SepHeap := (← move16 h (dp) (sp) ((di + k)) ((si + k)))
        h := __hupd_8
        let __hupd_9 : SepHeap := (← move16 h (dp) (sp) (((di + k) + (16 : I64))) (((si + k) + (16 : I64))))
        h := __hupd_9
        let __asgn_10 : I64 := (32 : I64)
        let __upd_11 : I64 := (k + __asgn_10)
        k := __upd_11
        return LoopStep.cont (h, k)) with
        | .ret __lret_12 => return __lret_12
        | .done __ldone_13 => do
          let (__ldone_13_h, __ldone_13_k) := __ldone_13
          let mut h : SepHeap := __ldone_13_h
          let mut k : I64 := __ldone_13_k
          if ((k + (16 : I64)) <= n) then do
            let __hupd_14 : SepHeap := (← move16 h (dp) (sp) ((di + k)) ((si + k)))
            h := __hupd_14
            let __asgn_15 : I64 := (16 : I64)
            let __upd_16 : I64 := (k + __asgn_15)
            k := __upd_16
          if ((k + (8 : I64)) <= n) then do
            let __hupd_17 : SepHeap := (← store64 h ((← ptr_at (dp) ((di + k)))) ((← load64 h ((← ptr_at (sp) ((si + k)))))))
            h := __hupd_17
            let __asgn_18 : I64 := (8 : I64)
            let __upd_19 : I64 := (k + __asgn_18)
            k := __upd_19
          match ← @stepLoopLt (SepHeap × I64) SepHeap k n (1 : I64) (h, k) (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
        let (__bst_21_h, __bst_21_k) := __bst_21
        let mut h : SepHeap := __bst_21_h
        let mut k : I64 := __bst_21_k
        let __hst_22 : SepHeap := (← writeByte h ((← ptr_at (dp) ((di + k)))) ((← readByte h ((← ptr_at (sp) ((si + k)))))))
        h := __hst_22
        let __asgn_23 : I64 := (1 : I64)
        let __upd_24 : I64 := (k + __asgn_23)
        k := __upd_24
        return LoopStep.cont (h, k)) with
          | .ret __lret_25 => return __lret_25
          | .done __ldone_26 => do
            let (__ldone_26_h, __ldone_26_k) := __ldone_26
            h := __ldone_26_h
            k := __ldone_26_k
          return h) := rfl
  by_cases hk16 : ka.toInt + 16 ≤ n.toInt
  · have hle16 : (ka + (16 : I64)) ≤ n :=
      Int64.le_iff_toInt_le.mpr (by rw [haddK16]; exact hk16)
    have haddDk : (di + ka).toInt = di.toInt + ka.toInt :=
      i64_add_toInt_of_max (by unfold i64MinInt; omega) (by omega)
    have haddSk : (si + ka).toInt = si.toInt + ka.toInt :=
      i64_add_toInt_of_max (by unfold i64MinInt; omega) (by omega)
    have hdA : validBlockRange ha dp di.toInt n.toInt :=
      validBlockRange_transfer_dp hcopiedA hd
    have hsA : validBlockRange ha sp si.toInt n.toInt :=
      validBlockRange_transfer_sp (fun hh => hne hh.symm) hcopiedA hs
    have hd16 : validBlockRange ha dp (di + ka).toInt 16 := by
      rw [haddDk]
      exact validBlockRange_shrink
        (validBlockRange_shift hdA hk0 hkle) (by omega) (by omega)
    have hs16 : validBlockRange ha sp (si + ka).toInt 16 := by
      rw [haddSk]
      exact validBlockRange_shrink
        (validBlockRange_shift hsA hk0 hkle) (by omega) (by omega)
    obtain ⟨hb, hmove16, hcseg⟩ := move16_exists hne hd16 hs16
    rw [haddDk, haddSk] at hcseg
    have hcopiedB : copiedBytesPost h hb dp sp di.toInt si.toInt (ka.toInt + 16) :=
      copiedBytesPost_append (fun hh => hne hh.symm) hk0 (by omega) h0D
        (by omega) hcopiedA hcseg
    have hcopiedB' : copiedBytesPost h hb dp sp di.toInt si.toInt
        (ka + (16 : I64)).toInt := by
      rw [haddK16]
      exact hcopiedB
    obtain ⟨hf, htailEq, hcopiedF⟩ := tail_after_16_exists h hb dp sp di si n
      (ka + (16 : I64)) hne hd hs hnb hdb hsb hcopiedB'
      (by rw [haddK16]; omega) (by rw [haddK16]; omega)
    refine ⟨hf, ?_, hcopiedF⟩
    rw [hmainEq, hloopWinEq]
    simp only [LeadinTheory.result_bind_ok, hle16, ↓reduceIte, hmove16,
      LeadinTheory.result_pure_eq]
    exact htailEq
  · have hnot16 : ¬ (ka + (16 : I64)) ≤ n := by
      intro hle
      exact hk16 (by
        have hh := Int64.le_iff_toInt_le.mp hle
        rwa [haddK16] at hh)
    obtain ⟨hf, htailEq, hcopiedF⟩ := tail_after_16_exists h ha dp sp di si n
      ka hne hd hs hnb hdb hsb hcopiedA hk0 hkle
    refine ⟨hf, ?_, hcopiedF⟩
    rw [hmainEq, hloopWinEq]
    simp only [LeadinTheory.result_bind_ok, hnot16, ↓reduceIte]
    exact htailEq

private theorem stepLoopNat_frame_pair {body : Int64 → (SepHeap × I64) → Result (LoopStep (SepHeap × I64) SepHeap)}
    (hbody : ∀ (idx : Int64) {h1 h2 : SepHeap} {k : I64} {step : LoopStep (SepHeap × I64) SepHeap},
      SepHeap.disjoint h1 h2 → body idx (h1, k) = .ok step →
      (∀ h' k', step = .cont (h', k') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, k) = .ok (LoopStep.cont (SepHeap.union h' h2, k') : LoopStep (SepHeap × I64) SepHeap)) ∧
      (∀ h' k', step = .brk (h', k') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, k) = .ok (LoopStep.brk (SepHeap.union h' h2, k') : LoopStep (SepHeap × I64) SepHeap)) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        body idx (SepHeap.union h1 h2, k) = .ok (LoopStep.ret (SepHeap.union r h2) : LoopStep (SepHeap × I64) SepHeap))) :
    ∀ (rem : Nat) (cur stepInt : Int) {h1 h2 : SepHeap} {k : I64}
      {out : LoopOut (SepHeap × I64) SepHeap}, SepHeap.disjoint h1 h2 →
      stepLoopNat cur stepInt rem (h1, k) body = .ok out →
      (∀ h' k', out = .done (h', k') → SepHeap.disjoint h' h2 ∧
        stepLoopNat cur stepInt rem (SepHeap.union h1 h2, k) body =
          .ok (.done (SepHeap.union h' h2, k'))) ∧
      (∀ r, out = .ret r → SepHeap.disjoint r h2 ∧
        stepLoopNat cur stepInt rem (SepHeap.union h1 h2, k) body =
          .ok (.ret (SepHeap.union r h2))) := by
  intro rem
  induction rem with
  | zero =>
    intro cur _stepInt _h1 _h2 _k _out hd hloop
    have hout : _out = .done (_h1, _k) := by
      have hh : stepLoopNat cur _stepInt 0 (_h1, _k) body = .ok (.done (_h1, _k)) := rfl
      rw [hh] at hloop
      exact (Result.ok.inj hloop).symm
    subst hout
    refine ⟨?_, ?_⟩
    · intro h' k' hout'
      cases hout'
      exact ⟨hd, rfl⟩
    · intro r hr
      cases hr
  | succ rem ih =>
    intro cur stepInt h1 h2 k out hd hloop
    unfold stepLoopNat at hloop
    cases hbodyRes : body (Int64.ofInt cur) (h1, k) with
    | ub m => simp [hbodyRes] at hloop
    | ok step =>
      simp only [hbodyRes, LeadinTheory.result_bind_ok] at hloop
      obtain ⟨hcontF, hbrkF, hretF⟩ := hbody (Int64.ofInt cur) hd hbodyRes
      cases step with
      | cont st' =>
        rcases st' with ⟨h1', k'⟩
        obtain ⟨hd', hbodyU⟩ := hcontF h1' k' rfl
        obtain ⟨hdoneF, hretF'⟩ := ih (cur + stepInt) stepInt hd' hloop
        constructor
        · intro h'' k'' hout
          obtain ⟨hd'', hloopU⟩ := hdoneF h'' k'' hout
          refine ⟨hd'', ?_⟩
          unfold stepLoopNat
          simp only [hbodyU, LeadinTheory.result_bind_ok]
          exact hloopU
        · intro r hr
          obtain ⟨hd'', hloopU⟩ := hretF' r hr
          refine ⟨hd'', ?_⟩
          unfold stepLoopNat
          simp only [hbodyU, LeadinTheory.result_bind_ok]
          exact hloopU
      | brk st' =>
        rcases st' with ⟨h1', k'⟩
        obtain ⟨hd', hbodyU⟩ := hbrkF h1' k' rfl
        have hout : out = .done (h1', k') := (Result.ok.inj hloop).symm
        constructor
        · intro h'' k'' hout'
          rw [hout] at hout'
          cases hout'
          refine ⟨hd', ?_⟩
          unfold stepLoopNat
          simp [hbodyU]
        · intro r hr
          rw [hout] at hr
          cases hr
      | ret r =>
        obtain ⟨hd', hbodyU⟩ := hretF r rfl
        have hout : out = .ret r := (Result.ok.inj hloop).symm
        constructor
        · intro h'' k'' hout'
          rw [hout] at hout'
          cases hout'
        · intro r' hr
          rw [hout] at hr
          cases hr
          refine ⟨hd', ?_⟩
          unfold stepLoopNat
          simp [hbodyU]

private theorem stepLoopWindow_frame_pair {body : Int64 → (SepHeap × I64) → Result (LoopStep (SepHeap × I64) SepHeap)}
    (hbody : ∀ (idx : Int64) {h1 h2 : SepHeap} {k : I64} {step : LoopStep (SepHeap × I64) SepHeap},
      SepHeap.disjoint h1 h2 → body idx (h1, k) = .ok step →
      (∀ h' k', step = .cont (h', k') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, k) = .ok (LoopStep.cont (SepHeap.union h' h2, k') : LoopStep (SepHeap × I64) SepHeap)) ∧
      (∀ h' k', step = .brk (h', k') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, k) = .ok (LoopStep.brk (SepHeap.union h' h2, k') : LoopStep (SepHeap × I64) SepHeap)) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        body idx (SepHeap.union h1 h2, k) = .ok (LoopStep.ret (SepHeap.union r h2) : LoopStep (SepHeap × I64) SepHeap))) :
    ∀ {lo hi window stepI : I64} {h1 h2 : SepHeap} {k : I64}
      {out : LoopOut (SepHeap × I64) SepHeap}, SepHeap.disjoint h1 h2 →
      stepLoopWindow lo hi window stepI (h1, k) body = .ok out →
      (∀ h' k', out = .done (h', k') → SepHeap.disjoint h' h2 ∧
        stepLoopWindow lo hi window stepI (SepHeap.union h1 h2, k) body =
          .ok (.done (SepHeap.union h' h2, k'))) ∧
      (∀ r, out = .ret r → SepHeap.disjoint r h2 ∧
        stepLoopWindow lo hi window stepI (SepHeap.union h1 h2, k) body =
          .ok (.ret (SepHeap.union r h2))) := by
  intro lo hi window stepI h1 h2 k out hd hloop
  by_cases hstep : stepI.toInt ≤ 0
  · unfold stepLoopWindow at hloop
    simp only [hstep, ↓reduceIte] at hloop
    cases hloop
  · by_cases hcond : lo.toInt + window.toInt ≤ hi.toInt
    · unfold stepLoopWindow at hloop
      simp only [hstep, hcond, ↓reduceIte] at hloop
      obtain ⟨hdoneF, hretF⟩ := stepLoopNat_frame_pair hbody _ _ _ hd hloop
      constructor
      · intro h' k' hout
        obtain ⟨hd', hloopU⟩ := hdoneF h' k' hout
        refine ⟨hd', ?_⟩
        unfold stepLoopWindow
        simp only [hstep, hcond, ↓reduceIte]
        exact hloopU
      · intro r hr
        obtain ⟨hd', hloopU⟩ := hretF r hr
        refine ⟨hd', ?_⟩
        unfold stepLoopWindow
        simp only [hstep, hcond, ↓reduceIte]
        exact hloopU
    · unfold stepLoopWindow at hloop
      simp only [hstep, hcond, ↓reduceIte] at hloop
      have hout : out = .done (h1, k) := (Result.ok.inj hloop).symm
      subst hout
      constructor
      · intro h' k' hout'
        cases hout'
        refine ⟨hd, ?_⟩
        unfold stepLoopWindow
        simp [hstep, hcond]
      · intro r hr
        cases hr

private theorem stepLoopLt_frame_pair {body : Int64 → (SepHeap × I64) → Result (LoopStep (SepHeap × I64) SepHeap)}
    (hbody : ∀ (idx : Int64) {h1 h2 : SepHeap} {k : I64} {step : LoopStep (SepHeap × I64) SepHeap},
      SepHeap.disjoint h1 h2 → body idx (h1, k) = .ok step →
      (∀ h' k', step = .cont (h', k') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, k) = .ok (LoopStep.cont (SepHeap.union h' h2, k') : LoopStep (SepHeap × I64) SepHeap)) ∧
      (∀ h' k', step = .brk (h', k') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, k) = .ok (LoopStep.brk (SepHeap.union h' h2, k') : LoopStep (SepHeap × I64) SepHeap)) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        body idx (SepHeap.union h1 h2, k) = .ok (LoopStep.ret (SepHeap.union r h2) : LoopStep (SepHeap × I64) SepHeap))) :
    ∀ {lo hi stepI : I64} {h1 h2 : SepHeap} {k : I64}
      {out : LoopOut (SepHeap × I64) SepHeap}, SepHeap.disjoint h1 h2 →
      stepLoopLt lo hi stepI (h1, k) body = .ok out →
      (∀ h' k', out = .done (h', k') → SepHeap.disjoint h' h2 ∧
        stepLoopLt lo hi stepI (SepHeap.union h1 h2, k) body =
          .ok (.done (SepHeap.union h' h2, k'))) ∧
      (∀ r, out = .ret r → SepHeap.disjoint r h2 ∧
        stepLoopLt lo hi stepI (SepHeap.union h1 h2, k) body =
          .ok (.ret (SepHeap.union r h2))) := by
  intro lo hi stepI h1 h2 k out hd hloop
  by_cases hstep : stepI.toInt ≤ 0
  · unfold stepLoopLt at hloop
    simp only [hstep, ↓reduceIte] at hloop
    cases hloop
  · by_cases hcond : lo.toInt < hi.toInt
    · unfold stepLoopLt at hloop
      simp only [hstep, hcond, ↓reduceIte] at hloop
      obtain ⟨hdoneF, hretF⟩ := stepLoopNat_frame_pair hbody _ _ _ hd hloop
      constructor
      · intro h' k' hout
        obtain ⟨hd', hloopU⟩ := hdoneF h' k' hout
        refine ⟨hd', ?_⟩
        unfold stepLoopLt
        simp only [hstep, hcond, ↓reduceIte]
        exact hloopU
      · intro r hr
        obtain ⟨hd', hloopU⟩ := hretF r hr
        refine ⟨hd', ?_⟩
        unfold stepLoopLt
        simp only [hstep, hcond, ↓reduceIte]
        exact hloopU
    · unfold stepLoopLt at hloop
      simp only [hstep, hcond, ↓reduceIte] at hloop
      have hout : out = .done (h1, k) := (Result.ok.inj hloop).symm
      subst hout
      constructor
      · intro h' k' hout'
        cases hout'
        refine ⟨hd, ?_⟩
        unfold stepLoopLt
        simp [hstep, hcond]
      · intro r hr
        cases hr

private theorem body32_frame_simp (dp sp : Ptr) (di si idx : I64) :
    ∀ {h1 h2 : SepHeap} {kk : I64}
      {step : LoopStep (SepHeap × I64) SepHeap}, SepHeap.disjoint h1 h2 →
      (fun (_step_idx : I64) (__bst_7 : (SepHeap × I64)) => do
          let __do_lift ← move16 __bst_7.fst dp sp (di + __bst_7.snd) (si + __bst_7.snd)
          let __do_lift ← move16 __do_lift dp sp (di + __bst_7.snd + 16) (si + __bst_7.snd + 16)
          Result.ok (LoopStep.cont (__do_lift, __bst_7.snd + 32))) idx (h1, kk) = .ok step →
      (∀ h' k', step = .cont (h', k') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_7 : (SepHeap × I64)) => do
          let __do_lift ← move16 __bst_7.fst dp sp (di + __bst_7.snd) (si + __bst_7.snd)
          let __do_lift ← move16 __do_lift dp sp (di + __bst_7.snd + 16) (si + __bst_7.snd + 16)
          Result.ok (LoopStep.cont (__do_lift, __bst_7.snd + 32))) idx (SepHeap.union h1 h2, kk) =
          .ok (LoopStep.cont (SepHeap.union h' h2, k') : LoopStep (SepHeap × I64) SepHeap)) ∧
      (∀ h' k', step = .brk (h', k') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_7 : (SepHeap × I64)) => do
          let __do_lift ← move16 __bst_7.fst dp sp (di + __bst_7.snd) (si + __bst_7.snd)
          let __do_lift ← move16 __do_lift dp sp (di + __bst_7.snd + 16) (si + __bst_7.snd + 16)
          Result.ok (LoopStep.cont (__do_lift, __bst_7.snd + 32))) idx (SepHeap.union h1 h2, kk) =
          .ok (LoopStep.brk (SepHeap.union h' h2, k') : LoopStep (SepHeap × I64) SepHeap)) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        (fun (_step_idx : I64) (__bst_7 : (SepHeap × I64)) => do
          let __do_lift ← move16 __bst_7.fst dp sp (di + __bst_7.snd) (si + __bst_7.snd)
          let __do_lift ← move16 __do_lift dp sp (di + __bst_7.snd + 16) (si + __bst_7.snd + 16)
          Result.ok (LoopStep.cont (__do_lift, __bst_7.snd + 32))) idx (SepHeap.union h1 h2, kk) =
          .ok (LoopStep.ret (SepHeap.union r h2) : LoopStep (SepHeap × I64) SepHeap)) := by
  intro h1 h2 kk step hd hbodyEq
  cases hm1 : move16 h1 dp sp (di + kk) (si + kk) with
  | ub m => simp [hm1] at hbodyEq
  | ok hmid =>
    cases hm2 : move16 hmid dp sp (di + kk + 16) (si + kk + 16) with
    | ub m => simp [hm1, hm2] at hbodyEq
    | ok hnext =>
      have hstep : step = .cont (hnext, kk + 32) := by
        have hh := hbodyEq
        simp only [hm1, hm2, LeadinTheory.result_bind_ok,
          LeadinTheory.result_pure_eq] at hh
        exact (Result.ok.inj hh).symm
      obtain ⟨hdMid, hm1U⟩ := move16_frame hd hm1
      obtain ⟨hdNext, hm2U⟩ := move16_frame hdMid hm2
      refine ⟨?_, ?_, ?_⟩
      · intro h' k' hstepEq
        rw [hstep] at hstepEq
        cases hstepEq
        refine ⟨hdNext, ?_⟩
        simp only [hm1U, hm2U, LeadinTheory.result_bind_ok,
          LeadinTheory.result_pure_eq]
      · intro h' k' hstepEq
        rw [hstep] at hstepEq
        cases hstepEq
      · intro r hstepEq
        rw [hstep] at hstepEq
        cases hstepEq

private theorem body1_frame_simp (dp sp : Ptr) (di si idx : I64) :
    ∀ {h1 h2 : SepHeap} {kk : I64}
      {step : LoopStep (SepHeap × I64) SepHeap}, SepHeap.disjoint h1 h2 →
      (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (di + __bst_21.snd)
          let __do_lift_1 ← ptr_at sp (si + __bst_21.snd)
          let __do_lift_2 ← readByte __bst_21.fst __do_lift_1
          let __do_lift ← writeByte __bst_21.fst __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_21.snd + 1))) idx (h1, kk) = .ok step →
      (∀ h' k', step = .cont (h', k') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (di + __bst_21.snd)
          let __do_lift_1 ← ptr_at sp (si + __bst_21.snd)
          let __do_lift_2 ← readByte __bst_21.fst __do_lift_1
          let __do_lift ← writeByte __bst_21.fst __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_21.snd + 1))) idx (SepHeap.union h1 h2, kk) =
          .ok (LoopStep.cont (SepHeap.union h' h2, k') : LoopStep (SepHeap × I64) SepHeap)) ∧
      (∀ h' k', step = .brk (h', k') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (di + __bst_21.snd)
          let __do_lift_1 ← ptr_at sp (si + __bst_21.snd)
          let __do_lift_2 ← readByte __bst_21.fst __do_lift_1
          let __do_lift ← writeByte __bst_21.fst __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_21.snd + 1))) idx (SepHeap.union h1 h2, kk) =
          .ok (LoopStep.brk (SepHeap.union h' h2, k') : LoopStep (SepHeap × I64) SepHeap)) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (di + __bst_21.snd)
          let __do_lift_1 ← ptr_at sp (si + __bst_21.snd)
          let __do_lift_2 ← readByte __bst_21.fst __do_lift_1
          let __do_lift ← writeByte __bst_21.fst __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_21.snd + 1))) idx (SepHeap.union h1 h2, kk) =
          .ok (LoopStep.ret (SepHeap.union r h2) : LoopStep (SepHeap × I64) SepHeap)) := by
  intro h1 h2 kk step hd hbodyEq
  cases hpD : ptr_at dp (di + kk) with
  | ub m => simp [hpD] at hbodyEq
  | ok qd =>
    cases hpS : ptr_at sp (si + kk) with
    | ub m => simp [hpD, hpS] at hbodyEq
    | ok qs =>
      cases hr : readByte h1 qs with
      | ub m => simp [hpD, hpS, hr] at hbodyEq
      | ok v =>
        cases hw : writeByte h1 qd v with
        | ub m => simp [hpD, hpS, hr, hw] at hbodyEq
        | ok hnext =>
          have hstep : step = .cont (hnext, kk + 1) := by
            have hh := hbodyEq
            simp only [hpD, hpS, hr, hw, LeadinTheory.result_bind_ok,
              LeadinTheory.result_pure_eq] at hh
            exact (Result.ok.inj hh).symm
          have hrU := readByte_frame hd hr
          obtain ⟨hdNext, hwU⟩ := writeByte_frame hd hw
          refine ⟨?_, ?_, ?_⟩
          · intro h' k' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq
            refine ⟨hdNext, ?_⟩
            simp only [hpD, hpS, hrU, hwU, LeadinTheory.result_bind_ok,
              LeadinTheory.result_pure_eq]
          · intro h' k' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq
          · intro r hstepEq
            rw [hstep] at hstepEq
            cases hstepEq

theorem copy_literal_total_sep_frame : ∀ (h1 h2 : SepHeap)
    (dp sp : Ptr) (di si n : I64) (wide : OdinBool) (h1' : SepHeap),
    SepHeap.disjoint h1 h2 →
    copy_literal h1 dp sp di si n wide = .ok h1' →
    SepHeap.disjoint h1' h2 ∧
      copy_literal (SepHeap.union h1 h2) dp sp di si n wide =
        .ok (SepHeap.union h1' h2) := by
  intro h1 h2 dp sp di si n wide h1' hd hcopy
  have key : ∀ {hk2 : SepHeap} {kk2 : I64}, SepHeap.disjoint hk2 h2 →
      (do
        let mut h : SepHeap := hk2
        let mut k : I64 := kk2
        if ((k + (8 : I64)) <= n) then do
          let __hupd_17 : SepHeap := (← store64 h ((← ptr_at (dp) ((di + k)))) ((← load64 h ((← ptr_at (sp) ((si + k)))))))
          h := __hupd_17
          let __asgn_18 : I64 := (8 : I64)
          let __upd_19 : I64 := (k + __asgn_18)
          k := __upd_19
        match ← @stepLoopLt (SepHeap × I64) SepHeap k n (1 : I64) (h, k) (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (di + __bst_21.snd)
          let __do_lift_1 ← ptr_at sp (si + __bst_21.snd)
          let __do_lift_2 ← readByte __bst_21.fst __do_lift_1
          let __do_lift ← writeByte __bst_21.fst __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_21.snd + 1))) with
        | .ret __lret_25 => return __lret_25
        | .done __ldone_26 => do
          let (__ldone_26_h, __ldone_26_k) := __ldone_26
          h := __ldone_26_h
          k := __ldone_26_k
        return h) = .ok h1' →
      SepHeap.disjoint h1' h2 ∧
      (do
        let mut h : SepHeap := SepHeap.union hk2 h2
        let mut k : I64 := kk2
        if ((k + (8 : I64)) <= n) then do
          let __hupd_17 : SepHeap := (← store64 h ((← ptr_at (dp) ((di + k)))) ((← load64 h ((← ptr_at (sp) ((si + k)))))))
          h := __hupd_17
          let __asgn_18 : I64 := (8 : I64)
          let __upd_19 : I64 := (k + __asgn_18)
          k := __upd_19
        match ← @stepLoopLt (SepHeap × I64) SepHeap k n (1 : I64) (h, k) (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (di + __bst_21.snd)
          let __do_lift_1 ← ptr_at sp (si + __bst_21.snd)
          let __do_lift_2 ← readByte __bst_21.fst __do_lift_1
          let __do_lift ← writeByte __bst_21.fst __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_21.snd + 1))) with
        | .ret __lret_25 => return __lret_25
        | .done __ldone_26 => do
          let (__ldone_26_h, __ldone_26_k) := __ldone_26
          h := __ldone_26_h
          k := __ldone_26_k
        return h) = .ok (SepHeap.union h1' h2) := by
    intro hk2 kk2 hd2 htail
    by_cases hk8 : ((kk2 + (8 : I64)) <= n)
    · cases hpD : ptr_at dp (di + kk2) with
      | ub m => simp [hk8, hpD] at htail
      | ok qd =>
        cases hpS : ptr_at sp (si + kk2) with
        | ub m => simp [hk8, hpD, hpS] at htail
        | ok qs =>
          cases hload : load64 hk2 qs with
          | ub m => simp [hk8, hpD, hpS, hload] at htail
          | ok v =>
            cases hstore : store64 hk2 qd v with
            | ub m => simp [hk8, hpD, hpS, hload, hstore] at htail
            | ok hk8heap =>
              simp only [hk8, ↓reduceIte, hpD, hpS, hload, hstore,
                LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at htail
              obtain ⟨hdB8, hstoreU⟩ := store64_frame hd2 hstore
              have hloadU := load64_frame hd2 hload
              cases hloop1 : @stepLoopLt (SepHeap × I64) SepHeap (kk2 + (8 : I64)) n (1 : I64)
                  (hk8heap, kk2 + (8 : I64)) (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (di + __bst_21.snd)
          let __do_lift_1 ← ptr_at sp (si + __bst_21.snd)
          let __do_lift_2 ← readByte __bst_21.fst __do_lift_1
          let __do_lift ← writeByte __bst_21.fst __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_21.snd + 1))) with
              | ub m => simp [hloop1] at htail
              | ok out1 =>
                have hframe1 := stepLoopLt_frame_pair
                  (body := (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (di + __bst_21.snd)
          let __do_lift_1 ← ptr_at sp (si + __bst_21.snd)
          let __do_lift_2 ← readByte __bst_21.fst __do_lift_1
          let __do_lift ← writeByte __bst_21.fst __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_21.snd + 1))))
                  (fun idx _h1 _h2 _k _step hd hb => body1_frame_simp dp sp di si idx hd hb) hdB8 hloop1
                cases out1 with
                | ret r =>
                  simp only [hloop1, LeadinTheory.result_bind_ok,
                    LeadinTheory.result_pure_eq] at htail
                  have hrEq : r = h1' := Result.ok.inj htail
                  subst hrEq
                  obtain ⟨hdF, hloop1U⟩ := hframe1.2 r rfl
                  refine ⟨hdF, ?_⟩
                  simp only [hk8, ↓reduceIte, hpD, hpS, hloadU, hstoreU, hloop1U,
                    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
                | done st1 =>
                  rcases st1 with ⟨hf, kf⟩
                  simp only [hloop1, LeadinTheory.result_bind_ok,
                    LeadinTheory.result_pure_eq] at htail
                  have hfinEq : hf = h1' := Result.ok.inj htail
                  subst hfinEq
                  obtain ⟨hdF, hloop1U⟩ := hframe1.1 hf kf rfl
                  refine ⟨hdF, ?_⟩
                  simp only [hk8, ↓reduceIte, hpD, hpS, hloadU, hstoreU, hloop1U,
                    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    · simp only [hk8, ↓reduceIte] at htail
      cases hloop1 : @stepLoopLt (SepHeap × I64) SepHeap kk2 n (1 : I64) (hk2, kk2) (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (di + __bst_21.snd)
          let __do_lift_1 ← ptr_at sp (si + __bst_21.snd)
          let __do_lift_2 ← readByte __bst_21.fst __do_lift_1
          let __do_lift ← writeByte __bst_21.fst __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_21.snd + 1))) with
      | ub m => simp [hloop1] at htail
      | ok out1 =>
        have hframe1 := stepLoopLt_frame_pair
          (body := (fun (_step_idx : I64) (__bst_21 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (di + __bst_21.snd)
          let __do_lift_1 ← ptr_at sp (si + __bst_21.snd)
          let __do_lift_2 ← readByte __bst_21.fst __do_lift_1
          let __do_lift ← writeByte __bst_21.fst __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_21.snd + 1))))
          (fun idx _h1 _h2 _k _step hd hb => body1_frame_simp dp sp di si idx hd hb) hd2 hloop1
        cases out1 with
        | ret r =>
          simp only [hloop1, LeadinTheory.result_bind_ok,
            LeadinTheory.result_pure_eq] at htail
          have hrEq : r = h1' := Result.ok.inj htail
          subst hrEq
          obtain ⟨hdF, hloop1U⟩ := hframe1.2 r rfl
          refine ⟨hdF, ?_⟩
          simp only [hk8, ↓reduceIte, hloop1U,
            LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
        | done st1 =>
          rcases st1 with ⟨hf, kf⟩
          simp only [hloop1, LeadinTheory.result_bind_ok,
            LeadinTheory.result_pure_eq] at htail
          have hfinEq : hf = h1' := Result.ok.inj htail
          subst hfinEq
          obtain ⟨hdF, hloop1U⟩ := hframe1.1 hf kf rfl
          refine ⟨hdF, ?_⟩
          simp only [hk8, ↓reduceIte, hloop1U,
            LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  by_cases hwide : (wide && (n <= (16 : I64))) = true
  · have hmove : move16 h1 dp sp di si = .ok h1' := by
      have hh := hcopy
      unfold copy_literal at hh
      simp only [hwide, ↓reduceIte] at hh
      cases hm : move16 h1 dp sp di si with
      | ub m => simp [hm] at hh
      | ok hb =>
        simp only [hm, LeadinTheory.result_bind_ok,
          LeadinTheory.result_pure_eq] at hh
        have heq : hb = h1' := Result.ok.inj hh
        subst heq
        rfl
    obtain ⟨hd', hmoveU⟩ := move16_frame hd hmove
    refine ⟨hd', ?_⟩
    unfold copy_literal
    simp [hwide, hmoveU]
  · have hwideF : (wide && (n <= (16 : I64))) = false :=
      Bool.eq_false_iff.mpr hwide
    unfold copy_literal at hcopy
    simp only [hwideF, Bool.false_eq_true, ↓reduceIte] at hcopy
    cases hloopWin : @stepLoopWindow (SepHeap × I64) SepHeap (0 : I64) n (32 : I64) (32 : I64)
        (h1, (0 : I64)) (fun (_step_idx : I64) (__bst_7 : (SepHeap × I64)) => do
          let __do_lift ← move16 __bst_7.fst dp sp (di + __bst_7.snd) (si + __bst_7.snd)
          let __do_lift ← move16 __do_lift dp sp (di + __bst_7.snd + 16) (si + __bst_7.snd + 16)
          Result.ok (LoopStep.cont (__do_lift, __bst_7.snd + 32))) with
    | ub m => simp [hloopWin] at hcopy
    | ok outW =>
      have hframeW := stepLoopWindow_frame_pair
        (body := (fun (_step_idx : I64) (__bst_7 : (SepHeap × I64)) => do
          let __do_lift ← move16 __bst_7.fst dp sp (di + __bst_7.snd) (si + __bst_7.snd)
          let __do_lift ← move16 __do_lift dp sp (di + __bst_7.snd + 16) (si + __bst_7.snd + 16)
          Result.ok (LoopStep.cont (__do_lift, __bst_7.snd + 32))))
        (fun idx _h1 _h2 _k _step hd hb => body32_frame_simp dp sp di si idx hd hb) hd hloopWin
      cases outW with
      | ret r =>
        simp only [hloopWin, LeadinTheory.result_bind_ok,
          LeadinTheory.result_pure_eq] at hcopy
        have hrEq : r = h1' := Result.ok.inj hcopy
        subst hrEq
        obtain ⟨hd', hloopWinU⟩ := hframeW.2 r rfl
        refine ⟨hd', ?_⟩
        unfold copy_literal
        simp only [hwideF, Bool.false_eq_true, ↓reduceIte, hloopWinU,
          LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      | done stW =>
        rcases stW with ⟨hmid, kmid⟩
        simp only [hloopWin, LeadinTheory.result_bind_ok,
          LeadinTheory.result_pure_eq] at hcopy
        obtain ⟨hdMid, hloopWinU⟩ := hframeW.1 hmid kmid rfl
        by_cases hk16 : ((kmid + (16 : I64)) <= n)
        · cases hm16 : move16 hmid dp sp (di + kmid) (si + kmid) with
          | ub m => simp [hk16, hm16] at hcopy
          | ok hb =>
            simp only [hk16, ↓reduceIte, hm16, LeadinTheory.result_bind_ok,
              LeadinTheory.result_pure_eq] at hcopy
            obtain ⟨hdB, hm16U⟩ := move16_frame hdMid hm16
            obtain ⟨hdF, htailU⟩ := key hdB hcopy
            refine ⟨hdF, ?_⟩
            unfold copy_literal
            simp only [hwideF, Bool.false_eq_true, ↓reduceIte,
              LeadinTheory.result_pure_eq]
            simp only [hloopWinU, LeadinTheory.result_bind_ok, hk16, ↓reduceIte,
              hm16U, LeadinTheory.result_pure_eq]
            exact htailU
        · simp only [hk16, ↓reduceIte] at hcopy
          obtain ⟨hdF, htailU⟩ := key hdMid hcopy
          refine ⟨hdF, ?_⟩
          unfold copy_literal
          simp only [hwideF, Bool.false_eq_true, ↓reduceIte,
            LeadinTheory.result_pure_eq]
          simp only [hloopWinU, LeadinTheory.result_bind_ok, hk16, ↓reduceIte,
            LeadinTheory.result_pure_eq]
          exact htailU

end TinyQueryVerified.Stage6.SnappyTotalProof
