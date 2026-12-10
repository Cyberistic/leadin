import TinyQueryVerified.Stage8.CopyRunCaptured
import TinyQueryVerified.Stage8.CopyRunSpec
import LeadinTheory

namespace TinyQueryVerified.Stage8.CopyRunProof

open LeadinTrusted
open TinyQueryVerified.Stage8.CopyRunCaptured
open TinyQueryVerified.Stage8.CopyRunSpec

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

private theorem i64_sub_toInt_of_max {a b : I64}
    (hlo : i64MinInt ≤ a.toInt - b.toInt)
    (hhi : a.toInt - b.toInt ≤ i64MaxInt) :
    (a - b).toInt = a.toInt - b.toInt := by
  have hmod : (Int64.ofInt (a.toInt - b.toInt)).toInt = a.toInt - b.toInt :=
    int64_toInt_ofInt_of_range (by unfold i64MinInt at hlo; omega)
      (by unfold i64MaxInt at hhi; omega)
  have hsub : a - b = Int64.ofInt (a.toInt - b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_sub]
    simpa [Int64.toInt_ofInt] using hmod.symm
  rw [hsub]
  exact hmod

private theorem ptr_at_eq {p : Ptr} {off : I64}
    (hlo : i64MinInt ≤ p.offset.toInt + off.toInt)
    (hhi : p.offset.toInt + off.toInt ≤ i64MaxInt) :
    ptr_at p off =
      .ok { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + off.toInt) } := by
  unfold ptr_at
  simp only [ptrAdd_of_in_range hlo hhi, LeadinTheory.result_bind_ok,
    LeadinTheory.result_pure_eq]

private theorem result_bind_ub {α β : Type u} (m : String) (f : α → Result β) :
    ((Result.ub m : Result α) >>= f) = Result.ub m :=
  rfl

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

private theorem i64Rem8_ok {k : I64} (hk : 0 ≤ k.toInt) :
    ∃ r : I64, i64Rem k (8 : I64) = .ok r ∧ r.toInt = k.toInt % 8 := by
  refine ⟨Int64.ofInt (k.toInt.tmod 8), ?_, ?_⟩
  · unfold i64Rem
    simp
  · rw [Int.tmod_eq_emod_of_nonneg (by omega : (0 : Int) ≤ k.toInt)]
    exact i64_ofInt_toInt_of_bounds (by omega) (by unfold i64MaxInt; omega)

private theorem i64Rem1_ok {k : I64} (hk : 0 ≤ k.toInt) :
    ∃ r : I64, i64Rem k (1 : I64) = .ok r ∧ r.toInt = 0 := by
  refine ⟨Int64.ofInt (k.toInt.tmod 1), ?_, ?_⟩
  · unfold i64Rem
    simp
  · rw [Int.tmod_eq_emod_of_nonneg (by omega : (0 : Int) ≤ k.toInt),
      show k.toInt % 1 = 0 by omega]
    simp

/-- Intermediate LZ77 invariant after `K` bytes have been copied: bytes
before the destination range are unchanged, and each copied byte equals
the byte `off` positions earlier in the current heap. -/
private def lz77Inv (h0 hcur : SepHeap) (dp : Ptr) (out off K : Int) : Prop :=
  (∀ k : AllocId, k ≠ dp.alloc → hcur k = h0 k) ∧
  (∀ blk, h0 dp.alloc = some blk →
    ∃ blk', hcur dp.alloc = some blk' ∧ blk'.size = blk.size) ∧
  (∀ p : Int, 0 ≤ p → p ≤ i64MaxInt →
    (p < dp.offset.toInt + out ∨ p ≥ dp.offset.toInt + out + K) →
    readByte hcur { alloc := dp.alloc, offset := Int64.ofInt p } =
      readByte h0 { alloc := dp.alloc, offset := Int64.ofInt p }) ∧
  (∀ j : Int, 0 ≤ j → j < K →
    readByte hcur { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) } =
      readByte hcur { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j - off) })

/-- Intermediate period-1 RLE invariant after `K` bytes have been
written: bytes before the destination range are unchanged, and each
written byte equals the byte just before the range in the initial heap. -/
private def rleInv (h0 hcur : SepHeap) (dp : Ptr) (out K : Int) : Prop :=
  (∀ k : AllocId, k ≠ dp.alloc → hcur k = h0 k) ∧
  (∀ blk, h0 dp.alloc = some blk →
    ∃ blk', hcur dp.alloc = some blk' ∧ blk'.size = blk.size) ∧
  (∀ p : Int, 0 ≤ p → p ≤ i64MaxInt →
    (p < dp.offset.toInt + out ∨ p ≥ dp.offset.toInt + out + K) →
    readByte hcur { alloc := dp.alloc, offset := Int64.ofInt p } =
      readByte h0 { alloc := dp.alloc, offset := Int64.ofInt p }) ∧
  (∀ j : Int, 0 ≤ j → j < K →
    readByte hcur { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) } =
      readByte h0 { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - 1) })

private theorem lz77Inv_zero {h : SepHeap} {dp : Ptr} {out off : Int} :
    lz77Inv h h dp out off 0 := by
  refine ⟨fun _ _ => rfl, fun blk hblk => ⟨blk, hblk, rfl⟩, fun _ _ _ _ => rfl, ?_⟩
  intro j hj0 hjlt
  omega

private theorem rleInv_zero {h : SepHeap} {dp : Ptr} {out : Int} :
    rleInv h h dp out 0 := by
  refine ⟨fun _ _ => rfl, fun blk hblk => ⟨blk, hblk, rfl⟩, fun _ _ _ _ => rfl, ?_⟩
  intro j hj0 hjlt
  omega

theorem copy_run_dangling_ub : ∀ (dp : Ptr), dp.offset.toInt + 1 ≤ i64MaxInt →
    copy_run SepHeap.empty dp (1 : I64) (1 : I64) (1 : I64) (1 : I64) =
      .ub "dangling pointer dereference" := by
  intro dp hdp
  have hnot : ¬ ((1 : I64) ≥ (8 : I64)) := by
    intro hh
    have h2 := Int64.le_iff_toInt_le.mp hh
    simp at h2
  have hc1 : (decide ((1 : I64) ≥ (8 : I64)) && decide (((1 : I64) + 8) ≤ (1 : I64))) = false := by
    simp [hnot]
  have hc2 : ((((1 : I64) == (1 : I64)) || ((1 : I64) == (2 : I64)) || ((1 : I64) == (4 : I64))) && decide ((1 : I64) ≥ (8 : I64))) = false := by
    simp [hnot]
  have hptrD : ptr_at dp ((1 : I64) + Int64.ofInt (0 : Int)) =
      .ok { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + 1) } := by
    have h := ptr_at_eq (p := dp) (off := (1 : I64) + Int64.ofInt (0 : Int))
      (by have hm := int64_toInt_mem dp.offset
          simp only [show ((1 : I64) + Int64.ofInt (0 : Int)).toInt = 1 from rfl]
          unfold i64MinInt at hm ⊢; omega)
      (by simp only [show ((1 : I64) + Int64.ofInt (0 : Int)).toInt = 1 from rfl]; exact hdp)
    simpa using h
  have hptrS : ptr_at dp (((1 : I64) - (1 : I64)) + Int64.ofInt (0 : Int)) =
      .ok { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + 0) } := by
    have h := ptr_at_eq (p := dp) (off := ((1 : I64) - (1 : I64)) + Int64.ofInt (0 : Int))
      (by have hm := int64_toInt_mem dp.offset
          simp only [show (((1 : I64) - (1 : I64)) + Int64.ofInt (0 : Int)).toInt = 0 from rfl]
          unfold i64MinInt at hm ⊢; omega)
      (by simp only [show (((1 : I64) - (1 : I64)) + Int64.ofInt (0 : Int)).toInt = 0 from rfl]
          have hm := int64_toInt_mem dp.offset; omega)
    simpa using h
  have hread : readByte SepHeap.empty { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + 0) } =
      .ub "dangling pointer dereference" :=
    readByte_ub_of_none rfl
  have hbody : ((fun (k : I64) (__bst_53 : (SepHeap × I64)) => do
      let __do_lift ← ptr_at dp (1 + k)
      let __do_lift_1 ← ptr_at dp (__bst_53.2 + k)
      let __do_lift_2 ← readByte __bst_53.1 __do_lift_1
      let __do_lift ← writeByte __bst_53.1 __do_lift __do_lift_2
      pure (LoopStep.cont (__do_lift, __bst_53.2))) :
      I64 → (SepHeap × I64) → Result (LoopStep (SepHeap × I64) SepHeap))
      (Int64.ofInt (0 : Int)) (SepHeap.empty, (1 : I64) - (1 : I64))
      = .ub "dangling pointer dereference" := by
    simp only [hptrD, hptrS, hread, LeadinTheory.result_bind_ok, result_bind_ub]
  have hloop : @rangeLoop (SepHeap × I64) SepHeap (0 : I64) (1 : I64) (SepHeap.empty, (1 : I64) - (1 : I64))
      (fun (k : I64) (__bst_53 : (SepHeap × I64)) => do
        let __do_lift ← ptr_at dp (1 + k)
        let __do_lift_1 ← ptr_at dp (__bst_53.2 + k)
        let __do_lift_2 ← readByte __bst_53.1 __do_lift_1
        let __do_lift ← writeByte __bst_53.1 __do_lift __do_lift_2
        pure (LoopStep.cont (__do_lift, __bst_53.2)))
      = .ub "dangling pointer dereference" := by
    have hnat : @rangeLoopNat (SepHeap × I64) SepHeap (0 : Int) 1 (SepHeap.empty, (1 : I64) - (1 : I64))
        (fun (k : I64) (__bst_53 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (1 + k)
          let __do_lift_1 ← ptr_at dp (__bst_53.2 + k)
          let __do_lift_2 ← readByte __bst_53.1 __do_lift_1
          let __do_lift ← writeByte __bst_53.1 __do_lift __do_lift_2
          pure (LoopStep.cont (__do_lift, __bst_53.2)))
        = .ub "dangling pointer dereference" := by
      unfold rangeLoopNat
      simp only [hbody, LeadinTheory.result_bind_ok, result_bind_ub]
    unfold rangeLoop
    simp only [show ((0 : I64).toInt < (1 : I64).toInt) from by decide, ↓reduceIte,
      show ((0 : I64).toInt) = (0 : Int) from rfl,
      show ((1 : I64).toInt) = (1 : Int) from rfl,
      show ((1 : Int) - (0 : Int)).toNat = 1 from rfl]
    exact hnat
  unfold copy_run
  simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
  simp only [hloop, result_bind_ub]

private theorem copy1_self_exists {h0 hcur : SepHeap} {dp : Ptr} {dI sI : I64}
    {out off n K : Int}
    (hv : validRunRange h0 dp out off n)
    (hinv : lz77Inv h0 hcur dp out off K)
    (hk0 : 0 ≤ K) (hkn : K < n)
    (hdest : dI.toInt = out + K) (hsI : sI.toInt = out - off + K) :
    ∃ h' v qd qs, ptr_at dp dI = .ok qd ∧ ptr_at dp sI = .ok qs ∧
      readByte hcur qs = .ok v ∧ writeByte hcur qd v = .ok h' ∧
      lz77Inv h0 h' dp out off (K + 1) := by
  obtain ⟨blk0, hblk0, _hszmax, hoff1, _hoffout, _hn0, _houtnmax, hsrc0, hbound, hboundmax⟩ := hv
  obtain ⟨hother0, hsize0, houtside0, hrec0⟩ := hinv
  obtain ⟨blkC, hblkC, hszC⟩ := hsize0 blk0 hblk0
  have hqdOff : (Int64.ofInt (dp.offset.toInt + out + K)).toInt =
      dp.offset.toInt + out + K :=
    i64_ofInt_toInt_of_bounds (by omega) (by omega)
  have hqsOff : (Int64.ofInt (dp.offset.toInt + out - off + K)).toInt =
      dp.offset.toInt + out - off + K :=
    i64_ofInt_toInt_of_bounds (by omega) (by omega)
  have hrHex : ∃ v, readByte hcur
      { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - off + K) } = .ok v := by
    refine ⟨_, readByte_of_lookup (blk := blkC) ?_ ?_ ?_⟩
    · exact hblkC
    · rw [hqsOff]; omega
    · rw [hqsOff]; omega
  obtain ⟨v, hr⟩ := hrHex
  have hwHex : ∃ h', writeByte hcur
      { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) } v = .ok h' := by
    refine ⟨_, writeByte_of_lookup (blk := blkC) ?_ ?_ ?_⟩
    · exact hblkC
    · rw [hqdOff]; omega
    · rw [hqdOff]; omega
  obtain ⟨h', hw⟩ := hwHex
  obtain ⟨blkW, hltW, hblkW, _hnnW, hh'⟩ := exists_of_writeByte_eq_ok hw
  have hblkEq : blkC = blkW := Option.some.inj (hblkC.symm.trans hblkW)
  subst hblkEq
  have hpost : lz77Inv h0 h' dp out off (K + 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hh']
      simp only [hk, ↓reduceIte]
      exact hother0 k hk
    · intro blk hblkIn
      have hblkEq2 : blk0 = blk := Option.some.inj (hblk0.symm.trans hblkIn)
      subst hblkEq2
      have halloc' : h' dp.alloc = some
          (blkC.set (Int64.ofInt (dp.offset.toInt + out + K)).toInt.toNat v hltW) := by
        rw [hh']
        simp
      exact ⟨_, halloc', by rw [Array.size_set hltW]; exact hszC⟩
    · intro p hp0 hpmax hout
      have hqOff : (Int64.ofInt p).toInt = p := i64_ofInt_toInt_of_bounds hp0 hpmax
      have hoffNe : ({ alloc := dp.alloc, offset := Int64.ofInt p } : Ptr).offset.toInt ≠
          ({ alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) } : Ptr).offset.toInt := by
        simp only [hqOff, hqdOff]
        rcases hout with hlt | hge <;> omega
      have e1 : readByte h' { alloc := dp.alloc, offset := Int64.ofInt p } =
          readByte hcur { alloc := dp.alloc, offset := Int64.ofInt p } :=
        readByte_writeByte_other_off hw rfl hoffNe
      have houtK : p < dp.offset.toInt + out ∨ p ≥ dp.offset.toInt + out + K := by
        rcases hout with hlt | hge
        · exact Or.inl hlt
        · exact Or.inr (by omega)
      have e2 := houtside0 p hp0 hpmax houtK
      rw [e1, e2]
    · intro j hj0 hjlt
      by_cases hjK : j < K
      · have hdestjOff : (Int64.ofInt (dp.offset.toInt + out + j)).toInt =
            dp.offset.toInt + out + j :=
          i64_ofInt_toInt_of_bounds (by omega) (by omega)
        have hsrcjOff : (Int64.ofInt (dp.offset.toInt + out + j - off)).toInt =
            dp.offset.toInt + out + j - off :=
          i64_ofInt_toInt_of_bounds (by omega) (by omega)
        have eDest : readByte h' { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) } =
            readByte hcur { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) } :=
          readByte_writeByte_other_off hw rfl (by simp only [hdestjOff, hqdOff]; omega)
        have eSrc : readByte h' { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j - off) } =
            readByte hcur { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j - off) } :=
          readByte_writeByte_other_off hw rfl (by simp only [hsrcjOff, hqdOff]; omega)
        rw [eDest, eSrc]
        exact hrec0 j hj0 hjK
      · have hjEq : j = K := by omega
        rw [hjEq, show dp.offset.toInt + out + K - off = dp.offset.toInt + out - off + K by omega]
        have eSrc : readByte h' { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - off + K) } =
            readByte hcur { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - off + K) } :=
          readByte_writeByte_other_off hw rfl (by simp only [hqsOff, hqdOff]; omega)
        rw [readByte_writeByte_self hw, eSrc, hr]
  have hptrD : ptr_at dp dI =
      .ok { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) } := by
    have h := ptr_at_eq (p := dp) (off := dI) (by rw [hdest]; unfold i64MinInt; omega)
      (by rw [hdest]; omega)
    rw [hdest, show dp.offset.toInt + (out + K) = dp.offset.toInt + out + K by omega] at h
    exact h
  have hptrS : ptr_at dp sI =
      .ok { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - off + K) } := by
    have h := ptr_at_eq (p := dp) (off := sI) (by rw [hsI]; unfold i64MinInt; omega)
      (by rw [hsI]; omega)
    rw [hsI, show dp.offset.toInt + (out - off + K) = dp.offset.toInt + out - off + K by omega] at h
    exact h
  exact ⟨h', v, { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) },
    { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - off + K) },
    hptrD, hptrS, hr, hw, hpost⟩

private theorem copy8_self_exists {h0 hcur : SepHeap} {dp : Ptr} {dI sI : I64}
    {out off n K : Int}
    (hv : validRunRange h0 dp out off n)
    (hinv : lz77Inv h0 hcur dp out off K)
    (hk0 : 0 ≤ K) (hk8 : K + 8 ≤ n) (hoff8 : 8 ≤ off)
    (hdest : dI.toInt = out + K) (hsI : sI.toInt = out - off + K) :
    ∃ h' v qd qs, ptr_at dp dI = .ok qd ∧ ptr_at dp sI = .ok qs ∧
      load64 hcur qs = .ok v ∧ store64 hcur qd v = .ok h' ∧
      lz77Inv h0 h' dp out off (K + 8) := by
  obtain ⟨blk0, hblk0, _hszmax, hoff1, _hoffout, _hn0, _houtnmax, hsrc0, hbound, hboundmax⟩ := hv
  obtain ⟨hother0, hsize0, houtside0, hrec0⟩ := hinv
  obtain ⟨blkC, hblkC, hszC⟩ := hsize0 blk0 hblk0
  have hqdOff : (Int64.ofInt (dp.offset.toInt + out + K)).toInt =
      dp.offset.toInt + out + K :=
    i64_ofInt_toInt_of_bounds (by omega) (by omega)
  have hqsOff : (Int64.ofInt (dp.offset.toInt + out - off + K)).toInt =
      dp.offset.toInt + out - off + K :=
    i64_ofInt_toInt_of_bounds (by omega) (by omega)
  have hrHex : ∃ v, readU64LE hcur
      { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - off + K) } = .ok v := by
    refine ⟨_, readU64LE_of_lookup (blk := blkC) ?_ ?_ ?_⟩
    · exact hblkC
    · rw [hqsOff]; omega
    · rw [hqsOff]; omega
  obtain ⟨v, hr⟩ := hrHex
  have hwHex : ∃ h', writeU64LE hcur
      { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) } v = .ok h' := by
    refine ⟨_, writeU64LE_of_lookup (blk := blkC) ?_ ?_ ?_⟩
    · exact hblkC
    · rw [hqdOff]; omega
    · rw [hqdOff]; omega
  obtain ⟨h', hw⟩ := hwHex
  obtain ⟨blkW, _hleW, hblkW, _hnnW, hh'⟩ := exists_of_writeU64LE_eq_ok hw
  have hblkEq : blkC = blkW := Option.some.inj (hblkC.symm.trans hblkW)
  subst hblkEq
  obtain ⟨hcopied, hun⟩ :=
    LeadinTheory.readU64LE_writeU64LE_copies_8_bytes
      (sp := { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - off + K) })
      (dp := { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) })
      (sblk := blkC) hblkC hr hw
  have hpost : lz77Inv h0 h' dp out off (K + 8) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hh']
      simp only [hk, ↓reduceIte]
      exact hother0 k hk
    · intro blk hblkIn
      have hblkEq2 : blk0 = blk := Option.some.inj (hblk0.symm.trans hblkIn)
      subst hblkEq2
      have halloc' : h' dp.alloc = some
          (writeU64Block blkC (Int64.ofInt (dp.offset.toInt + out + K)).toInt.toNat v) := by
        rw [hh']
        simp
      exact ⟨_, halloc', by rw [writeU64Block_size]; exact hszC⟩
    · intro p hp0 hpmax hout
      have hqOff : (Int64.ofInt p).toInt = p := i64_ofInt_toInt_of_bounds hp0 hpmax
      have hunp := hun { alloc := dp.alloc, offset := Int64.ofInt p } (Or.inr ⟨rfl, by
        intro jj hjj heq
        simp only [hqOff, hqdOff] at heq
        rcases hout with hlt | hge <;> omega⟩)
      have houtK : p < dp.offset.toInt + out ∨ p ≥ dp.offset.toInt + out + K := by
        rcases hout with hlt | hge
        · exact Or.inl hlt
        · exact Or.inr (by omega)
      have e2 := houtside0 p hp0 hpmax houtK
      rw [hunp, e2]
    · intro j hj0 hjlt
      by_cases hjK : j < K
      · have hdestjOff : (Int64.ofInt (dp.offset.toInt + out + j)).toInt =
            dp.offset.toInt + out + j :=
          i64_ofInt_toInt_of_bounds (by omega) (by omega)
        have hsrcjOff : (Int64.ofInt (dp.offset.toInt + out + j - off)).toInt =
            dp.offset.toInt + out + j - off :=
          i64_ofInt_toInt_of_bounds (by omega) (by omega)
        have eDest := hun { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) }
          (Or.inr ⟨rfl, by
            intro jj hjj heq
            simp only [hdestjOff, hqdOff] at heq
            omega⟩)
        have eSrc := hun { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j - off) }
          (Or.inr ⟨rfl, by
            intro jj hjj heq
            simp only [hsrcjOff, hqdOff] at heq
            omega⟩)
        rw [eDest, eSrc]
        exact hrec0 j hj0 hjK
      · have hjKge : K ≤ j := by omega
        have ht8 : (j - K).toNat < 8 := by omega
        have hdestjOff : (Int64.ofInt (dp.offset.toInt + out + j)).toInt =
            dp.offset.toInt + out + j :=
          i64_ofInt_toInt_of_bounds (by omega) (by omega)
        have hsrcjOff : (Int64.ofInt (dp.offset.toInt + out + j - off)).toInt =
            dp.offset.toInt + out + j - off :=
          i64_ofInt_toInt_of_bounds (by omega) (by omega)
        have hcop := (hcopied (j - K).toNat
          { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) }
          { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j - off) }
          ht8 rfl
          (by rw [hdestjOff, hqdOff, show ((j - K).toNat : Int) = j - K by omega]; omega)
          rfl
          (by rw [hsrcjOff, hqsOff, show ((j - K).toNat : Int) = j - K by omega]; omega)).2
        have eSrc := hun { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j - off) }
          (Or.inr ⟨rfl, by
            intro jj hjj heq
            simp only [hsrcjOff, hqdOff] at heq
            omega⟩)
        rw [hcop, eSrc]
  have hptrD : ptr_at dp dI =
      .ok { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) } := by
    have h := ptr_at_eq (p := dp) (off := dI) (by rw [hdest]; unfold i64MinInt; omega)
      (by rw [hdest]; omega)
    rw [hdest, show dp.offset.toInt + (out + K) = dp.offset.toInt + out + K by omega] at h
    exact h
  have hptrS : ptr_at dp sI =
      .ok { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - off + K) } := by
    have h := ptr_at_eq (p := dp) (off := sI) (by rw [hsI]; unfold i64MinInt; omega)
      (by rw [hsI]; omega)
    rw [hsI, show dp.offset.toInt + (out - off + K) = dp.offset.toInt + out - off + K by omega] at h
    exact h
  exact ⟨h', v, { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) },
    { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - off + K) },
    hptrD, hptrS, load64_ok_iff.mpr hr, store64_ok_iff.mpr hw, hpost⟩

private theorem move16_self_exists {h0 hcur : SepHeap} {dp : Ptr} {dI sI : I64}
    {out off n K : Int}
    (hv : validRunRange h0 dp out off n)
    (hinv : lz77Inv h0 hcur dp out off K)
    (hk0 : 0 ≤ K) (hk16 : K + 16 ≤ n) (hoff16 : 16 ≤ off)
    (hdest : dI.toInt = out + K) (hsI : sI.toInt = out - off + K) :
    ∃ h', move16 hcur dp dp dI sI = .ok h' ∧ lz77Inv h0 h' dp out off (K + 16) := by
  have hv2 := hv
  obtain ⟨_blk0, _hblk0, _hszmax, _hoff1, hoffout, _hn0, houtnmax, hsrc0, _hbound, hboundmax⟩ := hv2
  have haddD8 : (dI + (8 : I64)).toInt = out + (K + 8) := by
    have h := i64_add_const_toInt (a := dI) (c := 8) (b := (8 : I64)) rfl
      (by unfold i64MinInt; omega) (by omega)
    omega
  have haddS8 : (sI + (8 : I64)).toInt = out - off + (K + 8) := by
    have h := i64_add_const_toInt (a := sI) (c := 8) (b := (8 : I64)) rfl
      (by unfold i64MinInt; omega) (by omega)
    omega
  obtain ⟨hmid, _v1, _qd1, _qs1, hptrD1, hptrS1, hload1, hstore1, hc1⟩ :=
    copy8_self_exists hv hinv hk0 (by omega) (by omega) hdest hsI
  obtain ⟨hfin, _v2, _qd2, _qs2, hptrD2, hptrS2, hload2, hstore2, hc2⟩ :=
    copy8_self_exists hv hc1 (by omega) (by omega) (by omega) haddD8 haddS8
  rw [show (K + 8) + 8 = K + 16 by omega] at hc2
  refine ⟨hfin, ?_, hc2⟩
  unfold move16
  simp only [hptrD1, hptrS1, hload1, hstore1, hptrD2, hptrS2, hload2, hstore2,
    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]

private theorem splat8_step {h0 hcur : SepHeap} {dp : Ptr} {dI : I64} {w : U64} {b : U8}
    {out n K : Int}
    (hv : validRunRange h0 dp out 1 n)
    (hinv : rleInv h0 hcur dp out K)
    (hb : readByte h0 { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - 1) } = .ok b)
    (hk0 : 0 ≤ K) (hk8 : K + 8 ≤ n)
    (hwpack : w = packU64LE b b b b b b b b)
    (hdest : dI.toInt = out + K) :
    ∃ h' qd, ptr_at dp dI = .ok qd ∧ store64 hcur qd w = .ok h' ∧
      rleInv h0 h' dp out (K + 8) := by
  obtain ⟨blk0, hblk0, _hszmax, _hoff1, hoffout, _hn0, _houtnmax, hsrc0, hbound, hboundmax⟩ := hv
  obtain ⟨hother0, hsize0, houtside0, hrec0⟩ := hinv
  obtain ⟨blkC, hblkC, hszC⟩ := hsize0 blk0 hblk0
  have hqdOff : (Int64.ofInt (dp.offset.toInt + out + K)).toInt =
      dp.offset.toInt + out + K :=
    i64_ofInt_toInt_of_bounds (by omega) (by omega)
  have hwHex : ∃ h', writeU64LE hcur
      { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) } w = .ok h' := by
    refine ⟨_, writeU64LE_of_lookup (blk := blkC) ?_ ?_ ?_⟩
    · exact hblkC
    · rw [hqdOff]; omega
    · rw [hqdOff]; omega
  obtain ⟨h', hw⟩ := hwHex
  obtain ⟨blkW, _hleW, hblkW, _hnnW, hh'⟩ := exists_of_writeU64LE_eq_ok hw
  have hblkEq : blkC = blkW := Option.some.inj (hblkC.symm.trans hblkW)
  subst hblkEq
  have hpost : rleInv h0 h' dp out (K + 8) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hh']
      simp only [hk, ↓reduceIte]
      exact hother0 k hk
    · intro blk hblkIn
      have hblkEq2 : blk0 = blk := Option.some.inj (hblk0.symm.trans hblkIn)
      subst hblkEq2
      have halloc' : h' dp.alloc = some
          (writeU64Block blkC (Int64.ofInt (dp.offset.toInt + out + K)).toInt.toNat w) := by
        rw [hh']
        simp
      exact ⟨_, halloc', by rw [writeU64Block_size]; exact hszC⟩
    · intro p hp0 hpmax hout
      have hqOff : (Int64.ofInt p).toInt = p := i64_ofInt_toInt_of_bounds hp0 hpmax
      have e1 : readByte h' { alloc := dp.alloc, offset := Int64.ofInt p } =
          readByte hcur { alloc := dp.alloc, offset := Int64.ofInt p } :=
        writeU64LE_readByte_outside hw rfl (by
          intro jj hjj heq
          simp only [hqOff, hqdOff] at heq
          rcases hout with hlt | hge <;> omega)
      have houtK : p < dp.offset.toInt + out ∨ p ≥ dp.offset.toInt + out + K := by
        rcases hout with hlt | hge
        · exact Or.inl hlt
        · exact Or.inr (by omega)
      have e2 := houtside0 p hp0 hpmax houtK
      rw [e1, e2]
    · intro j hj0 hjlt
      by_cases hjK : j < K
      · have hdestjOff : (Int64.ofInt (dp.offset.toInt + out + j)).toInt =
            dp.offset.toInt + out + j :=
          i64_ofInt_toInt_of_bounds (by omega) (by omega)
        have eDest : readByte h' { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) } =
            readByte hcur { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) } :=
          writeU64LE_readByte_outside hw rfl (by
            intro jj hjj heq
            simp only [hdestjOff, hqdOff] at heq
            omega)
        rw [eDest]
        exact hrec0 j hj0 hjK
      · have hjKge : K ≤ j := by omega
        have ht8 : (j - K).toNat < 8 := by omega
        have hdestjOff : (Int64.ofInt (dp.offset.toInt + out + j)).toInt =
            dp.offset.toInt + out + j :=
          i64_ofInt_toInt_of_bounds (by omega) (by omega)
        have eDest : readByte h' { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) } =
            .ok (unpackU64LEByte w (j - K).toNat) :=
          writeU64LE_readByte_in_range hw ht8 rfl
            (by rw [hdestjOff, hqdOff, show ((j - K).toNat : Int) = j - K by omega]; omega)
        have hunpack : unpackU64LEByte w (j - K).toNat = b := by
          rw [hwpack]
          have hup := unpack_packU64LE_byte (b0 := b) (b1 := b) (b2 := b) (b3 := b)
            (b4 := b) (b5 := b) (b6 := b) (b7 := b) (j := (j - K).toNat) ht8
          rw [hup]
          have hall : ∀ t : Nat, t < 8 → u64LEByteAt b b b b b b b b t = b := by
            intro t ht
            have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
            rcases htc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          exact hall _ ht8
        rw [eDest, hunpack, hb]
  have hptrD : ptr_at dp dI =
      .ok { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) } := by
    have h := ptr_at_eq (p := dp) (off := dI) (by rw [hdest]; unfold i64MinInt; omega)
      (by rw [hdest]; omega)
    rw [hdest, show dp.offset.toInt + (out + K) = dp.offset.toInt + out + K by omega] at h
    exact h
  exact ⟨h', { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) },
    hptrD, store64_ok_iff.mpr hw, hpost⟩

private theorem rle_byte_step {h0 hcur : SepHeap} {dp : Ptr} {dI : I64} {b : U8}
    {out n K : Int}
    (hv : validRunRange h0 dp out 1 n)
    (hinv : rleInv h0 hcur dp out K)
    (hb : readByte h0 { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - 1) } = .ok b)
    (hk0 : 0 ≤ K) (hkn : K < n)
    (hdest : dI.toInt = out + K) :
    ∃ h' qd, ptr_at dp dI = .ok qd ∧ writeByte hcur qd b = .ok h' ∧
      rleInv h0 h' dp out (K + 1) := by
  obtain ⟨blk0, hblk0, _hszmax, _hoff1, hoffout, _hn0, _houtnmax, hsrc0, hbound, hboundmax⟩ := hv
  obtain ⟨hother0, hsize0, houtside0, hrec0⟩ := hinv
  obtain ⟨blkC, hblkC, hszC⟩ := hsize0 blk0 hblk0
  have hqdOff : (Int64.ofInt (dp.offset.toInt + out + K)).toInt =
      dp.offset.toInt + out + K :=
    i64_ofInt_toInt_of_bounds (by omega) (by omega)
  have hwHex : ∃ h', writeByte hcur
      { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) } b = .ok h' := by
    refine ⟨_, writeByte_of_lookup (blk := blkC) ?_ ?_ ?_⟩
    · exact hblkC
    · rw [hqdOff]; omega
    · rw [hqdOff]; omega
  obtain ⟨h', hw⟩ := hwHex
  obtain ⟨blkW, hltW, hblkW, _hnnW, hh'⟩ := exists_of_writeByte_eq_ok hw
  have hblkEq : blkC = blkW := Option.some.inj (hblkC.symm.trans hblkW)
  subst hblkEq
  have hpost : rleInv h0 h' dp out (K + 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hh']
      simp only [hk, ↓reduceIte]
      exact hother0 k hk
    · intro blk hblkIn
      have hblkEq2 : blk0 = blk := Option.some.inj (hblk0.symm.trans hblkIn)
      subst hblkEq2
      have halloc' : h' dp.alloc = some
          (blkC.set (Int64.ofInt (dp.offset.toInt + out + K)).toInt.toNat b hltW) := by
        rw [hh']
        simp
      exact ⟨_, halloc', by rw [Array.size_set hltW]; exact hszC⟩
    · intro p hp0 hpmax hout
      have hqOff : (Int64.ofInt p).toInt = p := i64_ofInt_toInt_of_bounds hp0 hpmax
      have hoffNe : ({ alloc := dp.alloc, offset := Int64.ofInt p } : Ptr).offset.toInt ≠
          ({ alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) } : Ptr).offset.toInt := by
        simp only [hqOff, hqdOff]
        rcases hout with hlt | hge <;> omega
      have e1 : readByte h' { alloc := dp.alloc, offset := Int64.ofInt p } =
          readByte hcur { alloc := dp.alloc, offset := Int64.ofInt p } :=
        readByte_writeByte_other_off hw rfl hoffNe
      have houtK : p < dp.offset.toInt + out ∨ p ≥ dp.offset.toInt + out + K := by
        rcases hout with hlt | hge
        · exact Or.inl hlt
        · exact Or.inr (by omega)
      have e2 := houtside0 p hp0 hpmax houtK
      rw [e1, e2]
    · intro j hj0 hjlt
      by_cases hjK : j < K
      · have hdestjOff : (Int64.ofInt (dp.offset.toInt + out + j)).toInt =
            dp.offset.toInt + out + j :=
          i64_ofInt_toInt_of_bounds (by omega) (by omega)
        have eDest : readByte h' { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) } =
            readByte hcur { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) } :=
          readByte_writeByte_other_off hw rfl
            (by simp only [hdestjOff, hqdOff]; omega)
        rw [eDest]
        exact hrec0 j hj0 hjK
      · have hjEq : j = K := by omega
        rw [hjEq, readByte_writeByte_self hw, hb]
  have hptrD : ptr_at dp dI =
      .ok { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) } := by
    have h := ptr_at_eq (p := dp) (off := dI) (by rw [hdest]; unfold i64MinInt; omega)
      (by rw [hdest]; omega)
    rw [hdest, show dp.offset.toInt + (out + K) = dp.offset.toInt + out + K by omega] at h
    exact h
  exact ⟨h', { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + K) },
    hptrD, hw, hpost⟩

private theorem lz77Window16_step_aux {h0 : SepHeap} {dp : Ptr} {outI srcI : I64}
    {out off n : Int}
    (hv : validRunRange h0 dp out off n)
    (houtI : outI.toInt = out) (hsrcI : srcI.toInt = out - off)
    (hoff16 : 16 ≤ off) :
    ∀ (rem : Nat) (cur : Int) (hcur : SepHeap) (kcur : I64),
      lz77Inv h0 hcur dp out off kcur.toInt →
      0 ≤ kcur.toInt → kcur.toInt ≤ n →
      cur = kcur.toInt →
      kcur.toInt + 16 * (rem : Int) ≤ n →
      ∃ h' k', @stepLoopNat (SepHeap × I64 × I64) SepHeap cur 16 rem (hcur, kcur, srcI)
        (fun (_step_idx : I64) (__bst_9 : (SepHeap × I64 × I64)) => do
          let __do_lift ← move16 __bst_9.1 dp dp (outI + __bst_9.2.1) (__bst_9.2.2 + __bst_9.2.1)
          Result.ok (LoopStep.cont (__do_lift, __bst_9.2.1 + 16, __bst_9.2.2)))
        = .ok (.done (h', k', srcI)) ∧
        lz77Inv h0 h' dp out off k'.toInt ∧
        k'.toInt = kcur.toInt + 16 * (rem : Int) := by
  have hvFacts := hv
  obtain ⟨_blk0, _hblk0, _hszmax, hoff1, hoffout, _hn0, houtnmax, hsrc0, _hbound, _hboundmax⟩ := hvFacts
  intro rem
  induction rem with
  | zero =>
    intro cur hcur kcur hinv _hk0 _hkle _hcurEq _hrem
    exact ⟨hcur, kcur, rfl, hinv, by omega⟩
  | succ rem ih =>
    intro cur hcur kcur hinv hk0 hkle hcurEq hrem
    have hk16 : kcur.toInt + 16 ≤ n := by omega
    have haddD : (outI + kcur).toInt = out + kcur.toInt := by
      have h := i64_add_toInt_of_max (a := outI) (b := kcur)
        (by rw [houtI]; unfold i64MinInt; omega) (by rw [houtI]; omega)
      omega
    have haddS : (srcI + kcur).toInt = out - off + kcur.toInt := by
      have h := i64_add_toInt_of_max (a := srcI) (b := kcur)
        (by rw [hsrcI]; unfold i64MinInt; omega) (by rw [hsrcI]; omega)
      omega
    obtain ⟨hmid, hmove, hcmid⟩ :=
      move16_self_exists hv hinv hk0 hk16 hoff16 haddD haddS
    have haddK : (kcur + (16 : I64)).toInt = kcur.toInt + 16 :=
      i64_add_const_toInt (c := 16) rfl (by unfold i64MinInt; omega) (by omega)
    have hcmid' : lz77Inv h0 hmid dp out off (kcur + (16 : I64)).toInt := by
      rw [haddK]
      exact hcmid
    obtain ⟨hf, kf, hloopEq, hcF, hkfEq⟩ := ih (cur + 16) hmid (kcur + (16 : I64))
      hcmid' (by rw [haddK]; omega) (by rw [haddK]; omega)
      (by rw [haddK]; omega) (by rw [haddK]; omega)
    refine ⟨hf, kf, ?_, hcF, by rw [hkfEq, haddK]; omega⟩
    unfold stepLoopNat
    simp only [hmove, LeadinTheory.result_bind_ok]
    exact hloopEq

private theorem lz77Window16_loop {h0 : SepHeap} {dp : Ptr} {outI srcI nI : I64}
    {out off n : Int}
    (hv : validRunRange h0 dp out off n)
    (houtI : outI.toInt = out) (hsrcI : srcI.toInt = out - off) (hnI : nI.toInt = n)
    (hoff16 : 16 ≤ off) :
    ∃ ha ka, @stepLoopWindow (SepHeap × I64 × I64) SepHeap (0 : I64) nI (16 : I64) (16 : I64)
        (h0, (0 : I64), srcI)
        (fun (_step_idx : I64) (__bst_9 : (SepHeap × I64 × I64)) => do
          let __do_lift ← move16 __bst_9.1 dp dp (outI + __bst_9.2.1) (__bst_9.2.2 + __bst_9.2.1)
          Result.ok (LoopStep.cont (__do_lift, __bst_9.2.1 + 16, __bst_9.2.2)))
        = .ok (.done (ha, ka, srcI)) ∧
      lz77Inv h0 ha dp out off ka.toInt ∧ 0 ≤ ka.toInt ∧ ka.toInt ≤ n := by
  have hvFacts := hv
  obtain ⟨_blk0, _hblk0, _hszmax, _hoff1, _hoffout, hn0, _houtnmax, _hsrc0, _hbound, _hboundmax⟩ := hvFacts
  have hstepPos : ¬ ((16 : I64).toInt ≤ 0) := by
    simp only [show ((16 : I64).toInt) = 16 from rfl]
    omega
  by_cases h16 : 16 ≤ n
  · have hcond : (0 : I64).toInt + (16 : I64).toInt ≤ nI.toInt := by
      rw [hnI]
      simp only [show ((16 : I64).toInt) = 16 from rfl, show ((0 : I64).toInt) = 0 from rfl]
      omega
    have hcast : ((((nI.toInt - (16 : I64).toInt - (0 : I64).toInt) /
        (16 : I64).toInt + 1).toNat) : Int) = (n - 16) / 16 + 1 := by
      rw [hnI]
      simp only [show ((16 : I64).toInt) = 16 from rfl, show ((0 : I64).toInt) = 0 from rfl]
      omega
    obtain ⟨ha, ka, hloopEq, hcA, hkfEq⟩ := lz77Window16_step_aux hv houtI hsrcI hoff16
      (((nI.toInt - (16 : I64).toInt - (0 : I64).toInt) / (16 : I64).toInt + 1).toNat)
      ((0 : I64).toInt) h0 (0 : I64) lz77Inv_zero (by simp)
      (by simp only [show ((0 : I64).toInt) = 0 from rfl]; omega) rfl
      (by rw [hcast]; simp only [show ((0 : I64).toInt) = 0 from rfl]; omega)
    refine ⟨ha, ka, ?_, hcA, ?_, ?_⟩
    · unfold stepLoopWindow
      simp only [hstepPos, hcond, ↓reduceIte]
      exact hloopEq
    · rw [hkfEq, hcast]
      simp only [show ((0 : I64).toInt) = 0 from rfl]
      omega
    · rw [hkfEq, hcast]
      simp only [show ((0 : I64).toInt) = 0 from rfl]
      omega
  · have hcond : ¬ ((0 : I64).toInt + (16 : I64).toInt ≤ nI.toInt) := by
      rw [hnI]
      simp only [show ((16 : I64).toInt) = 16 from rfl, show ((0 : I64).toInt) = 0 from rfl]
      omega
    refine ⟨h0, (0 : I64), ?_, lz77Inv_zero, by simp, by
      simp only [show ((0 : I64).toInt) = 0 from rfl]; omega⟩
    unfold stepLoopWindow
    simp only [hstepPos, hcond, ↓reduceIte]

private theorem lz77Lt_step_aux {h0 : SepHeap} {dp : Ptr} {outI srcI : I64}
    {out off n : Int}
    (hv : validRunRange h0 dp out off n)
    (houtI : outI.toInt = out) (hsrcI : srcI.toInt = out - off) :
    ∀ (rem : Nat) (cur : Int) (hcur : SepHeap) (kcur : I64),
      lz77Inv h0 hcur dp out off kcur.toInt →
      0 ≤ kcur.toInt → kcur.toInt ≤ n →
      cur = kcur.toInt →
      kcur.toInt + (rem : Int) ≤ n →
      ∃ h' k', @stepLoopNat (SepHeap × I64 × I64) SepHeap cur 1 rem (hcur, kcur, srcI)
        (fun (_step_idx : I64) (__bst_23 : (SepHeap × I64 × I64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_23.2.1)
          let __do_lift_1 ← ptr_at dp (__bst_23.2.2 + __bst_23.2.1)
          let __do_lift_2 ← readByte __bst_23.1 __do_lift_1
          let __do_lift ← writeByte __bst_23.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_23.2.1 + 1, __bst_23.2.2)))
        = .ok (.done (h', k', srcI)) ∧
        lz77Inv h0 h' dp out off k'.toInt ∧
        k'.toInt = kcur.toInt + (rem : Int) := by
  have hvFacts := hv
  obtain ⟨_blk0, _hblk0, _hszmax, hoff1, hoffout, _hn0, houtnmax, hsrc0, _hbound, _hboundmax⟩ := hvFacts
  intro rem
  induction rem with
  | zero =>
    intro cur hcur kcur hinv _hk0 _hkle _hcurEq _hrem
    exact ⟨hcur, kcur, rfl, hinv, by simp⟩
  | succ rem ih =>
    intro cur hcur kcur hinv hk0 hkle hcurEq hrem
    have hklt : kcur.toInt < n := by omega
    have haddD : (outI + kcur).toInt = out + kcur.toInt := by
      have h := i64_add_toInt_of_max (a := outI) (b := kcur)
        (by rw [houtI]; unfold i64MinInt; omega) (by rw [houtI]; omega)
      omega
    have haddS : (srcI + kcur).toInt = out - off + kcur.toInt := by
      have h := i64_add_toInt_of_max (a := srcI) (b := kcur)
        (by rw [hsrcI]; unfold i64MinInt; omega) (by rw [hsrcI]; omega)
      omega
    obtain ⟨hnext, _v, _qd, _qs, hptrD, hptrS, hread, hwrite, hcseg⟩ :=
      copy1_self_exists hv hinv hk0 hklt haddD haddS
    have haddK : (kcur + (1 : I64)).toInt = kcur.toInt + 1 :=
      i64_add_const_toInt (c := 1) rfl (by unfold i64MinInt; omega) (by omega)
    have hcseg' : lz77Inv h0 hnext dp out off (kcur + (1 : I64)).toInt := by
      rw [haddK]
      exact hcseg
    obtain ⟨hf, kf, hloopEq, hcF, hkfEq⟩ := ih (cur + 1) hnext (kcur + (1 : I64))
      hcseg' (by rw [haddK]; omega) (by rw [haddK]; omega)
      (by rw [haddK]; omega) (by rw [haddK]; omega)
    refine ⟨hf, kf, ?_, hcF, by rw [hkfEq, haddK]; omega⟩
    unfold stepLoopNat
    simp only [hptrD, hptrS, hread, hwrite, LeadinTheory.result_bind_ok]
    exact hloopEq

private theorem lz77Lt_loop {h0 hcur : SepHeap} {dp : Ptr} {outI srcI nI : I64}
    {out off n : Int} {kcur : I64}
    (hv : validRunRange h0 dp out off n)
    (houtI : outI.toInt = out) (hsrcI : srcI.toInt = out - off) (hnI : nI.toInt = n)
    (hinv : lz77Inv h0 hcur dp out off kcur.toInt)
    (hk0 : 0 ≤ kcur.toInt) (hkle : kcur.toInt ≤ n) :
    ∃ hf kf, @stepLoopLt (SepHeap × I64 × I64) SepHeap kcur nI (1 : I64) (hcur, kcur, srcI)
        (fun (_step_idx : I64) (__bst_23 : (SepHeap × I64 × I64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_23.2.1)
          let __do_lift_1 ← ptr_at dp (__bst_23.2.2 + __bst_23.2.1)
          let __do_lift_2 ← readByte __bst_23.1 __do_lift_1
          let __do_lift ← writeByte __bst_23.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_23.2.1 + 1, __bst_23.2.2)))
        = .ok (.done (hf, kf, srcI)) ∧
      lz77Inv h0 hf dp out off kf.toInt ∧ kf.toInt = n := by
  have hstepPos : ¬ ((1 : I64).toInt ≤ 0) := by
    simp only [show ((1 : I64).toInt) = 1 from rfl]
    omega
  by_cases hklt : kcur.toInt < n
  · have hkltI : kcur.toInt < nI.toInt := by rw [hnI]; exact hklt
    have hcast : ((((nI.toInt - kcur.toInt - 1) / (1 : I64).toInt + 1).toNat) : Int) =
        n - kcur.toInt := by
      rw [hnI]
      simp only [show ((1 : I64).toInt) = 1 from rfl]
      omega
    obtain ⟨hf, kf, hloopEq, hcF, hkfEq⟩ := lz77Lt_step_aux hv houtI hsrcI
      (((nI.toInt - kcur.toInt - 1) / (1 : I64).toInt + 1).toNat) kcur.toInt
      hcur kcur hinv hk0 hkle rfl (by rw [hcast]; omega)
    refine ⟨hf, kf, ?_, hcF, by rw [hkfEq, hcast]; omega⟩
    unfold stepLoopLt
    simp only [hstepPos, hkltI, ↓reduceIte]
    exact hloopEq
  · have hkEq : kcur.toInt = n := by omega
    have hnotlt : ¬ (kcur.toInt < nI.toInt) := by rw [hnI]; exact hklt
    refine ⟨hcur, kcur, ?_, hinv, hkEq⟩
    unfold stepLoopLt
    simp only [hstepPos, hnotlt, ↓reduceIte]

private theorem lz77Range_step_aux {h0 : SepHeap} {dp : Ptr} {outI srcI : I64}
    {out off n : Int}
    (hv : validRunRange h0 dp out off n)
    (houtI : outI.toInt = out) (hsrcI : srcI.toInt = out - off) :
    ∀ (rem : Nat) (cur : Int) (hcur : SepHeap),
      lz77Inv h0 hcur dp out off cur →
      0 ≤ cur → cur + (rem : Int) ≤ n →
      ∃ h', @rangeLoopNat (SepHeap × I64) SepHeap cur rem (hcur, srcI)
        (fun (k : I64) (__bst_53 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (outI + k)
          let __do_lift_1 ← ptr_at dp (__bst_53.2 + k)
          let __do_lift_2 ← readByte __bst_53.1 __do_lift_1
          let __do_lift ← writeByte __bst_53.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_53.2)))
        = .ok (.done (h', srcI)) ∧
        lz77Inv h0 h' dp out off (cur + (rem : Int)) := by
  have hvFacts := hv
  obtain ⟨_blk0, _hblk0, _hszmax, hoff1, hoffout, _hn0, houtnmax, hsrc0, _hbound, _hboundmax⟩ := hvFacts
  intro rem
  induction rem with
  | zero =>
    intro cur hcur hinv _hk0 _hrem
    exact ⟨hcur, rfl, by simpa using hinv⟩
  | succ rem ih =>
    intro cur hcur hinv hk0 hrem
    have hcastSucc : (((rem + 1 : Nat)) : Int) = (rem : Int) + 1 := by simp
    have hrem' : cur + (rem : Int) + 1 ≤ n := by omega
    have hklt : cur < n := by omega
    have hofInt : (Int64.ofInt cur).toInt = cur :=
      i64_ofInt_toInt_of_bounds hk0 (by omega)
    have haddD : (outI + Int64.ofInt cur).toInt = out + cur := by
      have h := i64_add_toInt_of_max (a := outI) (b := Int64.ofInt cur)
        (by rw [houtI, hofInt]; unfold i64MinInt; omega)
        (by rw [houtI, hofInt]; omega)
      omega
    have haddS : (srcI + Int64.ofInt cur).toInt = out - off + cur := by
      have h := i64_add_toInt_of_max (a := srcI) (b := Int64.ofInt cur)
        (by rw [hsrcI, hofInt]; unfold i64MinInt; omega)
        (by rw [hsrcI, hofInt]; omega)
      omega
    obtain ⟨hnext, _v, _qd, _qs, hptrD, hptrS, hread, hwrite, hcseg⟩ :=
      copy1_self_exists hv hinv hk0 hklt haddD haddS
    obtain ⟨hf, hloopEq, hcF⟩ := ih (cur + 1) hnext hcseg (by omega) (by omega)
    have hcF' : lz77Inv h0 hf dp out off (cur + (((rem + 1 : Nat)) : Int)) := by
      have heq : (cur + 1) + (rem : Int) = cur + (((rem + 1 : Nat)) : Int) := by
        rw [hcastSucc]
        omega
      rwa [heq] at hcF
    refine ⟨hf, ?_, hcF'⟩
    unfold rangeLoopNat
    simp only [hptrD, hptrS, hread, hwrite, LeadinTheory.result_bind_ok]
    exact hloopEq

private theorem lz77Range_loop {h0 : SepHeap} {dp : Ptr} {outI srcI nI : I64}
    {out off n : Int}
    (hv : validRunRange h0 dp out off n)
    (houtI : outI.toInt = out) (hsrcI : srcI.toInt = out - off) (hnI : nI.toInt = n) :
    ∃ hf, @rangeLoop (SepHeap × I64) SepHeap (0 : I64) nI (h0, srcI)
        (fun (k : I64) (__bst_53 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (outI + k)
          let __do_lift_1 ← ptr_at dp (__bst_53.2 + k)
          let __do_lift_2 ← readByte __bst_53.1 __do_lift_1
          let __do_lift ← writeByte __bst_53.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_53.2)))
        = .ok (.done (hf, srcI)) ∧
      lz77Inv h0 hf dp out off n := by
  have hvFacts := hv
  obtain ⟨_blk0, _hblk0, _hszmax, _hoff1, _hoffout, hn0, _houtnmax, _hsrc0, _hbound, _hboundmax⟩ := hvFacts
  by_cases hn0lt : 0 < n
  · have hcond : (0 : I64).toInt < nI.toInt := by
      rw [hnI]
      simp only [show ((0 : I64).toInt) = 0 from rfl]
      omega
    have hcast : (((nI.toInt - (0 : I64).toInt).toNat) : Int) = n := by
      rw [hnI]
      simp only [show ((0 : I64).toInt) = 0 from rfl]
      omega
    obtain ⟨hf, hloopEq, hcF⟩ := lz77Range_step_aux hv houtI hsrcI
      ((nI.toInt - (0 : I64).toInt).toNat) ((0 : I64).toInt) h0 lz77Inv_zero (by omega)
      (by rw [hcast]; simp)
    have hcFn : lz77Inv h0 hf dp out off n := by
      have heq : ((0 : I64).toInt) + (((nI.toInt - (0 : I64).toInt).toNat) : Int) = n := by
        rw [hcast]
        simp only [show ((0 : I64).toInt) = 0 from rfl]
        omega
      rwa [heq] at hcF
    refine ⟨hf, ?_, hcFn⟩
    unfold rangeLoop
    simp only [hcond, ↓reduceIte]
    exact hloopEq
  · have hnEq : n = 0 := by omega
    have hcond : ¬ ((0 : I64).toInt < nI.toInt) := by
      rw [hnI]
      simp only [show ((0 : I64).toInt) = 0 from rfl]
      omega
    refine ⟨h0, ?_, by rw [hnEq]; exact lz77Inv_zero⟩
    unfold rangeLoop
    simp only [hcond, ↓reduceIte]

private theorem rleWindow_step_aux {h0 : SepHeap} {dp : Ptr} {outI srcI : I64}
    {seed : Vector U8 8} {w : U64} {b : U8} {out n : Int}
    (hv : validRunRange h0 dp out 1 n)
    (hb : readByte h0 { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - 1) } = .ok b)
    (hwpack : w = packU64LE b b b b b b b b)
    (houtI : outI.toInt = out) :
    ∀ (rem : Nat) (cur : Int) (hcur : SepHeap) (kcur : I64),
      rleInv h0 hcur dp out kcur.toInt →
      0 ≤ kcur.toInt → kcur.toInt ≤ n →
      cur = kcur.toInt →
      kcur.toInt + 8 * (rem : Int) ≤ n →
      ∃ h' k', @stepLoopNat (SepHeap × I64 × Vector U8 8 × I64 × U64) SepHeap cur 8 rem
        (hcur, kcur, seed, srcI, w)
        (fun (_step_idx : I64) (__bst_39 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_39.2.1)
          let __do_lift ← store64 __bst_39.1 __do_lift __bst_39.2.2.2.2
          Result.ok (LoopStep.cont (__do_lift, __bst_39.2.1 + 8, __bst_39.2.2.1, __bst_39.2.2.2.1, __bst_39.2.2.2.2)))
        = .ok (.done (h', k', seed, srcI, w)) ∧
        rleInv h0 h' dp out k'.toInt ∧
        k'.toInt = kcur.toInt + 8 * (rem : Int) := by
  have hvFacts := hv
  obtain ⟨_blk0, _hblk0, _hszmax, _hoff1, hoffout, _hn0, houtnmax, hsrc0, _hbound, _hboundmax⟩ := hvFacts
  intro rem
  induction rem with
  | zero =>
    intro cur hcur kcur hinv _hk0 _hkle _hcurEq _hrem
    exact ⟨hcur, kcur, rfl, hinv, by omega⟩
  | succ rem ih =>
    intro cur hcur kcur hinv hk0 hkle hcurEq hrem
    have hk8 : kcur.toInt + 8 ≤ n := by omega
    have haddD : (outI + kcur).toInt = out + kcur.toInt := by
      have h := i64_add_toInt_of_max (a := outI) (b := kcur)
        (by rw [houtI]; unfold i64MinInt; omega) (by rw [houtI]; omega)
      omega
    obtain ⟨hmid, _qd, hptrD, hstore, hcmid⟩ :=
      splat8_step hv hinv hb hk0 hk8 hwpack haddD
    have haddK : (kcur + (8 : I64)).toInt = kcur.toInt + 8 :=
      i64_add_const_toInt (c := 8) rfl (by unfold i64MinInt; omega) (by omega)
    have hcmid' : rleInv h0 hmid dp out (kcur + (8 : I64)).toInt := by
      rw [haddK]
      exact hcmid
    obtain ⟨hf, kf, hloopEq, hcF, hkfEq⟩ := ih (cur + 8) hmid (kcur + (8 : I64))
      hcmid' (by rw [haddK]; omega) (by rw [haddK]; omega)
      (by rw [haddK]; omega) (by rw [haddK]; omega)
    refine ⟨hf, kf, ?_, hcF, by rw [hkfEq, haddK]; omega⟩
    unfold stepLoopNat
    simp only [hptrD, hstore, LeadinTheory.result_bind_ok]
    exact hloopEq

private theorem rleWindow_loop {h0 : SepHeap} {dp : Ptr} {outI srcI nI : I64}
    {seed : Vector U8 8} {w : U64} {b : U8} {out n : Int}
    (hv : validRunRange h0 dp out 1 n)
    (hb : readByte h0 { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - 1) } = .ok b)
    (hwpack : w = packU64LE b b b b b b b b)
    (houtI : outI.toInt = out) (hnI : nI.toInt = n) :
    ∃ ha ka, @stepLoopWindow (SepHeap × I64 × Vector U8 8 × I64 × U64) SepHeap (0 : I64) nI (8 : I64) (8 : I64)
        (h0, (0 : I64), seed, srcI, w)
        (fun (_step_idx : I64) (__bst_39 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_39.2.1)
          let __do_lift ← store64 __bst_39.1 __do_lift __bst_39.2.2.2.2
          Result.ok (LoopStep.cont (__do_lift, __bst_39.2.1 + 8, __bst_39.2.2.1, __bst_39.2.2.2.1, __bst_39.2.2.2.2)))
        = .ok (.done (ha, ka, seed, srcI, w)) ∧
      rleInv h0 ha dp out ka.toInt ∧ 0 ≤ ka.toInt ∧ ka.toInt ≤ n := by
  have hvFacts := hv
  obtain ⟨_blk0, _hblk0, _hszmax, _hoff1, _hoffout, hn0, _houtnmax, _hsrc0, _hbound, _hboundmax⟩ := hvFacts
  have hstepPos : ¬ ((8 : I64).toInt ≤ 0) := by
    simp only [show ((8 : I64).toInt) = 8 from rfl]
    omega
  by_cases h8 : 8 ≤ n
  · have hcond : (0 : I64).toInt + (8 : I64).toInt ≤ nI.toInt := by
      rw [hnI]
      simp only [show ((8 : I64).toInt) = 8 from rfl, show ((0 : I64).toInt) = 0 from rfl]
      omega
    have hcast : ((((nI.toInt - (8 : I64).toInt - (0 : I64).toInt) /
        (8 : I64).toInt + 1).toNat) : Int) = (n - 8) / 8 + 1 := by
      rw [hnI]
      simp only [show ((8 : I64).toInt) = 8 from rfl, show ((0 : I64).toInt) = 0 from rfl]
      omega
    obtain ⟨ha, ka, hloopEq, hcA, hkfEq⟩ := rleWindow_step_aux hv hb hwpack houtI
      (((nI.toInt - (8 : I64).toInt - (0 : I64).toInt) / (8 : I64).toInt + 1).toNat)
      ((0 : I64).toInt) h0 (0 : I64) rleInv_zero (by simp)
      (by simp only [show ((0 : I64).toInt) = 0 from rfl]; omega) rfl
      (by rw [hcast]; simp only [show ((0 : I64).toInt) = 0 from rfl]; omega)
    refine ⟨ha, ka, ?_, hcA, ?_, ?_⟩
    · unfold stepLoopWindow
      simp only [hstepPos, hcond, ↓reduceIte]
      exact hloopEq
    · rw [hkfEq, hcast]
      simp only [show ((0 : I64).toInt) = 0 from rfl]
      omega
    · rw [hkfEq, hcast]
      simp only [show ((0 : I64).toInt) = 0 from rfl]
      omega
  · have hcond : ¬ ((0 : I64).toInt + (8 : I64).toInt ≤ nI.toInt) := by
      rw [hnI]
      simp only [show ((8 : I64).toInt) = 8 from rfl, show ((0 : I64).toInt) = 0 from rfl]
      omega
    refine ⟨h0, (0 : I64), ?_, rleInv_zero, by simp, by
      simp only [show ((0 : I64).toInt) = 0 from rfl]; omega⟩
    unfold stepLoopWindow
    simp only [hstepPos, hcond, ↓reduceIte]

private theorem rleTail_step_aux {h0 : SepHeap} {dp : Ptr} {outI srcI : I64}
    {seed : Vector U8 8} {w : U64} {b : U8} {out n : Int}
    (hv : validRunRange h0 dp out 1 n)
    (hb : readByte h0 { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - 1) } = .ok b)
    (houtI : outI.toInt = out)
    (hseed : ∀ idx : I64, 0 ≤ idx.toInt → idx.toInt < 8 → fixedGetI64 seed idx = .ok b) :
    ∀ (rem : Nat) (cur : Int) (hcur : SepHeap) (kcur : I64),
      rleInv h0 hcur dp out kcur.toInt →
      0 ≤ kcur.toInt → kcur.toInt ≤ n →
      cur = kcur.toInt →
      kcur.toInt + (rem : Int) ≤ n →
      ∃ h' k', @stepLoopNat (SepHeap × I64 × Vector U8 8 × I64 × U64) SepHeap cur 1 rem
        (hcur, kcur, seed, srcI, w)
        (fun (_step_idx : I64) (__bst_46 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_46.2.1)
          let __do_lift_8 ← i64Rem __bst_46.2.1 8
          let __do_lift_9 ← fixedGetI64 __bst_46.2.2.1 __do_lift_8
          let __do_lift ← writeByte __bst_46.1 __do_lift __do_lift_9
          Result.ok (LoopStep.cont (__do_lift, __bst_46.2.1 + 1, __bst_46.2.2.1, __bst_46.2.2.2.1, __bst_46.2.2.2.2)))
        = .ok (.done (h', k', seed, srcI, w)) ∧
        rleInv h0 h' dp out k'.toInt ∧
        k'.toInt = kcur.toInt + (rem : Int) := by
  have hvFacts := hv
  obtain ⟨_blk0, _hblk0, _hszmax, _hoff1, hoffout, _hn0, houtnmax, hsrc0, _hbound, _hboundmax⟩ := hvFacts
  intro rem
  induction rem with
  | zero =>
    intro cur hcur kcur hinv _hk0 _hkle _hcurEq _hrem
    exact ⟨hcur, kcur, rfl, hinv, by simp⟩
  | succ rem ih =>
    intro cur hcur kcur hinv hk0 hkle hcurEq hrem
    have hklt : kcur.toInt < n := by omega
    have haddD : (outI + kcur).toInt = out + kcur.toInt := by
      have h := i64_add_toInt_of_max (a := outI) (b := kcur)
        (by rw [houtI]; unfold i64MinInt; omega) (by rw [houtI]; omega)
      omega
    obtain ⟨r, hremEq, hrToInt⟩ := i64Rem8_ok hk0
    have hfixed : fixedGetI64 seed r = .ok b := hseed r (by omega) (by omega)
    obtain ⟨hnext, _qd, hptrD, hwrite, hcseg⟩ :=
      rle_byte_step hv hinv hb hk0 hklt haddD
    have haddK : (kcur + (1 : I64)).toInt = kcur.toInt + 1 :=
      i64_add_const_toInt (c := 1) rfl (by unfold i64MinInt; omega) (by omega)
    have hcseg' : rleInv h0 hnext dp out (kcur + (1 : I64)).toInt := by
      rw [haddK]
      exact hcseg
    obtain ⟨hf, kf, hloopEq, hcF, hkfEq⟩ := ih (cur + 1) hnext (kcur + (1 : I64))
      hcseg' (by rw [haddK]; omega) (by rw [haddK]; omega)
      (by rw [haddK]; omega) (by rw [haddK]; omega)
    refine ⟨hf, kf, ?_, hcF, by rw [hkfEq, haddK]; omega⟩
    unfold stepLoopNat
    simp only [hptrD, hremEq, hfixed, hwrite, LeadinTheory.result_bind_ok]
    exact hloopEq

private theorem rleTail_loop {h0 hcur : SepHeap} {dp : Ptr} {outI srcI nI : I64}
    {seed : Vector U8 8} {w : U64} {b : U8} {out n : Int} {kcur : I64}
    (hv : validRunRange h0 dp out 1 n)
    (hb : readByte h0 { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - 1) } = .ok b)
    (houtI : outI.toInt = out) (hnI : nI.toInt = n)
    (hseed : ∀ idx : I64, 0 ≤ idx.toInt → idx.toInt < 8 → fixedGetI64 seed idx = .ok b)
    (hinv : rleInv h0 hcur dp out kcur.toInt)
    (hk0 : 0 ≤ kcur.toInt) (hkle : kcur.toInt ≤ n) :
    ∃ hf kf, @stepLoopLt (SepHeap × I64 × Vector U8 8 × I64 × U64) SepHeap kcur nI (1 : I64)
        (hcur, kcur, seed, srcI, w)
        (fun (_step_idx : I64) (__bst_46 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_46.2.1)
          let __do_lift_8 ← i64Rem __bst_46.2.1 8
          let __do_lift_9 ← fixedGetI64 __bst_46.2.2.1 __do_lift_8
          let __do_lift ← writeByte __bst_46.1 __do_lift __do_lift_9
          Result.ok (LoopStep.cont (__do_lift, __bst_46.2.1 + 1, __bst_46.2.2.1, __bst_46.2.2.2.1, __bst_46.2.2.2.2)))
        = .ok (.done (hf, kf, seed, srcI, w)) ∧
      rleInv h0 hf dp out kf.toInt ∧ kf.toInt = n := by
  have hstepPos : ¬ ((1 : I64).toInt ≤ 0) := by
    simp only [show ((1 : I64).toInt) = 1 from rfl]
    omega
  by_cases hklt : kcur.toInt < n
  · have hkltI : kcur.toInt < nI.toInt := by rw [hnI]; exact hklt
    have hcast : ((((nI.toInt - kcur.toInt - 1) / (1 : I64).toInt + 1).toNat) : Int) =
        n - kcur.toInt := by
      rw [hnI]
      simp only [show ((1 : I64).toInt) = 1 from rfl]
      omega
    obtain ⟨hf, kf, hloopEq, hcF, hkfEq⟩ := rleTail_step_aux hv hb houtI hseed
      (((nI.toInt - kcur.toInt - 1) / (1 : I64).toInt + 1).toNat) kcur.toInt
      hcur kcur hinv hk0 hkle rfl (by rw [hcast]; omega)
    refine ⟨hf, kf, ?_, hcF, by rw [hkfEq, hcast]; omega⟩
    unfold stepLoopLt
    simp only [hstepPos, hkltI, ↓reduceIte]
    exact hloopEq
  · have hkEq : kcur.toInt = n := by omega
    have hnotlt : ¬ (kcur.toInt < nI.toInt) := by rw [hnI]; exact hklt
    refine ⟨hcur, kcur, ?_, hinv, hkEq⟩
    unfold stepLoopLt
    simp only [hstepPos, hnotlt, ↓reduceIte]

private theorem seedRange_step_aux {hc : SepHeap} {dp : Ptr} {srcI : I64}
    {b : U8} {out n : Int}
    (hv : validRunRange hc dp out 1 n)
    (hb : readByte hc { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - 1) } = .ok b)
    (hsI : srcI.toInt = out - 1) :
    ∀ (rem : Nat) (cur : Int) (seed : Vector U8 8),
      (∀ (i : Nat) (hi : i < 8), (i : Int) < cur → seed[i]'hi = b) →
      0 ≤ cur → cur + (rem : Int) ≤ 8 →
      ∃ seed', @rangeLoopNat (SepHeap × Vector U8 8 × I64) SepHeap cur rem (hc, seed, srcI)
        (fun (k : I64) (__bst_30 : (SepHeap × Vector U8 8 × I64)) => do
          let __do_lift ← i64Rem k 1
          let __do_lift ← ptr_at dp (__bst_30.2.2 + __do_lift)
          let __do_lift ← readByte __bst_30.1 __do_lift
          let __do_lift ← fixedSetI64 __bst_30.2.1 k __do_lift
          Result.ok (LoopStep.cont (__bst_30.1, __do_lift, __bst_30.2.2)))
        = .ok (.done (hc, seed', srcI)) ∧
        (∀ (i : Nat) (hi : i < 8), (i : Int) < cur + (rem : Int) → seed'[i]'hi = b) := by
  have hvFacts := hv
  obtain ⟨_blk0, _hblk0, _hszmax, _hoff1, hoffout, hn0, houtnmax, hsrc0, _hbound, hboundmax⟩ := hvFacts
  intro rem
  induction rem with
  | zero =>
    intro cur seed hseed _hk0 _hrem
    exact ⟨seed, rfl, fun i hi hilt => hseed i hi (by omega)⟩
  | succ rem ih =>
    intro cur seed hseed hk0 hrem
    have hcastSucc : (((rem + 1 : Nat)) : Int) = (rem : Int) + 1 := by simp
    have hrem' : cur + (rem : Int) + 1 ≤ 8 := by omega
    have hklt8 : cur < 8 := by omega
    have hkIToInt : (Int64.ofInt cur).toInt = cur :=
      i64_ofInt_toInt_of_bounds hk0 (by unfold i64MaxInt; omega)
    obtain ⟨r, hremEq, hrToInt⟩ := i64Rem1_ok (k := Int64.ofInt cur) (by rw [hkIToInt]; omega)
    have haddSr : (srcI + r).toInt = out - 1 := by
      have h := i64_add_toInt_of_max (a := srcI) (b := r)
        (by rw [hsI, hrToInt]; unfold i64MinInt; omega) (by rw [hsI, hrToInt]; omega)
      omega
    have hptrEq : ptr_at dp (srcI + r) =
        .ok { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - 1) } := by
      have h := ptr_at_eq (p := dp) (off := srcI + r)
        (by rw [haddSr]; unfold i64MinInt; omega) (by rw [haddSr]; omega)
      rw [haddSr, show dp.offset.toInt + (out - 1) = dp.offset.toInt + out - 1 by omega] at h
      exact h
    have hlt8 : (Int64.ofInt cur).toInt.toNat < 8 := by rw [hkIToInt]; omega
    have hsetEq := LeadinTheory.fixedSetI64_of_lt seed (Int64.ofInt cur) b
      (by rw [hkIToInt]; omega) hlt8
    have hseedNext : ∀ (i : Nat) (hi : i < 8), (i : Int) < cur + 1 →
        (seed.set (Int64.ofInt cur).toInt.toNat b hlt8)[i]'hi = b := by
      intro i hi hilt
      by_cases hiEq : i = (Int64.ofInt cur).toInt.toNat
      · subst hiEq
        exact Vector.getElem_set_self hlt8
      · have hidx : (((Int64.ofInt cur).toInt.toNat : Nat) : Int) = cur := by
          rw [hkIToInt]
          exact Int.toNat_of_nonneg hk0
        rw [Vector.getElem_set_ne hlt8 hi (fun hh => hiEq hh.symm)]
        exact hseed i hi (by omega)
    obtain ⟨seedF, hloopEq, hseedF⟩ := ih (cur + 1)
      (seed.set (Int64.ofInt cur).toInt.toNat b hlt8) hseedNext (by omega) (by omega)
    refine ⟨seedF, ?_, fun i hi hilt => hseedF i hi (by omega)⟩
    unfold rangeLoopNat
    simp only [hremEq, hptrEq, hb, hsetEq, LeadinTheory.result_bind_ok]
    exact hloopEq

private theorem seed_loop {hc : SepHeap} {dp : Ptr} {srcI : I64}
    {b : U8} {out n : Int}
    (hv : validRunRange hc dp out 1 n)
    (hb : readByte hc { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - 1) } = .ok b)
    (hsI : srcI.toInt = out - 1) :
    ∃ seed', @rangeLoop (SepHeap × Vector U8 8 × I64) SepHeap (0 : I64) (8 : I64)
        (hc, Vector.replicate 8 (0 : U8), srcI)
        (fun (k : I64) (__bst_30 : (SepHeap × Vector U8 8 × I64)) => do
          let __do_lift ← i64Rem k 1
          let __do_lift ← ptr_at dp (__bst_30.2.2 + __do_lift)
          let __do_lift ← readByte __bst_30.1 __do_lift
          let __do_lift ← fixedSetI64 __bst_30.2.1 k __do_lift
          Result.ok (LoopStep.cont (__bst_30.1, __do_lift, __bst_30.2.2)))
        = .ok (.done (hc, seed', srcI)) ∧
      (∀ (i : Nat) (hi : i < 8), seed'[i]'hi = b) := by
    have hcast8 : ((((8 : I64).toInt - (0 : I64).toInt).toNat) : Int) = 8 := by
      simp only [show ((8 : I64).toInt) = 8 from rfl, show ((0 : I64).toInt) = 0 from rfl]
      omega
    obtain ⟨seed', hloopEq, hseedF⟩ := seedRange_step_aux hv hb hsI
      (((8 : I64).toInt - (0 : I64).toInt).toNat) ((0 : I64).toInt) (Vector.replicate 8 (0 : U8))
      (fun i _hi hilt => (Int.not_lt.mpr (Int.natCast_nonneg i) hilt).elim)
      (by simp) (by rw [hcast8]; simp only [show ((0 : I64).toInt) = 0 from rfl]; omega)
    refine ⟨seed', ?_, fun i hi => hseedF i hi (by
      show (i : Int) < (0 : Int) + (((8 : I64).toInt - (0 : I64).toInt).toNat : Int)
      omega)⟩
    unfold rangeLoop
    simp only [show ((0 : I64).toInt < (8 : I64).toInt) from by decide, ↓reduceIte]
    exact hloopEq

theorem copy_run_byte_loop_lz77_exact : ∀ (h : SepHeap) (dp : Ptr) (out off n limit : I64),
    validRunRange h dp out.toInt off.toInt n.toInt → off.toInt < 8 →
    ((off.toInt ≠ 1 ∧ off.toInt ≠ 2 ∧ off.toInt ≠ 4) ∨ n.toInt < 8) →
    ∃ h', copy_run h dp out off n limit = .ok h' ∧
      lz77Post h h' dp out.toInt off.toInt n.toInt := by
  intro h dp outI offI nI limitI hv hofflt8 hdisj
  have hvFacts := hv
  obtain ⟨_blk0, _hblk0, _hszmax, hoff1, hoffout, hn0, houtnmax, hsrc0, _hbound, _hboundmax⟩ := hvFacts
  have hsrcToInt : (outI - offI).toInt = outI.toInt - offI.toInt :=
    i64_sub_toInt_of_max (by unfold i64MinInt; omega) (by omega)
  have hnot8 : ¬ (offI ≥ (8 : I64)) := by
    intro hh
    have h2 : (8 : Int) ≤ offI.toInt := Int64.le_iff_toInt_le.mp hh
    omega
  have hc1 : (decide (offI ≥ (8 : I64)) && decide ((outI + 8) ≤ limitI)) = false := by
    simp [hnot8]
  have hc2 : (((offI == (1 : I64)) || (offI == (2 : I64)) || (offI == (4 : I64))) &&
      decide (nI ≥ (8 : I64))) = false := by
    rcases hdisj with ⟨ho1, ho2, ho4⟩ | hnlt
    · have e1 : ¬ (offI == (1 : I64)) = true := by
        intro hh
        have heq : offI = (1 : I64) := by simpa using hh
        apply ho1
        rw [heq]
        rfl
      have e2 : ¬ (offI == (2 : I64)) = true := by
        intro hh
        have heq : offI = (2 : I64) := by simpa using hh
        apply ho2
        rw [heq]
        rfl
      have e4 : ¬ (offI == (4 : I64)) = true := by
        intro hh
        have heq : offI = (4 : I64) := by simpa using hh
        apply ho4
        rw [heq]
        rfl
      simp [e1, e2, e4]
    · have hnot : ¬ (nI ≥ (8 : I64)) := by
        intro hh
        have h2 : (8 : Int) ≤ nI.toInt := Int64.le_iff_toInt_le.mp hh
        omega
      simp [hnot]
  obtain ⟨hf, hloopEq, hcF⟩ := lz77Range_loop hv rfl hsrcToInt rfl
  refine ⟨hf, ?_, hcF⟩
  unfold copy_run
  simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
  simp only [hloopEq, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]

theorem copy_run_off_ge_16_lz77_exact : ∀ (h : SepHeap) (dp : Ptr) (out off n limit : I64),
    validRunRange h dp out.toInt off.toInt n.toInt → 16 ≤ off.toInt →
    out.toInt + 8 ≤ limit.toInt → 16 < n.toInt → n.toInt + 16 ≤ i64MaxInt →
    out.toInt + n.toInt + 16 ≤ i64MaxInt →
    ∃ h', copy_run h dp out off n limit = .ok h' ∧
      lz77Post h h' dp out.toInt off.toInt n.toInt := by
  intro h dp outI offI nI limitI hv hoff16 hout8 hn16 _hn16max _hout16max
  have hvFacts := hv
  obtain ⟨_blk0, _hblk0, _hszmax, hoff1, hoffout, hn0, houtnmax, hsrc0, _hbound, _hboundmax⟩ := hvFacts
  have hsrcToInt : (outI - offI).toInt = outI.toInt - offI.toInt :=
    i64_sub_toInt_of_max (by unfold i64MinInt; omega) (by omega)
  have hc1 : (decide (offI ≥ (8 : I64)) && decide ((outI + 8) ≤ limitI)) = true := by
    have h1 : (8 : I64) ≤ offI := Int64.le_iff_toInt_le.mpr (by
      show (8 : Int) ≤ offI.toInt; omega)
    have h2 : (outI + (8 : I64)) ≤ limitI := by
      apply Int64.le_iff_toInt_le.mpr
      have hadd : (outI + (8 : I64)).toInt = outI.toInt + 8 :=
        i64_add_const_toInt (c := 8) rfl (by unfold i64MinInt; omega) (by omega)
      omega
    simp [h1, h2]
  have hnotn8 : ¬ (nI ≤ (8 : I64)) := by
    intro hh
    have h2 : nI.toInt ≤ (8 : Int) := Int64.le_iff_toInt_le.mp hh
    omega
  have hnotn16 : ¬ (nI ≤ (16 : I64)) := by
    intro hh
    have h2 : nI.toInt ≤ (16 : Int) := Int64.le_iff_toInt_le.mp hh
    omega
  have hcnot2 : (decide (offI ≥ (16 : I64)) && decide ((outI + 16) ≤ limitI) &&
      decide (nI ≤ (16 : I64))) = false := by
    simp [hnotn16]
  have hoff16I : offI ≥ (16 : I64) := Int64.le_iff_toInt_le.mpr (by
    show (16 : Int) ≤ offI.toInt; omega)
  obtain ⟨ha, ka, hwinEq, hcA, hka0, hkale⟩ :=
    lz77Window16_loop hv rfl hsrcToInt rfl hoff16
  obtain ⟨hf, _kf, hltEq, hcF, hkfEq⟩ :=
    lz77Lt_loop hv rfl hsrcToInt rfl hcA hka0 hkale
  rw [hkfEq] at hcF
  refine ⟨hf, ?_, hcF⟩
  unfold copy_run
  simp only [hc1, ↓reduceIte, hnotn8, hcnot2, Bool.false_eq_true, ↓reduceIte]
  simp only [hoff16I, ↓reduceIte]
  simp only [hwinEq, hltEq, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]

theorem copy_run_rle_period1_exact : ∀ (h : SepHeap) (dp : Ptr) (out n limit : I64),
    validRunRange h dp out.toInt 1 n.toInt → 8 ≤ n.toInt → n.toInt + 8 ≤ i64MaxInt →
    out.toInt + n.toInt + 8 ≤ i64MaxInt →
    ∃ h', copy_run h dp out (1 : I64) n limit = .ok h' ∧
      rlePeriod1Post h h' dp out.toInt n.toInt := by
  intro h dp outI nI limitI hv h8n _hn8max _hout8max
  have hvFacts := hv
  obtain ⟨blk0, hblk0, _hszmax, _hoff1, hoffout, hn0, houtnmax, hsrc0, hbound, hboundmax⟩ := hvFacts
  have hsrcToInt : (outI - (1 : I64)).toInt = outI.toInt - 1 := by
    have hsub := i64_sub_toInt_of_max (a := outI) (b := (1 : I64))
      (by show i64MinInt ≤ outI.toInt - 1; unfold i64MinInt; omega)
      (by show outI.toInt - 1 ≤ i64MaxInt; omega)
    exact hsub
  have hnot1 : ¬ ((1 : I64) ≥ (8 : I64)) := by
    intro hh
    have h2 : (8 : Int) ≤ (1 : I64).toInt := Int64.le_iff_toInt_le.mp hh
    simp at h2
  have hc1 : (decide ((1 : I64) ≥ (8 : I64)) && decide ((outI + 8) ≤ limitI)) = false := by
    simp [hnot1]
  have hc2 : ((((1 : I64) == (1 : I64)) || ((1 : I64) == (2 : I64)) || ((1 : I64) == (4 : I64))) &&
      decide (nI ≥ (8 : I64))) = true := by
    have hn8I : (8 : I64) ≤ nI := Int64.le_iff_toInt_le.mpr (by
      show (8 : Int) ≤ nI.toInt; omega)
    simp [hn8I]
  have hsrcOff : (Int64.ofInt (dp.offset.toInt + outI.toInt - 1)).toInt =
      dp.offset.toInt + outI.toInt - 1 :=
    i64_ofInt_toInt_of_bounds (by omega) (by omega)
  have hbHex : ∃ b, readByte h
      { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + outI.toInt - 1) } = .ok b := by
    refine ⟨_, readByte_of_lookup (blk := blk0) ?_ ?_ ?_⟩
    · exact hblk0
    · rw [hsrcOff]; omega
    · rw [hsrcOff]; omega
  obtain ⟨b, hb⟩ := hbHex
  obtain ⟨seed', hseedLoopEq, hseedEntries⟩ := seed_loop hv hb hsrcToInt
  have hfixed : ∀ idx : I64, 0 ≤ idx.toInt → idx.toInt < 8 → fixedGetI64 seed' idx = .ok b := by
    intro idx h0idx h8idx
    rw [LeadinTheory.fixedGetI64_of_lt seed' idx h0idx (by omega)]
    congr 1
    exact hseedEntries idx.toInt.toNat (by omega)
  have hf0 : fixedGetI64 seed' (0 : I64) = .ok b := hfixed _ (by decide) (by decide)
  have hf1 : fixedGetI64 seed' (1 : I64) = .ok b := hfixed _ (by decide) (by decide)
  have hf2 : fixedGetI64 seed' (2 : I64) = .ok b := hfixed _ (by decide) (by decide)
  have hf3 : fixedGetI64 seed' (3 : I64) = .ok b := hfixed _ (by decide) (by decide)
  have hf4 : fixedGetI64 seed' (4 : I64) = .ok b := hfixed _ (by decide) (by decide)
  have hf5 : fixedGetI64 seed' (5 : I64) = .ok b := hfixed _ (by decide) (by decide)
  have hf6 : fixedGetI64 seed' (6 : I64) = .ok b := hfixed _ (by decide) (by decide)
  have hf7 : fixedGetI64 seed' (7 : I64) = .ok b := hfixed _ (by decide) (by decide)
  obtain ⟨ha, ka, hwinEq, hcA, hka0, hkale⟩ :=
    rleWindow_loop hv hb rfl rfl rfl (seed := seed') (w := packU64LE b b b b b b b b) (srcI := outI - (1 : I64))
  obtain ⟨hf, _kf, hltEq, hcF, hkfEq⟩ :=
    rleTail_loop hv hb rfl rfl hfixed hcA hka0 hkale (srcI := outI - (1 : I64)) (w := packU64LE b b b b b b b b)
  rw [hkfEq] at hcF
  refine ⟨hf, ?_, hcF⟩
  unfold copy_run
  simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
  simp only [hseedLoopEq, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7,
    LeadinTheory.result_bind_ok, hwinEq, hltEq, LeadinTheory.result_pure_eq]

private theorem stepLoopNat_frame_pair_gen {α : Type} {body : I64 → (SepHeap × α) → Result (LoopStep (SepHeap × α) SepHeap)}
    (hbody : ∀ (idx : I64) {h1 h2 : SepHeap} {a : α} {step : LoopStep (SepHeap × α) SepHeap},
      SepHeap.disjoint h1 h2 → body idx (h1, a) = .ok step →
      (∀ h' a', step = .cont (h', a') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.cont (SepHeap.union h' h2, a'))) ∧
      (∀ h' a', step = .brk (h', a') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.brk (SepHeap.union h' h2, a'))) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.ret (SepHeap.union r h2)))) :
    ∀ (rem : Nat) (cur stepInt : Int) {h1 h2 : SepHeap} {a : α}
      {out : LoopOut (SepHeap × α) SepHeap}, SepHeap.disjoint h1 h2 →
      stepLoopNat cur stepInt rem (h1, a) body = .ok out →
      (∀ h' a', out = .done (h', a') → SepHeap.disjoint h' h2 ∧
        stepLoopNat cur stepInt rem (SepHeap.union h1 h2, a) body =
          .ok (.done (SepHeap.union h' h2, a'))) ∧
      (∀ r, out = .ret r → SepHeap.disjoint r h2 ∧
        stepLoopNat cur stepInt rem (SepHeap.union h1 h2, a) body =
          .ok (.ret (SepHeap.union r h2))) := by
  intro rem
  induction rem with
  | zero =>
    intro cur _stepInt _h1 _h2 _a _out hd hloop
    have hout : _out = .done (_h1, _a) := by
      have hh : stepLoopNat cur _stepInt 0 (_h1, _a) body = .ok (.done (_h1, _a)) := rfl
      rw [hh] at hloop
      exact (Result.ok.inj hloop).symm
    subst hout
    refine ⟨?_, ?_⟩
    · intro h' a' hout'
      cases hout'
      exact ⟨hd, rfl⟩
    · intro r hr
      cases hr
  | succ rem ih =>
    intro cur stepInt h1 h2 a out hd hloop
    unfold stepLoopNat at hloop
    cases hbodyRes : body (Int64.ofInt cur) (h1, a) with
    | ub m => simp [hbodyRes] at hloop
    | ok step =>
      simp only [hbodyRes, LeadinTheory.result_bind_ok] at hloop
      obtain ⟨hcontF, hbrkF, hretF⟩ := hbody (Int64.ofInt cur) hd hbodyRes
      cases step with
      | cont st' =>
        rcases st' with ⟨h1', a'⟩
        obtain ⟨hd', hbodyU⟩ := hcontF h1' a' rfl
        obtain ⟨hdoneF, hretF'⟩ := ih (cur + stepInt) stepInt hd' hloop
        constructor
        · intro h'' a'' hout
          obtain ⟨hd'', hloopU⟩ := hdoneF h'' a'' hout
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
        rcases st' with ⟨h1', a'⟩
        obtain ⟨hd', hbodyU⟩ := hbrkF h1' a' rfl
        have hout : out = .done (h1', a') := (Result.ok.inj hloop).symm
        constructor
        · intro h'' a'' hout'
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
        · intro h'' a'' hout'
          rw [hout] at hout'
          cases hout'
        · intro r' hr
          rw [hout] at hr
          cases hr
          refine ⟨hd', ?_⟩
          unfold stepLoopNat
          simp [hbodyU]

private theorem stepLoopWindow_frame_pair_gen {α : Type} {body : I64 → (SepHeap × α) → Result (LoopStep (SepHeap × α) SepHeap)}
    (hbody : ∀ (idx : I64) {h1 h2 : SepHeap} {a : α} {step : LoopStep (SepHeap × α) SepHeap},
      SepHeap.disjoint h1 h2 → body idx (h1, a) = .ok step →
      (∀ h' a', step = .cont (h', a') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.cont (SepHeap.union h' h2, a'))) ∧
      (∀ h' a', step = .brk (h', a') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.brk (SepHeap.union h' h2, a'))) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.ret (SepHeap.union r h2)))) :
    ∀ {lo hi window stepI : I64} {h1 h2 : SepHeap} {a : α}
      {out : LoopOut (SepHeap × α) SepHeap}, SepHeap.disjoint h1 h2 →
      stepLoopWindow lo hi window stepI (h1, a) body = .ok out →
      (∀ h' a', out = .done (h', a') → SepHeap.disjoint h' h2 ∧
        stepLoopWindow lo hi window stepI (SepHeap.union h1 h2, a) body =
          .ok (.done (SepHeap.union h' h2, a'))) ∧
      (∀ r, out = .ret r → SepHeap.disjoint r h2 ∧
        stepLoopWindow lo hi window stepI (SepHeap.union h1 h2, a) body =
          .ok (.ret (SepHeap.union r h2))) := by
  intro lo hi window stepI h1 h2 a out hd hloop
  by_cases hstep : stepI.toInt ≤ 0
  · unfold stepLoopWindow at hloop
    simp only [hstep, ↓reduceIte] at hloop
    cases hloop
  · by_cases hcond : lo.toInt + window.toInt ≤ hi.toInt
    · unfold stepLoopWindow at hloop
      simp only [hstep, hcond, ↓reduceIte] at hloop
      obtain ⟨hdoneF, hretF⟩ := stepLoopNat_frame_pair_gen hbody _ _ _ hd hloop
      constructor
      · intro h' a' hout
        obtain ⟨hd', hloopU⟩ := hdoneF h' a' hout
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
      have hout : out = .done (h1, a) := (Result.ok.inj hloop).symm
      subst hout
      constructor
      · intro h' a' hout'
        cases hout'
        refine ⟨hd, ?_⟩
        unfold stepLoopWindow
        simp [hstep, hcond]
      · intro r hr
        cases hr

private theorem stepLoopLt_frame_pair_gen {α : Type} {body : I64 → (SepHeap × α) → Result (LoopStep (SepHeap × α) SepHeap)}
    (hbody : ∀ (idx : I64) {h1 h2 : SepHeap} {a : α} {step : LoopStep (SepHeap × α) SepHeap},
      SepHeap.disjoint h1 h2 → body idx (h1, a) = .ok step →
      (∀ h' a', step = .cont (h', a') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.cont (SepHeap.union h' h2, a'))) ∧
      (∀ h' a', step = .brk (h', a') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.brk (SepHeap.union h' h2, a'))) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.ret (SepHeap.union r h2)))) :
    ∀ {lo hi stepI : I64} {h1 h2 : SepHeap} {a : α}
      {out : LoopOut (SepHeap × α) SepHeap}, SepHeap.disjoint h1 h2 →
      stepLoopLt lo hi stepI (h1, a) body = .ok out →
      (∀ h' a', out = .done (h', a') → SepHeap.disjoint h' h2 ∧
        stepLoopLt lo hi stepI (SepHeap.union h1 h2, a) body =
          .ok (.done (SepHeap.union h' h2, a'))) ∧
      (∀ r, out = .ret r → SepHeap.disjoint r h2 ∧
        stepLoopLt lo hi stepI (SepHeap.union h1 h2, a) body =
          .ok (.ret (SepHeap.union r h2))) := by
  intro lo hi stepI h1 h2 a out hd hloop
  by_cases hstep : stepI.toInt ≤ 0
  · unfold stepLoopLt at hloop
    simp only [hstep, ↓reduceIte] at hloop
    cases hloop
  · by_cases hcond : lo.toInt < hi.toInt
    · unfold stepLoopLt at hloop
      simp only [hstep, hcond, ↓reduceIte] at hloop
      obtain ⟨hdoneF, hretF⟩ := stepLoopNat_frame_pair_gen hbody _ _ _ hd hloop
      constructor
      · intro h' a' hout
        obtain ⟨hd', hloopU⟩ := hdoneF h' a' hout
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
      have hout : out = .done (h1, a) := (Result.ok.inj hloop).symm
      subst hout
      constructor
      · intro h' a' hout'
        cases hout'
        refine ⟨hd, ?_⟩
        unfold stepLoopLt
        simp [hstep, hcond]
      · intro r hr
        cases hr

private theorem rangeLoopNat_frame_pair_gen {α : Type} {body : I64 → (SepHeap × α) → Result (LoopStep (SepHeap × α) SepHeap)}
    (hbody : ∀ (idx : I64) {h1 h2 : SepHeap} {a : α} {step : LoopStep (SepHeap × α) SepHeap},
      SepHeap.disjoint h1 h2 → body idx (h1, a) = .ok step →
      (∀ h' a', step = .cont (h', a') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.cont (SepHeap.union h' h2, a'))) ∧
      (∀ h' a', step = .brk (h', a') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.brk (SepHeap.union h' h2, a'))) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.ret (SepHeap.union r h2)))) :
    ∀ (rem : Nat) (cur : Int) {h1 h2 : SepHeap} {a : α}
      {out : LoopOut (SepHeap × α) SepHeap}, SepHeap.disjoint h1 h2 →
      rangeLoopNat cur rem (h1, a) body = .ok out →
      (∀ h' a', out = .done (h', a') → SepHeap.disjoint h' h2 ∧
        rangeLoopNat cur rem (SepHeap.union h1 h2, a) body =
          .ok (.done (SepHeap.union h' h2, a'))) ∧
      (∀ r, out = .ret r → SepHeap.disjoint r h2 ∧
        rangeLoopNat cur rem (SepHeap.union h1 h2, a) body =
          .ok (.ret (SepHeap.union r h2))) := by
  intro rem
  induction rem with
  | zero =>
    intro cur _h1 _h2 _a _out hd hloop
    have hout : _out = .done (_h1, _a) := by
      have hh : rangeLoopNat cur 0 (_h1, _a) body = .ok (.done (_h1, _a)) := rfl
      rw [hh] at hloop
      exact (Result.ok.inj hloop).symm
    subst hout
    refine ⟨?_, ?_⟩
    · intro h' a' hout'
      cases hout'
      exact ⟨hd, rfl⟩
    · intro r hr
      cases hr
  | succ rem ih =>
    intro cur h1 h2 a out hd hloop
    unfold rangeLoopNat at hloop
    cases hbodyRes : body (Int64.ofInt cur) (h1, a) with
    | ub m => simp [hbodyRes] at hloop
    | ok step =>
      simp only [hbodyRes, LeadinTheory.result_bind_ok] at hloop
      obtain ⟨hcontF, hbrkF, hretF⟩ := hbody (Int64.ofInt cur) hd hbodyRes
      cases step with
      | cont st' =>
        rcases st' with ⟨h1', a'⟩
        obtain ⟨hd', hbodyU⟩ := hcontF h1' a' rfl
        obtain ⟨hdoneF, hretF'⟩ := ih (cur + 1) hd' hloop
        constructor
        · intro h'' a'' hout
          obtain ⟨hd'', hloopU⟩ := hdoneF h'' a'' hout
          refine ⟨hd'', ?_⟩
          unfold rangeLoopNat
          simp only [hbodyU, LeadinTheory.result_bind_ok]
          exact hloopU
        · intro r hr
          obtain ⟨hd'', hloopU⟩ := hretF' r hr
          refine ⟨hd'', ?_⟩
          unfold rangeLoopNat
          simp only [hbodyU, LeadinTheory.result_bind_ok]
          exact hloopU
      | brk st' =>
        rcases st' with ⟨h1', a'⟩
        obtain ⟨hd', hbodyU⟩ := hbrkF h1' a' rfl
        have hout : out = .done (h1', a') := (Result.ok.inj hloop).symm
        constructor
        · intro h'' a'' hout'
          rw [hout] at hout'
          cases hout'
          refine ⟨hd', ?_⟩
          unfold rangeLoopNat
          simp [hbodyU]
        · intro r hr
          rw [hout] at hr
          cases hr
      | ret r =>
        obtain ⟨hd', hbodyU⟩ := hretF r rfl
        have hout : out = .ret r := (Result.ok.inj hloop).symm
        constructor
        · intro h'' a'' hout'
          rw [hout] at hout'
          cases hout'
        · intro r' hr
          rw [hout] at hr
          cases hr
          refine ⟨hd', ?_⟩
          unfold rangeLoopNat
          simp [hbodyU]

private theorem rangeLoop_frame_pair_gen {α : Type} {body : I64 → (SepHeap × α) → Result (LoopStep (SepHeap × α) SepHeap)}
    (hbody : ∀ (idx : I64) {h1 h2 : SepHeap} {a : α} {step : LoopStep (SepHeap × α) SepHeap},
      SepHeap.disjoint h1 h2 → body idx (h1, a) = .ok step →
      (∀ h' a', step = .cont (h', a') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.cont (SepHeap.union h' h2, a'))) ∧
      (∀ h' a', step = .brk (h', a') → SepHeap.disjoint h' h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.brk (SepHeap.union h' h2, a'))) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        body idx (SepHeap.union h1 h2, a) = .ok (LoopStep.ret (SepHeap.union r h2)))) :
    ∀ {lo hi : I64} {h1 h2 : SepHeap} {a : α}
      {out : LoopOut (SepHeap × α) SepHeap}, SepHeap.disjoint h1 h2 →
      rangeLoop lo hi (h1, a) body = .ok out →
      (∀ h' a', out = .done (h', a') → SepHeap.disjoint h' h2 ∧
        rangeLoop lo hi (SepHeap.union h1 h2, a) body =
          .ok (.done (SepHeap.union h' h2, a'))) ∧
      (∀ r, out = .ret r → SepHeap.disjoint r h2 ∧
        rangeLoop lo hi (SepHeap.union h1 h2, a) body =
          .ok (.ret (SepHeap.union r h2))) := by
  intro lo hi h1 h2 a out hd hloop
  by_cases hcond : lo.toInt < hi.toInt
  · unfold rangeLoop at hloop
    simp only [hcond, ↓reduceIte] at hloop
    obtain ⟨hdoneF, hretF⟩ := rangeLoopNat_frame_pair_gen hbody _ _ hd hloop
    constructor
    · intro h' a' hout
      obtain ⟨hd', hloopU⟩ := hdoneF h' a' hout
      refine ⟨hd', ?_⟩
      unfold rangeLoop
      simp only [hcond, ↓reduceIte]
      exact hloopU
    · intro r hr
      obtain ⟨hd', hloopU⟩ := hretF r hr
      refine ⟨hd', ?_⟩
      unfold rangeLoop
      simp only [hcond, ↓reduceIte]
      exact hloopU
  · unfold rangeLoop at hloop
    simp only [hcond, ↓reduceIte] at hloop
    have hout : out = .done (h1, a) := (Result.ok.inj hloop).symm
    subst hout
    constructor
    · intro h' a' hout'
      cases hout'
      refine ⟨hd, ?_⟩
      unfold rangeLoop
      simp [hcond]
    · intro r hr
      cases hr

private theorem bodyWin16_frame_simp (dp : Ptr) (outI idx : I64) :
    ∀ {h1 h2 : SepHeap} {kk ss : I64} {step : LoopStep (SepHeap × I64 × I64) SepHeap},
      SepHeap.disjoint h1 h2 →
      (fun (_step_idx : I64) (__bst_9 : (SepHeap × I64 × I64)) => do
        let __do_lift ← move16 __bst_9.1 dp dp (outI + __bst_9.2.1) (__bst_9.2.2 + __bst_9.2.1)
        Result.ok (LoopStep.cont (__do_lift, __bst_9.2.1 + 16, __bst_9.2.2))) idx (h1, kk, ss) = .ok step →
      (∀ h' a', step = .cont (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_9 : (SepHeap × I64 × I64)) => do
          let __do_lift ← move16 __bst_9.1 dp dp (outI + __bst_9.2.1) (__bst_9.2.2 + __bst_9.2.1)
          Result.ok (LoopStep.cont (__do_lift, __bst_9.2.1 + 16, __bst_9.2.2))) idx (SepHeap.union h1 h2, kk, ss) =
          .ok ((LoopStep.cont (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ h' a', step = .brk (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_9 : (SepHeap × I64 × I64)) => do
          let __do_lift ← move16 __bst_9.1 dp dp (outI + __bst_9.2.1) (__bst_9.2.2 + __bst_9.2.1)
          Result.ok (LoopStep.cont (__do_lift, __bst_9.2.1 + 16, __bst_9.2.2))) idx (SepHeap.union h1 h2, kk, ss) =
          .ok ((LoopStep.brk (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        (fun (_step_idx : I64) (__bst_9 : (SepHeap × I64 × I64)) => do
          let __do_lift ← move16 __bst_9.1 dp dp (outI + __bst_9.2.1) (__bst_9.2.2 + __bst_9.2.1)
          Result.ok (LoopStep.cont (__do_lift, __bst_9.2.1 + 16, __bst_9.2.2))) idx (SepHeap.union h1 h2, kk, ss) =
          .ok ((LoopStep.ret (SepHeap.union r h2) : LoopStep _ SepHeap))) := by
  intro h1 h2 kk ss step hd hbodyEq
  cases hm : move16 h1 dp dp (outI + kk) (ss + kk) with
  | ub m => simp [hm] at hbodyEq
  | ok hnext =>
    have hstep : step = .cont (hnext, kk + 16, ss) := by
      have hh := hbodyEq
      simp only [hm, LeadinTheory.result_bind_ok] at hh
      exact (Result.ok.inj hh).symm
    obtain ⟨hdNext, hmU⟩ := move16_frame hd hm
    refine ⟨?_, ?_, ?_⟩
    · intro h' a' hstepEq
      rw [hstep] at hstepEq
      cases hstepEq
      refine ⟨hdNext, ?_⟩
      simp only [hmU, LeadinTheory.result_bind_ok]
    · intro h' a' hstepEq
      rw [hstep] at hstepEq
      cases hstepEq
    · intro r hstepEq
      rw [hstep] at hstepEq
      cases hstepEq

private theorem bodyWin8_frame_simp (dp : Ptr) (outI idx : I64) :
    ∀ {h1 h2 : SepHeap} {kk ss : I64} {step : LoopStep (SepHeap × I64 × I64) SepHeap},
      SepHeap.disjoint h1 h2 →
      (fun (_step_idx : I64) (__bst_16 : (SepHeap × I64 × I64)) => do
        let __do_lift ← ptr_at dp (outI + __bst_16.2.1)
        let __do_lift_1 ← ptr_at dp (__bst_16.2.2 + __bst_16.2.1)
        let __do_lift_2 ← load64 __bst_16.1 __do_lift_1
        let __do_lift ← store64 __bst_16.1 __do_lift __do_lift_2
        Result.ok (LoopStep.cont (__do_lift, __bst_16.2.1 + 8, __bst_16.2.2))) idx (h1, kk, ss) = .ok step →
      (∀ h' a', step = .cont (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_16 : (SepHeap × I64 × I64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_16.2.1)
          let __do_lift_1 ← ptr_at dp (__bst_16.2.2 + __bst_16.2.1)
          let __do_lift_2 ← load64 __bst_16.1 __do_lift_1
          let __do_lift ← store64 __bst_16.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_16.2.1 + 8, __bst_16.2.2))) idx (SepHeap.union h1 h2, kk, ss) =
          .ok ((LoopStep.cont (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ h' a', step = .brk (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_16 : (SepHeap × I64 × I64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_16.2.1)
          let __do_lift_1 ← ptr_at dp (__bst_16.2.2 + __bst_16.2.1)
          let __do_lift_2 ← load64 __bst_16.1 __do_lift_1
          let __do_lift ← store64 __bst_16.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_16.2.1 + 8, __bst_16.2.2))) idx (SepHeap.union h1 h2, kk, ss) =
          .ok ((LoopStep.brk (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        (fun (_step_idx : I64) (__bst_16 : (SepHeap × I64 × I64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_16.2.1)
          let __do_lift_1 ← ptr_at dp (__bst_16.2.2 + __bst_16.2.1)
          let __do_lift_2 ← load64 __bst_16.1 __do_lift_1
          let __do_lift ← store64 __bst_16.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_16.2.1 + 8, __bst_16.2.2))) idx (SepHeap.union h1 h2, kk, ss) =
          .ok ((LoopStep.ret (SepHeap.union r h2) : LoopStep _ SepHeap))) := by
  intro h1 h2 kk ss step hd hbodyEq
  cases hpD : ptr_at dp (outI + kk) with
  | ub m => simp [hpD] at hbodyEq
  | ok qd =>
    cases hpS : ptr_at dp (ss + kk) with
    | ub m => simp [hpD, hpS] at hbodyEq
    | ok qs =>
      cases hl : load64 h1 qs with
      | ub m => simp [hpD, hpS, hl] at hbodyEq
      | ok v =>
        cases hs : store64 h1 qd v with
        | ub m => simp [hpD, hpS, hl, hs] at hbodyEq
        | ok hnext =>
          have hstep : step = .cont (hnext, kk + 8, ss) := by
            have hh := hbodyEq
            simp only [hpD, hpS, hl, hs, LeadinTheory.result_bind_ok] at hh
            exact (Result.ok.inj hh).symm
          have hlU := load64_frame hd hl
          obtain ⟨hdNext, hsU⟩ := store64_frame hd hs
          refine ⟨?_, ?_, ?_⟩
          · intro h' a' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq
            refine ⟨hdNext, ?_⟩
            simp only [hpD, hpS, hlU, hsU, LeadinTheory.result_bind_ok]
          · intro h' a' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq
          · intro r hstepEq
            rw [hstep] at hstepEq
            cases hstepEq

private theorem bodyLt_frame_simp (dp : Ptr) (outI idx : I64) :
    ∀ {h1 h2 : SepHeap} {kk ss : I64} {step : LoopStep (SepHeap × I64 × I64) SepHeap},
      SepHeap.disjoint h1 h2 →
      (fun (_step_idx : I64) (__bst_23 : (SepHeap × I64 × I64)) => do
        let __do_lift ← ptr_at dp (outI + __bst_23.2.1)
        let __do_lift_1 ← ptr_at dp (__bst_23.2.2 + __bst_23.2.1)
        let __do_lift_2 ← readByte __bst_23.1 __do_lift_1
        let __do_lift ← writeByte __bst_23.1 __do_lift __do_lift_2
        Result.ok (LoopStep.cont (__do_lift, __bst_23.2.1 + 1, __bst_23.2.2))) idx (h1, kk, ss) = .ok step →
      (∀ h' a', step = .cont (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_23 : (SepHeap × I64 × I64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_23.2.1)
          let __do_lift_1 ← ptr_at dp (__bst_23.2.2 + __bst_23.2.1)
          let __do_lift_2 ← readByte __bst_23.1 __do_lift_1
          let __do_lift ← writeByte __bst_23.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_23.2.1 + 1, __bst_23.2.2))) idx (SepHeap.union h1 h2, kk, ss) =
          .ok ((LoopStep.cont (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ h' a', step = .brk (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_23 : (SepHeap × I64 × I64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_23.2.1)
          let __do_lift_1 ← ptr_at dp (__bst_23.2.2 + __bst_23.2.1)
          let __do_lift_2 ← readByte __bst_23.1 __do_lift_1
          let __do_lift ← writeByte __bst_23.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_23.2.1 + 1, __bst_23.2.2))) idx (SepHeap.union h1 h2, kk, ss) =
          .ok ((LoopStep.brk (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        (fun (_step_idx : I64) (__bst_23 : (SepHeap × I64 × I64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_23.2.1)
          let __do_lift_1 ← ptr_at dp (__bst_23.2.2 + __bst_23.2.1)
          let __do_lift_2 ← readByte __bst_23.1 __do_lift_1
          let __do_lift ← writeByte __bst_23.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_23.2.1 + 1, __bst_23.2.2))) idx (SepHeap.union h1 h2, kk, ss) =
          .ok ((LoopStep.ret (SepHeap.union r h2) : LoopStep _ SepHeap))) := by
  intro h1 h2 kk ss step hd hbodyEq
  cases hpD : ptr_at dp (outI + kk) with
  | ub m => simp [hpD] at hbodyEq
  | ok qd =>
    cases hpS : ptr_at dp (ss + kk) with
    | ub m => simp [hpD, hpS] at hbodyEq
    | ok qs =>
      cases hr : readByte h1 qs with
      | ub m => simp [hpD, hpS, hr] at hbodyEq
      | ok v =>
        cases hw : writeByte h1 qd v with
        | ub m => simp [hpD, hpS, hr, hw] at hbodyEq
        | ok hnext =>
          have hstep : step = .cont (hnext, kk + 1, ss) := by
            have hh := hbodyEq
            simp only [hpD, hpS, hr, hw, LeadinTheory.result_bind_ok] at hh
            exact (Result.ok.inj hh).symm
          have hrU := readByte_frame hd hr
          obtain ⟨hdNext, hwU⟩ := writeByte_frame hd hw
          refine ⟨?_, ?_, ?_⟩
          · intro h' a' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq
            refine ⟨hdNext, ?_⟩
            simp only [hpD, hpS, hrU, hwU, LeadinTheory.result_bind_ok]
          · intro h' a' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq
          · intro r hstepEq
            rw [hstep] at hstepEq
            cases hstepEq

private theorem bodySeed_frame_simp (dp : Ptr) (offI idx : I64) :
    ∀ {h1 h2 : SepHeap} {seed : Vector U8 8} {ss : I64}
      {step : LoopStep (SepHeap × Vector U8 8 × I64) SepHeap},
      SepHeap.disjoint h1 h2 →
      (fun (k : I64) (__bst_30 : (SepHeap × Vector U8 8 × I64)) => do
        let __do_lift ← i64Rem k offI
        let __do_lift ← ptr_at dp (__bst_30.2.2 + __do_lift)
        let __do_lift ← readByte __bst_30.1 __do_lift
        let __do_lift ← fixedSetI64 __bst_30.2.1 k __do_lift
        Result.ok (LoopStep.cont (__bst_30.1, __do_lift, __bst_30.2.2))) idx (h1, seed, ss) = .ok step →
      (∀ h' a', step = .cont (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (k : I64) (__bst_30 : (SepHeap × Vector U8 8 × I64)) => do
          let __do_lift ← i64Rem k offI
          let __do_lift ← ptr_at dp (__bst_30.2.2 + __do_lift)
          let __do_lift ← readByte __bst_30.1 __do_lift
          let __do_lift ← fixedSetI64 __bst_30.2.1 k __do_lift
          Result.ok (LoopStep.cont (__bst_30.1, __do_lift, __bst_30.2.2))) idx (SepHeap.union h1 h2, seed, ss) =
          .ok ((LoopStep.cont (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ h' a', step = .brk (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (k : I64) (__bst_30 : (SepHeap × Vector U8 8 × I64)) => do
          let __do_lift ← i64Rem k offI
          let __do_lift ← ptr_at dp (__bst_30.2.2 + __do_lift)
          let __do_lift ← readByte __bst_30.1 __do_lift
          let __do_lift ← fixedSetI64 __bst_30.2.1 k __do_lift
          Result.ok (LoopStep.cont (__bst_30.1, __do_lift, __bst_30.2.2))) idx (SepHeap.union h1 h2, seed, ss) =
          .ok ((LoopStep.brk (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        (fun (k : I64) (__bst_30 : (SepHeap × Vector U8 8 × I64)) => do
          let __do_lift ← i64Rem k offI
          let __do_lift ← ptr_at dp (__bst_30.2.2 + __do_lift)
          let __do_lift ← readByte __bst_30.1 __do_lift
          let __do_lift ← fixedSetI64 __bst_30.2.1 k __do_lift
          Result.ok (LoopStep.cont (__bst_30.1, __do_lift, __bst_30.2.2))) idx (SepHeap.union h1 h2, seed, ss) =
          .ok ((LoopStep.ret (SepHeap.union r h2) : LoopStep _ SepHeap))) := by
  intro h1 h2 seed ss step hd hbodyEq
  cases hr0 : i64Rem idx offI with
  | ub m => simp [hr0] at hbodyEq
  | ok r =>
    cases hp : ptr_at dp (ss + r) with
    | ub m => simp [hr0, hp] at hbodyEq
    | ok q =>
      cases hread : readByte h1 q with
      | ub m => simp [hr0, hp, hread] at hbodyEq
      | ok v =>
        cases hset : fixedSetI64 seed idx v with
        | ub m => simp [hr0, hp, hread, hset] at hbodyEq
        | ok seedNext =>
          have hstep : step = .cont (h1, seedNext, ss) := by
            have hh := hbodyEq
            simp only [hr0, hp, hread, hset, LeadinTheory.result_bind_ok] at hh
            exact (Result.ok.inj hh).symm
          have hreadU := readByte_frame hd hread
          refine ⟨?_, ?_, ?_⟩
          · intro h' a' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq
            refine ⟨hd, ?_⟩
            simp only [hr0, hp, hreadU, hset, LeadinTheory.result_bind_ok]
          · intro h' a' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq
          · intro r' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq

private theorem bodySplatWin_frame_simp (dp : Ptr) (outI idx : I64) :
    ∀ {h1 h2 : SepHeap} {kk : I64} {seed : Vector U8 8} {ss : I64} {w : U64}
      {step : LoopStep (SepHeap × I64 × Vector U8 8 × I64 × U64) SepHeap},
      SepHeap.disjoint h1 h2 →
      (fun (_step_idx : I64) (__bst_39 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
        let __do_lift ← ptr_at dp (outI + __bst_39.2.1)
        let __do_lift ← store64 __bst_39.1 __do_lift __bst_39.2.2.2.2
        Result.ok (LoopStep.cont (__do_lift, __bst_39.2.1 + 8, __bst_39.2.2.1, __bst_39.2.2.2.1, __bst_39.2.2.2.2))) idx (h1, kk, seed, ss, w) = .ok step →
      (∀ h' a', step = .cont (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_39 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_39.2.1)
          let __do_lift ← store64 __bst_39.1 __do_lift __bst_39.2.2.2.2
          Result.ok (LoopStep.cont (__do_lift, __bst_39.2.1 + 8, __bst_39.2.2.1, __bst_39.2.2.2.1, __bst_39.2.2.2.2))) idx (SepHeap.union h1 h2, kk, seed, ss, w) =
          .ok ((LoopStep.cont (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ h' a', step = .brk (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_39 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_39.2.1)
          let __do_lift ← store64 __bst_39.1 __do_lift __bst_39.2.2.2.2
          Result.ok (LoopStep.cont (__do_lift, __bst_39.2.1 + 8, __bst_39.2.2.1, __bst_39.2.2.2.1, __bst_39.2.2.2.2))) idx (SepHeap.union h1 h2, kk, seed, ss, w) =
          .ok ((LoopStep.brk (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        (fun (_step_idx : I64) (__bst_39 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_39.2.1)
          let __do_lift ← store64 __bst_39.1 __do_lift __bst_39.2.2.2.2
          Result.ok (LoopStep.cont (__do_lift, __bst_39.2.1 + 8, __bst_39.2.2.1, __bst_39.2.2.2.1, __bst_39.2.2.2.2))) idx (SepHeap.union h1 h2, kk, seed, ss, w) =
          .ok ((LoopStep.ret (SepHeap.union r h2) : LoopStep _ SepHeap))) := by
  intro h1 h2 kk seed ss w step hd hbodyEq
  cases hpD : ptr_at dp (outI + kk) with
  | ub m => simp [hpD] at hbodyEq
  | ok qd =>
    cases hs : store64 h1 qd w with
    | ub m => simp [hpD, hs] at hbodyEq
    | ok hnext =>
      have hstep : step = .cont (hnext, kk + 8, seed, ss, w) := by
        have hh := hbodyEq
        simp only [hpD, hs, LeadinTheory.result_bind_ok] at hh
        exact (Result.ok.inj hh).symm
      obtain ⟨hdNext, hsU⟩ := store64_frame hd hs
      refine ⟨?_, ?_, ?_⟩
      · intro h' a' hstepEq
        rw [hstep] at hstepEq
        cases hstepEq
        refine ⟨hdNext, ?_⟩
        simp only [hpD, hsU, LeadinTheory.result_bind_ok]
      · intro h' a' hstepEq
        rw [hstep] at hstepEq
        cases hstepEq
      · intro r hstepEq
        rw [hstep] at hstepEq
        cases hstepEq

private theorem bodySplatLt_frame_simp (dp : Ptr) (outI idx : I64) :
    ∀ {h1 h2 : SepHeap} {kk : I64} {seed : Vector U8 8} {ss : I64} {w : U64}
      {step : LoopStep (SepHeap × I64 × Vector U8 8 × I64 × U64) SepHeap},
      SepHeap.disjoint h1 h2 →
      (fun (_step_idx : I64) (__bst_46 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
        let __do_lift ← ptr_at dp (outI + __bst_46.2.1)
        let __do_lift_8 ← i64Rem __bst_46.2.1 8
        let __do_lift_9 ← fixedGetI64 __bst_46.2.2.1 __do_lift_8
        let __do_lift ← writeByte __bst_46.1 __do_lift __do_lift_9
        Result.ok (LoopStep.cont (__do_lift, __bst_46.2.1 + 1, __bst_46.2.2.1, __bst_46.2.2.2.1, __bst_46.2.2.2.2))) idx (h1, kk, seed, ss, w) = .ok step →
      (∀ h' a', step = .cont (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_46 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_46.2.1)
          let __do_lift_8 ← i64Rem __bst_46.2.1 8
          let __do_lift_9 ← fixedGetI64 __bst_46.2.2.1 __do_lift_8
          let __do_lift ← writeByte __bst_46.1 __do_lift __do_lift_9
          Result.ok (LoopStep.cont (__do_lift, __bst_46.2.1 + 1, __bst_46.2.2.1, __bst_46.2.2.2.1, __bst_46.2.2.2.2))) idx (SepHeap.union h1 h2, kk, seed, ss, w) =
          .ok ((LoopStep.cont (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ h' a', step = .brk (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (_step_idx : I64) (__bst_46 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_46.2.1)
          let __do_lift_8 ← i64Rem __bst_46.2.1 8
          let __do_lift_9 ← fixedGetI64 __bst_46.2.2.1 __do_lift_8
          let __do_lift ← writeByte __bst_46.1 __do_lift __do_lift_9
          Result.ok (LoopStep.cont (__do_lift, __bst_46.2.1 + 1, __bst_46.2.2.1, __bst_46.2.2.2.1, __bst_46.2.2.2.2))) idx (SepHeap.union h1 h2, kk, seed, ss, w) =
          .ok ((LoopStep.brk (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        (fun (_step_idx : I64) (__bst_46 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
          let __do_lift ← ptr_at dp (outI + __bst_46.2.1)
          let __do_lift_8 ← i64Rem __bst_46.2.1 8
          let __do_lift_9 ← fixedGetI64 __bst_46.2.2.1 __do_lift_8
          let __do_lift ← writeByte __bst_46.1 __do_lift __do_lift_9
          Result.ok (LoopStep.cont (__do_lift, __bst_46.2.1 + 1, __bst_46.2.2.1, __bst_46.2.2.2.1, __bst_46.2.2.2.2))) idx (SepHeap.union h1 h2, kk, seed, ss, w) =
          .ok ((LoopStep.ret (SepHeap.union r h2) : LoopStep _ SepHeap))) := by
  intro h1 h2 kk seed ss w step hd hbodyEq
  cases hpD : ptr_at dp (outI + kk) with
  | ub m => simp [hpD] at hbodyEq
  | ok qd =>
    cases hr0 : i64Rem kk 8 with
    | ub m => simp [hpD, hr0] at hbodyEq
    | ok r =>
      cases hf : fixedGetI64 seed r with
      | ub m => simp [hpD, hr0, hf] at hbodyEq
      | ok v =>
        cases hw : writeByte h1 qd v with
        | ub m => simp [hpD, hr0, hf, hw] at hbodyEq
        | ok hnext =>
          have hstep : step = .cont (hnext, kk + 1, seed, ss, w) := by
            have hh := hbodyEq
            simp only [hpD, hr0, hf, hw, LeadinTheory.result_bind_ok] at hh
            exact (Result.ok.inj hh).symm
          obtain ⟨hdNext, hwU⟩ := writeByte_frame hd hw
          refine ⟨?_, ?_, ?_⟩
          · intro h' a' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq
            refine ⟨hdNext, ?_⟩
            simp only [hpD, hr0, hf, hwU, LeadinTheory.result_bind_ok]
          · intro h' a' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq
          · intro r' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq

private theorem bodyRangeByte_frame_simp (dp : Ptr) (outI idx : I64) :
    ∀ {h1 h2 : SepHeap} {ss : I64} {step : LoopStep (SepHeap × I64) SepHeap},
      SepHeap.disjoint h1 h2 →
      (fun (k : I64) (__bst_53 : (SepHeap × I64)) => do
        let __do_lift ← ptr_at dp (outI + k)
        let __do_lift_1 ← ptr_at dp (__bst_53.2 + k)
        let __do_lift_2 ← readByte __bst_53.1 __do_lift_1
        let __do_lift ← writeByte __bst_53.1 __do_lift __do_lift_2
        Result.ok (LoopStep.cont (__do_lift, __bst_53.2))) idx (h1, ss) = .ok step →
      (∀ h' a', step = .cont (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (k : I64) (__bst_53 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (outI + k)
          let __do_lift_1 ← ptr_at dp (__bst_53.2 + k)
          let __do_lift_2 ← readByte __bst_53.1 __do_lift_1
          let __do_lift ← writeByte __bst_53.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_53.2))) idx (SepHeap.union h1 h2, ss) =
          .ok ((LoopStep.cont (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ h' a', step = .brk (h', a') → SepHeap.disjoint h' h2 ∧
        (fun (k : I64) (__bst_53 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (outI + k)
          let __do_lift_1 ← ptr_at dp (__bst_53.2 + k)
          let __do_lift_2 ← readByte __bst_53.1 __do_lift_1
          let __do_lift ← writeByte __bst_53.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_53.2))) idx (SepHeap.union h1 h2, ss) =
          .ok ((LoopStep.brk (SepHeap.union h' h2, a') : LoopStep _ SepHeap))) ∧
      (∀ r, step = .ret r → SepHeap.disjoint r h2 ∧
        (fun (k : I64) (__bst_53 : (SepHeap × I64)) => do
          let __do_lift ← ptr_at dp (outI + k)
          let __do_lift_1 ← ptr_at dp (__bst_53.2 + k)
          let __do_lift_2 ← readByte __bst_53.1 __do_lift_1
          let __do_lift ← writeByte __bst_53.1 __do_lift __do_lift_2
          Result.ok (LoopStep.cont (__do_lift, __bst_53.2))) idx (SepHeap.union h1 h2, ss) =
          .ok ((LoopStep.ret (SepHeap.union r h2) : LoopStep _ SepHeap))) := by
  intro h1 h2 ss step hd hbodyEq
  cases hpD : ptr_at dp (outI + idx) with
  | ub m => simp [hpD] at hbodyEq
  | ok qd =>
    cases hpS : ptr_at dp (ss + idx) with
    | ub m => simp [hpD, hpS] at hbodyEq
    | ok qs =>
      cases hr : readByte h1 qs with
      | ub m => simp [hpD, hpS, hr] at hbodyEq
      | ok v =>
        cases hw : writeByte h1 qd v with
        | ub m => simp [hpD, hpS, hr, hw] at hbodyEq
        | ok hnext =>
          have hstep : step = .cont (hnext, ss) := by
            have hh := hbodyEq
            simp only [hpD, hpS, hr, hw, LeadinTheory.result_bind_ok] at hh
            exact (Result.ok.inj hh).symm
          have hrU := readByte_frame hd hr
          obtain ⟨hdNext, hwU⟩ := writeByte_frame hd hw
          refine ⟨?_, ?_, ?_⟩
          · intro h' a' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq
            refine ⟨hdNext, ?_⟩
            simp only [hpD, hpS, hrU, hwU, LeadinTheory.result_bind_ok]
          · intro h' a' hstepEq
            rw [hstep] at hstepEq
            cases hstepEq
          · intro r hstepEq
            rw [hstep] at hstepEq
            cases hstepEq

theorem copy_run_sep_frame : ∀ (h1 h2 h1' : SepHeap) (dp : Ptr) (out off n limit : I64),
    SepHeap.disjoint h1 h2 →
    copy_run h1 dp out off n limit = .ok h1' →
    SepHeap.disjoint h1' h2 ∧
      copy_run (SepHeap.union h1 h2) dp out off n limit = .ok (SepHeap.union h1' h2) := by
  intro h1 h2 h1' dp outI offI nI limitI hd hcopy
  unfold copy_run at hcopy
  by_cases hc1 : (decide (offI ≥ (8 : I64)) && decide ((outI + 8) ≤ limitI)) = true
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hcopy
    by_cases hn8 : nI ≤ (8 : I64)
    · simp only [hn8, ↓reduceIte] at hcopy
      cases hpD : ptr_at dp outI with
      | ub m => simp [hpD] at hcopy
      | ok qd =>
        cases hpS : ptr_at dp (outI - offI) with
        | ub m => simp [hpD, hpS] at hcopy
        | ok qs =>
          cases hl : load64 h1 qs with
          | ub m => simp [hpD, hpS, hl] at hcopy
          | ok v =>
            cases hs : store64 h1 qd v with
            | ub m => simp [hpD, hpS, hl, hs] at hcopy
            | ok hfin =>
              simp only [hpD, hpS, hl, hs, LeadinTheory.result_bind_ok,
                LeadinTheory.result_pure_eq] at hcopy
              have hfinEq : hfin = h1' := Result.ok.inj hcopy
              subst hfinEq
              obtain ⟨hd', hsU⟩ := store64_frame hd hs
              refine ⟨hd', ?_⟩
              unfold copy_run
              simp only [hc1, Bool.false_eq_true, ↓reduceIte]
              simp only [hn8, ↓reduceIte]
              simp only [hpD, hpS, load64_frame hd hl, hsU, LeadinTheory.result_bind_ok,
                LeadinTheory.result_pure_eq]
    · simp only [hn8, ↓reduceIte] at hcopy
      by_cases hc16sub : (decide (offI ≥ (16 : I64)) && decide ((outI + 16) ≤ limitI) &&
          decide (nI ≤ (16 : I64))) = true
      · simp only [hc16sub, ↓reduceIte] at hcopy
        cases hm : move16 h1 dp dp outI (outI - offI) with
        | ub m => simp [hm] at hcopy
        | ok hfin =>
          simp only [hm, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
          have hfinEq : hfin = h1' := Result.ok.inj hcopy
          subst hfinEq
          obtain ⟨hd', hmU⟩ := move16_frame hd hm
          refine ⟨hd', ?_⟩
          unfold copy_run
          simp only [hc1, Bool.false_eq_true, ↓reduceIte]
          simp only [hn8, ↓reduceIte]
          simp only [hc16sub, ↓reduceIte]
          simp only [hmU, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      · simp only [hc16sub, ↓reduceIte] at hcopy
        by_cases hoff16 : offI ≥ (16 : I64)
        · simp only [hoff16, ↓reduceIte] at hcopy
          cases hwin : @stepLoopWindow (SepHeap × I64 × I64) SepHeap (0 : I64) nI (16 : I64) (16 : I64)
              (h1, (0 : I64), outI - offI)
              (fun (_step_idx : I64) (__bst_9 : (SepHeap × I64 × I64)) => do
                let __do_lift ← move16 __bst_9.1 dp dp (outI + __bst_9.2.1) (__bst_9.2.2 + __bst_9.2.1)
                Result.ok (LoopStep.cont (__do_lift, __bst_9.2.1 + 16, __bst_9.2.2))) with
          | ub m => simp [hwin] at hcopy
          | ok outW =>
            have hframeW := stepLoopWindow_frame_pair_gen
              (body := (fun (_step_idx : I64) (__bst_9 : (SepHeap × I64 × I64)) => do
                let __do_lift ← move16 __bst_9.1 dp dp (outI + __bst_9.2.1) (__bst_9.2.2 + __bst_9.2.1)
                Result.ok (LoopStep.cont (__do_lift, __bst_9.2.1 + 16, __bst_9.2.2))))
              (fun idx _h1 _h2 _a _step hd' hb => bodyWin16_frame_simp dp outI idx hd' hb) hd hwin
            cases outW with
            | ret r =>
              simp only [hwin, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
              have hrEq : r = h1' := Result.ok.inj hcopy
              subst hrEq
              obtain ⟨hd', hwinU⟩ := hframeW.2 r rfl
              refine ⟨hd', ?_⟩
              unfold copy_run
              simp only [hc1, Bool.false_eq_true, ↓reduceIte]
              simp only [hn8, ↓reduceIte]
              simp only [hc16sub, ↓reduceIte]
              simp only [hoff16, ↓reduceIte]
              simp only [Bool.false_eq_true, ↓reduceIte, hwinU, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            | done stW =>
              rcases stW with ⟨hmid, kmid, srcmid⟩
              simp only [hwin, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
              obtain ⟨hdMid, hwinU⟩ := hframeW.1 hmid (kmid, srcmid) rfl
              cases hlt : @stepLoopLt (SepHeap × I64 × I64) SepHeap kmid nI (1 : I64) (hmid, kmid, srcmid)
                  (fun (_step_idx : I64) (__bst_23 : (SepHeap × I64 × I64)) => do
                    let __do_lift ← ptr_at dp (outI + __bst_23.2.1)
                    let __do_lift_1 ← ptr_at dp (__bst_23.2.2 + __bst_23.2.1)
                    let __do_lift_2 ← readByte __bst_23.1 __do_lift_1
                    let __do_lift ← writeByte __bst_23.1 __do_lift __do_lift_2
                    Result.ok (LoopStep.cont (__do_lift, __bst_23.2.1 + 1, __bst_23.2.2))) with
              | ub m => simp [hlt] at hcopy
              | ok outL =>
                have hframeL := stepLoopLt_frame_pair_gen
                  (body := (fun (_step_idx : I64) (__bst_23 : (SepHeap × I64 × I64)) => do
                    let __do_lift ← ptr_at dp (outI + __bst_23.2.1)
                    let __do_lift_1 ← ptr_at dp (__bst_23.2.2 + __bst_23.2.1)
                    let __do_lift_2 ← readByte __bst_23.1 __do_lift_1
                    let __do_lift ← writeByte __bst_23.1 __do_lift __do_lift_2
                    Result.ok (LoopStep.cont (__do_lift, __bst_23.2.1 + 1, __bst_23.2.2))))
                  (fun idx _h1 _h2 _a _step hd' hb => bodyLt_frame_simp dp outI idx hd' hb) hdMid hlt
                cases outL with
                | ret r =>
                  simp only [hlt, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
                  have hrEq : r = h1' := Result.ok.inj hcopy
                  subst hrEq
                  obtain ⟨hdF, hltU⟩ := hframeL.2 r rfl
                  refine ⟨hdF, ?_⟩
                  unfold copy_run
                  simp only [hc1, Bool.false_eq_true, ↓reduceIte]
                  simp only [hn8, ↓reduceIte]
                  simp only [hc16sub, ↓reduceIte]
                  simp only [hoff16, ↓reduceIte]
                  simp only [Bool.false_eq_true, ↓reduceIte, hwinU, hltU, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
                | done stL =>
                  rcases stL with ⟨hf, kf, srcf⟩
                  simp only [hlt, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
                  have hfinEq : hf = h1' := Result.ok.inj hcopy
                  subst hfinEq
                  obtain ⟨hdF, hltU⟩ := hframeL.1 hf (kf, srcf) rfl
                  refine ⟨hdF, ?_⟩
                  unfold copy_run
                  simp only [hc1, Bool.false_eq_true, ↓reduceIte]
                  simp only [hn8, ↓reduceIte]
                  simp only [hc16sub, ↓reduceIte]
                  simp only [hoff16, ↓reduceIte]
                  simp only [Bool.false_eq_true, ↓reduceIte, hwinU, hltU, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
        · simp only [hoff16, ↓reduceIte] at hcopy
          cases hwin : @stepLoopWindow (SepHeap × I64 × I64) SepHeap (0 : I64) nI (8 : I64) (8 : I64)
              (h1, (0 : I64), outI - offI)
              (fun (_step_idx : I64) (__bst_16 : (SepHeap × I64 × I64)) => do
                let __do_lift ← ptr_at dp (outI + __bst_16.2.1)
                let __do_lift_1 ← ptr_at dp (__bst_16.2.2 + __bst_16.2.1)
                let __do_lift_2 ← load64 __bst_16.1 __do_lift_1
                let __do_lift ← store64 __bst_16.1 __do_lift __do_lift_2
                Result.ok (LoopStep.cont (__do_lift, __bst_16.2.1 + 8, __bst_16.2.2))) with
          | ub m => simp [hwin] at hcopy
          | ok outW =>
            have hframeW := stepLoopWindow_frame_pair_gen
              (body := (fun (_step_idx : I64) (__bst_16 : (SepHeap × I64 × I64)) => do
                let __do_lift ← ptr_at dp (outI + __bst_16.2.1)
                let __do_lift_1 ← ptr_at dp (__bst_16.2.2 + __bst_16.2.1)
                let __do_lift_2 ← load64 __bst_16.1 __do_lift_1
                let __do_lift ← store64 __bst_16.1 __do_lift __do_lift_2
                Result.ok (LoopStep.cont (__do_lift, __bst_16.2.1 + 8, __bst_16.2.2))))
              (fun idx _h1 _h2 _a _step hd' hb => bodyWin8_frame_simp dp outI idx hd' hb) hd hwin
            cases outW with
            | ret r =>
              simp only [hwin, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
              have hrEq : r = h1' := Result.ok.inj hcopy
              subst hrEq
              obtain ⟨hd', hwinU⟩ := hframeW.2 r rfl
              refine ⟨hd', ?_⟩
              unfold copy_run
              simp only [hc1, Bool.false_eq_true, ↓reduceIte]
              simp only [hn8, ↓reduceIte]
              simp only [hc16sub, ↓reduceIte]
              simp only [hoff16, ↓reduceIte]
              simp only [Bool.false_eq_true, ↓reduceIte, hwinU, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            | done stW =>
              rcases stW with ⟨hmid, kmid, srcmid⟩
              simp only [hwin, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
              obtain ⟨hdMid, hwinU⟩ := hframeW.1 hmid (kmid, srcmid) rfl
              cases hlt : @stepLoopLt (SepHeap × I64 × I64) SepHeap kmid nI (1 : I64) (hmid, kmid, srcmid)
                  (fun (_step_idx : I64) (__bst_23 : (SepHeap × I64 × I64)) => do
                    let __do_lift ← ptr_at dp (outI + __bst_23.2.1)
                    let __do_lift_1 ← ptr_at dp (__bst_23.2.2 + __bst_23.2.1)
                    let __do_lift_2 ← readByte __bst_23.1 __do_lift_1
                    let __do_lift ← writeByte __bst_23.1 __do_lift __do_lift_2
                    Result.ok (LoopStep.cont (__do_lift, __bst_23.2.1 + 1, __bst_23.2.2))) with
              | ub m => simp [hlt] at hcopy
              | ok outL =>
                have hframeL := stepLoopLt_frame_pair_gen
                  (body := (fun (_step_idx : I64) (__bst_23 : (SepHeap × I64 × I64)) => do
                    let __do_lift ← ptr_at dp (outI + __bst_23.2.1)
                    let __do_lift_1 ← ptr_at dp (__bst_23.2.2 + __bst_23.2.1)
                    let __do_lift_2 ← readByte __bst_23.1 __do_lift_1
                    let __do_lift ← writeByte __bst_23.1 __do_lift __do_lift_2
                    Result.ok (LoopStep.cont (__do_lift, __bst_23.2.1 + 1, __bst_23.2.2))))
                  (fun idx _h1 _h2 _a _step hd' hb => bodyLt_frame_simp dp outI idx hd' hb) hdMid hlt
                cases outL with
                | ret r =>
                  simp only [hlt, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
                  have hrEq : r = h1' := Result.ok.inj hcopy
                  subst hrEq
                  obtain ⟨hdF, hltU⟩ := hframeL.2 r rfl
                  refine ⟨hdF, ?_⟩
                  unfold copy_run
                  simp only [hc1, Bool.false_eq_true, ↓reduceIte]
                  simp only [hn8, ↓reduceIte]
                  simp only [hc16sub, ↓reduceIte]
                  simp only [hoff16, ↓reduceIte]
                  simp only [Bool.false_eq_true, ↓reduceIte, hwinU, hltU, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
                | done stL =>
                  rcases stL with ⟨hf, kf, srcf⟩
                  simp only [hlt, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
                  have hfinEq : hf = h1' := Result.ok.inj hcopy
                  subst hfinEq
                  obtain ⟨hdF, hltU⟩ := hframeL.1 hf (kf, srcf) rfl
                  refine ⟨hdF, ?_⟩
                  unfold copy_run
                  simp only [hc1, Bool.false_eq_true, ↓reduceIte]
                  simp only [hn8, ↓reduceIte]
                  simp only [hc16sub, ↓reduceIte]
                  simp only [hoff16, ↓reduceIte]
                  simp only [Bool.false_eq_true, ↓reduceIte, hwinU, hltU, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hcopy
    by_cases hc2 : (((offI == (1 : I64)) || (offI == (2 : I64)) || (offI == (4 : I64))) &&
        decide (nI ≥ (8 : I64))) = true
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hcopy
      cases hseed : @rangeLoop (SepHeap × Vector U8 8 × I64) SepHeap (0 : I64) (8 : I64)
          (h1, Vector.replicate 8 (0 : U8), outI - offI)
          (fun (k : I64) (__bst_30 : (SepHeap × Vector U8 8 × I64)) => do
            let __do_lift ← i64Rem k offI
            let __do_lift ← ptr_at dp (__bst_30.2.2 + __do_lift)
            let __do_lift ← readByte __bst_30.1 __do_lift
            let __do_lift ← fixedSetI64 __bst_30.2.1 k __do_lift
            Result.ok (LoopStep.cont (__bst_30.1, __do_lift, __bst_30.2.2))) with
      | ub m => simp [hseed] at hcopy
      | ok outS =>
        have hframeS := rangeLoop_frame_pair_gen
          (body := (fun (k : I64) (__bst_30 : (SepHeap × Vector U8 8 × I64)) => do
            let __do_lift ← i64Rem k offI
            let __do_lift ← ptr_at dp (__bst_30.2.2 + __do_lift)
            let __do_lift ← readByte __bst_30.1 __do_lift
            let __do_lift ← fixedSetI64 __bst_30.2.1 k __do_lift
            Result.ok (LoopStep.cont (__bst_30.1, __do_lift, __bst_30.2.2))))
          (fun idx _h1 _h2 _a _step hd' hb => bodySeed_frame_simp dp offI idx hd' hb) hd hseed
        cases outS with
        | ret r =>
          simp only [hseed, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
          have hrEq : r = h1' := Result.ok.inj hcopy
          subst hrEq
          obtain ⟨hd', hseedU⟩ := hframeS.2 r rfl
          refine ⟨hd', ?_⟩
          unfold copy_run
          simp only [hc1, Bool.false_eq_true, ↓reduceIte]
          simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          simp only [hseedU, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
        | done stS =>
          rcases stS with ⟨hmid, seed', srcmid⟩
          simp only [hseed, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
          obtain ⟨hdMid, hseedU⟩ := hframeS.1 hmid (seed', srcmid) rfl
          cases hf0 : fixedGetI64 seed' (0 : I64) with
          | ub m => simp [hf0, result_bind_ub] at hcopy
          | ok v0 =>
          cases hf1 : fixedGetI64 seed' (1 : I64) with
          | ub m => simp [hf0, hf1, result_bind_ub] at hcopy
          | ok v1 =>
          cases hf2 : fixedGetI64 seed' (2 : I64) with
          | ub m => simp [hf0, hf1, hf2, result_bind_ub] at hcopy
          | ok v2 =>
          cases hf3 : fixedGetI64 seed' (3 : I64) with
          | ub m => simp [hf0, hf1, hf2, hf3, result_bind_ub] at hcopy
          | ok v3 =>
          cases hf4 : fixedGetI64 seed' (4 : I64) with
          | ub m => simp [hf0, hf1, hf2, hf3, hf4, result_bind_ub] at hcopy
          | ok v4 =>
          cases hf5 : fixedGetI64 seed' (5 : I64) with
          | ub m => simp [hf0, hf1, hf2, hf3, hf4, hf5, result_bind_ub] at hcopy
          | ok v5 =>
          cases hf6 : fixedGetI64 seed' (6 : I64) with
          | ub m => simp [hf0, hf1, hf2, hf3, hf4, hf5, hf6, result_bind_ub] at hcopy
          | ok v6 =>
          cases hf7 : fixedGetI64 seed' (7 : I64) with
          | ub m => simp [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, result_bind_ub] at hcopy
          | ok v7 =>
          simp only [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7,
            LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
          cases hwin : @stepLoopWindow (SepHeap × I64 × Vector U8 8 × I64 × U64) SepHeap (0 : I64) nI (8 : I64) (8 : I64)
              (hmid, (0 : I64), seed', srcmid, packU64LE v0 v1 v2 v3 v4 v5 v6 v7)
              (fun (_step_idx : I64) (__bst_39 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
                let __do_lift ← ptr_at dp (outI + __bst_39.2.1)
                let __do_lift ← store64 __bst_39.1 __do_lift __bst_39.2.2.2.2
                Result.ok (LoopStep.cont (__do_lift, __bst_39.2.1 + 8, __bst_39.2.2.1, __bst_39.2.2.2.1, __bst_39.2.2.2.2))) with
          | ub m => simp [hwin] at hcopy
          | ok outW =>
            have hframeW := stepLoopWindow_frame_pair_gen
              (body := (fun (_step_idx : I64) (__bst_39 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
                let __do_lift ← ptr_at dp (outI + __bst_39.2.1)
                let __do_lift ← store64 __bst_39.1 __do_lift __bst_39.2.2.2.2
                Result.ok (LoopStep.cont (__do_lift, __bst_39.2.1 + 8, __bst_39.2.2.1, __bst_39.2.2.2.1, __bst_39.2.2.2.2))))
              (fun idx _h1 _h2 _a _step hd' hb => bodySplatWin_frame_simp dp outI idx hd' hb) hdMid hwin
            cases outW with
            | ret r =>
              simp only [hwin, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
              have hrEq : r = h1' := Result.ok.inj hcopy
              subst hrEq
              obtain ⟨hd', hwinU⟩ := hframeW.2 r rfl
              refine ⟨hd', ?_⟩
              unfold copy_run
              simp only [hc1, Bool.false_eq_true, ↓reduceIte]
              simp only [hc2, Bool.false_eq_true, ↓reduceIte]
              simp only [hseedU, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hwinU,
                LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
            | done stW =>
              rcases stW with ⟨ha, ka, seed2, src2, w2⟩
              simp only [hwin, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
              obtain ⟨hdA, hwinU⟩ := hframeW.1 ha (ka, seed2, src2, w2) rfl
              cases hlt : @stepLoopLt (SepHeap × I64 × Vector U8 8 × I64 × U64) SepHeap ka nI (1 : I64)
                  (ha, ka, seed2, src2, w2)
                  (fun (_step_idx : I64) (__bst_46 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
                    let __do_lift ← ptr_at dp (outI + __bst_46.2.1)
                    let __do_lift_8 ← i64Rem __bst_46.2.1 8
                    let __do_lift_9 ← fixedGetI64 __bst_46.2.2.1 __do_lift_8
                    let __do_lift ← writeByte __bst_46.1 __do_lift __do_lift_9
                    Result.ok (LoopStep.cont (__do_lift, __bst_46.2.1 + 1, __bst_46.2.2.1, __bst_46.2.2.2.1, __bst_46.2.2.2.2))) with
              | ub m => simp [hlt] at hcopy
              | ok outL =>
                have hframeL := stepLoopLt_frame_pair_gen
                  (body := (fun (_step_idx : I64) (__bst_46 : (SepHeap × I64 × Vector U8 8 × I64 × U64)) => do
                    let __do_lift ← ptr_at dp (outI + __bst_46.2.1)
                    let __do_lift_8 ← i64Rem __bst_46.2.1 8
                    let __do_lift_9 ← fixedGetI64 __bst_46.2.2.1 __do_lift_8
                    let __do_lift ← writeByte __bst_46.1 __do_lift __do_lift_9
                    Result.ok (LoopStep.cont (__do_lift, __bst_46.2.1 + 1, __bst_46.2.2.1, __bst_46.2.2.2.1, __bst_46.2.2.2.2))))
                  (fun idx _h1 _h2 _a _step hd' hb => bodySplatLt_frame_simp dp outI idx hd' hb) hdA hlt
                cases outL with
                | ret r =>
                  simp only [hlt, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
                  have hrEq : r = h1' := Result.ok.inj hcopy
                  subst hrEq
                  obtain ⟨hdF, hltU⟩ := hframeL.2 r rfl
                  refine ⟨hdF, ?_⟩
                  unfold copy_run
                  simp only [hc1, Bool.false_eq_true, ↓reduceIte]
                  simp only [hc2, Bool.false_eq_true, ↓reduceIte]
                  simp only [hseedU, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hwinU, hltU,
                    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
                | done stL =>
                  rcases stL with ⟨hf, kf2, seed3, src3, w3⟩
                  simp only [hlt, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
                  have hfinEq : hf = h1' := Result.ok.inj hcopy
                  subst hfinEq
                  obtain ⟨hdF, hltU⟩ := hframeL.1 hf (kf2, seed3, src3, w3) rfl
                  refine ⟨hdF, ?_⟩
                  unfold copy_run
                  simp only [hc1, Bool.false_eq_true, ↓reduceIte]
                  simp only [hc2, Bool.false_eq_true, ↓reduceIte]
                  simp only [hseedU, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hwinU, hltU,
                    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hcopy
      cases hrange : @rangeLoop (SepHeap × I64) SepHeap (0 : I64) nI (h1, outI - offI)
          (fun (k : I64) (__bst_53 : (SepHeap × I64)) => do
            let __do_lift ← ptr_at dp (outI + k)
            let __do_lift_1 ← ptr_at dp (__bst_53.2 + k)
            let __do_lift_2 ← readByte __bst_53.1 __do_lift_1
            let __do_lift ← writeByte __bst_53.1 __do_lift __do_lift_2
            Result.ok (LoopStep.cont (__do_lift, __bst_53.2))) with
      | ub m => simp [hrange] at hcopy
      | ok outR =>
        have hframeR := rangeLoop_frame_pair_gen
          (body := (fun (k : I64) (__bst_53 : (SepHeap × I64)) => do
            let __do_lift ← ptr_at dp (outI + k)
            let __do_lift_1 ← ptr_at dp (__bst_53.2 + k)
            let __do_lift_2 ← readByte __bst_53.1 __do_lift_1
            let __do_lift ← writeByte __bst_53.1 __do_lift __do_lift_2
            Result.ok (LoopStep.cont (__do_lift, __bst_53.2))))
          (fun idx _h1 _h2 _a _step hd' hb => bodyRangeByte_frame_simp dp outI idx hd' hb) hd hrange
        cases outR with
        | ret r =>
          simp only [hrange, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
          have hrEq : r = h1' := Result.ok.inj hcopy
          subst hrEq
          obtain ⟨hd', hrangeU⟩ := hframeR.2 r rfl
          refine ⟨hd', ?_⟩
          unfold copy_run
          simp only [hc1, Bool.false_eq_true, ↓reduceIte]
          simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          simp only [hrangeU, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
        | done stR =>
          rcases stR with ⟨hf, srcf⟩
          simp only [hrange, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq] at hcopy
          have hfinEq : hf = h1' := Result.ok.inj hcopy
          subst hfinEq
          obtain ⟨hdF, hrangeU⟩ := hframeR.1 hf srcf rfl
          refine ⟨hdF, ?_⟩
          unfold copy_run
          simp only [hc1, Bool.false_eq_true, ↓reduceIte]
          simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          simp only [hrangeU, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]

end TinyQueryVerified.Stage8.CopyRunProof
