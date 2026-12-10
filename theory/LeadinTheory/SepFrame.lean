import LeadinTrusted.SepHeap
import LeadinTheory.Simp

/-!
# LeadinTheory.SepFrame

Composable frame-preserving combinators for separation-logic heap programs,
simplification lemmas for singleton heaps, pointer arithmetic, and block-size
preservation, plus the direct theorem that storing a loaded 64-bit word copies
exactly its eight bytes and leaves every other byte untouched.
-/

namespace LeadinTheory

open LeadinTrusted

theorem framePreserving_pure {α : Type u} (a : α) :
    FramePreserving (fun h => Result.ok (a, h)) := by
  intro h1 h2 a' h1' hd hf
  simp only [Result.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  exact ⟨hd, rfl⟩

theorem framePreserving_bind {α β : Type u}
    {f : SepHeap → Result (α × SepHeap)} {g : α → SepHeap → Result (β × SepHeap)}
    (hf : FramePreserving f) (hg : ∀ a : α, FramePreserving (g a)) :
    FramePreserving (fun h => do let p ← f h; g p.1 p.2) := by
  intro h1 h2 b h1'' hd hbind
  have hbind' : (do let p ← f h1; g p.1 p.2) = Result.ok (b, h1'') := hbind
  cases hfa : f h1 with
  | ub m =>
    rw [hfa] at hbind'
    cases hbind'
  | ok p =>
    obtain ⟨a, ha⟩ := p
    rw [hfa] at hbind'
    simp only [result_bind_ok] at hbind'
    obtain ⟨hd1, hf1⟩ := hf h1 h2 a ha hd hfa
    obtain ⟨hd2, hg2⟩ := (hg a) ha h2 b h1'' hd1 hbind'
    refine ⟨hd2, ?_⟩
    show (do let p ← f (SepHeap.union h1 h2); g p.1 p.2)
      = Result.ok (b, SepHeap.union h1'' h2)
    rw [hf1]
    simp only [result_bind_ok]
    exact hg2

theorem framePreserving_writeByte (p : Ptr) (v : UInt8) :
    FramePreserving (fun h => do let h' ← writeByte h p v; pure ((), h')) := by
  intro h1 h2 a h1' hd hf
  have hf' : (do let h' ← writeByte h1 p v; pure ((), h')) = Result.ok (a, h1') := hf
  cases hw : writeByte h1 p v with
  | ub m =>
    rw [hw] at hf'
    cases hf'
  | ok h1w =>
    rw [hw] at hf'
    simp only [result_bind_ok, result_pure_eq] at hf'
    cases Result.ok.inj hf'
    obtain ⟨hd', hw'⟩ := writeByte_frame hd hw
    refine ⟨hd', ?_⟩
    show (do let h' ← writeByte (SepHeap.union h1 h2) p v; pure ((), h'))
      = Result.ok ((), SepHeap.union h1' h2)
    rw [hw']
    simp only [result_bind_ok, result_pure_eq]

theorem framePreserving_writeU64LE (p : Ptr) (v : UInt64) :
    FramePreserving (fun h => do let h' ← writeU64LE h p v; pure ((), h')) := by
  intro h1 h2 a h1' hd hf
  have hf' : (do let h' ← writeU64LE h1 p v; pure ((), h')) = Result.ok (a, h1') := hf
  cases hw : writeU64LE h1 p v with
  | ub m =>
    rw [hw] at hf'
    cases hf'
  | ok h1w =>
    rw [hw] at hf'
    simp only [result_bind_ok, result_pure_eq] at hf'
    cases Result.ok.inj hf'
    obtain ⟨hd', hw'⟩ := writeU64LE_frame hd hw
    refine ⟨hd', ?_⟩
    show (do let h' ← writeU64LE (SepHeap.union h1 h2) p v; pure ((), h'))
      = Result.ok ((), SepHeap.union h1' h2)
    rw [hw']
    simp only [result_bind_ok, result_pure_eq]

theorem framePreserving_readByte (p : Ptr) :
    FramePreserving (fun h => do let v ← readByte h p; pure (v, h)) := by
  intro h1 h2 a h1' hd hf
  have hf' : (do let v ← readByte h1 p; pure (v, h1)) = Result.ok (a, h1') := hf
  cases hr : readByte h1 p with
  | ub m =>
    rw [hr] at hf'
    cases hf'
  | ok v =>
    rw [hr] at hf'
    simp only [result_bind_ok, result_pure_eq] at hf'
    cases Result.ok.inj hf'
    refine ⟨hd, ?_⟩
    show (do let v' ← readByte (SepHeap.union h1 h2) p; pure (v', SepHeap.union h1 h2))
      = Result.ok (a, SepHeap.union h1 h2)
    rw [readByte_frame hd hr]
    simp only [result_bind_ok, result_pure_eq]

theorem framePreserving_readU64LE (p : Ptr) :
    FramePreserving (fun h => do let v ← readU64LE h p; pure (v, h)) := by
  intro h1 h2 a h1' hd hf
  have hf' : (do let v ← readU64LE h1 p; pure (v, h1)) = Result.ok (a, h1') := hf
  cases hr : readU64LE h1 p with
  | ub m =>
    rw [hr] at hf'
    cases hf'
  | ok v =>
    rw [hr] at hf'
    simp only [result_bind_ok, result_pure_eq] at hf'
    cases Result.ok.inj hf'
    refine ⟨hd, ?_⟩
    show (do let v' ← readU64LE (SepHeap.union h1 h2) p; pure (v', SepHeap.union h1 h2))
      = Result.ok (a, SepHeap.union h1 h2)
    rw [readU64LE_frame hd hr]
    simp only [result_bind_ok, result_pure_eq]

@[simp]
theorem sepHeap_singleton_self (id : AllocId) (b : Block) :
    SepHeap.singleton id b id = some b :=
  SepHeap.singleton_apply_eq id b

@[simp]
theorem sepHeap_singleton_of_ne {id k : AllocId} (hk : k ≠ id) (b : Block) :
    SepHeap.singleton id b k = none :=
  SepHeap.singleton_apply_ne hk b

@[simp]
theorem ptrAdd_zero (p : Ptr) : ptrAdd p 0 = Result.ok p := by
  obtain ⟨hlo, hhi⟩ := int64_toInt_mem p.offset
  rw [ptrAdd_of_in_range (p := p) (delta := 0) (by simp; omega) (by simp; omega)]
  simp [Int64.ofInt_toInt]

theorem ptrAdd_alloc_of_ok {p q : Ptr} {delta : Int64}
    (h : ptrAdd p delta = Result.ok q) : q.alloc = p.alloc := by
  by_cases hlo : i64MinInt ≤ p.offset.toInt + delta.toInt
  · by_cases hhi : p.offset.toInt + delta.toInt ≤ i64MaxInt
    · rw [ptrAdd_of_in_range hlo hhi] at h
      cases h
      rfl
    · rw [ptrAdd_ub_of_gt_max (by omega)] at h
      cases h
  · rw [ptrAdd_ub_of_lt_min (by omega)] at h
    cases h

theorem ptrAdd_offset_toInt_of_ok {p q : Ptr} {delta : Int64}
    (hlo : i64MinInt ≤ p.offset.toInt + delta.toInt)
    (hhi : p.offset.toInt + delta.toInt ≤ i64MaxInt)
    (h : ptrAdd p delta = Result.ok q) :
    q.offset.toInt = p.offset.toInt + delta.toInt := by
  rw [ptrAdd_of_in_range hlo hhi] at h
  cases h
  apply int64_toInt_ofInt_of_range
  · unfold i64MinInt at hlo
    omega
  · unfold i64MaxInt at hhi
    omega

@[simp]
theorem writeByte_set_size {blk : Block} {n : Nat} {v : UInt8} (h : n < blk.size) :
    (blk.set n v h).size = blk.size :=
  Array.size_set h

@[simp]
theorem writeU64Block_size_eq (blk : Block) (off : Nat) (v : UInt64) :
    (writeU64Block blk off v).size = blk.size :=
  writeU64Block_size blk off v

theorem writeByte_block_size_preserved {h h' : SepHeap} {p : Ptr} {v : UInt8}
    {blk blk' : Block} (hw : writeByte h p v = Result.ok h')
    (hl : h p.alloc = some blk) (hl' : h' p.alloc = some blk') :
    blk'.size = blk.size := by
  obtain ⟨blk0, hlt, hl0, _hnn, hh'⟩ := exists_of_writeByte_eq_ok hw
  have hblk : blk = blk0 := Option.some.inj (hl.symm.trans hl0)
  subst hblk
  have halloc' : h' p.alloc = some (blk.set p.offset.toInt.toNat v hlt) := by
    rw [hh']
    simp
  rw [halloc'] at hl'
  rw [← Option.some.inj hl']
  exact Array.size_set hlt

theorem writeU64LE_block_size_preserved {h h' : SepHeap} {p : Ptr} {v : UInt64}
    {blk blk' : Block} (hw : writeU64LE h p v = Result.ok h')
    (hl : h p.alloc = some blk) (hl' : h' p.alloc = some blk') :
    blk'.size = blk.size := by
  obtain ⟨blk0, _hle, hl0, _hnn, hh'⟩ := exists_of_writeU64LE_eq_ok hw
  have hblk : blk = blk0 := Option.some.inj (hl.symm.trans hl0)
  subst hblk
  have halloc' : h' p.alloc = some (writeU64Block blk p.offset.toInt.toNat v) := by
    rw [hh']
    simp
  rw [halloc'] at hl'
  rw [← Option.some.inj hl']
  exact writeU64Block_size blk p.offset.toInt.toNat v

theorem readU64LE_writeU64LE_copies_8_bytes {h h' : SepHeap} {sp dp : Ptr}
    {v : UInt64} {sblk : Block} (hs : h sp.alloc = some sblk)
    (hv : readU64LE h sp = Result.ok v) (hw : writeU64LE h dp v = Result.ok h') :
    (∀ (j : Nat) (q r : Ptr), j < 8 → q.alloc = dp.alloc →
        q.offset.toInt = dp.offset.toInt + (j : Int) →
        r.alloc = sp.alloc → r.offset.toInt = sp.offset.toInt + (j : Int) →
        readByte h' q = Result.ok (unpackU64LEByte v j) ∧ readByte h' q = readByte h r) ∧
    (∀ q : Ptr, q.alloc ≠ dp.alloc
        ∨ (q.alloc = dp.alloc ∧ ∀ j : Nat, j < 8 →
            q.offset.toInt ≠ dp.offset.toInt + (j : Int)) →
        readByte h' q = readByte h q) := by
  obtain ⟨sblk0, hsle, hs0, hsnn, hveq⟩ := exists_of_readU64LE_eq_ok hv
  have hsblk : sblk = sblk0 := Option.some.inj (hs.symm.trans hs0)
  subst hsblk
  constructor
  · intro j q r hj hqa hqoff hra hroff
    have hin : readByte h' q = Result.ok (unpackU64LEByte v j) :=
      writeU64LE_readByte_in_range hw hj hqa hqoff
    refine ⟨hin, ?_⟩
    have hrlookup : h r.alloc = some sblk := by
      rw [hra]
      exact hs
    have hrnn : 0 ≤ r.offset.toInt := by omega
    have hrnat : r.offset.toInt.toNat = sp.offset.toInt.toNat + j := by omega
    have hrbound : r.offset.toInt.toNat < sblk.size := by omega
    have hsrc : readByte h r = Result.ok (unpackU64LEByte v j) := by
      rw [readByte_of_lookup hrlookup hrnn hrbound]
      congr 1
      calc (sblk[r.offset.toInt.toNat]'hrbound)
          = sblk[sp.offset.toInt.toNat + j]'(by omega) :=
            array_getElem_eq_of_index_eq hrnat hrbound _
        _ = u64LEByteAt (sblk[sp.offset.toInt.toNat]'(by omega))
              (sblk[sp.offset.toInt.toNat + 1]'(by omega))
              (sblk[sp.offset.toInt.toNat + 2]'(by omega))
              (sblk[sp.offset.toInt.toNat + 3]'(by omega))
              (sblk[sp.offset.toInt.toNat + 4]'(by omega))
              (sblk[sp.offset.toInt.toNat + 5]'(by omega))
              (sblk[sp.offset.toInt.toNat + 6]'(by omega))
              (sblk[sp.offset.toInt.toNat + 7]'(by omega)) j :=
            (u64LEByteAt_eq_getElem hsle hj).symm
        _ = unpackU64LEByte v j := by
            rw [hveq]
            exact (unpack_packU64LE_byte hj).symm
    rw [hin, hsrc]
  · intro q hq
    rcases hq with hne | ⟨hqa, hout⟩
    · apply readByte_congr
      exact writeU64LE_preserves_other_alloc hw hne
    · exact writeU64LE_readByte_outside hw hqa hout

end LeadinTheory
