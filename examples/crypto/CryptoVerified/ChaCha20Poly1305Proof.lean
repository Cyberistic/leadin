import CryptoVerified.ChaCha20Poly1305Captured
import CryptoVerified.ChaCha20Poly1305Spec
import CryptoVerified.Poly1305MacProof
import CryptoVerified.ChaCha20Proof

namespace CryptoVerified.ChaCha20Poly1305Proof

open LeadinTrusted
open CryptoVerified.Poly1305MacSpec
open CryptoVerified.ChaCha20Poly1305Captured
open CryptoVerified.ChaCha20Poly1305Spec

-- ============================================================================
-- Section 1: Foundational Heap, U32, Slice, and Allocation Helpers
-- ============================================================================

private theorem bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (Result.ok a >>= f) = f a := rfl

private theorem result_bind_pure {α : Type} (x : Result α) :
    (x >>= pure) = x := by
  cases x <;> rfl

private theorem allocId_add_ne {sb : AllocId} {a b : Nat} (hne : a ≠ b) :
    sb + a ≠ sb + b := by
  intro heq; exact hne (Nat.add_left_cancel heq)

private theorem allocId_ne_add2 {sb : AllocId} {a b c : Nat} (hne : a ≠ b + c) :
    sb + a ≠ sb + b + c := by
  rw [Nat.add_assoc]; exact allocId_add_ne hne

private theorem allocId_add2_ne {sb : AllocId} {a b c : Nat} (hne : a + b ≠ c) :
    sb + a + b ≠ sb + c := by
  rw [Nat.add_assoc]; exact allocId_add_ne hne

private theorem bytesAlloc_congr {h1 h2 : SepHeap} {p : Ptr} {n : Nat}
    (heq : h1 p.alloc = h2 p.alloc) (ha : bytesAlloc h1 p n) :
    bytesAlloc h2 p n := by
  rcases ha with ⟨ho, blk, hl, hs⟩
  exact ⟨ho, blk, by rw [← heq]; exact hl, hs⟩

private theorem readBoolByte_congr {h1 h2 : SepHeap} {p : Ptr}
    (heq : h1 p.alloc = h2 p.alloc) :
    readBoolByte h1 p = readBoolByte h2 p := by
  unfold readBoolByte; rw [readByte_congr heq]

private theorem readI64LE_congr {h1 h2 : SepHeap} {p : Ptr}
    (heq : h1 p.alloc = h2 p.alloc) :
    readI64LE h1 p = readI64LE h2 p := by
  unfold readI64LE readU64LE; rw [heq]

private theorem readArrByte_congr {h1 h2 : SepHeap} {p : Ptr} {n : Nat} {idx : I64}
    (heq : h1 p.alloc = h2 p.alloc) :
    readArrByte h1 p n idx = readArrByte h2 p n idx := by
  unfold readArrByte
  split
  · rfl
  · cases hp : ptrAdd p idx with
    | ub m => rfl
    | ok q =>
      have hqa : q.alloc = p.alloc := by
        unfold ptrAdd at hp; dsimp only at hp; split at hp
        · cases hp
        · injection hp with hq; rw [← hq]
      simp only [bind_ok]
      exact readByte_congr (by rw [hqa]; exact heq)

private theorem readU32LE_congr {h1 h2 : SepHeap} {p : Ptr}
    (heq : h1 p.alloc = h2 p.alloc) :
    readU32LE h1 p = readU32LE h2 p := by
  unfold readU32LE; rw [heq]

private theorem readArrU32LE_congr {h1 h2 : SepHeap} {p : Ptr} {n : Nat} {idx : I64}
    (heq : h1 p.alloc = h2 p.alloc) :
    readArrU32LE h1 p n idx = readArrU32LE h2 p n idx := by
  unfold readArrU32LE
  split
  · rfl
  · cases hp : ptrAdd p (Int64.ofInt (idx.toInt * 4)) with
    | ub m => rfl
    | ok q =>
      have hqa : q.alloc = p.alloc := by
        unfold ptrAdd at hp; dsimp only at hp; split at hp
        · cases hp
        · injection hp with hq; rw [← hq]
      simp only [bind_ok]
      exact readU32LE_congr (by rw [hqa]; exact heq)

private theorem readArrU64LE_congr {h1 h2 : SepHeap} {p : Ptr} {n : Nat} {idx : I64}
    (heq : h1 p.alloc = h2 p.alloc) :
    readArrU64LE h1 p n idx = readArrU64LE h2 p n idx := by
  unfold readArrU64LE
  split
  · rfl
  · cases hp : ptrAdd p (Int64.ofInt (idx.toInt * 8)) with
    | ub m => rfl
    | ok q =>
      have hqa : q.alloc = p.alloc := by
        unfold ptrAdd at hp; dsimp only at hp; split at hp
        · cases hp
        · injection hp with hq; rw [← hq]
      simp only [bind_ok]; unfold readU64LE; rw [hqa, heq]

private theorem fe3At_congr {h1 h2 : SepHeap} {p : Ptr} {l0 l1 l2 : U64}
    (heq : h1 p.alloc = h2 p.alloc) (hfe : fe3At h1 p l0 l1 l2) :
    fe3At h2 p l0 l1 l2 :=
  ⟨by rw [← readArrU64LE_congr heq]; exact hfe.1,
   by rw [← readArrU64LE_congr heq]; exact hfe.2.1,
   by rw [← readArrU64LE_congr heq]; exact hfe.2.2⟩

private theorem ccStateAt_congr {h1 h2 : SepHeap} {p : Ptr} {s : ChaChaState}
    (heq : h1 p.alloc = h2 p.alloc) (hs : ccStateAt h1 p s) :
    ccStateAt h2 p s := by
  rcases hs with ⟨h0, h1', h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨by rw [← readArrU32LE_congr heq]; exact h0,
         by rw [← readArrU32LE_congr heq]; exact h1',
         by rw [← readArrU32LE_congr heq]; exact h2',
         by rw [← readArrU32LE_congr heq]; exact h3,
         by rw [← readArrU32LE_congr heq]; exact h4,
         by rw [← readArrU32LE_congr heq]; exact h5,
         by rw [← readArrU32LE_congr heq]; exact h6,
         by rw [← readArrU32LE_congr heq]; exact h7,
         by rw [← readArrU32LE_congr heq]; exact h8,
         by rw [← readArrU32LE_congr heq]; exact h9,
         by rw [← readArrU32LE_congr heq]; exact h10,
         by rw [← readArrU32LE_congr heq]; exact h11,
         by rw [← readArrU32LE_congr heq]; exact h12,
         by rw [← readArrU32LE_congr heq]; exact h13,
         by rw [← readArrU32LE_congr heq]; exact h14,
         by rw [← readArrU32LE_congr heq]; exact h15⟩

private theorem sliceLen_of_lt {α : Type} (s : OdinSlice α) (hs : s.size < 2 ^ 63) :
    sliceLen s = .ok (Int64.ofInt s.size) := by
  unfold sliceLen i64MaxInt
  have hc : ¬ ((s.size : Int) > 2 ^ 63 - 1) := by omega
  simp only [hc, ↓reduceIte]

private theorem sliceSub_of_bounds {α : Type} (s : OdinSlice α) (lo hi : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.size) (hsmall : s.size < 2 ^ 63) :
    sliceSub s (Int64.ofInt lo) (Int64.ofInt hi) = .ok (s.extract lo hi) := by
  have hloI : (Int64.ofInt lo).toInt = (lo : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hhiI : (Int64.ofInt hi).toInt = (hi : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  unfold sliceSub
  rw [hloI, hhiI]
  have h1 : ¬ ((lo : Int) < 0) := by omega
  have h2 : ¬ ((lo : Int) > (hi : Int)) := by omega
  have h3 : ¬ (hi > s.size) := by omega
  simp only [h1, h2, Int.toNat_natCast, h3, ↓reduceIte]

private theorem writeByte_alloc1_spec {h : SepHeap} {p : Ptr} (v : U8)
    (hp : bytesAlloc h p 1) :
    ∃ h' : SepHeap,
      writeByte h p v = .ok h' ∧
      bytesAlloc h' p 1 ∧
      readByte h' p = .ok v ∧
      (∀ k, k ≠ p.alloc → h' k = h k) := by
  rcases hp with ⟨hpo_eq, blk, hl, hs⟩
  have hpo : p.offset.toInt = 0 := by rw [hpo_eq]; rfl
  have hlt : p.offset.toInt.toNat < blk.size := by rw [hpo]; omega
  let blk' := blk.set p.offset.toInt.toNat v hlt
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  have hw : writeByte h p v = .ok h' := writeByte_of_lookup hl (by rw [hpo]; omega) hlt
  have hl' : h' p.alloc = some blk' := by simp [h']
  have hsz' : blk'.size = blk.size := Array.size_set hlt
  refine ⟨h', hw, ⟨hpo_eq, blk', hl', by rw [hsz']; exact hs⟩, ?_, ?_⟩
  · rw [readByte_of_lookup hl' (by rw [hpo]; omega) (by rw [hsz']; exact hlt)]
    simp [blk']
  · intro k hk; simp [h', hk]

private theorem writeBoolByte_spec {h : SepHeap} {p : Ptr} (b : Bool)
    (hp : bytesAlloc h p 1) :
    ∃ h' : SepHeap,
      writeBoolByte h p b = .ok h' ∧
      bytesAlloc h' p 1 ∧
      readBoolByte h' p = .ok b ∧
      (∀ k, k ≠ p.alloc → h' k = h k) := by
  obtain ⟨h', hw, hall, hrd, hfr⟩ := writeByte_alloc1_spec (if b then (1 : U8) else (0 : U8)) hp
  refine ⟨h', hw, hall, ?_, hfr⟩
  unfold readBoolByte
  rw [hrd, bind_ok]
  cases b <;> rfl

private theorem writeI64LE_spec {h : SepHeap} {p : Ptr} (v : I64)
    (hp : bytesAlloc h p 8) :
    ∃ h' : SepHeap,
      writeI64LE h p v = .ok h' ∧
      bytesAlloc h' p 8 ∧
      readI64LE h' p = .ok v ∧
      (∀ k, k ≠ p.alloc → h' k = h k) := by
  rcases hp with ⟨hpo_eq, blk, hl, hs⟩
  have hpo : p.offset.toInt = 0 := by rw [hpo_eq]; rfl
  let u : U64 := v.toUInt64
  let blk' := writeU64Block blk 0 u
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  have hw : writeI64LE h p v = .ok h' := by
    unfold writeI64LE writeU64LE
    simp only [hl, hpo, show ¬ ((0 : Int) < 0) by decide, show (0 : Int).toNat = 0 by decide,
      Nat.zero_add, hs, ↓reduceIte, ↓reduceDIte]
    rfl
  have hl' : h' p.alloc = some blk' := by simp [h']
  have hs' : 8 ≤ blk'.size := by rw [writeU64Block_size]; exact hs
  refine ⟨h', hw, ⟨hpo_eq, blk', hl', hs'⟩, ?_, ?_⟩
  · unfold readI64LE
    rw [readU64LE_of_lookup hl' (by rw [hpo]; omega) (by rw [hpo]; simp only [show (0 : Int).toNat = 0 by decide, Nat.zero_add]; exact hs')]
    simp only [hpo, show (0 : Int).toNat = 0 by decide, Nat.zero_add, bind_ok]
    have hb : ∀ j : Nat, (hj : j < 8) → blk'[j]'(by omega) = unpackU64LEByte u j := by
      intro j hj
      simpa using writeU64Block_getElem_in_range (blk := blk) (off := 0) (v := u) hj (by omega)
    rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
        hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide),
        packU64LE_unpackU64LEByte]
    rfl
  · intro k hk; simp [h', hk]

private theorem readArrByte_of_lookup {h : SepHeap} {p : Ptr} {blk : Block} {n i : Nat}
    (hpo_eq : p.offset = 0) (hl : h p.alloc = some blk)
    (hi : i < n) (hs : n ≤ blk.size) (hn : n < 2 ^ 63) :
    readArrByte h p n (Int64.ofInt i) = .ok (blk[i]'(by omega)) := by
  have hiI : (Int64.ofInt i).toInt = (i : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hpo : p.offset.toInt = 0 := by rw [hpo_eq]; rfl
  unfold readArrByte
  rw [hiI]
  simp only [show ¬ ((i : Int) < 0) by omega, show ¬ ((i : Int) ≥ (n : Int)) by omega,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [ptrAdd_of_in_range (by rw [hpo, hiI]; unfold i64MinInt; omega)
        (by rw [hpo, hiI]; unfold i64MaxInt; omega), bind_ok]
  have hqoff : (Int64.ofInt (p.offset.toInt + (Int64.ofInt i).toInt)).toInt = (i : Int) := by
    rw [hpo, hiI, Int.zero_add]; exact int64_toInt_ofInt_of_range (by omega) (by omega)
  have hqnn : 0 ≤ ({ alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (Int64.ofInt i).toInt) } : Ptr).offset.toInt := by
    dsimp only; rw [hqoff]; omega
  have hqlt : ({ alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (Int64.ofInt i).toInt) } : Ptr).offset.toInt.toNat < blk.size := by
    dsimp only; rw [hqoff, Int.toNat_natCast]; omega
  rw [readByte_of_lookup (p := { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (Int64.ofInt i).toInt) }) hl hqnn hqlt]
  apply congrArg Result.ok
  apply array_getElem_eq_of_index_eq
  dsimp only; rw [hqoff, Int.toNat_natCast]

private theorem writeBytesSlice_full_spec {h : SepHeap} {p : Ptr} {n : Nat} (src : OdinSlice U8)
    (hp : bytesAlloc h p n) (hsrc : src.size = n) (hn : n < 2 ^ 63) :
    ∃ h' : SepHeap,
      writeBytesSlice h p n (0 : I64) (Int64.ofInt n) src = .ok h' ∧
      bytesAlloc h' p n ∧
      (∀ i : Nat, (hi : i < n) → readArrByte h' p n (Int64.ofInt i) = .ok (src[i]'(by omega))) ∧
      (∀ k, k ≠ p.alloc → h' k = h k) := by
  rcases hp with ⟨hpo_eq, blk, hl, hs⟩
  have hpo : p.offset.toInt = 0 := by rw [hpo_eq]; rfl
  have hnI : (Int64.ofInt n).toInt = (n : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
  let blk' : Block := blk.mapIdx fun i b =>
    if hlt : 0 ≤ i ∧ i < min (n - 0) src.size then src[i - 0]'(by omega) else b
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  have hw : writeBytesSlice h p n (0 : I64) (Int64.ofInt n) src = .ok h' := by
    unfold writeBytesSlice
    simp only [hl, hpo, hnI, show (0 : I64).toInt = 0 by decide,
      show ¬ ((0 : Int) < 0) by decide, show ¬ ((0 : Int) > (n : Int)) by omega,
      show (0 : Int).toNat = 0 by decide, Int.toNat_natCast,
      show ¬ (n > n) by omega, Nat.zero_add, hs, ↓reduceIte, ↓reduceDIte]
    rfl
  have hl' : h' p.alloc = some blk' := by simp [h']
  have hs' : n ≤ blk'.size := by simp [blk', hs]
  refine ⟨h', hw, ⟨hpo_eq, blk', hl', hs'⟩, ?_, ?_⟩
  · intro i hi
    rw [readArrByte_of_lookup hpo_eq hl' hi hs' hn]
    apply congrArg Result.ok
    simp only [blk', Array.getElem_mapIdx]
    split
    · rfl
    · omega
  · intro k hk; simp [h', hk]

private theorem zeroBytes_spec {h : SepHeap} {p : Ptr} {n : Nat}
    (hp : bytesAlloc h p n) (hn : n < 2 ^ 63) :
    ∃ h' : SepHeap,
      zeroBytes h p n = .ok h' ∧
      bytesAlloc h' p n ∧
      (∀ i : Nat, i < n → readArrByte h' p n (Int64.ofInt i) = .ok (0 : U8)) ∧
      (∀ k, k ≠ p.alloc → h' k = h k) := by
  rcases hp with ⟨hpo_eq, blk, hl, hs⟩
  have hpo : p.offset.toInt = 0 := by rw [hpo_eq]; rfl
  let blk' : Block := blk.mapIdx fun i b => if 0 ≤ i ∧ i < n then (0 : U8) else b
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  have hz : zeroBytes h p n = .ok h' := by
    unfold zeroBytes
    simp only [hl, hpo, show ¬ ((0 : Int) < 0) by decide, show (0 : Int).toNat = 0 by decide,
      Nat.zero_add, hs, ↓reduceIte]
    rfl
  have hl' : h' p.alloc = some blk' := by simp [h']
  have hs' : n ≤ blk'.size := by simp [blk', hs]
  refine ⟨h', hz, ⟨hpo_eq, blk', hl', hs'⟩, ?_, ?_⟩
  · intro i hi
    rw [readArrByte_of_lookup hpo_eq hl' hi hs' hn]
    apply congrArg Result.ok
    simp only [blk', Array.getElem_mapIdx]
    have hcond : 0 ≤ i ∧ i < n := by omega
    rw [ite_eq_left_iff]; intro hnot; exact absurd hcond hnot
  · intro k hk; simp [h', hk]

-- ============================================================================
-- U32 Pack / Unpack & Heap U32 Array Helpers
-- ============================================================================

private theorem unpackU32LEByte_toNat (v : U32) (i : Nat) (hi : i < 4) :
    (unpackU32LEByte v i).toNat = (v.toNat / 256 ^ i) % 256 := by
  unfold unpackU32LEByte
  rw [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight]
  have h1 : (0xFF : U32).toNat = 255 := rfl
  have h2 : (UInt32.ofNat (8 * i)).toNat % 32 = 8 * i := by
    change (8 * i % 2 ^ 32) % 32 = 8 * i; omega
  rw [h1, h2, shiftRight_and_255]
  have hpow : (2 : Nat) ^ (8 * i) = 256 ^ i := Nat.pow_mul 2 8 i
  rw [hpow]; omega

private theorem packU32LE_toNat (b0 b1 b2 b3 : U8) :
    (packU32LE b0 b1 b2 b3).toNat =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
  unfold packU32LE
  change (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) % 2 ^ 32 = _
  apply Nat.mod_eq_of_lt
  have := UInt8.toNat_lt b0; have := UInt8.toNat_lt b1
  have := UInt8.toNat_lt b2; have := UInt8.toNat_lt b3
  omega

private theorem packU32LE_unpackU32LEByte (v : U32) :
    packU32LE (unpackU32LEByte v 0) (unpackU32LEByte v 1)
              (unpackU32LEByte v 2) (unpackU32LEByte v 3) = v := by
  apply UInt32.toNat_inj.mp
  rw [packU32LE_toNat,
      unpackU32LEByte_toNat v 0 (by decide), unpackU32LEByte_toNat v 1 (by decide),
      unpackU32LEByte_toNat v 2 (by decide), unpackU32LEByte_toNat v 3 (by decide)]
  have hv := UInt32.toNat_lt v
  omega

private theorem writeU32Block_size (blk : Block) (off : Nat) (v : U32) :
    (writeU32Block blk off v).size = blk.size :=
  Array.size_mapIdx

private theorem writeU32Block_in_range {blk : Block} {off j : Nat} {v : U32}
    (hj : j < 4) (hi : off + j < blk.size) :
    (writeU32Block blk off v)[off + j]'(by rw [writeU32Block_size]; exact hi) =
      unpackU32LEByte v j := by
  unfold writeU32Block
  rw [Array.getElem_mapIdx]
  have hc : off ≤ off + j ∧ off + j < off + 4 := by omega
  simp [hc]

private theorem writeU32Block_outside {blk : Block} {off i : Nat} {v : U32}
    (hi : i < blk.size) (hout : ¬ (off ≤ i ∧ i < off + 4)) :
    (writeU32Block blk off v)[i]'(by rw [writeU32Block_size]; exact hi) = blk[i] := by
  unfold writeU32Block
  rw [Array.getElem_mapIdx]
  simp [hout]

private theorem readArrU32LE_16_of_lookup {h : SepHeap} {p : Ptr} {blk : Block} {i : Nat}
    (hpo_eq : p.offset = 0) (hl : h p.alloc = some blk) (hi : i < 16) (hs : 64 ≤ blk.size) :
    readArrU32LE h p 16 (Int64.ofInt i) =
      .ok (packU32LE (blk[4 * i]'(by omega)) (blk[4 * i + 1]'(by omega))
                     (blk[4 * i + 2]'(by omega)) (blk[4 * i + 3]'(by omega))) := by
  have hiI : (Int64.ofInt i).toInt = (i : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
  have hpo : p.offset.toInt = 0 := by rw [hpo_eq]; rfl
  have h4I : (Int64.ofInt ((i : Int) * 4)).toInt = (4 * i : Nat) := by
    have := int64_toInt_ofInt_of_range (n := (i : Int) * 4) (by omega) (by omega)
    omega
  unfold readArrU32LE
  rw [hiI]
  simp only [show ¬ ((i : Int) < 0) by omega, show ¬ ((i : Int) ≥ ((16 : Nat) : Int)) by omega,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [ptrAdd_of_in_range (by rw [hpo, h4I]; unfold i64MinInt; omega)
        (by rw [hpo, h4I]; unfold i64MaxInt; omega), bind_ok]
  have hqoff : (Int64.ofInt (p.offset.toInt + (Int64.ofInt ((i : Int) * 4)).toInt)).toInt = (4 * i : Nat) := by
    rw [hpo, h4I, Int.zero_add]; exact int64_toInt_ofInt_of_range (by omega) (by omega)
  unfold readU32LE
  simp only [hl, hqoff, show ¬ (((4 * i : Nat) : Int) < 0) by omega, Int.toNat_natCast,
    show 4 * i + 4 ≤ blk.size by omega, ↓reduceIte, ↓reduceDIte]

private theorem writeArrU32LE_16_spec {h : SepHeap} {p : Ptr} {i : Nat} (v : U32)
    (hp : bytesAlloc h p 64) (hi : i < 16) :
    ∃ h' : SepHeap,
      writeArrU32LE h p 16 (Int64.ofInt i) v = .ok h' ∧
      bytesAlloc h' p 64 ∧
      readArrU32LE h' p 16 (Int64.ofInt i) = .ok v ∧
      (∀ j : Nat, j < 16 → j ≠ i → readArrU32LE h' p 16 (Int64.ofInt j) = readArrU32LE h p 16 (Int64.ofInt j)) ∧
      (∀ k, k ≠ p.alloc → h' k = h k) := by
  rcases hp with ⟨hpo_eq, blk, hl, hs⟩
  have hiI : (Int64.ofInt i).toInt = (i : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
  have hpo : p.offset.toInt = 0 := by rw [hpo_eq]; rfl
  have h4I : (Int64.ofInt ((i : Int) * 4)).toInt = (4 * i : Nat) := by
    have := int64_toInt_ofInt_of_range (n := (i : Int) * 4) (by omega) (by omega)
    omega
  let blk' := writeU32Block blk (4 * i) v
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  have hw : writeArrU32LE h p 16 (Int64.ofInt i) v = .ok h' := by
    unfold writeArrU32LE
    rw [hiI]
    simp only [show ¬ ((i : Int) < 0) by omega, show ¬ ((i : Int) ≥ ((16 : Nat) : Int)) by omega,
      decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [ptrAdd_of_in_range (by rw [hpo, h4I]; unfold i64MinInt; omega)
          (by rw [hpo, h4I]; unfold i64MaxInt; omega), bind_ok]
    have hqoff : (Int64.ofInt (p.offset.toInt + (Int64.ofInt ((i : Int) * 4)).toInt)).toInt = (4 * i : Nat) := by
      rw [hpo, h4I, Int.zero_add]; exact int64_toInt_ofInt_of_range (by omega) (by omega)
    unfold writeU32LE
    simp only [hl, hqoff, show ¬ (((4 * i : Nat) : Int) < 0) by omega, Int.toNat_natCast,
      show 4 * i + 4 ≤ blk.size by omega, ↓reduceIte]
    rfl
  have hl' : h' p.alloc = some blk' := by simp [h']
  have hs' : 64 ≤ blk'.size := by rw [writeU32Block_size]; exact hs
  refine ⟨h', hw, ⟨hpo_eq, blk', hl', hs'⟩, ?_, ?_, ?_⟩
  · rw [readArrU32LE_16_of_lookup hpo_eq hl' hi hs']
    apply congrArg Result.ok
    have hb0 : blk'[4 * i]'(by omega) = unpackU32LEByte v 0 :=
      writeU32Block_in_range (blk := blk) (off := 4 * i) (j := 0) (v := v) (by decide) (by omega)
    have hb1 : blk'[4 * i + 1]'(by omega) = unpackU32LEByte v 1 :=
      writeU32Block_in_range (blk := blk) (off := 4 * i) (j := 1) (v := v) (by decide) (by omega)
    have hb2 : blk'[4 * i + 2]'(by omega) = unpackU32LEByte v 2 :=
      writeU32Block_in_range (blk := blk) (off := 4 * i) (j := 2) (v := v) (by decide) (by omega)
    have hb3 : blk'[4 * i + 3]'(by omega) = unpackU32LEByte v 3 :=
      writeU32Block_in_range (blk := blk) (off := 4 * i) (j := 3) (v := v) (by decide) (by omega)
    rw [hb0, hb1, hb2, hb3, packU32LE_unpackU32LEByte]
  · intro j hj hne
    rw [readArrU32LE_16_of_lookup hpo_eq hl' hj hs',
        readArrU32LE_16_of_lookup hpo_eq hl hj hs]
    apply congrArg Result.ok
    have hb0 : blk'[4 * j]'(by omega) = blk[4 * j]'(by omega) :=
      writeU32Block_outside (blk := blk) (off := 4 * i) (i := 4 * j) (v := v) (by omega) (by omega)
    have hb1 : blk'[4 * j + 1]'(by omega) = blk[4 * j + 1]'(by omega) :=
      writeU32Block_outside (blk := blk) (off := 4 * i) (i := 4 * j + 1) (v := v) (by omega) (by omega)
    have hb2 : blk'[4 * j + 2]'(by omega) = blk[4 * j + 2]'(by omega) :=
      writeU32Block_outside (blk := blk) (off := 4 * i) (i := 4 * j + 2) (v := v) (by omega) (by omega)
    have hb3 : blk'[4 * j + 3]'(by omega) = blk[4 * j + 3]'(by omega) :=
      writeU32Block_outside (blk := blk) (off := 4 * i) (i := 4 * j + 3) (v := v) (by omega) (by omega)
    rw [hb0, hb1, hb2, hb3]
  · intro k hk; simp [h', hk]

private theorem sliceLoadU32LE_extract_eq (s : OdinSlice U8) (off hi : Nat)
    (hhi : hi = off + 4) (hoff : off + 4 ≤ s.size) :
    sliceLoadU32LE (s.extract off hi) (0 : I64) = .ok (getU32LE s off) := by
  subst hhi
  unfold sliceLoadU32LE
  have hsz : (s.extract off (off + 4)).size = 4 := by simp [Array.size_extract]; omega
  simp only [show (0 : I64).toInt = 0 by decide, show ¬ ((0 : Int) < 0) by decide,
    show (0 : Int).toNat = 0 by decide, Nat.zero_add, hsz, show 4 ≤ 4 by decide, ↓reduceIte, ↓reduceDIte]
  apply congrArg Result.ok
  unfold getU32LE
  have he : ∀ d : Nat, (hd : d < 4) →
      (s.extract off (off + 4))[d]'(by omega) = s[off + d]'(by omega) := by
    intro d hd; rw [Array.getElem_extract]
  rw [he 0 (by decide), he 1 (by decide), he 2 (by decide), he 3 (by decide)]
  simp only [show off < s.size by omega, show off + 1 < s.size by omega,
    show off + 2 < s.size by omega, show off + 3 < s.size by omega, ↓reduceDIte,
    Nat.mul_comm _ 256, Nat.mul_comm _ 65536, Nat.mul_comm _ 16777216]
  rfl

private theorem sliceStoreU32LE_spec (s : OdinSlice U8) (off : Nat) (v : U32)
    (hoff : off + 4 ≤ s.size) (hsmall : s.size < 2 ^ 63) :
    ∃ s' : OdinSlice U8, ∃ hsz : s'.size = s.size,
      sliceStoreU32LE s (Int64.ofInt off) v = .ok s' ∧
      (∀ i : Nat, (hi : i < s.size) →
        s'[i]'(by omega) =
          if i = off then (v &&& 0xFF).toUInt8
          else if i = off + 1 then ((v >>> 8) &&& 0xFF).toUInt8
          else if i = off + 2 then ((v >>> 16) &&& 0xFF).toUInt8
          else if i = off + 3 then ((v >>> 24) &&& 0xFF).toUInt8
          else s[i]'hi) := by
  have hoffI : (Int64.ofInt off).toInt = (off : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
  let s0 := s.set off (v &&& 0xFF).toUInt8 (by omega)
  let s1 := s0.set (off + 1) ((v >>> 8) &&& 0xFF).toUInt8 (by simp [s0]; omega)
  let s2 := s1.set (off + 2) ((v >>> 16) &&& 0xFF).toUInt8 (by simp [s1, s0]; omega)
  let s3 := s2.set (off + 3) ((v >>> 24) &&& 0xFF).toUInt8 (by simp [s2, s1, s0]; omega)
  have hst : sliceStoreU32LE s (Int64.ofInt off) v = .ok s3 := by
    unfold sliceStoreU32LE
    simp only [hoffI, show ¬ ((off : Int) < 0) by omega, Int.toNat_natCast, hoff, ↓reduceIte, ↓reduceDIte]
    rfl
  have hsz3 : s3.size = s.size := by simp [s3, s2, s1, s0]
  refine ⟨s3, hsz3, hst, ?_⟩
  intro i hi
  by_cases h3 : i = off + 3
  · subst h3
    simp only [show off + 3 ≠ off by omega, show off + 3 ≠ off + 1 by omega,
      show off + 3 ≠ off + 2 by omega, ↓reduceIte, s3, Array.getElem_set_self]
  · change s3[i]'(by rw [hsz3]; exact hi) = _
    simp only [s3]
    rw [Array.getElem_set_ne (by simp [s2, s1, s0]; omega) (by simp [s2, s1, s0]; omega) (Ne.symm h3)]
    by_cases h2 : i = off + 2
    · subst h2
      simp only [show off + 2 ≠ off by omega, show off + 2 ≠ off + 1 by omega,
        ↓reduceIte, s2, Array.getElem_set_self]
    · simp only [s2]
      rw [Array.getElem_set_ne (by simp [s1, s0]; omega) (by simp [s1, s0]; omega) (Ne.symm h2)]
      by_cases h1 : i = off + 1
      · subst h1
        simp only [show off + 1 ≠ off by omega, ↓reduceIte, s1, Array.getElem_set_self]
      · simp only [s1]
        rw [Array.getElem_set_ne (by simp [s0]; omega) (by simp [s0]; omega) (Ne.symm h1)]
        by_cases h0 : i = off
        · subst h0; simp only [↓reduceIte, s0, Array.getElem_set_self]
        · simp only [s0]
          rw [Array.getElem_set_ne (by omega) hi (Ne.symm h0)]
          simp only [h0, h1, h2, h3, ↓reduceIte]

private theorem impl_match_eq (impl : chacha20_Implementation) :
    (match impl with | .Portable => (0 : U8) | .Simd128 => (1 : U8) | .Simd256 => (2 : U8)) =
      implToU8 impl := by
  cases impl <;> rfl

-- ============================================================================
-- Section 2: chacha20poly1305 Validation & Context Lifecycle
-- ============================================================================

theorem validate_common_slice_sizes_spec
    (tag iv aad text : OdinSlice U8) (isXChaCha : Bool)
    (htag : tag.size = 16)
    (hiv : iv.size = if isXChaCha then 24 else 12)
    (htext : text.size ≤ 274877906880) :
    _validate_common_slice_sizes tag iv aad text isXChaCha = .ok () := by
  unfold _validate_common_slice_sizes
  dsimp only
  have hlen_tag : sliceLen tag = .ok (16 : I64) := by
    rw [sliceLen_of_lt tag (by omega), htag]; rfl
  have hlen_iv : sliceLen iv = .ok (if isXChaCha then (24 : I64) else (12 : I64)) := by
    rw [sliceLen_of_lt iv (by cases isXChaCha <;> simp at hiv <;> omega), hiv]
    cases isXChaCha <;> rfl
  have hlen_text : sliceLen text = .ok (Int64.ofInt text.size) :=
    sliceLen_of_lt text (by omega)
  have htle : Int64.ofInt text.size ≤ (274877906880 : I64) := by
    have hI : (Int64.ofInt text.size).toInt = (text.size : Int) :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    have hM : ((274877906880 : I64)).toInt = 274877906880 := rfl
    exact Int64.le_iff_toInt_le.mpr (by rw [hI, hM]; omega)
  rw [hlen_tag, bind_ok]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hlen_iv, bind_ok]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hlen_text, bind_ok]
  simp only [htle, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem aead_init_spec
    (h : SepHeap) (ctx : Context) (key : OdinSlice U8) (impl : chacha20_Implementation)
    (halloc : aeadCtxAlloc h ctx) (hkey : key.size = 32) :
    ∃ h' : SepHeap,
      init h ctx key impl = .ok h' ∧
      aeadCtxState h' ctx key impl false ∧
      aeadCtxFrame ctx h h' := by
  rcases halloc with ⟨⟨hki, hkx, hkn, hix, hin, hxn⟩, hkA, hiA, hxA, hnA⟩
  unfold init
  dsimp only
  have hlen_k : sliceLen key = .ok (32 : I64) := by rw [sliceLen_of_lt key (by omega), hkey]; rfl
  rw [hlen_k, bind_ok]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨h1, hw1, hkA1, hkAt1, hfr1⟩ := writeBytesSlice_full_spec key hkA hkey (by decide)
  rw [show (32 : I64) = Int64.ofInt ((32 : Nat) : Int) from rfl, hw1, bind_ok]
  obtain ⟨h2, hw2, hiA2, hiAt2, hfr2⟩ :=
    writeByte_alloc1_spec (implToU8 impl) (bytesAlloc_congr (hfr1 _ hki.symm).symm hiA)
  obtain ⟨h3, hw3, hxA3, hxAt3, hfr3⟩ :=
    writeBoolByte_spec false (bytesAlloc_congr ((hfr2 _ hix.symm).trans (hfr1 _ hkx.symm)).symm hxA)
  obtain ⟨h4, hw4, hnA4, hnAt4, hfr4⟩ :=
    writeBoolByte_spec true
      (bytesAlloc_congr ((hfr3 _ hxn.symm).trans ((hfr2 _ hin.symm).trans (hfr1 _ hkn.symm))).symm hnA)
  refine ⟨h4, ?_, ?_, ?_⟩
  · cases impl <;> (dsimp only [implToU8] at hw2 ⊢; rw [hw2, bind_ok, hw3, bind_ok, hw4, bind_ok]; rfl)
  · refine ⟨⟨⟨hki, hkx, hkn, hix, hin, hxn⟩,
      bytesAlloc_congr ((hfr4 _ hkn).trans ((hfr3 _ hkx).trans (hfr2 _ hki))).symm hkA1,
      bytesAlloc_congr ((hfr4 _ hin).trans (hfr3 _ hix)).symm hiA2,
      bytesAlloc_congr (hfr4 _ hxn).symm hxA3,
      hnA4⟩, hkey, ?_, ?_, ?_, hnAt4⟩
    · intro i hi
      rw [readArrByte_congr ((hfr4 _ hkn).trans ((hfr3 _ hkx).trans (hfr2 _ hki)))]
      exact hkAt1 i (by omega)
    · rw [readByte_congr ((hfr4 _ hin).trans (hfr3 _ hix))]; exact hiAt2
    · rw [readBoolByte_congr (hfr4 _ hxn)]; exact hxAt3
  · intro k hkk hki' hkx' hkn'
    exact (hfr4 k hkn').trans ((hfr3 k hkx').trans ((hfr2 k hki').trans (hfr1 k hkk)))

theorem aead_init_xchacha_spec
    (h : SepHeap) (ctx : Context) (key : OdinSlice U8) (impl : chacha20_Implementation)
    (halloc : aeadCtxAlloc h ctx) (hkey : key.size = 32) :
    ∃ h' : SepHeap,
      init_xchacha h ctx key impl = .ok h' ∧
      aeadCtxState h' ctx key impl true ∧
      aeadCtxFrame ctx h h' := by
  unfold init_xchacha
  dsimp only
  obtain ⟨h1, hinit, hst1, hfr1⟩ := aead_init_spec h ctx key impl halloc hkey
  rw [hinit, bind_ok]
  rcases hst1 with ⟨⟨⟨hki, hkx, hkn, hix, hin, hxn⟩, hkA, hiA, hxA, hnA⟩, _, hkAt, hiAt, _, hnAt⟩
  obtain ⟨h2, hw2, hxA2, hxAt2, hfr2⟩ := writeBoolByte_spec true hxA
  rw [hw2, bind_ok]
  refine ⟨h2, rfl, ?_, ?_⟩
  · refine ⟨⟨⟨hki, hkx, hkn, hix, hin, hxn⟩,
      bytesAlloc_congr (hfr2 _ hkx).symm hkA,
      bytesAlloc_congr (hfr2 _ hix).symm hiA,
      hxA2,
      bytesAlloc_congr (hfr2 _ hxn.symm).symm hnA⟩, hkey, ?_, ?_, hxAt2, ?_⟩
    · intro i hi; rw [readArrByte_congr (hfr2 _ hkx)]; exact hkAt i hi
    · rw [readByte_congr (hfr2 _ hix)]; exact hiAt
    · rw [readBoolByte_congr (hfr2 _ hxn.symm)]; exact hnAt
  · intro k hkk hki' hkx' hkn'
    exact (hfr2 k hkx').trans (hfr1 k hkk hki' hkx' hkn')

theorem aead_reset_spec
    (h : SepHeap) (ctx : Context)
    (halloc : aeadCtxAlloc h ctx) :
    ∃ h' : SepHeap,
      reset h ctx = .ok h' ∧
      aeadCtxSanitized h' ctx ∧
      aeadCtxFrame ctx h h' := by
  rcases halloc with ⟨⟨hki, hkx, hkn, hix, hin, hxn⟩, hkA, hiA, hxA, hnA⟩
  unfold reset
  dsimp only
  obtain ⟨h1, hz1, hkA1, hkZ1, hfr1⟩ := zeroBytes_spec hkA (by decide)
  rw [hz1, bind_ok]
  obtain ⟨h2, hw2, hxA2, hxAt2, hfr2⟩ :=
    writeBoolByte_spec false (bytesAlloc_congr (hfr1 _ hkx.symm).symm hxA)
  rw [hw2, bind_ok]
  obtain ⟨h3, hw3, hnA3, hnAt3, hfr3⟩ :=
    writeBoolByte_spec false (bytesAlloc_congr ((hfr2 _ hxn.symm).trans (hfr1 _ hkn.symm)).symm hnA)
  rw [hw3, bind_ok]
  refine ⟨h3, rfl, ?_, ?_⟩
  · refine ⟨⟨⟨hki, hkx, hkn, hix, hin, hxn⟩,
      bytesAlloc_congr ((hfr3 _ hkn).trans (hfr2 _ hkx)).symm hkA1,
      bytesAlloc_congr ((hfr3 _ hin).trans ((hfr2 _ hix).trans (hfr1 _ hki.symm))).symm hiA,
      bytesAlloc_congr (hfr3 _ hxn).symm hxA2,
      hnA3⟩, ?_, ?_, hnAt3⟩
    · intro i hi; rw [readArrByte_congr ((hfr3 _ hkn).trans (hfr2 _ hkx))]; exact hkZ1 i hi
    · rw [readBoolByte_congr (hfr3 _ hxn)]; exact hxAt2
  · intro k hkk hki' hkx' hkn'
    exact (hfr3 k hkn').trans ((hfr2 k hkx').trans (hfr1 k hkk))

-- ============================================================================
-- Section 3: _chacha20 Context Lifecycle (init, seek, check_counter_limit, reset)
-- ============================================================================

theorem chacha20_init_spec
    (h : SepHeap) (ctx : _chacha20_Context) (key iv : OdinSlice U8) (isXChaCha : Bool)
    (halloc : ccCtxAlloc h ctx) (hkey : key.size = 32) (hiv : iv.size = 12) :
    ∃ h' : SepHeap,
      _chacha20_init h ctx key iv isXChaCha = .ok h' ∧
      ccCtxState h' ctx (chachaInitState key 0 iv) (64 : I64) (!isXChaCha) false ∧
      ccCtxFrame ctx h h' := by
  rcases halloc with ⟨hd, hsA, hbA, hoA, hfA, hiA, heA⟩
  rcases hd with ⟨hsb, hso, hsf, hsi, hse, hbo, hbf, hbi, hbe, hof, hoi, hoe, hfi, hfe, hie⟩
  unfold _chacha20_init
  dsimp only
  have hlk : sliceLen key = .ok (32 : I64) := by rw [sliceLen_of_lt key (by omega), hkey]; rfl
  have hli : sliceLen iv = .ok (12 : I64) := by rw [sliceLen_of_lt iv (by omega), hiv]; rfl
  rw [hlk, bind_ok]; simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hli, bind_ok]; simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨h0, hw0, hsA0, hr0, hp0, hfr0⟩ := writeArrU32LE_16_spec (i := 0) (1634760805 : U32) hsA (by decide)
  obtain ⟨h1, hw1, hsA1, hr1, hp1, hfr1⟩ := writeArrU32LE_16_spec (i := 1) (857760878 : U32) hsA0 (by decide)
  obtain ⟨h2, hw2, hsA2, hr2, hp2, hfr2⟩ := writeArrU32LE_16_spec (i := 2) (2036477234 : U32) hsA1 (by decide)
  obtain ⟨h3, hw3, hsA3, hr3, hp3, hfr3⟩ := writeArrU32LE_16_spec (i := 3) (1797285236 : U32) hsA2 (by decide)
  obtain ⟨h4, hw4, hsA4, hr4, hp4, hfr4⟩ := writeArrU32LE_16_spec (i := 4) (getU32LE key 0) hsA3 (by decide)
  obtain ⟨h5, hw5, hsA5, hr5, hp5, hfr5⟩ := writeArrU32LE_16_spec (i := 5) (getU32LE key 4) hsA4 (by decide)
  obtain ⟨h6, hw6, hsA6, hr6, hp6, hfr6⟩ := writeArrU32LE_16_spec (i := 6) (getU32LE key 8) hsA5 (by decide)
  obtain ⟨h7, hw7, hsA7, hr7, hp7, hfr7⟩ := writeArrU32LE_16_spec (i := 7) (getU32LE key 12) hsA6 (by decide)
  obtain ⟨h8, hw8, hsA8, hr8, hp8, hfr8⟩ := writeArrU32LE_16_spec (i := 8) (getU32LE key 16) hsA7 (by decide)
  obtain ⟨h9, hw9, hsA9, hr9, hp9, hfr9⟩ := writeArrU32LE_16_spec (i := 9) (getU32LE key 20) hsA8 (by decide)
  obtain ⟨h10, hw10, hsA10, hr10, hp10, hfr10⟩ := writeArrU32LE_16_spec (i := 10) (getU32LE key 24) hsA9 (by decide)
  obtain ⟨h11, hw11, hsA11, hr11, hp11, hfr11⟩ := writeArrU32LE_16_spec (i := 11) (getU32LE key 28) hsA10 (by decide)
  obtain ⟨h12, hw12, hsA12, hr12, hp12, hfr12⟩ := writeArrU32LE_16_spec (i := 12) (0 : U32) hsA11 (by decide)
  obtain ⟨h13, hw13, hsA13, hr13, hp13, hfr13⟩ := writeArrU32LE_16_spec (i := 13) (getU32LE iv 0) hsA12 (by decide)
  obtain ⟨h14, hw14, hsA14, hr14, hp14, hfr14⟩ := writeArrU32LE_16_spec (i := 14) (getU32LE iv 4) hsA13 (by decide)
  obtain ⟨h15, hw15, hsA15, hr15, hp15, hfr15⟩ := writeArrU32LE_16_spec (i := 15) (getU32LE iv 8) hsA14 (by decide)
  have hfr_s : ∀ k, k ≠ ctx._s.alloc → h15 k = h k := fun k hk =>
    (hfr15 k hk).trans <| (hfr14 k hk).trans <| (hfr13 k hk).trans <| (hfr12 k hk).trans <|
    (hfr11 k hk).trans <| (hfr10 k hk).trans <| (hfr9 k hk).trans <| (hfr8 k hk).trans <|
    (hfr7 k hk).trans <| (hfr6 k hk).trans <| (hfr5 k hk).trans <| (hfr4 k hk).trans <|
    (hfr3 k hk).trans <| (hfr2 k hk).trans <| (hfr1 k hk).trans (hfr0 k hk)
  have hsub_k : ∀ lo hi : Nat, lo ≤ hi → hi ≤ 32 →
      sliceSub key (Int64.ofInt lo) (Int64.ofInt hi) = .ok (key.extract lo hi) :=
    fun lo hi h1 h2 => sliceSub_of_bounds key lo hi h1 (by omega) (by omega)
  have hsub_i : ∀ lo hi : Nat, lo ≤ hi → hi ≤ 12 →
      sliceSub iv (Int64.ofInt lo) (Int64.ofInt hi) = .ok (iv.extract lo hi) :=
    fun lo hi h1 h2 => sliceSub_of_bounds iv lo hi h1 (by omega) (by omega)
  have hw0' : writeArrU32LE h ctx._s 16 (0 : I64) (1634760805 : U32) = .ok h0 := hw0
  have hw1' : writeArrU32LE h0 ctx._s 16 (1 : I64) (857760878 : U32) = .ok h1 := hw1
  have hw2' : writeArrU32LE h1 ctx._s 16 (2 : I64) (2036477234 : U32) = .ok h2 := hw2
  have hw3' : writeArrU32LE h2 ctx._s 16 (3 : I64) (1797285236 : U32) = .ok h3 := hw3
  have hw4' : writeArrU32LE h3 ctx._s 16 (4 : I64) (getU32LE key 0) = .ok h4 := hw4
  have hw5' : writeArrU32LE h4 ctx._s 16 (5 : I64) (getU32LE key 4) = .ok h5 := hw5
  have hw6' : writeArrU32LE h5 ctx._s 16 (6 : I64) (getU32LE key 8) = .ok h6 := hw6
  have hw7' : writeArrU32LE h6 ctx._s 16 (7 : I64) (getU32LE key 12) = .ok h7 := hw7
  have hw8' : writeArrU32LE h7 ctx._s 16 (8 : I64) (getU32LE key 16) = .ok h8 := hw8
  have hw9' : writeArrU32LE h8 ctx._s 16 (9 : I64) (getU32LE key 20) = .ok h9 := hw9
  have hw10' : writeArrU32LE h9 ctx._s 16 (10 : I64) (getU32LE key 24) = .ok h10 := hw10
  have hw11' : writeArrU32LE h10 ctx._s 16 (11 : I64) (getU32LE key 28) = .ok h11 := hw11
  have hw12' : writeArrU32LE h11 ctx._s 16 (12 : I64) (0 : U32) = .ok h12 := hw12
  have hw13' : writeArrU32LE h12 ctx._s 16 (13 : I64) (getU32LE iv 0) = .ok h13 := hw13
  have hw14' : writeArrU32LE h13 ctx._s 16 (14 : I64) (getU32LE iv 4) = .ok h14 := hw14
  have hw15' : writeArrU32LE h14 ctx._s 16 (15 : I64) (getU32LE iv 8) = .ok h15 := hw15
  rw [hw0', bind_ok, hw1', bind_ok, hw2', bind_ok, hw3', bind_ok,
      show sliceSub key (0 : I64) (4 : I64) = .ok (key.extract 0 4) from hsub_k 0 4 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 0 4 rfl (by omega), bind_ok, hw4', bind_ok,
      show sliceSub key (4 : I64) (8 : I64) = .ok (key.extract 4 8) from hsub_k 4 8 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 4 8 rfl (by omega), bind_ok, hw5', bind_ok,
      show sliceSub key (8 : I64) (12 : I64) = .ok (key.extract 8 12) from hsub_k 8 12 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 8 12 rfl (by omega), bind_ok, hw6', bind_ok,
      show sliceSub key (12 : I64) (16 : I64) = .ok (key.extract 12 16) from hsub_k 12 16 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 12 16 rfl (by omega), bind_ok, hw7', bind_ok,
      show sliceSub key (16 : I64) (20 : I64) = .ok (key.extract 16 20) from hsub_k 16 20 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 16 20 rfl (by omega), bind_ok, hw8', bind_ok,
      show sliceSub key (20 : I64) (24 : I64) = .ok (key.extract 20 24) from hsub_k 20 24 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 20 24 rfl (by omega), bind_ok, hw9', bind_ok,
      show sliceSub key (24 : I64) (28 : I64) = .ok (key.extract 24 28) from hsub_k 24 28 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 24 28 rfl (by omega), bind_ok, hw10', bind_ok,
      show sliceSub key (28 : I64) (32 : I64) = .ok (key.extract 28 32) from hsub_k 28 32 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 28 32 rfl (by omega), bind_ok, hw11', bind_ok,
      hw12', bind_ok,
      show sliceSub iv (0 : I64) (4 : I64) = .ok (iv.extract 0 4) from hsub_i 0 4 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq iv 0 4 rfl (by omega), bind_ok, hw13', bind_ok,
      show sliceSub iv (4 : I64) (8 : I64) = .ok (iv.extract 4 8) from hsub_i 4 8 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq iv 4 8 rfl (by omega), bind_ok, hw14', bind_ok,
      show sliceSub iv (8 : I64) (12 : I64) = .ok (iv.extract 8 12) from hsub_i 8 12 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq iv 8 12 rfl (by omega), bind_ok, hw15', bind_ok]
  obtain ⟨h16, hw16, hoA16, hoAt16, hfr16⟩ :=
    writeI64LE_spec (64 : I64) (bytesAlloc_congr (hfr_s _ hso.symm).symm hoA)
  rw [hw16, bind_ok]
  obtain ⟨h17, hw17, hfA17, hfAt17, hfr17⟩ :=
    writeBoolByte_spec (!isXChaCha) (bytesAlloc_congr ((hfr16 _ hof.symm).trans (hfr_s _ hsf.symm)).symm hfA)
  rw [hw17, bind_ok]
  obtain ⟨h18, hw18, hiA18, hiAt18, hfr18⟩ :=
    writeBoolByte_spec true
      (bytesAlloc_congr ((hfr17 _ hfi.symm).trans ((hfr16 _ hoi.symm).trans (hfr_s _ hsi.symm))).symm hiA)
  rw [hw18, bind_ok]
  obtain ⟨h19, hw19, heA19, heAt19, hfr19⟩ :=
    writeBoolByte_spec false
      (bytesAlloc_congr ((hfr18 _ hie.symm).trans ((hfr17 _ hfe.symm).trans
        ((hfr16 _ hoe.symm).trans (hfr_s _ hse.symm)))).symm heA)
  rw [hw19, bind_ok]
  have hst15 : ccStateAt h15 ctx._s (chachaInitState key 0 iv) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((0 : Nat) : Int)) = _
      rw [hp15 0 (by decide) (by decide), hp14 0 (by decide) (by decide), hp13 0 (by decide) (by decide),
          hp12 0 (by decide) (by decide), hp11 0 (by decide) (by decide), hp10 0 (by decide) (by decide),
          hp9 0 (by decide) (by decide), hp8 0 (by decide) (by decide), hp7 0 (by decide) (by decide),
          hp6 0 (by decide) (by decide), hp5 0 (by decide) (by decide), hp4 0 (by decide) (by decide),
          hp3 0 (by decide) (by decide), hp2 0 (by decide) (by decide), hp1 0 (by decide) (by decide)]; exact hr0
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((1 : Nat) : Int)) = _
      rw [hp15 1 (by decide) (by decide), hp14 1 (by decide) (by decide), hp13 1 (by decide) (by decide),
          hp12 1 (by decide) (by decide), hp11 1 (by decide) (by decide), hp10 1 (by decide) (by decide),
          hp9 1 (by decide) (by decide), hp8 1 (by decide) (by decide), hp7 1 (by decide) (by decide),
          hp6 1 (by decide) (by decide), hp5 1 (by decide) (by decide), hp4 1 (by decide) (by decide),
          hp3 1 (by decide) (by decide), hp2 1 (by decide) (by decide)]; exact hr1
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((2 : Nat) : Int)) = _
      rw [hp15 2 (by decide) (by decide), hp14 2 (by decide) (by decide), hp13 2 (by decide) (by decide),
          hp12 2 (by decide) (by decide), hp11 2 (by decide) (by decide), hp10 2 (by decide) (by decide),
          hp9 2 (by decide) (by decide), hp8 2 (by decide) (by decide), hp7 2 (by decide) (by decide),
          hp6 2 (by decide) (by decide), hp5 2 (by decide) (by decide), hp4 2 (by decide) (by decide),
          hp3 2 (by decide) (by decide)]; exact hr2
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((3 : Nat) : Int)) = _
      rw [hp15 3 (by decide) (by decide), hp14 3 (by decide) (by decide), hp13 3 (by decide) (by decide),
          hp12 3 (by decide) (by decide), hp11 3 (by decide) (by decide), hp10 3 (by decide) (by decide),
          hp9 3 (by decide) (by decide), hp8 3 (by decide) (by decide), hp7 3 (by decide) (by decide),
          hp6 3 (by decide) (by decide), hp5 3 (by decide) (by decide), hp4 3 (by decide) (by decide)]; exact hr3
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((4 : Nat) : Int)) = _
      rw [hp15 4 (by decide) (by decide), hp14 4 (by decide) (by decide), hp13 4 (by decide) (by decide),
          hp12 4 (by decide) (by decide), hp11 4 (by decide) (by decide), hp10 4 (by decide) (by decide),
          hp9 4 (by decide) (by decide), hp8 4 (by decide) (by decide), hp7 4 (by decide) (by decide),
          hp6 4 (by decide) (by decide), hp5 4 (by decide) (by decide)]; exact hr4
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((5 : Nat) : Int)) = _
      rw [hp15 5 (by decide) (by decide), hp14 5 (by decide) (by decide), hp13 5 (by decide) (by decide),
          hp12 5 (by decide) (by decide), hp11 5 (by decide) (by decide), hp10 5 (by decide) (by decide),
          hp9 5 (by decide) (by decide), hp8 5 (by decide) (by decide), hp7 5 (by decide) (by decide),
          hp6 5 (by decide) (by decide)]; exact hr5
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((6 : Nat) : Int)) = _
      rw [hp15 6 (by decide) (by decide), hp14 6 (by decide) (by decide), hp13 6 (by decide) (by decide),
          hp12 6 (by decide) (by decide), hp11 6 (by decide) (by decide), hp10 6 (by decide) (by decide),
          hp9 6 (by decide) (by decide), hp8 6 (by decide) (by decide), hp7 6 (by decide) (by decide)]; exact hr6
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((7 : Nat) : Int)) = _
      rw [hp15 7 (by decide) (by decide), hp14 7 (by decide) (by decide), hp13 7 (by decide) (by decide),
          hp12 7 (by decide) (by decide), hp11 7 (by decide) (by decide), hp10 7 (by decide) (by decide),
          hp9 7 (by decide) (by decide), hp8 7 (by decide) (by decide)]; exact hr7
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((8 : Nat) : Int)) = _
      rw [hp15 8 (by decide) (by decide), hp14 8 (by decide) (by decide), hp13 8 (by decide) (by decide),
          hp12 8 (by decide) (by decide), hp11 8 (by decide) (by decide), hp10 8 (by decide) (by decide),
          hp9 8 (by decide) (by decide)]; exact hr8
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((9 : Nat) : Int)) = _
      rw [hp15 9 (by decide) (by decide), hp14 9 (by decide) (by decide), hp13 9 (by decide) (by decide),
          hp12 9 (by decide) (by decide), hp11 9 (by decide) (by decide), hp10 9 (by decide) (by decide)]; exact hr9
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((10 : Nat) : Int)) = _
      rw [hp15 10 (by decide) (by decide), hp14 10 (by decide) (by decide), hp13 10 (by decide) (by decide),
          hp12 10 (by decide) (by decide), hp11 10 (by decide) (by decide)]; exact hr10
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((11 : Nat) : Int)) = _
      rw [hp15 11 (by decide) (by decide), hp14 11 (by decide) (by decide), hp13 11 (by decide) (by decide),
          hp12 11 (by decide) (by decide)]; exact hr11
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((12 : Nat) : Int)) = _
      rw [hp15 12 (by decide) (by decide), hp14 12 (by decide) (by decide), hp13 12 (by decide) (by decide)]; exact hr12
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((13 : Nat) : Int)) = _
      rw [hp15 13 (by decide) (by decide), hp14 13 (by decide) (by decide)]; exact hr13
    · change readArrU32LE h15 ctx._s 16 (Int64.ofInt ((14 : Nat) : Int)) = _
      rw [hp15 14 (by decide) (by decide)]; exact hr14
    · exact hr15
  have hs_eq : h19 ctx._s.alloc = h15 ctx._s.alloc :=
    (hfr19 _ hse).trans <| (hfr18 _ hsi).trans <| (hfr17 _ hsf).trans (hfr16 _ hso)
  refine ⟨h19, rfl, ?_, ?_⟩
  · refine ⟨⟨⟨hsb, hso, hsf, hsi, hse, hbo, hbf, hbi, hbe, hof, hoi, hoe, hfi, hfe, hie⟩,
      bytesAlloc_congr hs_eq.symm hsA15,
      bytesAlloc_congr ((hfr19 _ hbe).trans ((hfr18 _ hbi).trans ((hfr17 _ hbf).trans
        ((hfr16 _ hbo).trans (hfr_s _ hsb.symm))))).symm hbA,
      bytesAlloc_congr ((hfr19 _ hoe).trans ((hfr18 _ hoi).trans (hfr17 _ hof))).symm hoA16,
      bytesAlloc_congr ((hfr19 _ hfe).trans (hfr18 _ hfi)).symm hfA17,
      bytesAlloc_congr (hfr19 _ hie).symm hiA18,
      heA19⟩,
      ccStateAt_congr hs_eq.symm hst15,
      by rw [readI64LE_congr ((hfr19 _ hoe).trans ((hfr18 _ hoi).trans (hfr17 _ hof)))]; exact hoAt16,
      by rw [readBoolByte_congr ((hfr19 _ hfe).trans (hfr18 _ hfi))]; exact hfAt17,
      by rw [readBoolByte_congr (hfr19 _ hie)]; exact hiAt18,
      heAt19⟩
  · intro k hks hkb hko hkf hki hke
    exact (hfr19 k hke).trans <| (hfr18 k hki).trans <| (hfr17 k hkf).trans <|
      (hfr16 k hko).trans (hfr_s k hks)

private theorem ccStateAt_update_12 {h h' : SepHeap} {p : Ptr} {s : ChaChaState} {v12 : U32}
    (hs : ccStateAt h p s)
    (h12 : readArrU32LE h' p 16 (12 : I64) = .ok v12)
    (hoth : ∀ j : Nat, j < 16 → j ≠ 12 → readArrU32LE h' p 16 (Int64.ofInt j) = readArrU32LE h p 16 (Int64.ofInt j)) :
    ccStateAt h' p { s with w12 := v12 } := by
  rcases hs with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, _, r13, r14, r15⟩
  exact ⟨by change readArrU32LE h' p 16 (Int64.ofInt ((0 : Nat) : Int)) = _; rw [hoth 0 (by decide) (by decide)]; exact r0,
         by change readArrU32LE h' p 16 (Int64.ofInt ((1 : Nat) : Int)) = _; rw [hoth 1 (by decide) (by decide)]; exact r1,
         by change readArrU32LE h' p 16 (Int64.ofInt ((2 : Nat) : Int)) = _; rw [hoth 2 (by decide) (by decide)]; exact r2,
         by change readArrU32LE h' p 16 (Int64.ofInt ((3 : Nat) : Int)) = _; rw [hoth 3 (by decide) (by decide)]; exact r3,
         by change readArrU32LE h' p 16 (Int64.ofInt ((4 : Nat) : Int)) = _; rw [hoth 4 (by decide) (by decide)]; exact r4,
         by change readArrU32LE h' p 16 (Int64.ofInt ((5 : Nat) : Int)) = _; rw [hoth 5 (by decide) (by decide)]; exact r5,
         by change readArrU32LE h' p 16 (Int64.ofInt ((6 : Nat) : Int)) = _; rw [hoth 6 (by decide) (by decide)]; exact r6,
         by change readArrU32LE h' p 16 (Int64.ofInt ((7 : Nat) : Int)) = _; rw [hoth 7 (by decide) (by decide)]; exact r7,
         by change readArrU32LE h' p 16 (Int64.ofInt ((8 : Nat) : Int)) = _; rw [hoth 8 (by decide) (by decide)]; exact r8,
         by change readArrU32LE h' p 16 (Int64.ofInt ((9 : Nat) : Int)) = _; rw [hoth 9 (by decide) (by decide)]; exact r9,
         by change readArrU32LE h' p 16 (Int64.ofInt ((10 : Nat) : Int)) = _; rw [hoth 10 (by decide) (by decide)]; exact r10,
         by change readArrU32LE h' p 16 (Int64.ofInt ((11 : Nat) : Int)) = _; rw [hoth 11 (by decide) (by decide)]; exact r11,
         h12,
         by change readArrU32LE h' p 16 (Int64.ofInt ((13 : Nat) : Int)) = _; rw [hoth 13 (by decide) (by decide)]; exact r13,
         by change readArrU32LE h' p 16 (Int64.ofInt ((14 : Nat) : Int)) = _; rw [hoth 14 (by decide) (by decide)]; exact r14,
         by change readArrU32LE h' p 16 (Int64.ofInt ((15 : Nat) : Int)) = _; rw [hoth 15 (by decide) (by decide)]; exact r15⟩

private theorem ccStateAt_update_13 {h h' : SepHeap} {p : Ptr} {s : ChaChaState} {v13 : U32}
    (hs : ccStateAt h p s)
    (h13 : readArrU32LE h' p 16 (13 : I64) = .ok v13)
    (hoth : ∀ j : Nat, j < 16 → j ≠ 13 → readArrU32LE h' p 16 (Int64.ofInt j) = readArrU32LE h p 16 (Int64.ofInt j)) :
    ccStateAt h' p { s with w13 := v13 } := by
  rcases hs with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, _, r14, r15⟩
  exact ⟨by change readArrU32LE h' p 16 (Int64.ofInt ((0 : Nat) : Int)) = _; rw [hoth 0 (by decide) (by decide)]; exact r0,
         by change readArrU32LE h' p 16 (Int64.ofInt ((1 : Nat) : Int)) = _; rw [hoth 1 (by decide) (by decide)]; exact r1,
         by change readArrU32LE h' p 16 (Int64.ofInt ((2 : Nat) : Int)) = _; rw [hoth 2 (by decide) (by decide)]; exact r2,
         by change readArrU32LE h' p 16 (Int64.ofInt ((3 : Nat) : Int)) = _; rw [hoth 3 (by decide) (by decide)]; exact r3,
         by change readArrU32LE h' p 16 (Int64.ofInt ((4 : Nat) : Int)) = _; rw [hoth 4 (by decide) (by decide)]; exact r4,
         by change readArrU32LE h' p 16 (Int64.ofInt ((5 : Nat) : Int)) = _; rw [hoth 5 (by decide) (by decide)]; exact r5,
         by change readArrU32LE h' p 16 (Int64.ofInt ((6 : Nat) : Int)) = _; rw [hoth 6 (by decide) (by decide)]; exact r6,
         by change readArrU32LE h' p 16 (Int64.ofInt ((7 : Nat) : Int)) = _; rw [hoth 7 (by decide) (by decide)]; exact r7,
         by change readArrU32LE h' p 16 (Int64.ofInt ((8 : Nat) : Int)) = _; rw [hoth 8 (by decide) (by decide)]; exact r8,
         by change readArrU32LE h' p 16 (Int64.ofInt ((9 : Nat) : Int)) = _; rw [hoth 9 (by decide) (by decide)]; exact r9,
         by change readArrU32LE h' p 16 (Int64.ofInt ((10 : Nat) : Int)) = _; rw [hoth 10 (by decide) (by decide)]; exact r10,
         by change readArrU32LE h' p 16 (Int64.ofInt ((11 : Nat) : Int)) = _; rw [hoth 11 (by decide) (by decide)]; exact r11,
         by change readArrU32LE h' p 16 (Int64.ofInt ((12 : Nat) : Int)) = _; rw [hoth 12 (by decide) (by decide)]; exact r12,
         h13,
         by change readArrU32LE h' p 16 (Int64.ofInt ((14 : Nat) : Int)) = _; rw [hoth 14 (by decide) (by decide)]; exact r14,
         by change readArrU32LE h' p 16 (Int64.ofInt ((15 : Nat) : Int)) = _; rw [hoth 15 (by decide) (by decide)]; exact r15⟩

theorem chacha20_seek_spec
    (h : SepHeap) (ctx : _chacha20_Context) (s : ChaChaState)
    (off : I64) (isIetf isExhausted : Bool) (blockNr : U64)
    (hst : ccCtxState h ctx s off isIetf isExhausted)
    (hbound : isIetf = true → blockNr.toNat ≤ 4294967295) :
    ∃ h' : SepHeap,
      _chacha20_seek h ctx blockNr = .ok h' ∧
      ccCtxState h' ctx
        { s with
          w12 := blockNr.toUInt32,
          w13 := if isIetf then s.w13 else (blockNr >>> 32).toUInt32 }
        (64 : I64) isIetf false ∧
      ccCtxFrame ctx h h' := by
  rcases hst with ⟨⟨⟨hsb, hso, hsf, hsi, hse, hbo, hbf, hbi, hbe, hof, hoi, hoe, hfi, hfe, hie⟩,
    hsA, hbA, hoA, hfA, hiA, heA⟩, hsAt, _, hfAt, hiAt, _⟩
  unfold _chacha20_seek
  dsimp only
  rw [hiAt, bind_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfAt, bind_ok]
  cases isIetf with
  | true =>
    have hle : blockNr ≤ (4294967295 : U64) := UInt64.le_iff_toNat_le.mpr (hbound rfl)
    simp only [↓reduceIte, hle, decide_true, Bool.not_true, Bool.false_eq_true]
    obtain ⟨h1, hw1, hsA1, hr12, hp12, hfr1⟩ := writeArrU32LE_16_spec (i := 12) blockNr.toUInt32 hsA (by decide)
    rw [show (12 : I64) = Int64.ofInt ((12 : Nat) : Int) from rfl,
        show u64ToU32 blockNr = blockNr.toUInt32 from rfl, hw1, bind_ok]
    obtain ⟨h2, hw2, hoA2, hoAt2, hfr2⟩ :=
      writeI64LE_spec (64 : I64) (bytesAlloc_congr (hfr1 _ hso.symm).symm hoA)
    rw [hw2, bind_ok]
    obtain ⟨h3, hw3, heA3, heAt3, hfr3⟩ :=
      writeBoolByte_spec false (bytesAlloc_congr ((hfr2 _ hoe.symm).trans (hfr1 _ hse.symm)).symm heA)
    rw [hw3, bind_ok]
    have hst1 := ccStateAt_update_12 hsAt hr12 hp12
    have hse3 : h3 ctx._s.alloc = h1 ctx._s.alloc := (hfr3 _ hse).trans (hfr2 _ hso)
    refine ⟨h3, rfl, ?_, ?_⟩
    · refine ⟨⟨⟨hsb, hso, hsf, hsi, hse, hbo, hbf, hbi, hbe, hof, hoi, hoe, hfi, hfe, hie⟩,
        bytesAlloc_congr hse3.symm hsA1,
        bytesAlloc_congr ((hfr3 _ hbe).trans ((hfr2 _ hbo).trans (hfr1 _ hsb.symm))).symm hbA,
        bytesAlloc_congr (hfr3 _ hoe).symm hoA2,
        bytesAlloc_congr ((hfr3 _ hfe).trans ((hfr2 _ hof.symm).trans (hfr1 _ hsf.symm))).symm hfA,
        bytesAlloc_congr ((hfr3 _ hie).trans ((hfr2 _ hoi.symm).trans (hfr1 _ hsi.symm))).symm hiA,
        heA3⟩,
        ccStateAt_congr hse3.symm hst1,
        by rw [readI64LE_congr (hfr3 _ hoe)]; exact hoAt2,
        by rw [readBoolByte_congr ((hfr3 _ hfe).trans ((hfr2 _ hof.symm).trans (hfr1 _ hsf.symm)))]; exact hfAt,
        by rw [readBoolByte_congr ((hfr3 _ hie).trans ((hfr2 _ hoi.symm).trans (hfr1 _ hsi.symm)))]; exact hiAt,
        heAt3⟩
    · intro k hks _ hko _ _ hke
      exact (hfr3 k hke).trans ((hfr2 k hko).trans (hfr1 k hks))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hshr : u64Shr blockNr (32 : U64) = .ok (blockNr >>> 32) := by
      unfold u64Shr; simp
    rw [hshr, bind_ok]
    obtain ⟨h0, hw0, hsA0, hr13, hp13, hfr0⟩ :=
      writeArrU32LE_16_spec (i := 13) (blockNr >>> 32).toUInt32 hsA (by decide)
    rw [show (13 : I64) = Int64.ofInt ((13 : Nat) : Int) from rfl,
        show u64ToU32 (blockNr >>> 32) = (blockNr >>> 32).toUInt32 from rfl,
        hw0, bind_ok]
    obtain ⟨h1, hw1, hsA1, hr12, hp12, hfr1⟩ :=
      writeArrU32LE_16_spec (i := 12) blockNr.toUInt32 hsA0 (by decide)
    rw [show (12 : I64) = Int64.ofInt ((12 : Nat) : Int) from rfl,
        show u64ToU32 blockNr = blockNr.toUInt32 from rfl,
        hw1, bind_ok]
    obtain ⟨h2, hw2, hoA2, hoAt2, hfr2⟩ :=
      writeI64LE_spec (64 : I64) (bytesAlloc_congr ((hfr1 _ hso.symm).trans (hfr0 _ hso.symm)).symm hoA)
    rw [hw2, bind_ok]
    obtain ⟨h3, hw3, heA3, heAt3, hfr3⟩ :=
      writeBoolByte_spec false
        (bytesAlloc_congr ((hfr2 _ hoe.symm).trans ((hfr1 _ hse.symm).trans (hfr0 _ hse.symm))).symm heA)
    rw [hw3, bind_ok]
    have hst0 := ccStateAt_update_13 hsAt hr13 hp13
    have hst1 := ccStateAt_update_12 hst0 hr12 hp12
    have hse3 : h3 ctx._s.alloc = h1 ctx._s.alloc := (hfr3 _ hse).trans (hfr2 _ hso)
    refine ⟨h3, rfl, ?_, ?_⟩
    · refine ⟨⟨⟨hsb, hso, hsf, hsi, hse, hbo, hbf, hbi, hbe, hof, hoi, hoe, hfi, hfe, hie⟩,
        bytesAlloc_congr hse3.symm hsA1,
        bytesAlloc_congr ((hfr3 _ hbe).trans ((hfr2 _ hbo).trans ((hfr1 _ hsb.symm).trans (hfr0 _ hsb.symm)))).symm hbA,
        bytesAlloc_congr (hfr3 _ hoe).symm hoA2,
        bytesAlloc_congr ((hfr3 _ hfe).trans ((hfr2 _ hof.symm).trans ((hfr1 _ hsf.symm).trans (hfr0 _ hsf.symm)))).symm hfA,
        bytesAlloc_congr ((hfr3 _ hie).trans ((hfr2 _ hoi.symm).trans ((hfr1 _ hsi.symm).trans (hfr0 _ hsi.symm)))).symm hiA,
        heA3⟩,
        ccStateAt_congr hse3.symm hst1,
        by rw [readI64LE_congr (hfr3 _ hoe)]; exact hoAt2,
        by rw [readBoolByte_congr ((hfr3 _ hfe).trans ((hfr2 _ hof.symm).trans ((hfr1 _ hsf.symm).trans (hfr0 _ hsf.symm))))]; exact hfAt,
        by rw [readBoolByte_congr ((hfr3 _ hie).trans ((hfr2 _ hoi.symm).trans ((hfr1 _ hsi.symm).trans (hfr0 _ hsi.symm))))]; exact hiAt,
        heAt3⟩
    · intro k hks _ hko _ _ hke
      exact (hfr3 k hke).trans ((hfr2 k hko).trans ((hfr1 k hks).trans (hfr0 k hks)))

private theorem i64ToU64_ofInt_toNat (n : Nat) (hn : n < 2 ^ 63) :
    (i64ToU64 (Int64.ofInt n)).toNat = n := by
  unfold i64ToU64
  have h1 : (Int64.ofInt n).toUInt64 = UInt64.ofNat n := by
    apply UInt64.toBitVec_inj.mp
    simp [Int64.ofInt, UInt64.ofNat]
  rw [h1]
  change n % 2 ^ 64 = n
  exact Nat.mod_eq_of_lt (by omega)

private theorem nat_mul_pow32_lt_pow64 {a : Nat} (ha : a < 2 ^ 32) : 2 ^ 32 * a < 2 ^ 64 := by omega

private theorem nat_mul_pow32_add_lt_pow64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    2 ^ 32 * a + b < 2 ^ 64 := by omega

private theorem nat_sub32_eq {j : Nat} (hj : j < 32) : 32 - j = (31 - j) + 1 := by omega

private theorem u64_shl32_or_eq (hi lo : U32) :
    ((UInt32.toUInt64 hi <<< 32) ||| UInt32.toUInt64 lo) = UInt64.ofNat (2 ^ 32 * hi.toNat + lo.toNat) := by
  have h12 := UInt32.toNat_lt lo
  have h13 := UInt32.toNat_lt hi
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (nat_mul_pow32_add_lt_pow64 h13 h12)]
  have hshl : (UInt32.toUInt64 hi <<< 32).toNat = 2 ^ 32 * hi.toNat := by
    rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, show (32 : U64).toNat % 64 = 32 by decide,
        Nat.shiftLeft_eq, Nat.mul_comm]
    exact Nat.mod_eq_of_lt (nat_mul_pow32_lt_pow64 h13)
  rw [UInt64.toNat_or, hshl, UInt32.toNat_toUInt64]
  clear hshl
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or]
  have h2pos : 0 < 2 := by decide
  have hmul : (2 ^ 32 * hi.toNat + lo.toNat).testBit j =
      (if j < 32 then lo.toNat.testBit j else hi.toNat.testBit (j - 32)) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hj : j < 32
    · simp only [hj, ↓reduceIte]
      have hpow : 2 ^ 32 = 2 ^ j * 2 ^ (32 - j) := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hj)]
      have h1 : (2 ^ 32 * hi.toNat + lo.toNat) / 2 ^ j =
          2 ^ (32 - j) * hi.toNat + lo.toNat / 2 ^ j := by
        rw [hpow, Nat.mul_assoc, Nat.mul_add_div (Nat.pow_pos h2pos)]
      rw [h1]
      have heven : 2 ∣ 2 ^ (32 - j) := by
        rw [nat_sub32_eq hj, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      obtain ⟨q, hq⟩ := heven
      rw [hq, Nat.mul_assoc, Nat.mul_add_mod]
    · simp only [hj, ↓reduceIte]
      have hpow : 2 ^ j = 2 ^ 32 * 2 ^ (j - 32) := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hj)]
      rw [hpow, ← Nat.div_div_eq_div_mul,
          Nat.mul_add_div (Nat.pow_pos h2pos), Nat.div_eq_of_lt h12, Nat.add_zero]
  rw [hmul]
  by_cases hj : j < 32
  · have h0 : (2 ^ 32 * hi.toNat).testBit j = false := by
      rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [Nat.not_le_of_lt hj]
    simp [hj, h0]
  · have h0 : lo.toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h12 (Nat.pow_le_pow_right h2pos (Nat.le_of_not_lt hj)))
    rw [Nat.mul_comm (2 ^ 32) hi.toNat, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp [hj, Nat.le_of_not_lt hj, h0]

private theorem u64_shr32_toUInt32_eq (v : U64) :
    (v >>> 32).toUInt32 = UInt32.ofNat (v.toNat / 2 ^ 32) := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, show (32 : U64).toNat % 64 = 32 by decide,
      Nat.shiftRight_eq_div_pow, UInt32.toNat_ofNat']

private theorem nat_ge_of_le_and_ge {a b : Nat} (hle : a ≤ b) (hge : a ≥ b) : a = b :=
  Nat.le_antisymm hle hge

private theorem u64AddCarry_zero (a b : U64) :
    u64AddCarry a b (0 : U64) =
      (UInt64.ofNat (a.toNat + b.toNat),
       if a.toNat + b.toNat ≥ 2 ^ 64 then (1 : U64) else (0 : U64)) := by
  unfold u64AddCarry
  simp only [show (0 : U64).toNat = 0 by rfl, Nat.add_zero]
  have hlt : (UInt64.ofNat (a.toNat + b.toNat)).toNat < 2 ^ 64 := UInt64.toNat_lt (UInt64.ofNat (a.toNat + b.toNat))
  have hge : ¬ ((UInt64.ofNat (a.toNat + b.toNat)).toNat ≥ 2 ^ 64) := Nat.not_le_of_lt hlt
  simp only [hge, decide_false, Bool.or_false, UInt64.ofNat_toNat]
  by_cases hc : a.toNat + b.toNat ≥ 2 ^ 64
  · simp only [hc, decide_true, ↓reduceIte]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem u64_check_limit_ok (a b : U64) (hlim : a.toNat + b.toNat ≤ 2 ^ 64) :
    (((u64AddCarry a b (0 : U64)).2 == (0 : U64)) ||
      ((u64AddCarry a b (0 : U64)).1 == (0 : U64))) = true := by
  rw [u64AddCarry_zero]
  by_cases hge : a.toNat + b.toNat ≥ 2 ^ 64
  · have heq : a.toNat + b.toNat = 2 ^ 64 := Nat.le_antisymm hlim hge
    have hzero : UInt64.ofNat (2 ^ 64) = (0 : U64) :=
      UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_self]; rfl)
    rw [heq, hzero]; simp only [beq_self_eq_true, Bool.or_true]
  · simp only [hge, ↓reduceIte, beq_self_eq_true, Bool.true_or]

private theorem u64_check_limit_fin (a b : U64) (hlim : a.toNat + b.toNat ≤ 2 ^ 64) :
    ((u64AddCarry a b (0 : U64)).2 != (0 : U64)) =
      decide (a.toNat + b.toNat = 2 ^ 64) := by
  rw [u64AddCarry_zero]
  by_cases heq : a.toNat + b.toNat = 2 ^ 64
  · have hge : a.toNat + b.toNat ≥ 2 ^ 64 := Nat.le_of_eq heq.symm
    rw [ite_eq_left_iff.mpr (fun h => absurd hge h), decide_eq_true heq]
    exact bne_iff_ne.mpr (fun h => by have := congrArg UInt64.toNat h; cases this)
  · have hlt : ¬ (a.toNat + b.toNat ≥ 2 ^ 64) := fun h => heq (Nat.le_antisymm hlim h)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), decide_eq_false heq]
    exact bne_self_eq_false (0 : U64)

theorem chacha20_check_counter_limit_spec
    (h : SepHeap) (ctx : _chacha20_Context) (s : ChaChaState)
    (off : I64) (isIetf : Bool) (nrBlocks : Nat)
    (hst : ccCtxState h ctx s off isIetf false)
    (hsmall : nrBlocks < 2 ^ 63)
    (hlim : if isIetf then s.w12.toNat + nrBlocks ≤ 2 ^ 32
            else (stateCtr64 s).toNat + nrBlocks ≤ 2 ^ 64) :
    ∃ h' : SepHeap,
      _chacha20_check_counter_limit h ctx (Int64.ofInt nrBlocks) = .ok h' ∧
      ccCtxState h' ctx s off isIetf
        (if isIetf then decide (s.w12.toNat + nrBlocks = 2 ^ 32)
         else decide ((stateCtr64 s).toNat + nrBlocks = 2 ^ 64)) ∧
      ccCtxFrame ctx h h' := by
  rcases hst with ⟨⟨⟨hsb, hso, hsf, hsi, hse, hbo, hbf, hbi, hbe, hof, hoi, hoe, hfi, hfe, hie⟩,
    hsA, hbA, hoA, hfA, hiA, heA⟩, hsAt, hoAt, hfAt, hiAt, heAt⟩
  have hr12 : readArrU32LE h ctx._s 16 (12 : I64) = .ok s.w12 := hsAt.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr13 : readArrU32LE h ctx._s 16 (13 : I64) = .ok s.w13 := hsAt.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnrN : (i64ToU64 (Int64.ofInt nrBlocks)).toNat = nrBlocks := i64ToU64_ofInt_toNat nrBlocks hsmall
  unfold _chacha20_check_counter_limit
  dsimp only
  rw [hfAt, bind_ok]
  cases isIetf with
  | true =>
    simp only [↓reduceIte] at hlim ⊢
    rw [hr12, bind_ok]
    have hsumN : ((u32ToU64 s.w12) + i64ToU64 (Int64.ofInt nrBlocks)).toNat = s.w12.toNat + nrBlocks := by
      rw [UInt64.toNat_add, hnrN]
      have hw12 : (u32ToU64 s.w12).toNat = s.w12.toNat := by
        unfold u32ToU64; exact UInt32.toNat_toUInt64 s.w12
      rw [hw12]; exact Nat.mod_eq_of_lt (by omega)
    have h232 : ((4294967295 : U64) + (1 : U64)).toNat = 2 ^ 32 := rfl
    have hok : (u32ToU64 s.w12) + i64ToU64 (Int64.ofInt nrBlocks) ≤ (4294967295 : U64) + (1 : U64) :=
      UInt64.le_iff_toNat_le.mpr (by rw [hsumN, h232]; exact hlim)
    have hfin : ((u32ToU64 s.w12) + i64ToU64 (Int64.ofInt nrBlocks) == (4294967295 : U64) + (1 : U64)) =
        decide (s.w12.toNat + nrBlocks = 2 ^ 32) := by
      by_cases heq : s.w12.toNat + nrBlocks = 2 ^ 32
      · have : (u32ToU64 s.w12) + i64ToU64 (Int64.ofInt nrBlocks) = (4294967295 : U64) + (1 : U64) :=
          UInt64.toNat_inj.mp (by rw [hsumN, h232, heq])
        simp [this, heq]
      · have hne : (u32ToU64 s.w12) + i64ToU64 (Int64.ofInt nrBlocks) ≠ (4294967295 : U64) + (1 : U64) := by
          intro h; apply heq; have := congrArg UInt64.toNat h; rw [hsumN, h232] at this; exact this
        rw [beq_false_of_ne hne]; simp [heq]
    simp only [hok, decide_true, hfin, ↓reduceIte, heAt, bind_ok, Bool.not_false]
    obtain ⟨h1, hw1, heA1, heAt1, hfr1⟩ := writeBoolByte_spec (decide (s.w12.toNat + nrBlocks = 2 ^ 32)) heA
    rw [hw1, bind_ok]
    refine ⟨h1, rfl, ?_, ?_⟩
    · refine ⟨⟨⟨hsb, hso, hsf, hsi, hse, hbo, hbf, hbi, hbe, hof, hoi, hoe, hfi, hfe, hie⟩,
        bytesAlloc_congr (hfr1 _ hse).symm hsA,
        bytesAlloc_congr (hfr1 _ hbe).symm hbA,
        bytesAlloc_congr (hfr1 _ hoe).symm hoA,
        bytesAlloc_congr (hfr1 _ hfe).symm hfA,
        bytesAlloc_congr (hfr1 _ hie).symm hiA,
        heA1⟩,
        ccStateAt_congr (hfr1 _ hse).symm hsAt,
        by rw [readI64LE_congr (hfr1 _ hoe)]; exact hoAt,
        by rw [readBoolByte_congr (hfr1 _ hfe)]; exact hfAt,
        by rw [readBoolByte_congr (hfr1 _ hie)]; exact hiAt,
        heAt1⟩
    · intro k _ _ _ _ _ hke; exact hfr1 k hke
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlim ⊢
    rw [hr13, bind_ok]
    have hshl : u64Shl (u32ToU64 s.w13) (32 : U64) = .ok (UInt32.toUInt64 s.w13 <<< 32) := by
      unfold u64Shl u32ToU64; simp
    rw [hshl, bind_ok, hr12, bind_ok]
    have hctr_eq : ((UInt32.toUInt64 s.w13 <<< 32) ||| u32ToU64 s.w12) = stateCtr64 s :=
      u64_shl32_or_eq s.w13 s.w12
    rw [hctr_eq]
    generalize stateCtr64 s = ctr at hlim ⊢
    have hlim' : ctr.toNat + (i64ToU64 (Int64.ofInt nrBlocks)).toNat ≤ 2 ^ 64 := by
      rw [hnrN]; exact hlim
    have hok := u64_check_limit_ok ctr (i64ToU64 (Int64.ofInt nrBlocks)) hlim'
    have hfin := u64_check_limit_fin ctr (i64ToU64 (Int64.ofInt nrBlocks)) hlim'
    generalize u64AddCarry ctr (i64ToU64 (Int64.ofInt nrBlocks)) (0 : U64) = ac at hok hfin ⊢
    obtain ⟨h1, hw1, heA1, heAt1, hfr1⟩ := writeBoolByte_spec (decide (ctr.toNat + nrBlocks = 2 ^ 64)) heA
    refine ⟨h1, ?_, ?_, ?_⟩
    · simp only [hok, hfin, hnrN, ↓reduceIte, heAt, bind_ok, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Pure.pure, hw1]
    · refine ⟨⟨⟨hsb, hso, hsf, hsi, hse, hbo, hbf, hbi, hbe, hof, hoi, hoe, hfi, hfe, hie⟩,
        bytesAlloc_congr (hfr1 _ hse).symm hsA,
        bytesAlloc_congr (hfr1 _ hbe).symm hbA,
        bytesAlloc_congr (hfr1 _ hoe).symm hoA,
        bytesAlloc_congr (hfr1 _ hfe).symm hfA,
        bytesAlloc_congr (hfr1 _ hie).symm hiA,
        heA1⟩,
        ccStateAt_congr (hfr1 _ hse).symm hsAt,
        by rw [readI64LE_congr (hfr1 _ hoe)]; exact hoAt,
        by rw [readBoolByte_congr (hfr1 _ hfe)]; exact hfAt,
        by rw [readBoolByte_congr (hfr1 _ hie)]; exact hiAt,
        heAt1⟩
    · intro k _ _ _ _ _ hke; exact hfr1 k hke

theorem chacha20_reset_spec
    (h : SepHeap) (ctx : _chacha20_Context)
    (halloc : ccCtxAlloc h ctx) :
    ∃ h' : SepHeap,
      _chacha20_reset h ctx = .ok h' ∧
      ccCtxSanitized h' ctx ∧
      ccCtxFrame ctx h h' := by
  rcases halloc with ⟨⟨hsb, hso, hsf, hsi, hse, hbo, hbf, hbi, hbe, hof, hoi, hoe, hfi, hfe, hie⟩,
    hsA, hbA, hoA, hfA, hiA, heA⟩
  unfold _chacha20_reset
  dsimp only
  obtain ⟨h1, hz1, hsA1, hsZ1, hfr1⟩ := zeroBytes_spec hsA (by decide)
  rw [hz1, bind_ok]
  obtain ⟨h2, hz2, hbA2, hbZ2, hfr2⟩ :=
    zeroBytes_spec (bytesAlloc_congr (hfr1 _ hsb.symm).symm hbA) (by decide)
  rw [hz2, bind_ok]
  obtain ⟨h3, hw3, hiA3, hiAt3, hfr3⟩ :=
    writeBoolByte_spec false (bytesAlloc_congr ((hfr2 _ hbi.symm).trans (hfr1 _ hsi.symm)).symm hiA)
  rw [hw3, bind_ok]
  refine ⟨h3, rfl, ?_, ?_⟩
  · refine ⟨⟨⟨hsb, hso, hsf, hsi, hse, hbo, hbf, hbi, hbe, hof, hoi, hoe, hfi, hfe, hie⟩,
      bytesAlloc_congr ((hfr3 _ hsi).trans (hfr2 _ hsb)).symm hsA1,
      bytesAlloc_congr (hfr3 _ hbi).symm hbA2,
      bytesAlloc_congr ((hfr3 _ hoi).trans ((hfr2 _ hbo.symm).trans (hfr1 _ hso.symm))).symm hoA,
      bytesAlloc_congr ((hfr3 _ hfi).trans ((hfr2 _ hbf.symm).trans (hfr1 _ hsf.symm))).symm hfA,
      hiA3,
      bytesAlloc_congr ((hfr3 _ hie.symm).trans ((hfr2 _ hbe.symm).trans (hfr1 _ hse.symm))).symm heA⟩,
      ?_, ?_, hiAt3⟩
    · intro i hi; rw [readArrByte_congr ((hfr3 _ hsi).trans (hfr2 _ hsb))]; exact hsZ1 i hi
    · intro i hi; rw [readArrByte_congr (hfr3 _ hbi)]; exact hbZ2 i hi
  · intro k hks hkb _ _ hki _
    exact (hfr3 k hki).trans ((hfr2 k hkb).trans (hfr1 k hks))

-- ============================================================================
-- Section 4: _chacha20/ref Core Cipher (quarter_round, hchacha20)
-- ============================================================================

theorem ref_quarter_round_spec (a b c d : U32) :
    ref_quarter_round a b c d = .ok (chachaQR a b c d) := rfl

theorem ref_quarter_round_injective (a1 b1 c1 d1 a2 b2 c2 d2 : U32)
    (heq : ref_quarter_round a1 b1 c1 d1 = ref_quarter_round a2 b2 c2 d2) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 := by
  have h1 := CryptoVerified.ChaCha20Proof.quarter_round_left_inv a1 b1 c1 d1
  have h2 := CryptoVerified.ChaCha20Proof.quarter_round_left_inv a2 b2 c2 d2
  have hqr_eq : CryptoVerified.ChaCha20Captured.quarter_round a1 b1 c1 d1 =
      CryptoVerified.ChaCha20Captured.quarter_round a2 b2 c2 d2 := heq
  rw [hqr_eq] at h1
  rw [h1] at h2
  have hinj := Result.ok.inj h2
  exact ⟨congrArg Prod.fst hinj,
         congrArg (fun p => p.2.1) hinj,
         congrArg (fun p => p.2.2.1) hinj,
         congrArg (fun p => p.2.2.2) hinj⟩

private abbrev HChaChaLoopSt :=
  OdinSlice U8 × I64 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32

private theorem hchacha20_loop_spec
    (k : Nat) (fuel : Nat) (dst : OdinSlice U8) (s : ChaChaState)
    (hk : k ≤ 10) (hfuel : k < fuel) :
    whileLoop (ρ := OdinSlice U8) fuel
      (fun (st : HChaChaLoopSt) => pure (decide (st.2.1 > (0 : I64))))
      (fun (st : HChaChaLoopSt) => do
        let (dst, i, x0, x1, x10, x11, x12, x13, x14, x15, x2, x3, x4, x5, x6, x7, x8, x9) := st
        let t1 ← ref_quarter_round x0 x4 x8 x12
        let x0 := t1.1; let x4 := t1.2.1; let x8 := t1.2.2.1; let x12 := t1.2.2.2
        let t2 ← ref_quarter_round x1 x5 x9 x13
        let x1 := t2.1; let x5 := t2.2.1; let x9 := t2.2.2.1; let x13 := t2.2.2.2
        let t3 ← ref_quarter_round x2 x6 x10 x14
        let x2 := t3.1; let x6 := t3.2.1; let x10 := t3.2.2.1; let x14 := t3.2.2.2
        let t4 ← ref_quarter_round x3 x7 x11 x15
        let x3 := t4.1; let x7 := t4.2.1; let x11 := t4.2.2.1; let x15 := t4.2.2.2
        let t5 ← ref_quarter_round x0 x5 x10 x15
        let x0 := t5.1; let x5 := t5.2.1; let x10 := t5.2.2.1; let x15 := t5.2.2.2
        let t6 ← ref_quarter_round x1 x6 x11 x12
        let x1 := t6.1; let x6 := t6.2.1; let x11 := t6.2.2.1; let x12 := t6.2.2.2
        let t7 ← ref_quarter_round x2 x7 x8 x13
        let x2 := t7.1; let x7 := t7.2.1; let x8 := t7.2.2.1; let x13 := t7.2.2.2
        let t8 ← ref_quarter_round x3 x4 x9 x14
        let x3 := t8.1; let x4 := t8.2.1; let x9 := t8.2.2.1; let x14 := t8.2.2.2
        pure (LoopStep.cont (dst, i - (2 : I64), x0, x1, x10, x11, x12, x13, x14, x15, x2, x3, x4, x5, x6, x7, x8, x9)))
      (dst, Int64.ofInt (2 * k : Nat), s.w0, s.w1, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15,
        s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9) =
      let w := chachaRounds k s
      .ok (.done (dst, (0 : I64), w.w0, w.w1, w.w10, w.w11, w.w12, w.w13, w.w14, w.w15,
        w.w2, w.w3, w.w4, w.w5, w.w6, w.w7, w.w8, w.w9)) := by
  induction k generalizing fuel s with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold whileLoop
      simp only [show Int64.ofInt ((2 * 0 : Nat) : Int) = (0 : I64) from rfl,
        show ¬ ((0 : I64) > (0 : I64)) by decide, decide_false]
      rfl
  | succ k' ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold whileLoop
      have hpos : Int64.ofInt ((2 * (k' + 1) : Nat) : Int) > (0 : I64) := by
        apply Int64.lt_iff_toInt_lt.mpr
        rw [int64_toInt_ofInt_of_range (by omega) (by omega)]
        change (0 : Int) < _; omega
      have hsub : Int64.ofInt ((2 * (k' + 1) : Nat) : Int) - (2 : I64) = Int64.ofInt ((2 * k' : Nat) : Int) := by
        apply Int64.toInt_inj.mp
        rw [Int64.toInt_sub, int64_toInt_ofInt_of_range (by omega) (by omega),
            int64_toInt_ofInt_of_range (by omega) (by omega)]
        change Int.bmod (((2 * (k' + 1) : Nat) : Int) - 2) (2 ^ 64) = _
        have hm : (((2 * (k' + 1) : Nat) : Int) - 2) % ((2 ^ 64 : Nat) : Int) = ((2 * k' : Nat) : Int) := by
          have : (((2 * (k' + 1) : Nat) : Int) - 2) = ((2 * k' : Nat) : Int) := by omega
          rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [Int.bmod, hm]; split <;> omega
      simp only [Pure.pure, bind_ok, hpos, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ref_quarter_round_spec, hsub]
      exact ih fuel' (chachaDoubleRound s) (by omega) (by omega)

private theorem sliceStoreU32LE_range (s : OdinSlice U8) (off : Nat) (v : U32)
    (hoff : off + 4 ≤ s.size) (hsmall : s.size < 2 ^ 63) :
    ∃ s' : OdinSlice U8, ∃ hsz : s'.size = s.size,
      sliceStoreU32LE s (Int64.ofInt off) v = .ok s' ∧
      (∀ d : Nat, (hd : d < 4) → s'[off + d]'(by omega) = (u32ToLeBytesList v)[d]'(by simp [u32ToLeBytesList]; omega)) ∧
      (∀ i : Nat, (hi : i < s.size) → (i < off ∨ off + 4 ≤ i) → s'[i]'(by omega) = s[i]'hi) := by
  obtain ⟨s', hsz, hst, hat⟩ := sliceStoreU32LE_spec s off v hoff hsmall
  refine ⟨s', hsz, hst, ?_, ?_⟩
  · intro d hd
    rw [hat (off + d) (by omega)]
    match d with
    | 0 => simp [u32ToLeBytesList]
    | 1 => simp [u32ToLeBytesList]
    | 2 => simp [u32ToLeBytesList]
    | 3 => simp [u32ToLeBytesList]
    | n + 4 => omega
  · intro i hi hout
    rw [hat i hi]
    simp only [show ¬ (i = off) by omega, show ¬ (i = off + 1) by omega,
      show ¬ (i = off + 2) by omega, show ¬ (i = off + 3) by omega, ↓reduceIte]

private theorem store8_u32le_eq (dst : OdinSlice U8) (w0 w1 w2 w3 w4 w5 w6 w7 : U32)
    (hdst : dst.size = 32) :
    (sliceStoreU32LE dst (0 : I64) w0 >>= fun dst =>
     sliceStoreU32LE dst (4 : I64) w1 >>= fun dst =>
     sliceStoreU32LE dst (8 : I64) w2 >>= fun dst =>
     sliceStoreU32LE dst (12 : I64) w3 >>= fun dst =>
     sliceStoreU32LE dst (16 : I64) w4 >>= fun dst =>
     sliceStoreU32LE dst (20 : I64) w5 >>= fun dst =>
     sliceStoreU32LE dst (24 : I64) w6 >>= fun dst =>
     sliceStoreU32LE dst (28 : I64) w7 >>= fun dst =>
     pure dst) =
      .ok (u32ToLeBytesList w0 ++ u32ToLeBytesList w1 ++ u32ToLeBytesList w2 ++ u32ToLeBytesList w3 ++
           u32ToLeBytesList w4 ++ u32ToLeBytesList w5 ++ u32ToLeBytesList w6 ++ u32ToLeBytesList w7).toArray := by
  obtain ⟨d0, hsz0, hs0, hi0, ho0⟩ := sliceStoreU32LE_range dst 0 w0 (by omega) (by omega)
  obtain ⟨d1, hsz1, hs1, hi1, ho1⟩ := sliceStoreU32LE_range d0 4 w1 (by omega) (by omega)
  obtain ⟨d2, hsz2, hs2, hi2, ho2⟩ := sliceStoreU32LE_range d1 8 w2 (by omega) (by omega)
  obtain ⟨d3, hsz3, hs3, hi3, ho3⟩ := sliceStoreU32LE_range d2 12 w3 (by omega) (by omega)
  obtain ⟨d4, hsz4, hs4, hi4, ho4⟩ := sliceStoreU32LE_range d3 16 w4 (by omega) (by omega)
  obtain ⟨d5, hsz5, hs5, hi5, ho5⟩ := sliceStoreU32LE_range d4 20 w5 (by omega) (by omega)
  obtain ⟨d6, hsz6, hs6, hi6, ho6⟩ := sliceStoreU32LE_range d5 24 w6 (by omega) (by omega)
  obtain ⟨d7, hsz7, hs7, hi7, ho7⟩ := sliceStoreU32LE_range d6 28 w7 (by omega) (by omega)
  rw [show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) from rfl, hs0, bind_ok,
      show (4 : I64) = Int64.ofInt ((4 : Nat) : Int) from rfl, hs1, bind_ok,
      show (8 : I64) = Int64.ofInt ((8 : Nat) : Int) from rfl, hs2, bind_ok,
      show (12 : I64) = Int64.ofInt ((12 : Nat) : Int) from rfl, hs3, bind_ok,
      show (16 : I64) = Int64.ofInt ((16 : Nat) : Int) from rfl, hs4, bind_ok,
      show (20 : I64) = Int64.ofInt ((20 : Nat) : Int) from rfl, hs5, bind_ok,
      show (24 : I64) = Int64.ofInt ((24 : Nat) : Int) from rfl, hs6, bind_ok,
      show (28 : I64) = Int64.ofInt ((28 : Nat) : Int) from rfl, hs7, bind_ok]
  apply congrArg Result.ok
  apply Array.ext
  · simp [hsz7, hsz6, hsz5, hsz4, hsz3, hsz2, hsz1, hsz0, hdst, u32ToLeBytesList]
  · intro i h1 h2
    have h32 : i < 32 := by omega
    have hlen4 : ∀ w : U32, (u32ToLeBytesList w).length = 4 := fun _ => rfl
    by_cases c0 : i < 4
    · rw [ho7 i (by omega) (by omega), ho6 i (by omega) (by omega), ho5 i (by omega) (by omega),
          ho4 i (by omega) (by omega), ho3 i (by omega) (by omega), ho2 i (by omega) (by omega),
          ho1 i (by omega) (by omega)]
      have heq := hi0 i c0; simp only [Nat.zero_add] at heq; rw [heq]
      simp only [List.getElem_toArray, List.getElem_append_left, List.length_append, hlen4,
        show i < 4 by omega, show i < 4 + 4 by omega, show i < 4 + 4 + 4 by omega,
        show i < 4 + 4 + 4 + 4 by omega, show i < 4 + 4 + 4 + 4 + 4 by omega,
        show i < 4 + 4 + 4 + 4 + 4 + 4 by omega, show i < 4 + 4 + 4 + 4 + 4 + 4 + 4 by omega]
    · by_cases c1 : i < 8
      · rw [ho7 i (by omega) (by omega), ho6 i (by omega) (by omega), ho5 i (by omega) (by omega),
            ho4 i (by omega) (by omega), ho3 i (by omega) (by omega), ho2 i (by omega) (by omega)]
        have heq := hi1 (i - 4) (by omega)
        rw [show d1[i]'(by omega) = d1[4 + (i - 4)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _, heq]
        simp only [List.getElem_toArray, List.getElem_append_left, List.getElem_append_right, List.length_append, hlen4,
          show 4 ≤ i by omega, show i < 4 + 4 by omega, show i < 4 + 4 + 4 by omega,
          show i < 4 + 4 + 4 + 4 by omega, show i < 4 + 4 + 4 + 4 + 4 by omega,
          show i < 4 + 4 + 4 + 4 + 4 + 4 by omega, show i < 4 + 4 + 4 + 4 + 4 + 4 + 4 by omega]
      · by_cases c2 : i < 12
        · rw [ho7 i (by omega) (by omega), ho6 i (by omega) (by omega), ho5 i (by omega) (by omega),
              ho4 i (by omega) (by omega), ho3 i (by omega) (by omega)]
          have heq := hi2 (i - 8) (by omega)
          rw [show d2[i]'(by omega) = d2[8 + (i - 8)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _, heq]
          simp only [List.getElem_toArray, List.getElem_append_left, List.getElem_append_right, List.length_append, hlen4,
            show 4 + 4 ≤ i by omega, show i < 4 + 4 + 4 by omega,
            show i < 4 + 4 + 4 + 4 by omega, show i < 4 + 4 + 4 + 4 + 4 by omega,
            show i < 4 + 4 + 4 + 4 + 4 + 4 by omega, show i < 4 + 4 + 4 + 4 + 4 + 4 + 4 by omega]
        · by_cases c3 : i < 16
          · rw [ho7 i (by omega) (by omega), ho6 i (by omega) (by omega), ho5 i (by omega) (by omega),
                ho4 i (by omega) (by omega)]
            have heq := hi3 (i - 12) (by omega)
            rw [show d3[i]'(by omega) = d3[12 + (i - 12)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _, heq]
            simp only [List.getElem_toArray, List.getElem_append_left, List.getElem_append_right, List.length_append, hlen4,
              show 4 + 4 + 4 ≤ i by omega, show i < 4 + 4 + 4 + 4 by omega,
              show i < 4 + 4 + 4 + 4 + 4 by omega, show i < 4 + 4 + 4 + 4 + 4 + 4 by omega,
              show i < 4 + 4 + 4 + 4 + 4 + 4 + 4 by omega]
          · by_cases c4 : i < 20
            · rw [ho7 i (by omega) (by omega), ho6 i (by omega) (by omega), ho5 i (by omega) (by omega)]
              have heq := hi4 (i - 16) (by omega)
              rw [show d4[i]'(by omega) = d4[16 + (i - 16)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _, heq]
              simp only [List.getElem_toArray, List.getElem_append_left, List.getElem_append_right, List.length_append, hlen4,
                show 4 + 4 + 4 + 4 ≤ i by omega, show i < 4 + 4 + 4 + 4 + 4 by omega,
                show i < 4 + 4 + 4 + 4 + 4 + 4 by omega, show i < 4 + 4 + 4 + 4 + 4 + 4 + 4 by omega]
            · by_cases c5 : i < 24
              · rw [ho7 i (by omega) (by omega), ho6 i (by omega) (by omega)]
                have heq := hi5 (i - 20) (by omega)
                rw [show d5[i]'(by omega) = d5[20 + (i - 20)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _, heq]
                simp only [List.getElem_toArray, List.getElem_append_left, List.getElem_append_right, List.length_append, hlen4,
                  show 4 + 4 + 4 + 4 + 4 ≤ i by omega, show i < 4 + 4 + 4 + 4 + 4 + 4 by omega,
                  show i < 4 + 4 + 4 + 4 + 4 + 4 + 4 by omega]
              · by_cases c6 : i < 28
                · rw [ho7 i (by omega) (by omega)]
                  have heq := hi6 (i - 24) (by omega)
                  rw [show d6[i]'(by omega) = d6[24 + (i - 24)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _, heq]
                  simp only [List.getElem_toArray, List.getElem_append_left, List.getElem_append_right, List.length_append, hlen4,
                    show 4 + 4 + 4 + 4 + 4 + 4 ≤ i by omega, show i < 4 + 4 + 4 + 4 + 4 + 4 + 4 by omega]
                · have heq := hi7 (i - 28) (by omega)
                  rw [show d7[i]'(by omega) = d7[28 + (i - 28)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _, heq]
                  simp only [List.getElem_toArray, List.getElem_append_right, List.length_append, hlen4,
                    show 4 + 4 + 4 + 4 + 4 + 4 + 4 ≤ i by omega]

theorem ref_hchacha20_spec
    (fuel : Nat) (dst key iv : OdinSlice U8)
    (hdst : dst.size = 32) (hkey : key.size = 32) (hiv : iv.size = 16)
    (hfuel : 10 < fuel) :
    ref_hchacha20 fuel dst key iv = .ok (hchacha20Spec key iv) := by
  unfold ref_hchacha20
  dsimp only
  have hsub_k : ∀ lo hi : Nat, lo ≤ hi → hi ≤ 32 →
      sliceSub key (Int64.ofInt lo) (Int64.ofInt hi) = .ok (key.extract lo hi) :=
    fun lo hi h1 h2 => sliceSub_of_bounds key lo hi h1 (by omega) (by omega)
  have hsub_i : ∀ lo hi : Nat, lo ≤ hi → hi ≤ 16 →
      sliceSub iv (Int64.ofInt lo) (Int64.ofInt hi) = .ok (iv.extract lo hi) :=
    fun lo hi h1 h2 => sliceSub_of_bounds iv lo hi h1 (by omega) (by omega)
  rw [show sliceSub key (0 : I64) (4 : I64) = .ok (key.extract 0 4) from hsub_k 0 4 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 0 4 rfl (by omega), bind_ok,
      show sliceSub key (4 : I64) (8 : I64) = .ok (key.extract 4 8) from hsub_k 4 8 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 4 8 rfl (by omega), bind_ok,
      show sliceSub key (8 : I64) (12 : I64) = .ok (key.extract 8 12) from hsub_k 8 12 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 8 12 rfl (by omega), bind_ok,
      show sliceSub key (12 : I64) (16 : I64) = .ok (key.extract 12 16) from hsub_k 12 16 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 12 16 rfl (by omega), bind_ok,
      show sliceSub key (16 : I64) (20 : I64) = .ok (key.extract 16 20) from hsub_k 16 20 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 16 20 rfl (by omega), bind_ok,
      show sliceSub key (20 : I64) (24 : I64) = .ok (key.extract 20 24) from hsub_k 20 24 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 20 24 rfl (by omega), bind_ok,
      show sliceSub key (24 : I64) (28 : I64) = .ok (key.extract 24 28) from hsub_k 24 28 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 24 28 rfl (by omega), bind_ok,
      show sliceSub key (28 : I64) (32 : I64) = .ok (key.extract 28 32) from hsub_k 28 32 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq key 28 32 rfl (by omega), bind_ok,
      show sliceSub iv (0 : I64) (4 : I64) = .ok (iv.extract 0 4) from hsub_i 0 4 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq iv 0 4 rfl (by omega), bind_ok,
      show sliceSub iv (4 : I64) (8 : I64) = .ok (iv.extract 4 8) from hsub_i 4 8 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq iv 4 8 rfl (by omega), bind_ok,
      show sliceSub iv (8 : I64) (12 : I64) = .ok (iv.extract 8 12) from hsub_i 8 12 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq iv 8 12 rfl (by omega), bind_ok,
      show sliceSub iv (12 : I64) (16 : I64) = .ok (iv.extract 12 16) from hsub_i 12 16 (by decide) (by decide), bind_ok,
      sliceLoadU32LE_extract_eq iv 12 16 rfl (by omega), bind_ok]
  let s0 : ChaChaState :=
    ⟨(0x61707865 : U32), (0x3320646e : U32), (0x79622d32 : U32), (0x6b206574 : U32),
     getU32LE key 0, getU32LE key 4, getU32LE key 8, getU32LE key 12,
     getU32LE key 16, getU32LE key 20, getU32LE key 24, getU32LE key 28,
     getU32LE iv 0, getU32LE iv 4, getU32LE iv 8, getU32LE iv 12⟩
  have hlp := hchacha20_loop_spec 10 fuel dst s0 (Nat.le_refl 10) hfuel
  have hlp' : whileLoop (ρ := OdinSlice U8) fuel _ _ (dst, (20 : I64), s0.w0, s0.w1, s0.w10, s0.w11, s0.w12, s0.w13,
      s0.w14, s0.w15, s0.w2, s0.w3, s0.w4, s0.w5, s0.w6, s0.w7, s0.w8, s0.w9) = _ := hlp
  rw [hlp', bind_ok]
  dsimp only
  exact store8_u32le_eq dst (chachaRounds 10 s0).w0 (chachaRounds 10 s0).w1
    (chachaRounds 10 s0).w2 (chachaRounds 10 s0).w3
    (chachaRounds 10 s0).w12 (chachaRounds 10 s0).w13
    (chachaRounds 10 s0).w14 (chachaRounds 10 s0).w15 hdst

-- ============================================================================
-- Section 4b: _chacha20/ref Stream Blocks (Hoisted Column Round + Multi-Block)
-- ============================================================================

private theorem int64_ofInt_add (a b : Nat) (h : a + b < 2 ^ 63) :
    Int64.ofInt a + Int64.ofInt b = Int64.ofInt ((a + b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_add, int64_toInt_ofInt_of_range (by omega) (by omega),
      int64_toInt_ofInt_of_range (by omega) (by omega),
      int64_toInt_ofInt_of_range (by omega) (by omega)]
  change Int.bmod ((a : Int) + (b : Int)) (2 ^ 64) = _
  have hm : ((a : Int) + (b : Int)) % ((2 ^ 64 : Nat) : Int) = ((a + b : Nat) : Int) := by
    have : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by omega
    rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [Int.bmod, hm]; split <;> omega

private theorem u32ToLeBytesList_length (w : U32) : (u32ToLeBytesList w).length = 4 := rfl

private theorem stateToBytes64List_length (s : ChaChaState) : (stateToBytes64List s).length = 64 := by
  unfold stateToBytes64List
  simp [u32ToLeBytesList_length]

private theorem xorBytesList_length (a b : List U8) : (xorBytesList a b).length = min a.length b.length := by
  induction a generalizing b with
  | nil => simp [xorBytesList]
  | cons x xs ih =>
    cases b with
    | nil => simp [xorBytesList]
    | cons y ys => simp [xorBytesList, ih]

private theorem xorBytesList_getElem (a b : List U8) (i : Nat) (ha : i < a.length) (hb : i < b.length) :
    (xorBytesList a b)[i]'(by rw [xorBytesList_length]; omega) = (a[i]'ha) ^^^ (b[i]'hb) := by
  induction a generalizing b i with
  | nil => simp at ha
  | cons x xs ih =>
    cases b with
    | nil => simp at hb
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ j => exact ih ys j (by simp at ha; omega) (by simp at hb; omega)

private theorem xorBytesList_append (a1 a2 b1 b2 : List U8) (hlen : a1.length = b1.length) :
    xorBytesList (a1 ++ a2) (b1 ++ b2) = xorBytesList a1 b1 ++ xorBytesList a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
    cases b1 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b1 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, xorBytesList]
      rw [ih ys (by simp at hlen; omega)]

private theorem u32_xor_byte_eq (b0 b1 b2 b3 : U8) (w : U32) (d : Nat) (hd : d < 4) :
    let u := UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)
    ((u ^^^ w) >>> UInt32.ofNat (8 * d) &&& 0xFF).toUInt8 =
      (match d with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) ^^^ ((w >>> UInt32.ofNat (8 * d) &&& 0xFF).toUInt8) := by
  intro u
  have hu_byte : (u >>> UInt32.ofNat (8 * d) &&& 0xFF).toUInt8 =
      (match d with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) := by
    have hlt0 := UInt8.toNat_lt b0; have hlt1 := UInt8.toNat_lt b1
    have hlt2 := UInt8.toNat_lt b2; have hlt3 := UInt8.toNat_lt b3
    have hu_nat : u.toNat = b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
      change (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) % 2 ^ 32 = _
      exact Nat.mod_eq_of_lt (by omega)
    apply UInt8.toNat_inj.mp
    have h1 := unpackU32LEByte_toNat u d hd
    unfold unpackU32LEByte at h1
    rw [h1, hu_nat]
    match d with
    | 0 => simp; omega
    | 1 => simp; omega
    | 2 => simp; omega
    | 3 => simp; omega
    | n + 4 => omega
  rw [← hu_byte]
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  have hs : (UInt32.ofNat (8 * d)).toNat % 32 = 8 * d := by
    change (8 * d % 2 ^ 32) % 32 = 8 * d; omega
  have h255 : (0xFF : U32).toNat = 255 := rfl
  simp only [UInt8.toNat_xor, UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
    UInt32.toNat_xor, hs, h255, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hj : j < 8
  · simp only [hj, decide_true, Bool.true_and]
    cases u.toNat.testBit (8 * d + j) <;> cases w.toNat.testBit (8 * d + j) <;> cases Nat.testBit 255 j <;> rfl
  · simp [hj]

private theorem u32ToLeBytesList_xor_getU32LE (src : OdinSlice U8) (off : Nat) (w : U32)
    (hoff : off + 4 ≤ src.size) (d : Nat) (hd : d < 4) :
    (u32ToLeBytesList (getU32LE src off ^^^ w))[d]'(by rw [u32ToLeBytesList_length]; exact hd) =
      (src[off + d]'(by omega)) ^^^ ((u32ToLeBytesList w)[d]'(by rw [u32ToLeBytesList_length]; exact hd)) := by
  unfold getU32LE
  simp only [show off < src.size by omega, show off + 1 < src.size by omega,
    show off + 2 < src.size by omega, show off + 3 < src.size by omega, ↓reduceDIte]
  have h := u32_xor_byte_eq (src[off]'(by omega)) (src[off + 1]'(by omega))
    (src[off + 2]'(by omega)) (src[off + 3]'(by omega)) w d hd
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simpa [u32ToLeBytesList] using h

private theorem store4_u32le_spec (dst : OdinSlice U8) (off : Nat) (w0 w1 w2 w3 : U32)
    (hoff : off + 16 ≤ dst.size) (hsmall : dst.size < 2 ^ 63) :
    ∃ dst' : OdinSlice U8, ∃ hsz : dst'.size = dst.size,
      (∀ {β : Type} (k : OdinSlice U8 → Result β),
        (sliceStoreU32LE dst (Int64.ofInt off) w0 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt (off + 4 : Nat)) w1 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt (off + 8 : Nat)) w2 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt (off + 12 : Nat)) w3 >>= k) = k dst') ∧
      (∀ d : Nat, (hd : d < 16) →
        dst'[off + d]'(by omega) =
          (u32ToLeBytesList w0 ++ u32ToLeBytesList w1 ++ u32ToLeBytesList w2 ++ u32ToLeBytesList w3)[d]'(by
            simp [u32ToLeBytesList_length]; omega)) ∧
      (∀ i : Nat, (hi : i < dst.size) → (i < off ∨ off + 16 ≤ i) → dst'[i]'(by omega) = dst[i]'hi) := by
  obtain ⟨d0, hsz0, hs0, hi0, ho0⟩ := sliceStoreU32LE_range dst off w0 (by omega) hsmall
  obtain ⟨d1, hsz1, hs1, hi1, ho1⟩ := sliceStoreU32LE_range d0 (off + 4) w1 (by omega) (by omega)
  obtain ⟨d2, hsz2, hs2, hi2, ho2⟩ := sliceStoreU32LE_range d1 (off + 8) w2 (by omega) (by omega)
  obtain ⟨d3, hsz3, hs3, hi3, ho3⟩ := sliceStoreU32LE_range d2 (off + 12) w3 (by omega) (by omega)
  refine ⟨d3, by omega, fun k => by rw [hs0, bind_ok, hs1, bind_ok, hs2, bind_ok, hs3, bind_ok], ?_, ?_⟩
  · intro d hd
    have hlen4 : ∀ w : U32, (u32ToLeBytesList w).length = 4 := fun _ => rfl
    by_cases c0 : d < 4
    · rw [ho3 (off + d) (by omega) (by omega), ho2 (off + d) (by omega) (by omega),
          ho1 (off + d) (by omega) (by omega), hi0 d c0]
      simp only [List.getElem_append_left, List.length_append, hlen4,
        show d < 4 by omega, show d < 4 + 4 by omega, show d < 4 + 4 + 4 by omega]
    · by_cases c1 : d < 8
      · rw [ho3 (off + d) (by omega) (by omega), ho2 (off + d) (by omega) (by omega)]
        rw [show d1[off + d]'(by omega) = d1[(off + 4) + (d - 4)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _,
            hi1 (d - 4) (by omega)]
        simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen4,
          show 4 ≤ d by omega, show d < 4 + 4 by omega, show d < 4 + 4 + 4 by omega]
      · by_cases c2 : d < 12
        · rw [ho3 (off + d) (by omega) (by omega)]
          rw [show d2[off + d]'(by omega) = d2[(off + 8) + (d - 8)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _,
              hi2 (d - 8) (by omega)]
          simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen4,
            show 4 + 4 ≤ d by omega, show d < 4 + 4 + 4 by omega]
        · rw [show d3[off + d]'(by omega) = d3[(off + 12) + (d - 12)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _,
              hi3 (d - 12) (by omega)]
          simp only [List.getElem_append_right, List.length_append, hlen4,
            show 4 + 4 + 4 ≤ d by omega]
  · intro i hi hout
    rw [ho3 i (by omega) (by omega), ho2 i (by omega) (by omega),
        ho1 i (by omega) (by omega), ho0 i hi (by omega)]

private theorem store16_u32le_spec (dst : OdinSlice U8) (off : Nat) (w : ChaChaState)
    (hoff : off + 64 ≤ dst.size) (hsmall : dst.size < 2 ^ 63) :
    ∃ dst' : OdinSlice U8, ∃ hsz : dst'.size = dst.size,
      (∀ {β : Type} (k : OdinSlice U8 → Result β),
        (sliceStoreU32LE dst (Int64.ofInt off + 0) w.w0 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 4) w.w1 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 8) w.w2 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 12) w.w3 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 16) w.w4 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 20) w.w5 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 24) w.w6 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 28) w.w7 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 32) w.w8 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 36) w.w9 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 40) w.w10 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 44) w.w11 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 48) w.w12 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 52) w.w13 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 56) w.w14 >>= fun dst =>
         sliceStoreU32LE dst (Int64.ofInt off + 60) w.w15 >>= k) = k dst') ∧
      (∀ d : Nat, (hd : d < 64) →
        dst'[off + d]'(by omega) = (stateToBytes64List w)[d]'(by rw [stateToBytes64List_length]; exact hd)) ∧
      (∀ i : Nat, (hi : i < dst.size) → (i < off ∨ off + 64 ≤ i) → dst'[i]'(by omega) = dst[i]'hi) := by
  have hadd : ∀ c : Nat, c ≤ 60 → Int64.ofInt off + Int64.ofInt c = Int64.ofInt ((off + c : Nat) : Int) :=
    fun c hc => int64_ofInt_add off c (by omega)
  obtain ⟨q0, hsz0, hq0, hi0, ho0⟩ := store4_u32le_spec dst off w.w0 w.w1 w.w2 w.w3 (by omega) hsmall
  obtain ⟨q1, hsz1, hq1, hi1, ho1⟩ := store4_u32le_spec q0 (off + 16) w.w4 w.w5 w.w6 w.w7 (by omega) (by omega)
  obtain ⟨q2, hsz2, hq2, hi2, ho2⟩ := store4_u32le_spec q1 (off + 32) w.w8 w.w9 w.w10 w.w11 (by omega) (by omega)
  obtain ⟨q3, hsz3, hq3, hi3, ho3⟩ := store4_u32le_spec q2 (off + 48) w.w12 w.w13 w.w14 w.w15 (by omega) (by omega)
  refine ⟨q3, by omega, ?_, ?_, ?_⟩
  · intro β k
    rw [show Int64.ofInt off + (0 : I64) = Int64.ofInt off from by simp,
        show Int64.ofInt off + (4 : I64) = Int64.ofInt ((off + 4 : Nat) : Int) from hadd 4 (by decide),
        show Int64.ofInt off + (8 : I64) = Int64.ofInt ((off + 8 : Nat) : Int) from hadd 8 (by decide),
        show Int64.ofInt off + (12 : I64) = Int64.ofInt ((off + 12 : Nat) : Int) from hadd 12 (by decide),
        show Int64.ofInt off + (16 : I64) = Int64.ofInt ((off + 16 : Nat) : Int) from hadd 16 (by decide),
        show Int64.ofInt off + (20 : I64) = Int64.ofInt (((off + 16) + 4 : Nat) : Int) from by
          simp [Nat.add_assoc],
        show Int64.ofInt off + (24 : I64) = Int64.ofInt (((off + 16) + 8 : Nat) : Int) from by
          simp [Nat.add_assoc],
        show Int64.ofInt off + (28 : I64) = Int64.ofInt (((off + 16) + 12 : Nat) : Int) from by
          simp [Nat.add_assoc],
        show Int64.ofInt off + (32 : I64) = Int64.ofInt ((off + 32 : Nat) : Int) from hadd 32 (by decide),
        show Int64.ofInt off + (36 : I64) = Int64.ofInt (((off + 32) + 4 : Nat) : Int) from by
          simp [Nat.add_assoc],
        show Int64.ofInt off + (40 : I64) = Int64.ofInt (((off + 32) + 8 : Nat) : Int) from by
          simp [Nat.add_assoc],
        show Int64.ofInt off + (44 : I64) = Int64.ofInt (((off + 32) + 12 : Nat) : Int) from by
          simp [Nat.add_assoc],
        show Int64.ofInt off + (48 : I64) = Int64.ofInt ((off + 48 : Nat) : Int) from hadd 48 (by decide),
        show Int64.ofInt off + (52 : I64) = Int64.ofInt (((off + 48) + 4 : Nat) : Int) from by
          simp [Nat.add_assoc],
        show Int64.ofInt off + (56 : I64) = Int64.ofInt (((off + 48) + 8 : Nat) : Int) from by
          simp [Nat.add_assoc],
        show Int64.ofInt off + (60 : I64) = Int64.ofInt (((off + 48) + 12 : Nat) : Int) from by
          simp [Nat.add_assoc]]
    rw [hq0, hq1, hq2, hq3]
  · intro d hd
    have hsplit : stateToBytes64List w =
        (u32ToLeBytesList w.w0 ++ u32ToLeBytesList w.w1 ++ u32ToLeBytesList w.w2 ++ u32ToLeBytesList w.w3) ++
        (u32ToLeBytesList w.w4 ++ u32ToLeBytesList w.w5 ++ u32ToLeBytesList w.w6 ++ u32ToLeBytesList w.w7) ++
        (u32ToLeBytesList w.w8 ++ u32ToLeBytesList w.w9 ++ u32ToLeBytesList w.w10 ++ u32ToLeBytesList w.w11) ++
        (u32ToLeBytesList w.w12 ++ u32ToLeBytesList w.w13 ++ u32ToLeBytesList w.w14 ++ u32ToLeBytesList w.w15) := by
      unfold stateToBytes64List; simp [List.append_assoc]
    by_cases c0 : d < 16
    · rw [ho3 (off + d) (by omega) (by omega), ho2 (off + d) (by omega) (by omega),
          ho1 (off + d) (by omega) (by omega), hi0 d c0]
      simp only [hsplit, List.getElem_append_left, List.length_append, u32ToLeBytesList_length,
        show d < 4 + 4 + 4 + 4 by omega, show d < 4 + 4 + 4 + 4 + (4 + 4 + 4 + 4) by omega,
        show d < 4 + 4 + 4 + 4 + (4 + 4 + 4 + 4) + (4 + 4 + 4 + 4) by omega]
    · by_cases c1 : d < 32
      · rw [ho3 (off + d) (by omega) (by omega), ho2 (off + d) (by omega) (by omega)]
        rw [show q1[off + d]'(by omega) = q1[(off + 16) + (d - 16)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _,
            hi1 (d - 16) (by omega)]
        simp only [hsplit, List.getElem_append_left, List.getElem_append_right, List.length_append,
          u32ToLeBytesList_length, show 4 + 4 + 4 + 4 ≤ d by omega,
          show d < 4 + 4 + 4 + 4 + (4 + 4 + 4 + 4) by omega,
          show d < 4 + 4 + 4 + 4 + (4 + 4 + 4 + 4) + (4 + 4 + 4 + 4) by omega]
      · by_cases c2 : d < 48
        · rw [ho3 (off + d) (by omega) (by omega)]
          rw [show q2[off + d]'(by omega) = q2[(off + 32) + (d - 32)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _,
              hi2 (d - 32) (by omega)]
          simp only [hsplit, List.getElem_append_left, List.getElem_append_right, List.length_append,
            u32ToLeBytesList_length, show 4 + 4 + 4 + 4 + (4 + 4 + 4 + 4) ≤ d by omega,
            show d < 4 + 4 + 4 + 4 + (4 + 4 + 4 + 4) + (4 + 4 + 4 + 4) by omega]
        · rw [show q3[off + d]'(by omega) = q3[(off + 48) + (d - 48)]'(by omega) from array_getElem_eq_of_index_eq (by omega) _ _,
              hi3 (d - 48) (by omega)]
          simp only [hsplit, List.getElem_append_right, List.length_append, u32ToLeBytesList_length,
            show 4 + 4 + 4 + 4 + (4 + 4 + 4 + 4) + (4 + 4 + 4 + 4) ≤ d by omega]
  · intro i hi hout
    rw [ho3 i (by omega) (by omega), ho2 i (by omega) (by omega),
        ho1 i (by omega) (by omega), ho0 i hi (by omega)]

private theorem stateToBytes64List_xor_src (src : OdinSlice U8) (w : ChaChaState)
    (hsrc : 64 ≤ src.size) (d : Nat) (hd : d < 64) :
    let wx : ChaChaState :=
      ⟨getU32LE src 0 ^^^ w.w0, getU32LE src 4 ^^^ w.w1, getU32LE src 8 ^^^ w.w2, getU32LE src 12 ^^^ w.w3,
       getU32LE src 16 ^^^ w.w4, getU32LE src 20 ^^^ w.w5, getU32LE src 24 ^^^ w.w6, getU32LE src 28 ^^^ w.w7,
       getU32LE src 32 ^^^ w.w8, getU32LE src 36 ^^^ w.w9, getU32LE src 40 ^^^ w.w10, getU32LE src 44 ^^^ w.w11,
       getU32LE src 48 ^^^ w.w12, getU32LE src 52 ^^^ w.w13, getU32LE src 56 ^^^ w.w14, getU32LE src 60 ^^^ w.w15⟩
    (stateToBytes64List wx)[d]'(by rw [stateToBytes64List_length]; exact hd) =
      (src[d]'(by omega)) ^^^ ((stateToBytes64List w)[d]'(by rw [stateToBytes64List_length]; exact hd)) := by
  intro wx
  have h4 : ∀ (off : Nat) (u : U32) (hoff : off + 4 ≤ src.size) (j : Nat) (hj : j < 4),
      (u32ToLeBytesList (getU32LE src off ^^^ u))[j]'(by rw [u32ToLeBytesList_length]; exact hj) =
        (src[off + j]'(by omega)) ^^^ ((u32ToLeBytesList u)[j]'(by rw [u32ToLeBytesList_length]; exact hj)) :=
    fun off u hoff j hj => u32ToLeBytesList_xor_getU32LE src off u hoff j hj
  unfold stateToBytes64List
  have hlen : ∀ u : U32, (u32ToLeBytesList u).length = 4 := fun _ => rfl
  have hword : ∀ (k : Nat) (hk : k < 16), d / 4 = k →
      ((u32ToLeBytesList wx.w0 ++ u32ToLeBytesList wx.w1 ++ u32ToLeBytesList wx.w2 ++ u32ToLeBytesList wx.w3 ++
        u32ToLeBytesList wx.w4 ++ u32ToLeBytesList wx.w5 ++ u32ToLeBytesList wx.w6 ++ u32ToLeBytesList wx.w7 ++
        u32ToLeBytesList wx.w8 ++ u32ToLeBytesList wx.w9 ++ u32ToLeBytesList wx.w10 ++ u32ToLeBytesList wx.w11 ++
        u32ToLeBytesList wx.w12 ++ u32ToLeBytesList wx.w13 ++ u32ToLeBytesList wx.w14 ++ u32ToLeBytesList wx.w15)[d]'(by simp [hlen]; omega)) =
      (src[d]'(by omega)) ^^^
      ((u32ToLeBytesList w.w0 ++ u32ToLeBytesList w.w1 ++ u32ToLeBytesList w.w2 ++ u32ToLeBytesList w.w3 ++
        u32ToLeBytesList w.w4 ++ u32ToLeBytesList w.w5 ++ u32ToLeBytesList w.w6 ++ u32ToLeBytesList w.w7 ++
        u32ToLeBytesList w.w8 ++ u32ToLeBytesList w.w9 ++ u32ToLeBytesList w.w10 ++ u32ToLeBytesList w.w11 ++
        u32ToLeBytesList w.w12 ++ u32ToLeBytesList w.w13 ++ u32ToLeBytesList w.w14 ++ u32ToLeBytesList w.w15)[d]'(by simp [hlen]; omega)) := by
    intro k hk hdiv
    match k with
    | 0 => simp only [List.getElem_append_left, List.length_append, hlen, show d < 4 by omega, show d < 8 by omega, show d < 12 by omega, show d < 16 by omega, show d < 20 by omega, show d < 24 by omega, show d < 28 by omega, show d < 32 by omega, show d < 36 by omega, show d < 40 by omega, show d < 44 by omega, show d < 48 by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx] using h4 0 w.w0 (by omega) d (by omega)
    | 1 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 4 ≤ d by omega, show d < 8 by omega, show d < 12 by omega, show d < 16 by omega, show d < 20 by omega, show d < 24 by omega, show d < 28 by omega, show d < 32 by omega, show d < 36 by omega, show d < 40 by omega, show d < 44 by omega, show d < 48 by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 4 + (d - 4) = d by omega] using h4 4 w.w1 (by omega) (d - 4) (by omega)
    | 2 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 8 ≤ d by omega, show d < 12 by omega, show d < 16 by omega, show d < 20 by omega, show d < 24 by omega, show d < 28 by omega, show d < 32 by omega, show d < 36 by omega, show d < 40 by omega, show d < 44 by omega, show d < 48 by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 8 + (d - 8) = d by omega] using h4 8 w.w2 (by omega) (d - 8) (by omega)
    | 3 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 12 ≤ d by omega, show d < 16 by omega, show d < 20 by omega, show d < 24 by omega, show d < 28 by omega, show d < 32 by omega, show d < 36 by omega, show d < 40 by omega, show d < 44 by omega, show d < 48 by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 12 + (d - 12) = d by omega] using h4 12 w.w3 (by omega) (d - 12) (by omega)
    | 4 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 16 ≤ d by omega, show d < 20 by omega, show d < 24 by omega, show d < 28 by omega, show d < 32 by omega, show d < 36 by omega, show d < 40 by omega, show d < 44 by omega, show d < 48 by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 16 + (d - 16) = d by omega] using h4 16 w.w4 (by omega) (d - 16) (by omega)
    | 5 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 20 ≤ d by omega, show d < 24 by omega, show d < 28 by omega, show d < 32 by omega, show d < 36 by omega, show d < 40 by omega, show d < 44 by omega, show d < 48 by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 20 + (d - 20) = d by omega] using h4 20 w.w5 (by omega) (d - 20) (by omega)
    | 6 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 24 ≤ d by omega, show d < 28 by omega, show d < 32 by omega, show d < 36 by omega, show d < 40 by omega, show d < 44 by omega, show d < 48 by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 24 + (d - 24) = d by omega] using h4 24 w.w6 (by omega) (d - 24) (by omega)
    | 7 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 28 ≤ d by omega, show d < 32 by omega, show d < 36 by omega, show d < 40 by omega, show d < 44 by omega, show d < 48 by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 28 + (d - 28) = d by omega] using h4 28 w.w7 (by omega) (d - 28) (by omega)
    | 8 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 32 ≤ d by omega, show d < 36 by omega, show d < 40 by omega, show d < 44 by omega, show d < 48 by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 32 + (d - 32) = d by omega] using h4 32 w.w8 (by omega) (d - 32) (by omega)
    | 9 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 36 ≤ d by omega, show d < 40 by omega, show d < 44 by omega, show d < 48 by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 36 + (d - 36) = d by omega] using h4 36 w.w9 (by omega) (d - 36) (by omega)
    | 10 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 40 ≤ d by omega, show d < 44 by omega, show d < 48 by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 40 + (d - 40) = d by omega] using h4 40 w.w10 (by omega) (d - 40) (by omega)
    | 11 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 44 ≤ d by omega, show d < 48 by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 44 + (d - 44) = d by omega] using h4 44 w.w11 (by omega) (d - 44) (by omega)
    | 12 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 48 ≤ d by omega, show d < 52 by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 48 + (d - 48) = d by omega] using h4 48 w.w12 (by omega) (d - 48) (by omega)
    | 13 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 52 ≤ d by omega, show d < 56 by omega, show d < 60 by omega]; simpa [wx, show 52 + (d - 52) = d by omega] using h4 52 w.w13 (by omega) (d - 52) (by omega)
    | 14 => simp only [List.getElem_append_left, List.getElem_append_right, List.length_append, hlen, show 56 ≤ d by omega, show d < 60 by omega]; simpa [wx, show 56 + (d - 56) = d by omega] using h4 56 w.w14 (by omega) (d - 56) (by omega)
    | 15 => simp only [List.getElem_append_right, List.length_append, hlen, show 60 ≤ d by omega]; simpa [wx, show 60 + (d - 60) = d by omega] using h4 60 w.w15 (by omega) (d - 60) (by omega)
    | n + 16 => omega
  exact hword (d / 4) (by omega) rfl

private abbrev StreamInnerSt :=
  OdinSlice U8 × I64 × SepHeap × I64 × I64 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × Option (OdinSlice U8) × Ptr × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32

private theorem stream_blocks_inner_loop_spec
    (k : Nat) (fuel : Nat) (dst : OdinSlice U8) (dstOff : I64) (h : SepHeap) (n : I64)
    (p0 p1 p10 p11 p12 p13 p14 p15 p2 p3 p4 p5 p6 p7 p8 p9 : U32)
    (src : Option (OdinSlice U8)) (x : Ptr) (s : ChaChaState)
    (hk : k ≤ 9) (hfuel : k < fuel) :
    whileLoop (ρ := OdinSlice U8 × SepHeap) fuel
      (fun (st : StreamInnerSt) => pure (decide (st.2.2.2.1 > (0 : I64))))
      (fun (st : StreamInnerSt) => do
        let (dst, dst__off, h, i, n, p0, p1, p10, p11, p12, p13, p14, p15, p2, p3, p4, p5, p6, p7, p8, p9, src, x,
          x0, x1, x10, x11, x12, x13, x14, x15, x2, x3, x4, x5, x6, x7, x8, x9) := st
        let t1 ← ref_quarter_round x0 x4 x8 x12
        let x0 := t1.1; let x4 := t1.2.1; let x8 := t1.2.2.1; let x12 := t1.2.2.2
        let t2 ← ref_quarter_round x1 x5 x9 x13
        let x1 := t2.1; let x5 := t2.2.1; let x9 := t2.2.2.1; let x13 := t2.2.2.2
        let t3 ← ref_quarter_round x2 x6 x10 x14
        let x2 := t3.1; let x6 := t3.2.1; let x10 := t3.2.2.1; let x14 := t3.2.2.2
        let t4 ← ref_quarter_round x3 x7 x11 x15
        let x3 := t4.1; let x7 := t4.2.1; let x11 := t4.2.2.1; let x15 := t4.2.2.2
        let t5 ← ref_quarter_round x0 x5 x10 x15
        let x0 := t5.1; let x5 := t5.2.1; let x10 := t5.2.2.1; let x15 := t5.2.2.2
        let t6 ← ref_quarter_round x1 x6 x11 x12
        let x1 := t6.1; let x6 := t6.2.1; let x11 := t6.2.2.1; let x12 := t6.2.2.2
        let t7 ← ref_quarter_round x2 x7 x8 x13
        let x2 := t7.1; let x7 := t7.2.1; let x8 := t7.2.2.1; let x13 := t7.2.2.2
        let t8 ← ref_quarter_round x3 x4 x9 x14
        let x3 := t8.1; let x4 := t8.2.1; let x9 := t8.2.2.1; let x14 := t8.2.2.2
        pure (LoopStep.cont (dst, dst__off, h, i - (2 : I64), n, p0, p1, p10, p11, p12, p13, p14, p15,
          p2, p3, p4, p5, p6, p7, p8, p9, src, x, x0, x1, x10, x11, x12, x13, x14, x15, x2, x3, x4, x5, x6, x7, x8, x9)))
      (dst, dstOff, h, Int64.ofInt (2 * k : Nat), n, p0, p1, p10, p11, p12, p13, p14, p15,
        p2, p3, p4, p5, p6, p7, p8, p9, src, x, s.w0, s.w1, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15,
        s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9) =
      let w := chachaRounds k s
      .ok (.done (dst, dstOff, h, (0 : I64), n, p0, p1, p10, p11, p12, p13, p14, p15,
        p2, p3, p4, p5, p6, p7, p8, p9, src, x, w.w0, w.w1, w.w10, w.w11, w.w12, w.w13, w.w14, w.w15,
        w.w2, w.w3, w.w4, w.w5, w.w6, w.w7, w.w8, w.w9)) := by
  induction k generalizing fuel s with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold whileLoop
      simp only [Pure.pure, bind_ok, show Int64.ofInt ((2 * 0 : Nat) : Int) = (0 : I64) from rfl,
        show ¬ ((0 : I64) > (0 : I64)) by decide, decide_false, Bool.not_false, ↓reduceIte]
      rfl
  | succ k' ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold whileLoop
      have hpos : Int64.ofInt ((2 * (k' + 1) : Nat) : Int) > (0 : I64) := by
        apply Int64.lt_iff_toInt_lt.mpr
        rw [int64_toInt_ofInt_of_range (by omega) (by omega)]
        change (0 : Int) < _; omega
      have hsub : Int64.ofInt ((2 * (k' + 1) : Nat) : Int) - (2 : I64) = Int64.ofInt ((2 * k' : Nat) : Int) := by
        apply Int64.toInt_inj.mp
        rw [Int64.toInt_sub, int64_toInt_ofInt_of_range (by omega) (by omega),
            int64_toInt_ofInt_of_range (by omega) (by omega)]
        change Int.bmod (((2 * (k' + 1) : Nat) : Int) - 2) (2 ^ 64) = _
        have hm : (((2 * (k' + 1) : Nat) : Int) - 2) % ((2 ^ 64 : Nat) : Int) = ((2 * k' : Nat) : Int) := by
          have : (((2 * (k' + 1) : Nat) : Int) - 2) = ((2 * k' : Nat) : Int) := by omega
          rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [Int.bmod, hm]; split <;> omega
      simp only [Pure.pure, bind_ok, hpos, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ref_quarter_round_spec, hsub]
      exact ih fuel' (chachaDoubleRound s) (by omega) (by omega)

private theorem nat_mul_pow32_add1_lt_pow64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b + 1 < 2 ^ 32) :
    2 ^ 32 * a + b + 1 < 2 ^ 64 := by omega

private theorem nat_aead_pt_blocks_bound {n : Nat} (h : n ≤ 274877906880) :
    1 + (n + 63) / 64 ≤ 2 ^ 32 := by omega

private theorem nat_aead_pt_lt_pow63 {n : Nat} (h : n ≤ 274877906880) : n < 2 ^ 63 := by omega

private theorem nat_aead_pt_add64_lt_pow63 {n : Nat} (h : n ≤ 274877906880) : n + 64 < 2 ^ 63 := by omega

private theorem nat_aead_fuel_outer {n fuel : Nat} (h16 : 16 < fuel) (hf : n / 16 + 1 < fuel) :
    (n + 63) / 64 < fuel := by omega

private theorem nat_aead_fuel_inner {fuel : Nat} (h16 : 16 < fuel) : 9 < fuel := by omega

private theorem nat_aead_fuel_lbuf {fuel : Nat} (h16 : 16 < fuel) : 16 / 16 + 1 < fuel := by omega

private theorem nat_aead_16_lt_pow63 : (16 : Nat) < 2 ^ 63 := by decide

private theorem stateCtr64_toNat (s : ChaChaState) :
    (stateCtr64 s).toNat = 2 ^ 32 * s.w13.toNat + s.w12.toNat := by
  unfold stateCtr64
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (nat_mul_pow32_add_lt_pow64 (UInt32.toNat_lt s.w13) (UInt32.toNat_lt s.w12))

private theorem u64_hi_lo_reconstruct (v : U64) :
    UInt64.ofNat (2 ^ 32 * (UInt32.ofNat (v.toNat / 2 ^ 32)).toNat + v.toUInt32.toNat) = v := by
  have hlt := UInt64.toNat_lt v
  have hdiv_lt : v.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul hlt
  have hhi : (UInt32.ofNat (v.toNat / 2 ^ 32)).toNat = v.toNat / 2 ^ 32 := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hdiv_lt
  have hlo : v.toUInt32.toNat = v.toNat % 2 ^ 32 := UInt64.toNat_toUInt32 v
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', hhi, hlo, Nat.div_add_mod]
  exact Nat.mod_eq_of_lt hlt

private theorem stateAdvanceCtr_add (s : ChaChaState) (a b : U64) :
    stateAdvanceCtr (stateAdvanceCtr s a) b = stateAdvanceCtr s (a + b) := by
  unfold stateAdvanceCtr
  dsimp only
  have h1 : stateCtr64 { s with w12 := (stateCtr64 s + a).toUInt32, w13 := UInt32.ofNat ((stateCtr64 s + a).toNat / 2 ^ 32) } =
      stateCtr64 s + a := u64_hi_lo_reconstruct (stateCtr64 s + a)
  rw [h1, UInt64.add_assoc]

private theorem stateAdvanceCtr_zero (s : ChaChaState) :
    stateAdvanceCtr s (UInt64.ofNat 0) = s := by
  unfold stateAdvanceCtr
  dsimp only
  rw [show UInt64.ofNat 0 = (0 : U64) from rfl, UInt64.add_zero]
  have hw12 : (stateCtr64 s).toUInt32 = s.w12 := by
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, stateCtr64_toNat, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (UInt32.toNat_lt s.w12)
  have hw13 : UInt32.ofNat ((stateCtr64 s).toNat / 2 ^ 32) = s.w13 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', stateCtr64_toNat,
        Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt (UInt32.toNat_lt s.w12), Nat.add_zero]
    exact Nat.mod_eq_of_lt (UInt32.toNat_lt s.w13)
  rw [hw12, hw13]

private theorem stateAdvanceCtr_one_w13_eq (s : ChaChaState) (hno : s.w12.toNat + 1 < 2 ^ 32) :
    (stateAdvanceCtr s 1).w13 = s.w13 := by
  unfold stateAdvanceCtr
  dsimp only
  have hc := stateCtr64_toNat s
  have h13 := UInt32.toNat_lt s.w13
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat', UInt64.toNat_add, hc, show (1 : U64).toNat = 1 by rfl]
  have hlt64 : 2 ^ 32 * s.w13.toNat + s.w12.toNat + 1 < 2 ^ 64 := nat_mul_pow32_add1_lt_pow64 h13 hno
  rw [Nat.mod_eq_of_lt hlt64, Nat.add_assoc,
      Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hno, Nat.add_zero]
  exact Nat.mod_eq_of_lt h13

private theorem stateAdvanceCtr_one_w12 (s : ChaChaState) (hno : s.w12.toNat + 1 < 2 ^ 32) :
    (stateAdvanceCtr s 1).w12.toNat = s.w12.toNat + 1 := by
  unfold stateAdvanceCtr
  dsimp only
  have hc := stateCtr64_toNat s
  have h13 := UInt32.toNat_lt s.w13
  rw [UInt64.toNat_toUInt32, UInt64.toNat_add, hc, show (1 : U64).toNat = 1 by rfl]
  have hlt64 : 2 ^ 32 * s.w13.toNat + s.w12.toNat + 1 < 2 ^ 64 := nat_mul_pow32_add1_lt_pow64 h13 hno
  rw [Nat.mod_eq_of_lt hlt64, Nat.add_assoc, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hno

private theorem stateAdvanceCtr_step_succ (s : ChaChaState) (k : Nat) (hk : k + 1 < 2 ^ 64) :
    stateAdvanceCtr (stateAdvanceCtr s 1) (UInt64.ofNat k) =
      stateAdvanceCtr s (UInt64.ofNat (k + 1)) := by
  rw [stateAdvanceCtr_add]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, show (1 : U64).toNat = 1 by rfl,
      show (UInt64.ofNat k).toNat = k % 2 ^ 64 from rfl,
      show (UInt64.ofNat (k + 1)).toNat = (k + 1) % 2 ^ 64 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hk),
      Nat.mod_eq_of_lt hk,
      Nat.add_comm 1 k,
      Nat.mod_eq_of_lt hk]

private theorem chacha20StateBlocks_length (s : ChaChaState) (k : Nat) :
    (chacha20StateBlocks s k).length = 64 * k := by
  induction k generalizing s with
  | zero => rfl
  | succ m ih =>
    unfold chacha20StateBlocks
    rw [List.length_append, stateToBytes64List_length, ih]
    omega

private theorem streamBlocksBytes_length (s : ChaChaState) (src : Option (OdinSlice U8)) (k : Nat)
    (hsrc : ∀ b, src = some b → 64 * k ≤ b.size) :
    (streamBlocksBytes s src k).length = 64 * k := by
  unfold streamBlocksBytes
  cases src with
  | none => exact chacha20StateBlocks_length s k
  | some b =>
    rw [xorBytesList_length, List.length_take, Array.length_toList, chacha20StateBlocks_length]
    have := hsrc b rfl; omega

private abbrev StreamOuterSt :=
  OdinSlice U8 × I64 × SepHeap × I64 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × Option (OdinSlice U8) × Ptr

set_option linter.unusedVariables false in
private def streamOuterCond (nr_blocks : I64) (st : StreamOuterSt) : Result Bool := do
  let (__cst_238_dst, __cst_238_dst__off, __cst_238_h, __cst_238_n, __cst_238_p1, __cst_238_p10, __cst_238_p11, __cst_238_p13, __cst_238_p14, __cst_238_p15, __cst_238_p2, __cst_238_p3, __cst_238_p5, __cst_238_p6, __cst_238_p7, __cst_238_p9, __cst_238_src, __cst_238_x) := st
  let dst : (OdinSlice U8) := __cst_238_dst
  let dst__off : I64 := __cst_238_dst__off
  let h : SepHeap := __cst_238_h
  let n : I64 := __cst_238_n
  let p1 : U32 := __cst_238_p1
  let p10 : U32 := __cst_238_p10
  let p11 : U32 := __cst_238_p11
  let p13 : U32 := __cst_238_p13
  let p14 : U32 := __cst_238_p14
  let p15 : U32 := __cst_238_p15
  let p2 : U32 := __cst_238_p2
  let p3 : U32 := __cst_238_p3
  let p5 : U32 := __cst_238_p5
  let p6 : U32 := __cst_238_p6
  let p7 : U32 := __cst_238_p7
  let p9 : U32 := __cst_238_p9
  let src : (Option (OdinSlice U8)) := __cst_238_src
  let x : Ptr := __cst_238_x
  pure ((n < nr_blocks))

set_option linter.unusedVariables false in
private def streamOuterBody (innerFuel : Nat) (ctx : _chacha20_Context)
    (st : StreamOuterSt) : Result (LoopStep StreamOuterSt (OdinSlice U8 × SepHeap)) := do
  let (__bst_239_dst, __bst_239_dst__off, __bst_239_h, __bst_239_n, __bst_239_p1, __bst_239_p10, __bst_239_p11, __bst_239_p13, __bst_239_p14, __bst_239_p15, __bst_239_p2, __bst_239_p3, __bst_239_p5, __bst_239_p6, __bst_239_p7, __bst_239_p9, __bst_239_src, __bst_239_x) := st
  let mut dst : (OdinSlice U8) := __bst_239_dst
  let mut dst__off : I64 := __bst_239_dst__off
  let mut h : SepHeap := __bst_239_h
  let mut n : I64 := __bst_239_n
  let mut p1 : U32 := __bst_239_p1
  let mut p10 : U32 := __bst_239_p10
  let mut p11 : U32 := __bst_239_p11
  let mut p13 : U32 := __bst_239_p13
  let mut p14 : U32 := __bst_239_p14
  let mut p15 : U32 := __bst_239_p15
  let mut p2 : U32 := __bst_239_p2
  let mut p3 : U32 := __bst_239_p3
  let mut p5 : U32 := __bst_239_p5
  let mut p6 : U32 := __bst_239_p6
  let mut p7 : U32 := __bst_239_p7
  let mut p9 : U32 := __bst_239_p9
  let mut src : (Option (OdinSlice U8)) := __bst_239_src
  let mut x : Ptr := __bst_239_x
  let __tup_240 := (← ref_quarter_round ((1634760805 : U32)) ((← readArrU32LE h (x) 16 ((4 : I64)))) ((← readArrU32LE h (x) 16 ((8 : I64)))) ((← readArrU32LE h (x) 16 ((12 : I64)))))
  let mut p0 : U32 := __tup_240.1
  let mut p4 : U32 := __tup_240.2.1
  let mut p8 : U32 := __tup_240.2.2.1
  let mut p12 : U32 := __tup_240.2.2.2
  let __tup_241 := (← ref_quarter_round (p0) (p5) (p10) (p15))
  let mut x0 : U32 := __tup_241.1
  let mut x5 : U32 := __tup_241.2.1
  let mut x10 : U32 := __tup_241.2.2.1
  let mut x15 : U32 := __tup_241.2.2.2
  let __tup_242 := (← ref_quarter_round (p1) (p6) (p11) (p12))
  let mut x1 : U32 := __tup_242.1
  let mut x6 : U32 := __tup_242.2.1
  let mut x11 : U32 := __tup_242.2.2.1
  let mut x12 : U32 := __tup_242.2.2.2
  let __tup_243 := (← ref_quarter_round (p2) (p7) (p8) (p13))
  let mut x2 : U32 := __tup_243.1
  let mut x7 : U32 := __tup_243.2.1
  let mut x8 : U32 := __tup_243.2.2.1
  let mut x13 : U32 := __tup_243.2.2.2
  let __tup_244 := (← ref_quarter_round (p3) (p4) (p9) (p14))
  let mut x3 : U32 := __tup_244.1
  let mut x4 : U32 := __tup_244.2.1
  let mut x9 : U32 := __tup_244.2.2.1
  let mut x14 : U32 := __tup_244.2.2.2
  let __init_245 : I64 := ((20 : I64) - (2 : I64))
  let mut i : I64 := __init_245
  match ← whileLoop innerFuel
    (fun (__cst_246 : StreamInnerSt) => do
      let (__cst_246_dst, __cst_246_dst__off, __cst_246_h, __cst_246_i, __cst_246_n, __cst_246_p0, __cst_246_p1, __cst_246_p10, __cst_246_p11, __cst_246_p12, __cst_246_p13, __cst_246_p14, __cst_246_p15, __cst_246_p2, __cst_246_p3, __cst_246_p4, __cst_246_p5, __cst_246_p6, __cst_246_p7, __cst_246_p8, __cst_246_p9, __cst_246_src, __cst_246_x, __cst_246_x0, __cst_246_x1, __cst_246_x10, __cst_246_x11, __cst_246_x12, __cst_246_x13, __cst_246_x14, __cst_246_x15, __cst_246_x2, __cst_246_x3, __cst_246_x4, __cst_246_x5, __cst_246_x6, __cst_246_x7, __cst_246_x8, __cst_246_x9) := __cst_246
      let dst : (OdinSlice U8) := __cst_246_dst
      let dst__off : I64 := __cst_246_dst__off
      let h : SepHeap := __cst_246_h
      let i : I64 := __cst_246_i
      let n : I64 := __cst_246_n
      let p0 : U32 := __cst_246_p0
      let p1 : U32 := __cst_246_p1
      let p10 : U32 := __cst_246_p10
      let p11 : U32 := __cst_246_p11
      let p12 : U32 := __cst_246_p12
      let p13 : U32 := __cst_246_p13
      let p14 : U32 := __cst_246_p14
      let p15 : U32 := __cst_246_p15
      let p2 : U32 := __cst_246_p2
      let p3 : U32 := __cst_246_p3
      let p4 : U32 := __cst_246_p4
      let p5 : U32 := __cst_246_p5
      let p6 : U32 := __cst_246_p6
      let p7 : U32 := __cst_246_p7
      let p8 : U32 := __cst_246_p8
      let p9 : U32 := __cst_246_p9
      let src : (Option (OdinSlice U8)) := __cst_246_src
      let x : Ptr := __cst_246_x
      let x0 : U32 := __cst_246_x0
      let x1 : U32 := __cst_246_x1
      let x10 : U32 := __cst_246_x10
      let x11 : U32 := __cst_246_x11
      let x12 : U32 := __cst_246_x12
      let x13 : U32 := __cst_246_x13
      let x14 : U32 := __cst_246_x14
      let x15 : U32 := __cst_246_x15
      let x2 : U32 := __cst_246_x2
      let x3 : U32 := __cst_246_x3
      let x4 : U32 := __cst_246_x4
      let x5 : U32 := __cst_246_x5
      let x6 : U32 := __cst_246_x6
      let x7 : U32 := __cst_246_x7
      let x8 : U32 := __cst_246_x8
      let x9 : U32 := __cst_246_x9
      pure ((i > (0 : I64)))
    )
    (fun (__bst_247 : StreamInnerSt) => do
      let (__bst_247_dst, __bst_247_dst__off, __bst_247_h, __bst_247_i, __bst_247_n, __bst_247_p0, __bst_247_p1, __bst_247_p10, __bst_247_p11, __bst_247_p12, __bst_247_p13, __bst_247_p14, __bst_247_p15, __bst_247_p2, __bst_247_p3, __bst_247_p4, __bst_247_p5, __bst_247_p6, __bst_247_p7, __bst_247_p8, __bst_247_p9, __bst_247_src, __bst_247_x, __bst_247_x0, __bst_247_x1, __bst_247_x10, __bst_247_x11, __bst_247_x12, __bst_247_x13, __bst_247_x14, __bst_247_x15, __bst_247_x2, __bst_247_x3, __bst_247_x4, __bst_247_x5, __bst_247_x6, __bst_247_x7, __bst_247_x8, __bst_247_x9) := __bst_247
      let mut dst : (OdinSlice U8) := __bst_247_dst
      let mut dst__off : I64 := __bst_247_dst__off
      let mut h : SepHeap := __bst_247_h
      let mut i : I64 := __bst_247_i
      let mut n : I64 := __bst_247_n
      let mut p0 : U32 := __bst_247_p0
      let mut p1 : U32 := __bst_247_p1
      let mut p10 : U32 := __bst_247_p10
      let mut p11 : U32 := __bst_247_p11
      let mut p12 : U32 := __bst_247_p12
      let mut p13 : U32 := __bst_247_p13
      let mut p14 : U32 := __bst_247_p14
      let mut p15 : U32 := __bst_247_p15
      let mut p2 : U32 := __bst_247_p2
      let mut p3 : U32 := __bst_247_p3
      let mut p4 : U32 := __bst_247_p4
      let mut p5 : U32 := __bst_247_p5
      let mut p6 : U32 := __bst_247_p6
      let mut p7 : U32 := __bst_247_p7
      let mut p8 : U32 := __bst_247_p8
      let mut p9 : U32 := __bst_247_p9
      let mut src : (Option (OdinSlice U8)) := __bst_247_src
      let mut x : Ptr := __bst_247_x
      let mut x0 : U32 := __bst_247_x0
      let mut x1 : U32 := __bst_247_x1
      let mut x10 : U32 := __bst_247_x10
      let mut x11 : U32 := __bst_247_x11
      let mut x12 : U32 := __bst_247_x12
      let mut x13 : U32 := __bst_247_x13
      let mut x14 : U32 := __bst_247_x14
      let mut x15 : U32 := __bst_247_x15
      let mut x2 : U32 := __bst_247_x2
      let mut x3 : U32 := __bst_247_x3
      let mut x4 : U32 := __bst_247_x4
      let mut x5 : U32 := __bst_247_x5
      let mut x6 : U32 := __bst_247_x6
      let mut x7 : U32 := __bst_247_x7
      let mut x8 : U32 := __bst_247_x8
      let mut x9 : U32 := __bst_247_x9
      let __tup_248 := (← ref_quarter_round (x0) (x4) (x8) (x12))
      x0 := __tup_248.1
      x4 := __tup_248.2.1
      x8 := __tup_248.2.2.1
      x12 := __tup_248.2.2.2
      let __tup_249 := (← ref_quarter_round (x1) (x5) (x9) (x13))
      x1 := __tup_249.1
      x5 := __tup_249.2.1
      x9 := __tup_249.2.2.1
      x13 := __tup_249.2.2.2
      let __tup_250 := (← ref_quarter_round (x2) (x6) (x10) (x14))
      x2 := __tup_250.1
      x6 := __tup_250.2.1
      x10 := __tup_250.2.2.1
      x14 := __tup_250.2.2.2
      let __tup_251 := (← ref_quarter_round (x3) (x7) (x11) (x15))
      x3 := __tup_251.1
      x7 := __tup_251.2.1
      x11 := __tup_251.2.2.1
      x15 := __tup_251.2.2.2
      let __tup_252 := (← ref_quarter_round (x0) (x5) (x10) (x15))
      x0 := __tup_252.1
      x5 := __tup_252.2.1
      x10 := __tup_252.2.2.1
      x15 := __tup_252.2.2.2
      let __tup_253 := (← ref_quarter_round (x1) (x6) (x11) (x12))
      x1 := __tup_253.1
      x6 := __tup_253.2.1
      x11 := __tup_253.2.2.1
      x12 := __tup_253.2.2.2
      let __tup_254 := (← ref_quarter_round (x2) (x7) (x8) (x13))
      x2 := __tup_254.1
      x7 := __tup_254.2.1
      x8 := __tup_254.2.2.1
      x13 := __tup_254.2.2.2
      let __tup_255 := (← ref_quarter_round (x3) (x4) (x9) (x14))
      x3 := __tup_255.1
      x4 := __tup_255.2.1
      x9 := __tup_255.2.2.1
      x14 := __tup_255.2.2.2
      let __asgn_256 : I64 := (i - (2 : I64))
      i := __asgn_256
      return LoopStep.cont (dst, dst__off, h, i, n, p0, p1, p10, p11, p12, p13, p14, p15, p2, p3, p4, p5, p6, p7, p8, p9, src, x, x0, x1, x10, x11, x12, x13, x14, x15, x2, x3, x4, x5, x6, x7, x8, x9)
    ) (dst, dst__off, h, i, n, p0, p1, p10, p11, p12, p13, p14, p15, p2, p3, p4, p5, p6, p7, p8, p9, src, x, x0, x1, x10, x11, x12, x13, x14, x15, x2, x3, x4, x5, x6, x7, x8, x9) with
  | .ret __lret_257 => return LoopStep.ret __lret_257
  | .done __ldone_258 => do
    let (__ldone_258_dst, __ldone_258_dst__off, __ldone_258_h, __ldone_258_i, __ldone_258_n, __ldone_258_p0, __ldone_258_p1, __ldone_258_p10, __ldone_258_p11, __ldone_258_p12, __ldone_258_p13, __ldone_258_p14, __ldone_258_p15, __ldone_258_p2, __ldone_258_p3, __ldone_258_p4, __ldone_258_p5, __ldone_258_p6, __ldone_258_p7, __ldone_258_p8, __ldone_258_p9, __ldone_258_src, __ldone_258_x, __ldone_258_x0, __ldone_258_x1, __ldone_258_x10, __ldone_258_x11, __ldone_258_x12, __ldone_258_x13, __ldone_258_x14, __ldone_258_x15, __ldone_258_x2, __ldone_258_x3, __ldone_258_x4, __ldone_258_x5, __ldone_258_x6, __ldone_258_x7, __ldone_258_x8, __ldone_258_x9) := __ldone_258
    dst := __ldone_258_dst
    dst__off := __ldone_258_dst__off
    h := __ldone_258_h
    i := __ldone_258_i
    n := __ldone_258_n
    p0 := __ldone_258_p0
    p1 := __ldone_258_p1
    p10 := __ldone_258_p10
    p11 := __ldone_258_p11
    p12 := __ldone_258_p12
    p13 := __ldone_258_p13
    p14 := __ldone_258_p14
    p15 := __ldone_258_p15
    p2 := __ldone_258_p2
    p3 := __ldone_258_p3
    p4 := __ldone_258_p4
    p5 := __ldone_258_p5
    p6 := __ldone_258_p6
    p7 := __ldone_258_p7
    p8 := __ldone_258_p8
    p9 := __ldone_258_p9
    src := __ldone_258_src
    x := __ldone_258_x
    x0 := __ldone_258_x0
    x1 := __ldone_258_x1
    x10 := __ldone_258_x10
    x11 := __ldone_258_x11
    x12 := __ldone_258_x12
    x13 := __ldone_258_x13
    x14 := __ldone_258_x14
    x15 := __ldone_258_x15
    x2 := __ldone_258_x2
    x3 := __ldone_258_x3
    x4 := __ldone_258_x4
    x5 := __ldone_258_x5
    x6 := __ldone_258_x6
    x7 := __ldone_258_x7
    x8 := __ldone_258_x8
    x9 := __ldone_258_x9
  let __asgn_259 : U32 := (1634760805 : U32)
  let __upd_260 : U32 := (x0 + __asgn_259)
  x0 := __upd_260
  let __asgn_261 : U32 := (857760878 : U32)
  let __upd_262 : U32 := (x1 + __asgn_261)
  x1 := __upd_262
  let __asgn_263 : U32 := (2036477234 : U32)
  let __upd_264 : U32 := (x2 + __asgn_263)
  x2 := __upd_264
  let __asgn_265 : U32 := (1797285236 : U32)
  let __upd_266 : U32 := (x3 + __asgn_265)
  x3 := __upd_266
  let __asgn_267 : U32 := (← readArrU32LE h (x) 16 ((4 : I64)))
  let __upd_268 : U32 := (x4 + __asgn_267)
  x4 := __upd_268
  let __asgn_269 : U32 := (← readArrU32LE h (x) 16 ((5 : I64)))
  let __upd_270 : U32 := (x5 + __asgn_269)
  x5 := __upd_270
  let __asgn_271 : U32 := (← readArrU32LE h (x) 16 ((6 : I64)))
  let __upd_272 : U32 := (x6 + __asgn_271)
  x6 := __upd_272
  let __asgn_273 : U32 := (← readArrU32LE h (x) 16 ((7 : I64)))
  let __upd_274 : U32 := (x7 + __asgn_273)
  x7 := __upd_274
  let __asgn_275 : U32 := (← readArrU32LE h (x) 16 ((8 : I64)))
  let __upd_276 : U32 := (x8 + __asgn_275)
  x8 := __upd_276
  let __asgn_277 : U32 := (← readArrU32LE h (x) 16 ((9 : I64)))
  let __upd_278 : U32 := (x9 + __asgn_277)
  x9 := __upd_278
  let __asgn_279 : U32 := (← readArrU32LE h (x) 16 ((10 : I64)))
  let __upd_280 : U32 := (x10 + __asgn_279)
  x10 := __upd_280
  let __asgn_281 : U32 := (← readArrU32LE h (x) 16 ((11 : I64)))
  let __upd_282 : U32 := (x11 + __asgn_281)
  x11 := __upd_282
  let __asgn_283 : U32 := (← readArrU32LE h (x) 16 ((12 : I64)))
  let __upd_284 : U32 := (x12 + __asgn_283)
  x12 := __upd_284
  let __asgn_285 : U32 := (← readArrU32LE h (x) 16 ((13 : I64)))
  let __upd_286 : U32 := (x13 + __asgn_285)
  x13 := __upd_286
  let __asgn_287 : U32 := (← readArrU32LE h (x) 16 ((14 : I64)))
  let __upd_288 : U32 := (x14 + __asgn_287)
  x14 := __upd_288
  let __asgn_289 : U32 := (← readArrU32LE h (x) 16 ((15 : I64)))
  let __upd_290 : U32 := (x15 + __asgn_289)
  x15 := __upd_290
  if (src).isSome then do
    let __sst_291 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (0 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((0 : I64)) ((4 : I64)))) ((0 : I64))) ^^^ x0)))
    dst := __sst_291
    let __sst_292 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (4 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((4 : I64)) ((8 : I64)))) ((0 : I64))) ^^^ x1)))
    dst := __sst_292
    let __sst_293 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (8 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((8 : I64)) ((12 : I64)))) ((0 : I64))) ^^^ x2)))
    dst := __sst_293
    let __sst_294 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (12 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((12 : I64)) ((16 : I64)))) ((0 : I64))) ^^^ x3)))
    dst := __sst_294
    let __sst_295 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (16 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((16 : I64)) ((20 : I64)))) ((0 : I64))) ^^^ x4)))
    dst := __sst_295
    let __sst_296 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (20 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((20 : I64)) ((24 : I64)))) ((0 : I64))) ^^^ x5)))
    dst := __sst_296
    let __sst_297 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (24 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((24 : I64)) ((28 : I64)))) ((0 : I64))) ^^^ x6)))
    dst := __sst_297
    let __sst_298 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (28 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((28 : I64)) ((32 : I64)))) ((0 : I64))) ^^^ x7)))
    dst := __sst_298
    let __sst_299 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (32 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((32 : I64)) ((36 : I64)))) ((0 : I64))) ^^^ x8)))
    dst := __sst_299
    let __sst_300 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (36 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((36 : I64)) ((40 : I64)))) ((0 : I64))) ^^^ x9)))
    dst := __sst_300
    let __sst_301 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (40 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((40 : I64)) ((44 : I64)))) ((0 : I64))) ^^^ x10)))
    dst := __sst_301
    let __sst_302 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (44 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((44 : I64)) ((48 : I64)))) ((0 : I64))) ^^^ x11)))
    dst := __sst_302
    let __sst_303 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (48 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((48 : I64)) ((52 : I64)))) ((0 : I64))) ^^^ x12)))
    dst := __sst_303
    let __sst_304 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (52 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((52 : I64)) ((56 : I64)))) ((0 : I64))) ^^^ x13)))
    dst := __sst_304
    let __sst_305 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (56 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((56 : I64)) ((60 : I64)))) ((0 : I64))) ^^^ x14)))
    dst := __sst_305
    let __sst_306 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (60 : I64))) (((← sliceLoadU32LE ((← sliceSub ((← derefMut (src))) ((60 : I64)) ((64 : I64)))) ((0 : I64))) ^^^ x15)))
    dst := __sst_306
    let __asgn_307 : (Option (OdinSlice U8)) := (some (← sliceSub ((← derefMut (src))) ((64 : I64)) ((← sliceLen ((← derefMut (src)))))))
    src := __asgn_307
  else do
    let __sst_308 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (0 : I64))) (x0))
    dst := __sst_308
    let __sst_309 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (4 : I64))) (x1))
    dst := __sst_309
    let __sst_310 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (8 : I64))) (x2))
    dst := __sst_310
    let __sst_311 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (12 : I64))) (x3))
    dst := __sst_311
    let __sst_312 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (16 : I64))) (x4))
    dst := __sst_312
    let __sst_313 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (20 : I64))) (x5))
    dst := __sst_313
    let __sst_314 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (24 : I64))) (x6))
    dst := __sst_314
    let __sst_315 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (28 : I64))) (x7))
    dst := __sst_315
    let __sst_316 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (32 : I64))) (x8))
    dst := __sst_316
    let __sst_317 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (36 : I64))) (x9))
    dst := __sst_317
    let __sst_318 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (40 : I64))) (x10))
    dst := __sst_318
    let __sst_319 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (44 : I64))) (x11))
    dst := __sst_319
    let __sst_320 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (48 : I64))) (x12))
    dst := __sst_320
    let __sst_321 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (52 : I64))) (x13))
    dst := __sst_321
    let __sst_322 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (56 : I64))) (x14))
    dst := __sst_322
    let __sst_323 : (OdinSlice U8) := (← sliceStoreU32LE (dst) ((dst__off + (60 : I64))) (x15))
    dst := __sst_323
  let __adv_324 : I64 := (64 : I64)
  if (__adv_324 < (0 : I64) || (dst__off + __adv_324) > (← sliceLen (dst))) then do
    let _ ← (Result.ub "slice advance out of bounds" : Result PUnit)
  dst__off := (dst__off + __adv_324)
  let __init_325 : U64 := (((((← u64Shl ((u32ToU64 ((← readArrU32LE h ((ctx)._s) 16 ((13 : I64)))))) ((32 : U64)))) ||| (u32ToU64 ((← readArrU32LE h ((ctx)._s) 16 ((12 : I64))))))) + (1 : U64))
  let mut new_ctr : U64 := __init_325
  let __hst_326 : SepHeap := (← writeArrU32LE h (x) 16 ((12 : I64)) ((u64ToU32 (new_ctr))))
  h := __hst_326
  let __hst_327 : SepHeap := (← writeArrU32LE h (x) 16 ((13 : I64)) ((u64ToU32 ((← u64Shr (new_ctr) ((32 : U64)))))))
  h := __hst_327
  let __asgn_328 : I64 := (n + (1 : I64))
  n := __asgn_328
  return LoopStep.cont (dst, dst__off, h, n, p1, p10, p11, p13, p14, p15, p2, p3, p5, p6, p7, p9, src, x)

private theorem option_extract_comp (src : Option (OdinSlice U8)) (a b : Nat) :
    (src.map (fun x => x.extract a x.size)).map (fun x => x.extract b x.size) =
      src.map (fun x => x.extract (a + b) x.size) := by
  cases src with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.some.injEq]
    apply Array.ext
    · simp only [Array.size_extract]; omega
    · intro i hi1 hi2
      simp only [Array.getElem_extract, Array.size_extract]
      apply array_getElem_eq_of_index_eq; omega

private theorem streamOuterStore_spec
    (dst : OdinSlice U8) (src : Option (OdinSlice U8)) (nDone : Nat) (blkW : ChaChaState)
    (hdst_rem : 64 * (nDone + 1) ≤ dst.size) (hdst_small : dst.size < 2 ^ 63)
    (hsrc : ∀ b, src = some b → 64 ≤ b.size ∧ b.size < 2 ^ 63) :
    ∃ dst1 : OdinSlice U8, ∃ hsz1 : dst1.size = dst.size,
      (∀ {β : Type} (jp : OdinSlice U8 → Option (OdinSlice U8) → Result β),
        (if src.isSome then do
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 0) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 0 4) 0) ^^^ blkW.w0)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 4) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 4 8) 0) ^^^ blkW.w1)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 8) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 8 12) 0) ^^^ blkW.w2)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 12) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 12 16) 0) ^^^ blkW.w3)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 16) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 16 20) 0) ^^^ blkW.w4)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 20) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 20 24) 0) ^^^ blkW.w5)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 24) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 24 28) 0) ^^^ blkW.w6)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 28) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 28 32) 0) ^^^ blkW.w7)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 32) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 32 36) 0) ^^^ blkW.w8)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 36) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 36 40) 0) ^^^ blkW.w9)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 40) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 40 44) 0) ^^^ blkW.w10)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 44) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 44 48) 0) ^^^ blkW.w11)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 48) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 48 52) 0) ^^^ blkW.w12)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 52) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 52 56) 0) ^^^ blkW.w13)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 56) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 56 60) 0) ^^^ blkW.w14)
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 60) ((← sliceLoadU32LE (← sliceSub (← derefMut src) 60 64) 0) ^^^ blkW.w15)
          let b' ← sliceSub (← derefMut src) 64 (← sliceLen (← derefMut src))
          jp dst (some b')
        else do
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 0) blkW.w0
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 4) blkW.w1
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 8) blkW.w2
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 12) blkW.w3
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 16) blkW.w4
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 20) blkW.w5
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 24) blkW.w6
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 28) blkW.w7
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 32) blkW.w8
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 36) blkW.w9
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 40) blkW.w10
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 44) blkW.w11
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 48) blkW.w12
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 52) blkW.w13
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 56) blkW.w14
          let dst ← sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 60) blkW.w15
          jp dst src) = jp dst1 (src.map (fun b => b.extract 64 b.size))) ∧
      (∀ d : Nat, (hd : d < 64) →
        dst1[64 * nDone + d]'(by omega) =
          match src with
          | none => (stateToBytes64List blkW)[d]'(by rw [stateToBytes64List_length]; exact hd)
          | some b => (b[d]'(by have := (hsrc b rfl).1; omega)) ^^^
              ((stateToBytes64List blkW)[d]'(by rw [stateToBytes64List_length]; exact hd))) ∧
      (∀ i : Nat, (hi : i < dst.size) → (i < 64 * nDone ∨ 64 * nDone + 64 ≤ i) → dst1[i]'(by omega) = dst[i]'hi) := by
  cases src with
  | none =>
    obtain ⟨d1, hsz1, hst1, hi1, ho1⟩ := store16_u32le_spec dst (64 * nDone) blkW (by omega) hdst_small
    refine ⟨d1, hsz1, fun jp => ?_, hi1, ho1⟩
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none]
    exact hst1 (fun d => jp d none)
  | some b =>
    obtain ⟨hb64, hbsmall⟩ := hsrc b rfl
    have hsub_b : ∀ lo hi : Nat, lo ≤ hi → hi ≤ 64 →
        sliceSub b (Int64.ofInt lo) (Int64.ofInt hi) = .ok (b.extract lo hi) :=
      fun lo hi h1 h2 => sliceSub_of_bounds b lo hi h1 (by omega) hbsmall
    let wx : ChaChaState :=
      ⟨getU32LE b 0 ^^^ blkW.w0, getU32LE b 4 ^^^ blkW.w1, getU32LE b 8 ^^^ blkW.w2, getU32LE b 12 ^^^ blkW.w3,
       getU32LE b 16 ^^^ blkW.w4, getU32LE b 20 ^^^ blkW.w5, getU32LE b 24 ^^^ blkW.w6, getU32LE b 28 ^^^ blkW.w7,
       getU32LE b 32 ^^^ blkW.w8, getU32LE b 36 ^^^ blkW.w9, getU32LE b 40 ^^^ blkW.w10, getU32LE b 44 ^^^ blkW.w11,
       getU32LE b 48 ^^^ blkW.w12, getU32LE b 52 ^^^ blkW.w13, getU32LE b 56 ^^^ blkW.w14, getU32LE b 60 ^^^ blkW.w15⟩
    obtain ⟨d1, hsz1, hst1, hi1, ho1⟩ := store16_u32le_spec dst (64 * nDone) wx (by omega) hdst_small
    refine ⟨d1, hsz1, fun jp => ?_, ?_, ho1⟩
    · simp only [Option.isSome_some, ↓reduceIte, Option.map_some, derefMut, bind_ok]
      rw [show sliceSub b (0 : I64) (4 : I64) = .ok (b.extract 0 4) from hsub_b 0 4 (by decide) (by decide), bind_ok,
          sliceLoadU32LE_extract_eq b 0 4 rfl (by omega), bind_ok]
      have hrest :
          (fun dst =>
            sliceSub b 4 8 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 4) (v ^^^ blkW.w1) >>= fun dst =>
            sliceSub b 8 12 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 8) (v ^^^ blkW.w2) >>= fun dst =>
            sliceSub b 12 16 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 12) (v ^^^ blkW.w3) >>= fun dst =>
            sliceSub b 16 20 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 16) (v ^^^ blkW.w4) >>= fun dst =>
            sliceSub b 20 24 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 20) (v ^^^ blkW.w5) >>= fun dst =>
            sliceSub b 24 28 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 24) (v ^^^ blkW.w6) >>= fun dst =>
            sliceSub b 28 32 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 28) (v ^^^ blkW.w7) >>= fun dst =>
            sliceSub b 32 36 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 32) (v ^^^ blkW.w8) >>= fun dst =>
            sliceSub b 36 40 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 36) (v ^^^ blkW.w9) >>= fun dst =>
            sliceSub b 40 44 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 40) (v ^^^ blkW.w10) >>= fun dst =>
            sliceSub b 44 48 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 44) (v ^^^ blkW.w11) >>= fun dst =>
            sliceSub b 48 52 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 48) (v ^^^ blkW.w12) >>= fun dst =>
            sliceSub b 52 56 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 52) (v ^^^ blkW.w13) >>= fun dst =>
            sliceSub b 56 60 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 56) (v ^^^ blkW.w14) >>= fun dst =>
            sliceSub b 60 64 >>= fun s => sliceLoadU32LE s 0 >>= fun v => sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 60) (v ^^^ blkW.w15) >>= fun dst =>
            sliceLen b >>= fun blen => sliceSub b 64 blen >>= fun b' => jp dst (some b')) =
          (fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 4) wx.w1 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 8) wx.w2 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 12) wx.w3 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 16) wx.w4 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 20) wx.w5 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 24) wx.w6 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 28) wx.w7 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 32) wx.w8 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 36) wx.w9 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 40) wx.w10 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 44) wx.w11 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 48) wx.w12 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 52) wx.w13 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 56) wx.w14 >>= fun dst =>
            sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 60) wx.w15 >>= fun dst =>
            jp dst (some (b.extract 64 b.size))) := by
        funext d
        rw [show sliceSub b (4 : I64) (8 : I64) = .ok (b.extract 4 8) from hsub_b 4 8 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 4 8 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (8 : I64) (12 : I64) = .ok (b.extract 8 12) from hsub_b 8 12 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 8 12 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (12 : I64) (16 : I64) = .ok (b.extract 12 16) from hsub_b 12 16 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 12 16 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (16 : I64) (20 : I64) = .ok (b.extract 16 20) from hsub_b 16 20 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 16 20 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (20 : I64) (24 : I64) = .ok (b.extract 20 24) from hsub_b 20 24 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 20 24 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (24 : I64) (28 : I64) = .ok (b.extract 24 28) from hsub_b 24 28 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 24 28 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (28 : I64) (32 : I64) = .ok (b.extract 28 32) from hsub_b 28 32 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 28 32 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (32 : I64) (36 : I64) = .ok (b.extract 32 36) from hsub_b 32 36 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 32 36 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (36 : I64) (40 : I64) = .ok (b.extract 36 40) from hsub_b 36 40 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 36 40 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (40 : I64) (44 : I64) = .ok (b.extract 40 44) from hsub_b 40 44 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 40 44 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (44 : I64) (48 : I64) = .ok (b.extract 44 48) from hsub_b 44 48 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 44 48 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (48 : I64) (52 : I64) = .ok (b.extract 48 52) from hsub_b 48 52 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 48 52 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (52 : I64) (56 : I64) = .ok (b.extract 52 56) from hsub_b 52 56 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 52 56 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (56 : I64) (60 : I64) = .ok (b.extract 56 60) from hsub_b 56 60 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 56 60 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [show sliceSub b (60 : I64) (64 : I64) = .ok (b.extract 60 64) from hsub_b 60 64 (by decide) (by decide), bind_ok,
            sliceLoadU32LE_extract_eq b 60 64 rfl (by omega), bind_ok]
        congr 1; funext d
        rw [sliceLen_of_lt b hbsmall, bind_ok,
            show sliceSub b (64 : I64) (Int64.ofInt b.size) = .ok (b.extract 64 b.size) from
              sliceSub_of_bounds b 64 b.size (by omega) (Nat.le_refl _) hbsmall, bind_ok]
      change (sliceStoreU32LE dst (Int64.ofInt (64 * nDone : Nat) + 0) wx.w0 >>= _) = _
      rw [hrest]
      exact hst1 (fun d => jp d (some (b.extract 64 b.size)))
    · intro d hd
      rw [hi1 d hd]
      exact stateToBytes64List_xor_src b blkW (by omega) d hd

private theorem streamOuterBody_step_spec
    (innerFuel : Nat) (h : SepHeap) (ctx : _chacha20_Context)
    (dst : OdinSlice U8) (src : Option (OdinSlice U8))
    (nDone : Nat) (s : ChaChaState) (off : I64) (isIetf isFinal : Bool)
    (hconst : s.w0 = 1634760805 ∧ s.w1 = 857760878 ∧ s.w2 = 2036477234 ∧ s.w3 = 1797285236)
    (hst : ccCtxState h ctx s off isIetf isFinal)
    (hdst_rem : 64 * (nDone + 1) ≤ dst.size) (hdst_small : dst.size < 2 ^ 63)
    (hsrc : ∀ b, src = some b → 64 ≤ b.size ∧ b.size < 2 ^ 63)
    (hfuel_inner : 9 < innerFuel) :
    ∃ dst1 : OdinSlice U8, ∃ h2 : SepHeap, ∃ hsz1 : dst1.size = dst.size,
      streamOuterBody innerFuel ctx
        (dst, Int64.ofInt (64 * nDone : Nat), h, Int64.ofInt nDone,
         (chachaQR 857760878 s.w5 s.w9 s.w13).1, (chachaQR 2036477234 s.w6 s.w10 s.w14).2.2.1,
         (chachaQR 1797285236 s.w7 s.w11 s.w15).2.2.1, (chachaQR 857760878 s.w5 s.w9 s.w13).2.2.2,
         (chachaQR 2036477234 s.w6 s.w10 s.w14).2.2.2, (chachaQR 1797285236 s.w7 s.w11 s.w15).2.2.2,
         (chachaQR 2036477234 s.w6 s.w10 s.w14).1, (chachaQR 1797285236 s.w7 s.w11 s.w15).1,
         (chachaQR 857760878 s.w5 s.w9 s.w13).2.1, (chachaQR 2036477234 s.w6 s.w10 s.w14).2.1,
         (chachaQR 1797285236 s.w7 s.w11 s.w15).2.1, (chachaQR 857760878 s.w5 s.w9 s.w13).2.2.1,
         src, ctx._s) =
        .ok (.cont (dst1, Int64.ofInt ((64 * (nDone + 1) : Nat) : Int), h2, Int64.ofInt ((nDone + 1 : Nat) : Int),
          (chachaQR 857760878 s.w5 s.w9 s.w13).1, (chachaQR 2036477234 s.w6 s.w10 s.w14).2.2.1,
          (chachaQR 1797285236 s.w7 s.w11 s.w15).2.2.1, (chachaQR 857760878 s.w5 s.w9 s.w13).2.2.2,
          (chachaQR 2036477234 s.w6 s.w10 s.w14).2.2.2, (chachaQR 1797285236 s.w7 s.w11 s.w15).2.2.2,
          (chachaQR 2036477234 s.w6 s.w10 s.w14).1, (chachaQR 1797285236 s.w7 s.w11 s.w15).1,
          (chachaQR 857760878 s.w5 s.w9 s.w13).2.1, (chachaQR 2036477234 s.w6 s.w10 s.w14).2.1,
          (chachaQR 1797285236 s.w7 s.w11 s.w15).2.1, (chachaQR 857760878 s.w5 s.w9 s.w13).2.2.1,
          src.map (fun b => b.extract 64 b.size), ctx._s)) ∧
      (∀ d : Nat, (hd : d < 64) →
        (src = none → dst1[64 * nDone + d]'(by omega) =
          (stateToBytes64List (chacha20BlockWords s))[d]'(by rw [stateToBytes64List_length]; exact hd)) ∧
        (∀ b, (hb : src = some b) → dst1[64 * nDone + d]'(by omega) =
          (b[d]'(by have := (hsrc b hb).1; omega)) ^^^
            ((stateToBytes64List (chacha20BlockWords s))[d]'(by rw [stateToBytes64List_length]; exact hd)))) ∧
      (∀ i : Nat, (hi : i < dst.size) → (i < 64 * nDone ∨ 64 * nDone + 64 ≤ i) → dst1[i]'(by omega) = dst[i]'hi) ∧
      ccCtxState h2 ctx (stateAdvanceCtr s 1) off isIetf isFinal ∧
      (∀ k : AllocId, k ≠ ctx._s.alloc → h2 k = h k) := by
  have hn_succ : Int64.ofInt nDone + (1 : I64) = Int64.ofInt ((nDone + 1 : Nat) : Int) :=
    int64_ofInt_add nDone 1 (by omega)
  have hdoff_add : Int64.ofInt (64 * nDone : Nat) + (64 : I64) = Int64.ofInt ((64 * (nDone + 1) : Nat) : Int) := by
    rw [show (64 : I64) = Int64.ofInt ((64 : Nat) : Int) from rfl,
        int64_ofInt_add (64 * nDone) 64 (by omega),
        show 64 * nDone + 64 = 64 * (nDone + 1) by omega]
  have hnot_gt : ¬ (Int64.ofInt ((64 * (nDone + 1) : Nat) : Int) > Int64.ofInt dst.size) := fun hgt => by
    have := Int64.lt_iff_toInt_lt.mp hgt
    rw [int64_toInt_ofInt_of_range (by omega) (by omega),
        int64_toInt_ofInt_of_range (by omega) (by omega)] at this
    omega
  unfold streamOuterBody
  dsimp only
  rcases hst with ⟨halloc, hsAt, hoAt, hfAt, hiAt, heAt⟩
  rcases halloc with ⟨hd, hsA, hbA, hoA, hfA, hiA, heA⟩
  rcases hd with ⟨hsb, hso, hsf, hsi, hse, hbo, hbf, hbi, hbe, hof, hoi, hoe, hfi, hfe, hie⟩
  rcases hsAt with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
  rw [r4, bind_ok, r8, bind_ok, r12, bind_ok]
  rw [ref_quarter_round_spec, bind_ok, ref_quarter_round_spec, bind_ok,
      ref_quarter_round_spec, bind_ok, ref_quarter_round_spec, bind_ok,
      ref_quarter_round_spec, bind_ok]
  -- After column 0 + 4 diagonals, the state is definitionally `chachaDoubleRound s`!
  have h1r : chachaDoubleRound s =
      let t0 := chachaQR (1634760805 : U32) s.w4 s.w8 s.w12
      let t1 := chachaQR (857760878 : U32) s.w5 s.w9 s.w13
      let t2 := chachaQR (2036477234 : U32) s.w6 s.w10 s.w14
      let t3 := chachaQR (1797285236 : U32) s.w7 s.w11 s.w15
      let d0 := chachaQR t0.1 t1.2.1 t2.2.2.1 t3.2.2.2
      let d1 := chachaQR t1.1 t2.2.1 t3.2.2.1 t0.2.2.2
      let d2 := chachaQR t2.1 t3.2.1 t0.2.2.1 t1.2.2.2
      let d3 := chachaQR t3.1 t0.2.1 t1.2.2.1 t2.2.2.2
      ⟨d0.1, d1.1, d2.1, d3.1, d3.2.1, d0.2.1, d1.2.1, d2.2.1,
       d2.2.2.1, d3.2.2.1, d0.2.2.1, d1.2.2.1, d1.2.2.2, d2.2.2.2, d3.2.2.2, d0.2.2.2⟩ := by
    unfold chachaDoubleRound
    rw [hconst.1, hconst.2.1, hconst.2.2.1, hconst.2.2.2]
  have hinner := stream_blocks_inner_loop_spec 9 innerFuel dst (Int64.ofInt (64 * nDone : Nat)) h
    (Int64.ofInt nDone)
    (chachaQR 1634760805 s.w4 s.w8 s.w12).1 (chachaQR 857760878 s.w5 s.w9 s.w13).1
    (chachaQR 2036477234 s.w6 s.w10 s.w14).2.2.1 (chachaQR 1797285236 s.w7 s.w11 s.w15).2.2.1
    (chachaQR 1634760805 s.w4 s.w8 s.w12).2.2.2 (chachaQR 857760878 s.w5 s.w9 s.w13).2.2.2
    (chachaQR 2036477234 s.w6 s.w10 s.w14).2.2.2 (chachaQR 1797285236 s.w7 s.w11 s.w15).2.2.2
    (chachaQR 2036477234 s.w6 s.w10 s.w14).1 (chachaQR 1797285236 s.w7 s.w11 s.w15).1
    (chachaQR 1634760805 s.w4 s.w8 s.w12).2.1 (chachaQR 857760878 s.w5 s.w9 s.w13).2.1
    (chachaQR 2036477234 s.w6 s.w10 s.w14).2.1 (chachaQR 1797285236 s.w7 s.w11 s.w15).2.1
    (chachaQR 1634760805 s.w4 s.w8 s.w12).2.2.1 (chachaQR 857760878 s.w5 s.w9 s.w13).2.2.1
    src ctx._s (chachaDoubleRound s) (Nat.le_refl 9) hfuel_inner
  have h20 : ((20 : I64) - (2 : I64)) = Int64.ofInt ((2 * 9 : Nat) : Int) := rfl
  rw [h20]
  simp only [h1r] at hinner
  rw [hinner, bind_ok]
  dsimp only
  rw [r4, bind_ok, r5, bind_ok, r6, bind_ok, r7, bind_ok, r8, bind_ok, r9, bind_ok,
      r10, bind_ok, r11, bind_ok, r12, bind_ok, r13, bind_ok, r14, bind_ok, r15, bind_ok]
  let blkW : ChaChaState := chacha20BlockWords s
  -- Handle the `src.isSome` store branch, yielding `dst1` and `src1`
  obtain ⟨dst1, hsz1, hsb_eq, hdst1_in, hdst1_out⟩ :=
    streamOuterStore_spec dst src nDone blkW hdst_rem hdst_small hsrc
  -- Rewrite feedforward words into `blkW`
  have hbw0 : (chachaRounds 9 (chachaDoubleRound s)).w0 + 1634760805 = blkW.w0 := by rw [← hconst.1]; rfl
  have hbw1 : (chachaRounds 9 (chachaDoubleRound s)).w1 + 857760878 = blkW.w1 := by rw [← hconst.2.1]; rfl
  have hbw2 : (chachaRounds 9 (chachaDoubleRound s)).w2 + 2036477234 = blkW.w2 := by rw [← hconst.2.2.1]; rfl
  have hbw3 : (chachaRounds 9 (chachaDoubleRound s)).w3 + 1797285236 = blkW.w3 := by rw [← hconst.2.2.2]; rfl
  have hbw4 : (chachaRounds 9 (chachaDoubleRound s)).w4 + s.w4 = blkW.w4 := rfl
  have hbw5 : (chachaRounds 9 (chachaDoubleRound s)).w5 + s.w5 = blkW.w5 := rfl
  have hbw6 : (chachaRounds 9 (chachaDoubleRound s)).w6 + s.w6 = blkW.w6 := rfl
  have hbw7 : (chachaRounds 9 (chachaDoubleRound s)).w7 + s.w7 = blkW.w7 := rfl
  have hbw8 : (chachaRounds 9 (chachaDoubleRound s)).w8 + s.w8 = blkW.w8 := rfl
  have hbw9 : (chachaRounds 9 (chachaDoubleRound s)).w9 + s.w9 = blkW.w9 := rfl
  have hbw10 : (chachaRounds 9 (chachaDoubleRound s)).w10 + s.w10 = blkW.w10 := rfl
  have hbw11 : (chachaRounds 9 (chachaDoubleRound s)).w11 + s.w11 = blkW.w11 := rfl
  have hbw12 : (chachaRounds 9 (chachaDoubleRound s)).w12 + s.w12 = blkW.w12 := rfl
  have hbw13 : (chachaRounds 9 (chachaDoubleRound s)).w13 + s.w13 = blkW.w13 := rfl
  have hbw14 : (chachaRounds 9 (chachaDoubleRound s)).w14 + s.w14 = blkW.w14 := rfl
  have hbw15 : (chachaRounds 9 (chachaDoubleRound s)).w15 + s.w15 = blkW.w15 := rfl
  dsimp only at h1r
  rw [← h1r, hbw0, hbw1, hbw2, hbw3, hbw4, hbw5, hbw6, hbw7, hbw8, hbw9, hbw10, hbw11, hbw12, hbw13, hbw14, hbw15]
  let jp : OdinSlice U8 → Option (OdinSlice U8) → Result (LoopStep StreamOuterSt (OdinSlice U8 × SepHeap)) :=
    fun dst src => do
      let __adv_324 : I64 := (64 : I64)
      if (__adv_324 < (0 : I64) || (Int64.ofInt (64 * nDone : Nat) + __adv_324) > (← sliceLen dst)) then do
        let _ ← (Result.ub "slice advance out of bounds" : Result PUnit)
      let dst__off := Int64.ofInt (64 * nDone : Nat) + __adv_324
      let new_ctr : U64 := (((← u64Shl (u32ToU64 (← readArrU32LE h ctx._s 16 (13 : I64))) (32 : U64)) |||
        u32ToU64 (← readArrU32LE h ctx._s 16 (12 : I64))) + (1 : U64))
      let h ← writeArrU32LE h ctx._s 16 (12 : I64) (u64ToU32 new_ctr)
      let h ← writeArrU32LE h ctx._s 16 (13 : I64) (u64ToU32 (← u64Shr new_ctr (32 : U64)))
      pure (LoopStep.cont (dst, dst__off, h, Int64.ofInt nDone + (1 : I64),
        (chachaQR 857760878 s.w5 s.w9 s.w13).1, (chachaQR 2036477234 s.w6 s.w10 s.w14).2.2.1,
        (chachaQR 1797285236 s.w7 s.w11 s.w15).2.2.1, (chachaQR 857760878 s.w5 s.w9 s.w13).2.2.2,
        (chachaQR 2036477234 s.w6 s.w10 s.w14).2.2.2, (chachaQR 1797285236 s.w7 s.w11 s.w15).2.2.2,
        (chachaQR 2036477234 s.w6 s.w10 s.w14).1, (chachaQR 1797285236 s.w7 s.w11 s.w15).1,
        (chachaQR 857760878 s.w5 s.w9 s.w13).2.1, (chachaQR 2036477234 s.w6 s.w10 s.w14).2.1,
        (chachaQR 1797285236 s.w7 s.w11 s.w15).2.1, (chachaQR 857760878 s.w5 s.w9 s.w13).2.2.1,
        src, ctx._s))
  have hstep := hsb_eq jp
  dsimp only [jp] at hstep
  rw [r13, r12] at hstep
  rw [hstep]
  -- Bounds check for `dst__off + 64 <= dst1.size`
  have hdst1_len : sliceLen dst1 = .ok (Int64.ofInt dst.size) := by
    rw [sliceLen_of_lt dst1 (hsz1 ▸ hdst_small), hsz1]
  rw [hdst1_len, bind_ok, hdoff_add]
  simp only [show ¬ ((64 : I64) < (0 : I64)) by decide, hnot_gt, decide_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  -- Counter increment
  rw [bind_ok]
  have hshl32 : u64Shl (u32ToU64 s.w13) (32 : U64) = .ok (UInt32.toUInt64 s.w13 <<< 32) := by
    unfold u64Shl u32ToU64; simp
  rw [hshl32, bind_ok, bind_ok]
  let newCtr : U64 := stateCtr64 s + (1 : U64)
  have hnc_eq : ((UInt32.toUInt64 s.w13 <<< 32 ||| u32ToU64 s.w12) + (1 : U64)) = newCtr :=
    congrArg (· + (1 : U64)) (u64_shl32_or_eq s.w13 s.w12)
  rw [hnc_eq]
  generalize hnc_def : newCtr = nc
  obtain ⟨h1, hw12, hsA1, hr12', hp12', hfr12⟩ := writeArrU32LE_16_spec (i := 12) nc.toUInt32 hsA (by decide)
  rw [show writeArrU32LE h ctx._s 16 (12 : I64) (u64ToU32 nc) = .ok h1 from hw12, bind_ok]
  have hshr32 : u64Shr nc (32 : U64) = .ok (nc >>> 32) := by unfold u64Shr; simp
  rw [hshr32, bind_ok]
  have hhi_eq : u64ToU32 (nc >>> 32) = UInt32.ofNat (nc.toNat / 2 ^ 32) := u64_shr32_toUInt32_eq nc
  rw [hhi_eq]
  obtain ⟨h2, hw13, hsA2, hr13', hp13', hfr13⟩ := writeArrU32LE_16_spec (i := 13) (UInt32.ofNat (nc.toNat / 2 ^ 32)) hsA1 (by decide)
  rw [show writeArrU32LE h1 ctx._s 16 (13 : I64) (UInt32.ofNat (nc.toNat / 2 ^ 32)) = .ok h2 from hw13, bind_ok]
  subst hnc_def
  have hfr12_s : ∀ k, k ≠ ctx._s.alloc → h2 k = h k := fun k hk => (hfr13 k hk).trans (hfr12 k hk)
  have hst_next : ccCtxState h2 ctx (stateAdvanceCtr s 1) off isIetf isFinal := by
    have hsAt0 : ccStateAt h ctx._s s := ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
    have hsAt1 := ccStateAt_update_12 hsAt0 hr12' hp12'
    have hsAt2 := ccStateAt_update_13 hsAt1 hr13' hp13'
    refine ⟨⟨⟨hsb, hso, hsf, hsi, hse, hbo, hbf, hbi, hbe, hof, hoi, hoe, hfi, hfe, hie⟩,
      hsA2,
      bytesAlloc_congr (hfr12_s _ hsb.symm).symm hbA,
      bytesAlloc_congr (hfr12_s _ hso.symm).symm hoA,
      bytesAlloc_congr (hfr12_s _ hsf.symm).symm hfA,
      bytesAlloc_congr (hfr12_s _ hsi.symm).symm hiA,
      bytesAlloc_congr (hfr12_s _ hse.symm).symm heA⟩,
      hsAt2,
      by rw [readI64LE_congr (hfr12_s _ hso.symm)]; exact hoAt,
      by rw [readBoolByte_congr (hfr12_s _ hsf.symm)]; exact hfAt,
      by rw [readBoolByte_congr (hfr12_s _ hsi.symm)]; exact hiAt,
      by rw [readBoolByte_congr (hfr12_s _ hse.symm)]; exact heAt⟩
  rw [hn_succ]
  refine ⟨dst1, h2, hsz1, rfl, ?_, hdst1_out, hst_next, hfr12_s⟩
  intro d hd
  constructor
  · intro hnone
    have h1 := hdst1_in d hd
    subst hnone; exact h1
  · intro b hsome
    have h1 := hdst1_in d hd
    subst hsome; exact h1

private theorem stream_blocks_outer_loop_spec
    (rem : Nat) (outerFuel innerFuel : Nat) (h : SepHeap) (ctx : _chacha20_Context)
    (dst : OdinSlice U8) (src : Option (OdinSlice U8))
    (nDone nrBlocks : Nat) (s : ChaChaState) (off : I64) (isIetf isFinal : Bool)
    (hrem : nDone + rem = nrBlocks)
    (hconst : s.w0 = 1634760805 ∧ s.w1 = 857760878 ∧ s.w2 = 2036477234 ∧ s.w3 = 1797285236)
    (hst : ccCtxState h ctx s off isIetf isFinal)
    (hno_wrap : s.w12.toNat + rem ≤ 2 ^ 32)
    (hdst : 64 * nrBlocks ≤ dst.size) (hdst_small : dst.size < 2 ^ 63)
    (hsrc : ∀ b, src = some b → 64 * rem ≤ b.size ∧ b.size < 2 ^ 63)
    (hfuel_inner : 9 < innerFuel) (hfuel_outer : rem < outerFuel) :
    let t1 := chachaQR (857760878 : U32) s.w5 s.w9 s.w13
    let t2 := chachaQR (2036477234 : U32) s.w6 s.w10 s.w14
    let t3 := chachaQR (1797285236 : U32) s.w7 s.w11 s.w15
    ∃ dst' : OdinSlice U8, ∃ h' : SepHeap, ∃ hsz : dst'.size = dst.size,
      whileLoop (ρ := OdinSlice U8 × SepHeap) outerFuel
        (streamOuterCond (Int64.ofInt nrBlocks)) (streamOuterBody innerFuel ctx)
        (dst, Int64.ofInt (64 * nDone : Nat), h, Int64.ofInt nDone, t1.1, t2.2.2.1, t3.2.2.1, t1.2.2.2, t2.2.2.2, t3.2.2.2,
          t2.1, t3.1, t1.2.1, t2.2.1, t3.2.1, t1.2.2.1, src, ctx._s) =
        .ok (.done (dst', Int64.ofInt (64 * nrBlocks : Nat), h', Int64.ofInt nrBlocks,
          t1.1, t2.2.2.1, t3.2.2.1, t1.2.2.2, t2.2.2.2, t3.2.2.2, t2.1, t3.1, t1.2.1, t2.2.1, t3.2.1, t1.2.2.1,
          src.map (fun b => b.extract (64 * rem) b.size), ctx._s)) ∧
      (∀ i : Nat, (hi : i < 64 * rem) →
        dst'[64 * nDone + i]'(by omega) =
          (streamBlocksBytes s src rem)[i]'(by
            rw [streamBlocksBytes_length s src rem (fun b hb => (hsrc b hb).1)]; exact hi)) ∧
      (∀ i : Nat, (hi : i < dst.size) → (i < 64 * nDone ∨ 64 * nrBlocks ≤ i) →
        dst'[i]'(by omega) = dst[i]'hi) ∧
      ccCtxState h' ctx (stateAdvanceCtr s (UInt64.ofNat rem)) off isIetf isFinal ∧
      (∀ k : AllocId, k ≠ ctx._s.alloc → h' k = h k) := by
  induction rem generalizing outerFuel h dst src nDone s with
  | zero =>
    cases outerFuel with
    | zero => omega
    | succ fuel' =>
      have hn_eq : nDone = nrBlocks := by omega
      subst hn_eq
      dsimp only
      unfold whileLoop streamOuterCond
      have hnot : ¬ (Int64.ofInt nDone < Int64.ofInt nDone) := fun hlt => by
        have := Int64.lt_iff_toInt_lt.mp hlt; omega
      have hsrc_map : src.map (fun b => b.extract (64 * 0) b.size) = src := by
        cases src with
        | none => rfl
        | some b =>
          simp only [Option.map_some, Option.some.injEq, Nat.mul_zero]
          apply Array.ext
          · simp
          · intro i _ _; simp
      have hadv0 : stateAdvanceCtr s (UInt64.ofNat 0) = s := stateAdvanceCtr_zero s
      refine ⟨dst, h, rfl, ?_, fun i hi => by omega, fun i hi _ => rfl, by rw [hadv0]; exact hst, fun _ _ => rfl⟩
      rw [hsrc_map]
      simp only [Pure.pure, bind_ok, hnot, decide_false, Bool.not_false, ↓reduceIte]
  | succ rem' ih =>
    cases outerFuel with
    | zero => omega
    | succ fuel' =>
      dsimp only
      unfold whileLoop
      have hlt_n : Int64.ofInt nDone < Int64.ofInt nrBlocks := by
        apply Int64.lt_iff_toInt_lt.mpr
        rw [int64_toInt_ofInt_of_range (by omega) (by omega),
            int64_toInt_ofInt_of_range (by omega) (by omega)]
        omega
      have hcond_t : streamOuterCond (Int64.ofInt nrBlocks)
          (dst, Int64.ofInt (64 * nDone : Nat), h, Int64.ofInt nDone,
           (chachaQR 857760878 s.w5 s.w9 s.w13).1, (chachaQR 2036477234 s.w6 s.w10 s.w14).2.2.1,
           (chachaQR 1797285236 s.w7 s.w11 s.w15).2.2.1, (chachaQR 857760878 s.w5 s.w9 s.w13).2.2.2,
           (chachaQR 2036477234 s.w6 s.w10 s.w14).2.2.2, (chachaQR 1797285236 s.w7 s.w11 s.w15).2.2.2,
           (chachaQR 2036477234 s.w6 s.w10 s.w14).1, (chachaQR 1797285236 s.w7 s.w11 s.w15).1,
           (chachaQR 857760878 s.w5 s.w9 s.w13).2.1, (chachaQR 2036477234 s.w6 s.w10 s.w14).2.1,
           (chachaQR 1797285236 s.w7 s.w11 s.w15).2.1, (chachaQR 857760878 s.w5 s.w9 s.w13).2.2.1,
           src, ctx._s) = .ok true := by
        unfold streamOuterCond; simp [Pure.pure, hlt_n]
      rw [hcond_t, bind_ok]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨dst1, h2, hsz1, hbody_eq, hdst1_in, hdst1_out, hst_next, hfr12_s⟩ :=
        streamOuterBody_step_spec innerFuel h ctx dst src nDone s off isIetf isFinal
          hconst hst (by omega) hdst_small
          (fun b hb => ⟨by have := (hsrc b hb).1; omega, (hsrc b hb).2⟩) hfuel_inner
      rw [hbody_eq, bind_ok]
      -- Case split: `rem' = 0` (final block — loop exits immediately without needing w13 unchanged!) vs `rem' > 0`
      cases rem' with
      | zero =>
        cases fuel' with
        | zero => omega
        | succ fuel'' =>
          have hn1_eq : nDone + 1 = nrBlocks := by omega
          unfold whileLoop streamOuterCond
          have hnot_lt : ¬ (Int64.ofInt ((nDone + 1 : Nat) : Int) < Int64.ofInt nrBlocks) := fun hlt => by
            have := Int64.lt_iff_toInt_lt.mp hlt
            rw [int64_toInt_ofInt_of_range (by omega) (by omega),
                int64_toInt_ofInt_of_range (by omega) (by omega)] at this
            omega
          simp only [Pure.pure, bind_ok, hnot_lt, decide_false, Bool.not_false, ↓reduceIte]
          refine ⟨dst1, h2, hsz1, ?_, ?_, ?_, hst_next, hfr12_s⟩
          · simp only [hn1_eq]
          · intro i hi
            have hi64 : i < 64 := by omega
            cases src with
            | none =>
              rw [(hdst1_in i hi64).1 rfl]
              simp only [streamBlocksBytes, chacha20StateBlocks, List.append_nil]
            | some b =>
              rw [(hdst1_in i hi64).2 b rfl]
              have hb64 := (hsrc b rfl).1
              simp only [streamBlocksBytes, chacha20StateBlocks, List.append_nil]
              rw [xorBytesList_getElem _ _ i
                (by rw [List.length_take, Array.length_toList]; omega)
                (by rw [stateToBytes64List_length]; exact hi64)]
              simp only [List.getElem_take, Array.getElem_toList]
          · intro i hi hout
            exact hdst1_out i hi (by omega)
      | succ rem'' =>
        have hno1 : s.w12.toNat + 1 < 2 ^ 32 := by
          clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s ih
          omega
        have hw13_eq : (stateAdvanceCtr s 1).w13 = s.w13 := stateAdvanceCtr_one_w13_eq s hno1
        have hw12_eq : (stateAdvanceCtr s 1).w12.toNat = s.w12.toNat + 1 := stateAdvanceCtr_one_w12 s hno1
        have hno_next : (stateAdvanceCtr s 1).w12.toNat + (rem'' + 1) ≤ 2 ^ 32 := by
          rw [hw12_eq]
          clear hw12_eq hw13_eq hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s ih
          omega
        clear hw12_eq
        have hsrc_next : ∀ b, src.map (fun b => b.extract 64 b.size) = some b →
            64 * (rem'' + 1) ≤ b.size ∧ b.size < 2 ^ 63 := by
          intro b' hb'
          cases src with
          | none => cases hb'
          | some b =>
            simp only [Option.map_some, Option.some.injEq] at hb'
            subst hb'
            obtain ⟨hb64, hbsm⟩ := hsrc b rfl
            simp only [Array.size_extract]
            clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hw13_eq hno_next hsrc ih
            omega
        obtain ⟨dst', h', hsz', hloop_rec, hrec_in, hrec_out, hst_fin, hfr_rec⟩ :=
          ih fuel' h2 dst1 (src.map (fun b => b.extract 64 b.size)) (nDone + 1) (stateAdvanceCtr s 1)
            (by clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hw13_eq hno_next hsrc_next ih; omega)
            hconst hst_next hno_next
            (by rw [hsz1]; exact hdst) (by rw [hsz1]; exact hdst_small) hsrc_next
            (Nat.lt_of_succ_lt_succ hfuel_outer)
        -- Since w5, w9, w13, w6, w10, w14, w7, w11, w15 are unchanged, `t1, t2, t3` match identically!
        have hw13_t1 : chachaQR (857760878 : U32) (stateAdvanceCtr s 1).w5 (stateAdvanceCtr s 1).w9 (stateAdvanceCtr s 1).w13 =
            chachaQR (857760878 : U32) s.w5 s.w9 s.w13 := by
          change chachaQR _ s.w5 s.w9 (stateAdvanceCtr s 1).w13 = _; rw [hw13_eq]
        simp only [hw13_t1] at hloop_rec
        clear hw13_eq hw13_t1 hno_next hno1
        -- Note `src.map extract 64 |>.map extract (64*(rem''+1)) = src.map extract (64*(rem''+2))`
        have h64_sum : 64 + 64 * (rem'' + 1) = 64 * (rem'' + 1 + 1) := by
          clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hsrc_next ih
          omega
        have hmap_comp : (src.map (fun b => b.extract 64 b.size)).map (fun b => b.extract (64 * (rem'' + 1)) b.size) =
            src.map (fun b => b.extract (64 * (rem'' + 1 + 1)) b.size) := by
          rw [option_extract_comp, h64_sum]
        rw [hmap_comp] at hloop_rec
        have hlt64_rem : rem'' + 1 + 1 < 2 ^ 64 := by
          clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next ih
          omega
        have hadv_eq : stateAdvanceCtr (stateAdvanceCtr s 1) (UInt64.ofNat (rem'' + 1)) =
            stateAdvanceCtr s (UInt64.ofNat (rem'' + 1 + 1)) :=
          stateAdvanceCtr_step_succ s (rem'' + 1) hlt64_rem
        refine ⟨dst', h', hsz'.trans hsz1, hloop_rec, ?_, ?_, hadv_eq ▸ hst_fin,
          fun k hk => (hfr_rec k hk).trans (hfr12_s k hk)⟩
        · intro i hi
          by_cases h64 : i < 64
          · have hlt_d1 : 64 * nDone + i < dst1.size := by
              rw [hsz1]; clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq ih; omega
            have hlt_out : 64 * nDone + i < 64 * (nDone + 1) ∨ 64 * nrBlocks ≤ 64 * nDone + i :=
              Or.inl (by clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq ih; omega)
            rw [hrec_out (64 * nDone + i) hlt_d1 hlt_out]
            have hlt64 : i < (stateToBytes64List (chacha20BlockWords s)).length := by
              rw [stateToBytes64List_length]; exact h64
            unfold streamBlocksBytes chacha20StateBlocks
            cases src with
            | none =>
              rw [(hdst1_in i h64).1 rfl, List.getElem_append_left hlt64]
            | some b =>
              rw [(hdst1_in i h64).2 b rfl]
              have hb_sz := (hsrc b rfl).1
              rw [xorBytesList_getElem _ _ i
                (by rw [List.length_take, Array.length_toList]; clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq ih; omega)
                (by rw [List.length_append, stateToBytes64List_length]; clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq ih; omega)]
              simp only [List.getElem_take, Array.getElem_toList]
              rw [List.getElem_append_left hlt64]
          · have hi_sub : i - 64 < 64 * (rem'' + 1) := by
              clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq ih; omega
            have hrec := hrec_in (i - 64) hi_sub
            have hidx_eq : 64 * nDone + i = 64 * (nDone + 1) + (i - 64) := by
              clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq hrec ih; omega
            have hlt_dst' : 64 * nDone + i < dst'.size := by
              rw [hsz', hsz1]; clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq hrec ih; omega
            rw [show dst'[64 * nDone + i]'hlt_dst' = dst'[64 * (nDone + 1) + (i - 64)]'(hidx_eq ▸ hlt_dst') from
              array_getElem_eq_of_index_eq hidx_eq _ _, hrec]
            have hge64 : (stateToBytes64List (chacha20BlockWords s)).length ≤ i := by
              rw [stateToBytes64List_length]; exact Nat.le_of_not_lt h64
            cases src with
            | none =>
              change (chacha20StateBlocks (stateAdvanceCtr s 1) (rem'' + 1))[i - 64]'(by rw [chacha20StateBlocks_length]; exact hi_sub) =
                (stateToBytes64List (chacha20BlockWords s) ++ chacha20StateBlocks (stateAdvanceCtr s 1) (rem'' + 1))[i]'(by rw [List.length_append, stateToBytes64List_length, chacha20StateBlocks_length]; clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq hrec ih; omega)
              rw [List.getElem_append_right hge64]
              simp only [stateToBytes64List_length]
            | some b =>
              have hb_sz := (hsrc b rfl).1
              have hl1 : i - 64 < ((b.extract 64 b.size).toList.take (64 * (rem'' + 1))).length := by
                rw [List.length_take, Array.length_toList, Array.size_extract]; clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq hrec ih; omega
              have hl2 : i - 64 < (chacha20StateBlocks (stateAdvanceCtr s 1) (rem'' + 1)).length := by
                rw [chacha20StateBlocks_length]; exact hi_sub
              have hr1 : i < (b.toList.take (64 * (rem'' + 1 + 1))).length := by
                rw [List.length_take, Array.length_toList]; clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq hrec ih; omega
              have hr2 : i < (stateToBytes64List (chacha20BlockWords s) ++ chacha20StateBlocks (stateAdvanceCtr s 1) (rem'' + 1)).length := by
                rw [List.length_append, stateToBytes64List_length, chacha20StateBlocks_length]; clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq hrec ih; omega
              change (xorBytesList ((b.extract 64 b.size).toList.take (64 * (rem'' + 1))) (chacha20StateBlocks (stateAdvanceCtr s 1) (rem'' + 1)))[i - 64]'(by rw [xorBytesList_length]; exact Nat.lt_min.mpr ⟨hl1, hl2⟩) =
                (xorBytesList (b.toList.take (64 * (rem'' + 1 + 1))) (stateToBytes64List (chacha20BlockWords s) ++ chacha20StateBlocks (stateAdvanceCtr s 1) (rem'' + 1)))[i]'(by rw [xorBytesList_length]; exact Nat.lt_min.mpr ⟨hr1, hr2⟩)
              rw [xorBytesList_getElem _ _ (i - 64) hl1 hl2, xorBytesList_getElem _ _ i hr1 hr2]
              simp only [List.getElem_take, Array.getElem_toList, Array.getElem_extract]
              rw [List.getElem_append_right hge64]
              simp only [stateToBytes64List_length]
              congr 1
              apply array_getElem_eq_of_index_eq; exact Nat.add_sub_of_le (Nat.le_of_not_lt h64)
        · intro i hi hout
          have hi1 : i < dst1.size := hsz1 ▸ hi
          have hout_rec : i < 64 * (nDone + 1) ∨ 64 * nrBlocks ≤ i := by
            cases hout with
            | inl h => exact Or.inl (by clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq ih; omega)
            | inr h => exact Or.inr h
          have hout_1 : i < 64 * nDone ∨ 64 * nDone + 64 ≤ i := by
            cases hout with
            | inl h => exact Or.inl h
            | inr h => exact Or.inr (by clear hst hst_next hconst hbody_eq hdst1_in hdst1_out hfr12_s hloop_rec hrec_in hrec_out hst_fin hfr_rec hmap_comp hsrc_next hadv_eq ih; omega)
          rw [hrec_out i hi1 hout_rec, hdst1_out i hi hout_1]

set_option maxRecDepth 2048 in
private theorem ref_stream_blocks_eq (fuel : Nat) (h : SepHeap) (ctx : _chacha20_Context)
    (dst : OdinSlice U8) (src : Option (OdinSlice U8)) (nr_blocks : I64) :
    ref_stream_blocks fuel h ctx dst src nr_blocks = (do
      let h ← _chacha20_check_counter_limit h ctx nr_blocks
      let t1 ← ref_quarter_round (857760878 : U32)
        (← readArrU32LE h ctx._s 16 (5 : I64)) (← readArrU32LE h ctx._s 16 (9 : I64)) (← readArrU32LE h ctx._s 16 (13 : I64))
      let t2 ← ref_quarter_round (2036477234 : U32)
        (← readArrU32LE h ctx._s 16 (6 : I64)) (← readArrU32LE h ctx._s 16 (10 : I64)) (← readArrU32LE h ctx._s 16 (14 : I64))
      let t3 ← ref_quarter_round (1797285236 : U32)
        (← readArrU32LE h ctx._s 16 (7 : I64)) (← readArrU32LE h ctx._s 16 (11 : I64)) (← readArrU32LE h ctx._s 16 (15 : I64))
      match ← whileLoop fuel (streamOuterCond nr_blocks) (streamOuterBody fuel ctx)
        (dst, (0 : I64), h, (0 : I64), t1.1, t2.2.2.1, t3.2.2.1, t1.2.2.2, t2.2.2.2, t3.2.2.2,
          t2.1, t3.1, t1.2.1, t2.2.1, t3.2.1, t1.2.2.1, src, ctx._s) with
      | .ret r => pure r
      | .done st => pure (st.1, st.2.2.1)) := rfl

theorem ref_stream_blocks_spec
    (fuel : Nat) (h : SepHeap) (ctx : _chacha20_Context)
    (dst : OdinSlice U8) (src : Option (OdinSlice U8))
    (nrBlocks : Nat) (s : ChaChaState) (off : I64) (isIetf : Bool)
    (hconst : s.w0 = 1634760805 ∧ s.w1 = 857760878 ∧ s.w2 = 2036477234 ∧ s.w3 = 1797285236)
    (hst : ccCtxState h ctx s off isIetf false)
    (hno_wrap : s.w12.toNat + nrBlocks ≤ 2 ^ 32)
    (hlim : if isIetf then s.w12.toNat + nrBlocks ≤ 2 ^ 32
            else (stateCtr64 s).toNat + nrBlocks ≤ 2 ^ 64)
    (hdst : 64 * nrBlocks ≤ dst.size) (hdst_small : dst.size < 2 ^ 63)
    (hsrc : ∀ b, src = some b → 64 * nrBlocks ≤ b.size ∧ b.size < 2 ^ 63)
    (hfuel_inner : 9 < fuel) (hfuel_outer : nrBlocks < fuel) :
    ∃ dst' : OdinSlice U8, ∃ h' : SepHeap, dst'.size = dst.size ∧
      ref_stream_blocks fuel h ctx dst src (Int64.ofInt nrBlocks) = .ok (dst', h') ∧
      (dst'.extract 0 (64 * nrBlocks) = (streamBlocksBytes s src nrBlocks).toArray) ∧
      (dst'.extract (64 * nrBlocks) dst.size = dst.extract (64 * nrBlocks) dst.size) ∧
      ccCtxState h' ctx (stateAdvanceCtr s (UInt64.ofNat nrBlocks)) off isIetf
        (if isIetf then decide (s.w12.toNat + nrBlocks = 2 ^ 32)
         else decide ((stateCtr64 s).toNat + nrBlocks = 2 ^ 64)) ∧
      ccCtxFrame ctx h h' := by
  rw [ref_stream_blocks_eq]
  obtain ⟨h1, hchk, hst1, hfr1⟩ :=
    chacha20_check_counter_limit_spec h ctx s off isIetf nrBlocks hst (by omega) hlim
  rw [hchk, bind_ok]
  have hsAt1 := hst1.2.1
  rw [hsAt1.2.2.2.2.2.1, bind_ok, hsAt1.2.2.2.2.2.2.2.2.2.1, bind_ok,
      hsAt1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, bind_ok, ref_quarter_round_spec, bind_ok,
      hsAt1.2.2.2.2.2.2.1, bind_ok, hsAt1.2.2.2.2.2.2.2.2.2.2.1, bind_ok,
      hsAt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, bind_ok, ref_quarter_round_spec, bind_ok,
      hsAt1.2.2.2.2.2.2.2.1, bind_ok, hsAt1.2.2.2.2.2.2.2.2.2.2.2.1, bind_ok,
      hsAt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, bind_ok, ref_quarter_round_spec, bind_ok]
  obtain ⟨dst', h2, hsz, hlp, hin, hout, hst2, hfr2⟩ :=
    stream_blocks_outer_loop_spec nrBlocks fuel fuel h1 ctx dst src 0 nrBlocks s off isIetf _
      (Nat.zero_add nrBlocks) hconst hst1 hno_wrap hdst hdst_small hsrc hfuel_inner hfuel_outer
  have hlen_sbb := streamBlocksBytes_length s src nrBlocks (fun b hb => (hsrc b hb).1)
  refine ⟨dst', h2, hsz, ?_, ?_, ?_, hst2, ?_⟩
  · simp only [Nat.mul_zero] at hlp
    rw [show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) from rfl, hlp, bind_ok]
    rfl
  · apply Array.ext
    · simp only [Array.size_extract, List.size_toArray, hsz, hlen_sbb]; omega
    · intro i hi1 hi2
      have hi64 : i < 64 * nrBlocks := by simp only [List.size_toArray, hlen_sbb] at hi2; exact hi2
      simp only [Array.getElem_extract, Nat.zero_add, List.getElem_toArray]
      simpa only [Nat.mul_zero, Nat.zero_add] using hin i hi64
  · apply Array.ext
    · simp only [Array.size_extract, hsz]
    · intro i hi1 hi2
      simp only [Array.getElem_extract]
      exact hout (64 * nrBlocks + i) (by simp only [Array.size_extract] at hi2; omega) (Or.inr (by omega))
  · intro k hks hkb hko hkf hki hke
    exact (hfr2 k hks).trans (hfr1 k hks hkb hko hkf hki hke)

-- ============================================================================
-- Section 5: Poly1305 Bridge (rfl from Poly1305MacProof) & _update_mac_pad16
-- ============================================================================

private def toMacCtx (c : poly1305_Context) : Poly1305MacCaptured.Context :=
  ⟨c._r, c._a, c._s, c._buffer, c._leftover, c._is_initialized⟩

private theorem p1305_init_bridge (h : SepHeap) (sb : AllocId) (ctx : poly1305_Context) (key : OdinSlice U8) :
    poly1305_init h sb ctx key = Poly1305MacCaptured.init h sb (toMacCtx ctx) key := rfl

private theorem p1305_update_bridge (fuel : Nat) (h : SepHeap) (sb : AllocId) (ctx : poly1305_Context) (data : OdinSlice U8) :
    poly1305_update fuel h sb ctx data = Poly1305MacCaptured.update fuel h sb (toMacCtx ctx) data := rfl

private theorem p1305_final_bridge (fuel : Nat) (h : SepHeap) (sb : AllocId) (ctx : poly1305_Context) (dst : OdinSlice U8) :
    poly1305_final fuel h sb ctx dst = Poly1305MacCaptured.final fuel h sb (toMacCtx ctx) dst := rfl

private theorem p1305_reset_bridge (h : SepHeap) (ctx : poly1305_Context) :
    poly1305_reset h ctx = Poly1305MacCaptured.reset h (toMacCtx ctx) := rfl

private theorem p1305_init_spec
    (h : SepHeap) (sb : AllocId) (ctx : poly1305_Context) (key : OdinSlice U8)
    (halloc : p1305CtxAlloc h ctx) (hfresh : stackFresh h sb 1) (hkey : key.size = 32) :
    ∃ h' : SepHeap,
      poly1305_init h sb ctx key = .ok h' ∧
      p1305CtxState h' ctx (keyClampR key) (keyPadS key) 0 [] ∧
      p1305CtxFrame ctx h h' := by
  rw [p1305_init_bridge]
  exact Poly1305MacProof.poly1305_init_spec h sb (toMacCtx ctx) key halloc hfresh hkey

private theorem p1305_update_spec
    (fuel : Nat) (h : SepHeap) (sb : AllocId) (ctx : poly1305_Context) (data : OdinSlice U8)
    (r s acc : Nat) (buf : List U8)
    (hst : p1305CtxState h ctx r s acc buf)
    (hfresh : stackFresh h sb 1)
    (hsmall : data.size < 2 ^ 63)
    (hfuel : data.size / 16 + 1 < fuel) :
    let all := buf ++ data.toList
    let k := all.length / 16
    ∃ h' : SepHeap,
      poly1305_update fuel h sb ctx data = .ok h' ∧
      p1305CtxState h' ctx r s (poly1305FullBlocksAcc r 1 k acc (all.take (16 * k))) (all.drop (16 * k)) ∧
      p1305CtxFrame ctx h h' := by
  rw [p1305_update_bridge]
  exact Poly1305MacProof.poly1305_update_spec fuel h sb (toMacCtx ctx) data r s acc buf hst hfresh hsmall hfuel

private theorem p1305_final_spec
    (fuel : Nat) (h : SepHeap) (sb : AllocId) (ctx : poly1305_Context) (dst : OdinSlice U8)
    (r s acc : Nat) (buf : List U8)
    (hst : p1305CtxState h ctx r s acc buf)
    (hfresh : stackFresh h sb 1)
    (hdst : dst.size = 16)
    (hfuel : 16 < fuel) :
    ∃ dst' : OdinSlice U8, ∃ h' : SepHeap,
      poly1305_final fuel h sb ctx dst = .ok (dst', h') ∧
      dst' = natTo16LeBytes ((poly1305BlocksAcc r acc buf + s) % 2 ^ 128) ∧
      p1305CtxSanitized h' ctx ∧
      p1305CtxFrame ctx h h' := by
  rw [p1305_final_bridge]
  exact Poly1305MacProof.poly1305_final_spec fuel h sb (toMacCtx ctx) dst r s acc buf hst hfresh hdst hfuel

private theorem i64_and_15_eq_mod16 (n : Nat) (hn : n < 2 ^ 63) :
    (Int64.ofInt n &&& (15 : I64)) = Int64.ofInt ((n % 16 : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  have h1 : (Int64.ofInt n &&& (15 : I64)).toBitVec.toNat = n % 16 := by
    change (BitVec.ofInt 64 (n : Int) &&& BitVec.ofInt 64 15).toNat = n % 16
    rw [BitVec.toNat_and]
    have hbn : (BitVec.ofInt 64 (n : Int)).toNat = n := by
      rw [BitVec.toNat_ofInt]
      have hmod : (n : Int) % (2 ^ 64 : Int) = (n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      change ((n : Int) % (2 ^ 64 : Int)).toNat = n
      rw [hmod]; rfl
    have hb15 : (BitVec.ofInt 64 15).toNat = 15 := rfl
    rw [hbn, hb15]
    exact Nat.and_two_pow_sub_one_eq_mod n 4
  have h2 : (Int64.ofInt ((n % 16 : Nat) : Int)).toInt = ((n % 16 : Nat) : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  rw [h2]
  unfold Int64.toInt BitVec.toInt
  rw [h1]
  have hlt : 2 * (n % 16) < 2 ^ 64 := by omega
  simp only [hlt, ↓reduceIte]

theorem update_mac_pad16_spec
    (fuel : Nat) (h : SepHeap) (sb : AllocId) (ctx : poly1305_Context)
    (xLen : Nat) (r s acc : Nat) (buf : List U8)
    (hst : p1305CtxState h ctx r s acc buf)
    (hfresh : stackFresh h sb 1)
    (hsmall : xLen < 2 ^ 63)
    (hfuel : 1 < fuel) :
    let all := buf ++ (pad16Bytes xLen).toList
    let k := all.length / 16
    ∃ h' : SepHeap,
      _update_mac_pad16 fuel h sb ctx (Int64.ofInt xLen) = .ok h' ∧
      p1305CtxState h' ctx r s (poly1305FullBlocksAcc r 1 k acc (all.take (16 * k))) (all.drop (16 * k)) ∧
      p1305CtxFrame ctx h h' := by
  unfold _update_mac_pad16
  dsimp only
  have h15 : ((16 : I64) - (1 : I64)) = (15 : I64) := rfl
  rw [h15, i64_and_15_eq_mod16 xLen hsmall]
  have hsub : (16 : I64) - Int64.ofInt ((xLen % 16 : Nat) : Int) = Int64.ofInt ((16 - xLen % 16 : Nat) : Int) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_sub, int64_toInt_ofInt_of_range (by omega) (by omega),
        int64_toInt_ofInt_of_range (by omega) (by omega)]
    change Int.bmod ((16 : Int) - ((xLen % 16 : Nat) : Int)) (2 ^ 64) = _
    have hm : ((16 : Int) - ((xLen % 16 : Nat) : Int)) % ((2 ^ 64 : Nat) : Int) = ((16 - xLen % 16 : Nat) : Int) := by
      have : (16 : Int) - ((xLen % 16 : Nat) : Int) = ((16 - xLen % 16 : Nat) : Int) := by omega
      rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.bmod, hm]; split <;> omega
  rw [hsub]
  by_cases hmod0 : xLen % 16 = 0
  · have hpl : Int64.ofInt ((16 - xLen % 16 : Nat) : Int) = (16 : I64) := by rw [hmod0]; rfl
    rw [hpl]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hpad0 : pad16Bytes xLen = #[] := by unfold pad16Bytes pad16Len; simp [hmod0]
    have hbl := hst.2.2.2.2.2.1
    have hdiv0 : buf.length / 16 = 0 := by omega
    refine ⟨h, rfl, ?_, fun _ _ _ _ _ _ _ => rfl⟩
    simp only [hpad0, Array.toList_empty, List.append_nil, hdiv0, Nat.mul_zero, List.drop_zero, poly1305FullBlocksAcc]
    rcases hst with ⟨h1, h2, h3, ⟨a0, a1, a2, hfe, ht, hev⟩, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, ⟨a0, a1, a2, hfe, ht, by rw [Nat.mod_mod]; exact hev⟩, h5, h6, h7, h8⟩
  · have hpl_ne : (Int64.ofInt ((16 - xLen % 16 : Nat) : Int) != (16 : I64)) = true := by
      apply bne_iff_ne.mpr
      intro heq
      have := congrArg Int64.toInt heq
      rw [int64_toInt_ofInt_of_range (by omega) (by omega)] at this
      change ((16 - xLen % 16 : Nat) : Int) = 16 at this
      omega
    rw [hpl_ne]; simp only [↓reduceIte]
    have hpad_len : pad16Len xLen = 16 - xLen % 16 := by unfold pad16Len; simp [hmod0]
    have hsub_pad : sliceSub _PAD.toArray (0 : I64) (Int64.ofInt ((16 - xLen % 16 : Nat) : Int)) =
        .ok (pad16Bytes xLen) := by
      have h1 := sliceSub_of_bounds _PAD.toArray 0 (16 - xLen % 16) (by omega) (by simp [_PAD]) (by simp [_PAD])
      rw [show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) from rfl, h1]
      apply congrArg Result.ok
      apply Array.ext
      · simp [_PAD, pad16Bytes, hpad_len]
      · intro i hi1 hi2
        simp [_PAD, pad16Bytes]
    rw [hsub_pad, bind_ok]
    have hp_sz : (pad16Bytes xLen).size = 16 - xLen % 16 := by simp [pad16Bytes, hpad_len]
    obtain ⟨h', hupd, hst', hfr'⟩ :=
      p1305_update_spec fuel h (sb + 0) ctx (pad16Bytes xLen) r s acc buf hst hfresh (by omega) (by omega)
    exact ⟨h', by rw [hupd, bind_ok]; rfl, hst', hfr'⟩

-- ============================================================================
-- Section 6: End-to-End ChaCha20-Poly1305 & XChaCha20-Poly1305 AEAD Composition
-- ============================================================================

private theorem allocChaChaCtx_spec (h : SepHeap) (sb : AllocId) (hfresh : stackFresh h sb 6) :
    let sctx : _chacha20_Context :=
      { _s := { alloc := sb + 0, offset := 0 },
        _buffer := { alloc := sb + 1, offset := 0 },
        _off := { alloc := sb + 2, offset := 0 },
        _is_ietf_flavor := { alloc := sb + 3, offset := 0 },
        _is_initialized := { alloc := sb + 4, offset := 0 },
        _is_exhausted := { alloc := sb + 5, offset := 0 } }
    ∃ h1 : SepHeap,
      allocChaChaCtx h sb = .ok (sctx, h1) ∧
      ccCtxAlloc h1 sctx ∧
      (∀ k : AllocId, k ≠ sb + 0 → k ≠ sb + 1 → k ≠ sb + 2 → k ≠ sb + 3 → k ≠ sb + 4 → k ≠ sb + 5 →
        h1 k = h k) := by
  intro sctx
  have hf0 := hfresh 0 (by omega); have hf1 := hfresh 1 (by omega)
  have hf2 := hfresh 2 (by omega); have hf3 := hfresh 3 (by omega)
  have hf4 := hfresh 4 (by omega); have hf5 := hfresh 5 (by omega)
  let h0 : SepHeap := fun k => if k = sb + 0 then some (Array.replicate 64 0) else h k
  let h1 : SepHeap := fun k => if k = sb + 1 then some (Array.replicate 64 0) else h0 k
  let h2 : SepHeap := fun k => if k = sb + 2 then some (Array.replicate 8 0) else h1 k
  let h3 : SepHeap := fun k => if k = sb + 3 then some (Array.replicate 1 0) else h2 k
  let h4 : SepHeap := fun k => if k = sb + 4 then some (Array.replicate 1 0) else h3 k
  let h5 : SepHeap := fun k => if k = sb + 5 then some (Array.replicate 1 0) else h4 k
  have ha0 : allocBlock h (sb + 0) 64 = .ok h0 := by unfold allocBlock; rw [hf0]
  have ha1 : allocBlock h0 (sb + 1) 64 = .ok h1 := by
    unfold allocBlock; have : h0 (sb + 1) = none := by simp [h0, allocId_add_ne (by decide : 1 ≠ 0), hf1]
    rw [this]
  have ha2 : allocBlock h1 (sb + 2) 8 = .ok h2 := by
    unfold allocBlock; have : h1 (sb + 2) = none := by
      simp [h1, h0, allocId_add_ne (by decide : 2 ≠ 1), allocId_add_ne (by decide : 2 ≠ 0), hf2]
    rw [this]
  have ha3 : allocBlock h2 (sb + 3) 1 = .ok h3 := by
    unfold allocBlock; have : h2 (sb + 3) = none := by
      simp [h2, h1, h0, allocId_add_ne (by decide : 3 ≠ 2), allocId_add_ne (by decide : 3 ≠ 1),
        allocId_add_ne (by decide : 3 ≠ 0), hf3]
    rw [this]
  have ha4 : allocBlock h3 (sb + 4) 1 = .ok h4 := by
    unfold allocBlock; have : h3 (sb + 4) = none := by
      simp [h3, h2, h1, h0, allocId_add_ne (by decide : 4 ≠ 3), allocId_add_ne (by decide : 4 ≠ 2),
        allocId_add_ne (by decide : 4 ≠ 1), allocId_add_ne (by decide : 4 ≠ 0), hf4]
    rw [this]
  have ha5 : allocBlock h4 (sb + 5) 1 = .ok h5 := by
    unfold allocBlock; have : h4 (sb + 5) = none := by
      simp [h4, h3, h2, h1, h0, allocId_add_ne (by decide : 5 ≠ 4), allocId_add_ne (by decide : 5 ≠ 3),
        allocId_add_ne (by decide : 5 ≠ 2), allocId_add_ne (by decide : 5 ≠ 1),
        allocId_add_ne (by decide : 5 ≠ 0), hf5]
    rw [this]
  refine ⟨h5, by unfold allocChaChaCtx; rw [ha0, bind_ok, ha1, bind_ok, ha2, bind_ok, ha3, bind_ok, ha4, bind_ok, ha5]; rfl, ?_, ?_⟩
  · refine ⟨⟨allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide),
      allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide),
      allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide),
      allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide),
      allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide)⟩,
      ⟨rfl, Array.replicate 64 0, by simp [h5, h4, h3, h2, h1, h0, sctx], by decide⟩,
      ⟨rfl, Array.replicate 64 0, by simp [h5, h4, h3, h2, h1, sctx, allocId_add_ne (by decide : 1 ≠ 2),
        allocId_add_ne (by decide : 1 ≠ 3), allocId_add_ne (by decide : 1 ≠ 4),
        allocId_add_ne (by decide : 1 ≠ 5)], by decide⟩,
      ⟨rfl, Array.replicate 8 0, by simp [h5, h4, h3, h2, sctx, allocId_add_ne (by decide : 2 ≠ 3),
        allocId_add_ne (by decide : 2 ≠ 4), allocId_add_ne (by decide : 2 ≠ 5)], by decide⟩,
      ⟨rfl, Array.replicate 1 0, by simp [h5, h4, h3, sctx, allocId_add_ne (by decide : 3 ≠ 4),
        allocId_add_ne (by decide : 3 ≠ 5)], by decide⟩,
      ⟨rfl, Array.replicate 1 0, by simp [h5, h4, sctx, allocId_add_ne (by decide : 4 ≠ 5)], by decide⟩,
      ⟨rfl, Array.replicate 1 0, by simp [h5, sctx], by decide⟩⟩
  · intro k h0' h1' h2' h3' h4' h5'
    simp only [h5, h4, h3, h2, h1, h0, h5', h4', h3', h2', h1', h0', ↓reduceIte]

private theorem freeChaChaCtx_spec (h hOrig : SepHeap) (sb : AllocId)
    (hfresh : stackFresh hOrig sb 6)
    (hall : ccCtxAlloc h
      { _s := { alloc := sb + 0, offset := 0 },
        _buffer := { alloc := sb + 1, offset := 0 },
        _off := { alloc := sb + 2, offset := 0 },
        _is_ietf_flavor := { alloc := sb + 3, offset := 0 },
        _is_initialized := { alloc := sb + 4, offset := 0 },
        _is_exhausted := { alloc := sb + 5, offset := 0 } })
    (hfr : ∀ k : AllocId, k ≠ sb + 0 → k ≠ sb + 1 → k ≠ sb + 2 → k ≠ sb + 3 → k ≠ sb + 4 → k ≠ sb + 5 →
      h k = hOrig k) :
    freeChaChaCtx h sb = .ok hOrig := by
  unfold freeChaChaCtx
  rcases hall with ⟨_, ⟨_, b0, hl0, _⟩, ⟨_, b1, hl1, _⟩, ⟨_, b2, hl2, _⟩,
    ⟨_, b3, hl3, _⟩, ⟨_, b4, hl4, _⟩, ⟨_, b5, hl5, _⟩⟩
  dsimp only at hl0 hl1 hl2 hl3 hl4 hl5
  let h5 : SepHeap := fun k => if k = sb + 5 then none else h k
  let h4 : SepHeap := fun k => if k = sb + 4 then none else h5 k
  let h3 : SepHeap := fun k => if k = sb + 3 then none else h4 k
  let h2 : SepHeap := fun k => if k = sb + 2 then none else h3 k
  let h1 : SepHeap := fun k => if k = sb + 1 then none else h2 k
  let h0 : SepHeap := fun k => if k = sb + 0 then none else h1 k
  have hf5 : freeBlock h (sb + 5) = .ok h5 := by unfold freeBlock; rw [hl5]
  have hf4 : freeBlock h5 (sb + 4) = .ok h4 := by
    unfold freeBlock
    have : h5 (sb + 4) = some b4 := by simp only [h5, allocId_add_ne (by decide : 4 ≠ 5), ↓reduceIte, hl4]
    rw [this]
  have hf3 : freeBlock h4 (sb + 3) = .ok h3 := by
    unfold freeBlock
    have : h4 (sb + 3) = some b3 := by
      simp only [h4, h5, allocId_add_ne (by decide : 3 ≠ 4), allocId_add_ne (by decide : 3 ≠ 5), ↓reduceIte, hl3]
    rw [this]
  have hf2 : freeBlock h3 (sb + 2) = .ok h2 := by
    unfold freeBlock
    have : h3 (sb + 2) = some b2 := by
      simp only [h3, h4, h5, allocId_add_ne (by decide : 2 ≠ 3), allocId_add_ne (by decide : 2 ≠ 4),
        allocId_add_ne (by decide : 2 ≠ 5), ↓reduceIte, hl2]
    rw [this]
  have hf1 : freeBlock h2 (sb + 1) = .ok h1 := by
    unfold freeBlock
    have : h2 (sb + 1) = some b1 := by
      simp only [h2, h3, h4, h5, allocId_add_ne (by decide : 1 ≠ 2), allocId_add_ne (by decide : 1 ≠ 3),
        allocId_add_ne (by decide : 1 ≠ 4), allocId_add_ne (by decide : 1 ≠ 5), ↓reduceIte, hl1]
    rw [this]
  have hf0 : freeBlock h1 (sb + 0) = .ok h0 := by
    unfold freeBlock
    have : h1 (sb + 0) = some b0 := by
      simp only [h1, h2, h3, h4, h5, allocId_add_ne (by decide : 0 ≠ 1), allocId_add_ne (by decide : 0 ≠ 2),
        allocId_add_ne (by decide : 0 ≠ 3), allocId_add_ne (by decide : 0 ≠ 4),
        allocId_add_ne (by decide : 0 ≠ 5), ↓reduceIte, hl0]
    rw [this]
  rw [hf5, bind_ok, hf4, bind_ok, hf3, bind_ok, hf2, bind_ok, hf1, bind_ok, hf0]
  apply congrArg Result.ok
  funext k
  by_cases h0' : k = sb + 0
  · rw [h0']; simp only [h0, ↓reduceIte]; exact (hfresh 0 (by omega)).symm
  · by_cases h1' : k = sb + 1
    · subst h1'; simp only [h0, h1, h0', ↓reduceIte]; exact (hfresh 1 (by omega)).symm
    · by_cases h2' : k = sb + 2
      · subst h2'; simp only [h0, h1, h2, h0', h1', ↓reduceIte]; exact (hfresh 2 (by omega)).symm
      · by_cases h3' : k = sb + 3
        · subst h3'; simp only [h0, h1, h2, h3, h0', h1', h2', ↓reduceIte]; exact (hfresh 3 (by omega)).symm
        · by_cases h4' : k = sb + 4
          · subst h4'; simp only [h0, h1, h2, h3, h4, h0', h1', h2', h3', ↓reduceIte]; exact (hfresh 4 (by omega)).symm
          · by_cases h5' : k = sb + 5
            · subst h5'; simp only [h0, h1, h2, h3, h4, h5, h0', h1', h2', h3', h4', ↓reduceIte]; exact (hfresh 5 (by omega)).symm
            · simp only [h0, h1, h2, h3, h4, h5, h0', h1', h2', h3', h4', h5', ↓reduceIte]
              exact hfr k h0' h1' h2' h3' h4' h5'

private theorem allocPolyCtx_spec (h : SepHeap) (sb : AllocId) (hfresh : stackFresh h sb 6) :
    let mctx : poly1305_Context :=
      { _r := { alloc := sb + 0, offset := 0 },
        _a := { alloc := sb + 1, offset := 0 },
        _s := { alloc := sb + 2, offset := 0 },
        _buffer := { alloc := sb + 3, offset := 0 },
        _leftover := { alloc := sb + 4, offset := 0 },
        _is_initialized := { alloc := sb + 5, offset := 0 } }
    ∃ h1 : SepHeap,
      allocPolyCtx h sb = .ok (mctx, h1) ∧
      p1305CtxAlloc h1 mctx ∧
      (∀ k : AllocId, k ≠ sb + 0 → k ≠ sb + 1 → k ≠ sb + 2 → k ≠ sb + 3 → k ≠ sb + 4 → k ≠ sb + 5 →
        h1 k = h k) := by
  intro mctx
  have hf0 := hfresh 0 (by omega); have hf1 := hfresh 1 (by omega)
  have hf2 := hfresh 2 (by omega); have hf3 := hfresh 3 (by omega)
  have hf4 := hfresh 4 (by omega); have hf5 := hfresh 5 (by omega)
  let h0 : SepHeap := fun k => if k = sb + 0 then some (Array.replicate 24 0) else h k
  let h1 : SepHeap := fun k => if k = sb + 1 then some (Array.replicate 24 0) else h0 k
  let h2 : SepHeap := fun k => if k = sb + 2 then some (Array.replicate 16 0) else h1 k
  let h3 : SepHeap := fun k => if k = sb + 3 then some (Array.replicate 16 0) else h2 k
  let h4 : SepHeap := fun k => if k = sb + 4 then some (Array.replicate 8 0) else h3 k
  let h5 : SepHeap := fun k => if k = sb + 5 then some (Array.replicate 1 0) else h4 k
  have ha0 : allocBlock h (sb + 0) 24 = .ok h0 := by unfold allocBlock; rw [hf0]
  have ha1 : allocBlock h0 (sb + 1) 24 = .ok h1 := by
    unfold allocBlock; have : h0 (sb + 1) = none := by simp [h0, allocId_add_ne (by decide : 1 ≠ 0), hf1]
    rw [this]
  have ha2 : allocBlock h1 (sb + 2) 16 = .ok h2 := by
    unfold allocBlock; have : h1 (sb + 2) = none := by
      simp [h1, h0, allocId_add_ne (by decide : 2 ≠ 1), allocId_add_ne (by decide : 2 ≠ 0), hf2]
    rw [this]
  have ha3 : allocBlock h2 (sb + 3) 16 = .ok h3 := by
    unfold allocBlock; have : h2 (sb + 3) = none := by
      simp [h2, h1, h0, allocId_add_ne (by decide : 3 ≠ 2), allocId_add_ne (by decide : 3 ≠ 1),
        allocId_add_ne (by decide : 3 ≠ 0), hf3]
    rw [this]
  have ha4 : allocBlock h3 (sb + 4) 8 = .ok h4 := by
    unfold allocBlock; have : h3 (sb + 4) = none := by
      simp [h3, h2, h1, h0, allocId_add_ne (by decide : 4 ≠ 3), allocId_add_ne (by decide : 4 ≠ 2),
        allocId_add_ne (by decide : 4 ≠ 1), allocId_add_ne (by decide : 4 ≠ 0), hf4]
    rw [this]
  have ha5 : allocBlock h4 (sb + 5) 1 = .ok h5 := by
    unfold allocBlock; have : h4 (sb + 5) = none := by
      simp [h4, h3, h2, h1, h0, allocId_add_ne (by decide : 5 ≠ 4), allocId_add_ne (by decide : 5 ≠ 3),
        allocId_add_ne (by decide : 5 ≠ 2), allocId_add_ne (by decide : 5 ≠ 1),
        allocId_add_ne (by decide : 5 ≠ 0), hf5]
    rw [this]
  refine ⟨h5, by unfold allocPolyCtx; rw [ha0, bind_ok, ha1, bind_ok, ha2, bind_ok, ha3, bind_ok, ha4, bind_ok, ha5]; rfl, ?_, ?_⟩
  · refine ⟨⟨allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide),
      allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide),
      allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide),
      allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide),
      allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide)⟩,
      ⟨rfl, Array.replicate 24 0, by simp [h5, h4, h3, h2, h1, h0, mctx], by decide⟩,
      ⟨rfl, Array.replicate 24 0, by simp [h5, h4, h3, h2, h1, mctx, allocId_add_ne (by decide : 1 ≠ 2),
        allocId_add_ne (by decide : 1 ≠ 3), allocId_add_ne (by decide : 1 ≠ 4),
        allocId_add_ne (by decide : 1 ≠ 5)], by decide⟩,
      ⟨rfl, Array.replicate 16 0, by simp [h5, h4, h3, h2, mctx, allocId_add_ne (by decide : 2 ≠ 3),
        allocId_add_ne (by decide : 2 ≠ 4), allocId_add_ne (by decide : 2 ≠ 5)], by decide⟩,
      ⟨rfl, Array.replicate 16 0, by simp [h5, h4, h3, mctx, allocId_add_ne (by decide : 3 ≠ 4),
        allocId_add_ne (by decide : 3 ≠ 5)], by decide⟩,
      ⟨rfl, Array.replicate 8 0, by simp [h5, h4, mctx, allocId_add_ne (by decide : 4 ≠ 5)], by decide⟩,
      ⟨rfl, Array.replicate 1 0, by simp [h5, mctx], by decide⟩⟩
  · intro k h0' h1' h2' h3' h4' h5'
    simp only [h5, h4, h3, h2, h1, h0, h5', h4', h3', h2', h1', h0', ↓reduceIte]

private theorem freePolyCtx_spec (h hOrig : SepHeap) (sb : AllocId)
    (hfresh : stackFresh hOrig sb 6)
    (hall : p1305CtxAlloc h
      { _r := { alloc := sb + 0, offset := 0 },
        _a := { alloc := sb + 1, offset := 0 },
        _s := { alloc := sb + 2, offset := 0 },
        _buffer := { alloc := sb + 3, offset := 0 },
        _leftover := { alloc := sb + 4, offset := 0 },
        _is_initialized := { alloc := sb + 5, offset := 0 } })
    (hfr : ∀ k : AllocId, k ≠ sb + 0 → k ≠ sb + 1 → k ≠ sb + 2 → k ≠ sb + 3 → k ≠ sb + 4 → k ≠ sb + 5 →
      h k = hOrig k) :
    freePolyCtx h sb = .ok hOrig := by
  unfold freePolyCtx
  rcases hall with ⟨_, ⟨_, b0, hl0, _⟩, ⟨_, b1, hl1, _⟩, ⟨_, b2, hl2, _⟩,
    ⟨_, b3, hl3, _⟩, ⟨_, b4, hl4, _⟩, ⟨_, b5, hl5, _⟩⟩
  dsimp only at hl0 hl1 hl2 hl3 hl4 hl5
  let h5 : SepHeap := fun k => if k = sb + 5 then none else h k
  let h4 : SepHeap := fun k => if k = sb + 4 then none else h5 k
  let h3 : SepHeap := fun k => if k = sb + 3 then none else h4 k
  let h2 : SepHeap := fun k => if k = sb + 2 then none else h3 k
  let h1 : SepHeap := fun k => if k = sb + 1 then none else h2 k
  let h0 : SepHeap := fun k => if k = sb + 0 then none else h1 k
  have hf5 : freeBlock h (sb + 5) = .ok h5 := by unfold freeBlock; rw [hl5]
  have hf4 : freeBlock h5 (sb + 4) = .ok h4 := by
    unfold freeBlock
    have : h5 (sb + 4) = some b4 := by simp only [h5, allocId_add_ne (by decide : 4 ≠ 5), ↓reduceIte, hl4]
    rw [this]
  have hf3 : freeBlock h4 (sb + 3) = .ok h3 := by
    unfold freeBlock
    have : h4 (sb + 3) = some b3 := by
      simp only [h4, h5, allocId_add_ne (by decide : 3 ≠ 4), allocId_add_ne (by decide : 3 ≠ 5), ↓reduceIte, hl3]
    rw [this]
  have hf2 : freeBlock h3 (sb + 2) = .ok h2 := by
    unfold freeBlock
    have : h3 (sb + 2) = some b2 := by
      simp only [h3, h4, h5, allocId_add_ne (by decide : 2 ≠ 3), allocId_add_ne (by decide : 2 ≠ 4),
        allocId_add_ne (by decide : 2 ≠ 5), ↓reduceIte, hl2]
    rw [this]
  have hf1 : freeBlock h2 (sb + 1) = .ok h1 := by
    unfold freeBlock
    have : h2 (sb + 1) = some b1 := by
      simp only [h2, h3, h4, h5, allocId_add_ne (by decide : 1 ≠ 2), allocId_add_ne (by decide : 1 ≠ 3),
        allocId_add_ne (by decide : 1 ≠ 4), allocId_add_ne (by decide : 1 ≠ 5), ↓reduceIte, hl1]
    rw [this]
  have hf0 : freeBlock h1 (sb + 0) = .ok h0 := by
    unfold freeBlock
    have : h1 (sb + 0) = some b0 := by
      simp only [h1, h2, h3, h4, h5, allocId_add_ne (by decide : 0 ≠ 1), allocId_add_ne (by decide : 0 ≠ 2),
        allocId_add_ne (by decide : 0 ≠ 3), allocId_add_ne (by decide : 0 ≠ 4),
        allocId_add_ne (by decide : 0 ≠ 5), ↓reduceIte, hl0]
    rw [this]
  rw [hf5, bind_ok, hf4, bind_ok, hf3, bind_ok, hf2, bind_ok, hf1, bind_ok, hf0]
  apply congrArg Result.ok
  funext k
  by_cases h0' : k = sb + 0
  · rw [h0']; simp only [h0, ↓reduceIte]; exact (hfresh 0 (by omega)).symm
  · by_cases h1' : k = sb + 1
    · subst h1'; simp only [h0, h1, h0', ↓reduceIte]; exact (hfresh 1 (by omega)).symm
    · by_cases h2' : k = sb + 2
      · subst h2'; simp only [h0, h1, h2, h0', h1', ↓reduceIte]; exact (hfresh 2 (by omega)).symm
      · by_cases h3' : k = sb + 3
        · subst h3'; simp only [h0, h1, h2, h3, h0', h1', h2', ↓reduceIte]; exact (hfresh 3 (by omega)).symm
        · by_cases h4' : k = sb + 4
          · subst h4'; simp only [h0, h1, h2, h3, h4, h0', h1', h2', h3', ↓reduceIte]; exact (hfresh 4 (by omega)).symm
          · by_cases h5' : k = sb + 5
            · subst h5'; simp only [h0, h1, h2, h3, h4, h5, h0', h1', h2', h3', h4', ↓reduceIte]; exact (hfresh 5 (by omega)).symm
            · simp only [h0, h1, h2, h3, h4, h5, h0', h1', h2', h3', h4', h5', ↓reduceIte]
              exact hfr k h0' h1' h2' h3' h4' h5'

private theorem readBytesSlice_32_eq {h : SepHeap} {p : Ptr} {key : OdinSlice U8}
    (hp : bytesAlloc h p 32) (hkey : key.size = 32)
    (hbytes : ∀ i : Nat, (hi : i < key.size) → readArrByte h p 32 (Int64.ofInt i) = .ok (key[i]'hi)) :
    readBytesSlice h p 32 (0 : I64) (32 : I64) = .ok key := by
  rcases hp with ⟨hpo, blk, hl, hs⟩
  unfold readBytesSlice
  have hpo0 : p.offset.toInt = 0 := by rw [hpo]; rfl
  simp only [hl, hpo0, show (0 : I64).toInt = 0 by decide, show (32 : I64).toInt = 32 by decide,
    show ¬ ((0 : Int) < 0) by decide, show ¬ ((32 : Int) < 0) by decide,
    show (0 : Int).toNat = 0 by decide,
    show (32 : Int).toNat = 32 by decide, Nat.zero_add, hs, ↓reduceIte]
  apply congrArg Result.ok
  apply Array.ext
  · simp [Array.size_extract]; omega
  · intro i hi1 hi2
    rw [Array.getElem_extract]
    have hri := hbytes i hi2
    rw [readArrByte_of_lookup hpo hl (by omega) hs (by decide)] at hri
    have hinj := Result.ok.inj hri
    simpa [Nat.zero_add] using hinj

private theorem i64ToU64_ofNat (n : Nat) (hn : n < 2 ^ 63) :
    (i64ToU64 (Int64.ofInt n)).toNat = n := by
  unfold i64ToU64
  change (BitVec.ofInt 64 (n : Int)).toNat = n
  rw [BitVec.toNat_ofInt]
  have hmod : (n : Int) % (2 ^ 64 : Int) = (n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  change ((n : Int) % (2 ^ 64 : Int)).toNat = n
  rw [hmod]; rfl

private theorem u64_byte_shift (v : U64) (k : Nat) (hk : k < 8) :
    ((v >>> UInt64.ofNat (8 * k)) &&& 0xFF).toUInt8 = UInt8.ofNat ((v.toNat / 256 ^ k) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight]
  have hk64 : (UInt64.ofNat (8 * k)).toNat % 64 = 8 * k := by
    change (8 * k % 2 ^ 64) % 64 = 8 * k; omega
  rw [hk64, Nat.shiftRight_eq_div_pow,
      show (2 : Nat) ^ (8 * k) = 256 ^ k by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul],
      show (0xFF : U64).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      show (2 : Nat) ^ 8 = 256 by decide]
  change ((v.toNat / 256 ^ k) % 256) % 256 = ((v.toNat / 256 ^ k) % 256) % 256
  rfl

private theorem sliceStoreU64LE_spec (s : OdinSlice U8) (off : Nat) (v : U64)
    (hoff : off + 8 ≤ s.size) (hsmall : off < 2 ^ 63) :
    ∃ (s' : OdinSlice U8) (hsz : s'.size = s.size),
      sliceStoreU64LE s (Int64.ofInt off) v = .ok s' ∧
      (∀ i : Nat, (hi : i < s.size) →
        s'[i]'(by omega) =
          if off ≤ i ∧ i < off + 8 then UInt8.ofNat ((v.toNat / 256 ^ (i - off)) % 256)
          else s[i]) := by
  have hoI : (Int64.ofInt (off : Int)).toInt = (off : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  let b0 := (v &&& (0xFF : U64)).toUInt8
  let b1 := ((v >>> (8 : U64)) &&& (0xFF : U64)).toUInt8
  let b2 := ((v >>> (16 : U64)) &&& (0xFF : U64)).toUInt8
  let b3 := ((v >>> (24 : U64)) &&& (0xFF : U64)).toUInt8
  let b4 := ((v >>> (32 : U64)) &&& (0xFF : U64)).toUInt8
  let b5 := ((v >>> (40 : U64)) &&& (0xFF : U64)).toUInt8
  let b6 := ((v >>> (48 : U64)) &&& (0xFF : U64)).toUInt8
  let b7 := ((v >>> (56 : U64)) &&& (0xFF : U64)).toUInt8
  let s0 := s.set off b0 (by omega)
  let s1 := s0.set (off + 1) b1 (by simp [s0]; omega)
  let s2 := s1.set (off + 2) b2 (by simp [s1, s0]; omega)
  let s3 := s2.set (off + 3) b3 (by simp [s2, s1, s0]; omega)
  let s4 := s3.set (off + 4) b4 (by simp [s3, s2, s1, s0]; omega)
  let s5 := s4.set (off + 5) b5 (by simp [s4, s3, s2, s1, s0]; omega)
  let s6 := s5.set (off + 6) b6 (by simp [s5, s4, s3, s2, s1, s0]; omega)
  let s7 := s6.set (off + 7) b7 (by simp [s6, s5, s4, s3, s2, s1, s0]; omega)
  have hsz0 : s0.size = s.size := Array.size_set ..
  have hsz1 : s1.size = s.size := by rw [Array.size_set, hsz0]
  have hsz2 : s2.size = s.size := by rw [Array.size_set, hsz1]
  have hsz3 : s3.size = s.size := by rw [Array.size_set, hsz2]
  have hsz4 : s4.size = s.size := by rw [Array.size_set, hsz3]
  have hsz5 : s5.size = s.size := by rw [Array.size_set, hsz4]
  have hsz6 : s6.size = s.size := by rw [Array.size_set, hsz5]
  have hsz7 : s7.size = s.size := by rw [Array.size_set, hsz6]
  refine ⟨s7, hsz7, ?_, ?_⟩
  · unfold sliceStoreU64LE
    simp only [hoI, show ¬ ((off : Int) < 0) by omega, ↓reduceIte, Int.toNat_natCast, hoff, ↓reduceDIte]
    rfl
  · intro i hi
    have hset : ∀ (a : OdinSlice U8) (j k : Nat) (x : U8) (hj : j < a.size) (hk : k < a.size),
        (a.set j x hj)[k]'(by rw [Array.size_set]; exact hk) = if j = k then x else a[k] := by
      intro a j k x hj hk
      by_cases hjk : j = k
      · subst hjk; simp [Array.getElem_set_self]
      · simp [hjk, Array.getElem_set_ne hj hk hjk]
    rw [hset s6 (off + 7) i b7 (by omega) (by omega)]
    by_cases h7 : off + 7 = i
    · subst h7; simp only [↓reduceIte, show off ≤ off + 7 ∧ off + 7 < off + 8 by omega, show off + 7 - off = 7 by omega]
      exact u64_byte_shift v 7 (by decide)
    simp only [h7, ↓reduceIte]
    rw [hset s5 (off + 6) i b6 (by omega) (by omega)]
    by_cases h6 : off + 6 = i
    · subst h6; simp only [↓reduceIte, show off ≤ off + 6 ∧ off + 6 < off + 8 by omega, show off + 6 - off = 6 by omega]
      exact u64_byte_shift v 6 (by decide)
    simp only [h6, ↓reduceIte]
    rw [hset s4 (off + 5) i b5 (by omega) (by omega)]
    by_cases h5 : off + 5 = i
    · subst h5; simp only [↓reduceIte, show off ≤ off + 5 ∧ off + 5 < off + 8 by omega, show off + 5 - off = 5 by omega]
      exact u64_byte_shift v 5 (by decide)
    simp only [h5, ↓reduceIte]
    rw [hset s3 (off + 4) i b4 (by omega) (by omega)]
    by_cases h4 : off + 4 = i
    · subst h4; simp only [↓reduceIte, show off ≤ off + 4 ∧ off + 4 < off + 8 by omega, show off + 4 - off = 4 by omega]
      exact u64_byte_shift v 4 (by decide)
    simp only [h4, ↓reduceIte]
    rw [hset s2 (off + 3) i b3 (by omega) (by omega)]
    by_cases h3 : off + 3 = i
    · subst h3; simp only [↓reduceIte, show off ≤ off + 3 ∧ off + 3 < off + 8 by omega, show off + 3 - off = 3 by omega]
      exact u64_byte_shift v 3 (by decide)
    simp only [h3, ↓reduceIte]
    rw [hset s1 (off + 2) i b2 (by omega) (by omega)]
    by_cases h2 : off + 2 = i
    · subst h2; simp only [↓reduceIte, show off ≤ off + 2 ∧ off + 2 < off + 8 by omega, show off + 2 - off = 2 by omega]
      exact u64_byte_shift v 2 (by decide)
    simp only [h2, ↓reduceIte]
    rw [hset s0 (off + 1) i b1 (by omega) (by omega)]
    by_cases h1 : off + 1 = i
    · subst h1; simp only [↓reduceIte, show off ≤ off + 1 ∧ off + 1 < off + 8 by omega, show off + 1 - off = 1 by omega]
      exact u64_byte_shift v 1 (by decide)
    simp only [h1, ↓reduceIte]
    rw [hset s off i b0 (by omega) hi]
    by_cases h0 : off = i
    · subst h0; simp only [↓reduceIte, show off ≤ off ∧ off < off + 8 by omega, show off - off = 0 by omega]
      have h0e := u64_byte_shift v 0 (by decide)
      have hsh0 : v >>> UInt64.ofNat (8 * 0) = v := by
        apply UInt64.toNat_inj.mp; rw [UInt64.toNat_shiftRight]; simp
      rw [hsh0] at h0e
      exact h0e
    have hout : ¬ (off ≤ i ∧ i < off + 8) := by omega
    simp only [h0, hout, ↓reduceIte]

private theorem sliceStoreU64LE_pair_eq_natTo8 (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (do
      let l0 ← sliceStoreU64LE (Array.replicate 16 (0 : U8)) (0 : I64) (i64ToU64 (Int64.ofInt a))
      sliceStoreU64LE l0 (8 : I64) (i64ToU64 (Int64.ofInt b))) =
      .ok (natTo8LeBytes a ++ natTo8LeBytes b) := by
  let va := i64ToU64 (Int64.ofInt a)
  let vb := i64ToU64 (Int64.ofInt b)
  have hva : va.toNat = a := i64ToU64_ofNat a ha
  have hvb : vb.toNat = b := i64ToU64_ofNat b hb
  obtain ⟨s1, hsz1, hst1, hg1⟩ := sliceStoreU64LE_spec (Array.replicate 16 (0 : U8)) 0 va (by decide) (by decide)
  obtain ⟨s2, hsz2, hst2, hg2⟩ := sliceStoreU64LE_spec s1 8 vb (by simp [hsz1]) (by decide)
  rw [show (0 : I64) = Int64.ofInt ((0 : Nat) : Int) from rfl, hst1, bind_ok,
      show (8 : I64) = Int64.ofInt ((8 : Nat) : Int) from rfl, hst2]
  apply congrArg Result.ok
  apply Array.ext
  · simp [hsz2, hsz1, natTo8LeBytes]
  · intro i hi1 hi2
    have hi16 : i < 16 := by simp [natTo8LeBytes] at hi2; exact hi2
    rw [hg2 i (by simp [hsz1]; exact hi16)]
    by_cases h8 : i < 8
    · have hnot8 : ¬ (8 ≤ i ∧ i < 16) := by omega
      simp only [show 8 + 8 = 16 by decide, hnot8, ↓reduceIte]
      rw [hg1 i (by simp; exact hi16)]
      have h08 : 0 ≤ i ∧ i < 0 + 8 := by omega
      simp only [h08, Nat.sub_zero, hva]
      match i with
      | 0 => simp [natTo8LeBytes]
      | 1 => simp [natTo8LeBytes]
      | 2 => simp [natTo8LeBytes]
      | 3 => simp [natTo8LeBytes]
      | 4 => simp [natTo8LeBytes]
      | 5 => simp [natTo8LeBytes]
      | 6 => simp [natTo8LeBytes]
      | 7 => simp [natTo8LeBytes]
      | n + 8 => omega
    · have hy8 : 8 ≤ i ∧ i < 8 + 8 := by omega
      simp only [hy8, hvb]
      match i with
      | 8 => simp [natTo8LeBytes]
      | 9 => simp [natTo8LeBytes]
      | 10 => simp [natTo8LeBytes]
      | 11 => simp [natTo8LeBytes]
      | 12 => simp [natTo8LeBytes]
      | 13 => simp [natTo8LeBytes]
      | 14 => simp [natTo8LeBytes]
      | 15 => simp [natTo8LeBytes]
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
      | n + 16 => omega

private theorem sliceCompareCTAux_eq_zero_iff (a b : Array U8) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (k : Nat) (hk : k ≤ n) (acc : U8) :
    sliceCompareCTAux a b ha hb k hk acc = (0 : U8) ↔
      (acc = (0 : U8) ∧ ∀ j : Nat, n - k ≤ j → (hj : j < n) →
        a[j]'(by omega) = b[j]'(by omega)) := by
  induction k generalizing acc with
  | zero =>
    simp [sliceCompareCTAux]
    intro _ j hj1 hj2; omega
  | succ m ih =>
    unfold sliceCompareCTAux
    rw [ih]
    have hor : ∀ x y : U8, (x ||| y) = (0 : U8) ↔ x = (0 : U8) ∧ y = (0 : U8) := by
      intro x y
      constructor
      · intro h
        have hnat : (x ||| y).toNat = 0 := by rw [h]; rfl
        rw [UInt8.toNat_or] at hnat
        have hx : x.toNat = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have := congrArg (fun v => Nat.testBit v i) hnat
          rw [Nat.testBit_or, Nat.zero_testBit] at this
          cases hxi : Nat.testBit x.toNat i <;> simp [hxi] at this ⊢
        have hy : y.toNat = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have := congrArg (fun v => Nat.testBit v i) hnat
          rw [Nat.testBit_or, Nat.zero_testBit] at this
          cases hyi : Nat.testBit y.toNat i <;> simp [hyi] at this ⊢
        exact ⟨UInt8.toNat_inj.mp hx, UInt8.toNat_inj.mp hy⟩
      · rintro ⟨rfl, rfl⟩; decide
    have hxor : ∀ x y : U8, (x ^^^ y) = (0 : U8) ↔ x = y := by
      intro x y
      constructor
      · intro h
        apply UInt8.toNat_inj.mp
        have hnat : (x ^^^ y).toNat = 0 := by rw [h]; rfl
        rw [UInt8.toNat_xor] at hnat
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun v => Nat.testBit v i) hnat
        rw [Nat.testBit_xor, Nat.zero_testBit] at this
        cases hxi : Nat.testBit x.toNat i <;> cases hyi : Nat.testBit y.toNat i <;> simp [hxi, hyi] at this ⊢
      · rintro rfl
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_xor, Nat.xor_self]; rfl
    rw [hor, hxor]
    constructor
    · rintro ⟨⟨hacc, hcur⟩, hrest⟩
      refine ⟨hacc, fun j hj1 hj2 => ?_⟩
      by_cases hjeq : j = n - (m + 1)
      · subst hjeq; exact hcur
      · exact hrest j (by omega) hj2
    · rintro ⟨hacc, hall⟩
      exact ⟨⟨hacc, hall (n - (m + 1)) (by omega) (by omega)⟩, fun j hj1 hj2 => hall j (by omega) hj2⟩

private theorem sliceCompareCT_spec (a b : OdinSlice U8) :
    sliceCompareCT a b = if a == b then (1 : I64) else (0 : I64) := by
  unfold sliceCompareCT
  split
  · rename_i hsz
    by_cases heq : a = b
    · subst heq
      have h0 : sliceCompareCTAux a a (Nat.le_refl a.size) (Nat.le_refl a.size) a.size (Nat.le_refl a.size) (0 : U8) = (0 : U8) :=
        (sliceCompareCTAux_eq_zero_iff a a a.size _ _ a.size _ 0).mpr ⟨rfl, fun _ _ _ => rfl⟩
      simp [h0]
    · have hne0 : sliceCompareCTAux a b (Nat.le_refl a.size) (by omega) a.size (Nat.le_refl a.size) (0 : U8) ≠ (0 : U8) := by
        intro h0
        have hall := ((sliceCompareCTAux_eq_zero_iff a b a.size _ _ a.size _ 0).mp h0).2
        exact heq (Array.ext hsz (fun i hi1 _ => hall i (by omega) hi1))
      have hbeq_f : (a == b) = false := beq_false_of_ne heq
      have h0_f : (sliceCompareCTAux a b (Nat.le_refl a.size) (by omega) a.size (Nat.le_refl a.size) (0 : U8) == (0 : U8)) = false :=
        beq_false_of_ne hne0
      simp only [hbeq_f, h0_f, Bool.false_eq_true, ↓reduceIte]
  · rename_i hsz
    have hne : a ≠ b := fun heq => hsz (congrArg Array.size heq)
    simp [beq_false_of_ne hne]

private theorem chacha20StateBlocks_eq_keystreamBlocks
    (key nonce : OdinSlice U8) (ctr : U32) (n : Nat)
    (hno_wrap : ctr.toNat + n ≤ 2 ^ 32) :
    chacha20StateBlocks (chachaInitState key ctr nonce) n =
      chacha20KeystreamBlocks key ctr nonce n := by
  induction n generalizing ctr with
  | zero => rfl
  | succ k ih =>
    unfold chacha20StateBlocks chacha20KeystreamBlocks
    congr 1
    cases k with
    | zero => rfl
    | succ k' =>
      have hlt : ctr.toNat + 1 < 2 ^ 32 := by omega
      have hadv : stateAdvanceCtr (chachaInitState key ctr nonce) 1 =
          chachaInitState key (ctr + 1) nonce := by
        have hw12 := stateAdvanceCtr_one_w12 (chachaInitState key ctr nonce) hlt
        have hw13 := stateAdvanceCtr_one_w13_eq (chachaInitState key ctr nonce) hlt
        have hw12_eq : (stateAdvanceCtr (chachaInitState key ctr nonce) 1).w12 = ctr + 1 := by
          apply UInt32.toNat_inj.mp
          rw [hw12, show (chachaInitState key ctr nonce).w12 = ctr from rfl,
              UInt32.toNat_add, show (1 : U32).toNat = 1 by rfl, Nat.mod_eq_of_lt hlt]
        have hw13_eq : (stateAdvanceCtr (chachaInitState key ctr nonce) 1).w13 = getU32LE nonce 0 := hw13
        unfold stateAdvanceCtr chachaInitState at hw12_eq hw13_eq ⊢
        dsimp only at hw12_eq hw13_eq ⊢
        rw [hw12_eq, hw13_eq]
      rw [hadv]
      have hctr1 : (ctr + 1).toNat = ctr.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : U32).toNat = 1 by rfl, Nat.mod_eq_of_lt hlt]
      exact ih (ctr + 1) (by omega)

private theorem chacha20XorBlocksCaptured_spec
    (fuel : Nat) (h : SepHeap) (sctx : _chacha20_Context)
    (key nonce msg : OdinSlice U8) (ctr : U32) (off : I64)
    (hst : ccCtxState h sctx (chachaInitState key ctr nonce) off true false)
    (hno_wrap : ctr.toNat + (msg.size + 63) / 64 ≤ 2 ^ 32)
    (hmsg_small : msg.size + 64 < 2 ^ 63)
    (hfuel_inner : 9 < fuel) (hfuel_outer : (msg.size + 63) / 64 < fuel) :
    ∃ h1 : SepHeap,
      chacha20XorBlocksCaptured fuel h sctx msg = .ok (chacha20Encrypt key ctr nonce msg, h1) ∧
      ccCtxAlloc h1 sctx ∧
      ccCtxFrame sctx h h1 := by
  unfold chacha20XorBlocksCaptured
  dsimp only
  let nblocks : Nat := (msg.size + 63) / 64
  let paddedLen : Nat := nblocks * 64
  let paddedSrc : OdinSlice U8 := msg ++ Array.replicate (paddedLen - msg.size) (0 : U8)
  let dst0 : OdinSlice U8 := Array.replicate paddedLen (0 : U8)
  have hplen_ge : msg.size ≤ paddedLen := by omega
  have hplen_lt : paddedLen < 2 ^ 63 := by omega
  have hsrc_sz : paddedSrc.size = paddedLen := by simp [paddedSrc]; omega
  have hdst0_sz : dst0.size = paddedLen := by simp [dst0]
  have hconst : (chachaInitState key ctr nonce).w0 = 1634760805 ∧
      (chachaInitState key ctr nonce).w1 = 857760878 ∧
      (chachaInitState key ctr nonce).w2 = 2036477234 ∧
      (chachaInitState key ctr nonce).w3 = 1797285236 := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨dst1, h1, hsz1, hsb, hin, _, hst1, hfr1⟩ :=
    ref_stream_blocks_spec fuel h sctx dst0 (some paddedSrc) nblocks
      (chachaInitState key ctr nonce) off true hconst hst hno_wrap hno_wrap
      (by omega) (by omega)
      (fun b hb => by cases hb; exact ⟨by omega, by omega⟩)
      hfuel_inner hfuel_outer
  rw [hsb, bind_ok]
  dsimp only
  have hsub : sliceSub dst1 (0 : I64) (Int64.ofInt msg.size) = .ok (dst1.extract 0 msg.size) :=
    sliceSub_of_bounds dst1 0 msg.size (by omega) (by omega) (by omega)
  rw [hsub, bind_ok]
  have hout_eq : dst1.extract 0 msg.size = chacha20Encrypt key ctr nonce msg := by
    unfold chacha20Encrypt
    have hks_eq := chacha20StateBlocks_eq_keystreamBlocks key nonce ctr nblocks hno_wrap
    have hks_len : (chacha20KeystreamBlocks key ctr nonce nblocks).length = 64 * nblocks := by
      rw [← hks_eq]; exact chacha20StateBlocks_length _ _
    apply Array.ext
    · dsimp only [nblocks] at hks_len
      simp only [Array.size_extract, hsz1, hdst0_sz, paddedLen, nblocks, List.size_toArray, xorBytesList_length,
        Array.length_toList, List.length_take, hks_len]
      omega
    · intro i hi1 hi2
      simp only [Array.getElem_extract, Nat.zero_add]
      have hi64 : i < 64 * nblocks := by simp [Array.size_extract] at hi1; omega
      have himsg : i < msg.size := by simp [Array.size_extract] at hi1; omega
      have hlen_sb : (streamBlocksBytes (chachaInitState key ctr nonce) (some paddedSrc) nblocks).length = 64 * nblocks :=
        streamBlocksBytes_length _ _ _ (fun b hb => by cases hb; omega)
      have hin_i : dst1[i]'(by omega) = (streamBlocksBytes (chachaInitState key ctr nonce) (some paddedSrc) nblocks)[i]'(by rw [hlen_sb]; exact hi64) := by
        have h1 : (dst1.extract 0 (64 * nblocks))[i]'(by simp [Array.size_extract, hsz1, hdst0_sz, paddedLen]; omega) =
            ((streamBlocksBytes (chachaInitState key ctr nonce) (some paddedSrc) nblocks).toArray)[i]'(by
              rw [List.size_toArray, hlen_sb]; exact hi64) := by
          simp only [hin]
        simpa only [Array.getElem_extract, Nat.zero_add, List.getElem_toArray] using h1
      rw [hin_i]
      simp only [streamBlocksBytes, List.getElem_toArray]
      rw [xorBytesList_getElem _ _ i
        (by rw [List.length_take, Array.length_toList]; omega)
        (by rw [chacha20StateBlocks_length]; exact hi64),
        xorBytesList_getElem _ _ i
        (by rw [Array.length_toList]; exact himsg)
        (by rw [List.length_take, hks_len]; omega)]
      simp only [List.getElem_take, Array.getElem_toList]
      have hks_el : (chacha20StateBlocks (chachaInitState key ctr nonce) nblocks)[i]'(by rw [chacha20StateBlocks_length]; exact hi64) =
          (chacha20KeystreamBlocks key ctr nonce nblocks)[i]'(by rw [hks_len]; exact hi64) := by
        simp only [hks_eq]
      rw [hks_el]
      congr 1
      simp only [paddedSrc, Array.getElem_append_left himsg]
  rw [hout_eq]
  exact ⟨h1, rfl, hst1.1, hfr1⟩

private theorem poly1305FullBlocksAcc_append (r hb k1 k2 a : Nat) (f1 f2 : List U8)
    (hf1 : f1.length = 16 * k1) :
    poly1305FullBlocksAcc r hb (k1 + k2) a (f1 ++ f2) =
      poly1305FullBlocksAcc r hb k2 (poly1305FullBlocksAcc r hb k1 a f1) f2 := by
  induction k1 generalizing a f1 with
  | zero =>
    have hf1_nil : f1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hf1_nil
    simp [poly1305FullBlocksAcc]
    induction k2 generalizing a f2 with
    | zero => simp [poly1305FullBlocksAcc]
    | succ m _ =>
      unfold poly1305FullBlocksAcc
      have hmod_step : ∀ x y : Nat, (x % p1305 + y) * r % p1305 = (x + y) * r % p1305 := fun x y => by
        rw [Nat.mul_mod, Nat.mod_add_mod, ← Nat.mul_mod]
      split
      · exact (Nat.mod_mod a p1305).symm
      · dsimp only; congr 1; exact (hmod_step a _).symm
  | succ k1' ih =>
    rw [show k1' + 1 + k2 = (k1' + k2) + 1 by omega]
    have hge1 : ¬ ((f1 ++ f2).length < 16) := by simp [hf1]; omega
    have hge2 : ¬ (f1.length < 16) := by omega
    have htake : (f1 ++ f2).take 16 = f1.take 16 := List.take_append_of_le_length (by omega)
    have hdrop : (f1 ++ f2).drop 16 = f1.drop 16 ++ f2 := List.drop_append_of_le_length (by omega)
    rw [show poly1305FullBlocksAcc r hb ((k1' + k2) + 1) a (f1 ++ f2) =
          poly1305FullBlocksAcc r hb (k1' + k2) (((a + (leBytesToNat (f1.take 16) + hb * 2 ^ 128)) * r) % p1305) (f1.drop 16 ++ f2) by
          conv => lhs; unfold poly1305FullBlocksAcc
          simp only [hge1, ↓reduceIte, htake, hdrop],
        show poly1305FullBlocksAcc r hb (k1' + 1) a f1 =
          poly1305FullBlocksAcc r hb k1' (((a + (leBytesToNat (f1.take 16) + hb * 2 ^ 128)) * r) % p1305) (f1.drop 16) by
          conv => lhs; unfold poly1305FullBlocksAcc
          simp only [hge2, ↓reduceIte]]
    exact ih _ (f1.drop 16) (by simp [hf1]; omega)

private theorem poly1305FullBlocksAcc_lt (r hb k a : Nat) (bs : List U8) :
    poly1305FullBlocksAcc r hb k a bs < p1305 := by
  induction k generalizing a bs with
  | zero => unfold poly1305FullBlocksAcc; exact Nat.mod_lt _ (by unfold p1305; omega)
  | succ k' ih =>
    unfold poly1305FullBlocksAcc
    split
    · exact Nat.mod_lt _ (by unfold p1305; omega)
    · exact ih _ _

private theorem poly1305BlocksAcc_of_mul16 (r a k : Nat) (bs : List U8)
    (hlen : bs.length = 16 * k) :
    poly1305BlocksAcc r a bs = poly1305FullBlocksAcc r 1 k a bs := by
  unfold poly1305BlocksAcc
  rw [show bs.length / 16 = k by rw [hlen]; omega]
  induction k generalizing a bs with
  | zero =>
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [poly1305BlocksAccAux, poly1305FullBlocksAcc]
  | succ k' ih =>
    unfold poly1305BlocksAccAux poly1305FullBlocksAcc
    have hne : bs ≠ [] := by intro h; subst h; simp at hlen
    cases bs with
    | nil => exact absurd rfl hne
    | cons b tl =>
      have hlen16 : ¬ ((b :: tl).length < 16) := by simp at hlen ⊢; omega
      have htake16 : ((b :: tl).take 16).length = 16 := by rw [List.length_take]; omega
      simp only [hlen16, ↓reduceIte, htake16]
      exact ih _ ((b :: tl).drop 16) (by simp at hlen ⊢; omega)

private theorem pad16_sum_mod16 (n : Nat) : (n + pad16Len n) % 16 = 0 := by
  unfold pad16Len; dsimp only; split <;> simp_all <;> omega

private theorem p1305_update_pad16_pair
    (fuel : Nat) (h : SepHeap) (sb : AllocId) (ctx : poly1305_Context)
    (x : OdinSlice U8) (r s acc : Nat)
    (hst : p1305CtxState h ctx r s acc [])
    (hfresh : stackFresh h sb 1)
    (hsmall : x.size < 2 ^ 63)
    (hfuel : x.size / 16 + 1 < fuel) :
    let padded := (x ++ pad16Bytes x.size).toList
    let k := padded.length / 16
    ∃ h' : SepHeap,
      (do
        let h1 ← poly1305_update fuel h sb ctx x
        _update_mac_pad16 fuel h1 sb ctx (Int64.ofInt x.size)) = .ok h' ∧
      p1305CtxState h' ctx r s (poly1305FullBlocksAcc r 1 k acc padded) [] ∧
      p1305CtxFrame ctx h h' := by
  intro padded k
  obtain ⟨h1, hu1, hst1, hfr1⟩ := p1305_update_spec fuel h sb ctx x r s acc [] hst hfresh hsmall hfuel
  have hfresh1 : stackFresh h1 sb 1 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hsb0 := hfresh 0 (by omega)
    simp only [Nat.add_zero] at hsb0 ⊢
    have hne : ∀ {p : Ptr} {sz : Nat}, bytesAlloc h p sz → sb ≠ p.alloc := by
      intro p sz ⟨_, blk, hl, _⟩ heq; rw [heq, hl] at hsb0; cases hsb0
    have hne3 : ∀ {p : Ptr}, fe3Alloc h p → sb ≠ p.alloc := by
      intro p ⟨_, blk, hl, _⟩ heq; rw [heq, hl] at hsb0; cases hsb0
    rcases hst.1 with ⟨_, hrA, haA, hsA, hbA, hlA, hiA⟩
    rw [hfr1 sb (hne3 hrA) (hne3 haA) (hne hsA) (hne hbA) (hne hlA) (hne hiA)]
    exact hsb0
  obtain ⟨h2, hp2, hst2, hfr2⟩ :=
    update_mac_pad16_spec fuel h1 sb ctx x.size r s _ _ hst1 hfresh1 hsmall (by omega)
  refine ⟨h2, by rw [hu1, bind_ok, hp2], ?_, fun j hj1 hj2 hj3 hj4 hj5 hj6 =>
    (hfr2 j hj1 hj2 hj3 hj4 hj5 hj6).trans (hfr1 j hj1 hj2 hj3 hj4 hj5 hj6)⟩
  simp only [List.nil_append, Array.length_toList] at hst2
  let k1 := x.size / 16
  let all2 := x.toList.drop (16 * k1) ++ (pad16Bytes x.size).toList
  let k2 := all2.length / 16
  have hpad_sz : (pad16Bytes x.size).size = pad16Len x.size := by simp [pad16Bytes]
  have hmod := pad16_sum_mod16 x.size
  have hall2_len : all2.length = x.size % 16 + pad16Len x.size := by
    simp [all2, hpad_sz, k1]; omega
  have hall2_mod : all2.length % 16 = 0 := by omega
  have hk_sum : k1 + k2 = k := by
    have hp_len : padded.length = x.size + pad16Len x.size := by simp [padded, hpad_sz]
    omega
  have hdrop_empty : all2.drop (16 * k2) = [] := List.drop_eq_nil_of_le (by omega)
  have htake_all2 : all2.take (16 * k2) = all2 := List.take_of_length_le (by omega)
  have hcat_eq : x.toList.take (16 * k1) ++ all2 = padded := by
    simp only [all2, padded, Array.toList_append, ← List.append_assoc, List.take_append_drop]
  have hacc_eq : poly1305FullBlocksAcc r 1 k2 (poly1305FullBlocksAcc r 1 k1 acc (x.toList.take (16 * k1))) (all2.take (16 * k2)) =
      poly1305FullBlocksAcc r 1 k acc padded := by
    rw [htake_all2, ← poly1305FullBlocksAcc_append r 1 k1 k2 acc (x.toList.take (16 * k1)) all2
      (by rw [List.length_take, Array.length_toList]; omega), hk_sum, hcat_eq]
  rw [hdrop_empty, hacc_eq] at hst2
  exact hst2

private theorem poly1305_aead_mac_combine (otk aad ct : OdinSlice U8) :
    let lBuf : OdinSlice U8 := natTo8LeBytes aad.size ++ natTo8LeBytes ct.size
    let a1 := poly1305FullBlocksAcc (keyClampR otk) 1 ((aad ++ pad16Bytes aad.size).size / 16) 0 (aad ++ pad16Bytes aad.size).toList
    let a2 := poly1305FullBlocksAcc (keyClampR otk) 1 ((ct ++ pad16Bytes ct.size).size / 16) a1 (ct ++ pad16Bytes ct.size).toList
    let a3 := poly1305FullBlocksAcc (keyClampR otk) 1 (lBuf.size / 16) a2 (lBuf.toList.take (16 * (lBuf.size / 16)))
    poly1305BlocksAcc (keyClampR otk) a3 (lBuf.toList.drop (16 * (lBuf.size / 16))) =
      poly1305BlocksAcc (keyClampR otk) 0 (aeadMacData aad ct).toList := by
  intro lBuf a1 a2 a3
  have hlbuf_sz : lBuf.size = 16 := by simp [lBuf, natTo8LeBytes]
  have hlbuf_len : lBuf.toList.length = 16 := by rw [Array.length_toList, hlbuf_sz]
  have htake : lBuf.toList.take (16 * (lBuf.size / 16)) = lBuf.toList :=
    List.take_of_length_le (by rw [hlbuf_len, hlbuf_sz]; decide)
  have hdrop : lBuf.toList.drop (16 * (lBuf.size / 16)) = [] :=
    List.drop_eq_nil_of_le (by rw [hlbuf_len, hlbuf_sz]; decide)
  rw [hdrop, show poly1305BlocksAcc (keyClampR otk) a3 [] = a3 % p1305 from rfl]
  dsimp only [a3, a2, a1]
  rw [htake, hlbuf_sz, show 16 / 16 = 1 by decide]
  let p1 := (aad ++ pad16Bytes aad.size).toList
  let p2 := (ct ++ pad16Bytes ct.size).toList
  have hp1_sz : (aad ++ pad16Bytes aad.size).size = p1.length := rfl
  have hp2_sz : (ct ++ pad16Bytes ct.size).size = p2.length := rfl
  have hp1_len : p1.length = 16 * (p1.length / 16) := by
    have hm := pad16_sum_mod16 aad.size
    have hps : p1.length = aad.size + pad16Len aad.size := by simp [p1, pad16Bytes]
    omega
  have hp2_len : p2.length = 16 * (p2.length / 16) := by
    have hm := pad16_sum_mod16 ct.size
    have hps : p2.length = ct.size + pad16Len ct.size := by simp [p2, pad16Bytes]
    omega
  have hmac_eq : (aeadMacData aad ct).toList = p1 ++ p2 ++ lBuf.toList := by
    unfold aeadMacData; simp [p1, p2, lBuf, List.append_assoc]
  rw [hp1_sz, hp2_sz]
  change poly1305FullBlocksAcc (keyClampR otk) 1 1
    (poly1305FullBlocksAcc (keyClampR otk) 1 (p2.length / 16)
      (poly1305FullBlocksAcc (keyClampR otk) 1 (p1.length / 16) 0 p1) p2) lBuf.toList % p1305 = _
  rw [← poly1305FullBlocksAcc_append (keyClampR otk) 1 (p1.length / 16) (p2.length / 16) 0 p1 p2 hp1_len,
      ← poly1305FullBlocksAcc_append (keyClampR otk) 1 (p1.length / 16 + p2.length / 16) 1 0 (p1 ++ p2) lBuf.toList
        (by rw [List.length_append, hp1_len, hp2_len]; omega),
      hmac_eq,
      poly1305BlocksAcc_of_mul16 (keyClampR otk) 0 (p1.length / 16 + p2.length / 16 + 1)
        (p1 ++ p2 ++ lBuf.toList) (by rw [List.length_append, List.length_append, hp1_len, hp2_len, hlbuf_len]; omega)]
  exact Nat.mod_eq_of_lt (poly1305FullBlocksAcc_lt _ _ _ _ _)

private theorem poly1305_aead_mac_chain
    (fuel : Nat) (h : SepHeap) (sb : AllocId) (mctx : poly1305_Context)
    (otk aad ct tag : OdinSlice U8)
    (hall : p1305CtxAlloc h mctx) (hfresh : stackFresh h sb 1)
    (hotk : otk.size = 32) (htag : tag.size = 16)
    (haad_small : aad.size < 2 ^ 63) (hct_small : ct.size < 2 ^ 63)
    (hfuel16 : 16 < fuel) (hfuel_aad : aad.size / 16 + 1 < fuel) (hfuel_ct : ct.size / 16 + 1 < fuel) :
    ∃ h' : SepHeap,
      (do
        let h ← poly1305_init h sb mctx otk
        let h ← poly1305_update fuel h sb mctx aad
        let h ← _update_mac_pad16 fuel h sb mctx (← sliceLen aad)
        let h ← poly1305_update fuel h sb mctx ct
        let h ← _update_mac_pad16 fuel h sb mctx (← sliceLen ct)
        let lBuf0 ← sliceStoreU64LE (Array.replicate 16 0) 0 (i64ToU64 (← sliceLen aad))
        let lBuf ← sliceStoreU64LE lBuf0 8 (i64ToU64 (← sliceLen ct))
        let h ← poly1305_update fuel h sb mctx lBuf
        poly1305_final fuel h sb mctx tag) = .ok (poly1305MacBytes otk (aeadMacData aad ct), h') ∧
      p1305CtxSanitized h' mctx ∧
      p1305CtxFrame mctx h h' := by
  have hfr_fresh : ∀ {h1 h2 : SepHeap}, p1305CtxAlloc h1 mctx → p1305CtxFrame mctx h1 h2 →
      stackFresh h1 sb 1 → stackFresh h2 sb 1 := by
    intro h1 h2 ha hfr hf i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hsb0 := hf 0 (by omega)
    simp only [Nat.add_zero] at hsb0 ⊢
    have hne : ∀ {p : Ptr} {sz : Nat}, bytesAlloc h1 p sz → sb ≠ p.alloc := by
      intro p sz ⟨_, blk, hl, _⟩ heq; rw [heq, hl] at hsb0; cases hsb0
    have hne3 : ∀ {p : Ptr}, fe3Alloc h1 p → sb ≠ p.alloc := by
      intro p ⟨_, blk, hl, _⟩ heq; rw [heq, hl] at hsb0; cases hsb0
    rcases ha with ⟨_, hrA, haA, hsA, hbA, hlA, hiA⟩
    rw [hfr sb (hne3 hrA) (hne3 haA) (hne hsA) (hne hbA) (hne hlA) (hne hiA)]
    exact hsb0
  obtain ⟨h1, hinit, hst1, hfr1⟩ := p1305_init_spec h sb mctx otk hall hfresh hotk
  have hfresh1 := hfr_fresh hall hfr1 hfresh
  have hlad : sliceLen aad = .ok (Int64.ofInt aad.size) := sliceLen_of_lt aad haad_small
  have hlct : sliceLen ct = .ok (Int64.ofInt ct.size) := sliceLen_of_lt ct hct_small
  obtain ⟨h2, hp1, hst2, hfr2⟩ := p1305_update_pad16_pair fuel h1 sb mctx aad _ _ 0 hst1 hfresh1 haad_small hfuel_aad
  have hfresh2 := hfr_fresh hst1.1 hfr2 hfresh1
  obtain ⟨h3, hp2, hst3, hfr3⟩ := p1305_update_pad16_pair fuel h2 sb mctx ct _ _ _ hst2 hfresh2 hct_small hfuel_ct
  have hfresh3 := hfr_fresh hst2.1 hfr3 hfresh2
  let lBuf : OdinSlice U8 := natTo8LeBytes aad.size ++ natTo8LeBytes ct.size
  have hlbuf_sz : lBuf.size = 16 := by simp [lBuf, natTo8LeBytes]
  obtain ⟨h4, hu3, hst4, hfr4⟩ := p1305_update_spec fuel h3 sb mctx lBuf _ _ _ [] hst3 hfresh3 (by omega) (by omega)
  have hfresh4 := hfr_fresh hst3.1 hfr4 hfresh3
  obtain ⟨tagOut, h5, hfin, htag_eq, hsan5, hfr5⟩ :=
    p1305_final_spec fuel h4 sb mctx tag _ _ _ _ hst4 hfresh4 htag hfuel16
  have hpair_bind : ∀ {hA hB : SepHeap} {x : OdinSlice U8},
      (poly1305_update fuel hA sb mctx x >>= fun h1 => _update_mac_pad16 fuel h1 sb mctx (Int64.ofInt x.size)) = .ok hB →
      ∀ {β} (k : SepHeap → Result β),
      (poly1305_update fuel hA sb mctx x >>= fun h1 =>
        sliceLen x >>= fun lx => _update_mac_pad16 fuel h1 sb mctx lx >>= k) =
      (if sliceLen x = .ok (Int64.ofInt x.size) then k hB else
        poly1305_update fuel hA sb mctx x >>= fun h1 =>
          sliceLen x >>= fun lx => _update_mac_pad16 fuel h1 sb mctx lx >>= k) := by
    intro hA hB x hpair β k
    split
    · rename_i hlen
      have heq : (fun h1 => sliceLen x >>= fun lx => _update_mac_pad16 fuel h1 sb mctx lx >>= k) =
          (fun h1 => _update_mac_pad16 fuel h1 sb mctx (Int64.ofInt x.size) >>= k) := by
        funext h1; rw [hlen, bind_ok]
      rw [heq]
      cases hu : poly1305_update fuel hA sb mctx x with
      | ub m => rw [hu] at hpair; cases hpair
      | ok h1 =>
        rw [hu, bind_ok] at hpair
        rw [bind_ok, hpair, bind_ok]
    · rfl
  refine ⟨h5, ?_, hsan5, fun k hk1 hk2 hk3 hk4 hk5 hk6 =>
    (hfr5 k hk1 hk2 hk3 hk4 hk5 hk6).trans
      ((hfr4 k hk1 hk2 hk3 hk4 hk5 hk6).trans
        ((hfr3 k hk1 hk2 hk3 hk4 hk5 hk6).trans
          ((hfr2 k hk1 hk2 hk3 hk4 hk5 hk6).trans (hfr1 k hk1 hk2 hk3 hk4 hk5 hk6))))⟩
  rw [hinit, bind_ok]
  rw [hpair_bind hp1]; simp only [hlad, ↓reduceIte]
  rw [hpair_bind hp2]; simp only [hlct, ↓reduceIte]
  rw [bind_ok]
  have hstore_lbuf := sliceStoreU64LE_pair_eq_natTo8 aad.size ct.size haad_small hct_small
  cases hs0 : sliceStoreU64LE (Array.replicate 16 (0 : U8)) (0 : I64) (i64ToU64 (Int64.ofInt aad.size)) with
  | ub m => rw [hs0] at hstore_lbuf; cases hstore_lbuf
  | ok l0 =>
    rw [hs0, bind_ok] at hstore_lbuf
    rw [bind_ok, bind_ok, hstore_lbuf, bind_ok, hu3, bind_ok, hfin]
    apply congrArg (fun t => Result.ok (t, h5))
    rw [htag_eq]
    -- Show the accumulated Poly1305 state equals `poly1305MacBytes otk (aeadMacData aad ct)`
    unfold poly1305MacBytes poly1305MacNat
    apply congrArg natTo16LeBytes
    apply congrArg (· % 2 ^ 128)
    apply congrArg (· + keyPadS otk)
    simp only [List.nil_append, Array.length_toList]
    exact poly1305_aead_mac_combine otk aad ct

private theorem chachaInitState_seek1 (effKey effIv : OdinSlice U8) :
    ({ stateAdvanceCtr (chachaInitState effKey 0 effIv) 1 with
      w12 := (1 : U64).toUInt32,
      w13 := if true = true then (stateAdvanceCtr (chachaInitState effKey 0 effIv) 1).w13 else ((1 : U64) >>> 32).toUInt32 } : ChaChaState) =
      chachaInitState effKey 1 effIv := by
  have hw13 := stateAdvanceCtr_one_w13_eq (chachaInitState effKey 0 effIv) (by dsimp [chachaInitState]; decide)
  simp only [↓reduceIte, hw13]
  rfl

private theorem aead_seal_res_eq (key iv aad pt : OdinSlice U8) (isXChaCha : Bool) :
    let effKey := if isXChaCha then hchacha20Spec key (iv.extract 0 16) else key
    let effIv := if isXChaCha then xchachaNonce12 iv else iv
    let otk := poly1305KeyGen effKey effIv
    let ct := chacha20Encrypt effKey 1 effIv pt
    (ct, poly1305MacBytes otk (aeadMacData aad ct)) =
      if isXChaCha then xaeadSealSpec key iv aad pt else aeadSealSpec key iv aad pt := by
  cases isXChaCha <;> rfl

/-- End-to-end functional correctness, frame soundness, and stack cleanup of
    RFC 8439 §2.8 (`isXChaCha = false`) and XChaCha20-Poly1305 (`isXChaCha = true`) AEAD seal
    composed over the captured official Odin `core:crypto` procedures. -/
theorem aead_seal_captured_spec
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (ctx : Context) (dst tag iv aad pt : OdinSlice U8)
    (key : OdinSlice U8) (impl : chacha20_Implementation) (isXChaCha : Bool)
    (hst : aeadCtxState h ctx key impl isXChaCha)
    (hfresh : stackFresh h stackBase 13)
    (htag : tag.size = 16)
    (hiv : iv.size = if isXChaCha then 24 else 12)
    (hdst : dst.size = pt.size)
    (haad_small : aad.size < 2 ^ 63)
    (hpt_bound : pt.size ≤ 274877906880)
    (hfuel16 : 16 < fuel)
    (hfuel_aad : aad.size / 16 + 1 < fuel)
    (hfuel_pt : pt.size / 16 + 1 < fuel) :
    let res := if isXChaCha then xaeadSealSpec key iv aad pt else aeadSealSpec key iv aad pt
    aeadSealCaptured fuel h stackBase ctx dst tag iv aad pt = .ok (res.1, res.2, h) := by
  intro res
  unfold aeadSealCaptured
  rcases hst with ⟨halloc, hkey_sz, hkAt, _, hxAt, hiAt⟩
  rw [hiAt, bind_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hxAt, bind_ok, validate_common_slice_sizes_spec tag iv aad pt isXChaCha htag hiv hpt_bound, bind_ok]
  have hpt_small : pt.size < 2 ^ 63 := by omega
  rw [sliceLen_of_lt dst (by omega), bind_ok, sliceLen_of_lt pt hpt_small, bind_ok, hdst]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [readBytesSlice_32_eq halloc.2.1 hkey_sz hkAt, bind_ok]
  -- Derive `(effKey, effIv)` for both standard and XChaCha modes
  let effKey : OdinSlice U8 := if isXChaCha then hchacha20Spec key (iv.extract 0 16) else key
  let effIv : OdinSlice U8 := if isXChaCha then xchachaNonce12 iv else iv
  have heffKey_sz : effKey.size = 32 := by
    cases isXChaCha
    · exact hkey_sz
    · simp [effKey, hchacha20Spec, u32ToLeBytesList]
  have heffIv_sz : effIv.size = 12 := by
    cases isXChaCha
    · exact hiv
    · simp only [effIv, xchachaNonce12, ↓reduceIte, Array.size_append, Array.size_extract]
      simp at hiv; change 4 + (min 24 iv.size - 16) = 12; omega
  have heff_eval : ∀ {β : Type} (k : OdinSlice U8 × OdinSlice U8 → Result β),
      (if isXChaCha = true then do
        let iv16 ← sliceSub iv 0 16
        let subkey ← ref_hchacha20 fuel (Array.replicate 32 0) key iv16
        let iv8 ← sliceSub iv 16 24
        let __x ← pure (subkey, #[0, 0, 0, 0] ++ iv8)
        k __x
      else do
        let __x ← pure (key, iv)
        k __x) = k (effKey, effIv) := by
    intro β k
    cases isXChaCha with
    | false => rfl
    | true =>
      simp only [↓reduceIte, effKey, effIv, xchachaNonce12]
      have hiv24 : iv.size = 24 := by simpa using hiv
      have hsub16 : sliceSub iv (0 : I64) (16 : I64) = .ok (iv.extract 0 16) :=
        sliceSub_of_bounds iv 0 16 (by decide) (by omega) (by omega)
      have hsub8 : sliceSub iv (16 : I64) (24 : I64) = .ok (iv.extract 16 24) :=
        sliceSub_of_bounds iv 16 24 (by decide) (by omega) (by omega)
      rw [hsub16, bind_ok,
          ref_hchacha20_spec fuel (Array.replicate 32 0) key (iv.extract 0 16)
            (by decide) hkey_sz (by simp [Array.size_extract]; omega) (by omega),
          bind_ok, hsub8, bind_ok]
      rfl
  rw [heff_eval]
  dsimp only
  -- Allocate ChaCha20 context at `stackBase + 0..5`
  have hfresh_cc : stackFresh h stackBase 6 := fun i hi => hfresh i (by omega)
  obtain ⟨h1, hacc_cc, hccA1, hfr_cc⟩ := allocChaChaCtx_spec h stackBase hfresh_cc
  rw [hacc_cc, bind_ok]
  dsimp only
  let sctx : _chacha20_Context :=
    { _s := { alloc := stackBase + 0, offset := 0 },
      _buffer := { alloc := stackBase + 1, offset := 0 },
      _off := { alloc := stackBase + 2, offset := 0 },
      _is_ietf_flavor := { alloc := stackBase + 3, offset := 0 },
      _is_initialized := { alloc := stackBase + 4, offset := 0 },
      _is_exhausted := { alloc := stackBase + 5, offset := 0 } }
  -- Initialize ChaCha20 context
  obtain ⟨h2, hci, hccSt2, hfr_ci⟩ := chacha20_init_spec h1 sctx effKey effIv false hccA1 heffKey_sz heffIv_sz
  rw [hci, bind_ok]
  -- Generate block 0 (Poly1305 one-time key)
  have hconst0 : (chachaInitState effKey 0 effIv).w0 = 1634760805 ∧
      (chachaInitState effKey 0 effIv).w1 = 857760878 ∧
      (chachaInitState effKey 0 effIv).w2 = 2036477234 ∧
      (chachaInitState effKey 0 effIv).w3 = 1797285236 := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨blk0, h3, hblk0_sz, hsb0, hblk0_in, _, hccSt3, hfr_b0⟩ :=
    ref_stream_blocks_spec fuel h2 sctx (Array.replicate 64 0) none 1
      (chachaInitState effKey 0 effIv) 64 true hconst0 hccSt2
      (by dsimp [chachaInitState]; decide) (by dsimp [chachaInitState]; decide) (by decide) (by decide)
      (fun _ hb => by cases hb) (by omega) (by omega)
  rw [show (1 : I64) = Int64.ofInt ((1 : Nat) : Int) from rfl, hsb0, bind_ok]
  have hblk0_eq : blk0 = chacha20Block effKey 0 effIv := by
    unfold chacha20Block stateToBytes64
    have hex : blk0.extract 0 (64 * 1) = blk0 := by
      apply Array.ext
      · simp only [Array.size_extract, hblk0_sz, Array.size_replicate]; decide
      · intro i hi1 hi2; simp only [Array.getElem_extract, Nat.zero_add]
    rw [← hex, hblk0_in]
    simp only [streamBlocksBytes, chacha20StateBlocks, List.append_nil]
  have hsub_otk : sliceSub blk0 (0 : I64) (32 : I64) = .ok (poly1305KeyGen effKey effIv) := by
    rw [hblk0_eq]
    have hsz64 : (chacha20Block effKey 0 effIv).size = 64 := by
      unfold chacha20Block stateToBytes64; simp [stateToBytes64List_length]
    exact sliceSub_of_bounds _ 0 32 (by decide) (by omega) (by omega)
  rw [hsub_otk, bind_ok]
  let otk := poly1305KeyGen effKey effIv
  have hotk_sz : otk.size = 32 := by
    unfold otk poly1305KeyGen chacha20Block stateToBytes64
    simp [stateToBytes64List_length]
  -- Track frame of `h3` relative to `h`: only `stackBase + 0..5` touched
  have hfr3 : ∀ k : AllocId, k ≠ stackBase + 0 → k ≠ stackBase + 1 → k ≠ stackBase + 2 →
      k ≠ stackBase + 3 → k ≠ stackBase + 4 → k ≠ stackBase + 5 → h3 k = h k := fun k h0 h1' h2' h3' h4' h5' =>
    (hfr_b0 k h0 h1' h2' h3' h4' h5').trans ((hfr_ci k h0 h1' h2' h3' h4' h5').trans (hfr_cc k h0 h1' h2' h3' h4' h5'))
  -- Allocate Poly1305 context at `stackBase + 6..11`
  have hfresh_p3 : stackFresh h3 (stackBase + 6) 6 := by
    intro i hi
    rw [Nat.add_assoc stackBase 6 i,
        hfr3 (stackBase + (6 + i)) (allocId_add_ne (by omega)) (allocId_add_ne (by omega)) (allocId_add_ne (by omega))
          (allocId_add_ne (by omega)) (allocId_add_ne (by omega)) (allocId_add_ne (by omega))]
    exact hfresh (6 + i) (by omega)
  obtain ⟨h4, hacc_p, hpA4, hfr_p⟩ := allocPolyCtx_spec h3 (stackBase + 6) hfresh_p3
  rw [hacc_p, bind_ok]
  dsimp only
  let mctx : poly1305_Context :=
    { _r := { alloc := stackBase + 6 + 0, offset := 0 },
      _a := { alloc := stackBase + 6 + 1, offset := 0 },
      _s := { alloc := stackBase + 6 + 2, offset := 0 },
      _buffer := { alloc := stackBase + 6 + 3, offset := 0 },
      _leftover := { alloc := stackBase + 6 + 4, offset := 0 },
      _is_initialized := { alloc := stackBase + 6 + 5, offset := 0 } }
  have hfresh_sb12_4 : stackFresh h4 (stackBase + 12) 1 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [Nat.add_zero,
        hfr_p (stackBase + 12) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
          (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)),
        hfr3 (stackBase + 12) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
          (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))]
    exact hfresh 12 (by decide)
  -- Helper: preserve `ccCtxState` across a `p1305CtxFrame` at `stackBase + 6..11`
  have hcc_pres : ∀ {hA hB : SepHeap} {st : ChaChaState} {o : I64} {ie ex : Bool},
      ccCtxState hA sctx st o ie ex →
      (∀ k, k ≠ stackBase + 6 + 0 → k ≠ stackBase + 6 + 1 → k ≠ stackBase + 6 + 2 →
            k ≠ stackBase + 6 + 3 → k ≠ stackBase + 6 + 4 → k ≠ stackBase + 6 + 5 → hB k = hA k) →
      ccCtxState hB sctx st o ie ex := by
    intro hA hB st o ie ex ⟨⟨hd, a0, a1, a2, a3, a4, a5⟩, hsAt, ho, hf, hi', he⟩ hfr
    have e0 : hB (stackBase + 0) = hA (stackBase + 0) := hfr (stackBase + 0) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
    have e1 : hB (stackBase + 1) = hA (stackBase + 1) := hfr (stackBase + 1) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
    have e2 : hB (stackBase + 2) = hA (stackBase + 2) := hfr (stackBase + 2) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
    have e3 : hB (stackBase + 3) = hA (stackBase + 3) := hfr (stackBase + 3) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
    have e4 : hB (stackBase + 4) = hA (stackBase + 4) := hfr (stackBase + 4) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
    have e5 : hB (stackBase + 5) = hA (stackBase + 5) := hfr (stackBase + 5) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
    exact ⟨⟨hd, bytesAlloc_congr e0.symm a0, bytesAlloc_congr e1.symm a1, bytesAlloc_congr e2.symm a2,
      bytesAlloc_congr e3.symm a3, bytesAlloc_congr e4.symm a4, bytesAlloc_congr e5.symm a5⟩,
      ccStateAt_congr e0.symm hsAt,
      by rw [readI64LE_congr e2]; exact ho,
      by rw [readBoolByte_congr e3]; exact hf,
      by rw [readBoolByte_congr e4]; exact hi',
      by rw [readBoolByte_congr e5]; exact he⟩
  -- Helper: preserve `p1305CtxState` across a `ccCtxFrame` at `stackBase + 0..5`
  have hp_pres : ∀ {hA hB : SepHeap} {r s acc : Nat} {buf : List U8},
      p1305CtxState hA mctx r s acc buf → ccCtxFrame sctx hA hB →
      p1305CtxState hB mctx r s acc buf := by
    intro hA hB r s acc buf ⟨⟨hd, rA, aA, sA, bA, lA, iA⟩, hi', ⟨r0, r1, r2, hrAt, hrT, hrE⟩,
      ⟨a0, a1, a2, haAt, haT, haE⟩, ⟨s0, s1, hs0, hs1, hsE⟩, hbl, hlo, hbuf⟩ hfr
    have e0 : hB (stackBase + 6 + 0) = hA (stackBase + 6 + 0) := hfr (stackBase + 6 + 0) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide))
    have e1 : hB (stackBase + 6 + 1) = hA (stackBase + 6 + 1) := hfr (stackBase + 6 + 1) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide))
    have e2 : hB (stackBase + 6 + 2) = hA (stackBase + 6 + 2) := hfr (stackBase + 6 + 2) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide))
    have e3 : hB (stackBase + 6 + 3) = hA (stackBase + 6 + 3) := hfr (stackBase + 6 + 3) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide))
    have e4 : hB (stackBase + 6 + 4) = hA (stackBase + 6 + 4) := hfr (stackBase + 6 + 4) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide))
    have e5 : hB (stackBase + 6 + 5) = hA (stackBase + 6 + 5) := hfr (stackBase + 6 + 5) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide))
    exact ⟨⟨hd, bytesAlloc_congr e0.symm rA, bytesAlloc_congr e1.symm aA, bytesAlloc_congr e2.symm sA,
      bytesAlloc_congr e3.symm bA, bytesAlloc_congr e4.symm lA, bytesAlloc_congr e5.symm iA⟩,
      by rw [readBoolByte_congr e5]; exact hi',
      ⟨r0, r1, r2, fe3At_congr e0.symm hrAt, hrT, hrE⟩,
      ⟨a0, a1, a2, fe3At_congr e1.symm haAt, haT, haE⟩,
      ⟨s0, s1, by rw [readArrU64LE_congr e2]; exact hs0, by rw [readArrU64LE_congr e2]; exact hs1, hsE⟩,
      hbl, by rw [readI64LE_congr e4]; exact hlo,
      fun i hi => by rw [readArrByte_congr e3]; exact hbuf i hi⟩
  -- Poly1305 init + aad + pad16(aad)
  obtain ⟨h5, hpi, hpSt5, hfr_pi⟩ := p1305_init_spec h4 (stackBase + 12) mctx otk hpA4 hfresh_sb12_4 hotk_sz
  rw [hpi, bind_ok]
  have hfresh_sb12_5 : stackFresh h5 (stackBase + 12) 1 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [Nat.add_zero, hfr_pi (stackBase + 12) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))]
    have h0 := hfresh_sb12_4 0 (by decide); rwa [Nat.add_zero] at h0
  obtain ⟨h6, hpa1, hpSt6, hfr_pa1⟩ :=
    p1305_update_pad16_pair fuel h5 (stackBase + 12) mctx aad _ _ 0 hpSt5 hfresh_sb12_5 haad_small hfuel_aad
  have hlad : sliceLen aad = .ok (Int64.ofInt aad.size) := sliceLen_of_lt aad haad_small
  have hpa1_cont : ∀ {β : Type} (k : SepHeap → Result β),
      (poly1305_update fuel h5 (stackBase + 12) mctx aad >>= fun h =>
       sliceLen aad >>= fun la => _update_mac_pad16 fuel h (stackBase + 12) mctx la >>= k) = k h6 := by
    intro β k
    cases hu_aad : poly1305_update fuel h5 (stackBase + 12) mctx aad with
    | ub m => rw [hu_aad] at hpa1; cases hpa1
    | ok h5a => rw [hu_aad, bind_ok] at hpa1; rw [bind_ok, hlad, bind_ok, hpa1, bind_ok]
  rw [hpa1_cont]
  -- Seek ChaCha20 to counter 1, encrypt plaintext, reset ChaCha20
  have hccSt6 : ccCtxState h6 sctx (stateAdvanceCtr (chachaInitState effKey 0 effIv) 1) 64 true false :=
    hcc_pres (hcc_pres (hcc_pres hccSt3 hfr_p) hfr_pi) hfr_pa1
  obtain ⟨h7, hsk, hccSt7, hfr_sk⟩ := chacha20_seek_spec h6 sctx _ 64 true false (1 : U64) hccSt6 (by decide)
  rw [hsk, bind_ok]
  rw [chachaInitState_seek1 effKey effIv] at hccSt7
  have hpt_blocks_bound : (1 : U32).toNat + (pt.size + 63) / 64 ≤ 2 ^ 32 :=
    nat_aead_pt_blocks_bound hpt_bound
  obtain ⟨h8, hxor, hccA8, hfr_xor⟩ :=
    chacha20XorBlocksCaptured_spec fuel h7 sctx effKey effIv pt 1 64 hccSt7
      hpt_blocks_bound (nat_aead_pt_add64_lt_pow63 hpt_bound) (nat_aead_fuel_inner hfuel16) (nat_aead_fuel_outer hfuel16 hfuel_pt)
  rw [hxor, bind_ok]
  obtain ⟨h9, hrst, hccSan9, hfr_rst⟩ := chacha20_reset_spec h8 sctx hccA8
  rw [hrst, bind_ok]
  let ct := chacha20Encrypt effKey 1 effIv pt
  have hct_sz : ct.size = pt.size := by
    unfold ct chacha20Encrypt
    have hks_len : (chacha20KeystreamBlocks effKey 1 effIv ((pt.size + 63) / 64)).length =
        64 * ((pt.size + 63) / 64) := by
      rw [← chacha20StateBlocks_eq_keystreamBlocks effKey effIv 1 _ hpt_blocks_bound]
      exact chacha20StateBlocks_length _ _
    simp only [List.size_toArray, xorBytesList_length, Array.length_toList, List.length_take, hks_len]
    clear hks_len
    omega
  -- Poly1305 update(ct) + pad16(ct) + update(lBuf) + final(tag)
  have hfr_cc69 : ccCtxFrame sctx h6 h9 := fun k hk0 hk1 hk2 hk3 hk4 hk5 =>
    (hfr_rst k hk0 hk1 hk2 hk3 hk4 hk5).trans
      ((hfr_xor k hk0 hk1 hk2 hk3 hk4 hk5).trans (hfr_sk k hk0 hk1 hk2 hk3 hk4 hk5))
  have hpSt9 := hp_pres hpSt6 hfr_cc69
  have hfresh_sb12_9 : stackFresh h9 (stackBase + 12) 1 := by
    intro i hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    rw [Nat.add_zero,
        hfr_cc69 (stackBase + 12) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)),
        hfr_pa1 (stackBase + 12) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))]
    have h0 := hfresh_sb12_5 0 (by decide); rwa [Nat.add_zero] at h0
  have hct_lt63 : ct.size < 2 ^ 63 := by rw [hct_sz]; exact nat_aead_pt_lt_pow63 hpt_bound
  obtain ⟨h10, hpa2, hpSt10, hfr_pa2⟩ :=
    p1305_update_pad16_pair fuel h9 (stackBase + 12) mctx ct _ _ _ hpSt9 hfresh_sb12_9
      hct_lt63 (by rw [hct_sz]; exact hfuel_pt)
  have hlct : sliceLen ct = .ok (Int64.ofInt ct.size) := sliceLen_of_lt ct hct_lt63
  have hpa2_cont : ∀ {β : Type} (k : SepHeap → Result β),
      (poly1305_update fuel h9 (stackBase + 12) mctx ct >>= fun h =>
       sliceLen ct >>= fun lc => _update_mac_pad16 fuel h (stackBase + 12) mctx lc >>= k) = k h10 := by
    intro β k
    cases hu_ct : poly1305_update fuel h9 (stackBase + 12) mctx ct with
    | ub m => rw [hu_ct] at hpa2; cases hpa2
    | ok h9a => rw [hu_ct, bind_ok] at hpa2; rw [bind_ok, hlct, bind_ok, hpa2, bind_ok]
  rw [hpa2_cont]
  rw [hlad, bind_ok]
  have hstore_lbuf := sliceStoreU64LE_pair_eq_natTo8 aad.size ct.size haad_small hct_lt63
  have hlbuf_cont : ∀ {β : Type} (k : OdinSlice U8 → Result β),
      (sliceStoreU64LE (Array.replicate 16 (0 : U8)) (0 : I64) (i64ToU64 (Int64.ofInt aad.size)) >>= fun lBuf0 =>
       sliceLen ct >>= fun lc => sliceStoreU64LE lBuf0 (8 : I64) (i64ToU64 lc) >>= k) =
      k (natTo8LeBytes aad.size ++ natTo8LeBytes ct.size) := by
    intro β k
    cases hs0 : sliceStoreU64LE (Array.replicate 16 (0 : U8)) (0 : I64) (i64ToU64 (Int64.ofInt aad.size)) with
    | ub m => rw [hs0] at hstore_lbuf; cases hstore_lbuf
    | ok l0 => rw [hs0, bind_ok] at hstore_lbuf; rw [bind_ok, hlct, bind_ok, hstore_lbuf, bind_ok]
  rw [hlbuf_cont]
  let lBuf : OdinSlice U8 := natTo8LeBytes aad.size ++ natTo8LeBytes ct.size
  have hlbuf_sz : lBuf.size = 16 := by simp [lBuf, natTo8LeBytes]
  have hfresh_sb12_10 : stackFresh h10 (stackBase + 12) 1 := by
    intro i hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    rw [Nat.add_zero, hfr_pa2 (stackBase + 12) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))]
    have h0 := hfresh_sb12_9 0 (by decide); rwa [Nat.add_zero] at h0
  obtain ⟨h11, hu_lb, hpSt11, hfr_lb⟩ :=
    p1305_update_spec fuel h10 (stackBase + 12) mctx lBuf _ _ _ [] hpSt10 hfresh_sb12_10
      (by rw [hlbuf_sz]; exact nat_aead_16_lt_pow63) (by rw [hlbuf_sz]; exact nat_aead_fuel_lbuf hfuel16)
  rw [hu_lb, bind_ok]
  have hfresh_sb12_11 : stackFresh h11 (stackBase + 12) 1 := by
    intro i hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    rw [Nat.add_zero, hfr_lb (stackBase + 12) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))]
    have h0 := hfresh_sb12_10 0 (by decide); rwa [Nat.add_zero] at h0
  obtain ⟨tagOut, h12, hfin, htag_eq, hpSan12, hfr_fin⟩ :=
    p1305_final_spec fuel h11 (stackBase + 12) mctx tag _ _ _ _ hpSt11 hfresh_sb12_11 htag hfuel16
  rw [hfin, bind_ok]
  -- Compute exact tag value = `poly1305MacBytes otk (aeadMacData aad ct)`
  have htag_mac : tagOut = poly1305MacBytes otk (aeadMacData aad ct) := by
    rw [htag_eq]
    unfold poly1305MacBytes poly1305MacNat
    apply congrArg natTo16LeBytes
    apply congrArg (· % 2 ^ 128)
    apply congrArg (· + keyPadS otk)
    simp only [List.nil_append, Array.length_toList]
    exact poly1305_aead_mac_combine otk aad ct
  -- Free Poly1305 context (`stackBase + 6..11`) then ChaCha20 context (`stackBase + 0..5`)
  -- First show `h12` equals `h9` outside `stackBase + 6..11`
  have hfr_p912 : p1305CtxFrame mctx h9 h12 := fun k hk0 hk1 hk2 hk3 hk4 hk5 =>
    (hfr_fin k hk0 hk1 hk2 hk3 hk4 hk5).trans
      ((hfr_lb k hk0 hk1 hk2 hk3 hk4 hk5).trans (hfr_pa2 k hk0 hk1 hk2 hk3 hk4 hk5))
  have hfr_p312 : ∀ k : AllocId,
      k ≠ stackBase + 6 + 0 → k ≠ stackBase + 6 + 1 → k ≠ stackBase + 6 + 2 →
      k ≠ stackBase + 6 + 3 → k ≠ stackBase + 6 + 4 → k ≠ stackBase + 6 + 5 →
      h12 k = if k = stackBase + 0 ∨ k = stackBase + 1 ∨ k = stackBase + 2 ∨
                 k = stackBase + 3 ∨ k = stackBase + 4 ∨ k = stackBase + 5
              then h9 k else h3 k := by
    intro k hk0 hk1 hk2 hk3 hk4 hk5
    rw [hfr_p912 k hk0 hk1 hk2 hk3 hk4 hk5]
    split
    · rfl
    · rename_i hnot
      have h0 : k ≠ stackBase + 0 := fun e => hnot (Or.inl e)
      have h1' : k ≠ stackBase + 1 := fun e => hnot (Or.inr (Or.inl e))
      have h2' : k ≠ stackBase + 2 := fun e => hnot (Or.inr (Or.inr (Or.inl e)))
      have h3' : k ≠ stackBase + 3 := fun e => hnot (Or.inr (Or.inr (Or.inr (Or.inl e))))
      have h4' : k ≠ stackBase + 4 := fun e => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
      have h5' : k ≠ stackBase + 5 := fun e => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))
      rw [hfr_cc69 k h0 h1' h2' h3' h4' h5', hfr_pa1 k hk0 hk1 hk2 hk3 hk4 hk5,
          hfr_pi k hk0 hk1 hk2 hk3 hk4 hk5, hfr_p k hk0 hk1 hk2 hk3 hk4 hk5]
  let hAfterPoly : SepHeap := fun k =>
    if k = stackBase + 0 ∨ k = stackBase + 1 ∨ k = stackBase + 2 ∨
       k = stackBase + 3 ∨ k = stackBase + 4 ∨ k = stackBase + 5
    then h9 k else h3 k
  have hfresh_ap : stackFresh hAfterPoly (stackBase + 6) 6 := by
    intro i hi
    simp only [hAfterPoly]
    have hnot : ¬ (stackBase + 6 + i = stackBase + 0 ∨ stackBase + 6 + i = stackBase + 1 ∨
        stackBase + 6 + i = stackBase + 2 ∨ stackBase + 6 + i = stackBase + 3 ∨
        stackBase + 6 + i = stackBase + 4 ∨ stackBase + 6 + i = stackBase + 5) := by
      rintro (h | h | h | h | h | h)
      · exact allocId_add2_ne (by omega : 6 + i ≠ 0) h
      · exact allocId_add2_ne (by omega : 6 + i ≠ 1) h
      · exact allocId_add2_ne (by omega : 6 + i ≠ 2) h
      · exact allocId_add2_ne (by omega : 6 + i ≠ 3) h
      · exact allocId_add2_ne (by omega : 6 + i ≠ 4) h
      · exact allocId_add2_ne (by omega : 6 + i ≠ 5) h
    simp only [hnot, ↓reduceIte]
    exact hfresh_p3 i hi
  have hfree_p : freePolyCtx h12 (stackBase + 6) = .ok hAfterPoly :=
    freePolyCtx_spec h12 hAfterPoly (stackBase + 6) hfresh_ap hpSan12.1 hfr_p312
  rw [hfree_p, bind_ok]
  have hccA_ap : ccCtxAlloc hAfterPoly sctx := by
    rcases hccSan9.1 with ⟨hd, a0, a1, a2, a3, a4, a5⟩
    have e0 : hAfterPoly (stackBase + 0) = h9 (stackBase + 0) := by simp [hAfterPoly]
    have e1 : hAfterPoly (stackBase + 1) = h9 (stackBase + 1) := by simp [hAfterPoly]
    have e2 : hAfterPoly (stackBase + 2) = h9 (stackBase + 2) := by simp [hAfterPoly]
    have e3 : hAfterPoly (stackBase + 3) = h9 (stackBase + 3) := by simp [hAfterPoly]
    have e4 : hAfterPoly (stackBase + 4) = h9 (stackBase + 4) := by simp [hAfterPoly]
    have e5 : hAfterPoly (stackBase + 5) = h9 (stackBase + 5) := by simp [hAfterPoly]
    exact ⟨hd, bytesAlloc_congr e0.symm a0, bytesAlloc_congr e1.symm a1, bytesAlloc_congr e2.symm a2,
      bytesAlloc_congr e3.symm a3, bytesAlloc_congr e4.symm a4, bytesAlloc_congr e5.symm a5⟩
  have hfr_ap : ∀ k : AllocId, k ≠ stackBase + 0 → k ≠ stackBase + 1 → k ≠ stackBase + 2 →
      k ≠ stackBase + 3 → k ≠ stackBase + 4 → k ≠ stackBase + 5 → hAfterPoly k = h k := by
    intro k h0 h1' h2' h3' h4' h5'
    simp only [hAfterPoly, h0, h1', h2', h3', h4', h5', or_self, ↓reduceIte]
    exact hfr3 k h0 h1' h2' h3' h4' h5'
  have hfree_cc : freeChaChaCtx hAfterPoly stackBase = .ok h :=
    freeChaChaCtx_spec hAfterPoly h stackBase hfresh_cc hccA_ap hfr_ap
  rw [hfree_cc, bind_ok, htag_mac]
  have hres_eq : (ct, poly1305MacBytes otk (aeadMacData aad ct)) = res :=
    aead_seal_res_eq key iv aad pt isXChaCha
  rw [← hres_eq]; rfl

/-- End-to-end functional correctness, constant-time tag authentication, zero-on-reject,
    frame soundness, and stack cleanup of RFC 8439 §2.8 (`isXChaCha = false`) and
    XChaCha20-Poly1305 (`isXChaCha = true`) AEAD open over captured official Odin procs. -/
theorem aead_open_captured_spec
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (ctx : Context) (dst iv aad ct tag : OdinSlice U8)
    (key : OdinSlice U8) (impl : chacha20_Implementation) (isXChaCha : Bool)
    (hst : aeadCtxState h ctx key impl isXChaCha)
    (hfresh : stackFresh h stackBase 13)
    (htag : tag.size = 16)
    (hiv : iv.size = if isXChaCha then 24 else 12)
    (hdst : dst.size = ct.size)
    (haad_small : aad.size < 2 ^ 63)
    (hct_bound : ct.size ≤ 274877906880)
    (hfuel16 : 16 < fuel)
    (hfuel_aad : aad.size / 16 + 1 < fuel)
    (hfuel_ct : ct.size / 16 + 1 < fuel) :
    let res := if isXChaCha then xaeadOpenSpec key iv aad ct tag else aeadOpenSpec key iv aad ct tag
    aeadOpenCaptured fuel h stackBase ctx dst iv aad ct tag =
      .ok (Option.elim res (Array.replicate ct.size (0 : U8), false, h) (fun pt => (pt, true, h))) := by
  intro res
  unfold aeadOpenCaptured
  rcases hst with ⟨halloc, hkey_sz, hkAt, _, hxAt, hiAt⟩
  rw [hiAt, bind_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hxAt, bind_ok, validate_common_slice_sizes_spec tag iv aad ct isXChaCha htag hiv hct_bound, bind_ok]
  have hct_small : ct.size < 2 ^ 63 := by omega
  rw [sliceLen_of_lt ct hct_small, bind_ok, sliceLen_of_lt dst (by omega), bind_ok, hdst]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [readBytesSlice_32_eq halloc.2.1 hkey_sz hkAt, bind_ok]
  let effKey : OdinSlice U8 := if isXChaCha then hchacha20Spec key (iv.extract 0 16) else key
  let effIv : OdinSlice U8 := if isXChaCha then xchachaNonce12 iv else iv
  have heffKey_sz : effKey.size = 32 := by
    cases isXChaCha
    · exact hkey_sz
    · simp [effKey, hchacha20Spec, u32ToLeBytesList]
  have heffIv_sz : effIv.size = 12 := by
    cases isXChaCha
    · exact hiv
    · simp only [effIv, xchachaNonce12, ↓reduceIte, Array.size_append, Array.size_extract]
      simp at hiv; change 4 + (min 24 iv.size - 16) = 12; omega
  have heff_eval : ∀ {β : Type} (k : OdinSlice U8 × OdinSlice U8 → Result β),
      (if isXChaCha = true then do
        let iv16 ← sliceSub iv 0 16
        let subkey ← ref_hchacha20 fuel (Array.replicate 32 0) key iv16
        let iv8 ← sliceSub iv 16 24
        let __x ← pure (subkey, #[0, 0, 0, 0] ++ iv8)
        k __x
      else do
        let __x ← pure (key, iv)
        k __x) = k (effKey, effIv) := by
    intro β k
    cases isXChaCha with
    | false => rfl
    | true =>
      simp only [↓reduceIte, effKey, effIv, xchachaNonce12]
      have hiv24 : iv.size = 24 := by simpa using hiv
      have hsub16 : sliceSub iv (0 : I64) (16 : I64) = .ok (iv.extract 0 16) :=
        sliceSub_of_bounds iv 0 16 (by decide) (by omega) (by omega)
      have hsub8 : sliceSub iv (16 : I64) (24 : I64) = .ok (iv.extract 16 24) :=
        sliceSub_of_bounds iv 16 24 (by decide) (by omega) (by omega)
      rw [hsub16, bind_ok,
          ref_hchacha20_spec fuel (Array.replicate 32 0) key (iv.extract 0 16)
            (by decide) hkey_sz (by simp [Array.size_extract]; omega) (by omega),
          bind_ok, hsub8, bind_ok]
      rfl
  rw [heff_eval]
  dsimp only
  have hfresh_cc : stackFresh h stackBase 6 := fun i hi => hfresh i (by omega)
  obtain ⟨h1, hacc_cc, hccA1, hfr_cc⟩ := allocChaChaCtx_spec h stackBase hfresh_cc
  rw [hacc_cc, bind_ok]
  dsimp only
  let sctx : _chacha20_Context :=
    { _s := { alloc := stackBase + 0, offset := 0 },
      _buffer := { alloc := stackBase + 1, offset := 0 },
      _off := { alloc := stackBase + 2, offset := 0 },
      _is_ietf_flavor := { alloc := stackBase + 3, offset := 0 },
      _is_initialized := { alloc := stackBase + 4, offset := 0 },
      _is_exhausted := { alloc := stackBase + 5, offset := 0 } }
  obtain ⟨h2, hci, hccSt2, hfr_ci⟩ := chacha20_init_spec h1 sctx effKey effIv false hccA1 heffKey_sz heffIv_sz
  rw [hci, bind_ok]
  have hconst0 : (chachaInitState effKey 0 effIv).w0 = 1634760805 ∧
      (chachaInitState effKey 0 effIv).w1 = 857760878 ∧
      (chachaInitState effKey 0 effIv).w2 = 2036477234 ∧
      (chachaInitState effKey 0 effIv).w3 = 1797285236 := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨blk0, h3, hblk0_sz, hsb0, hblk0_in, _, hccSt3, hfr_b0⟩ :=
    ref_stream_blocks_spec fuel h2 sctx (Array.replicate 64 0) none 1
      (chachaInitState effKey 0 effIv) 64 true hconst0 hccSt2
      (by dsimp [chachaInitState]; decide) (by dsimp [chachaInitState]; decide) (by decide) (by decide)
      (fun _ hb => by cases hb) (by omega) (by omega)
  rw [show (1 : I64) = Int64.ofInt ((1 : Nat) : Int) from rfl, hsb0, bind_ok]
  have hblk0_eq : blk0 = chacha20Block effKey 0 effIv := by
    unfold chacha20Block stateToBytes64
    have hex : blk0.extract 0 (64 * 1) = blk0 := by
      apply Array.ext
      · simp only [Array.size_extract, hblk0_sz, Array.size_replicate]; decide
      · intro i hi1 hi2; simp only [Array.getElem_extract, Nat.zero_add]
    rw [← hex, hblk0_in]
    simp only [streamBlocksBytes, chacha20StateBlocks, List.append_nil]
  have hsub_otk : sliceSub blk0 (0 : I64) (32 : I64) = .ok (poly1305KeyGen effKey effIv) := by
    rw [hblk0_eq]
    have hsz64 : (chacha20Block effKey 0 effIv).size = 64 := by
      unfold chacha20Block stateToBytes64; simp [stateToBytes64List_length]
    exact sliceSub_of_bounds _ 0 32 (by decide) (by omega) (by omega)
  rw [hsub_otk, bind_ok]
  let otk := poly1305KeyGen effKey effIv
  have hotk_sz : otk.size = 32 := by
    unfold otk poly1305KeyGen chacha20Block stateToBytes64
    simp [stateToBytes64List_length]
  have hfr3 : ∀ k : AllocId, k ≠ stackBase + 0 → k ≠ stackBase + 1 → k ≠ stackBase + 2 →
      k ≠ stackBase + 3 → k ≠ stackBase + 4 → k ≠ stackBase + 5 → h3 k = h k := fun k h0 h1' h2' h3' h4' h5' =>
    (hfr_b0 k h0 h1' h2' h3' h4' h5').trans ((hfr_ci k h0 h1' h2' h3' h4' h5').trans (hfr_cc k h0 h1' h2' h3' h4' h5'))
  have hfresh_p3 : stackFresh h3 (stackBase + 6) 6 := by
    intro i hi
    rw [Nat.add_assoc stackBase 6 i,
        hfr3 (stackBase + (6 + i)) (allocId_add_ne (by omega)) (allocId_add_ne (by omega)) (allocId_add_ne (by omega))
          (allocId_add_ne (by omega)) (allocId_add_ne (by omega)) (allocId_add_ne (by omega))]
    exact hfresh (6 + i) (by omega)
  obtain ⟨h4, hacc_p, hpA4, hfr_p⟩ := allocPolyCtx_spec h3 (stackBase + 6) hfresh_p3
  rw [hacc_p, bind_ok]
  dsimp only
  let mctx : poly1305_Context :=
    { _r := { alloc := stackBase + 6 + 0, offset := 0 },
      _a := { alloc := stackBase + 6 + 1, offset := 0 },
      _s := { alloc := stackBase + 6 + 2, offset := 0 },
      _buffer := { alloc := stackBase + 6 + 3, offset := 0 },
      _leftover := { alloc := stackBase + 6 + 4, offset := 0 },
      _is_initialized := { alloc := stackBase + 6 + 5, offset := 0 } }
  have hfresh_sb12_4 : stackFresh h4 (stackBase + 12) 1 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [Nat.add_zero,
        hfr_p (stackBase + 12) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
          (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)),
        hfr3 (stackBase + 12) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
          (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))]
    exact hfresh 12 (by decide)
  -- Run the full Poly1305 MAC chain (in `open`, MAC runs BEFORE decrypting!)
  obtain ⟨h5, hmac_chain, hpSan5, hfr_mac⟩ :=
    poly1305_aead_mac_chain fuel h4 (stackBase + 12) mctx otk aad ct (Array.replicate 16 0)
      hpA4 hfresh_sb12_4 hotk_sz (by decide) haad_small hct_small hfuel16 hfuel_aad hfuel_ct
  -- Substitute the 9-step MAC chain into the continuation cleanly
  have hlct_open : sliceLen ct = .ok (Int64.ofInt ct.size) := sliceLen_of_lt ct hct_small
  have hmac_cont' : ∀ {β : Type} (k : OdinSlice U8 × SepHeap → Result β),
      (poly1305_init h4 (stackBase + 12) mctx otk >>= fun h =>
       poly1305_update fuel h (stackBase + 12) mctx aad >>= fun h =>
       sliceLen aad >>= fun la =>
       _update_mac_pad16 fuel h (stackBase + 12) mctx la >>= fun h =>
       poly1305_update fuel h (stackBase + 12) mctx ct >>= fun h =>
       Result.ok (Int64.ofInt ct.size) >>= fun lc =>
       _update_mac_pad16 fuel h (stackBase + 12) mctx lc >>= fun h =>
       sliceLen aad >>= fun la2 =>
       sliceStoreU64LE (Array.replicate 16 0) 0 (i64ToU64 la2) >>= fun lBuf0 =>
       Result.ok (Int64.ofInt ct.size) >>= fun lc2 =>
       sliceStoreU64LE lBuf0 8 (i64ToU64 lc2) >>= fun lBuf =>
       poly1305_update fuel h (stackBase + 12) mctx lBuf >>= fun h =>
       poly1305_final fuel h (stackBase + 12) mctx (Array.replicate 16 0) >>= k) =
      k (poly1305MacBytes otk (aeadMacData aad ct), h5) := by
    intro β k
    rw [hlct_open] at hmac_chain
    cases e1 : poly1305_init h4 (stackBase + 12) mctx otk with
    | ub m => rw [e1] at hmac_chain; cases hmac_chain
    | ok v1 =>
      rw [e1, bind_ok] at hmac_chain; rw [bind_ok]
      cases e2 : poly1305_update fuel v1 (stackBase + 12) mctx aad with
      | ub m => rw [e2] at hmac_chain; cases hmac_chain
      | ok v2 =>
        rw [e2, bind_ok] at hmac_chain; rw [bind_ok]
        cases e3 : sliceLen aad with
        | ub m => rw [e3] at hmac_chain; cases hmac_chain
        | ok v3 =>
          rw [e3, bind_ok] at hmac_chain; rw [bind_ok]
          cases e4 : _update_mac_pad16 fuel v2 (stackBase + 12) mctx v3 with
          | ub m => rw [e4] at hmac_chain; cases hmac_chain
          | ok v4 =>
            rw [e4, bind_ok] at hmac_chain; rw [bind_ok]
            cases e5 : poly1305_update fuel v4 (stackBase + 12) mctx ct with
            | ub m => rw [e5] at hmac_chain; cases hmac_chain
            | ok v5 =>
              rw [e5, bind_ok, bind_ok] at hmac_chain; rw [bind_ok, bind_ok]
              cases e7 : _update_mac_pad16 fuel v5 (stackBase + 12) mctx (Int64.ofInt ct.size) with
              | ub m => rw [e7] at hmac_chain; cases hmac_chain
              | ok v7 =>
                rw [e7, bind_ok, bind_ok] at hmac_chain; rw [bind_ok, bind_ok]
                cases e8 : sliceStoreU64LE (Array.replicate 16 0) 0 (i64ToU64 v3) with
                | ub m => rw [e8] at hmac_chain; cases hmac_chain
                | ok v8 =>
                  rw [e8, bind_ok, bind_ok] at hmac_chain; rw [bind_ok, bind_ok]
                  cases e9 : sliceStoreU64LE v8 8 (i64ToU64 (Int64.ofInt ct.size)) with
                  | ub m => rw [e9] at hmac_chain; cases hmac_chain
                  | ok v9 =>
                    rw [e9, bind_ok] at hmac_chain; rw [bind_ok]
                    cases e10 : poly1305_update fuel v7 (stackBase + 12) mctx v9 with
                    | ub m => rw [e10] at hmac_chain; cases hmac_chain
                    | ok v10 =>
                      rw [e10, bind_ok] at hmac_chain; rw [bind_ok]
                      rw [hmac_chain, bind_ok]
  rw [hmac_cont']
  dsimp only
  -- Now preserve `ccCtxState` across `hfr_p` + `hfr_mac`
  have hccSt5 : ccCtxState h5 sctx (stateAdvanceCtr (chachaInitState effKey 0 effIv) 1) 64 true false := by
    rcases hccSt3 with ⟨⟨hd, a0, a1, a2, a3, a4, a5⟩, hsAt, ho, hf, hi', he⟩
    have hfr35 : ∀ k, k ≠ stackBase + 6 + 0 → k ≠ stackBase + 6 + 1 → k ≠ stackBase + 6 + 2 →
        k ≠ stackBase + 6 + 3 → k ≠ stackBase + 6 + 4 → k ≠ stackBase + 6 + 5 → h5 k = h3 k :=
      fun k h0 h1' h2' h3' h4' h5' => (hfr_mac k h0 h1' h2' h3' h4' h5').trans (hfr_p k h0 h1' h2' h3' h4' h5')
    have e0 : h5 (stackBase + 0) = h3 (stackBase + 0) := hfr35 (stackBase + 0) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
    have e1 : h5 (stackBase + 1) = h3 (stackBase + 1) := hfr35 (stackBase + 1) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
    have e2 : h5 (stackBase + 2) = h3 (stackBase + 2) := hfr35 (stackBase + 2) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
    have e3 : h5 (stackBase + 3) = h3 (stackBase + 3) := hfr35 (stackBase + 3) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
    have e4 : h5 (stackBase + 4) = h3 (stackBase + 4) := hfr35 (stackBase + 4) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
    have e5 : h5 (stackBase + 5) = h3 (stackBase + 5) := hfr35 (stackBase + 5) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide)) (allocId_ne_add2 (by decide))
    exact ⟨⟨hd, bytesAlloc_congr e0.symm a0, bytesAlloc_congr e1.symm a1, bytesAlloc_congr e2.symm a2,
      bytesAlloc_congr e3.symm a3, bytesAlloc_congr e4.symm a4, bytesAlloc_congr e5.symm a5⟩,
      ccStateAt_congr e0.symm hsAt,
      by rw [readI64LE_congr e2]; exact ho,
      by rw [readBoolByte_congr e3]; exact hf,
      by rw [readBoolByte_congr e4]; exact hi',
      by rw [readBoolByte_congr e5]; exact he⟩
  -- Constant-time tag comparison
  let expected := poly1305MacBytes otk (aeadMacData aad ct)
  rw [sliceCompareCT_spec tag expected]
  have hres_def : res = if tag == expected then some (chacha20Encrypt effKey 1 effIv ct) else none := by
    cases isXChaCha <;> rfl
  rw [hres_def]
  -- Helper to free Poly + ChaCha after any ChaCha-only transitions `h5 -> hFinal`
  have hcleanup : ∀ (hFin : SepHeap),
      ccCtxAlloc hFin sctx → ccCtxFrame sctx h5 hFin →
      (freePolyCtx hFin (stackBase + 6) >>= fun h' => freeChaChaCtx h' stackBase) = .ok h := by
    intro hFin hccFin hfr5Fin
    have hpFin : p1305CtxAlloc hFin mctx := by
      rcases hpSan5.1 with ⟨hd, a0, a1, a2, a3, a4, a5⟩
      have e0 : hFin (stackBase + 6 + 0) = h5 (stackBase + 6 + 0) := hfr5Fin (stackBase + 6 + 0) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide))
      have e1 : hFin (stackBase + 6 + 1) = h5 (stackBase + 6 + 1) := hfr5Fin (stackBase + 6 + 1) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide))
      have e2 : hFin (stackBase + 6 + 2) = h5 (stackBase + 6 + 2) := hfr5Fin (stackBase + 6 + 2) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide))
      have e3 : hFin (stackBase + 6 + 3) = h5 (stackBase + 6 + 3) := hfr5Fin (stackBase + 6 + 3) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide))
      have e4 : hFin (stackBase + 6 + 4) = h5 (stackBase + 6 + 4) := hfr5Fin (stackBase + 6 + 4) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide))
      have e5 : hFin (stackBase + 6 + 5) = h5 (stackBase + 6 + 5) := hfr5Fin (stackBase + 6 + 5) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide)) (allocId_add2_ne (by decide))
      exact ⟨hd, bytesAlloc_congr e0.symm a0, bytesAlloc_congr e1.symm a1, bytesAlloc_congr e2.symm a2,
        bytesAlloc_congr e3.symm a3, bytesAlloc_congr e4.symm a4, bytesAlloc_congr e5.symm a5⟩
    let hAP : SepHeap := fun k =>
      if k = stackBase + 0 ∨ k = stackBase + 1 ∨ k = stackBase + 2 ∨
         k = stackBase + 3 ∨ k = stackBase + 4 ∨ k = stackBase + 5
      then hFin k else h3 k
    have hfresh_ap : stackFresh hAP (stackBase + 6) 6 := by
      intro i hi; simp only [hAP]
      have hnot : ¬ (stackBase + 6 + i = stackBase + 0 ∨ stackBase + 6 + i = stackBase + 1 ∨
          stackBase + 6 + i = stackBase + 2 ∨ stackBase + 6 + i = stackBase + 3 ∨
          stackBase + 6 + i = stackBase + 4 ∨ stackBase + 6 + i = stackBase + 5) := by
        rintro (h | h | h | h | h | h)
        · exact allocId_add2_ne (by omega : 6 + i ≠ 0) h
        · exact allocId_add2_ne (by omega : 6 + i ≠ 1) h
        · exact allocId_add2_ne (by omega : 6 + i ≠ 2) h
        · exact allocId_add2_ne (by omega : 6 + i ≠ 3) h
        · exact allocId_add2_ne (by omega : 6 + i ≠ 4) h
        · exact allocId_add2_ne (by omega : 6 + i ≠ 5) h
      simp only [hnot, ↓reduceIte]; exact hfresh_p3 i hi
    have hfr_ap_p : ∀ k, k ≠ stackBase + 6 + 0 → k ≠ stackBase + 6 + 1 → k ≠ stackBase + 6 + 2 →
        k ≠ stackBase + 6 + 3 → k ≠ stackBase + 6 + 4 → k ≠ stackBase + 6 + 5 → hFin k = hAP k := by
      intro k hk0 hk1 hk2 hk3 hk4 hk5
      simp only [hAP]; split
      · rfl
      · rename_i hnot
        have h0 : k ≠ stackBase + 0 := fun e => hnot (Or.inl e)
        have h1' : k ≠ stackBase + 1 := fun e => hnot (Or.inr (Or.inl e))
        have h2' : k ≠ stackBase + 2 := fun e => hnot (Or.inr (Or.inr (Or.inl e)))
        have h3' : k ≠ stackBase + 3 := fun e => hnot (Or.inr (Or.inr (Or.inr (Or.inl e))))
        have h4' : k ≠ stackBase + 4 := fun e => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
        have h5' : k ≠ stackBase + 5 := fun e => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))
        rw [hfr5Fin k h0 h1' h2' h3' h4' h5', hfr_mac k hk0 hk1 hk2 hk3 hk4 hk5, hfr_p k hk0 hk1 hk2 hk3 hk4 hk5]
    rw [freePolyCtx_spec hFin hAP (stackBase + 6) hfresh_ap hpFin hfr_ap_p, bind_ok]
    have hccAP : ccCtxAlloc hAP sctx := by
      rcases hccFin with ⟨hd, a0, a1, a2, a3, a4, a5⟩
      exact ⟨hd, bytesAlloc_congr (by simp [hAP, sctx]) a0, bytesAlloc_congr (by simp [hAP, sctx]) a1,
        bytesAlloc_congr (by simp [hAP, sctx]) a2, bytesAlloc_congr (by simp [hAP, sctx]) a3,
        bytesAlloc_congr (by simp [hAP, sctx]) a4, bytesAlloc_congr (by simp [hAP, sctx]) a5⟩
    have hfr_ap_c : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → k ≠ stackBase + 2 →
        k ≠ stackBase + 3 → k ≠ stackBase + 4 → k ≠ stackBase + 5 → hAP k = h k := by
      intro k h0 h1' h2' h3' h4' h5'
      simp only [hAP, h0, h1', h2', h3', h4', h5', or_self, ↓reduceIte]
      exact hfr3 k h0 h1' h2' h3' h4' h5'
    exact freeChaChaCtx_spec hAP h stackBase hfresh_cc hccAP hfr_ap_c
  cases hcmp : (tag == expected) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, show ((0 : I64) != Int64.ofInt (1 : Nat)) = true by decide]
    obtain ⟨h6, hrst, hccSan6, hfr_rst⟩ := chacha20_reset_spec h5 sctx hccSt5.1
    rw [hrst, bind_ok]
    have hc := hcleanup h6 hccSan6.1 hfr_rst
    cases hfp : freePolyCtx h6 (stackBase + 6) with
    | ub m => rw [hfp] at hc; cases hc
    | ok hAP =>
      rw [hfp, bind_ok] at hc
      rw [bind_ok, hc, bind_ok]; rfl
  | true =>
    simp only [↓reduceIte, show ((1 : I64) != Int64.ofInt (1 : Nat)) = false by decide, Bool.false_eq_true]
    obtain ⟨h6, hsk, hccSt6, hfr_sk⟩ := chacha20_seek_spec h5 sctx _ 64 true false (1 : U64) hccSt5 (by decide)
    rw [hsk, bind_ok]
    rw [chachaInitState_seek1 effKey effIv] at hccSt6
    have hct_blocks_bound : (1 : U32).toNat + (ct.size + 63) / 64 ≤ 2 ^ 32 :=
      nat_aead_pt_blocks_bound hct_bound
    obtain ⟨h7, hxor, hccA7, hfr_xor⟩ :=
      chacha20XorBlocksCaptured_spec fuel h6 sctx effKey effIv ct 1 64 hccSt6
        hct_blocks_bound (nat_aead_pt_add64_lt_pow63 hct_bound) (nat_aead_fuel_inner hfuel16) (nat_aead_fuel_outer hfuel16 hfuel_ct)
    rw [hxor, bind_ok]
    obtain ⟨h8, hrst, hccSan8, hfr_rst⟩ := chacha20_reset_spec h7 sctx hccA7
    rw [hrst, bind_ok]
    have hfr58 : ccCtxFrame sctx h5 h8 := fun k hk0 hk1 hk2 hk3 hk4 hk5 =>
      (hfr_rst k hk0 hk1 hk2 hk3 hk4 hk5).trans
        ((hfr_xor k hk0 hk1 hk2 hk3 hk4 hk5).trans (hfr_sk k hk0 hk1 hk2 hk3 hk4 hk5))
    have hc := hcleanup h8 hccSan8.1 hfr58
    cases hfp : freePolyCtx h8 (stackBase + 6) with
    | ub m => rw [hfp] at hc; cases hc
    | ok hAP =>
      rw [hfp, bind_ok] at hc
      rw [bind_ok, hc, bind_ok]; dsimp only; rfl

private theorem xorBytesList_involutive (a b : List U8) (h : a.length ≤ b.length) :
    xorBytesList (xorBytesList a b) b = a := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [xorBytesList]
      have hx : (x ^^^ y) ^^^ y = x := by
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_xor, UInt8.toNat_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [hx, ih ys (by simp at h; omega)]

private theorem chacha20Encrypt_size (key nonce msg : OdinSlice U8) (ctr : U32)
    (hno_wrap : ctr.toNat + (msg.size + 63) / 64 ≤ 2 ^ 32) :
    (chacha20Encrypt key ctr nonce msg).size = msg.size := by
  unfold chacha20Encrypt
  have hks_len : (chacha20KeystreamBlocks key ctr nonce ((msg.size + 63) / 64)).length =
      64 * ((msg.size + 63) / 64) := by
    rw [← chacha20StateBlocks_eq_keystreamBlocks key nonce ctr _ hno_wrap]
    exact chacha20StateBlocks_length _ _
  rw [List.size_toArray, xorBytesList_length, Array.length_toList, List.length_take, hks_len]
  clear hks_len hno_wrap
  omega

private theorem chacha20Encrypt_involutive (key nonce msg : OdinSlice U8) (ctr : U32)
    (hno_wrap : ctr.toNat + (msg.size + 63) / 64 ≤ 2 ^ 32) :
    chacha20Encrypt key ctr nonce (chacha20Encrypt key ctr nonce msg) = msg := by
  unfold chacha20Encrypt
  dsimp only
  have hks_len : (chacha20KeystreamBlocks key ctr nonce ((msg.size + 63) / 64)).length =
      64 * ((msg.size + 63) / 64) := by
    rw [← chacha20StateBlocks_eq_keystreamBlocks key nonce ctr _ hno_wrap]
    exact chacha20StateBlocks_length _ _
  have hsz : (xorBytesList msg.toList ((chacha20KeystreamBlocks key ctr nonce ((msg.size + 63) / 64)).take msg.size)).toArray.size = msg.size := by
    rw [List.size_toArray, xorBytesList_length, Array.length_toList, List.length_take, hks_len]
    omega
  rw [hsz, List.toList_toArray]
  rw [xorBytesList_involutive msg.toList _ (by rw [Array.length_toList, List.length_take, hks_len]; omega)]

private theorem poly1305MacBytes_size (k m : OdinSlice U8) : (poly1305MacBytes k m).size = 16 := rfl

private theorem aeadSealSpec_fst (key iv aad pt : OdinSlice U8) :
    (aeadSealSpec key iv aad pt).1 = chacha20Encrypt key 1 iv pt := rfl

private theorem aeadSealSpec_snd (key iv aad pt : OdinSlice U8) :
    (aeadSealSpec key iv aad pt).2 =
      poly1305MacBytes (poly1305KeyGen key iv) (aeadMacData aad (chacha20Encrypt key 1 iv pt)) := rfl

private theorem xaeadSealSpec_eq (key iv aad pt : OdinSlice U8) :
    xaeadSealSpec key iv aad pt =
      aeadSealSpec (hchacha20Spec key (iv.extract 0 16)) (xchachaNonce12 iv) aad pt := rfl

private theorem xaeadOpenSpec_eq (key iv aad ct tag : OdinSlice U8) :
    xaeadOpenSpec key iv aad ct tag =
      aeadOpenSpec (hchacha20Spec key (iv.extract 0 16)) (xchachaNonce12 iv) aad ct tag := rfl

private theorem ite_beq_self {α : Type} [BEq α] [LawfulBEq α] {β : Type} (x : α) (t f : β) :
    (if (x == x) = true then t else f) = t := by
  rw [beq_self_eq_true, if_pos rfl]

private theorem aeadOpenSpec_self (key iv aad ct : OdinSlice U8) :
    aeadOpenSpec key iv aad ct (poly1305MacBytes (poly1305KeyGen key iv) (aeadMacData aad ct)) =
      some (chacha20Encrypt key 1 iv ct) :=
  ite_beq_self (poly1305MacBytes (poly1305KeyGen key iv) (aeadMacData aad ct))
    (some (chacha20Encrypt key 1 iv ct)) none

private theorem aead_seal_open_roundtrip_core (key iv aad pt : OdinSlice U8)
    (hpt_blocks_bound : (1 : U32).toNat + (pt.size + 63) / 64 ≤ 2 ^ 32) :
    aeadOpenSpec key iv aad (aeadSealSpec key iv aad pt).1 (aeadSealSpec key iv aad pt).2 = some pt ∧
    (aeadSealSpec key iv aad pt).1.size = pt.size ∧ (aeadSealSpec key iv aad pt).2.size = 16 := by
  rw [aeadSealSpec_fst, aeadSealSpec_snd, aeadOpenSpec_self]
  exact ⟨congrArg some (chacha20Encrypt_involutive key iv pt 1 hpt_blocks_bound),
    chacha20Encrypt_size key iv pt 1 hpt_blocks_bound, poly1305MacBytes_size _ _⟩

/-- AEAD roundtrip theorem: sealing plaintext `pt` with `aeadSealCaptured` and then opening
    `(ct, tag)` with `aeadOpenCaptured` recovers `(pt, true, h)` for both standard ChaCha20-Poly1305
    and XChaCha20-Poly1305. -/
theorem aead_roundtrip_spec
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (ctx : Context) (dst tag iv aad pt : OdinSlice U8)
    (key : OdinSlice U8) (impl : chacha20_Implementation) (isXChaCha : Bool)
    (hst : aeadCtxState h ctx key impl isXChaCha)
    (hfresh : stackFresh h stackBase 13)
    (htag : tag.size = 16)
    (hiv : iv.size = if isXChaCha then 24 else 12)
    (hdst : dst.size = pt.size)
    (haad_small : aad.size < 2 ^ 63)
    (hpt_bound : pt.size ≤ 274877906880)
    (hfuel16 : 16 < fuel)
    (hfuel_aad : aad.size / 16 + 1 < fuel)
    (hfuel_pt : pt.size / 16 + 1 < fuel) :
    (do
      let r ← aeadSealCaptured fuel h stackBase ctx dst tag iv aad pt
      aeadOpenCaptured fuel r.2.2 stackBase ctx dst iv aad r.1 r.2.1) = .ok (pt, true, h) := by
  have hseal := aead_seal_captured_spec fuel h stackBase ctx dst tag iv aad pt key impl isXChaCha
    hst hfresh htag hiv hdst haad_small hpt_bound hfuel16 hfuel_aad hfuel_pt
  dsimp only at hseal
  rw [hseal, bind_ok]
  dsimp only
  have hpt_blocks_bound : (1 : U32).toNat + (pt.size + 63) / 64 ≤ 2 ^ 32 :=
    nat_aead_pt_blocks_bound hpt_bound
  cases isXChaCha with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hopen_val, hct_sz, htag_sz⟩ := aead_seal_open_roundtrip_core key iv aad pt hpt_blocks_bound
    have hopen := aead_open_captured_spec fuel h stackBase ctx dst iv aad
      (aeadSealSpec key iv aad pt).1 (aeadSealSpec key iv aad pt).2
      key impl false hst hfresh htag_sz hiv (by rw [hct_sz]; exact hdst) haad_small
      (by rw [hct_sz]; exact hpt_bound) hfuel16 hfuel_aad (by rw [hct_sz]; exact hfuel_pt)
    simp only [Bool.false_eq_true, ↓reduceIte] at hopen
    rw [hopen, hopen_val]; rfl
  | true =>
    simp only [↓reduceIte]
    rw [xaeadSealSpec_eq]
    obtain ⟨hopen_val, hct_sz, htag_sz⟩ :=
      aead_seal_open_roundtrip_core (hchacha20Spec key (iv.extract 0 16)) (xchachaNonce12 iv) aad pt hpt_blocks_bound
    have hopen := aead_open_captured_spec fuel h stackBase ctx dst iv aad
      (aeadSealSpec (hchacha20Spec key (iv.extract 0 16)) (xchachaNonce12 iv) aad pt).1
      (aeadSealSpec (hchacha20Spec key (iv.extract 0 16)) (xchachaNonce12 iv) aad pt).2
      key impl true hst hfresh htag_sz hiv (by rw [hct_sz]; exact hdst) haad_small
      (by rw [hct_sz]; exact hpt_bound) hfuel16 hfuel_aad (by rw [hct_sz]; exact hfuel_pt)
    simp only [↓reduceIte] at hopen
    rw [hopen, xaeadOpenSpec_eq, hopen_val]; rfl

/-- Forged-tag rejection theorem: any 16-byte tag differing from the authentic Poly1305 tag
    is unconditionally rejected by `aeadOpenCaptured`, returning a zeroed buffer and `false`
    while restoring the exact caller heap `h`. -/
theorem aead_forged_tag_rejected_spec
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (ctx : Context) (dst iv aad ct badTag : OdinSlice U8)
    (key : OdinSlice U8) (impl : chacha20_Implementation) (isXChaCha : Bool)
    (hst : aeadCtxState h ctx key impl isXChaCha)
    (hfresh : stackFresh h stackBase 13)
    (htag : badTag.size = 16)
    (hiv : iv.size = if isXChaCha then 24 else 12)
    (hdst : dst.size = ct.size)
    (haad_small : aad.size < 2 ^ 63)
    (hct_bound : ct.size ≤ 274877906880)
    (hfuel16 : 16 < fuel)
    (hfuel_aad : aad.size / 16 + 1 < fuel)
    (hfuel_ct : ct.size / 16 + 1 < fuel)
    (hforged : badTag ≠
      let effKey := if isXChaCha then hchacha20Spec key (iv.extract 0 16) else key
      let effIv := if isXChaCha then xchachaNonce12 iv else iv
      poly1305MacBytes (poly1305KeyGen effKey effIv) (aeadMacData aad ct)) :
    aeadOpenCaptured fuel h stackBase ctx dst iv aad ct badTag =
      .ok (Array.replicate ct.size (0 : U8), false, h) := by
  have hopen := aead_open_captured_spec fuel h stackBase ctx dst iv aad ct badTag key impl isXChaCha
    hst hfresh htag hiv hdst haad_small hct_bound hfuel16 hfuel_aad hfuel_ct
  dsimp only at hopen
  rw [hopen]
  have hnone : (if isXChaCha = true then xaeadOpenSpec key iv aad ct badTag else aeadOpenSpec key iv aad ct badTag) = none := by
    cases isXChaCha with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, aeadOpenSpec]
      have hbf : (badTag == poly1305MacBytes (poly1305KeyGen key iv) (aeadMacData aad ct)) = false :=
        beq_false_of_ne hforged
      simp [hbf]
    | true =>
      simp only [↓reduceIte, xaeadOpenSpec, aeadOpenSpec]
      have hbf : (badTag == poly1305MacBytes (poly1305KeyGen (hchacha20Spec key (iv.extract 0 16)) (xchachaNonce12 iv))
          (aeadMacData aad ct)) = false := beq_false_of_ne hforged
      simp [hbf]
  rw [hnone]; rfl

-- ============================================================================
-- Section 7: Official RFC 8439 & draft-irtf-cfrg-xchacha End-to-End Test Vectors
-- ============================================================================

private def xchachaInitState221 : ChaChaState :=
  ⟨(0x61707865 : U32), (0x3320646e : U32), (0x79622d32 : U32), (0x6b206574 : U32),
   getU32LE rfc8439Key232 0, getU32LE rfc8439Key232 4, getU32LE rfc8439Key232 8, getU32LE rfc8439Key232 12,
   getU32LE rfc8439Key232 16, getU32LE rfc8439Key232 20, getU32LE rfc8439Key232 24, getU32LE rfc8439Key232 28,
   getU32LE xchachaIv221 0, getU32LE xchachaIv221 4, getU32LE xchachaIv221 8, getU32LE xchachaIv221 12⟩

private def xchachaMid5_221 : ChaChaState :=
  ⟨0xd1de186c, 0xb0c7b93c, 0xd078df04, 0x660e0112,
   0x67e36bdb, 0xac30ed15, 0xbd9ed3dd, 0x7851b2cd,
   0xab33732a, 0xba25d2cf, 0x4ed7a584, 0x5bd1985c,
   0xf3168d27, 0x8d87591b, 0x8c80db2f, 0x44367d8c⟩

private theorem hchacha20_221_r5a : chachaRounds 5 xchachaInitState221 = xchachaMid5_221 := by decide

private theorem hchacha20_221_r5b :
    (let w := chachaRounds 5 xchachaMid5_221
     (u32ToLeBytesList w.w0 ++ u32ToLeBytesList w.w1 ++ u32ToLeBytesList w.w2 ++ u32ToLeBytesList w.w3 ++
      u32ToLeBytesList w.w12 ++ u32ToLeBytesList w.w13 ++ u32ToLeBytesList w.w14 ++ u32ToLeBytesList w.w15).toArray) =
      xchachaSubkey221Expected := by decide

private theorem hchacha20_xchacha_221_pure :
    hchacha20Spec rfc8439Key232 xchachaIv221 = xchachaSubkey221Expected := by
  unfold hchacha20Spec
  dsimp only
  change (let w := chachaRounds 10 xchachaInitState221
    (u32ToLeBytesList w.w0 ++ u32ToLeBytesList w.w1 ++ u32ToLeBytesList w.w2 ++ u32ToLeBytesList w.w3 ++
     u32ToLeBytesList w.w12 ++ u32ToLeBytesList w.w13 ++ u32ToLeBytesList w.w14 ++ u32ToLeBytesList w.w15).toArray) = _
  rw [show chachaRounds 10 xchachaInitState221 = chachaRounds 5 (chachaRounds 5 xchachaInitState221) from rfl,
      hchacha20_221_r5a]
  exact hchacha20_221_r5b

/-- draft-irtf-cfrg-xchacha §2.2.1 end-to-end test vector on captured `ref_hchacha20`. -/
theorem hchacha20_xchacha_vector (fuel : Nat) (hfuel : 10 < fuel) :
    ref_hchacha20 fuel (Array.replicate 32 0) rfc8439Key232 xchachaIv221 =
      .ok xchachaSubkey221Expected := by
  rw [ref_hchacha20_spec fuel (Array.replicate 32 0) rfc8439Key232 xchachaIv221
    (by decide) (by decide) (by decide) hfuel, hchacha20_xchacha_221_pure]

private theorem chacha20_block_232_pure :
    stateToBytes64List (chacha20BlockWords (chachaInitState rfc8439Key232 1 rfc8439Nonce232)) =
      rfc8439Block232Expected.toList := by
  decide

/-- RFC 8439 §2.3.2 ChaCha20 block function end-to-end test vector on captured `ref_stream_blocks`. -/
theorem chacha20_rfc8439_block_vector
    (fuel : Nat) (h : SepHeap) (ctx : _chacha20_Context)
    (hst : ccCtxState h ctx (chachaInitState rfc8439Key232 1 rfc8439Nonce232) 64 true false)
    (hfuel : 9 < fuel) :
    ∃ h' : SepHeap,
      ref_stream_blocks fuel h ctx (Array.replicate 64 0) none (1 : I64) =
        .ok (rfc8439Block232Expected, h') ∧
      ccCtxFrame ctx h h' := by
  have hconst : (chachaInitState rfc8439Key232 1 rfc8439Nonce232).w0 = 1634760805 ∧
      (chachaInitState rfc8439Key232 1 rfc8439Nonce232).w1 = 857760878 ∧
      (chachaInitState rfc8439Key232 1 rfc8439Nonce232).w2 = 2036477234 ∧
      (chachaInitState rfc8439Key232 1 rfc8439Nonce232).w3 = 1797285236 := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨dst', h', hsz, hrun, hin, _, _, hfr⟩ :=
    ref_stream_blocks_spec fuel h ctx (Array.replicate 64 0) none 1
      (chachaInitState rfc8439Key232 1 rfc8439Nonce232) 64 true hconst hst
      (by decide) (by decide) (by decide) (by decide)
      (fun _ hb => by cases hb) hfuel (by omega)
  have hdst_eq : dst' = rfc8439Block232Expected := by
    have hex : dst'.extract 0 (64 * 1) = dst' := by
      apply Array.ext
      · simp only [Array.size_extract, hsz, Array.size_replicate]; decide
      · intro i hi1 hi2; simp only [Array.getElem_extract, Nat.zero_add]
    rw [← hex, hin]
    simp only [streamBlocksBytes, chacha20StateBlocks, List.append_nil, chacha20_block_232_pure,
      Array.toArray_toList]
  rw [hdst_eq] at hrun
  exact ⟨h', hrun, hfr⟩

-- Per-block pure helper lemmas for RFC 8439 §2.4.2 (keeps each kernel check < 100ms)
private def rfc8439Blk242_1 : List U8 :=
  [0x22, 0x4f, 0x51, 0xf3, 0x40, 0x1b, 0xd9, 0xe1, 0x2f, 0xde, 0x27, 0x6f, 0xb8, 0x63, 0x1d, 0xed,
   0x8c, 0x13, 0x1f, 0x82, 0x3d, 0x2c, 0x06, 0xe2, 0x7e, 0x4f, 0xca, 0xec, 0x9e, 0xf3, 0xcf, 0x78,
   0x8a, 0x3b, 0x0a, 0xa3, 0x72, 0x60, 0x0a, 0x92, 0xb5, 0x79, 0x74, 0xcd, 0xed, 0x2b, 0x93, 0x34,
   0x79, 0x4c, 0xba, 0x40, 0xc6, 0x3e, 0x34, 0xcd, 0xea, 0x21, 0x2c, 0x4c, 0xf0, 0x7d, 0x41, 0xb7]

private def rfc8439Blk242_2 : List U8 :=
  [0x69, 0xa6, 0x74, 0x9f, 0x3f, 0x63, 0x0f, 0x41, 0x22, 0xca, 0xfe, 0x28, 0xec, 0x4d, 0xc4, 0x7e,
   0x26, 0xd4, 0x34, 0x6d, 0x70, 0xb9, 0x8c, 0x73, 0xf3, 0xe9, 0xc5, 0x3a, 0xc4, 0x0c, 0x59, 0x45,
   0x39, 0x8b, 0x6e, 0xda, 0x1a, 0x83, 0x2c, 0x89, 0xc1, 0x67, 0xea, 0xcd, 0x90, 0x1d, 0x7e, 0x2b,
   0xf3, 0x63, 0x74, 0x03, 0x73, 0x20, 0x1a, 0xa1, 0x88, 0xfb, 0xbc, 0xe8, 0x39, 0x91, 0xc4, 0xed]

private theorem chacha20_242_blk1_pure :
    stateToBytes64List (chacha20BlockWords (chachaInitState rfc8439Key232 1 rfc8439Nonce242)) =
      rfc8439Blk242_1 := by decide

private theorem chacha20_242_blk2_pure :
    stateToBytes64List (chacha20BlockWords (chachaInitState rfc8439Key232 2 rfc8439Nonce242)) =
      rfc8439Blk242_2 := by decide

private theorem chacha20_242_xor_pure :
    (xorBytesList rfc8439Pt114.toList ((rfc8439Blk242_1 ++ rfc8439Blk242_2).take 114)).toArray =
      rfc8439Ct242Expected := by decide

private theorem chacha20_242_encrypt_pure :
    chacha20Encrypt rfc8439Key232 1 rfc8439Nonce242 rfc8439Pt114 = rfc8439Ct242Expected := by
  unfold chacha20Encrypt
  rw [show rfc8439Pt114.size = 114 by decide, show (114 + 63) / 64 = 2 by decide]
  unfold chacha20KeystreamBlocks chacha20KeystreamBlocks
  rw [show (1 : U32) + 1 = (2 : U32) from rfl, chacha20_242_blk1_pure, chacha20_242_blk2_pure]
  simp only [chacha20KeystreamBlocks, List.append_nil]
  exact chacha20_242_xor_pure

/-- RFC 8439 §2.4.2 114-byte ChaCha20 encryption end-to-end test vector on `chacha20XorBlocksCaptured`. -/
theorem chacha20_rfc8439_encrypt_vector
    (fuel : Nat) (h : SepHeap) (ctx : _chacha20_Context)
    (hst : ccCtxState h ctx (chachaInitState rfc8439Key232 1 rfc8439Nonce242) 64 true false)
    (hfuel : 9 < fuel) :
    ∃ h' : SepHeap,
      chacha20XorBlocksCaptured fuel h ctx rfc8439Pt114 = .ok (rfc8439Ct242Expected, h') ∧
      ccCtxFrame ctx h h' := by
  obtain ⟨h', hrun, _, hfr⟩ :=
    chacha20XorBlocksCaptured_spec fuel h ctx rfc8439Key232 rfc8439Nonce242 rfc8439Pt114 1 64
      hst (by decide) (by decide) hfuel (by rw [show rfc8439Pt114.size = 114 by decide]; omega)
  rw [chacha20_242_encrypt_pure] at hrun
  exact ⟨h', hrun, hfr⟩

-- Per-block pure helper lemmas for RFC 8439 §2.8.2 (keeps each kernel check < 100ms)
private def rfc8439Blk282_0 : List U8 :=
  [0x7b, 0xac, 0x2b, 0x25, 0x2d, 0xb4, 0x47, 0xaf, 0x09, 0xb6, 0x7a, 0x55, 0xa4, 0xe9, 0x55, 0x84,
   0x0a, 0xe1, 0xd6, 0x73, 0x10, 0x75, 0xd9, 0xeb, 0x2a, 0x93, 0x75, 0x78, 0x3e, 0xd5, 0x53, 0xff,
   0xa2, 0x7e, 0xcc, 0xde, 0xad, 0xdb, 0x4d, 0xb4, 0xd1, 0x17, 0x9c, 0xe4, 0xc9, 0x0b, 0x43, 0xd8,
   0xbc, 0xb7, 0x94, 0x8c, 0x4b, 0x4b, 0x7d, 0x8b, 0x7d, 0xf6, 0x27, 0x39, 0x32, 0xa4, 0x69, 0x16]

private def rfc8439Blk282_1 : List U8 :=
  [0x9f, 0x7b, 0xe9, 0x5d, 0x01, 0xfd, 0x40, 0xba, 0x15, 0xe2, 0x8f, 0xfb, 0x36, 0x81, 0x0a, 0xae,
   0xc1, 0xc0, 0x88, 0x3f, 0x09, 0x01, 0x6e, 0xde, 0xdd, 0x8a, 0xd0, 0x87, 0x55, 0x82, 0x03, 0xa5,
   0x4e, 0x9e, 0xcb, 0x38, 0xac, 0x8e, 0x5e, 0x2b, 0xb8, 0xda, 0xb2, 0x0f, 0xfa, 0xdb, 0x52, 0xe8,
   0x75, 0x04, 0xb2, 0x6e, 0xbe, 0x69, 0x6d, 0x4f, 0x60, 0xa4, 0x85, 0xcf, 0x11, 0xb8, 0x1b, 0x59]

private def rfc8439Blk282_2 : List U8 :=
  [0xfc, 0xb1, 0xc4, 0x5f, 0x42, 0x19, 0xee, 0xac, 0xec, 0x6a, 0xde, 0xc3, 0x4e, 0x66, 0x69, 0x78,
   0x8e, 0xdb, 0x41, 0xc4, 0x9c, 0xa3, 0x01, 0xe1, 0x27, 0xe0, 0xac, 0xab, 0x3b, 0x44, 0xb9, 0xcf,
   0x5c, 0x86, 0xbb, 0x95, 0xe0, 0x6b, 0x0d, 0xf2, 0x90, 0x1a, 0xb6, 0x45, 0xe4, 0xab, 0xe6, 0x22,
   0x15, 0x38, 0x0c, 0x03, 0xce, 0x35, 0x6c, 0xd7, 0xa6, 0x76, 0x63, 0xfb, 0xdd, 0xef, 0xff, 0x64]

private def rfc8439Otk282 : OdinSlice U8 :=
  #[0x7b, 0xac, 0x2b, 0x25, 0x2d, 0xb4, 0x47, 0xaf, 0x09, 0xb6, 0x7a, 0x55, 0xa4, 0xe9, 0x55, 0x84,
    0x0a, 0xe1, 0xd6, 0x73, 0x10, 0x75, 0xd9, 0xeb, 0x2a, 0x93, 0x75, 0x78, 0x3e, 0xd5, 0x53, 0xff]

private theorem aead282_blk0_pure :
    stateToBytes64List (chacha20BlockWords (chachaInitState rfc8439AeadKey282 0 rfc8439AeadNonce282)) =
      rfc8439Blk282_0 := by decide

private theorem aead282_otk_pure :
    poly1305KeyGen rfc8439AeadKey282 rfc8439AeadNonce282 = rfc8439Otk282 := by
  unfold poly1305KeyGen chacha20Block stateToBytes64
  rw [aead282_blk0_pure]; decide

private theorem aead282_blk1_pure :
    stateToBytes64List (chacha20BlockWords (chachaInitState rfc8439AeadKey282 1 rfc8439AeadNonce282)) =
      rfc8439Blk282_1 := by decide

private theorem aead282_blk2_pure :
    stateToBytes64List (chacha20BlockWords (chachaInitState rfc8439AeadKey282 2 rfc8439AeadNonce282)) =
      rfc8439Blk282_2 := by decide

private theorem aead282_ct_xor_pure :
    (xorBytesList rfc8439Pt114.toList ((rfc8439Blk282_1 ++ rfc8439Blk282_2).take 114)).toArray =
      rfc8439AeadCt282Expected := by decide

private theorem aead282_ct_pure :
    chacha20Encrypt rfc8439AeadKey282 1 rfc8439AeadNonce282 rfc8439Pt114 = rfc8439AeadCt282Expected := by
  unfold chacha20Encrypt
  rw [show rfc8439Pt114.size = 114 by decide, show (114 + 63) / 64 = 2 by decide]
  unfold chacha20KeystreamBlocks chacha20KeystreamBlocks
  rw [show (1 : U32) + 1 = (2 : U32) from rfl, aead282_blk1_pure, aead282_blk2_pure]
  simp only [chacha20KeystreamBlocks, List.append_nil]
  exact aead282_ct_xor_pure

private theorem aead282_dec_xor_pure :
    (xorBytesList rfc8439AeadCt282Expected.toList ((rfc8439Blk282_1 ++ rfc8439Blk282_2).take 114)).toArray =
      rfc8439Pt114 := by decide

private theorem aead282_dec_pure :
    chacha20Encrypt rfc8439AeadKey282 1 rfc8439AeadNonce282 rfc8439AeadCt282Expected = rfc8439Pt114 := by
  unfold chacha20Encrypt
  rw [show rfc8439AeadCt282Expected.size = 114 by decide, show (114 + 63) / 64 = 2 by decide]
  unfold chacha20KeystreamBlocks chacha20KeystreamBlocks
  rw [show (1 : U32) + 1 = (2 : U32) from rfl, aead282_blk1_pure, aead282_blk2_pure]
  simp only [chacha20KeystreamBlocks, List.append_nil]
  exact aead282_dec_xor_pure

private def aead282MacChunk0 : List U8 :=
  [0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7, 0x00, 0x00, 0x00, 0x00,
   0xd3, 0x1a, 0x8d, 0x34, 0x64, 0x8e, 0x60, 0xdb, 0x7b, 0x86, 0xaf, 0xbc, 0x53, 0xef, 0x7e, 0xc2]

private def aead282MacChunk1 : List U8 :=
  [0xa4, 0xad, 0xed, 0x51, 0x29, 0x6e, 0x08, 0xfe, 0xa9, 0xe2, 0xb5, 0xa7, 0x36, 0xee, 0x62, 0xd6,
   0x3d, 0xbe, 0xa4, 0x5e, 0x8c, 0xa9, 0x67, 0x12, 0x82, 0xfa, 0xfb, 0x69, 0xda, 0x92, 0x72, 0x8b]

private def aead282MacChunk2 : List U8 :=
  [0x1a, 0x71, 0xde, 0x0a, 0x9e, 0x06, 0x0b, 0x29, 0x05, 0xd6, 0xa5, 0xb6, 0x7e, 0xcd, 0x3b, 0x36,
   0x92, 0xdd, 0xbd, 0x7f, 0x2d, 0x77, 0x8b, 0x8c, 0x98, 0x03, 0xae, 0xe3, 0x28, 0x09, 0x1b, 0x58]

private def aead282MacChunk3 : List U8 :=
  [0xfa, 0xb3, 0x24, 0xe4, 0xfa, 0xd6, 0x75, 0x94, 0x55, 0x85, 0x80, 0x8b, 0x48, 0x31, 0xd7, 0xbc,
   0x3f, 0xf4, 0xde, 0xf0, 0x8e, 0x4b, 0x7a, 0x9d, 0xe5, 0x76, 0xd2, 0x65, 0x86, 0xce, 0xc6, 0x4b]

private def aead282MacChunk4 : List U8 :=
  [0x61, 0x16, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x0c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x72, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private theorem aead282_mac_data_eq :
    (aeadMacData rfc8439AeadAad282 rfc8439AeadCt282Expected).toList =
      aead282MacChunk0 ++ aead282MacChunk1 ++ aead282MacChunk2 ++ aead282MacChunk3 ++ aead282MacChunk4 := by
  unfold aeadMacData
  simp only [Array.toList_append,
    show rfc8439AeadAad282.size = 12 by decide,
    show rfc8439AeadCt282Expected.size = 114 by decide,
    show (pad16Bytes 12).toList = [0, 0, 0, 0] by decide,
    show (pad16Bytes 114).toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by decide,
    show (natTo8LeBytes 12).toList = [0x0c, 0, 0, 0, 0, 0, 0, 0] by decide,
    show (natTo8LeBytes 114).toList = [0x72, 0, 0, 0, 0, 0, 0, 0] by decide]
  rfl

private theorem aead282_mac_b12 :
    poly1305FullBlocksAcc (keyClampR rfc8439Otk282) 1 2 0 aead282MacChunk0 =
      939144087624745516703869564173606593650 := by decide

private theorem aead282_mac_b34 :
    poly1305FullBlocksAcc (keyClampR rfc8439Otk282) 1 2 939144087624745516703869564173606593650
      aead282MacChunk1 =
      983912884901104441032694200801134551678 := by decide

private theorem aead282_mac_b56 :
    poly1305FullBlocksAcc (keyClampR rfc8439Otk282) 1 2 983912884901104441032694200801134551678
      aead282MacChunk2 =
      1133796824263869623866169356118536532158 := by decide

private theorem aead282_mac_b78 :
    poly1305FullBlocksAcc (keyClampR rfc8439Otk282) 1 2 1133796824263869623866169356118536532158
      aead282MacChunk3 =
      259472655755481375056419551409685541100 := by decide

private theorem aead282_mac_b910 :
    natTo16LeBytes ((poly1305FullBlocksAcc (keyClampR rfc8439Otk282) 1 2
        259472655755481375056419551409685541100 aead282MacChunk4 +
        keyPadS rfc8439Otk282) % 2 ^ 128) = rfc8439AeadTag282Expected := by decide

private theorem aead282_tag_pure :
    poly1305MacBytes rfc8439Otk282 (aeadMacData rfc8439AeadAad282 rfc8439AeadCt282Expected) =
      rfc8439AeadTag282Expected := by
  unfold poly1305MacBytes poly1305MacNat
  rw [aead282_mac_data_eq]
  have hlen : (aead282MacChunk0 ++ aead282MacChunk1 ++ aead282MacChunk2 ++ aead282MacChunk3 ++ aead282MacChunk4).length = 16 * 10 := by
    simp [aead282MacChunk0, aead282MacChunk1, aead282MacChunk2, aead282MacChunk3, aead282MacChunk4]
  rw [poly1305BlocksAcc_of_mul16 _ 0 10 _ hlen]
  have hassoc : aead282MacChunk0 ++ aead282MacChunk1 ++ aead282MacChunk2 ++ aead282MacChunk3 ++ aead282MacChunk4 =
      aead282MacChunk0 ++ (aead282MacChunk1 ++ (aead282MacChunk2 ++ (aead282MacChunk3 ++ aead282MacChunk4))) := by
    simp [List.append_assoc]
  rw [hassoc,
      show (10 : Nat) = 2 + 8 from rfl,
      poly1305FullBlocksAcc_append _ 1 2 8 0 aead282MacChunk0 _ (by decide),
      aead282_mac_b12,
      show (8 : Nat) = 2 + 6 from rfl,
      poly1305FullBlocksAcc_append _ 1 2 6 _ aead282MacChunk1 _ (by decide),
      aead282_mac_b34,
      show (6 : Nat) = 2 + 4 from rfl,
      poly1305FullBlocksAcc_append _ 1 2 4 _ aead282MacChunk2 _ (by decide),
      aead282_mac_b56,
      show (4 : Nat) = 2 + 2 from rfl,
      poly1305FullBlocksAcc_append _ 1 2 2 _ aead282MacChunk3 _ (by decide),
      aead282_mac_b78]
  exact aead282_mac_b910

private theorem aead282_seal_spec_pure :
    aeadSealSpec rfc8439AeadKey282 rfc8439AeadNonce282 rfc8439AeadAad282 rfc8439Pt114 =
      (rfc8439AeadCt282Expected, rfc8439AeadTag282Expected) := by
  unfold aeadSealSpec; dsimp only
  rw [aead282_otk_pure, aead282_ct_pure, aead282_tag_pure]

/-- RFC 8439 §2.8.2 `AEAD_CHACHA20_POLY1305` seal end-to-end test vector on `aeadSealCaptured`. -/
theorem aead_rfc8439_seal_vector
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (ctx : Context) (impl : chacha20_Implementation)
    (hst : aeadCtxState h ctx rfc8439AeadKey282 impl false)
    (hfresh : stackFresh h stackBase 13)
    (hfuel : 16 < fuel) :
    aeadSealCaptured fuel h stackBase ctx (Array.replicate 114 0) (Array.replicate 16 0)
      rfc8439AeadNonce282 rfc8439AeadAad282 rfc8439Pt114 =
      .ok (rfc8439AeadCt282Expected, rfc8439AeadTag282Expected, h) := by
  have h1 := aead_seal_captured_spec fuel h stackBase ctx (Array.replicate 114 0) (Array.replicate 16 0)
    rfc8439AeadNonce282 rfc8439AeadAad282 rfc8439Pt114 rfc8439AeadKey282 impl false
    hst hfresh (by decide) (by decide) (by decide) (by decide) (by decide) hfuel
    (by rw [show rfc8439AeadAad282.size = 12 by decide]; omega)
    (by rw [show rfc8439Pt114.size = 114 by decide]; omega)
  simp only [Bool.false_eq_true, ↓reduceIte, aead282_seal_spec_pure] at h1
  exact h1

/-- RFC 8439 §2.8.2 `AEAD_CHACHA20_POLY1305` open end-to-end test vector on `aeadOpenCaptured`. -/
theorem aead_rfc8439_open_vector
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (ctx : Context) (impl : chacha20_Implementation)
    (hst : aeadCtxState h ctx rfc8439AeadKey282 impl false)
    (hfresh : stackFresh h stackBase 13)
    (hfuel : 16 < fuel) :
    aeadOpenCaptured fuel h stackBase ctx (Array.replicate 114 0)
      rfc8439AeadNonce282 rfc8439AeadAad282 rfc8439AeadCt282Expected rfc8439AeadTag282Expected =
      .ok (rfc8439Pt114, true, h) := by
  have h1 := aead_open_captured_spec fuel h stackBase ctx (Array.replicate 114 0)
    rfc8439AeadNonce282 rfc8439AeadAad282 rfc8439AeadCt282Expected rfc8439AeadTag282Expected
    rfc8439AeadKey282 impl false
    hst hfresh (by decide) (by decide) (by decide) (by decide) (by decide) hfuel
    (by rw [show rfc8439AeadAad282.size = 12 by decide]; omega)
    (by rw [show rfc8439AeadCt282Expected.size = 114 by decide]; omega)
  simp only [Bool.false_eq_true, ↓reduceIte, aeadOpenSpec, aead282_otk_pure, aead282_tag_pure,
    aead282_dec_pure, beq_self_eq_true] at h1
  exact h1

/-- RFC 8439 §2.8.2 forged-tag rejection end-to-end test vector (bit 0 of tag flipped) on `aeadOpenCaptured`. -/
theorem aead_rfc8439_forged_tag_rejected
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (ctx : Context) (impl : chacha20_Implementation)
    (hst : aeadCtxState h ctx rfc8439AeadKey282 impl false)
    (hfresh : stackFresh h stackBase 13)
    (hfuel : 16 < fuel) :
    let badTag : OdinSlice U8 := rfc8439AeadTag282Expected.set! 0 (rfc8439AeadTag282Expected[0]! ^^^ 1)
    aeadOpenCaptured fuel h stackBase ctx (Array.replicate 114 0)
      rfc8439AeadNonce282 rfc8439AeadAad282 rfc8439AeadCt282Expected badTag =
      .ok (Array.replicate 114 (0 : U8), false, h) := by
  intro badTag
  have hne : badTag ≠ poly1305MacBytes (poly1305KeyGen rfc8439AeadKey282 rfc8439AeadNonce282)
      (aeadMacData rfc8439AeadAad282 rfc8439AeadCt282Expected) := by
    rw [aead282_otk_pure, aead282_tag_pure]
    decide
  exact aead_forged_tag_rejected_spec fuel h stackBase ctx (Array.replicate 114 0)
    rfc8439AeadNonce282 rfc8439AeadAad282 rfc8439AeadCt282Expected badTag
    rfc8439AeadKey282 impl false
    hst hfresh (by decide) (by decide) (by decide) (by decide) (by decide)
    hfuel
    (by rw [show rfc8439AeadAad282.size = 12 by decide]; omega)
    (by rw [show rfc8439AeadCt282Expected.size = 114 by decide]; omega)
    hne

end CryptoVerified.ChaCha20Poly1305Proof
