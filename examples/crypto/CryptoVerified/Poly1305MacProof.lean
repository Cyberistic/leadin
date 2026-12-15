import CryptoVerified.Poly1305MacCaptured
import CryptoVerified.Poly1305MacSpec
import CryptoVerified.Poly1305Proof

namespace CryptoVerified.Poly1305MacProof

open LeadinTrusted
open CryptoVerified.Poly1305MacCaptured
open CryptoVerified.Poly1305MacSpec

-- ============================================================================
-- 1. Zero-cost definitional bridges to Stage 17 Poly1305Proof field lemmas
-- ============================================================================

private theorem bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

private theorem pure_eq_ok {α : Type} (x : α) : (pure x : Result α) = .ok x := rfl

private theorem allocId_add_ne {sb a b : Nat} (h : a ≠ b) :
    (sb : AllocId) + a ≠ sb + b := by
  omega

private theorem result_bind_pure {α : Type} (x : Result α) : (x >>= pure) = x := by
  cases x <;> rfl

private theorem fe_zero_eq : field_fe_zero = CryptoVerified.Poly1305Captured.fe_zero := rfl
private theorem fe_from_bytes_eq : field_fe_from_bytes = CryptoVerified.Poly1305Captured.fe_from_bytes := rfl
private theorem fe_add_eq : field_fe_add = CryptoVerified.Poly1305Captured.fe_add := rfl
private theorem fe_carry_mul_eq : field_fe_carry_mul = CryptoVerified.Poly1305Captured.fe_carry_mul := rfl
private theorem fe_to_bytes_eq : field_fe_to_bytes = CryptoVerified.Poly1305Captured.fe_to_bytes := rfl
private theorem fe_from_bytes_fiat_eq : field__fe_from_bytes = CryptoVerified.Poly1305Captured._fe_from_bytes := rfl

private theorem tightOut_to_tightBound {a0 a1 a2 : U64} (h : TightOut4344 a0 a1 a2) :
    TightBound4344 a0 a1 a2 := by
  rcases h with ⟨h0, h1, h2⟩
  exact ⟨by omega, by omega, by omega⟩

private theorem tightOut_to_looseBound {a0 a1 a2 : U64} (h : TightOut4344 a0 a1 a2) :
    LooseBound4344 a0 a1 a2 := by
  rcases h with ⟨h0, h1, h2⟩
  exact ⟨by omega, by omega, by omega⟩

-- ============================================================================
-- 2. SepHeap and little-endian byte/word lemmas
-- ============================================================================

private theorem readArrByte_of_lookup {h : SepHeap} {p : Ptr} {n i : Nat} {blk : Block}
    (hp : p.offset = 0) (hl : h p.alloc = some blk) (hi : i < n) (hn : n ≤ blk.size)
    (hSmall : n < 2 ^ 63) :
    readArrByte h p n (Int64.ofInt i) = .ok (blk[i]'(by omega)) := by
  unfold readArrByte
  have hio : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hc1 : ¬ ((Int64.ofInt (i : Int)).toInt < 0) := by rw [hio]; omega
  have hc2 : ¬ ((Int64.ofInt (i : Int)).toInt ≥ (n : Int)) := by rw [hio]; omega
  simp only [hc1, hc2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have hpo : p.offset.toInt = 0 := by rw [hp]; rfl
  have hadd : ptrAdd p (Int64.ofInt i) = .ok { alloc := p.alloc, offset := Int64.ofInt i } := by
    have := ptrAdd_of_in_range (p := p) (delta := Int64.ofInt i)
      (by unfold i64MinInt; rw [hpo, hio]; omega)
      (by unfold i64MaxInt; rw [hpo, hio]; omega)
    rw [hpo, Int.zero_add, hio] at this
    exact this
  rw [hadd, bind_ok]
  have hr := readByte_of_lookup (h := h) (p := { alloc := p.alloc, offset := Int64.ofInt i })
    hl (by show 0 ≤ (Int64.ofInt (i : Int)).toInt; rw [hio]; omega)
    (by show (Int64.ofInt (i : Int)).toInt.toNat < blk.size; rw [hio]; omega)
  rw [hr]
  congr 1
  exact array_getElem_eq_of_index_eq (by show (Int64.ofInt (i : Int)).toInt.toNat = i; rw [hio]; omega) _ _

private theorem readArrByte_congr {h1 h2 : SepHeap} {p : Ptr} {n : Nat} {idx : I64}
    (heq : h1 p.alloc = h2 p.alloc) :
    readArrByte h1 p n idx = readArrByte h2 p n idx := by
  unfold readArrByte
  split
  · rfl
  · cases hp : ptrAdd p idx with
    | ub m => rfl
    | ok q =>
      simp only [bind_ok]
      have hqa : q.alloc = p.alloc := by
        unfold ptrAdd at hp
        dsimp only at hp
        split at hp
        · cases hp
        · cases hp; rfl
      exact readByte_congr (by rw [hqa]; exact heq)

private theorem readArrU64LE_congr {h1 h2 : SepHeap} {p : Ptr} {n : Nat} {idx : I64}
    (heq : h1 p.alloc = h2 p.alloc) :
    readArrU64LE h1 p n idx = readArrU64LE h2 p n idx := by
  unfold readArrU64LE
  split
  · rfl
  · cases hp : ptrAdd p (Int64.ofInt (idx.toInt * 8)) with
    | ub m => rfl
    | ok q =>
      simp only [bind_ok]
      have hqa : q.alloc = p.alloc := by
        unfold ptrAdd at hp
        dsimp only at hp
        split at hp
        · cases hp
        · cases hp; rfl
      unfold readU64LE
      rw [hqa, heq]

private theorem fe3At_congr {h1 h2 : SepHeap} {p : Ptr} {l0 l1 l2 : U64}
    (heq : h1 p.alloc = h2 p.alloc) (h : fe3At h1 p l0 l1 l2) :
    fe3At h2 p l0 l1 l2 :=
  ⟨by rw [← readArrU64LE_congr heq]; exact h.1,
   by rw [← readArrU64LE_congr heq]; exact h.2.1,
   by rw [← readArrU64LE_congr heq]; exact h.2.2⟩

private theorem readI64LE_congr {h1 h2 : SepHeap} {p : Ptr}
    (heq : h1 p.alloc = h2 p.alloc) :
    readI64LE h1 p = readI64LE h2 p := by
  unfold readI64LE readU64LE
  rw [heq]

private theorem readBoolByte_congr {h1 h2 : SepHeap} {p : Ptr}
    (heq : h1 p.alloc = h2 p.alloc) :
    readBoolByte h1 p = readBoolByte h2 p := by
  unfold readBoolByte
  rw [readByte_congr heq]

private theorem allZeroBytes_congr {h1 h2 : SepHeap} {p : Ptr} {n : Nat}
    (heq : h1 p.alloc = h2 p.alloc) (hz : allZeroBytes h1 p n) :
    allZeroBytes h2 p n := fun i hi => by
  rw [← readArrByte_congr heq]; exact hz i hi

private theorem bytesAlloc_congr {h1 h2 : SepHeap} {p : Ptr} {n : Nat}
    (heq : h1 p.alloc = h2 p.alloc) (ha : bytesAlloc h1 p n) :
    bytesAlloc h2 p n := by
  rcases ha with ⟨ho, blk, hl, hs⟩
  exact ⟨ho, blk, heq ▸ hl, hs⟩

private theorem fe3Alloc_congr {h1 h2 : SepHeap} {p : Ptr}
    (heq : h1 p.alloc = h2 p.alloc) (ha : fe3Alloc h1 p) :
    fe3Alloc h2 p := by
  rcases ha with ⟨ho, blk, hl, hs⟩
  exact ⟨ho, blk, heq ▸ hl, hs⟩

private theorem zeroBytes_spec {h : SepHeap} {p : Ptr} {n : Nat}
    (ha : bytesAlloc h p n) (hSmall : n < 2 ^ 63) :
    ∃ h' : SepHeap,
      zeroBytes h p n = .ok h' ∧
      bytesAlloc h' p n ∧
      allZeroBytes h' p n ∧
      (∀ k : AllocId, k ≠ p.alloc → h' k = h k) := by
  rcases ha with ⟨hp, blk, hl, hs⟩
  have hpo : p.offset.toInt = 0 := by rw [hp]; rfl
  have hnn : ¬ p.offset.toInt < 0 := by omega
  have hle : p.offset.toInt.toNat + n ≤ blk.size := by rw [hpo]; simpa using hs
  let blk' := blk.mapIdx fun i b =>
    if p.offset.toInt.toNat ≤ i ∧ i < p.offset.toInt.toNat + n then (0 : UInt8) else b
  refine ⟨fun k => if k = p.alloc then some blk' else h k, ?_, ?_, ?_, ?_⟩
  · unfold zeroBytes
    simp only [hl, hnn, ↓reduceIte, hle]
    rfl
  · refine ⟨hp, blk', by simp, ?_⟩
    show n ≤ blk'.size
    rw [show blk'.size = blk.size from Array.size_mapIdx]
    exact hs
  · intro i hi
    have hl' : (fun k => if k = p.alloc then some blk' else h k) p.alloc = some blk' := by simp
    have hs' : n ≤ blk'.size := by rw [show blk'.size = blk.size from Array.size_mapIdx]; exact hs
    rw [readArrByte_of_lookup hp hl' hi hs' hSmall]
    congr 1
    simp only [blk', Array.getElem_mapIdx, hpo]
    have hcond : (0 : Int).toNat ≤ i ∧ i < (0 : Int).toNat + n := by omega
    simp only [hcond, and_self, ↓reduceIte]
  · intro k hk
    simp [hk]

private theorem writeBoolByte_spec {h : SepHeap} {p : Ptr} (v : Bool)
    (ha : bytesAlloc h p 1) :
    ∃ h' : SepHeap,
      writeBoolByte h p v = .ok h' ∧
      bytesAlloc h' p 1 ∧
      readBoolByte h' p = .ok v ∧
      (∀ k : AllocId, k ≠ p.alloc → h' k = h k) := by
  rcases ha with ⟨hp, blk, hl, hs⟩
  have hpo : p.offset.toInt = 0 := by rw [hp]; rfl
  have hlt : p.offset.toInt.toNat < blk.size := by rw [hpo]; omega
  let b : U8 := if v then 1 else 0
  let blk' := blk.set p.offset.toInt.toNat b hlt
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  refine ⟨h', ?_, ?_, ?_, ?_⟩
  · unfold writeBoolByte
    exact writeByte_of_lookup hl (by omega) hlt
  · refine ⟨hp, blk', by simp [h'], ?_⟩
    simp [blk', hs]
  · unfold readBoolByte
    have hsz' : blk'.size = blk.size := Array.size_set ..
    have hr := readByte_of_lookup (h := h') (p := p) (blk := blk')
      (by simp [h']) (by omega) (by rw [hsz']; exact hlt)
    rw [hr, bind_ok]
    have hb : blk'[p.offset.toInt.toNat]'(by rw [hsz']; exact hlt) = b := by
      simp only [blk', Array.getElem_set_self]
    rw [hb]
    cases v <;> rfl
  · intro k hk
    simp [h', hk]

private theorem writeI64LE_spec {h : SepHeap} {p : Ptr} (v : I64)
    (ha : bytesAlloc h p 8) :
    ∃ h' : SepHeap,
      writeI64LE h p v = .ok h' ∧
      bytesAlloc h' p 8 ∧
      readI64LE h' p = .ok v ∧
      (∀ k : AllocId, k ≠ p.alloc → h' k = h k) := by
  rcases ha with ⟨hp, blk, hl, hs⟩
  have hpo : p.offset.toInt = 0 := by rw [hp]; rfl
  have hle : p.offset.toInt.toNat + 8 ≤ blk.size := by rw [hpo]; simpa using hs
  let blk' := writeU64Block blk p.offset.toInt.toNat (i64ToU64 v)
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  have hnn : ¬ p.offset.toInt < 0 := by omega
  have hsz' : blk'.size = blk.size := writeU64Block_size _ _ _
  refine ⟨h', ?_, ?_, ?_, ?_⟩
  · unfold writeI64LE writeU64LE
    simp only [hl, hnn, ↓reduceIte, hle]
    rfl
  · refine ⟨hp, blk', by simp [h'], ?_⟩
    rw [hsz']; exact hs
  · unfold readI64LE readU64LE
    have hl' : h' p.alloc = some blk' := by simp [h']
    have hle' : p.offset.toInt.toNat + 8 ≤ blk'.size := by rw [hsz']; exact hle
    simp only [hl', hnn, ↓reduceIte, hle', ↓reduceDIte, bind_ok]
    have hget : ∀ j (hj : j < 8),
        blk'[p.offset.toInt.toNat + j]'(by omega) = unpackU64LEByte (i64ToU64 v) j :=
      fun j hj => writeU64Block_getElem_in_range hj (by omega)
    have h0 : blk'[p.offset.toInt.toNat]'(by omega) = unpackU64LEByte (i64ToU64 v) 0 := by
      have := hget 0 (by omega); simpa using this
    rw [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
        hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
        packU64LE_unpackU64LEByte]
    show Result.ok (u64ToI64 (i64ToU64 v)) = Result.ok v
    rfl
  · intro k hk
    simp [h', hk]

private theorem writeArrU64LE_2_spec {h : SepHeap} {p : Ptr} {idx : Nat} (v : U64)
    (ha : bytesAlloc h p 16) (hidx : idx < 2) :
    ∃ h' : SepHeap,
      writeArrU64LE h p 2 (Int64.ofInt idx) v = .ok h' ∧
      bytesAlloc h' p 16 ∧
      readArrU64LE h' p 2 (Int64.ofInt idx) = .ok v ∧
      (∀ j : Nat, j < 2 → j ≠ idx →
        readArrU64LE h' p 2 (Int64.ofInt j) = readArrU64LE h p 2 (Int64.ofInt j)) ∧
      (∀ k : AllocId, k ≠ p.alloc → h' k = h k) := by
  rcases ha with ⟨hp, blk, hl, hs⟩
  have hpo : p.offset.toInt = 0 := by rw [hp]; rfl
  have hio : (Int64.ofInt (idx : Int)).toInt = (idx : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hc1 : ¬ ((Int64.ofInt (idx : Int)).toInt < 0) := by rw [hio]; omega
  have hc2 : ¬ ((Int64.ofInt (idx : Int)).toInt ≥ ((2 : Nat) : Int)) := by rw [hio]; omega
  let offI : I64 := Int64.ofInt ((idx : Int) * 8)
  have hoffI : offI.toInt = (idx : Int) * 8 :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hadd : ptrAdd p (Int64.ofInt ((Int64.ofInt (idx : Int)).toInt * 8)) =
      .ok { alloc := p.alloc, offset := offI } := by
    rw [hio]
    have := ptrAdd_of_in_range (p := p) (delta := offI)
      (by unfold i64MinInt; rw [hpo, hoffI]; omega)
      (by unfold i64MaxInt; rw [hpo, hoffI]; omega)
    rw [hpo, Int.zero_add, hoffI] at this
    exact this
  let blk' := writeU64Block blk (idx * 8) v
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  have hsz' : blk'.size = blk.size := writeU64Block_size _ _ _
  have hle : idx * 8 + 8 ≤ blk.size := by omega
  have hnn : ¬ offI.toInt < 0 := by omega
  have hoffNat : offI.toInt.toNat = idx * 8 := by omega
  refine ⟨h', ?_, ?_, ?_, ?_, ?_⟩
  · unfold writeArrU64LE
    simp only [hc1, hc2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hadd, bind_ok]
    unfold writeU64LE
    simp only [hl, hnn, ↓reduceIte, hoffNat, hle]
    rfl
  · refine ⟨hp, blk', by simp [h'], ?_⟩
    rw [hsz']; exact hs
  · unfold readArrU64LE
    simp only [hc1, hc2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hadd, bind_ok]
    unfold readU64LE
    have hl' : h' p.alloc = some blk' := by simp [h']
    have hle' : idx * 8 + 8 ≤ blk'.size := by rw [hsz']; exact hle
    simp only [hl', hnn, ↓reduceIte, hoffNat, hle', ↓reduceDIte]
    have hget : ∀ b (hb : b < 8),
        blk'[idx * 8 + b]'(by omega) = unpackU64LEByte v b :=
      fun b hb => writeU64Block_getElem_in_range hb (by omega)
    have h0 : blk'[idx * 8]'(by omega) = unpackU64LEByte v 0 := by
      have := hget 0 (by omega); simpa using this
    rw [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
        hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
        packU64LE_unpackU64LEByte]
  · intro j hj hne
    have hjo : (Int64.ofInt (j : Int)).toInt = (j : Int) :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    have hcj1 : ¬ ((Int64.ofInt (j : Int)).toInt < 0) := by rw [hjo]; omega
    have hcj2 : ¬ ((Int64.ofInt (j : Int)).toInt ≥ ((2 : Nat) : Int)) := by rw [hjo]; omega
    let offJ : I64 := Int64.ofInt ((j : Int) * 8)
    have hoffJ : offJ.toInt = (j : Int) * 8 :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    have haddJ : ptrAdd p (Int64.ofInt ((Int64.ofInt (j : Int)).toInt * 8)) =
        .ok { alloc := p.alloc, offset := offJ } := by
      rw [hjo]
      have := ptrAdd_of_in_range (p := p) (delta := offJ)
        (by unfold i64MinInt; rw [hpo, hoffJ]; omega)
        (by unfold i64MaxInt; rw [hpo, hoffJ]; omega)
      rw [hpo, Int.zero_add, hoffJ] at this
      exact this
    unfold readArrU64LE
    simp only [hcj1, hcj2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [haddJ, bind_ok, bind_ok]
    unfold readU64LE
    have hl' : h' p.alloc = some blk' := by simp [h']
    have hnnJ : ¬ offJ.toInt < 0 := by omega
    have hoffJNat : offJ.toInt.toNat = j * 8 := by omega
    have hleJ : j * 8 + 8 ≤ blk.size := by omega
    have hleJ' : j * 8 + 8 ≤ blk'.size := by rw [hsz']; exact hleJ
    simp only [hl, hl', hnnJ, ↓reduceIte, hoffJNat, hleJ, hleJ', ↓reduceDIte]
    have hout : ∀ b (hb : b < 8),
        blk'[j * 8 + b]'(by omega) = blk[j * 8 + b]'(by omega) := fun b hb =>
      writeU64Block_getElem_outside (by omega) (by omega)
    have h0 : blk'[j * 8]'(by omega) = blk[j * 8]'(by omega) := by
      have := hout 0 (by omega); simpa using this
    rw [h0, hout 1 (by omega), hout 2 (by omega), hout 3 (by omega),
        hout 4 (by omega), hout 5 (by omega), hout 6 (by omega), hout 7 (by omega)]
  · intro k hk
    simp [h', hk]

-- ============================================================================
-- 3. Verified `field_fe_from_u64s` (completes 22/22 of field_poly1305!)
-- ============================================================================

private theorem evalBytes17_expand (bs : Fin 17 → U8) :
    CryptoVerified.Poly1305Spec.evalBytes17 bs =
      (bs ⟨0, by decide⟩).toNat +
      (bs ⟨1, by decide⟩).toNat * 2 ^ 8 +
      (bs ⟨2, by decide⟩).toNat * 2 ^ 16 +
      (bs ⟨3, by decide⟩).toNat * 2 ^ 24 +
      (bs ⟨4, by decide⟩).toNat * 2 ^ 32 +
      (bs ⟨5, by decide⟩).toNat * 2 ^ 40 +
      (bs ⟨6, by decide⟩).toNat * 2 ^ 48 +
      (bs ⟨7, by decide⟩).toNat * 2 ^ 56 +
      (bs ⟨8, by decide⟩).toNat * 2 ^ 64 +
      (bs ⟨9, by decide⟩).toNat * 2 ^ 72 +
      (bs ⟨10, by decide⟩).toNat * 2 ^ 80 +
      (bs ⟨11, by decide⟩).toNat * 2 ^ 88 +
      (bs ⟨12, by decide⟩).toNat * 2 ^ 96 +
      (bs ⟨13, by decide⟩).toNat * 2 ^ 104 +
      (bs ⟨14, by decide⟩).toNat * 2 ^ 112 +
      (bs ⟨15, by decide⟩).toNat * 2 ^ 120 +
      (bs ⟨16, by decide⟩).toNat * 2 ^ 128 := by
  simp [CryptoVerified.Poly1305Spec.evalBytes17, CryptoVerified.Poly1305Spec.evalBytes17Aux]

private theorem u64_le_bytes_sum (n : Nat) (hn : n < 2 ^ 64) :
    n / 256 ^ 0 % 256 +
    n / 256 ^ 1 % 256 * 2 ^ 8 +
    n / 256 ^ 2 % 256 * 2 ^ 16 +
    n / 256 ^ 3 % 256 * 2 ^ 24 +
    n / 256 ^ 4 % 256 * 2 ^ 32 +
    n / 256 ^ 5 % 256 * 2 ^ 40 +
    n / 256 ^ 6 % 256 * 2 ^ 48 +
    n / 256 ^ 7 % 256 * 2 ^ 56 = n := by
  omega

private theorem evalBytes17_of_two_u64s (lo hi : U64) :
    CryptoVerified.Poly1305Spec.evalBytes17
      (fun i : Fin 17 =>
        if i.1 < 8 then unpackU64LEByte lo i.1
        else if i.1 < 16 then unpackU64LEByte hi (i.1 - 8)
        else (0 : U8)) = lo.toNat + hi.toNat * 2 ^ 64 := by
  rw [evalBytes17_expand]
  have hlo : ∀ i < 8, (unpackU64LEByte lo i).toNat = (lo.toNat / 256 ^ i) % 256 :=
    fun i hi' => unpackU64LEByte_toNat lo i hi'
  have hhi : ∀ i < 8, (unpackU64LEByte hi i).toNat = (hi.toNat / 256 ^ i) % 256 :=
    fun i hi' => unpackU64LEByte_toNat hi i hi'
  have h0 := hlo 0 (by omega); have h1 := hlo 1 (by omega)
  have h2 := hlo 2 (by omega); have h3 := hlo 3 (by omega)
  have h4 := hlo 4 (by omega); have h5 := hlo 5 (by omega)
  have h6 := hlo 6 (by omega); have h7 := hlo 7 (by omega)
  have g0 := hhi 0 (by omega); have g1 := hhi 1 (by omega)
  have g2 := hhi 2 (by omega); have g3 := hhi 3 (by omega)
  have g4 := hhi 4 (by omega); have g5 := hhi 5 (by omega)
  have g6 := hhi 6 (by omega); have g7 := hhi 7 (by omega)
  have hlo_sum := u64_le_bytes_sum lo.toNat (UInt64.toNat_lt lo)
  have hhi_sum := u64_le_bytes_sum hi.toNat (UInt64.toNat_lt hi)
  have hz : (0 : U8).toNat = 0 := rfl
  change (unpackU64LEByte lo 0).toNat + (unpackU64LEByte lo 1).toNat * 2 ^ 8 +
    (unpackU64LEByte lo 2).toNat * 2 ^ 16 + (unpackU64LEByte lo 3).toNat * 2 ^ 24 +
    (unpackU64LEByte lo 4).toNat * 2 ^ 32 + (unpackU64LEByte lo 5).toNat * 2 ^ 40 +
    (unpackU64LEByte lo 6).toNat * 2 ^ 48 + (unpackU64LEByte lo 7).toNat * 2 ^ 56 +
    (unpackU64LEByte hi 0).toNat * 2 ^ 64 + (unpackU64LEByte hi 1).toNat * 2 ^ 72 +
    (unpackU64LEByte hi 2).toNat * 2 ^ 80 + (unpackU64LEByte hi 3).toNat * 2 ^ 88 +
    (unpackU64LEByte hi 4).toNat * 2 ^ 96 + (unpackU64LEByte hi 5).toNat * 2 ^ 104 +
    (unpackU64LEByte hi 6).toNat * 2 ^ 112 + (unpackU64LEByte hi 7).toNat * 2 ^ 120 +
    (0 : U8).toNat * 2 ^ 128 = lo.toNat + hi.toNat * 2 ^ 64
  rw [h0, h1, h2, h3, h4, h5, h6, h7, g0, g1, g2, g3, g4, g5, g6, g7, hz]
  have hfactor :
      lo.toNat / 256 ^ 0 % 256 + lo.toNat / 256 ^ 1 % 256 * 2 ^ 8 +
      lo.toNat / 256 ^ 2 % 256 * 2 ^ 16 + lo.toNat / 256 ^ 3 % 256 * 2 ^ 24 +
      lo.toNat / 256 ^ 4 % 256 * 2 ^ 32 + lo.toNat / 256 ^ 5 % 256 * 2 ^ 40 +
      lo.toNat / 256 ^ 6 % 256 * 2 ^ 48 + lo.toNat / 256 ^ 7 % 256 * 2 ^ 56 +
      hi.toNat / 256 ^ 0 % 256 * 2 ^ 64 + hi.toNat / 256 ^ 1 % 256 * 2 ^ 72 +
      hi.toNat / 256 ^ 2 % 256 * 2 ^ 80 + hi.toNat / 256 ^ 3 % 256 * 2 ^ 88 +
      hi.toNat / 256 ^ 4 % 256 * 2 ^ 96 + hi.toNat / 256 ^ 5 % 256 * 2 ^ 104 +
      hi.toNat / 256 ^ 6 % 256 * 2 ^ 112 + hi.toNat / 256 ^ 7 % 256 * 2 ^ 120 +
      0 * 2 ^ 128 =
      (lo.toNat / 256 ^ 0 % 256 + lo.toNat / 256 ^ 1 % 256 * 2 ^ 8 +
       lo.toNat / 256 ^ 2 % 256 * 2 ^ 16 + lo.toNat / 256 ^ 3 % 256 * 2 ^ 24 +
       lo.toNat / 256 ^ 4 % 256 * 2 ^ 32 + lo.toNat / 256 ^ 5 % 256 * 2 ^ 40 +
       lo.toNat / 256 ^ 6 % 256 * 2 ^ 48 + lo.toNat / 256 ^ 7 % 256 * 2 ^ 56) +
      (hi.toNat / 256 ^ 0 % 256 + hi.toNat / 256 ^ 1 % 256 * 2 ^ 8 +
       hi.toNat / 256 ^ 2 % 256 * 2 ^ 16 + hi.toNat / 256 ^ 3 % 256 * 2 ^ 24 +
       hi.toNat / 256 ^ 4 % 256 * 2 ^ 32 + hi.toNat / 256 ^ 5 % 256 * 2 ^ 40 +
       hi.toNat / 256 ^ 6 % 256 * 2 ^ 48 + hi.toNat / 256 ^ 7 % 256 * 2 ^ 56) * 2 ^ 64 := by
    generalize lo.toNat / 256 ^ 0 % 256 = a0; generalize lo.toNat / 256 ^ 1 % 256 = a1
    generalize lo.toNat / 256 ^ 2 % 256 = a2; generalize lo.toNat / 256 ^ 3 % 256 = a3
    generalize lo.toNat / 256 ^ 4 % 256 = a4; generalize lo.toNat / 256 ^ 5 % 256 = a5
    generalize lo.toNat / 256 ^ 6 % 256 = a6; generalize lo.toNat / 256 ^ 7 % 256 = a7
    generalize hi.toNat / 256 ^ 0 % 256 = b0; generalize hi.toNat / 256 ^ 1 % 256 = b1
    generalize hi.toNat / 256 ^ 2 % 256 = b2; generalize hi.toNat / 256 ^ 3 % 256 = b3
    generalize hi.toNat / 256 ^ 4 % 256 = b4; generalize hi.toNat / 256 ^ 5 % 256 = b5
    generalize hi.toNat / 256 ^ 6 % 256 = b6; generalize hi.toNat / 256 ^ 7 % 256 = b7
    omega
  rw [hfactor, hlo_sum, hhi_sum]

theorem field_fe_from_u64s_spec
    (h : SepHeap) (stackBase : AllocId) (out1 : Ptr) (lo hi : U64)
    (hout : fe3Alloc h out1) (hfresh : stackFresh h stackBase 1) :
    ∃ h' : SepHeap,
      field_fe_from_u64s h stackBase out1 lo hi = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k : AllocId, k ≠ out1.alloc → h' k = h k) ∧
      ∃ r0 r1 r2 : U64,
        fe3At h' out1 r0 r1 r2 ∧
        TightOut4344 r0 r1 r2 ∧
        eval4344 r0 r1 r2 = lo.toNat + hi.toNat * 2 ^ 64 := by
  have hsb0 : h stackBase = none := by simpa using hfresh 0 (by omega)
  have hout_ne : out1.alloc ≠ stackBase := by
    rcases hout with ⟨_, blk, hl, _⟩
    intro heq; rw [heq, hsb0] at hl; cases hl
  unfold field_fe_from_u64s
  dsimp only
  have halloc : allocBlock h (stackBase + 0) 32 =
      .ok (fun k => if k = stackBase then some (Array.replicate 32 (0 : U8)) else h k) := by
    unfold allocBlock; simp [hsb0]
  rw [halloc, bind_ok]
  let tmp : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  let blk0 : Block := Array.replicate 32 (0 : U8)
  let h1 : SepHeap := fun k => if k = stackBase then some blk0 else h k
  have hptr0 : ptrAdd tmp (0 : I64) = .ok tmp := by
    unfold ptrAdd; simp [tmp, i64MinInt, i64MaxInt]
  have hw0 : writeU64LE h1 tmp lo =
      .ok (fun k => if k = stackBase then some (writeU64Block blk0 0 lo) else h1 k) := by
    unfold writeU64LE
    simp only [h1, tmp, Nat.add_zero, ↓reduceIte, show ((0 : I64).toInt < 0) = false by decide,
      show (0 : I64).toInt.toNat = 0 by decide, show 0 + 8 ≤ blk0.size by simp [blk0]]
    rfl
  let blk1 : Block := writeU64Block blk0 0 lo
  let h2 : SepHeap := fun k => if k = stackBase then some blk1 else h1 k
  have hptr8 : ptrAdd tmp (8 : I64) = .ok { alloc := stackBase + 0, offset := (8 : I64) } := by
    unfold ptrAdd; simp [tmp, i64MinInt, i64MaxInt]
  have hw8 : writeU64LE h2 { alloc := stackBase + 0, offset := (8 : I64) } hi =
      .ok (fun k => if k = stackBase then some (writeU64Block blk1 8 hi) else h2 k) := by
    unfold writeU64LE
    have hs1 : blk1.size = 32 := by simp [blk1, blk0, writeU64Block_size]
    simp only [h2, Nat.add_zero, ↓reduceIte, show ((8 : I64).toInt < 0) = false by decide,
      show (8 : I64).toInt.toNat = 8 by decide, show 8 + 8 ≤ blk1.size by omega]
    rfl
  let blk2 : Block := writeU64Block blk1 8 hi
  let h3 : SepHeap := fun k => if k = stackBase then some blk2 else h2 k
  simp only [show ((0 : I64) < (0 : I64) || (0 : I64) + (8 : I64) > (32 : I64)) = false by decide,
    show ((8 : I64) < (0 : I64) || (8 : I64) + (8 : I64) > (32 : I64)) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  rw [hptr0, bind_ok, hw0, bind_ok, hptr8, bind_ok, hw8, bind_ok]
  let bs : Fin 17 → U8 := fun i =>
    if i.1 < 8 then unpackU64LEByte lo i.1
    else if i.1 < 16 then unpackU64LEByte hi (i.1 - 8)
    else (0 : U8)
  have hblk2_size : blk2.size = 32 := by
    simp [blk2, blk1, blk0, writeU64Block_size]
  have hbs : CryptoVerified.Poly1305Spec.bytes17At h3 tmp bs := by
    intro i
    have hl3 : h3 tmp.alloc = some blk2 := by
      show h3 (stackBase + 0) = some blk2
      simp only [h3, Nat.add_zero, ↓reduceIte]
    rw [readArrByte_of_lookup (p := tmp) (blk := blk2) rfl hl3 (by omega) (by omega) (by omega)]
    apply congrArg Result.ok
    by_cases h8 : i.1 < 8
    · have hout2 : blk2[i.1]'(by omega) = blk1[i.1]'(by simp [blk1, blk0, writeU64Block_size]; omega) :=
        writeU64Block_getElem_outside (by simp [blk1, blk0, writeU64Block_size]; omega) (by omega)
      have hin1 : blk1[i.1]'(by simp [blk1, blk0, writeU64Block_size]; omega) = unpackU64LEByte lo i.1 := by
        simpa using writeU64Block_getElem_in_range (blk := blk0) (off := 0) (v := lo) h8 (by simp [blk0]; omega)
      rw [hout2, hin1]
      simp [bs, h8]
    · by_cases h16 : i.1 < 16
      · have hin2 : blk2[i.1]'(by omega) = unpackU64LEByte hi (i.1 - 8) := by
          have := writeU64Block_getElem_in_range (blk := blk1) (off := 8) (v := hi) (j := i.1 - 8)
            (by omega) (by simp [blk1, blk0, writeU64Block_size]; omega)
          simpa [show 8 + (i.1 - 8) = i.1 by omega] using this
        rw [hin2]
        simp [bs, h8, h16]
      · have hout2 : blk2[i.1]'(by omega) = blk1[i.1]'(by simp [blk1, blk0, writeU64Block_size]; omega) :=
          writeU64Block_getElem_outside (by simp [blk1, blk0, writeU64Block_size]; omega) (by omega)
        have hout1 : blk1[i.1]'(by simp [blk1, blk0, writeU64Block_size]; omega) = blk0[i.1]'(by simp [blk0]; omega) :=
          writeU64Block_getElem_outside (by simp [blk0]; omega) (by omega)
        rw [hout2, hout1]
        simp [blk0, bs, h8, h16]
  have hout3 : CryptoVerified.Poly1305Spec.fe3Alloc h3 out1 :=
    fe3Alloc_congr (Eq.symm (by show h3 out1.alloc = h out1.alloc; simp only [h3, h2, h1, hout_ne, ↓reduceIte])) hout
  have h16_lt : (bs ⟨16, by decide⟩).toNat < 4 := by
    change (0 : U8).toNat < 4; decide
  obtain ⟨h4, hfiat, hout4, hframe4, r0, r1, r2, hfe4, htight4, heval4⟩ :=
    CryptoVerified.Poly1305Proof.fe_from_bytes_fiat_spec h3 out1 tmp bs hout3 hbs h16_lt
  rw [fe_from_bytes_fiat_eq, hfiat, bind_ok]
  have htmp4 : bytesAlloc h4 tmp 32 :=
    bytesAlloc_congr (by rw [hframe4 _ (by simpa [tmp] using hout_ne.symm)])
      ⟨rfl, blk2, by show h3 tmp.alloc = some blk2; simp only [h3, tmp, Nat.add_zero, ↓reduceIte], by omega⟩
  obtain ⟨h5, hzero5, htmp5, _, hframe5⟩ := zeroBytes_spec htmp4 (by decide)
  rw [hzero5, bind_ok]
  rcases htmp5 with ⟨_, blk5, hl5, _⟩
  have hl5' : h5 stackBase = some blk5 := by simpa [tmp] using hl5
  have hfree : freeBlock h5 (stackBase + 0) =
      .ok (fun k => if k = stackBase then none else h5 k) := by
    unfold freeBlock; simp [hl5']
  rw [hfree, bind_ok]
  let h' : SepHeap := fun k => if k = stackBase then none else h5 k
  have hframe_all : ∀ k : AllocId, k ≠ out1.alloc → h' k = h k := by
    intro k hk
    by_cases hks : k = stackBase
    · subst hks; simp [h', hsb0]
    · simp only [h', hks, ↓reduceIte]
      rw [hframe5 k (by simpa [tmp] using hks), hframe4 k hk]
      simp only [h3, h2, h1, hks, ↓reduceIte]
  have hout_eq : h' out1.alloc = h4 out1.alloc := by
    simp only [h', hout_ne, ↓reduceIte]
    exact hframe5 out1.alloc (by simpa [tmp] using hout_ne)
  refine ⟨h', rfl, fe3Alloc_congr hout_eq.symm hout4, hframe_all, r0, r1, r2,
    fe3At_congr hout_eq.symm hfe4, htight4, ?_⟩
  change CryptoVerified.Poly1305Spec.eval4344 r0 r1 r2 = _
  rw [heval4, evalBytes17_of_two_u64s]

-- ============================================================================
-- 4. Verified `poly1305.reset` and `poly1305.init`
-- ============================================================================

theorem poly1305_reset_spec (h : SepHeap) (ctx : Context) (halloc : ctxAlloc h ctx) :
    ∃ h' : SepHeap,
      reset h ctx = .ok h' ∧
      ctxSanitized h' ctx ∧
      ctxFrame ctx h h' := by
  rcases halloc with ⟨hd, hr, ha, hs, hbuf, hleft, hinit⟩
  rcases hd with ⟨hra, hrs, hrb, hrl, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl, hbi, hli⟩
  unfold reset
  dsimp only
  obtain ⟨h1, hz1, hr1, hzr1, hf1⟩ := zeroBytes_spec hr (by decide)
  rw [hz1, bind_ok]
  have ha1 : fe3Alloc h1 ctx._a := fe3Alloc_congr (hf1 _ hra.symm).symm ha
  obtain ⟨h2, hz2, ha2, hza2, hf2⟩ := zeroBytes_spec ha1 (by decide)
  rw [hz2, bind_ok]
  have hs2 : bytesAlloc h2 ctx._s 16 :=
    bytesAlloc_congr (Eq.symm (by rw [hf2 _ has.symm, hf1 _ hrs.symm])) hs
  obtain ⟨h3, hz3, hs3, hzs3, hf3⟩ := zeroBytes_spec hs2 (by decide)
  rw [hz3, bind_ok]
  have hb3 : bytesAlloc h3 ctx._buffer 16 :=
    bytesAlloc_congr (Eq.symm (by rw [hf3 _ hsb.symm, hf2 _ hab.symm, hf1 _ hrb.symm])) hbuf
  obtain ⟨h4, hz4, hb4, hzb4, hf4⟩ := zeroBytes_spec hb3 (by decide)
  rw [hz4, bind_ok]
  have hi4 : bytesAlloc h4 ctx._is_initialized 1 :=
    bytesAlloc_congr (Eq.symm (by rw [hf4 _ hbi.symm, hf3 _ hsi.symm, hf2 _ hai.symm, hf1 _ hri.symm])) hinit
  obtain ⟨h5, hw5, hi5, hri5, hf5⟩ := writeBoolByte_spec false hi4
  rw [hw5, bind_ok]
  have hr5_eq : h5 ctx._r.alloc = h1 ctx._r.alloc := by
    rw [hf5 _ hri, hf4 _ hrb, hf3 _ hrs, hf2 _ hra]
  have ha5_eq : h5 ctx._a.alloc = h2 ctx._a.alloc := by
    rw [hf5 _ hai, hf4 _ hab, hf3 _ has]
  have hs5_eq : h5 ctx._s.alloc = h3 ctx._s.alloc := by
    rw [hf5 _ hsi, hf4 _ hsb]
  have hb5_eq : h5 ctx._buffer.alloc = h4 ctx._buffer.alloc := by
    rw [hf5 _ hbi]
  have hl5_eq : h5 ctx._leftover.alloc = h ctx._leftover.alloc := by
    rw [hf5 _ hli, hf4 _ hbl.symm, hf3 _ hsl.symm, hf2 _ hal.symm, hf1 _ hrl.symm]
  refine ⟨h5, rfl, ⟨⟨⟨hra, hrs, hrb, hrl, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl, hbi, hli⟩,
    fe3Alloc_congr hr5_eq.symm hr1, fe3Alloc_congr ha5_eq.symm ha2,
    bytesAlloc_congr hs5_eq.symm hs3, bytesAlloc_congr hb5_eq.symm hb4,
    bytesAlloc_congr hl5_eq.symm hleft, hi5⟩,
    allZeroBytes_congr hr5_eq.symm hzr1, allZeroBytes_congr ha5_eq.symm hza2,
    allZeroBytes_congr hs5_eq.symm hzs3, allZeroBytes_congr hb5_eq.symm hzb4, hri5⟩, ?_⟩
  intro k kr ka ks kb kl ki
  rw [hf5 k ki, hf4 k kb, hf3 k ks, hf2 k ka, hf1 k kr]

private theorem leBytesToNat_8 (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 +
      b4.toNat * 4294967296 + b5.toNat * 1099511627776 +
      b6.toNat * 281474976710656 + b7.toNat * 72057594037927936 =
    leBytesToNat [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simp only [leBytesToNat]
  generalize b0.toNat = x0; generalize b1.toNat = x1; generalize b2.toNat = x2
  generalize b3.toNat = x3; generalize b4.toNat = x4; generalize b5.toNat = x5
  generalize b6.toNat = x6; generalize b7.toNat = x7
  omega

private theorem sliceLoadU64LE_extract_eq (s : OdinSlice U8) (off endIdx : Nat)
    (hend : endIdx ≤ s.size) (hoff : off + 8 ≤ endIdx) :
    sliceLoadU64LE (s.extract off endIdx) (0 : I64) =
      .ok (UInt64.ofNat (leBytesToNat (s.extract off (off + 8)).toList)) := by
  unfold sliceLoadU64LE
  have hlen : (s.extract off endIdx).size = endIdx - off := by
    simp only [Array.size_extract]; omega
  have hge : 0 + 8 ≤ (s.extract off endIdx).size := by rw [hlen]; omega
  simp only [show ¬ ((0 : I64).toInt < 0) by decide, ↓reduceIte,
    show (0 : I64).toInt.toNat = 0 by decide, hge, ↓reduceDIte]
  have hsub : (s.extract off (off + 8)).toList =
      [s[off]'(by omega), s[off + 1]'(by omega), s[off + 2]'(by omega), s[off + 3]'(by omega),
       s[off + 4]'(by omega), s[off + 5]'(by omega), s[off + 6]'(by omega), s[off + 7]'(by omega)] := by
    apply List.ext_getElem
    · simp only [Array.length_toList, Array.size_extract, List.length_cons, List.length_nil]; omega
    · intro i hi1 hi2
      simp only [Array.getElem_toList, Array.getElem_extract]
      have hi8 : i < 8 := by simpa using hi2
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | 5 => rfl
      | 6 => rfl
      | 7 => rfl
  rw [hsub]
  simp only [Array.getElem_extract, Nat.add_zero, Nat.zero_add]
  rw [leBytesToNat_8]

private theorem pow2_8_succ (n : Nat) : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]

private theorem leBytesToNat_append (a b : List U8) :
    leBytesToNat (a ++ b) = leBytesToNat a + leBytesToNat b * 2 ^ (8 * a.length) := by
  induction a with
  | nil => simp [leBytesToNat]
  | cons x xs ih =>
    simp only [List.cons_append, leBytesToNat, List.length_cons, ih, pow2_8_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (leBytesToNat b), Nat.mul_assoc]
    omega

private theorem leBytesToNat_lt (bs : List U8) :
    leBytesToNat bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [leBytesToNat]
  | cons x xs ih =>
    simp only [leBytesToNat, List.length_cons, pow2_8_succ]
    have hx := UInt8.toNat_lt x
    omega

theorem poly1305_init_spec
    (h : SepHeap) (stackBase : AllocId) (ctx : Context) (key : OdinSlice U8)
    (halloc : ctxAlloc h ctx) (hfresh : stackFresh h stackBase 1) (hkey : key.size = 32) :
    ∃ h' : SepHeap,
      init h stackBase ctx key = .ok h' ∧
      ctxState h' ctx (keyClampR key) (keyPadS key) 0 [] ∧
      ctxFrame ctx h h' := by
  rcases halloc with ⟨hd, hr, ha, hs, hbuf, hleft, hinit⟩
  rcases hd with ⟨hra, hrs, hrb, hrl, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl, hbi, hli⟩
  unfold init
  dsimp only
  have hlen : sliceLen key = .ok (32 : I64) := by
    unfold sliceLen i64MaxInt; simp [hkey]
  have hsub : ∀ lo : Nat, lo ≤ 32 →
      sliceSub key (Int64.ofInt lo) (32 : I64) = .ok (key.extract lo 32) := by
    intro lo hlo
    unfold sliceSub
    have hlo_i : (Int64.ofInt (lo : Int)).toInt = (lo : Int) :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    have h32_i : (32 : I64).toInt = 32 := rfl
    simp [hlo_i, h32_i, hkey, show ¬ ((lo : Int) < 0) by omega,
      show ¬ ((lo : Int) > 32) by omega]
  have hsub0 : sliceSub key (0 : I64) (32 : I64) = .ok (key.extract 0 32) := hsub 0 (by omega)
  have hsub8 : sliceSub key (8 : I64) (32 : I64) = .ok (key.extract 8 32) := hsub 8 (by omega)
  have hsub16 : sliceSub key (16 : I64) (32 : I64) = .ok (key.extract 16 32) := hsub 16 (by omega)
  have hsub24 : sliceSub key (24 : I64) (32 : I64) = .ok (key.extract 24 32) := hsub 24 (by omega)
  simp only [hlen, bind_ok, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hsub0, hsub8, hsub16, hsub24,
    sliceLoadU64LE_extract_eq key 0 32 (by omega) (by omega),
    sliceLoadU64LE_extract_eq key 8 32 (by omega) (by omega),
    sliceLoadU64LE_extract_eq key 16 32 (by omega) (by omega),
    sliceLoadU64LE_extract_eq key 24 32 (by omega) (by omega)]
  let rLo : U64 := UInt64.ofNat (leBytesToNat (key.extract 0 8).toList) &&& (0x0ffffffc0fffffff : U64)
  let rHi : U64 := UInt64.ofNat (leBytesToNat (key.extract 8 16).toList) &&& (0x0ffffffc0ffffffc : U64)
  obtain ⟨h1, hfu, hr1, hf1, r0, r1, r2, hfe_r1, htight_r1, heval_r1⟩ :=
    field_fe_from_u64s_spec h (stackBase + 0) ctx._r rLo rHi hr
      (fun i hi => by simpa [Nat.add_assoc] using hfresh i hi)
  rw [hfu, bind_ok]
  let s0 : U64 := UInt64.ofNat (leBytesToNat (key.extract 16 24).toList)
  have hs1_alloc : bytesAlloc h1 ctx._s 16 := bytesAlloc_congr (hf1 _ hrs.symm).symm hs
  obtain ⟨h2, hws0, hs2, hrs0_2, _, hf2⟩ := writeArrU64LE_2_spec s0 hs1_alloc (idx := 0) (by decide)
  have hws0' : writeArrU64LE h1 ctx._s 2 (0 : I64)
      (UInt64.ofNat (leBytesToNat (key.extract 16 (16 + 8)).toList)) = .ok h2 := hws0
  rw [hws0', bind_ok]
  let s1 : U64 := UInt64.ofNat (leBytesToNat (key.extract 24 32).toList)
  obtain ⟨h3, hws1, hs3, hrs1_3, hrs_pres, hf3⟩ := writeArrU64LE_2_spec s1 hs2 (idx := 1) (by decide)
  have hws1' : writeArrU64LE h2 ctx._s 2 (1 : I64)
      (UInt64.ofNat (leBytesToNat (key.extract 24 (24 + 8)).toList)) = .ok h3 := hws1
  rw [hws1', bind_ok]
  have hrs0_3 : readArrU64LE h3 ctx._s 2 (0 : I64) = .ok s0 := by
    change readArrU64LE h3 ctx._s 2 (Int64.ofInt ((0 : Nat) : Int)) = .ok s0
    rw [hrs_pres 0 (by decide) (by decide), hrs0_2]
  have ha3 : CryptoVerified.Poly1305Spec.fe3Alloc h3 ctx._a :=
    fe3Alloc_congr (Eq.symm (by rw [hf3 _ has, hf2 _ has, hf1 _ hra.symm])) ha
  obtain ⟨h4, hfz, ha4, hf4, hfe_a4, htight_a4, heval_a4⟩ :=
    CryptoVerified.Poly1305Proof.fe_zero_spec h3 ctx._a ha3
  rw [fe_zero_eq, hfz, bind_ok]
  have hleft4 : bytesAlloc h4 ctx._leftover 8 :=
    bytesAlloc_congr (Eq.symm (by rw [hf4 _ hal.symm, hf3 _ hsl.symm, hf2 _ hsl.symm, hf1 _ hrl.symm])) hleft
  obtain ⟨h5, hwl5, hleft5, hrl5, hf5⟩ := writeI64LE_spec (0 : I64) hleft4
  rw [hwl5, bind_ok]
  have hinit5 : bytesAlloc h5 ctx._is_initialized 1 :=
    bytesAlloc_congr (Eq.symm (by rw [hf5 _ hli.symm, hf4 _ hai.symm, hf3 _ hsi.symm, hf2 _ hsi.symm, hf1 _ hri.symm])) hinit
  obtain ⟨h6, hwi6, hinit6, hri6, hf6⟩ := writeBoolByte_spec true hinit5
  rw [hwi6, bind_ok]
  have hr6_eq : h6 ctx._r.alloc = h1 ctx._r.alloc := by
    rw [hf6 _ hri, hf5 _ hrl, hf4 _ hra, hf3 _ hrs, hf2 _ hrs]
  have ha6_eq : h6 ctx._a.alloc = h4 ctx._a.alloc := by
    rw [hf6 _ hai, hf5 _ hal]
  have hs6_eq : h6 ctx._s.alloc = h3 ctx._s.alloc := by
    rw [hf6 _ hsi, hf5 _ hsl, hf4 _ has.symm]
  have hb6_eq : h6 ctx._buffer.alloc = h ctx._buffer.alloc := by
    rw [hf6 _ hbi, hf5 _ hbl, hf4 _ hab.symm, hf3 _ hsb.symm, hf2 _ hsb.symm, hf1 _ hrb.symm]
  have hl6_eq : h6 ctx._leftover.alloc = h5 ctx._leftover.alloc := by
    rw [hf6 _ hli]
  have hs_val : s0.toNat + s1.toNat * 2 ^ 64 = keyPadS key := by
    have hsplit : (key.extract 16 32).toList = (key.extract 16 24).toList ++ (key.extract 24 32).toList := by
      apply List.ext_getElem
      · simp [hkey]
      · intro i hi1 hi2
        by_cases h8 : i < 8
        · simp [List.getElem_append_left, h8, hkey]
        · have hge8 : (key.extract 16 24).toList.length ≤ i := by simp [hkey]; omega
          rw [List.getElem_append_right hge8]
          have hlen16 : (key.extract 16 24).toList.length = 8 := by simp [hkey]
          simp only [Array.getElem_toList, Array.getElem_extract, hlen16]
          exact array_getElem_eq_of_index_eq (by omega) _ _
    have hlt0 : leBytesToNat (key.extract 16 24).toList < 2 ^ 64 := by
      have := leBytesToNat_lt (key.extract 16 24).toList
      have hlen0 : (key.extract 16 24).toList.length = 8 := by simp [hkey]
      rw [hlen0] at this; exact this
    have hlt1 : leBytesToNat (key.extract 24 32).toList < 2 ^ 64 := by
      have := leBytesToNat_lt (key.extract 24 32).toList
      have hlen1 : (key.extract 24 32).toList.length = 8 := by simp [hkey]
      rw [hlen1] at this; exact this
    unfold keyPadS
    rw [hsplit, leBytesToNat_append]
    have hlen0 : (key.extract 16 24).toList.length = 8 := by simp [hkey]
    rw [hlen0]
    have hs0_nat : s0.toNat = leBytesToNat (key.extract 16 24).toList := by
      simp only [s0, UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt0
    have hs1_nat : s1.toNat = leBytesToNat (key.extract 24 32).toList := by
      simp only [s1, UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt1
    rw [hs0_nat, hs1_nat]
  refine ⟨h6, rfl, ⟨⟨⟨hra, hrs, hrb, hrl, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl, hbi, hli⟩,
    fe3Alloc_congr hr6_eq.symm hr1, fe3Alloc_congr ha6_eq.symm ha4,
    bytesAlloc_congr hs6_eq.symm hs3, bytesAlloc_congr hb6_eq.symm hbuf,
    bytesAlloc_congr hl6_eq.symm hleft5, hinit6⟩,
    hri6,
    ⟨r0, r1, r2, fe3At_congr hr6_eq.symm hfe_r1, htight_r1, by rw [heval_r1]; rfl⟩,
    ⟨0, 0, 0, fe3At_congr ha6_eq.symm hfe_a4, htight_a4, rfl⟩,
    ⟨s0, s1, by rw [readArrU64LE_congr hs6_eq]; exact hrs0_3,
      by rw [readArrU64LE_congr hs6_eq]; exact hrs1_3, hs_val⟩,
    by decide, by rw [readI64LE_congr hl6_eq, hrl5]; rfl,
    fun i hi => by cases hi⟩, ?_⟩
  intro k kr ka ks kb kl ki
  rw [hf6 k ki, hf5 k kl, hf4 k ka, hf3 k ks, hf2 k ks, hf1 k kr]

-- ============================================================================
-- 5. Verified `poly1305._blocks`
-- ============================================================================

private theorem evalSlice16_eq_leBytesToNat (s : OdinSlice U8) (hsz : s.size = 16) :
    CryptoVerified.Poly1305Spec.evalSlice16 s = leBytesToNat s.toList := by
  have hl : s.toList =
      [s[0]'(by omega), s[1]'(by omega), s[2]'(by omega), s[3]'(by omega),
       s[4]'(by omega), s[5]'(by omega), s[6]'(by omega), s[7]'(by omega),
       s[8]'(by omega), s[9]'(by omega), s[10]'(by omega), s[11]'(by omega),
       s[12]'(by omega), s[13]'(by omega), s[14]'(by omega), s[15]'(by omega)] := by
    apply List.ext_getElem
    · simp [hsz]
    · intro i hi1 hi2
      simp only [Array.getElem_toList]
      have hi16 : i < 16 := by simpa using hi2
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
      | n + 16 => omega
  rw [hl]
  simp only [CryptoVerified.Poly1305Spec.evalSlice16, CryptoVerified.Poly1305Spec.evalSlice16Aux,
    hsz, ↓reduceDIte, show (0 : Nat) < 16 by decide, show (1 : Nat) < 16 by decide,
    show (2 : Nat) < 16 by decide, show (3 : Nat) < 16 by decide,
    show (4 : Nat) < 16 by decide, show (5 : Nat) < 16 by decide,
    show (6 : Nat) < 16 by decide, show (7 : Nat) < 16 by decide,
    show (8 : Nat) < 16 by decide, show (9 : Nat) < 16 by decide,
    show (10 : Nat) < 16 by decide, show (11 : Nat) < 16 by decide,
    show (12 : Nat) < 16 by decide, show (13 : Nat) < 16 by decide,
    show (14 : Nat) < 16 by decide, show (15 : Nat) < 16 by decide, leBytesToNat]
  generalize (s[0]'(by omega)).toNat = b0; generalize (s[1]'(by omega)).toNat = b1
  generalize (s[2]'(by omega)).toNat = b2; generalize (s[3]'(by omega)).toNat = b3
  generalize (s[4]'(by omega)).toNat = b4; generalize (s[5]'(by omega)).toNat = b5
  generalize (s[6]'(by omega)).toNat = b6; generalize (s[7]'(by omega)).toNat = b7
  generalize (s[8]'(by omega)).toNat = b8; generalize (s[9]'(by omega)).toNat = b9
  generalize (s[10]'(by omega)).toNat = b10; generalize (s[11]'(by omega)).toNat = b11
  generalize (s[12]'(by omega)).toNat = b12; generalize (s[13]'(by omega)).toNat = b13
  generalize (s[14]'(by omega)).toNat = b14; generalize (s[15]'(by omega)).toNat = b15
  omega

private theorem poly1305FullBlocksAcc_mod (r hb k a : Nat) (bs : List U8) :
    poly1305FullBlocksAcc r hb k (a % p1305) bs = poly1305FullBlocksAcc r hb k a bs := by
  cases k with
  | zero => simp [poly1305FullBlocksAcc]
  | succ k' =>
    unfold poly1305FullBlocksAcc
    split
    · exact Nat.mod_mod a p1305
    · dsimp only
      congr 1
      rw [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]

private theorem poly1305FullBlocksAcc_congr_acc {r hb k a1 a2 : Nat} {bs : List U8}
    (hmod : a1 % p1305 = a2 % p1305) :
    poly1305FullBlocksAcc r hb k a1 bs = poly1305FullBlocksAcc r hb k a2 bs := by
  rw [← poly1305FullBlocksAcc_mod r hb k a1 bs, hmod, poly1305FullBlocksAcc_mod]

private theorem poly1305FullBlocksAcc_ge {r hb k1 k2 a : Nat} {bs : List U8}
    (hk1 : bs.length / 16 ≤ k1) (hk2 : bs.length / 16 ≤ k2) :
    poly1305FullBlocksAcc r hb k1 a bs = poly1305FullBlocksAcc r hb k2 a bs := by
  induction k1 generalizing k2 a bs with
  | zero =>
    have hlt : bs.length < 16 := by omega
    cases k2 with
    | zero => rfl
    | succ k2' => simp [poly1305FullBlocksAcc, hlt]
  | succ k1' ih =>
    cases k2 with
    | zero =>
      have hlt : bs.length < 16 := by omega
      simp [poly1305FullBlocksAcc, hlt]
    | succ k2' =>
      unfold poly1305FullBlocksAcc
      by_cases hlt : bs.length < 16
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have hdl : (bs.drop 16).length = bs.length - 16 := by simp
        exact ih (by omega) (by omega)

private theorem poly1305FullBlocksAcc_append (r hb k1 k2 a : Nat) (f1 f2 : List U8)
    (hf1 : f1.length = 16 * k1) :
    poly1305FullBlocksAcc r hb (k1 + k2) a (f1 ++ f2) =
      poly1305FullBlocksAcc r hb k2 (poly1305FullBlocksAcc r hb k1 a f1) f2 := by
  induction k1 generalizing a f1 with
  | zero =>
    have hnil : f1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [Nat.zero_add, List.nil_append, poly1305FullBlocksAcc, poly1305FullBlocksAcc_mod]
  | succ k1' ih =>
    rw [Nat.succ_add]
    have hlen1 : ¬ (f1.length < 16) := by omega
    have hlen12 : ¬ ((f1 ++ f2).length < 16) := by simp; omega
    have htake : (f1 ++ f2).take 16 = f1.take 16 := by
      rw [List.take_append_of_le_length (by omega)]
    have hdrop : (f1 ++ f2).drop 16 = f1.drop 16 ++ f2 := by
      rw [List.drop_append_of_le_length (by omega)]
    have hlhs : poly1305FullBlocksAcc r hb (k1' + k2 + 1) a (f1 ++ f2) =
        poly1305FullBlocksAcc r hb (k1' + k2)
          (((a + (leBytesToNat (f1.take 16) + hb * 2 ^ 128)) * r) % p1305) (f1.drop 16 ++ f2) := by
      rw [poly1305FullBlocksAcc]; simp only [hlen12, ↓reduceIte, htake, hdrop]
    have hrhs : poly1305FullBlocksAcc r hb (k1' + 1) a f1 =
        poly1305FullBlocksAcc r hb k1'
          (((a + (leBytesToNat (f1.take 16) + hb * 2 ^ 128)) * r) % p1305) (f1.drop 16) := by
      rw [poly1305FullBlocksAcc]; simp only [hlen1, ↓reduceIte]
    rw [hlhs, hrhs]
    exact ih _ (f1.drop 16) (by simp; omega)

private theorem sliceSub_extract_ok (s : OdinSlice U8) (lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ s.size) (hsmall : s.size < 2 ^ 63) :
    sliceSub s (Int64.ofInt lo) (Int64.ofInt hi) = .ok (s.extract lo hi) := by
  unfold sliceSub
  have hloI : (Int64.ofInt (lo : Int)).toInt = (lo : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hhiI : (Int64.ofInt (hi : Int)).toInt = (hi : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  simp only [hloI, hhiI, show ¬ ((lo : Int) < 0) by omega, show ¬ ((lo : Int) > (hi : Int)) by omega,
    show ¬ ((hi : Int).toNat > s.size) by omega, ↓reduceIte]
  congr 1

private theorem sliceLen_ok (s : OdinSlice U8) (hsmall : s.size < 2 ^ 63) :
    sliceLen s = .ok (Int64.ofInt s.size) := by
  unfold sliceLen i64MaxInt
  have hle : ¬ ((s.size : Int) > 9223372036854775807) := by omega
  simp [hle]

private theorem poly1305_blocks_loop_core
    (k fuel : Nat) (h : SepHeap) (ctx : Context) (n : Ptr)
    (a0 a1 a2 r0 r1 r2 : U64) (rNat acc : Nat) (data : OdinSlice U8) (final_byte : U8)
    (hk : k = data.size / 16) (hfuel : k < fuel) (hsmall : data.size < 2 ^ 63)
    (hfb : final_byte.toNat ≤ 1)
    (hra : ctx._r.alloc ≠ ctx._a.alloc)
    (hn_ne_r : n.alloc ≠ ctx._r.alloc) (hn_ne_a : n.alloc ≠ ctx._a.alloc)
    (hrA : fe3Alloc h ctx._r) (haA : fe3Alloc h ctx._a) (hnA : fe3Alloc h n)
    (hrAt : fe3At h ctx._r r0 r1 r2) (hrT : TightOut4344 r0 r1 r2) (hrE : eval4344 r0 r1 r2 = rNat)
    (haAt : fe3At h ctx._a a0 a1 a2) (haT : TightOut4344 a0 a1 a2) (haE : eval4344 a0 a1 a2 % p1305 = acc % p1305) :
    ∃ data' data_len' h',
      @whileLoop ((OdinSlice U8) × I64 × U8 × SepHeap) SepHeap fuel
        (fun (__cst_124 : ((OdinSlice U8) × I64 × U8 × SepHeap)) => do
          let (_, __cst_124_data_len, _, _) := __cst_124
          pure (decide (__cst_124_data_len >= (16 : I64))))
        (fun (__bst_125 : ((OdinSlice U8) × I64 × U8 × SepHeap)) => do
          let (__bst_125_data, __bst_125_data_len, __bst_125_final_byte, __bst_125_h) := __bst_125
          let mut data : (OdinSlice U8) := __bst_125_data
          let mut data_len : I64 := __bst_125_data_len
          let mut final_byte : U8 := __bst_125_final_byte
          let mut h : SepHeap := __bst_125_h
          let __hupd_126 : SepHeap := (← field_fe_from_bytes h (n) ((← sliceSub (data) ((0 : I64)) ((16 : I64)))) (final_byte))
          h := __hupd_126
          let __hupd_127 : SepHeap := (← field_fe_add h ((← field_fe_relax_cast h ((ctx)._a))) ((ctx)._a) (n))
          h := __hupd_127
          let __hupd_128 : SepHeap := (← field_fe_carry_mul h ((ctx)._a) ((← field_fe_relax_cast h ((ctx)._a))) ((← field_fe_relax_cast h ((ctx)._r))))
          h := __hupd_128
          let __asgn_129 : (OdinSlice U8) := (← sliceSub (data) ((16 : I64)) ((← sliceLen (data))))
          data := __asgn_129
          let __asgn_130 : I64 := (data_len - (16 : I64))
          data_len := __asgn_130
          return LoopStep.cont (data, data_len, final_byte, h))
        (data, Int64.ofInt data.size, final_byte, h) =
        .ok (.done (data', data_len', final_byte, h')) ∧
      fe3Alloc h' ctx._r ∧ fe3Alloc h' ctx._a ∧ fe3Alloc h' n ∧
      fe3At h' ctx._r r0 r1 r2 ∧
      (∃ a0' a1' a2', fe3At h' ctx._a a0' a1' a2' ∧ TightOut4344 a0' a1' a2' ∧
        eval4344 a0' a1' a2' % p1305 = poly1305FullBlocksAcc rNat final_byte.toNat k acc data.toList % p1305) ∧
      (∀ id : AllocId, id ≠ ctx._a.alloc → id ≠ n.alloc → h' id = h id) := by
  induction k generalizing fuel h a0 a1 a2 acc data with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hlt16 : data.size < 16 := by omega
      have hcond : decide ((Int64.ofInt (data.size : Int)) >= (16 : I64)) = false := by
        have hio : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
          int64_toInt_ofInt_of_range (by omega) (by omega)
        simp only [decide_eq_false_iff_not]
        intro hle
        have hle' : (16 : I64).toInt ≤ (Int64.ofInt (data.size : Int)).toInt :=
          Int64.le_iff_toInt_le.mp hle
        rw [hio] at hle'
        change (16 : Int) ≤ (data.size : Int) at hle'
        omega
      unfold whileLoop
      simp only [pure_eq_ok, bind_ok, hcond, Bool.not_false, ↓reduceIte]
      exact ⟨data, Int64.ofInt data.size, h, rfl, hrA, haA, hnA, hrAt,
        ⟨a0, a1, a2, haAt, haT, by simp [poly1305FullBlocksAcc, haE]⟩, fun _ _ _ => rfl⟩
  | succ k' ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hge16 : 16 ≤ data.size := by omega
      have hcond : decide ((Int64.ofInt (data.size : Int)) >= (16 : I64)) = true := by
        have hio : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
          int64_toInt_ofInt_of_range (by omega) (by omega)
        simp only [decide_eq_true_eq]
        apply Int64.le_iff_toInt_le.mpr
        rw [hio]
        change (16 : Int) ≤ (data.size : Int)
        omega
      have hsub16 : sliceSub data (0 : I64) (16 : I64) = .ok (data.extract 0 16) :=
        sliceSub_extract_ok data 0 16 (by omega) hge16 hsmall
      have hblk_sz : (data.extract 0 16).size = 16 := by simp; omega
      obtain ⟨h1, hstep, haA1, hrA1, hnA1, hrAt1, hfr1, a0', a1', a2', haAt1, haT1, haE1⟩ :=
        CryptoVerified.Poly1305Proof.poly1305_block_step_spec h ctx._a ctx._r n
          a0 a1 a2 r0 r1 r2 (data.extract 0 16) final_byte
          hn_ne_a.symm hra.symm hn_ne_r
          haA hrA hnA haAt hrAt haT hrT hblk_sz hfb
      have hlen_ok := sliceLen_ok data hsmall
      have hsub_rest : sliceSub data (16 : I64) (Int64.ofInt data.size) = .ok (data.extract 16 data.size) :=
        sliceSub_extract_ok data 16 data.size hge16 (Nat.le_refl _) hsmall
      have hdiff_eq : Int64.ofInt (data.size : Int) - (16 : I64) =
          Int64.ofInt ((data.extract 16 data.size).size : Int) := by
        apply Int64.toInt_inj.mp
        have hdsz : (data.extract 16 data.size).size = data.size - 16 := by simp
        rw [hdsz]
        have h1i : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
          int64_toInt_ofInt_of_range (by omega) (by omega)
        have h2i : (Int64.ofInt ((data.size - 16 : Nat) : Int)).toInt = ((data.size - 16 : Nat) : Int) :=
          int64_toInt_ofInt_of_range (by omega) (by omega)
        rw [h2i, Int64.toInt_sub, h1i]
        change Int.bmod ((data.size : Int) - 16) (2 ^ 64) = ((data.size - 16 : Nat) : Int)
        unfold Int.bmod
        simp; omega
      let acc1 : Nat := ((acc + (leBytesToNat (data.toList.take 16) + final_byte.toNat * 2 ^ 128)) * rNat) % p1305
      have htake_eq : (data.extract 0 16).toList = data.toList.take 16 := by
        apply List.ext_getElem
        · simp [hge16]
        · intro i hi1 hi2; simp
      have hdrop_eq : (data.extract 16 data.size).toList = data.toList.drop 16 := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2; simp
      have haE1_acc : eval4344 a0' a1' a2' % p1305 = acc1 % p1305 := by
        have hv1 : eval4344 a0' a1' a2' % p1305 =
            ((eval4344 a0 a1 a2 + (leBytesToNat (data.toList.take 16) + final_byte.toNat * 2 ^ 128)) * rNat) % p1305 := by
          change CryptoVerified.Poly1305Spec.eval4344 a0' a1' a2' % CryptoVerified.Poly1305Spec.p1305 = _
          rw [haE1, evalSlice16_eq_leBytesToNat _ hblk_sz, htake_eq]
          change ((eval4344 a0 a1 a2 + _) * eval4344 r0 r1 r2) % p1305 = _
          rw [hrE]
        rw [hv1]
        show _ = (((acc + _) * rNat) % p1305) % p1305
        rw [Nat.mod_mod, Nat.mul_mod, Nat.add_mod (eval4344 a0 a1 a2), haE, ← Nat.add_mod, ← Nat.mul_mod]
      have hdsz' : (data.extract 16 data.size).size = data.size - 16 := by simp
      obtain ⟨data', data_len', h', hloop', hrA', haA', hnA', hrAt', haOut', hfr'⟩ :=
        ih fuel' h1 a0' a1' a2' acc1 (data.extract 16 data.size) (by rw [hdsz']; omega) (by omega)
          (by rw [hdsz']; omega) hrA1 haA1 hnA1 hrAt1 haAt1 haT1 haE1_acc
      refine ⟨data', data_len', h', ?_, hrA', haA', hnA', hrAt', ?_, ?_⟩
      · unfold whileLoop
        simp only [pure_eq_ok, bind_ok, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub16]
        have hrc : ∀ hh pp, field_fe_relax_cast hh pp = .ok pp := fun _ _ => rfl
        have hstep' : (do
            let __hupd_126 ← field_fe_from_bytes h n (data.extract 0 16) final_byte
            let __hupd_127 ← field_fe_add __hupd_126 ctx._a ctx._a n
            field_fe_carry_mul __hupd_127 ctx._a ctx._a ctx._r) = .ok h1 := by
          have hrc17 : ∀ hh pp, CryptoVerified.Poly1305Captured.fe_relax_cast hh pp = .ok pp := fun _ _ => rfl
          simpa only [fe_from_bytes_eq, fe_add_eq, fe_carry_mul_eq,
            CryptoVerified.Poly1305Spec.poly1305BlockStep, hrc17, bind_ok] using hstep
        have hstep_bind : (do
            let __do_lift ← field_fe_from_bytes h n (data.extract 0 16) final_byte
            let __do_lift_1 ← field_fe_relax_cast __do_lift ctx._a
            let __do_lift ← field_fe_add __do_lift __do_lift_1 ctx._a n
            let __do_lift_2 ← field_fe_relax_cast __do_lift ctx._a
            let __do_lift_3 ← field_fe_relax_cast __do_lift ctx._r
            let __do_lift ← field_fe_carry_mul __do_lift ctx._a __do_lift_2 __do_lift_3
            let __do_lift_4 ← sliceLen data
            let __do_lift_5 ← sliceSub data (16 : I64) __do_lift_4
            Result.ok (LoopStep.cont (__do_lift_5, Int64.ofInt (data.size : Int) - (16 : I64), final_byte, __do_lift))) =
            (.ok (LoopStep.cont (data.extract 16 data.size, Int64.ofInt (data.extract 16 data.size).size, final_byte, h1)) :
              Result (LoopStep ((OdinSlice U8) × I64 × U8 × SepHeap) SepHeap)) := by
          simp only [hrc, bind_ok]
          have hbind_assoc : ∀ {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ),
              ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := fun x f g => by cases x <;> rfl
          have hgoal : ((do
            let __hupd_126 ← field_fe_from_bytes h n (data.extract 0 16) final_byte
            let __hupd_127 ← field_fe_add __hupd_126 ctx._a ctx._a n
            field_fe_carry_mul __hupd_127 ctx._a ctx._a ctx._r) >>= fun __hupd_128 =>
            do
            let __asgn_129 ← sliceSub data (16 : I64) (← sliceLen data)
            let __asgn_130 : I64 := Int64.ofInt (data.size : Int) - (16 : I64)
            Result.ok (LoopStep.cont (__asgn_129, __asgn_130, final_byte, __hupd_128))) =
            (.ok (LoopStep.cont (data.extract 16 data.size, Int64.ofInt (data.extract 16 data.size).size, final_byte, h1)) :
              Result (LoopStep ((OdinSlice U8) × I64 × U8 × SepHeap) SepHeap)) := by
            rw [hstep', bind_ok, hlen_ok, bind_ok, hsub_rest, bind_ok, hdiff_eq]
          simpa only [hbind_assoc] using hgoal
        rw [hstep_bind, bind_ok]
        exact hloop'
      · have hacc_eq : poly1305FullBlocksAcc rNat final_byte.toNat (k' + 1) acc data.toList =
            poly1305FullBlocksAcc rNat final_byte.toNat k' acc1 (data.extract 16 data.size).toList := by
          have hnl : ¬ (data.toList.length < 16) := by simp; omega
          rw [poly1305FullBlocksAcc]
          simp only [hnl, ↓reduceIte, hdrop_eq]
          rfl
        rw [hacc_eq]
        exact haOut'
      · intro id ha_ne hn_ne
        rw [hfr' id ha_ne hn_ne, hfr1 id ha_ne hn_ne]

private theorem poly1305_blocks_core_spec
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (ctx : Context)
    (msg : OdinSlice U8) (isFinal : Bool)
    (a0 a1 a2 r0 r1 r2 : U64) (rNat acc : Nat)
    (hra : ctx._r.alloc ≠ ctx._a.alloc)
    (hrA : fe3Alloc h ctx._r) (haA : fe3Alloc h ctx._a)
    (hrAt : fe3At h ctx._r r0 r1 r2) (hrT : TightOut4344 r0 r1 r2) (hrE : eval4344 r0 r1 r2 = rNat)
    (haAt : fe3At h ctx._a a0 a1 a2) (haT : TightOut4344 a0 a1 a2) (haE : eval4344 a0 a1 a2 % p1305 = acc % p1305)
    (hfresh : stackFresh h stackBase 1)
    (hsmall : msg.size < 2 ^ 63)
    (hfuel : msg.size / 16 < fuel) :
    ∃ h' : SepHeap,
      _blocks fuel h stackBase ctx msg isFinal = .ok h' ∧
      fe3Alloc h' ctx._a ∧
      (∃ a0' a1' a2', fe3At h' ctx._a a0' a1' a2' ∧ TightOut4344 a0' a1' a2' ∧
        eval4344 a0' a1' a2' % p1305 =
          poly1305FullBlocksAcc rNat (if isFinal then 0 else 1) (msg.size / 16) acc msg.toList % p1305) ∧
      (∀ id : AllocId, id ≠ ctx._a.alloc → h' id = h id) := by
  have hsb0 : h stackBase = none := by simpa using hfresh 0 (by omega)
  have hne_of_fe3 : ∀ {p : Ptr}, fe3Alloc h p → stackBase ≠ p.alloc := by
    intro p ⟨_, blk, hl, _⟩ heq; rw [heq] at hsb0; rw [hsb0] at hl; cases hl
  have hn_ne_r := hne_of_fe3 hrA
  have hn_ne_a := hne_of_fe3 haA
  unfold _blocks
  dsimp only
  have halloc : allocBlock h (stackBase + 0) 24 =
      .ok (fun k => if k = stackBase then some (Array.replicate 24 (0 : U8)) else h k) := by
    unfold allocBlock; simp [hsb0]
  rw [halloc, bind_ok]
  let n : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  let h1 : SepHeap := fun k => if k = stackBase then some (Array.replicate 24 (0 : U8)) else h k
  have h1_other : ∀ id, id ≠ stackBase → h1 id = h id := fun id hid => by simp [h1, hid]
  have hnAlloc1 : fe3Alloc h1 n := ⟨rfl, Array.replicate 24 (0 : U8), by simp [h1, n], by decide⟩
  have hlen_ok := sliceLen_ok msg hsmall
  rw [hlen_ok, bind_ok]
  have hfb_nat : (boolToU8 (!isFinal)).toNat = if isFinal then 0 else 1 := by
    cases isFinal <;> decide
  obtain ⟨data', data_len', h2, hloop, _, haA2, hnA2, _, haOut2, hfr2⟩ :=
    poly1305_blocks_loop_core (msg.size / 16) fuel h1 ctx n a0 a1 a2 r0 r1 r2 rNat acc msg (boolToU8 (!isFinal))
      rfl hfuel hsmall (by rw [hfb_nat]; split <;> omega) hra
      (by simpa [n] using hn_ne_r) (by simpa [n] using hn_ne_a)
      (fe3Alloc_congr (h1_other _ hn_ne_r.symm).symm hrA)
      (fe3Alloc_congr (h1_other _ hn_ne_a.symm).symm haA) hnAlloc1
      (fe3At_congr (h1_other _ hn_ne_r.symm).symm hrAt) hrT hrE
      (fe3At_congr (h1_other _ hn_ne_a.symm).symm haAt) haT haE
  rw [hloop, bind_ok]
  dsimp only
  rcases hnA2 with ⟨_, blkN, hlN, _⟩
  have hlN' : h2 stackBase = some blkN := by simpa [n] using hlN
  have hfree : freeBlock h2 (stackBase + 0) =
      .ok (fun k => if k = stackBase then none else h2 k) := by
    unfold freeBlock; simp [hlN']
  rw [hfree, bind_ok]
  let h' : SepHeap := fun k => if k = stackBase then none else h2 k
  have h'_other : ∀ id, id ≠ stackBase → h' id = h2 id := fun id hid => by simp [h', hid]
  rw [hfb_nat] at haOut2
  refine ⟨h', rfl, fe3Alloc_congr (h'_other _ hn_ne_a.symm).symm haA2, ?_, ?_⟩
  · rcases haOut2 with ⟨a0', a1', a2', h1', h2', h3'⟩
    exact ⟨a0', a1', a2', fe3At_congr (h'_other _ hn_ne_a.symm).symm h1', h2', h3'⟩
  · intro id ka
    by_cases hkn : id = stackBase
    · subst hkn; simp [h', hsb0]
    · rw [h'_other id hkn, hfr2 id ka (by simpa [n] using hkn), h1_other id hkn]

theorem poly1305_blocks_spec
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (ctx : Context)
    (msg : OdinSlice U8) (isFinal : Bool) (r s acc : Nat) (buf : List U8)
    (hstate : ctxState h ctx r s acc buf)
    (hfresh : stackFresh h stackBase 1)
    (hsmall : msg.size < 2 ^ 63)
    (hfuel : msg.size / 16 < fuel) :
    ∃ h' : SepHeap,
      _blocks fuel h stackBase ctx msg isFinal = .ok h' ∧
      ctxState h' ctx r s
        (poly1305FullBlocksAcc r (if isFinal then 0 else 1) (msg.size / 16) acc msg.toList) buf ∧
      ctxFrame ctx h h' := by
  rcases hstate with ⟨⟨hd, hrA, haA, hsA, hbA, hlA, hiA⟩, hinit,
    ⟨r0, r1, r2, hrAt, hrT, hrE⟩, ⟨a0, a1, a2, haAt, haT, haE⟩,
    ⟨s0, s1, hs0, hs1, hsE⟩, hbl, hrl, hbuf⟩
  rcases hd with ⟨hra, hrs, hrb, hrl_d, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl_d, hbi, hli⟩
  obtain ⟨h', hblks, haA', haOut', hfr⟩ :=
    poly1305_blocks_core_spec fuel h stackBase ctx msg isFinal a0 a1 a2 r0 r1 r2 r acc
      hra hrA haA hrAt hrT hrE haAt haT haE hfresh hsmall hfuel
  refine ⟨h', hblks, ⟨⟨⟨hra, hrs, hrb, hrl_d, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl_d, hbi, hli⟩,
    fe3Alloc_congr (hfr _ hra).symm hrA, haA',
    bytesAlloc_congr (hfr _ has.symm).symm hsA,
    bytesAlloc_congr (hfr _ hab.symm).symm hbA,
    bytesAlloc_congr (hfr _ hal.symm).symm hlA,
    bytesAlloc_congr (hfr _ hai.symm).symm hiA⟩,
    by rw [readBoolByte_congr (hfr _ hai.symm)]; exact hinit,
    ⟨r0, r1, r2, fe3At_congr (hfr _ hra).symm hrAt, hrT, hrE⟩,
    haOut',
    ⟨s0, s1, by rw [readArrU64LE_congr (hfr _ has.symm)]; exact hs0,
             by rw [readArrU64LE_congr (hfr _ has.symm)]; exact hs1, hsE⟩,
    hbl, by rw [readI64LE_congr (hfr _ hal.symm)]; exact hrl,
    fun i hi => by rw [readArrByte_congr (hfr _ hab.symm)]; exact hbuf i hi⟩,
    fun id _ ka _ _ _ _ => hfr id ka⟩

-- ============================================================================
-- 6. Verified `poly1305.update` & streaming chunking invariance
-- ============================================================================

private theorem writeBytesSlice_16_spec {h : SepHeap} {p : Ptr} {lo : Nat} {src : OdinSlice U8}
    (ha : bytesAlloc h p 16) (hlo : lo ≤ 16) :
    ∃ h' : SepHeap,
      writeBytesSlice h p 16 (Int64.ofInt lo) (16 : I64) src = .ok h' ∧
      bytesAlloc h' p 16 ∧
      (∀ i : Nat, i < lo → readArrByte h' p 16 (Int64.ofInt i) = readArrByte h p 16 (Int64.ofInt i)) ∧
      (∀ i : Nat, (hi1 : lo ≤ i) → (hi2 : i < lo + min (16 - lo) src.size) →
        readArrByte h' p 16 (Int64.ofInt i) = .ok (src[i - lo]'(by omega))) ∧
      (∀ k : AllocId, k ≠ p.alloc → h' k = h k) := by
  rcases ha with ⟨hp, blk, hl, hs⟩
  have hpo : p.offset.toInt = 0 := by rw [hp]; rfl
  have hloI : (Int64.ofInt (lo : Int)).toInt = (lo : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have h16I : (16 : I64).toInt = 16 := rfl
  let n := min (16 - lo) src.size
  let blk' := blk.mapIdx fun i b =>
    if hlt : lo ≤ i ∧ i < lo + n then src[i - lo]'(by dsimp only [n] at hlt; omega) else b
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  have hsz' : blk'.size = blk.size := Array.size_mapIdx
  refine ⟨h', ?_, ⟨hp, blk', by simp [h'], by rw [hsz']; exact hs⟩, ?_, ?_, fun k hk => by simp [h', hk]⟩
  · unfold writeBytesSlice
    simp only [hloI, h16I, hpo, hl, Int.toNat_natCast, show Int.toNat 0 = 0 by decide,
      show Int.toNat 16 = 16 by decide, Nat.zero_add,
      show ¬ ((lo : Int) < 0) by omega, show ¬ ((lo : Int) > 16) by omega,
      show ¬ ((16 : Nat) > 16) by omega, show ¬ ((0 : Int) < 0) by omega,
      hs, ↓reduceIte, ↓reduceDIte]
    rfl
  · intro i hi
    have hl' : h' p.alloc = some blk' := by simp [h']
    rw [readArrByte_of_lookup hp hl' (by omega) (by rw [hsz']; exact hs) (by decide),
        readArrByte_of_lookup hp hl (by omega) hs (by decide)]
    apply congrArg Result.ok
    simp only [blk', Array.getElem_mapIdx]
    have hnot : ¬ (lo ≤ i ∧ i < lo + n) := by omega
    simp only [hnot, ↓reduceDIte]
  · intro i hi1 hi2
    have hl' : h' p.alloc = some blk' := by simp [h']
    rw [readArrByte_of_lookup hp hl' (by omega) (by rw [hsz']; exact hs) (by decide)]
    apply congrArg Result.ok
    simp only [blk', Array.getElem_mapIdx]
    have hin : lo ≤ i ∧ i < lo + n := by dsimp only [n]; omega
    simp only [hin, and_self, ↓reduceDIte]

private theorem readBytesSlice_16_spec {h : SepHeap} {p : Ptr}
    (ha : bytesAlloc h p 16) :
    ∃ (s : OdinSlice U8) (hsz : s.size = 16),
      readBytesSlice h p 16 (0 : I64) (16 : I64) = .ok s ∧
      (∀ i : Nat, (hi : i < 16) → readArrByte h p 16 (Int64.ofInt i) = .ok (s[i]'(by omega))) := by
  rcases ha with ⟨hp, blk, hl, hs⟩
  have hpo : p.offset.toInt = 0 := by rw [hp]; rfl
  have hex_sz : (blk.extract 0 16).size = 16 := by simp; omega
  refine ⟨blk.extract 0 16, hex_sz, ?_, ?_⟩
  · unfold readBytesSlice
    simp only [hpo, hl, show (0 : I64).toInt = 0 by decide, show (16 : I64).toInt = 16 by decide,
      show Int.toNat 0 = 0 by decide, show Int.toNat 16 = 16 by decide,
      show ¬ ((0 : Int) < 0) by decide, show ¬ ((0 : Int) > 16) by decide,
      show ¬ ((16 : Nat) > 16) by decide, Nat.zero_add, hs, ↓reduceIte]
  · intro i hi
    rw [readArrByte_of_lookup hp hl hi hs (by decide)]
    apply congrArg Result.ok
    simp [Array.getElem_extract]

private theorem nat_and_mask64_not15 (n : Nat) (hsmall : n < 2 ^ 63) :
    n &&& (2 ^ 64 - 16) = 16 * (n / 16) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hmul : 16 * (n / 16) = (n / 16) * 2 ^ 4 := by omega
  by_cases h4 : i < 4
  · have hm : Nat.testBit (2 ^ 64 - 16) i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hr : Nat.testBit (16 * (n / 16)) i = false := by
      rw [hmul, Nat.testBit_mul_two_pow]
      have : ¬ (4 ≤ i) := by omega
      simp [this]
    rw [hm, hr, Bool.and_false]
  · by_cases h64 : i < 64
    · have hm : Nat.testBit (2 ^ 64 - 16) i = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : (2 ^ 64 - 16) / 2 ^ i = 2 ^ (64 - i) - 1 := by
          have hpow : 2 ^ 64 = 2 ^ (64 - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have h16le : 16 ≤ 2 ^ i := by
            have : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
          have hge1 : 1 ≤ 2 ^ (64 - i) := Nat.pow_pos (by omega)
          have hmul_sub : 2 ^ i * (2 ^ (64 - i) - 1) + (2 ^ i - 16) = 2 ^ 64 - 16 := by
            rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm (2 ^ i) (2 ^ (64 - i)), ← hpow]
            have hle_pow : 2 ^ i ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          rw [← hmul_sub, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [h1]
        have hge1 : 1 ≤ 2 ^ (64 - i) := Nat.pow_pos (by omega)
        have hexp : 2 ^ (64 - i) = 2 * 2 ^ (64 - i - 1) := by
          have hp : 2 ^ ((64 - i - 1) + 1) = 2 * 2 ^ (64 - i - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rwa [Nat.sub_add_cancel (by omega)] at hp
        have hm_pos : 1 ≤ 2 ^ (64 - i - 1) := Nat.pow_pos (by omega)
        rw [hexp, Nat.and_comm, Nat.and_one_is_mod]
        simp [show (2 * 2 ^ (64 - i - 1) - 1) % 2 = 1 by omega]
      have hr : Nat.testBit (16 * (n / 16)) i = Nat.testBit n i := by
        rw [hmul, Nat.testBit_mul_two_pow, decide_eq_true (by omega : 4 ≤ i), Bool.true_and]
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, show 16 * 2 ^ (i - 4) = 2 ^ i by
            rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]]
      rw [hm, hr, Bool.and_true]
    · have hlt_n : n < 2 ^ i := Nat.lt_of_lt_of_le hsmall (Nat.pow_le_pow_right (by omega) (by omega))
      have hlt_r : 16 * (n / 16) < 2 ^ i := Nat.lt_of_le_of_lt (by omega) hlt_n
      rw [Nat.testBit_lt_two_pow hlt_n, Nat.testBit_lt_two_pow hlt_r, Bool.false_and]

private theorem i64_and_not15 (n : Nat) (hsmall : n < 2 ^ 63) :
    ((Int64.ofInt (n : Int)) &&& (~~~((16 : I64) - (1 : I64)))) =
      Int64.ofInt ((16 * (n / 16) : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  have h1 : (Int64.ofInt (n : Int)).toInt = (n : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have h2 : (Int64.ofInt ((16 * (n / 16) : Nat) : Int)).toInt = ((16 * (n / 16) : Nat) : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  rw [h2]
  have hbv : ((Int64.ofInt (n : Int)) &&& (~~~((16 : I64) - (1 : I64)))).toBitVec.toNat = 16 * (n / 16) := by
    have hm : (~~~((16 : I64) - (1 : I64))).toBitVec.toNat = 2 ^ 64 - 16 := by decide
    have hn_bv : (Int64.ofInt (n : Int)).toBitVec.toNat = n := by
      have : (Int64.ofInt (n : Int)).toInt = (n : Int) := h1
      unfold Int64.toInt BitVec.toInt at this
      have hlt := (Int64.ofInt (n : Int)).toBitVec.isLt
      split at this <;> omega
    change ((Int64.ofInt (n : Int)).toBitVec &&& (~~~((16 : I64) - (1 : I64))).toBitVec).toNat = _
    rw [BitVec.toNat_and, hm, hn_bv, nat_and_mask64_not15 n hsmall]
  unfold Int64.toInt BitVec.toInt
  rw [hbv]
  have hlt : 2 * (16 * (n / 16)) < 2 ^ 64 := by omega
  simp [hlt]

private theorem ctxState_set_buffer_leftover {h : SepHeap} {ctx : Context} {r s acc : Nat}
    {buf buf' : List U8} (hstate : ctxState h ctx r s acc buf)
    (hbl' : buf'.length < 16)
    (hbuf' : ∀ i : Nat, (hi : i < buf'.length) → readArrByte h ctx._buffer 16 (Int64.ofInt i) = .ok buf'[i])
    (hrl' : readI64LE h ctx._leftover = .ok (Int64.ofInt buf'.length)) :
    ctxState h ctx r s acc buf' := by
  rcases hstate with ⟨hall, hinit, hr, ha, hs, _, _, _⟩
  exact ⟨hall, hinit, hr, ha, hs, hbl', hrl', hbuf'⟩

private theorem ctxState_update_buf_only {h h' : SepHeap} {ctx : Context} {r s acc : Nat}
    {buf buf' : List U8} (hstate : ctxState h ctx r s acc buf)
    (hbA' : bytesAlloc h' ctx._buffer 16) (hlA' : bytesAlloc h' ctx._leftover 8)
    (hfr : ∀ k, k ≠ ctx._buffer.alloc → k ≠ ctx._leftover.alloc → h' k = h k)
    (hbl' : buf'.length < 16)
    (hbuf' : ∀ i : Nat, (hi : i < buf'.length) → readArrByte h' ctx._buffer 16 (Int64.ofInt i) = .ok buf'[i])
    (hrl' : readI64LE h' ctx._leftover = .ok (Int64.ofInt buf'.length)) :
    ctxState h' ctx r s acc buf' := by
  rcases hstate with ⟨⟨hd, hrA, haA, hsA, _, _, hiA⟩, hinit, hr, ha, hs, _, _, _⟩
  rcases hd with ⟨hra, hrs, hrb, hrl_d, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl_d, hbi, hli⟩
  refine ⟨⟨⟨hra, hrs, hrb, hrl_d, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl_d, hbi, hli⟩,
    fe3Alloc_congr (hfr _ hrb hrl_d).symm hrA,
    fe3Alloc_congr (hfr _ hab hal).symm haA,
    bytesAlloc_congr (hfr _ hsb hsl).symm hsA,
    hbA', hlA',
    bytesAlloc_congr (hfr _ hbi.symm hli.symm).symm hiA⟩,
    by rw [readBoolByte_congr (hfr _ hbi.symm hli.symm)]; exact hinit,
    ?_, ?_, ?_, hbl', hrl', hbuf'⟩
  · rcases hr with ⟨r0, r1, r2, h1, h2, h3⟩
    exact ⟨r0, r1, r2, fe3At_congr (hfr _ hrb hrl_d).symm h1, h2, h3⟩
  · rcases ha with ⟨a0, a1, a2, h1, h2, h3⟩
    exact ⟨a0, a1, a2, fe3At_congr (hfr _ hab hal).symm h1, h2, h3⟩
  · rcases hs with ⟨s0, s1, h1, h2, h3⟩
    exact ⟨s0, s1, by rw [readArrU64LE_congr (hfr _ hsb hsl)]; exact h1,
                   by rw [readArrU64LE_congr (hfr _ hsb hsl)]; exact h2, h3⟩

private theorem ctxState_acc_congr {h : SepHeap} {ctx : Context} {r s a1 a2 : Nat} {buf : List U8}
    (hstate : ctxState h ctx r s a1 buf) (hmod : a1 % p1305 = a2 % p1305) :
    ctxState h ctx r s a2 buf := by
  rcases hstate with ⟨hall, hinit, hr, ⟨a0, a1', a2', haAt, haT, haE⟩, hs, hbl, hrl, hbuf⟩
  exact ⟨hall, hinit, hr, ⟨a0, a1', a2', haAt, haT, haE.trans hmod⟩, hs, hbl, hrl, hbuf⟩

private theorem ctxFrame_trans {ctx : Context} {h1 h2 h3 : SepHeap}
    (f1 : ctxFrame ctx h1 h2) (f2 : ctxFrame ctx h2 h3) : ctxFrame ctx h1 h3 :=
  fun k kr ka ks kb kl ki => (f2 k kr ka ks kb kl ki).trans (f1 k kr ka ks kb kl ki)

private theorem poly1305_update_tail
    (h1 : SepHeap) (ctx : Context) (rem : OdinSlice U8) (r s acc : Nat)
    (hst1 : ctxState h1 ctx r s acc []) (hrem_lt : rem.size < 16) :
    ∃ h' : SepHeap,
      (if (Int64.ofInt rem.size > (0 : I64)) then do
          let h2 ← writeBytesSlice h1 ctx._buffer 16 (← readI64LE h1 ctx._leftover) (16 : I64) rem
          let h3 ← writeI64LE h2 ctx._leftover ((← readI64LE h2 ctx._leftover) + Int64.ofInt rem.size)
          pure h3
        else pure h1) = .ok h' ∧
      ctxState h' ctx r s acc rem.toList ∧
      ctxFrame ctx h1 h' := by
  have hrI : (Int64.ofInt (rem.size : Int)).toInt = (rem.size : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  by_cases hrem0 : 0 < rem.size
  · have hc2 : Int64.ofInt (rem.size : Int) > (0 : I64) := by
      apply Int64.lt_iff_toInt_lt.mpr; rw [hrI]; change (0 : Int) < _; omega
    simp only [hc2, ↓reduceIte]
    have hrl1 : readI64LE h1 ctx._leftover = .ok (0 : I64) := by simpa using hst1.2.2.2.2.2.2.1
    rw [hrl1, bind_ok]
    obtain ⟨h2, hw2, hbA2, _, hbuf2, hfr2⟩ :=
      writeBytesSlice_16_spec (lo := 0) (src := rem) hst1.1.2.2.2.2.1 (by omega)
    have hw2' : writeBytesSlice h1 ctx._buffer 16 (0 : I64) (16 : I64) rem = .ok h2 := hw2
    rw [hw2', bind_ok]
    have hrl2 : readI64LE h2 ctx._leftover = .ok (0 : I64) := by
      rw [readI64LE_congr (hfr2 _ hst1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1.symm), hrl1]
    rw [hrl2, bind_ok]
    have hadd0 : (0 : I64) + Int64.ofInt (rem.size : Int) = Int64.ofInt (rem.size : Int) := by
      apply Int64.toInt_inj.mp; rw [Int64.toInt_add, hrI]; change Int.bmod (0 + (rem.size : Int)) (2 ^ 64) = _
      unfold Int.bmod; simp; omega
    rw [hadd0]
    have hlA2 : bytesAlloc h2 ctx._leftover 8 :=
      bytesAlloc_congr (hfr2 _ hst1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1.symm).symm hst1.1.2.2.2.2.2.1
    obtain ⟨h3, hw3, hlA3, hrl3, hfr3⟩ := writeI64LE_spec (Int64.ofInt (rem.size : Int)) hlA2
    rw [hw3]
    refine ⟨h3, rfl, ?_, fun k _ _ _ kb kl _ => (hfr3 k kl).trans (hfr2 k kb)⟩
    have hbA3 : bytesAlloc h3 ctx._buffer 16 :=
      bytesAlloc_congr (hfr3 _ hst1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1).symm hbA2
    refine ctxState_update_buf_only hst1 hbA3 hlA3
      (fun k hkb hkl => (hfr3 k hkl).trans (hfr2 k hkb))
      (by simp [hrem_lt]) ?_ (by simpa using hrl3)
    intro i hi
    rw [readArrByte_congr (hfr3 _ hst1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1)]
    have hmin : min (16 - 0) rem.size = rem.size := by omega
    have hi' : i < rem.size := by simpa using hi
    rw [hbuf2 i (by omega) (by rw [hmin]; omega)]
    apply congrArg Result.ok
    simp
  · have hc2 : ¬ (Int64.ofInt (rem.size : Int) > (0 : I64)) := by
      intro hlt; have := Int64.lt_iff_toInt_lt.mp hlt; rw [hrI] at this; change (0 : Int) < _ at this; omega
    simp only [hc2, ↓reduceIte]
    have hnil : rem.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
    rw [hnil]
    exact ⟨h1, rfl, hst1, fun _ _ _ _ _ _ _ => rfl⟩

private theorem poly1305_update_after_leftover
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (ctx : Context)
    (msg : OdinSlice U8) (r s acc : Nat)
    (hstate : ctxState h ctx r s acc [])
    (hfresh : stackFresh h stackBase 1)
    (hsmall : msg.size < 2 ^ 63)
    (hfuel : msg.size / 16 < fuel) :
    ∃ h' : SepHeap,
      (if (Int64.ofInt msg.size >= (16 : I64)) then do
          let want : I64 := Int64.ofInt msg.size &&& (~~~((16 : I64) - (1 : I64)))
          let h1 ← _blocks fuel h (stackBase + 0) ctx (← sliceSub msg (0 : I64) want) false
          let msg1 ← sliceSub msg want (← sliceLen msg)
          let msg_len1 : I64 := Int64.ofInt msg.size - want
          if (msg_len1 > (0 : I64)) then do
            let h2 ← writeBytesSlice h1 ctx._buffer 16 (← readI64LE h1 ctx._leftover) (16 : I64) msg1
            let h3 ← writeI64LE h2 ctx._leftover ((← readI64LE h2 ctx._leftover) + msg_len1)
            pure h3
          else pure h1
        else
          if (Int64.ofInt msg.size > (0 : I64)) then do
            let h2 ← writeBytesSlice h ctx._buffer 16 (← readI64LE h ctx._leftover) (16 : I64) msg
            let h3 ← writeI64LE h2 ctx._leftover ((← readI64LE h2 ctx._leftover) + Int64.ofInt msg.size)
            pure h3
          else pure h) = .ok h' ∧
      ctxState h' ctx r s
        (poly1305FullBlocksAcc r 1 (msg.size / 16) acc (msg.toList.take (16 * (msg.size / 16))))
        (msg.toList.drop (16 * (msg.size / 16))) ∧
      ctxFrame ctx h h' := by
  let k := msg.size / 16
  let wantN := 16 * k
  let remN := msg.size - wantN
  have hmlI : (Int64.ofInt (msg.size : Int)).toInt = (msg.size : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  by_cases hge16 : 16 ≤ msg.size
  · have hcond : Int64.ofInt (msg.size : Int) ≥ (16 : I64) := by
      apply Int64.le_iff_toInt_le.mpr; rw [hmlI]; change (16 : Int) ≤ _; omega
    simp only [hcond, ↓reduceIte]
    have hwant := i64_and_not15 msg.size hsmall
    rw [hwant]
    have hsub1 : sliceSub msg (0 : I64) (Int64.ofInt (wantN : Int)) = .ok (msg.extract 0 wantN) :=
      sliceSub_extract_ok msg 0 wantN (by omega) (by omega) hsmall
    rw [hsub1, bind_ok]
    have hex1_sz : (msg.extract 0 wantN).size = wantN := by simp; omega
    have hbl_k : (msg.extract 0 wantN).size / 16 = k := by rw [hex1_sz]; omega
    obtain ⟨h1, hblks, hst1, hfr1⟩ := poly1305_blocks_spec fuel h (stackBase + 0) ctx
      (msg.extract 0 wantN) false r s acc [] hstate
      (fun i hi => by simpa [Nat.add_assoc] using hfresh i hi) (by omega) (by rw [hbl_k]; omega)
    rw [hblks, bind_ok, sliceLen_ok msg hsmall, bind_ok,
      sliceSub_extract_ok msg wantN msg.size (by omega) (Nat.le_refl _) hsmall, bind_ok]
    have hrem_sz : (msg.extract wantN msg.size).size = remN := by simp [remN]
    have hdiff : Int64.ofInt (msg.size : Int) - Int64.ofInt (wantN : Int) =
        Int64.ofInt ((msg.extract wantN msg.size).size : Int) := by
      apply Int64.toInt_inj.mp
      have hwI : (Int64.ofInt (wantN : Int)).toInt = (wantN : Int) :=
        int64_toInt_ofInt_of_range (by omega) (by omega)
      have hrI : (Int64.ofInt (remN : Int)).toInt = (remN : Int) :=
        int64_toInt_ofInt_of_range (by omega) (by omega)
      rw [hrem_sz, hrI, Int64.toInt_sub, hmlI, hwI]
      unfold Int.bmod; simp; omega
    rw [hdiff]
    have htake : (msg.extract 0 wantN).toList = msg.toList.take wantN := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    have hdrop : (msg.extract wantN msg.size).toList = msg.toList.drop wantN := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    rw [hbl_k, htake] at hst1
    obtain ⟨h2, htail, hst2, hfr2⟩ := poly1305_update_tail h1 ctx (msg.extract wantN msg.size) r s _ hst1 (by omega)
    rw [hdrop] at hst2
    exact ⟨h2, htail, hst2, ctxFrame_trans hfr1 hfr2⟩
  · have hcond : ¬ (Int64.ofInt (msg.size : Int) ≥ (16 : I64)) := by
      intro hle; have := Int64.le_iff_toInt_le.mp hle; rw [hmlI] at this; change (16 : Int) ≤ _ at this; omega
    simp only [hcond, ↓reduceIte]
    obtain ⟨h2, htail, hst2, hfr2⟩ := poly1305_update_tail h ctx msg r s acc hstate (by omega)
    refine ⟨h2, htail, ?_, hfr2⟩
    have hdrop0 : msg.toList.drop (16 * (msg.size / 16)) = msg.toList := by simp [show msg.size / 16 = 0 by omega]
    rw [hdrop0, show msg.size / 16 = 0 by omega]
    exact ctxState_acc_congr hst2 (by simp [poly1305FullBlocksAcc])

theorem poly1305_update_spec
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (ctx : Context)
    (data : OdinSlice U8) (r s acc : Nat) (buf : List U8)
    (hstate : ctxState h ctx r s acc buf)
    (hfresh : stackFresh h stackBase 1)
    (hsmall : data.size < 2 ^ 63)
    (hfuel : data.size / 16 + 1 < fuel) :
    let all := buf ++ data.toList
    let k := all.length / 16
    ∃ h' : SepHeap,
      update fuel h stackBase ctx data = .ok h' ∧
      ctxState h' ctx r s (poly1305FullBlocksAcc r 1 k acc (all.take (16 * k))) (all.drop (16 * k)) ∧
      ctxFrame ctx h h' := by
  intro all k
  unfold update
  dsimp only
  have hinit := hstate.2.1
  have hbl := hstate.2.2.2.2.2.1
  have hrl := hstate.2.2.2.2.2.2.1
  have hbuf := hstate.2.2.2.2.2.2.2
  have hlen := sliceLen_ok data hsmall
  rw [hinit, bind_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlen, bind_ok, hrl]
  have hblI : (Int64.ofInt (buf.length : Int)).toInt = (buf.length : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hdlI : (Int64.ofInt (data.size : Int)).toInt = (data.size : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  by_cases hbuf0 : buf.length = 0
  · have hnil : buf = [] := List.eq_nil_of_length_eq_zero hbuf0
    subst hnil
    have hc1 : ¬ (Int64.ofInt (([] : List U8).length : Int) > (0 : I64)) := by decide
    simp only [hc1, ↓reduceIte, result_bind_pure]
    have hst' := poly1305_update_after_leftover fuel h stackBase ctx data r s acc hstate hfresh hsmall (by omega)
    simp only [hlen, bind_ok, hrl] at hst'
    simp only [all, k, List.nil_append, Array.length_toList]
    exact hst'
  · have hc1 : Int64.ofInt (buf.length : Int) > (0 : I64) := by
      apply Int64.lt_iff_toInt_lt.mpr; rw [hblI]; change (0 : Int) < _; omega
    simp only [hc1, ↓reduceIte]
    let need := 16 - buf.length
    let wantN := min need data.size
    have hsub16 : (16 : I64) - Int64.ofInt (buf.length : Int) = Int64.ofInt (need : Int) := by
      apply Int64.toInt_inj.mp
      have hnI : (Int64.ofInt (need : Int)).toInt = (need : Int) :=
        int64_toInt_ofInt_of_range (by omega) (by omega)
      rw [hnI, Int64.toInt_sub, hblI]; change Int.bmod (16 - (buf.length : Int)) (2 ^ 64) = _
      unfold Int.bmod; simp; omega
    have hmin_eq : odinMinI64 (Int64.ofInt (need : Int)) (Int64.ofInt (data.size : Int)) =
        Int64.ofInt (wantN : Int) := by
      unfold odinMinI64
      have hnI : (Int64.ofInt (need : Int)).toInt = (need : Int) :=
        int64_toInt_ofInt_of_range (by omega) (by omega)
      by_cases hle : need ≤ data.size
      · have : (Int64.ofInt (need : Int) ≤ Int64.ofInt (data.size : Int)) := by
          apply Int64.le_iff_toInt_le.mpr; rw [hnI, hdlI]; omega
        simp [this, wantN, Nat.min_eq_left hle]
      · have : ¬ (Int64.ofInt (need : Int) ≤ Int64.ofInt (data.size : Int)) := by
          intro h'; have := Int64.le_iff_toInt_le.mp h'; rw [hnI, hdlI] at this; omega
        simp [this, wantN, Nat.min_eq_right (by omega : data.size ≤ need)]
    rw [hsub16, hmin_eq]
    have hsub_w : sliceSub data (0 : I64) (Int64.ofInt (wantN : Int)) = .ok (data.extract 0 wantN) :=
      sliceSub_extract_ok data 0 wantN (by omega) (by omega) hsmall
    rw [hsub_w, bind_ok]
    obtain ⟨h1, hw1, hbA1, hbuf_old1, hbuf_new1, hfr1⟩ :=
      writeBytesSlice_16_spec (lo := buf.length) (src := data.extract 0 wantN) hstate.1.2.2.2.2.1 (by omega)
    rw [hw1, bind_ok,
      sliceSub_extract_ok data wantN data.size (by omega) (by omega) hsmall, bind_ok]
    have hrl1 : readI64LE h1 ctx._leftover = .ok (Int64.ofInt (buf.length : Int)) := by
      rw [readI64LE_congr (hfr1 _ hstate.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1.symm), hrl]
    rw [hrl1, bind_ok]
    have hnewL : Int64.ofInt (buf.length : Int) + Int64.ofInt (wantN : Int) =
        Int64.ofInt ((buf.length + wantN : Nat) : Int) := by
      apply Int64.toInt_inj.mp
      have hwI : (Int64.ofInt (wantN : Int)).toInt = (wantN : Int) :=
        int64_toInt_ofInt_of_range (by omega) (by omega)
      have hsI : (Int64.ofInt ((buf.length + wantN : Nat) : Int)).toInt = ((buf.length + wantN : Nat) : Int) :=
        int64_toInt_ofInt_of_range (by omega) (by omega)
      rw [hsI, Int64.toInt_add, hblI, hwI]; unfold Int.bmod; simp; omega
    rw [hnewL]
    have hlA1 : bytesAlloc h1 ctx._leftover 8 :=
      bytesAlloc_congr (hfr1 _ hstate.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1.symm).symm hstate.1.2.2.2.2.2.1
    obtain ⟨h2, hw2, hlA2, hrl2, hfr2⟩ := writeI64LE_spec (Int64.ofInt ((buf.length + wantN : Nat) : Int)) hlA1
    rw [hw2, bind_ok, hrl2, bind_ok]
    have hbA2 : bytesAlloc h2 ctx._buffer 16 :=
      bytesAlloc_congr (hfr2 _ hstate.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1).symm hbA1
    have hbuf2_bytes : ∀ i : Nat, (hi : i < buf.length + wantN) →
        readArrByte h2 ctx._buffer 16 (Int64.ofInt i) = .ok (all[i]'(by simp [all]; omega)) := by
      intro i hi
      rw [readArrByte_congr (hfr2 _ hstate.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1)]
      by_cases hlt : i < buf.length
      · rw [hbuf_old1 i hlt, hbuf i hlt]
        apply congrArg Result.ok
        simp [all, List.getElem_append_left hlt]
      · have hmin_w : min (16 - buf.length) (data.extract 0 wantN).size = wantN := by
          simp; omega
        rw [hbuf_new1 i (by omega) (by rw [hmin_w]; omega)]
        apply congrArg Result.ok
        have hge : buf.length ≤ i := by omega
        simp [all, List.getElem_append_right hge, Array.getElem_extract]
    have hsumI : (Int64.ofInt ((buf.length + wantN : Nat) : Int)).toInt = ((buf.length + wantN : Nat) : Int) :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    by_cases hfull : buf.length + wantN < 16
    · have hc2 : Int64.ofInt ((buf.length + wantN : Nat) : Int) < (16 : I64) := by
        apply Int64.lt_iff_toInt_lt.mpr; rw [hsumI]; change _ < (16 : Int); omega
      simp only [hc2, ↓reduceIte]
      have hwant_all : wantN = data.size := by omega
      have hk0 : k = 0 := by simp [k, all]; omega
      have hall_len : all.length = buf.length + wantN := by simp [all]; omega
      refine ⟨h2, rfl, ?_, fun id _ _ _ kb kl _ => (hfr2 id kl).trans (hfr1 id kb)⟩
      rw [hk0]
      simp only [Nat.mul_zero, List.drop_zero, poly1305FullBlocksAcc]
      refine ctxState_acc_congr (ctxState_update_buf_only hstate hbA2 hlA2
        (fun id hkb hkl => (hfr2 id hkl).trans (hfr1 id hkb))
        (by rw [hall_len]; omega)
        (fun i hi => hbuf2_bytes i (by omega))
        (by rw [hall_len]; exact hrl2)) (by simp)
    · have hsum16 : buf.length + wantN = 16 := by omega
      have hwant_eq : wantN = 16 - buf.length := by omega
      have hc2 : ¬ (Int64.ofInt ((buf.length + wantN : Nat) : Int) < (16 : I64)) := by
        intro hlt
        have := Int64.lt_iff_toInt_lt.mp hlt; rw [hsumI] at this; change _ < (16 : Int) at this; omega
      simp only [hc2, ↓reduceIte]
      obtain ⟨blk16, hblk16_sz, hrd16, hblk16_at⟩ := readBytesSlice_16_spec hbA2
      rw [hrd16, bind_ok]
      have hblk16_list : blk16.toList = all.take 16 := by
        apply List.ext_getElem
        · simp [hblk16_sz, all]; omega
        · intro i hi1 hi2
          have hi16 : i < 16 := by simp [hblk16_sz] at hi1; exact hi1
          have h1' := hblk16_at i hi16
          have h2' := hbuf2_bytes i (by omega)
          rw [h1'] at h2'
          have := Result.ok.inj h2'
          simpa using this
      rcases hstate with ⟨⟨hd, hrA, haA, hsA, hbA0, hlA0, hiA⟩, hinit_s,
        ⟨r0, r1, r2, hrAt, hrT, hrE⟩, ⟨a0, a1, a2, haAt, haT, haE⟩,
        ⟨s0, s1, hs0, hs1, hsE⟩, _, _, _⟩
      rcases hd with ⟨hra, hrs, hrb, hrl_d, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl_d, hbi, hli⟩
      have hfr12 : ∀ id, id ≠ ctx._buffer.alloc → id ≠ ctx._leftover.alloc → h2 id = h id :=
        fun id kb kl => (hfr2 id kl).trans (hfr1 id kb)
      have hsb_ne_b : stackBase ≠ ctx._buffer.alloc := by
        rcases hbA0 with ⟨_, blk, hl, _⟩
        intro heq; have := hfresh 0 (by omega); simp only [Nat.add_zero] at this; rw [heq, hl] at this; cases this
      have hsb_ne_l : stackBase ≠ ctx._leftover.alloc := by
        rcases hlA0 with ⟨_, blk, hl, _⟩
        intro heq; have := hfresh 0 (by omega); simp only [Nat.add_zero] at this; rw [heq, hl] at this; cases this
      have hfresh2 : stackFresh h2 (stackBase + 0) 1 := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        have := hfresh 0 (by omega)
        change h2 stackBase = none
        rw [hfr12 stackBase hsb_ne_b hsb_ne_l]
        simpa using this
      obtain ⟨h3, hblks3, haA3, haOut3, hfr3⟩ :=
        poly1305_blocks_core_spec fuel h2 (stackBase + 0) ctx blk16 false a0 a1 a2 r0 r1 r2 r acc
          hra (fe3Alloc_congr (hfr12 _ hrb hrl_d).symm hrA) (fe3Alloc_congr (hfr12 _ hab hal).symm haA)
          (fe3At_congr (hfr12 _ hrb hrl_d).symm hrAt) hrT hrE
          (fe3At_congr (hfr12 _ hab hal).symm haAt) haT haE
          hfresh2 (by omega) (by rw [hblk16_sz]; omega)
      rw [hblks3, bind_ok]
      have hlA3 : bytesAlloc h3 ctx._leftover 8 := bytesAlloc_congr (hfr3 _ hal.symm).symm hlA2
      obtain ⟨h4, hw4, hlA4, hrl4, hfr4⟩ := writeI64LE_spec (0 : I64) hlA3
      rw [hw4, bind_ok]
      let acc1 := poly1305FullBlocksAcc r 1 1 acc (all.take 16)
      have hacc1_eq : poly1305FullBlocksAcc r (if false then 0 else 1) (blk16.size / 16) acc blk16.toList = acc1 := by
        simp [hblk16_sz, hblk16_list, acc1]
      rw [hacc1_eq] at haOut3
      have hfr14 : ∀ id, id ≠ ctx._a.alloc → id ≠ ctx._buffer.alloc → id ≠ ctx._leftover.alloc → h4 id = h id :=
        fun id ka kb kl => (hfr4 id kl).trans ((hfr3 id ka).trans (hfr12 id kb kl))
      have hst4 : ctxState h4 ctx r s acc1 [] := by
        refine ⟨⟨⟨hra, hrs, hrb, hrl_d, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl_d, hbi, hli⟩,
          fe3Alloc_congr (hfr14 _ hra hrb hrl_d).symm hrA,
          fe3Alloc_congr (hfr4 _ hal).symm haA3,
          bytesAlloc_congr (hfr14 _ has.symm hsb hsl).symm hsA,
          bytesAlloc_congr ((hfr4 _ hbl_d).trans (hfr3 _ hab.symm)).symm hbA2,
          hlA4,
          bytesAlloc_congr (hfr14 _ hai.symm hbi.symm hli.symm).symm hiA⟩,
          by rw [readBoolByte_congr (hfr14 _ hai.symm hbi.symm hli.symm)]; exact hinit_s,
          ⟨r0, r1, r2, fe3At_congr (hfr14 _ hra hrb hrl_d).symm hrAt, hrT, hrE⟩,
          ?_,
          ⟨s0, s1, by rw [readArrU64LE_congr (hfr14 _ has.symm hsb hsl)]; exact hs0,
                   by rw [readArrU64LE_congr (hfr14 _ has.symm hsb hsl)]; exact hs1, hsE⟩,
          by decide, by simpa using hrl4, fun i hi => by cases hi⟩
        rcases haOut3 with ⟨a0', a1', a2', h1', h2', h3'⟩
        exact ⟨a0', a1', a2', fe3At_congr (hfr4 _ hal).symm h1', h2', h3'⟩
      have hsb_ne_a : stackBase ≠ ctx._a.alloc := by
        rcases haA with ⟨_, blk, hl, _⟩
        intro heq; have := hfresh 0 (by omega); simp only [Nat.add_zero] at this; rw [heq, hl] at this; cases this
      have hfresh4 : stackFresh h4 stackBase 1 := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [Nat.add_zero]
        rw [hfr14 stackBase hsb_ne_a hsb_ne_b hsb_ne_l]
        simpa using hfresh 0 (by omega)
      let restData := data.extract wantN data.size
      have hrest_sz : restData.size = data.size - wantN := by simp [restData]
      have hdiff_ml : Int64.ofInt (data.size : Int) - Int64.ofInt (wantN : Int) = Int64.ofInt (restData.size : Int) := by
        apply Int64.toInt_inj.mp
        have hwI : (Int64.ofInt (wantN : Int)).toInt = (wantN : Int) :=
          int64_toInt_ofInt_of_range (by omega) (by omega)
        have hrI : (Int64.ofInt (restData.size : Int)).toInt = (restData.size : Int) :=
          int64_toInt_ofInt_of_range (by omega) (by omega)
        rw [hrI, Int64.toInt_sub, hdlI, hwI, hrest_sz]
        unfold Int.bmod; simp; omega
      rw [hdiff_ml]
      obtain ⟨h5, hafter5, hst5, hfr5⟩ :=
        poly1305_update_after_leftover fuel h4 stackBase ctx restData r s acc1 hst4 hfresh4
          (by omega) (by omega)
      simp only [result_bind_pure]
      refine ⟨h5, hafter5, ?_, ctxFrame_trans (fun id _ ka _ kb kl _ => hfr14 id ka kb kl) hfr5⟩
      have hall_split : all = all.take 16 ++ restData.toList := by
        apply List.ext_getElem
        · simp [all, restData]; omega
        · intro i hi1 hi2
          by_cases h16 : i < 16
          · have hlt_t : i < (all.take 16).length := by simp [all]; omega
            rw [List.getElem_append_left hlt_t, List.getElem_take]
          · have hge_t : (all.take 16).length ≤ i := by simp [all]; omega
            have htlen : (all.take 16).length = 16 := by simp [all]; omega
            rw [List.getElem_append_right hge_t]
            simp only [htlen, restData, Array.getElem_toList, Array.getElem_extract]
            have hge_b : buf.length ≤ i := by omega
            simp only [all, List.getElem_append_right hge_b, Array.getElem_toList]
            exact array_getElem_eq_of_index_eq (by omega) _ _
      have hk_eq : k = 1 + restData.size / 16 := by
        simp [k, all, hrest_sz]; omega
      have htake_all : all.take (16 * k) = all.take 16 ++ restData.toList.take (16 * (restData.size / 16)) := by
        have htlen : (all.take 16).length = 16 := by simp [all]; omega
        have h1 : (all.take 16 ++ restData.toList).take (16 * k) =
            all.take 16 ++ restData.toList.take (16 * (restData.size / 16)) := by
          rw [List.take_append, htlen, List.take_of_length_le (by rw [htlen]; omega),
            show 16 * k - 16 = 16 * (restData.size / 16) by omega]
        simpa only [← hall_split] using h1
      have hdrop_all : all.drop (16 * k) = restData.toList.drop (16 * (restData.size / 16)) := by
        have htlen : (all.take 16).length = 16 := by simp [all]; omega
        rw [hall_split, List.drop_append, htlen,
          show List.drop (16 * k) (all.take 16) = [] from
            List.drop_eq_nil_of_le (by rw [htlen]; omega),
          List.nil_append, show 16 * k - 16 = 16 * (restData.size / 16) by omega]
      rw [htake_all, hdrop_all, hk_eq,
        poly1305FullBlocksAcc_append r 1 1 (restData.size / 16) acc (all.take 16) _ (by simp [all]; omega)]
      exact hst5

theorem poly1305_update_streaming_equiv
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (ctx : Context)
    (d1 d2 : OdinSlice U8) (r s acc : Nat) (buf : List U8)
    (hstate : ctxState h ctx r s acc buf)
    (hfresh : stackFresh h stackBase 1)
    (hsmall : d1.size + d2.size < 2 ^ 63)
    (hfuel : (d1.size + d2.size) / 16 + 1 < fuel) :
    let all := buf ++ d1.toList ++ d2.toList
    let k := all.length / 16
    ∃ h1 h2 hCat : SepHeap,
      update fuel h stackBase ctx d1 = .ok h1 ∧
      update fuel h1 stackBase ctx d2 = .ok h2 ∧
      update fuel h stackBase ctx (d1 ++ d2) = .ok hCat ∧
      ctxState h2 ctx r s (poly1305FullBlocksAcc r 1 k acc (all.take (16 * k))) (all.drop (16 * k)) ∧
      ctxState hCat ctx r s (poly1305FullBlocksAcc r 1 k acc (all.take (16 * k))) (all.drop (16 * k)) := by
  intro all k
  obtain ⟨h1, hu1, hst1, hfr1⟩ := poly1305_update_spec fuel h stackBase ctx d1 r s acc buf
    hstate hfresh (by omega) (by omega)
  have hfresh1 : stackFresh h1 stackBase 1 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hsb0 := hfresh 0 (by omega)
    simp only [Nat.add_zero] at hsb0 ⊢
    have hne : ∀ {p : Ptr} {sz : Nat}, bytesAlloc h p sz → stackBase ≠ p.alloc := by
      intro p sz ⟨_, blk, hl, _⟩ heq; rw [heq, hl] at hsb0; cases hsb0
    have hne3 : ∀ {p : Ptr}, fe3Alloc h p → stackBase ≠ p.alloc := by
      intro p ⟨_, blk, hl, _⟩ heq; rw [heq, hl] at hsb0; cases hsb0
    rcases hstate.1 with ⟨_, hrA, haA, hsA, hbA, hlA, hiA⟩
    rw [hfr1 stackBase (hne3 hrA) (hne3 haA) (hne hsA) (hne hbA) (hne hlA) (hne hiA)]
    exact hsb0
  obtain ⟨h2, hu2, hst2, _⟩ := poly1305_update_spec fuel h1 stackBase ctx d2 r s _ _
    hst1 hfresh1 (by omega) (by omega)
  have hcat_sz : (d1 ++ d2).size = d1.size + d2.size := Array.size_append
  obtain ⟨hCat, huCat, hstCat, _⟩ := poly1305_update_spec fuel h stackBase ctx (d1 ++ d2) r s acc buf
    hstate hfresh (by omega) (by rw [hcat_sz]; omega)
  refine ⟨h1, h2, hCat, hu1, hu2, huCat, ?_, ?_⟩
  · let all1 := buf ++ d1.toList
    let k1 := all1.length / 16
    let all2 := all1.drop (16 * k1) ++ d2.toList
    let k2 := all2.length / 16
    have hall_eq : all = all1.take (16 * k1) ++ all2 := by
      simp only [all, all2, all1, ← List.append_assoc, List.take_append_drop]
    have hlen1 : (all1.take (16 * k1)).length = 16 * k1 := by simp; omega
    have hk_sum : k = k1 + k2 := by
      have : all.length = 16 * k1 + all2.length := by rw [hall_eq, List.length_append, hlen1]
      simp only [k, k2]; omega
    have htake_eq : all.take (16 * k) = all1.take (16 * k1) ++ all2.take (16 * k2) := by
      rw [hall_eq, List.take_append, hlen1,
        show 16 * k - 16 * k1 = 16 * k2 by omega,
        List.take_of_length_le (by rw [hlen1]; omega)]
    have hdrop_eq : all.drop (16 * k) = all2.drop (16 * k2) := by
      rw [hall_eq, List.drop_append, hlen1,
        show List.drop (16 * k) (all1.take (16 * k1)) = [] from
          List.drop_eq_nil_of_le (by rw [hlen1]; omega),
        List.nil_append, show 16 * k - 16 * k1 = 16 * k2 by omega]
    rw [htake_eq, hdrop_eq, hk_sum, poly1305FullBlocksAcc_append r 1 k1 k2 acc (all1.take (16 * k1)) _ hlen1]
    exact hst2
  · have hcat_list : buf ++ (d1 ++ d2).toList = all := by
      simp [all, Array.toList_append, List.append_assoc]
    simpa only [hcat_list] using hstCat

-- ============================================================================
-- 7. Verified `poly1305.final`
-- ============================================================================

private theorem writeArrByte_16_spec {h : SepHeap} {p : Ptr} {idx : Nat} (v : U8)
    (ha : bytesAlloc h p 16) (hidx : idx < 16) :
    ∃ h' : SepHeap,
      writeArrByte h p 16 (Int64.ofInt idx) v = .ok h' ∧
      bytesAlloc h' p 16 ∧
      readArrByte h' p 16 (Int64.ofInt idx) = .ok v ∧
      (∀ j : Nat, j < 16 → j ≠ idx →
        readArrByte h' p 16 (Int64.ofInt j) = readArrByte h p 16 (Int64.ofInt j)) ∧
      (∀ k : AllocId, k ≠ p.alloc → h' k = h k) := by
  rcases ha with ⟨hp, blk, hl, hs⟩
  have hpo : p.offset.toInt = 0 := by rw [hp]; rfl
  have hio : (Int64.ofInt (idx : Int)).toInt = (idx : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hc1 : ¬ ((Int64.ofInt (idx : Int)).toInt < 0) := by rw [hio]; omega
  have hc2 : ¬ ((Int64.ofInt (idx : Int)).toInt ≥ ((16 : Nat) : Int)) := by rw [hio]; omega
  have hadd : ptrAdd p (Int64.ofInt idx) = .ok { alloc := p.alloc, offset := Int64.ofInt idx } := by
    have := ptrAdd_of_in_range (p := p) (delta := Int64.ofInt idx)
      (by unfold i64MinInt; rw [hpo, hio]; omega)
      (by unfold i64MaxInt; rw [hpo, hio]; omega)
    rw [hpo, Int.zero_add, hio] at this
    exact this
  have hlt : (Int64.ofInt (idx : Int)).toInt.toNat < blk.size := by rw [hio]; omega
  let blk' := blk.set (Int64.ofInt (idx : Int)).toInt.toNat v hlt
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  have hsz' : blk'.size = blk.size := Array.size_set ..
  refine ⟨h', ?_, ⟨hp, blk', by simp [h'], by rw [hsz']; exact hs⟩, ?_, ?_, fun k hk => by simp [h', hk]⟩
  · unfold writeArrByte
    simp only [hc1, hc2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hadd, bind_ok]
    exact writeByte_of_lookup (p := { alloc := p.alloc, offset := Int64.ofInt idx }) hl
      (by show 0 ≤ (Int64.ofInt (idx : Int)).toInt; rw [hio]; omega) hlt
  · have hl' : h' p.alloc = some blk' := by simp [h']
    rw [readArrByte_of_lookup hp hl' hidx (by rw [hsz']; exact hs) (by decide)]
    apply congrArg Result.ok
    have hidx_eq : idx = (Int64.ofInt (idx : Int)).toInt.toNat := by rw [hio]; omega
    have hget : blk'[idx]'(by rw [hsz']; omega) = blk'[(Int64.ofInt (idx : Int)).toInt.toNat]'(by rw [hsz']; exact hlt) :=
      array_getElem_eq_of_index_eq hidx_eq _ _
    rw [hget]
    exact Array.getElem_set_self _
  · intro j hj hne
    have hl' : h' p.alloc = some blk' := by simp [h']
    rw [readArrByte_of_lookup hp hl' hj (by rw [hsz']; exact hs) (by decide),
        readArrByte_of_lookup hp hl hj hs (by decide)]
    apply congrArg Result.ok
    have hne' : (Int64.ofInt (idx : Int)).toInt.toNat ≠ j := by rw [hio]; omega
    exact Array.getElem_set_ne hlt (by omega) hne'

private theorem final_zero_loop_spec
    (rem fuel start : Nat) (h : SepHeap) (ctx : Context) (dst : OdinSlice U8)
    (hrem : rem = 16 - start) (hstart : start ≤ 16) (hfuel : rem < fuel)
    (hbA : bytesAlloc h ctx._buffer 16) :
    ∃ h' i',
      @whileLoop ((OdinSlice U8) × SepHeap × I64) ((OdinSlice U8) × SepHeap) fuel
        (fun (__cst_244 : ((OdinSlice U8) × SepHeap × I64)) => do
          let (_, _, __cst_244_i) := __cst_244
          pure (decide (__cst_244_i < (16 : I64))))
        (fun (__bst_245 : ((OdinSlice U8) × SepHeap × I64)) => do
          let (__bst_245_dst, __bst_245_h, __bst_245_i) := __bst_245
          let mut dst : (OdinSlice U8) := __bst_245_dst
          let mut h : SepHeap := __bst_245_h
          let mut i : I64 := __bst_245_i
          let __asgn_246 : U8 := (0 : U8)
          let __hst_247 : SepHeap := (← writeArrByte h ((ctx)._buffer) 16 (i) (__asgn_246))
          h := __hst_247
          let __asgn_248 : I64 := (i + (1 : I64))
          i := __asgn_248
          return LoopStep.cont (dst, h, i))
        (dst, h, Int64.ofInt start) = .ok (.done (dst, h', i')) ∧
      bytesAlloc h' ctx._buffer 16 ∧
      (∀ j : Nat, j < start →
        readArrByte h' ctx._buffer 16 (Int64.ofInt j) = readArrByte h ctx._buffer 16 (Int64.ofInt j)) ∧
      (∀ j : Nat, start ≤ j → j < 16 →
        readArrByte h' ctx._buffer 16 (Int64.ofInt j) = .ok (0 : U8)) ∧
      (∀ k : AllocId, k ≠ ctx._buffer.alloc → h' k = h k) := by
  induction rem generalizing fuel start h with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hs16 : start = 16 := by omega
      subst hs16
      have hcond : decide ((Int64.ofInt (16 : Int)) < (16 : I64)) = false := by decide
      unfold whileLoop
      simp only [pure_eq_ok, bind_ok]
      exact ⟨h, Int64.ofInt 16, rfl, hbA, fun _ _ => rfl, fun j hj1 hj2 => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hs_lt : start < 16 := by omega
      have hsI : (Int64.ofInt (start : Int)).toInt = (start : Int) :=
        int64_toInt_ofInt_of_range (by omega) (by omega)
      have hcond : decide ((Int64.ofInt (start : Int)) < (16 : I64)) = true := by
        simp only [decide_eq_true_eq]
        apply Int64.lt_iff_toInt_lt.mpr; rw [hsI]; change _ < (16 : Int); omega
      obtain ⟨h1, hw1, hbA1, hr_s, hr_other, hfr1⟩ := writeArrByte_16_spec (0 : U8) hbA hs_lt
      have hsuccI : Int64.ofInt (start : Int) + (1 : I64) = Int64.ofInt ((start + 1 : Nat) : Int) := by
        apply Int64.toInt_inj.mp
        have h1I : (Int64.ofInt ((start + 1 : Nat) : Int)).toInt = ((start + 1 : Nat) : Int) :=
          int64_toInt_ofInt_of_range (by omega) (by omega)
        rw [h1I, Int64.toInt_add, hsI]; change Int.bmod ((start : Int) + 1) (2 ^ 64) = _
        unfold Int.bmod; simp; omega
      obtain ⟨h', i', hloop', hbA', hpres', hzero', hfr'⟩ :=
        ih fuel' (start + 1) h1 (by omega) (by omega) (by omega) hbA1
      refine ⟨h', i', ?_, hbA', ?_, ?_, fun k hk => (hfr' k hk).trans (hfr1 k hk)⟩
      · unfold whileLoop
        simp only [pure_eq_ok, bind_ok, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hw1, hsuccI]
        exact hloop'
      · intro j hj
        rw [hpres' j (by omega), hr_other j (by omega) (by omega)]
      · intro j hj1 hj2
        by_cases hjs : j = start
        · subst hjs; rw [hpres' j (by omega), hr_s]
        · exact hzero' j (by omega) hj2

private theorem leBytesToNat_replicate_zero (n : Nat) :
    leBytesToNat (List.replicate n (0 : U8)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, leBytesToNat, ih]

private theorem leBytesToNat_padded_block (buf : List U8) (blk : OdinSlice U8)
    (hbl : buf.length < 16) (hsz : blk.size = 16)
    (hpre : ∀ i : Nat, (hi : i < buf.length) → blk[i]'(by omega) = buf[i])
    (hmid : blk[buf.length]'(by omega) = (1 : U8))
    (hpost : ∀ i : Nat, buf.length < i → (hi : i < 16) → blk[i]'(by omega) = (0 : U8)) :
    leBytesToNat blk.toList = leBytesToNat buf + 2 ^ (8 * buf.length) := by
  have heq : blk.toList = buf ++ [(1 : U8)] ++ List.replicate (15 - buf.length) (0 : U8) := by
    apply List.ext_getElem
    · simp [hsz]; omega
    · intro i hi1 hi2
      simp only [Array.getElem_toList, List.append_assoc]
      by_cases h1 : i < buf.length
      · rw [List.getElem_append_left h1]; exact hpre i h1
      · rw [List.getElem_append_right (by omega : buf.length ≤ i)]
        by_cases h2 : i = buf.length
        · subst h2; simp [hmid]
        · have hge1 : ([(1 : U8)]).length ≤ i - buf.length := by simp; omega
          rw [List.getElem_append_right hge1]
          simp only [List.length_singleton, List.getElem_replicate]
          exact hpost i (by omega) (by simp [hsz] at hi1; omega)
  rw [heq, leBytesToNat_append, leBytesToNat_append, leBytesToNat_replicate_zero]
  simp only [leBytesToNat, show (1 : U8).toNat = 1 by decide, Nat.mul_zero, Nat.add_zero, Nat.one_mul, Nat.zero_mul]

private theorem readU64LE_pair_from_bytes17 (h : SepHeap) (tmp : Ptr) (bs : Fin 17 → U8)
    (halloc : bytesAlloc h tmp 32)
    (hbs : CryptoVerified.Poly1305Spec.bytes17At h tmp bs) :
    ∃ lo hi : U64,
      readU64LE h tmp = .ok lo ∧
      readU64LE h { alloc := tmp.alloc, offset := (8 : I64) } = .ok hi ∧
      lo.toNat + hi.toNat * 2 ^ 64 = CryptoVerified.Poly1305Spec.evalBytes17 bs % 2 ^ 128 := by
  rcases halloc with ⟨hp, blk, hl, hs⟩
  have hpo : tmp.offset.toInt = 0 := by rw [hp]; rfl
  have hblk_at : ∀ i (hi : i < 17), blk[i]'(by omega) = bs ⟨i, hi⟩ := by
    intro i hi
    have h1 := hbs ⟨i, hi⟩
    rw [readArrByte_of_lookup (n := 32) hp hl (by omega) hs (by decide)] at h1
    exact Result.ok.inj h1
  let lo : U64 := packU64LE (bs ⟨0, by decide⟩) (bs ⟨1, by decide⟩) (bs ⟨2, by decide⟩)
    (bs ⟨3, by decide⟩) (bs ⟨4, by decide⟩) (bs ⟨5, by decide⟩) (bs ⟨6, by decide⟩) (bs ⟨7, by decide⟩)
  let hi : U64 := packU64LE (bs ⟨8, by decide⟩) (bs ⟨9, by decide⟩) (bs ⟨10, by decide⟩)
    (bs ⟨11, by decide⟩) (bs ⟨12, by decide⟩) (bs ⟨13, by decide⟩) (bs ⟨14, by decide⟩) (bs ⟨15, by decide⟩)
  refine ⟨lo, hi, ?_, ?_, ?_⟩
  · unfold readU64LE
    simp only [hl, hpo, show ¬ ((0 : Int) < 0) by decide, show (0 : Int).toNat = 0 by decide,
      Nat.zero_add, show 8 ≤ blk.size by omega, ↓reduceIte, ↓reduceDIte]
    apply congrArg Result.ok
    simp only [lo, hblk_at 0 (by decide), hblk_at 1 (by decide), hblk_at 2 (by decide),
      hblk_at 3 (by decide), hblk_at 4 (by decide), hblk_at 5 (by decide),
      hblk_at 6 (by decide), hblk_at 7 (by decide)]
  · unfold readU64LE
    simp only [hl, show (8 : I64).toInt = 8 by decide, show ¬ ((8 : Int) < 0) by decide,
      show (8 : Int).toNat = 8 by decide, show 8 + 8 ≤ blk.size by omega, ↓reduceIte, ↓reduceDIte]
    apply congrArg Result.ok
    simp only [hi, hblk_at 8 (by decide), hblk_at 9 (by decide), hblk_at 10 (by decide),
      hblk_at 11 (by decide), hblk_at 12 (by decide), hblk_at 13 (by decide),
      hblk_at 14 (by decide), hblk_at 15 (by decide)]
  · rw [evalBytes17_expand]
    have hlo_n := packU64LE_toNat (bs ⟨0, by decide⟩) (bs ⟨1, by decide⟩) (bs ⟨2, by decide⟩)
      (bs ⟨3, by decide⟩) (bs ⟨4, by decide⟩) (bs ⟨5, by decide⟩) (bs ⟨6, by decide⟩) (bs ⟨7, by decide⟩)
    have hhi_n := packU64LE_toNat (bs ⟨8, by decide⟩) (bs ⟨9, by decide⟩) (bs ⟨10, by decide⟩)
      (bs ⟨11, by decide⟩) (bs ⟨12, by decide⟩) (bs ⟨13, by decide⟩) (bs ⟨14, by decide⟩) (bs ⟨15, by decide⟩)
    change lo.toNat + hi.toNat * 2 ^ 64 = _
    have hlo_lt := UInt64.toNat_lt lo
    have hhi_lt := UInt64.toNat_lt hi
    have hsum_eq :
        (bs ⟨0, by decide⟩).toNat + (bs ⟨1, by decide⟩).toNat * 2 ^ 8 +
        (bs ⟨2, by decide⟩).toNat * 2 ^ 16 + (bs ⟨3, by decide⟩).toNat * 2 ^ 24 +
        (bs ⟨4, by decide⟩).toNat * 2 ^ 32 + (bs ⟨5, by decide⟩).toNat * 2 ^ 40 +
        (bs ⟨6, by decide⟩).toNat * 2 ^ 48 + (bs ⟨7, by decide⟩).toNat * 2 ^ 56 +
        (bs ⟨8, by decide⟩).toNat * 2 ^ 64 + (bs ⟨9, by decide⟩).toNat * 2 ^ 72 +
        (bs ⟨10, by decide⟩).toNat * 2 ^ 80 + (bs ⟨11, by decide⟩).toNat * 2 ^ 88 +
        (bs ⟨12, by decide⟩).toNat * 2 ^ 96 + (bs ⟨13, by decide⟩).toNat * 2 ^ 104 +
        (bs ⟨14, by decide⟩).toNat * 2 ^ 112 + (bs ⟨15, by decide⟩).toNat * 2 ^ 120 +
        (bs ⟨16, by decide⟩).toNat * 2 ^ 128 =
        (lo.toNat + hi.toNat * 2 ^ 64) + (bs ⟨16, by decide⟩).toNat * 2 ^ 128 := by
      have hl' : lo.toNat = _ := hlo_n
      have hh' : hi.toNat = _ := hhi_n
      rw [hl', hh']
      generalize (bs ⟨0, by decide⟩).toNat = b0; generalize (bs ⟨1, by decide⟩).toNat = b1
      generalize (bs ⟨2, by decide⟩).toNat = b2; generalize (bs ⟨3, by decide⟩).toNat = b3
      generalize (bs ⟨4, by decide⟩).toNat = b4; generalize (bs ⟨5, by decide⟩).toNat = b5
      generalize (bs ⟨6, by decide⟩).toNat = b6; generalize (bs ⟨7, by decide⟩).toNat = b7
      generalize (bs ⟨8, by decide⟩).toNat = b8; generalize (bs ⟨9, by decide⟩).toNat = b9
      generalize (bs ⟨10, by decide⟩).toNat = b10; generalize (bs ⟨11, by decide⟩).toNat = b11
      generalize (bs ⟨12, by decide⟩).toNat = b12; generalize (bs ⟨13, by decide⟩).toNat = b13
      generalize (bs ⟨14, by decide⟩).toNat = b14; generalize (bs ⟨15, by decide⟩).toNat = b15
      generalize (bs ⟨16, by decide⟩).toNat = b16
      omega
    rw [hsum_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem u64AddCarry_128_spec (lo hi s0 s1 : U64) :
    let t1 := u64AddCarry lo s0 (0 : U64)
    let t2 := u64AddCarry hi s1 t1.2
    t1.1.toNat + t2.1.toNat * 2 ^ 64 =
      (lo.toNat + hi.toNat * 2 ^ 64 + (s0.toNat + s1.toNat * 2 ^ 64)) % 2 ^ 128 := by
  dsimp only [u64AddCarry]
  have hlo := UInt64.toNat_lt lo; have hhi := UInt64.toNat_lt hi
  have hs0 := UInt64.toNat_lt s0; have hs1 := UInt64.toNat_lt s1
  have hof : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun n => by
    simp only [UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]
  simp only [hof, show (0 : U64).toNat = 0 by decide, Nat.add_zero]
  have hc0 : ¬ (lo.toNat + s0.toNat) % 2 ^ 64 ≥ 2 ^ 64 := by omega
  simp only [hc0, decide_false, Bool.or_false]
  by_cases h1 : lo.toNat + s0.toNat ≥ 2 ^ 64
  · simp only [h1, decide_true, ↓reduceIte, show (1 : U64).toNat = 1 by decide]
    have hrem1 : (lo.toNat + s0.toNat) % 2 ^ 64 = lo.toNat + s0.toNat - 2 ^ 64 := by omega
    rw [hrem1]
    have hmod2 : ((hi.toNat + s1.toNat) % 2 ^ 64 + 1) % 2 ^ 64 = (hi.toNat + s1.toNat + 1) % 2 ^ 64 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod2]
    omega
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, show (0 : U64).toNat = 0 by decide,
      Nat.add_zero, Nat.mod_mod]
    have hrem1 : (lo.toNat + s0.toNat) % 2 ^ 64 = lo.toNat + s0.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hrem1]
    omega

private theorem u64_byte_extract (v : U64) (k : Nat) (hk : k < 8) :
    (((v >>> UInt64.ofNat (8 * k)) &&& (0xFF : U64)).toUInt8) =
      UInt8.ofNat ((v.toNat / 256 ^ k) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight]
  have h8k : (UInt64.ofNat (8 * k)).toNat = 8 * k := by
    simp only [UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hff : (0xFF : U64).toNat = 2 ^ 8 - 1 := by decide
  rw [h8k, Nat.mod_eq_of_lt (by omega : 8 * k < 64), hff, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod, Nat.shiftRight_eq_div_pow, show 2 ^ (8 * k) = 256 ^ k by rw [Nat.pow_mul]]
  simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_mod]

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
    · subst h7; simp only [↓reduceIte, show off ≤ off + 7 ∧ off + 7 < off + 8 by omega,
        show off + 7 - off = 7 by omega]
      exact u64_byte_extract v 7 (by decide)
    simp only [h7, ↓reduceIte]
    rw [hset s5 (off + 6) i b6 (by omega) (by omega)]
    by_cases h6 : off + 6 = i
    · subst h6; simp only [↓reduceIte, show off ≤ off + 6 ∧ off + 6 < off + 8 by omega,
        show off + 6 - off = 6 by omega]
      exact u64_byte_extract v 6 (by decide)
    simp only [h6, ↓reduceIte]
    rw [hset s4 (off + 5) i b5 (by omega) (by omega)]
    by_cases h5 : off + 5 = i
    · subst h5; simp only [↓reduceIte, show off ≤ off + 5 ∧ off + 5 < off + 8 by omega,
        show off + 5 - off = 5 by omega]
      exact u64_byte_extract v 5 (by decide)
    simp only [h5, ↓reduceIte]
    rw [hset s3 (off + 4) i b4 (by omega) (by omega)]
    by_cases h4 : off + 4 = i
    · subst h4; simp only [↓reduceIte, show off ≤ off + 4 ∧ off + 4 < off + 8 by omega,
        show off + 4 - off = 4 by omega]
      exact u64_byte_extract v 4 (by decide)
    simp only [h4, ↓reduceIte]
    rw [hset s2 (off + 3) i b3 (by omega) (by omega)]
    by_cases h3 : off + 3 = i
    · subst h3; simp only [↓reduceIte, show off ≤ off + 3 ∧ off + 3 < off + 8 by omega,
        show off + 3 - off = 3 by omega]
      exact u64_byte_extract v 3 (by decide)
    simp only [h3, ↓reduceIte]
    rw [hset s1 (off + 2) i b2 (by omega) (by omega)]
    by_cases h2 : off + 2 = i
    · subst h2; simp only [↓reduceIte, show off ≤ off + 2 ∧ off + 2 < off + 8 by omega,
        show off + 2 - off = 2 by omega]
      exact u64_byte_extract v 2 (by decide)
    simp only [h2, ↓reduceIte]
    rw [hset s0 (off + 1) i b1 (by omega) (by omega)]
    by_cases h1 : off + 1 = i
    · subst h1; simp only [↓reduceIte, show off ≤ off + 1 ∧ off + 1 < off + 8 by omega,
        show off + 1 - off = 1 by omega]
      exact u64_byte_extract v 1 (by decide)
    simp only [h1, ↓reduceIte]
    rw [hset s off i b0 (by omega) hi]
    by_cases h0 : off = i
    · subst h0; simp only [↓reduceIte, show off ≤ off ∧ off < off + 8 by omega,
        show off - off = 0 by omega]
      have h0e := u64_byte_extract v 0 (by decide)
      have hsh0 : v >>> UInt64.ofNat (8 * 0) = v := by
        apply UInt64.toNat_inj.mp; rw [UInt64.toNat_shiftRight]; simp
      rw [hsh0] at h0e
      exact h0e
    have hout : ¬ (off ≤ i ∧ i < off + 8) := by omega
    simp only [h0, hout, ↓reduceIte]

private theorem sliceStoreU64LE_pair_eq_natTo16LeBytes (dst : OdinSlice U8) (lo hi : U64)
    (hdst : dst.size = 16) :
    (do
      let d1 ← sliceStoreU64LE dst (0 : I64) lo
      sliceStoreU64LE d1 (8 : I64) hi) = .ok (natTo16LeBytes (lo.toNat + hi.toNat * 2 ^ 64)) := by
  obtain ⟨d1, hd1_sz, hd1, hd1_at⟩ := sliceStoreU64LE_spec dst 0 lo (by omega) (by decide)
  obtain ⟨d2, hd2_sz, hd2, hd2_at⟩ := sliceStoreU64LE_spec d1 8 hi (by omega) (by decide)
  have hd1' : sliceStoreU64LE dst (0 : I64) lo = .ok d1 := hd1
  have hd2' : sliceStoreU64LE d1 (8 : I64) hi = .ok d2 := hd2
  rw [hd1', bind_ok, hd2']
  apply congrArg Result.ok
  have hlo := UInt64.toNat_lt lo
  have hlo_div : ∀ k < 8, (lo.toNat + hi.toNat * 2 ^ 64) / 256 ^ k % 256 = (lo.toNat / 256 ^ k) % 256 := by
    intro k hk
    have hpow : 2 ^ 64 = 256 ^ (8 - k) * 256 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hpos : 0 < 256 ^ k := Nat.pow_pos (by omega)
    rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ hpos]
    have h256 : 256 ∣ 256 ^ (8 - k) := by
      have : 8 - k = (7 - k) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 256 _
    rcases h256 with ⟨m, hm⟩
    rw [hm, Nat.mul_comm 256 m, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  have hhi_div : ∀ k < 8, (lo.toNat + hi.toNat * 2 ^ 64) / 256 ^ (k + 8) % 256 = (hi.toNat / 256 ^ k) % 256 := by
    intro k hk
    have hpow : 256 ^ (k + 8) = 256 ^ k * 2 ^ 64 := by
      rw [Nat.pow_add]
    rw [hpow, Nat.mul_comm (256 ^ k) (2 ^ 64), ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64), Nat.div_eq_of_lt hlo, Nat.zero_add]
  apply Array.ext
  · simp [natTo16LeBytes, hd2_sz, hd1_sz, hdst]
  · intro i hi1 hi2
    have hi16 : i < 16 := by simp [natTo16LeBytes] at hi2; exact hi2
    rw [hd2_at i (by omega)]
    by_cases h8 : i < 8
    · have hc1 : ¬ (8 ≤ i ∧ i < 8 + 8) := by omega
      have hc2 : 0 ≤ i ∧ i < 0 + 8 := by omega
      simp only [hc1]
      rw [hd1_at i (by omega)]
      simp only [hc2, Nat.sub_zero]
      match i with
      | 0 => rw [← hlo_div 0 (by decide)]; simp [natTo16LeBytes]
      | 1 => rw [← hlo_div 1 (by decide)]; simp [natTo16LeBytes]
      | 2 => rw [← hlo_div 2 (by decide)]; rfl
      | 3 => rw [← hlo_div 3 (by decide)]; rfl
      | 4 => rw [← hlo_div 4 (by decide)]; rfl
      | 5 => rw [← hlo_div 5 (by decide)]; rfl
      | 6 => rw [← hlo_div 6 (by decide)]; rfl
      | 7 => rw [← hlo_div 7 (by decide)]; rfl
      | n + 8 => omega
    · have hc1 : 8 ≤ i ∧ i < 8 + 8 := by omega
      simp only [hc1]
      match i with
      | 8 => rw [← hhi_div 0 (by decide)]; rfl
      | 9 => rw [← hhi_div 1 (by decide)]; rfl
      | 10 => rw [← hhi_div 2 (by decide)]; rfl
      | 11 => rw [← hhi_div 3 (by decide)]; rfl
      | 12 => rw [← hhi_div 4 (by decide)]; rfl
      | 13 => rw [← hhi_div 5 (by decide)]; rfl
      | 14 => rw [← hhi_div 6 (by decide)]; rfl
      | 15 => rw [← hhi_div 7 (by decide)]; rfl
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
      | n + 16 => omega

private theorem poly1305BlocksAcc_short (r a : Nat) (buf : List U8) (hbl : buf.length < 16) :
    poly1305BlocksAcc r a buf =
      if buf.length = 0 then a % p1305
      else ((a + (leBytesToNat buf + 2 ^ (8 * buf.length))) * r) % p1305 := by
  cases buf with
  | nil => simp [poly1305BlocksAcc, poly1305BlocksAccAux]
  | cons b tl =>
    have hle16 : (b :: tl).length ≤ 16 := by omega
    have hdiv : (b :: tl).length / 16 = 0 := by omega
    have hne : (b :: tl).length ≠ 0 := by simp
    rw [ite_eq_right (fun h => absurd h hne)]
    unfold poly1305BlocksAcc
    rw [hdiv]
    change poly1305BlocksAccAux r 0 ((((a + (leBytesToNat ((b :: tl).take 16) + 2 ^ (8 * ((b :: tl).take 16).length))) * r) % p1305)) ((b :: tl).drop 16) = _
    rw [List.take_of_length_le hle16, poly1305BlocksAccAux]
    exact Nat.mod_mod _ _

private theorem poly1305_final_step2
    (h1 : SepHeap) (stackBase : AllocId) (ctx : Context) (dst : OdinSlice U8)
    (fa0 fa1 fa2 s0 s1 : U64) (accVal s : Nat)
    (hall1 : ctxAlloc h1 ctx)
    (hfaAt : fe3At h1 ctx._a fa0 fa1 fa2) (hfaT : TightOut4344 fa0 fa1 fa2)
    (hfaE : eval4344 fa0 fa1 fa2 % p1305 = accVal)
    (hs0_1 : readArrU64LE h1 ctx._s 2 (0 : I64) = .ok s0)
    (hs1_1 : readArrU64LE h1 ctx._s 2 (1 : I64) = .ok s1)
    (hsE : s0.toNat + s1.toNat * 2 ^ 64 = s)
    (hsb1 : h1 stackBase = none) (hdst : dst.size = 16) :
    ∃ h5 : SepHeap,
      (do
        let __alloc_252 ← allocBlock h1 (stackBase + 0) 32
        let tmp : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
        let __hupd_253 ← field_fe_to_bytes __alloc_252 tmp ctx._a
        let lo ← if ((0 : I64) < (0 : I64) || (0 : I64) + (8 : I64) > (32 : I64)) then .ub "unchecked_get_u64le out of bounds" else do let __p ← ptrAdd tmp (0 : I64); readU64LE __hupd_253 __p
        let hi ← if ((8 : I64) < (0 : I64) || (8 : I64) + (8 : I64) > (32 : I64)) then .ub "unchecked_get_u64le out of bounds" else do let __p ← ptrAdd tmp (8 : I64); readU64LE __hupd_253 __p
        let __tup_256 := u64AddCarry lo (← readArrU64LE __hupd_253 ctx._s 2 (0 : I64)) (0 : U64)
        let __tup_257 := u64AddCarry hi (← readArrU64LE __hupd_253 ctx._s 2 (1 : I64)) __tup_256.2
        let __sst_258 ← sliceStoreU64LE dst (0 : I64) __tup_256.1
        let __sst_259 ← sliceStoreU64LE __sst_258 (8 : I64) __tup_257.1
        let __hupd_260 ← reset __hupd_253 ctx
        let __free_261 ← freeBlock __hupd_260 (stackBase + 0)
        pure (__sst_259, __free_261)) =
      .ok (natTo16LeBytes ((accVal + s) % 2 ^ 128), h5) ∧
      ctxSanitized h5 ctx ∧
      ctxFrame ctx h1 h5 := by
  rcases hall1 with ⟨hd1, hr1, ha1, hs1', hb1, hl1, hi1⟩
  have hne_sb : ∀ {p : Ptr} {sz : Nat}, bytesAlloc h1 p sz → stackBase ≠ p.alloc := by
    intro p sz ⟨_, blk, hl, _⟩ heq; rw [heq, hl] at hsb1; cases hsb1
  have hne_sb3 : ∀ {p : Ptr}, fe3Alloc h1 p → stackBase ≠ p.alloc := by
    intro p ⟨_, blk, hl, _⟩ heq; rw [heq, hl] at hsb1; cases hsb1
  have hsb_r := hne_sb3 hr1; have hsb_a := hne_sb3 ha1
  have hsb_s := hne_sb hs1'; have hsb_b := hne_sb hb1
  have hsb_l := hne_sb hl1; have hsb_i := hne_sb hi1
  have halloc2 : allocBlock h1 (stackBase + 0) 32 =
      .ok (fun k => if k = stackBase then some (Array.replicate 32 (0 : U8)) else h1 k) := by
    unfold allocBlock; simp [hsb1]
  let tmp : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  let h2 : SepHeap := fun k => if k = stackBase then some (Array.replicate 32 (0 : U8)) else h1 k
  have h2_other : ∀ k, k ≠ stackBase → h2 k = h1 k := fun k hk => by simp [h2, hk]
  have htmp2 : CryptoVerified.Poly1305Spec.bytes32Alloc h2 tmp :=
    ⟨rfl, Array.replicate 32 (0 : U8), by simp [h2, tmp], by decide⟩
  have hfaAt2 : CryptoVerified.Poly1305Spec.fe3At h2 ctx._a fa0 fa1 fa2 :=
    fe3At_congr (h2_other _ hsb_a.symm).symm hfaAt
  obtain ⟨h3, htb3, htmp3, hfr3, bs, hbs3, heval_bs⟩ :=
    CryptoVerified.Poly1305Proof.fe_to_bytes_spec h2 tmp ctx._a fa0 fa1 fa2 htmp2 hfaAt2 hfaT
  obtain ⟨lo, hi, hlo3, hhi3, hlohi_val⟩ :=
    readU64LE_pair_from_bytes17 h3 tmp bs htmp3 hbs3
  have hs3_eq : h3 ctx._s.alloc = h1 ctx._s.alloc :=
    (hfr3 _ (by simpa [tmp] using hsb_s.symm)).trans (h2_other _ hsb_s.symm)
  have hs0_3 : readArrU64LE h3 ctx._s 2 (0 : I64) = .ok s0 := by
    rw [readArrU64LE_congr hs3_eq, hs0_1]
  have hs1_3 : readArrU64LE h3 ctx._s 2 (1 : I64) = .ok s1 := by
    rw [readArrU64LE_congr hs3_eq, hs1_1]
  have hctx3 : ctxAlloc h3 ctx := by
    have h31 : ∀ k, k ≠ stackBase → h3 k = h1 k := fun k hk =>
      (hfr3 k (by simpa [tmp] using hk)).trans (h2_other k hk)
    exact ⟨hd1,
      fe3Alloc_congr (h31 _ hsb_r.symm).symm hr1, fe3Alloc_congr (h31 _ hsb_a.symm).symm ha1,
      bytesAlloc_congr (h31 _ hsb_s.symm).symm hs1', bytesAlloc_congr (h31 _ hsb_b.symm).symm hb1,
      bytesAlloc_congr (h31 _ hsb_l.symm).symm hl1, bytesAlloc_congr (h31 _ hsb_i.symm).symm hi1⟩
  obtain ⟨h4, hres4, hsan4, hfr4⟩ := poly1305_reset_spec h3 ctx hctx3
  have htmp4 : bytesAlloc h4 tmp 32 :=
    bytesAlloc_congr (hfr4 _ (by simpa [tmp] using hsb_r) (by simpa [tmp] using hsb_a)
      (by simpa [tmp] using hsb_s) (by simpa [tmp] using hsb_b)
      (by simpa [tmp] using hsb_l) (by simpa [tmp] using hsb_i)).symm htmp3
  rcases htmp4 with ⟨_, blkT, hlT, _⟩
  have hlT' : h4 stackBase = some blkT := by simpa [tmp] using hlT
  have hfree5 : freeBlock h4 (stackBase + 0) = .ok (fun k => if k = stackBase then none else h4 k) := by
    unfold freeBlock; simp [hlT']
  let h5 : SepHeap := fun k => if k = stackBase then none else h4 k
  have h5_other : ∀ k, k ≠ stackBase → h5 k = h4 k := fun k hk => by simp [h5, hk]
  have hptr0 : ptrAdd { alloc := stackBase + 0, offset := (0 : I64) } (0 : I64) = .ok tmp := by
    unfold ptrAdd; simp [tmp, i64MinInt, i64MaxInt]
  have hptr8 : ptrAdd { alloc := stackBase + 0, offset := (0 : I64) } (8 : I64) = .ok { alloc := tmp.alloc, offset := (8 : I64) } := by
    unfold ptrAdd; simp [tmp, i64MinInt, i64MaxInt]
  let t1 := u64AddCarry lo s0 (0 : U64)
  let t2 := u64AddCarry hi s1 t1.2
  have hstore := sliceStoreU64LE_pair_eq_natTo16LeBytes dst t1.1 t2.1 hdst
  have htag_val : t1.1.toNat + t2.1.toNat * 2 ^ 64 = (accVal + s) % 2 ^ 128 := by
    rw [u64AddCarry_128_spec lo hi s0 s1, hlohi_val, hsE, heval_bs]
    have hfaE' : CryptoVerified.Poly1305Spec.eval4344 fa0 fa1 fa2 % CryptoVerified.Poly1305Spec.p1305 = accVal := hfaE
    rw [hfaE', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  refine ⟨h5, ?_, ?_, ?_⟩
  · dsimp only
    rw [halloc2, bind_ok, fe_to_bytes_eq, htb3, bind_ok]
    simp only [show ((0 : I64) < (0 : I64) || (0 : I64) + (8 : I64) > (32 : I64)) = false by decide,
      show ((8 : I64) < (0 : I64) || (8 : I64) + (8 : I64) > (32 : I64)) = false by decide,
      Bool.false_eq_true, ↓reduceIte, hptr0, hptr8, bind_ok, hlo3, hhi3, hs0_3, hs1_3]
    have hst_bind : ((sliceStoreU64LE dst (0 : I64) t1.1) >>= fun d1 => sliceStoreU64LE d1 (8 : I64) t2.1) =
        .ok (natTo16LeBytes ((accVal + s) % 2 ^ 128)) := by
      rw [← htag_val]; exact hstore
    have hba : ∀ {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ),
        (x >>= fun a => f a >>= g) = ((x >>= f) >>= g) := fun x f g => by cases x <;> rfl
    change (sliceStoreU64LE dst (0 : I64) t1.1 >>= fun d1 =>
      sliceStoreU64LE d1 (8 : I64) t2.1 >>= fun d2 =>
      reset h3 ctx >>= fun hr => freeBlock hr (stackBase + 0) >>= fun hf => pure (d2, hf)) = _
    rw [hba, hst_bind, bind_ok, hres4, bind_ok, hfree5, bind_ok]
    rfl
  · rcases hsan4 with ⟨⟨hd4, hr4, ha4, hs4, hb4, hl4, hi4⟩, hzr, hza, hzs, hzb, hri4⟩
    exact ⟨⟨hd4,
      fe3Alloc_congr (h5_other _ hsb_r.symm).symm hr4, fe3Alloc_congr (h5_other _ hsb_a.symm).symm ha4,
      bytesAlloc_congr (h5_other _ hsb_s.symm).symm hs4, bytesAlloc_congr (h5_other _ hsb_b.symm).symm hb4,
      bytesAlloc_congr (h5_other _ hsb_l.symm).symm hl4, bytesAlloc_congr (h5_other _ hsb_i.symm).symm hi4⟩,
      allZeroBytes_congr (h5_other _ hsb_r.symm).symm hzr,
      allZeroBytes_congr (h5_other _ hsb_a.symm).symm hza,
      allZeroBytes_congr (h5_other _ hsb_s.symm).symm hzs,
      allZeroBytes_congr (h5_other _ hsb_b.symm).symm hzb,
      by rw [readBoolByte_congr (h5_other _ hsb_i.symm)]; exact hri4⟩
  · intro k kr ka ks kb kl ki
    by_cases hks : k = stackBase
    · subst hks; simp [h5, hsb1]
    · rw [h5_other k hks, hfr4 k kr ka ks kb kl ki, hfr3 k (by simpa [tmp] using hks), h2_other k hks]

theorem poly1305_final_spec
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (ctx : Context)
    (dst : OdinSlice U8) (r s acc : Nat) (buf : List U8)
    (hstate : ctxState h ctx r s acc buf)
    (hfresh : stackFresh h stackBase 1)
    (hdst : dst.size = 16)
    (hfuel : 16 < fuel) :
    ∃ (dst' : OdinSlice U8) (h' : SepHeap),
      final fuel h stackBase ctx dst = .ok (dst', h') ∧
      dst' = natTo16LeBytes ((poly1305BlocksAcc r acc buf + s) % 2 ^ 128) ∧
      ctxSanitized h' ctx ∧
      ctxFrame ctx h h' := by
  have hsb0 : h stackBase = none := by simpa using hfresh 0 (by omega)
  rcases hstate with ⟨⟨hd, hrA, haA, hsA, hbA, hlA, hiA⟩, hinit,
    ⟨r0, r1, r2, hrAt, hrT, hrE⟩, ⟨a0, a1, a2, haAt, haT, haE⟩,
    ⟨s0, s1, hs0, hs1, hsE⟩, hbl, hrl, hbuf⟩
  rcases hd with ⟨hra, hrs, hrb, hrl_d, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl_d, hbi, hli⟩
  have hne_sb : ∀ {p : Ptr} {sz : Nat}, bytesAlloc h p sz → stackBase ≠ p.alloc := by
    intro p sz ⟨_, blk, hl, _⟩ heq; rw [heq, hl] at hsb0; cases hsb0
  have hne_sb3 : ∀ {p : Ptr}, fe3Alloc h p → stackBase ≠ p.alloc := by
    intro p ⟨_, blk, hl, _⟩ heq; rw [heq, hl] at hsb0; cases hsb0
  have hsb_a := hne_sb3 haA; have hsb_b := hne_sb hbA
  have hlen_dst : sliceLen dst = .ok (16 : I64) := by
    unfold sliceLen i64MaxInt; simp [hdst]
  have hblI : (Int64.ofInt (buf.length : Int)).toInt = (buf.length : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  unfold final
  dsimp only
  rw [hinit, bind_ok]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlen_dst, bind_ok, beq_self_eq_true, hrl]
  by_cases hbuf0 : buf.length = 0
  · have hnil : buf = [] := List.eq_nil_of_length_eq_zero hbuf0
    subst hnil
    have hc : ¬ (Int64.ofInt (([] : List U8).length : Int) > (0 : I64)) := by decide
    simp only [hc, ↓reduceIte]
    have hall0 : ctxAlloc h ctx :=
      ⟨⟨hra, hrs, hrb, hrl_d, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl_d, hbi, hli⟩,
        hrA, haA, hsA, hbA, hlA, hiA⟩
    obtain ⟨h5, hstep2, hsan5, hfr5⟩ := poly1305_final_step2 h stackBase ctx dst a0 a1 a2 s0 s1
      (poly1305BlocksAcc r acc []) s hall0 haAt haT
      (by rw [poly1305BlocksAcc_short r acc [] (by decide)]; simp [haE]) hs0 hs1 hsE hsb0 hdst
    exact ⟨natTo16LeBytes ((poly1305BlocksAcc r acc [] + s) % 2 ^ 128), h5, hstep2, rfl, hsan5, hfr5⟩
  · have hc : Int64.ofInt (buf.length : Int) > (0 : I64) := by
      apply Int64.lt_iff_toInt_lt.mpr; rw [hblI]; change (0 : Int) < _; omega
    simp only [hc, ↓reduceIte]
    obtain ⟨h_a, hwa, hbAa, hba_mid, hba_other, hfra⟩ := writeArrByte_16_spec (1 : U8) hbA hbl
    rw [hwa, bind_ok]
    have hrl_a : readI64LE h_a ctx._leftover = .ok (Int64.ofInt (buf.length : Int)) := by
      rw [readI64LE_congr (hfra _ hbl_d.symm), hrl]
    rw [hrl_a, bind_ok]
    have hsucc : Int64.ofInt (buf.length : Int) + (1 : I64) = Int64.ofInt ((buf.length + 1 : Nat) : Int) := by
      apply Int64.toInt_inj.mp
      have hs1I : (Int64.ofInt ((buf.length + 1 : Nat) : Int)).toInt = ((buf.length + 1 : Nat) : Int) :=
        int64_toInt_ofInt_of_range (by omega) (by omega)
      rw [hs1I, Int64.toInt_add, hblI]; change Int.bmod ((buf.length : Int) + 1) (2 ^ 64) = _
      have hmod : ((buf.length : Int) + 1) % ((2 ^ 64 : Nat) : Int) = (buf.length : Int) + 1 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.bmod, hmod]
      split <;> omega
    rw [hsucc]
    obtain ⟨h_b, i', hloop, hbAb, hpres_b, hzero_b, hfrb⟩ :=
      final_zero_loop_spec (16 - (buf.length + 1)) fuel (buf.length + 1) h_a ctx dst rfl (by omega) (by omega) hbAa
    rw [hloop, bind_ok]
    dsimp only
    obtain ⟨blk, hblk_sz, hrd, hblk_at⟩ := readBytesSlice_16_spec hbAb
    rw [hrd, bind_ok]
    have hfr_ab : ∀ k, k ≠ ctx._buffer.alloc → h_b k = h k := fun k hk => (hfrb k hk).trans (hfra k hk)
    have hfresh_b : stackFresh h_b (stackBase + 0) 1 := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have : (stackBase : AllocId) + 0 + 0 = stackBase := rfl
      rw [this, hfr_ab stackBase hsb_b]; exact hsb0
    obtain ⟨h_c, hblks, haAc, haOutc, hfrc⟩ :=
      poly1305_blocks_core_spec fuel h_b (stackBase + 0) ctx blk true a0 a1 a2 r0 r1 r2 r acc
        hra (fe3Alloc_congr (hfr_ab _ hrb).symm hrA) (fe3Alloc_congr (hfr_ab _ hab).symm haA)
        (fe3At_congr (hfr_ab _ hrb).symm hrAt) hrT hrE
        (fe3At_congr (hfr_ab _ hab).symm haAt) haT haE
        hfresh_b (by omega) (by rw [hblk_sz]; omega)
    rw [hblks, bind_ok]
    have hblk_val : leBytesToNat blk.toList = leBytesToNat buf + 2 ^ (8 * buf.length) := by
      apply leBytesToNat_padded_block buf blk hbl hblk_sz
      · intro i hi
        have h1 := hblk_at i (by omega)
        rw [hpres_b i (by omega), hba_other i (by omega) (by omega), hbuf i hi] at h1
        exact (Result.ok.inj h1).symm
      · have h1 := hblk_at buf.length hbl
        rw [hpres_b buf.length (by omega), hba_mid] at h1
        exact (Result.ok.inj h1).symm
      · intro i hi1 hi2
        have h1 := hblk_at i hi2
        rw [hzero_b i (by omega) hi2] at h1
        exact (Result.ok.inj h1).symm
    have hfr_ac : ∀ k, k ≠ ctx._a.alloc → k ≠ ctx._buffer.alloc → h_c k = h k :=
      fun k ka kb => (hfrc k ka).trans (hfr_ab k kb)
    rcases haOutc with ⟨fa0, fa1, fa2, hfaAt, hfaT, hfaE⟩
    have hfaE_final : eval4344 fa0 fa1 fa2 % p1305 = poly1305BlocksAcc r acc buf := by
      rw [hfaE, poly1305BlocksAcc_short r acc buf hbl]
      simp only [hbuf0, ↓reduceIte, hblk_sz, show (16 : Nat) / 16 = 1 by decide]
      unfold poly1305FullBlocksAcc
      have hnl : ¬ (blk.toList.length < 16) := by simp [hblk_sz]
      simp only [hnl, ↓reduceIte, List.take_of_length_le (by simp [hblk_sz] : blk.toList.length ≤ 16),
        Nat.zero_mul, Nat.add_zero, hblk_val, poly1305FullBlocksAcc, Nat.mod_mod]
    have hall_c : ctxAlloc h_c ctx :=
      ⟨⟨hra, hrs, hrb, hrl_d, hri, has, hab, hal, hai, hsb, hsl, hsi, hbl_d, hbi, hli⟩,
        fe3Alloc_congr (hfr_ac _ hra hrb).symm hrA, haAc,
        bytesAlloc_congr (hfr_ac _ has.symm hsb).symm hsA,
        bytesAlloc_congr (hfrc _ hab.symm).symm hbAb,
        bytesAlloc_congr (hfr_ac _ hal.symm hbl_d.symm).symm hlA,
        bytesAlloc_congr (hfr_ac _ hai.symm hbi.symm).symm hiA⟩
    obtain ⟨h5, hstep2, hsan5, hfr5⟩ := poly1305_final_step2 h_c stackBase ctx dst fa0 fa1 fa2 s0 s1
      (poly1305BlocksAcc r acc buf) s hall_c hfaAt hfaT hfaE_final
      (by rw [readArrU64LE_congr (hfr_ac _ has.symm hsb)]; exact hs0)
      (by rw [readArrU64LE_congr (hfr_ac _ has.symm hsb)]; exact hs1) hsE
      (by rw [hfr_ac stackBase hsb_a hsb_b]; exact hsb0) hdst
    exact ⟨natTo16LeBytes ((poly1305BlocksAcc r acc buf + s) % 2 ^ 128), h5, hstep2, rfl, hsan5,
      ctxFrame_trans (fun k _ ka _ kb _ _ => hfr_ac k ka kb) hfr5⟩

-- ============================================================================
-- 8. Verified `poly1305.sum` and `poly1305.verify`
-- ============================================================================

private theorem poly1305BlocksAcc_eq_full_rem (r a : Nat) (bs : List U8) :
    poly1305BlocksAcc r a bs =
      poly1305BlocksAcc r
        (poly1305FullBlocksAcc r 1 (bs.length / 16) a (bs.take (16 * (bs.length / 16))))
        (bs.drop (16 * (bs.length / 16))) := by
  generalize hk : bs.length / 16 = k
  induction k generalizing a bs with
  | zero =>
    have hlt : bs.length < 16 := by omega
    simp only [Nat.mul_zero, List.drop_zero, poly1305FullBlocksAcc]
    cases bs with
    | nil => simp [poly1305BlocksAcc, poly1305BlocksAccAux]
    | cons b tl =>
      rw [poly1305BlocksAcc_short r a (b :: tl) hlt, poly1305BlocksAcc_short r (a % p1305) (b :: tl) hlt]
      simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      symm
      rw [Nat.mul_mod, Nat.add_mod (a % p1305), Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
  | succ k' ih =>
    have hge16 : 16 ≤ bs.length := by omega
    cases bs with
    | nil => simp at hge16
    | cons b tl =>
      let l := b :: tl
      have hl_len : l.length ≥ 16 := hge16
      have htake16 : (l.take (16 * (k' + 1))).take 16 = l.take 16 := by
        rw [List.take_take, show min 16 (16 * (k' + 1)) = 16 by omega]
      have hdrop16 : (l.take (16 * (k' + 1))).drop 16 = (l.drop 16).take (16 * k') := by
        rw [List.drop_take, show 16 * (k' + 1) - 16 = 16 * k' by omega]
      have hfull_step :
          poly1305FullBlocksAcc r 1 (k' + 1) a (l.take (16 * (k' + 1))) =
          poly1305FullBlocksAcc r 1 k'
            (((a + (leBytesToNat (l.take 16) + 2 ^ 128)) * r) % p1305) ((l.drop 16).take (16 * k')) := by
        rw [poly1305FullBlocksAcc]
        have hnl : ¬ ((l.take (16 * (k' + 1))).length < 16) := by simp; omega
        simp only [hnl, ↓reduceIte, htake16, hdrop16, Nat.one_mul]
      have hdrop_all : l.drop (16 * (k' + 1)) = (l.drop 16).drop (16 * k') := by
        rw [List.drop_drop, show 16 + 16 * k' = 16 * (k' + 1) by omega]
      have hdl_eq : (l.drop 16).length / 16 = k' := by
        have hlen_l : l.length = (b :: tl).length := rfl
        have hdrop_len : (l.drop 16).length = l.length - 16 := List.length_drop
        rw [hdrop_len, hlen_l]; omega
      have hlhs : poly1305BlocksAcc r a l =
          poly1305BlocksAcc r (((a + (leBytesToNat (l.take 16) + 2 ^ 128)) * r) % p1305) (l.drop 16) := by
        unfold poly1305BlocksAcc
        rw [show l.length / 16 = k' + 1 from hk]
        rw [poly1305BlocksAccAux]
        have htlen : (l.take 16).length = 16 := by
          rw [List.length_take]; have : l.length = (b :: tl).length := rfl; omega
        rw [htlen, hdl_eq]
      rw [hlhs, hfull_step, hdrop_all]
      exact ih _ (l.drop 16) hdl_eq

private theorem compareBytesCTAux_eq_zero_iff (a b : Array U8) (offA offB n : Nat)
    (ha : offA + n ≤ a.size) (hb : offB + n ≤ b.size) (k : Nat) (hk : k ≤ n) (acc : U8) :
    compareBytesCTAux a b offA offB ha hb k hk acc = (0 : U8) ↔
      (acc = (0 : U8) ∧ ∀ j : Nat, n - k ≤ j → (hj2 : j < n) →
        a[offA + j]'(by omega) = b[offB + j]'(by omega)) := by
  induction k generalizing acc with
  | zero =>
    simp [compareBytesCTAux]
    intro _ j hj1 hj2; omega
  | succ m ih =>
    unfold compareBytesCTAux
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

private theorem compareHeapSliceCT_16_spec (h : SepHeap) (p : Ptr) (expected tag : OdinSlice U8)
    (hp : bytesAlloc h p 16) (hexp_sz : expected.size = 16)
    (hat : ∀ i : Nat, (hi : i < 16) → readArrByte h p 16 (Int64.ofInt i) = .ok (expected[i]'(by omega))) :
    compareHeapSliceCT h p 16 tag = .ok (if tag = expected then (1 : I64) else (0 : I64)) := by
  rcases hp with ⟨hpo_eq, blk, hl, hs⟩
  have hpo : p.offset.toInt = 0 := by rw [hpo_eq]; rfl
  have hblk_eq : ∀ i (hi : i < 16), blk[i]'(by omega) = expected[i]'(by omega) := by
    intro i hi
    have h1 := hat i hi
    rw [readArrByte_of_lookup hpo_eq hl hi hs (by decide)] at h1
    exact Result.ok.inj h1
  unfold compareHeapSliceCT
  simp only [hl, hpo, show ¬ ((0 : Int) < 0) by decide, show (0 : Int).toNat = 0 by decide,
    Nat.zero_add, hs, ↓reduceIte, ↓reduceDIte]
  by_cases htsz : 16 = tag.size
  · simp only [htsz, ↓reduceDIte]
    apply congrArg Result.ok
    have hiff := compareBytesCTAux_eq_zero_iff blk tag 0 0 tag.size (by omega) (by omega) tag.size (Nat.le_refl tag.size) (0 : U8)
    by_cases heq : tag = expected
    · subst heq
      have h0 : compareBytesCTAux blk tag 0 0 (by omega) (by omega) tag.size (Nat.le_refl tag.size) (0 : U8) = (0 : U8) := by
        rw [hiff]; refine ⟨rfl, fun j _ hj2 => ?_⟩
        simp only [Nat.zero_add]; exact hblk_eq j (by omega)
      have h0' : (compareBytesCTAux blk tag 0 0 (by omega) (by omega) tag.size (Nat.le_refl tag.size) (0 : U8) == (0 : U8)) = true := by
        rw [h0]; rfl
      simp only [h0', ↓reduceIte]
    · have hne0 : compareBytesCTAux blk tag 0 0 (by omega) (by omega) tag.size (Nat.le_refl tag.size) (0 : U8) ≠ (0 : U8) := by
        intro h0; rw [hiff] at h0; apply heq
        apply Array.ext
        · omega
        · intro i hi1 hi2
          have := h0.2 i (by omega) (by omega)
          simp only [Nat.zero_add] at this
          rw [← this, hblk_eq i (by omega)]
      have hbeq : (compareBytesCTAux blk tag 0 0 (by omega) (by omega) tag.size (Nat.le_refl tag.size) (0 : U8) == (0 : U8)) = false :=
        beq_false_of_ne hne0
      simp only [heq, hbeq, Bool.false_eq_true, ↓reduceIte]
  · simp only [htsz, ↓reduceDIte]
    have hne : tag ≠ expected := by intro heq; subst heq; exact htsz hexp_sz.symm
    simp [hne]

private theorem alloc_ctx6 (h : SepHeap) (sb : AllocId) (hfresh : stackFresh h sb 6) :
    let ctx : Context :=
      { _r := { alloc := sb + 0, offset := (0 : I64) },
        _a := { alloc := sb + 1, offset := (0 : I64) },
        _s := { alloc := sb + 2, offset := (0 : I64) },
        _buffer := { alloc := sb + 3, offset := (0 : I64) },
        _leftover := { alloc := sb + 4, offset := (0 : I64) },
        _is_initialized := { alloc := sb + 5, offset := (0 : I64) } }
    ∃ h1 : SepHeap,
      (do
        let h ← allocBlock h (sb + 0) 24
        let h ← allocBlock h (sb + 1) 24
        let h ← allocBlock h (sb + 2) 16
        let h ← allocBlock h (sb + 3) 16
        let h ← allocBlock h (sb + 4) 8
        allocBlock h (sb + 5) 1) = .ok h1 ∧
      ctxAlloc h1 ctx ∧
      (∀ k : AllocId, k ≠ sb + 0 → k ≠ sb + 1 → k ≠ sb + 2 → k ≠ sb + 3 → k ≠ sb + 4 → k ≠ sb + 5 →
        h1 k = h k) := by
  intro ctx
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
  refine ⟨h5, by rw [ha0, bind_ok, ha1, bind_ok, ha2, bind_ok, ha3, bind_ok, ha4, bind_ok, ha5], ?_, ?_⟩
  · refine ⟨⟨allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide),
      allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide),
      allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide),
      allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide),
      allocId_add_ne (by decide), allocId_add_ne (by decide), allocId_add_ne (by decide)⟩,
      ⟨rfl, Array.replicate 24 0, by simp [h5, h4, h3, h2, h1, h0, ctx], by decide⟩,
      ⟨rfl, Array.replicate 24 0, by simp [h5, h4, h3, h2, h1, ctx, allocId_add_ne (by decide : 1 ≠ 2),
        allocId_add_ne (by decide : 1 ≠ 3), allocId_add_ne (by decide : 1 ≠ 4),
        allocId_add_ne (by decide : 1 ≠ 5)], by decide⟩,
      ⟨rfl, Array.replicate 16 0, by simp [h5, h4, h3, h2, ctx, allocId_add_ne (by decide : 2 ≠ 3),
        allocId_add_ne (by decide : 2 ≠ 4), allocId_add_ne (by decide : 2 ≠ 5)], by decide⟩,
      ⟨rfl, Array.replicate 16 0, by simp [h5, h4, h3, ctx, allocId_add_ne (by decide : 3 ≠ 4),
        allocId_add_ne (by decide : 3 ≠ 5)], by decide⟩,
      ⟨rfl, Array.replicate 8 0, by simp [h5, h4, ctx, allocId_add_ne (by decide : 4 ≠ 5)], by decide⟩,
      ⟨rfl, Array.replicate 1 0, by simp [h5, ctx], by decide⟩⟩
  · intro k h0' h1' h2' h3' h4' h5'
    simp only [h5, h4, h3, h2, h1, h0, h5', h4', h3', h2', h1', h0', ↓reduceIte]

private theorem free_ctx6 (h hOrig : SepHeap) (sb : AllocId)
    (hfresh : stackFresh hOrig sb 6)
    (hall : ctxAlloc h
      { _r := { alloc := sb + 0, offset := (0 : I64) },
        _a := { alloc := sb + 1, offset := (0 : I64) },
        _s := { alloc := sb + 2, offset := (0 : I64) },
        _buffer := { alloc := sb + 3, offset := (0 : I64) },
        _leftover := { alloc := sb + 4, offset := (0 : I64) },
        _is_initialized := { alloc := sb + 5, offset := (0 : I64) } })
    (hfr : ∀ k : AllocId, k ≠ sb + 0 → k ≠ sb + 1 → k ≠ sb + 2 → k ≠ sb + 3 → k ≠ sb + 4 → k ≠ sb + 5 →
      h k = hOrig k) :
    (do
      let h ← freeBlock h (sb + 5)
      let h ← freeBlock h (sb + 4)
      let h ← freeBlock h (sb + 3)
      let h ← freeBlock h (sb + 2)
      let h ← freeBlock h (sb + 1)
      freeBlock h (sb + 0)) = .ok hOrig := by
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
    have : h5 (sb + 4) = some b4 := by
      simp only [h5, allocId_add_ne (by decide : 4 ≠ 5), ↓reduceIte, hl4]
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

theorem poly1305_sum_spec
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (dst msg key : OdinSlice U8)
    (hfresh : stackFresh h stackBase 7)
    (hdst : dst.size = 16) (hkey : key.size = 32)
    (hsmall : msg.size < 2 ^ 63)
    (hfuel : msg.size / 16 + 1 < fuel ∧ 16 < fuel) :
    sum fuel h stackBase dst msg key = .ok (poly1305MacBytes key msg, h) := by
  unfold sum
  dsimp only
  let ctx : Context :=
    { _r := { alloc := stackBase + 0, offset := (0 : I64) },
      _a := { alloc := stackBase + 1, offset := (0 : I64) },
      _s := { alloc := stackBase + 2, offset := (0 : I64) },
      _buffer := { alloc := stackBase + 3, offset := (0 : I64) },
      _leftover := { alloc := stackBase + 4, offset := (0 : I64) },
      _is_initialized := { alloc := stackBase + 5, offset := (0 : I64) } }
  obtain ⟨h1, halloc, hctx1, hfr1⟩ := alloc_ctx6 h stackBase (fun i hi => hfresh i (by omega))
  have hsb6 : ∀ (i : Nat), i < 1 → (stackBase : AllocId) + 6 + i = stackBase + 6 := fun i hi => by
    have hi0 : i = 0 := by omega
    rw [hi0]
  have hfresh1 : stackFresh h1 (stackBase + 6) 1 := by
    intro i hi; rw [hsb6 i hi, hfr1 _ (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
      (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))]
    exact hfresh 6 (by omega)
  obtain ⟨h2, hinit2, hst2, hfr2⟩ := poly1305_init_spec h1 (stackBase + 6) ctx key hctx1 hfresh1 hkey
  have hfresh2 : stackFresh h2 (stackBase + 6) 1 := by
    intro i hi; rw [hsb6 i hi, hfr2 _ (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
      (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))]
    simpa [hsb6 0 (by decide)] using hfresh1 0 (by decide)
  obtain ⟨h3, hupd3, hst3, hfr3⟩ := poly1305_update_spec fuel h2 (stackBase + 6) ctx msg
    (keyClampR key) (keyPadS key) 0 [] hst2 hfresh2 hsmall hfuel.1
  have hfresh3 : stackFresh h3 (stackBase + 6) 1 := by
    intro i hi; rw [hsb6 i hi, hfr3 _ (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
      (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))]
    simpa [hsb6 0 (by decide)] using hfresh2 0 (by decide)
  obtain ⟨dst', h4, hfin4, hdst', hsan4, hfr4⟩ := poly1305_final_spec fuel h3 (stackBase + 6) ctx dst
    (keyClampR key) (keyPadS key) _ _ hst3 hfresh3 hdst hfuel.2
  have hdst_eq : dst' = poly1305MacBytes key msg := by
    rw [hdst']
    unfold poly1305MacBytes poly1305MacNat
    congr 1; congr 1
    simp only [List.nil_append, Array.length_toList]
    have hl := poly1305BlocksAcc_eq_full_rem (keyClampR key) 0 msg.toList
    simp only [Array.length_toList] at hl
    rw [← hl]
  have hfr_all : ∀ k : AllocId, k ≠ stackBase + 0 → k ≠ stackBase + 1 → k ≠ stackBase + 2 →
      k ≠ stackBase + 3 → k ≠ stackBase + 4 → k ≠ stackBase + 5 → h4 k = h k :=
    fun k h0 h1' h2' h3' h4' h5' =>
      (hfr4 k h0 h1' h2' h3' h4' h5').trans
      ((hfr3 k h0 h1' h2' h3' h4' h5').trans
      ((hfr2 k h0 h1' h2' h3' h4' h5').trans (hfr1 k h0 h1' h2' h3' h4' h5')))
  have hfree := free_ctx6 h4 h stackBase (fun i hi => hfresh i (by omega)) hsan4.1 hfr_all
  have halloc_k : ∀ {α : Type} (k : SepHeap → Result α),
      (allocBlock h (stackBase + 0) 24 >>= fun a0 =>
       allocBlock a0 (stackBase + 1) 24 >>= fun a1 =>
       allocBlock a1 (stackBase + 2) 16 >>= fun a2 =>
       allocBlock a2 (stackBase + 3) 16 >>= fun a3 =>
       allocBlock a3 (stackBase + 4) 8 >>= fun a4 =>
       allocBlock a4 (stackBase + 5) 1 >>= fun a5 => k a5) = k h1 := by
    intro α k
    have hba : ∀ {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ),
        ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := fun x f g => by cases x <;> rfl
    have := congrArg (fun r => r >>= k) halloc
    simpa only [hba, bind_ok] using this
  have hfree_k : ∀ {α : Type} (k : SepHeap → Result α),
      (freeBlock h4 (stackBase + 5) >>= fun f5 =>
       freeBlock f5 (stackBase + 4) >>= fun f4 =>
       freeBlock f4 (stackBase + 3) >>= fun f3 =>
       freeBlock f3 (stackBase + 2) >>= fun f2 =>
       freeBlock f2 (stackBase + 1) >>= fun f1 =>
       freeBlock f1 (stackBase + 0) >>= fun f0 => k f0) = k h := by
    intro α k
    have hba : ∀ {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ),
        ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := fun x f g => by cases x <;> rfl
    have := congrArg (fun r => r >>= k) hfree
    simpa only [hba, bind_ok] using this
  change (allocBlock h (stackBase + 0) 24 >>= fun a0 =>
    allocBlock a0 (stackBase + 1) 24 >>= fun a1 =>
    allocBlock a1 (stackBase + 2) 16 >>= fun a2 =>
    allocBlock a2 (stackBase + 3) 16 >>= fun a3 =>
    allocBlock a3 (stackBase + 4) 8 >>= fun a4 =>
    allocBlock a4 (stackBase + 5) 1 >>= fun a5 =>
    init a5 (stackBase + 6) ctx key >>= fun b2 =>
    update fuel b2 (stackBase + 6) ctx msg >>= fun b3 =>
    final fuel b3 (stackBase + 6) ctx dst >>= fun p4 =>
    freeBlock p4.2 (stackBase + 5) >>= fun f5 =>
    freeBlock f5 (stackBase + 4) >>= fun f4 =>
    freeBlock f4 (stackBase + 3) >>= fun f3 =>
    freeBlock f3 (stackBase + 2) >>= fun f2 =>
    freeBlock f2 (stackBase + 1) >>= fun f1 =>
    freeBlock f1 (stackBase + 0) >>= fun f0 =>
    pure (p4.1, f0)) = _
  rw [halloc_k, hinit2, bind_ok, hupd3, bind_ok, hfin4, bind_ok]
  dsimp only
  rw [hfree_k, hdst_eq]
  rfl

theorem poly1305_verify_spec
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (tag msg key : OdinSlice U8)
    (hfresh : stackFresh h stackBase 8)
    (hkey : key.size = 32)
    (hsmall : msg.size < 2 ^ 63)
    (hfuel : msg.size / 16 + 1 < fuel ∧ 16 < fuel) :
    verify fuel h stackBase tag msg key = .ok (decide (tag = poly1305MacBytes key msg), h) := by
  unfold verify
  dsimp only
  let ctx : Context :=
    { _r := { alloc := stackBase + 0, offset := (0 : I64) },
      _a := { alloc := stackBase + 1, offset := (0 : I64) },
      _s := { alloc := stackBase + 2, offset := (0 : I64) },
      _buffer := { alloc := stackBase + 3, offset := (0 : I64) },
      _leftover := { alloc := stackBase + 4, offset := (0 : I64) },
      _is_initialized := { alloc := stackBase + 5, offset := (0 : I64) } }
  let dtag : Ptr := { alloc := stackBase + 6, offset := (0 : I64) }
  obtain ⟨h1, halloc, hctx1, hfr1⟩ := alloc_ctx6 h stackBase (fun i hi => hfresh i (by omega))
  have hf6 : h1 (stackBase + 6) = none := by
    rw [hfr1 _ (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
      (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))]
    exact hfresh 6 (by omega)
  let h1b : SepHeap := fun k => if k = stackBase + 6 then some (Array.replicate 16 0) else h1 k
  have ha6 : allocBlock h1 (stackBase + 6) 16 = .ok h1b := by unfold allocBlock; rw [hf6]
  have h1b_other : ∀ k, k ≠ stackBase + 6 → h1b k = h1 k := fun k hk => by simp [h1b, hk]
  have hctx1b : ctxAlloc h1b ctx := by
    rcases hctx1 with ⟨hd, hr, ha, hs, hb, hl, hi⟩
    exact ⟨hd,
      fe3Alloc_congr (h1b_other _ (allocId_add_ne (by decide))).symm hr,
      fe3Alloc_congr (h1b_other _ (allocId_add_ne (by decide))).symm ha,
      bytesAlloc_congr (h1b_other _ (allocId_add_ne (by decide))).symm hs,
      bytesAlloc_congr (h1b_other _ (allocId_add_ne (by decide))).symm hb,
      bytesAlloc_congr (h1b_other _ (allocId_add_ne (by decide))).symm hl,
      bytesAlloc_congr (h1b_other _ (allocId_add_ne (by decide))).symm hi⟩
  have hsb7 : ∀ (i : Nat), i < 1 → (stackBase : AllocId) + 7 + i = stackBase + 7 := fun i hi => by
    have hi0 : i = 0 := by omega
    rw [hi0]
  have hfresh1b : stackFresh h1b (stackBase + 7) 1 := by
    intro i hi; rw [hsb7 i hi, h1b_other _ (allocId_add_ne (by decide)),
      hfr1 _ (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
        (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))]
    exact hfresh 7 (by omega)
  obtain ⟨h2, hinit2, hst2, hfr2⟩ := poly1305_init_spec h1b (stackBase + 7) ctx key hctx1b hfresh1b hkey
  have hfresh2 : stackFresh h2 (stackBase + 7) 1 := by
    intro i hi; rw [hsb7 i hi, hfr2 _ (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
      (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))]
    simpa [hsb7 0 (by decide)] using hfresh1b 0 (by decide)
  obtain ⟨h3, hupd3, hst3, hfr3⟩ := poly1305_update_spec fuel h2 (stackBase + 7) ctx msg
    (keyClampR key) (keyPadS key) 0 [] hst2 hfresh2 hsmall hfuel.1
  have hfresh3 : stackFresh h3 (stackBase + 7) 1 := by
    intro i hi; rw [hsb7 i hi, hfr3 _ (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
      (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))]
    simpa [hsb7 0 (by decide)] using hfresh2 0 (by decide)
  have hdtag3 : bytesAlloc h3 dtag 16 := by
    have heq : h3 dtag.alloc = h1b dtag.alloc :=
      (hfr3 _ (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
        (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))).trans
      (hfr2 _ (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
        (allocId_add_ne (by decide)) (allocId_add_ne (by decide)) (allocId_add_ne (by decide)))
    exact ⟨rfl, Array.replicate 16 0, by rw [heq]; simp [h1b, dtag], by decide⟩
  obtain ⟨initBuf, hinitBuf_sz, hrd_dtag, _⟩ := readBytesSlice_16_spec hdtag3
  obtain ⟨dst', h4, hfin4, hdst', hsan4, hfr4⟩ := poly1305_final_spec fuel h3 (stackBase + 7) ctx initBuf
    (keyClampR key) (keyPadS key) _ _ hst3 hfresh3 hinitBuf_sz hfuel.2
  have hdst_eq : dst' = poly1305MacBytes key msg := by
    rw [hdst']
    unfold poly1305MacBytes poly1305MacNat
    congr 1; congr 1
    simp only [List.nil_append, Array.length_toList]
    have hl := poly1305BlocksAcc_eq_full_rem (keyClampR key) 0 msg.toList
    simp only [Array.length_toList] at hl
    rw [← hl]
  have hdtag4 : bytesAlloc h4 dtag 16 :=
    bytesAlloc_congr (hfr4 _ (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
      (allocId_add_ne (by decide)) (allocId_add_ne (by decide))
      (allocId_add_ne (by decide)) (allocId_add_ne (by decide))).symm hdtag3
  obtain ⟨h5, hw5, hdtag5, _, hdtag5_at, hfr5⟩ := writeBytesSlice_16_spec (lo := 0) (src := dst') hdtag4 (by decide)
  have hw5' : writeBytesSlice h4 dtag 16 (0 : I64) (16 : I64) dst' = .ok h5 := hw5
  have hdst_sz : dst'.size = 16 := by rw [hdst']; rfl
  have hcmp5 : compareHeapSliceCT h5 dtag 16 tag = .ok (if tag = dst' then (1 : I64) else (0 : I64)) := by
    apply compareHeapSliceCT_16_spec h5 dtag dst' tag hdtag5 hdst_sz
    intro i hi
    have hmin : min (16 - 0) dst'.size = 16 := by rw [hdst_sz]; decide
    simpa [Nat.sub_zero] using hdtag5_at i (by omega) (by rw [hmin]; exact hi)
  rcases hdtag5 with ⟨_, blkD, hlD, _⟩
  let h6 : SepHeap := fun k => if k = stackBase + 6 then none else h5 k
  have hfree6 : freeBlock h5 (stackBase + 6) = .ok h6 := by unfold freeBlock; rw [hlD]
  have h6_other : ∀ k, k ≠ stackBase + 6 → h6 k = h5 k := fun k hk => by simp [h6, hk]
  have hctx6 : ctxAlloc h6 ctx := by
    rcases hsan4.1 with ⟨hd, hr, ha, hs, hb, hl, hi⟩
    have h64 : ∀ k, k ≠ stackBase + 6 → h6 k = h4 k := fun k hk =>
      (h6_other k hk).trans (hfr5 k (by simpa [dtag] using hk))
    exact ⟨hd,
      fe3Alloc_congr (h64 _ (allocId_add_ne (by decide))).symm hr,
      fe3Alloc_congr (h64 _ (allocId_add_ne (by decide))).symm ha,
      bytesAlloc_congr (h64 _ (allocId_add_ne (by decide))).symm hs,
      bytesAlloc_congr (h64 _ (allocId_add_ne (by decide))).symm hb,
      bytesAlloc_congr (h64 _ (allocId_add_ne (by decide))).symm hl,
      bytesAlloc_congr (h64 _ (allocId_add_ne (by decide))).symm hi⟩
  have hfr6_orig : ∀ k : AllocId, k ≠ stackBase + 0 → k ≠ stackBase + 1 → k ≠ stackBase + 2 →
      k ≠ stackBase + 3 → k ≠ stackBase + 4 → k ≠ stackBase + 5 → h6 k = h k := by
    intro k h0 h1' h2' h3' h4' h5'
    by_cases hk6 : k = stackBase + 6
    · subst hk6; simp [h6, hfresh 6 (by omega)]
    · rw [h6_other k hk6, hfr5 k (by simpa [dtag] using hk6),
          hfr4 k h0 h1' h2' h3' h4' h5', hfr3 k h0 h1' h2' h3' h4' h5',
          hfr2 k h0 h1' h2' h3' h4' h5', h1b_other k hk6, hfr1 k h0 h1' h2' h3' h4' h5']
  have hfree_rest := free_ctx6 h6 h stackBase (fun i hi => hfresh i (by omega)) hctx6 hfr6_orig
  have halloc_k : ∀ {α : Type} (k : SepHeap → Result α),
      (allocBlock h (stackBase + 0) 24 >>= fun a0 =>
       allocBlock a0 (stackBase + 1) 24 >>= fun a1 =>
       allocBlock a1 (stackBase + 2) 16 >>= fun a2 =>
       allocBlock a2 (stackBase + 3) 16 >>= fun a3 =>
       allocBlock a3 (stackBase + 4) 8 >>= fun a4 =>
       allocBlock a4 (stackBase + 5) 1 >>= fun a5 => k a5) = k h1 := by
    intro α k
    have hba : ∀ {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ),
        ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := fun x f g => by cases x <;> rfl
    have := congrArg (fun r => r >>= k) halloc
    simpa only [hba, bind_ok] using this
  have hfree_k : ∀ {α : Type} (k : SepHeap → Result α),
      (freeBlock h6 (stackBase + 5) >>= fun f5 =>
       freeBlock f5 (stackBase + 4) >>= fun f4 =>
       freeBlock f4 (stackBase + 3) >>= fun f3 =>
       freeBlock f3 (stackBase + 2) >>= fun f2 =>
       freeBlock f2 (stackBase + 1) >>= fun f1 =>
       freeBlock f1 (stackBase + 0) >>= fun f0 => k f0) = k h := by
    intro α k
    have hba : ∀ {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ),
        ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := fun x f g => by cases x <;> rfl
    have := congrArg (fun r => r >>= k) hfree_rest
    simpa only [hba, bind_ok] using this
  change (allocBlock h (stackBase + 0) 24 >>= fun a0 =>
    allocBlock a0 (stackBase + 1) 24 >>= fun a1 =>
    allocBlock a1 (stackBase + 2) 16 >>= fun a2 =>
    allocBlock a2 (stackBase + 3) 16 >>= fun a3 =>
    allocBlock a3 (stackBase + 4) 8 >>= fun a4 =>
    allocBlock a4 (stackBase + 5) 1 >>= fun a5 =>
    allocBlock a5 (stackBase + 6) 16 >>= fun a6 =>
    init a6 (stackBase + 7) ctx key >>= fun b2 =>
    update fuel b2 (stackBase + 7) ctx msg >>= fun b3 =>
    readBytesSlice b3 dtag 16 (0 : I64) (16 : I64) >>= fun rd =>
    final fuel b3 (stackBase + 7) ctx rd >>= fun p4 =>
    writeBytesSlice p4.2 dtag 16 (0 : I64) (16 : I64) p4.1 >>= fun b5 =>
    compareHeapSliceCT b5 dtag 16 tag >>= fun cmp =>
    freeBlock b5 (stackBase + 6) >>= fun f6 =>
    freeBlock f6 (stackBase + 5) >>= fun f5 =>
    freeBlock f5 (stackBase + 4) >>= fun f4 =>
    freeBlock f4 (stackBase + 3) >>= fun f3 =>
    freeBlock f3 (stackBase + 2) >>= fun f2 =>
    freeBlock f2 (stackBase + 1) >>= fun f1 =>
    freeBlock f1 (stackBase + 0) >>= fun f0 =>
    pure (cmp == (1 : I64), f0)) = _
  rw [halloc_k, ha6, bind_ok, hinit2, bind_ok, hupd3, bind_ok, hrd_dtag, bind_ok, hfin4, bind_ok]
  dsimp only
  rw [hw5', bind_ok, hcmp5, bind_ok, hfree6, bind_ok, hfree_k, hdst_eq]
  apply congrArg Result.ok
  by_cases hteq : tag = poly1305MacBytes key msg <;> simp [hteq]

-- ============================================================================
-- 9. RFC 8439 §2.5.2 End-to-End Test Vector Theorems on Captured Procs
-- ============================================================================

private theorem rfc8439_mac_252_pure :
    poly1305MacBytes rfc8439Key252 rfc8439Msg252 = rfc8439Tag252 := by
  decide

/-- RFC 8439 §2.5.2 end-to-end verification of official `poly1305.sum`. -/
theorem poly1305_rfc8439_sum_vector
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId) (dst : OdinSlice U8)
    (hfresh : stackFresh h stackBase 7) (hdst : dst.size = 16) (hfuel : 16 < fuel) :
    sum fuel h stackBase dst rfc8439Msg252 rfc8439Key252 = .ok (rfc8439Tag252, h) := by
  rw [← rfc8439_mac_252_pure]
  exact poly1305_sum_spec fuel h stackBase dst rfc8439Msg252 rfc8439Key252 hfresh hdst
    (by decide) (by decide) ⟨by change 34 / 16 + 1 < fuel; omega, hfuel⟩

/-- RFC 8439 §2.5.2 end-to-end verification of official `poly1305.verify` (valid tag accepted). -/
theorem poly1305_rfc8439_verify_vector
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (hfresh : stackFresh h stackBase 8) (hfuel : 16 < fuel) :
    verify fuel h stackBase rfc8439Tag252 rfc8439Msg252 rfc8439Key252 = .ok (true, h) := by
  rw [poly1305_verify_spec fuel h stackBase rfc8439Tag252 rfc8439Msg252 rfc8439Key252
    hfresh (by decide) (by decide) ⟨by change 34 / 16 + 1 < fuel; omega, hfuel⟩, rfc8439_mac_252_pure]
  simp

/-- RFC 8439 §2.5.2 forged tag rejection by official `poly1305.verify` (1-bit tamper rejected). -/
theorem poly1305_rfc8439_forged_tag_rejected
    (fuel : Nat) (h : SepHeap) (stackBase : AllocId)
    (hfresh : stackFresh h stackBase 8) (hfuel : 16 < fuel) :
    let forged := rfc8439Tag252.set! 0 (rfc8439Tag252[0]! ^^^ (1 : U8))
    verify fuel h stackBase forged rfc8439Msg252 rfc8439Key252 = .ok (false, h) := by
  intro forged
  rw [poly1305_verify_spec fuel h stackBase forged rfc8439Msg252 rfc8439Key252
    hfresh (by decide) (by decide) ⟨by change 34 / 16 + 1 < fuel; omega, hfuel⟩, rfc8439_mac_252_pure]
  have hne : forged ≠ rfc8439Tag252 := by decide
  simp [hne]

end CryptoVerified.Poly1305MacProof
