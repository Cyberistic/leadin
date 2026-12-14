import CryptoVerified.X25519Captured
import CryptoVerified.X25519Spec
import CryptoVerified.Curve25519Proof

namespace CryptoVerified.X25519Proof

open LeadinTrusted
open CryptoVerified.X25519Captured
open CryptoVerified.X25519Spec

/-! ## Core monadic, bitwise, and `SepHeap` helpers -/

private theorem bind_ok_eq {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

private theorem pure_bind_eq {α β : Type} (x : α) (f : α → Result β) :
    (pure x >>= f) = f x := rfl

private theorem result_bind_pure {α : Type} (x : Result α) : (x >>= pure) = x := by
  cases x <;> rfl

private theorem u64Shr_lt {a b : U64} (hb : b.toNat < 64) :
    u64Shr a b = .ok (a >>> b) := by
  unfold u64Shr
  have hn : ¬ (b.toNat ≥ 64) := by omega
  rw [ite_eq_right (fun h => False.elim (hn h))]

private theorem u64Shl_lt {a b : U64} (hb : b.toNat < 64) :
    u64Shl a b = .ok (a <<< b) := by
  unfold u64Shl
  have hn : ¬ (b.toNat ≥ 64) := by omega
  rw [ite_eq_right (fun h => False.elim (hn h))]

private theorem u8Shr_lt {a b : U8} (hb : b.toNat < 8) :
    u8Shr a b = .ok (a >>> b) := by
  unfold u8Shr
  have hn : ¬ (b.toNat ≥ 8) := by omega
  rw [ite_eq_right (fun h => False.elim (hn h))]

private theorem i64Shr_lt {a b : I64} (hb0 : 0 ≤ b.toInt) (hb1 : b.toInt < 64) :
    i64Shr a b = .ok (a >>> Int64.ofInt b.toInt) := by
  unfold i64Shr
  have hn : ¬ (b.toInt < 0 ∨ b.toInt ≥ 64) := by omega
  simp [hn]

private theorem u64_add_toNat (x y : U64) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 64 :=
  UInt64.toNat_add x y

private theorem u64_add_eq_nat {x y : U64} (hlt : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [u64_add_toNat]; exact Nat.mod_eq_of_lt hlt

private theorem u64_mul_toNat (x y : U64) : (x * y).toNat = (x.toNat * y.toNat) % 2 ^ 64 :=
  UInt64.toNat_mul x y

private theorem u8ToU64_toNat (x : U8) : (u8ToU64 x).toNat = x.toNat := by
  unfold u8ToU64; rw [UInt8.toNat_toUInt64]

private theorem u64ToU8_toNat (x : U64) : (u64ToU8 x).toNat = x.toNat % 256 := by
  unfold u64ToU8; rw [UInt64.toNat_toUInt8]

private theorem u64_shr_nat (x : U64) (s : Nat) (hs : s < 64) :
    (x >>> UInt64.ofNat s).toNat = x.toNat / 2 ^ s := by
  rw [UInt64.toNat_shiftRight]
  have h1 : (UInt64.ofNat s).toNat = s := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have h2 : s % 64 = s := Nat.mod_eq_of_lt hs
  rw [h1, h2, Nat.shiftRight_eq_div_pow]

private theorem u64_shl_nat (x : U64) (s : Nat) (hs : s < 64) :
    (x <<< UInt64.ofNat s).toNat = (x.toNat * 2 ^ s) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft]
  have h1 : (UInt64.ofNat s).toNat = s := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have h2 : s % 64 = s := Nat.mod_eq_of_lt hs
  rw [h1, h2, Nat.shiftLeft_eq]

private theorem u64_and_mask51 (x : U64) :
    (x &&& (2251799813685247 : U64)).toNat = x.toNat % 2 ^ 51 := by
  have hm : (2251799813685247 : U64).toNat = 2 ^ 51 - 1 := by decide
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_and_allones (x : U64) :
    x &&& (18446744073709551615 : U64) = x := by
  apply UInt64.toNat_inj.mp
  have hm : (18446744073709551615 : U64).toNat = 2 ^ 64 - 1 := by decide
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt x.toNat_lt

private theorem u8_and_255 (x : U8) : (x &&& (255 : U8)) = x := by
  apply UInt8.toNat_inj.mp
  have hm : (255 : U8).toNat = 2 ^ 8 - 1 := by decide
  rw [UInt8.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt x.toNat_lt

private theorem u8_and_127 (x : U8) : (x &&& (127 : U8)).toNat = x.toNat % 128 := by
  have hm : (127 : U8).toNat = 2 ^ 7 - 1 := by decide
  rw [UInt8.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem u8_and_1 (x : U8) : (x &&& (1 : U8)).toNat = x.toNat % 2 := by
  have hm : (1 : U8).toNat = 2 ^ 1 - 1 := by decide
  rw [UInt8.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem canonical_to_tight {a0 a1 a2 a3 a4 : U64}
    (hc : Canonical51 a0 a1 a2 a3 a4) : TightBound a0 a1 a2 a3 a4 := by
  rcases hc with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem tight_to_loose {a0 a1 a2 a3 a4 : U64}
    (ht : TightBound a0 a1 a2 a3 a4) : LooseBound a0 a1 a2 a3 a4 := by
  rcases ht with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ### `SepHeap` frame, read/write, and stack-allocation helpers -/

private theorem feAlloc_of_frame {h h' : SepHeap} {p : Ptr}
    (ha : feAlloc h p) (heq : h' p.alloc = h p.alloc) : feAlloc h' p := by
  rcases ha with ⟨hp, blk, hl, hsz⟩
  exact ⟨hp, blk, by rw [heq]; exact hl, hsz⟩

private theorem bytes32Alloc_of_frame {h h' : SepHeap} {p : Ptr}
    (ha : bytes32Alloc h p) (heq : h' p.alloc = h p.alloc) : bytes32Alloc h' p := by
  rcases ha with ⟨hp, blk, hl, hsz⟩
  exact ⟨hp, blk, by rw [heq]; exact hl, hsz⟩

private theorem ptrAdd_eq_ok_alloc {p q : Ptr} {delta : I64}
    (hpa : ptrAdd p delta = .ok q) : q.alloc = p.alloc := by
  unfold ptrAdd at hpa
  dsimp only at hpa
  split at hpa
  · cases hpa
  · cases hpa; rfl

private theorem readArrU64LE_of_frame {h h' : SepHeap} {p : Ptr} {n : Nat} {idx : I64}
    (heq : h' p.alloc = h p.alloc) :
    readArrU64LE h' p n idx = readArrU64LE h p n idx := by
  unfold readArrU64LE
  split
  · rfl
  · cases hpa : ptrAdd p (Int64.ofInt (idx.toInt * 8)) with
    | ub _ => rfl
    | ok q =>
      have hqa := ptrAdd_eq_ok_alloc hpa
      simp only [bind_ok_eq]
      unfold readU64LE
      rw [hqa, heq]

private theorem readArrByte_of_frame {h h' : SepHeap} {p : Ptr} {n : Nat} {idx : I64}
    (heq : h' p.alloc = h p.alloc) :
    readArrByte h' p n idx = readArrByte h p n idx := by
  unfold readArrByte
  split
  · rfl
  · cases hpa : ptrAdd p idx with
    | ub _ => rfl
    | ok q =>
      have hqa := ptrAdd_eq_ok_alloc hpa
      simp only [bind_ok_eq]
      unfold readByte
      rw [hqa, heq]

private theorem feAt_alloc_ne_of_none {h : SepHeap} {p : Ptr} {a0 a1 a2 a3 a4 : U64} {id : AllocId}
    (ha : feAt h p a0 a1 a2 a3 a4) (hnone : h id = none) : p.alloc ≠ id := by
  intro heq
  have h0 := ha.1
  unfold readArrU64LE at h0
  split at h0
  · cases h0
  · cases hpa : ptrAdd p (Int64.ofInt ((0 : I64).toInt * 8)) with
    | ub _ => rw [hpa] at h0; cases h0
    | ok q =>
      have hqa := ptrAdd_eq_ok_alloc hpa
      rw [hpa, bind_ok_eq] at h0
      unfold readU64LE at h0
      rw [hqa, heq, hnone] at h0
      cases h0

private theorem feAt_of_frame {h h' : SepHeap} {p : Ptr} {a0 a1 a2 a3 a4 : U64}
    (hat : feAt h p a0 a1 a2 a3 a4) (heq : h' p.alloc = h p.alloc) :
    feAt h' p a0 a1 a2 a3 a4 := by
  rcases hat with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨by rw [readArrU64LE_of_frame heq]; exact h0,
         by rw [readArrU64LE_of_frame heq]; exact h1,
         by rw [readArrU64LE_of_frame heq]; exact h2,
         by rw [readArrU64LE_of_frame heq]; exact h3,
         by rw [readArrU64LE_of_frame heq]; exact h4⟩

private theorem bytes32At_of_frame {h h' : SepHeap} {p : Ptr} {bs : Fin 32 → U8}
    (hat : bytes32At h p bs) (heq : h' p.alloc = h p.alloc) :
    bytes32At h' p bs := by
  intro i
  rw [readArrByte_of_frame heq]
  exact hat i

private theorem stackFresh_shift {h : SepHeap} {base : AllocId} {n k m : Nat}
    (hsf : stackFresh h base n) (hkm : k + m ≤ n) :
    stackFresh h (base + k) m := by
  intro j hj
  have h1 : base + k + j = base + (k + j) := Nat.add_assoc base k j
  rw [h1]
  exact hsf (k + j) (by omega)

private theorem stackFresh_of_frame {h h' : SepHeap} {base : AllocId} {n : Nat}
    (hsf : stackFresh h base n)
    (hfr : ∀ j, j < n → h' (base + j) = h (base + j)) :
    stackFresh h' base n := by
  intro j hj
  rw [hfr j hj]
  exact hsf j hj

private theorem allocBlock_spec {h : SepHeap} {id : AllocId} {sz : Nat}
    (hnone : h id = none) :
    ∃ h', allocBlock h id sz = .ok h' ∧
      (∃ blk : Block, h' id = some blk ∧ blk.size = sz) ∧
      (∀ k ≠ id, h' k = h k) := by
  unfold allocBlock
  rw [hnone]
  refine ⟨fun k => if k = id then some (Array.replicate sz (0 : U8)) else h k, rfl, ?_, ?_⟩
  · exact ⟨Array.replicate sz (0 : U8), by simp, Array.size_replicate⟩
  · intro k hk; simp [hk]

private theorem freeBlock_spec {h : SepHeap} {id : AllocId}
    (hsome : ∃ blk : Block, h id = some blk) :
    ∃ h', freeBlock h id = .ok h' ∧
      h' id = none ∧
      (∀ k ≠ id, h' k = h k) := by
  rcases hsome with ⟨blk, hl⟩
  unfold freeBlock
  rw [hl]
  refine ⟨fun k => if k = id then none else h k, rfl, by simp, ?_⟩
  intro k hk; simp [hk]

private theorem zeroBytes_spec {h : SepHeap} {p : Ptr} {n : Nat}
    (hp : p.offset = 0) (hsome : ∃ blk : Block, h p.alloc = some blk ∧ n ≤ blk.size) :
    ∃ h', zeroBytes h p n = .ok h' ∧
      (∃ blk' : Block, h' p.alloc = some blk' ∧ n ≤ blk'.size) ∧
      (∀ k ≠ p.alloc, h' k = h k) := by
  rcases hsome with ⟨blk, hl, hsz⟩
  unfold zeroBytes
  rw [hl]
  have hneg : ¬ (p.offset.toInt < 0) := by rw [hp]; decide
  have hoff : p.offset.toInt.toNat = 0 := by rw [hp]; decide
  have hle : 0 + n ≤ blk.size := by omega
  simp only [hneg, ↓reduceIte, hoff, hle]
  let blk' := blk.mapIdx fun i b => if 0 ≤ i ∧ i < 0 + n then (0 : U8) else b
  refine ⟨fun k => if k = p.alloc then some blk' else h k, rfl,
    ⟨blk', by simp, by dsimp only [blk']; rw [Array.size_mapIdx]; exact hsz⟩, ?_⟩
  intro k hk; simp [hk]

private theorem ptrAdd_zero_nat (p : Ptr) (hp : p.offset = 0) (k : Nat) (hk : k < 64) :
    ptrAdd p (Int64.ofInt (k : Int)) = .ok { alloc := p.alloc, offset := Int64.ofInt (k : Int) } := by
  have hp0 : p.offset.toInt = 0 := by rw [hp]; rfl
  have hki : (Int64.ofInt (k : Int)).toInt = (k : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
  rw [ptrAdd_of_in_range (by rw [hp0, hki]; unfold i64MinInt; omega)
    (by rw [hp0, hki]; unfold i64MaxInt; omega), hp0, hki, Int.zero_add]

private theorem ptrAdd_zero_mul8 (p : Ptr) (hp : p.offset = 0) (k : Nat) (hk : k < 5) :
    ptrAdd p (Int64.ofInt ((Int64.ofInt (k : Int)).toInt * 8)) =
      .ok { alloc := p.alloc, offset := Int64.ofInt ((k * 8 : Nat) : Int) } := by
  have hp0 : p.offset.toInt = 0 := by rw [hp]; rfl
  have hki : (Int64.ofInt (k : Int)).toInt = (k : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
  have hk8 : (Int64.ofInt ((k : Int) * 8)).toInt = (k : Int) * 8 := int64_toInt_ofInt_of_range (by omega) (by omega)
  rw [hki, ptrAdd_of_in_range (by rw [hp0, hk8]; unfold i64MinInt; omega)
    (by rw [hp0, hk8]; unfold i64MaxInt; omega), hp0, hk8, Int.zero_add]
  rfl

private theorem copyBytes_32_spec {h : SepHeap} {dst src : Ptr} {bs : Fin 32 → U8}
    (hdst : bytes32Alloc h dst) (hsrc : bytes32Alloc h src) (hsrcAt : bytes32At h src bs) :
    ∃ h', copyBytes h dst src 32 = .ok h' ∧
      bytes32Alloc h' dst ∧
      bytes32At h' dst bs ∧
      (∀ k ≠ dst.alloc, h' k = h k) := by
  rcases hdst with ⟨hd0, dblk, hdl, hdsz⟩
  rcases hsrc with ⟨hs0, sblk, hsl, hssz⟩
  have hsrc_get : ∀ i : Fin 32, sblk[i.val]'(by omega) = bs i := by
    intro i
    have hi := hsrcAt i
    unfold readArrByte at hi
    have hidx : (Int64.ofInt (i.val : Int)).toInt = (i.val : Int) :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    have hcond : ¬ ((Int64.ofInt (i.val : Int)).toInt < 0 || (Int64.ofInt (i.val : Int)).toInt ≥ (32 : Nat)) := by
      rw [hidx]; simp; omega
    rw [ite_eq_right (fun htr => False.elim (hcond htr))] at hi
    rw [ptrAdd_zero_nat src hs0 i.val (by omega), bind_ok_eq] at hi
    unfold readByte at hi
    simp only [hsl, hidx] at hi
    have hn : ¬ ((i.val : Int) < 0) := by omega
    have hlt : (i.val : Int).toNat < sblk.size := by omega
    simp only [hn, ↓reduceIte, hlt, ↓reduceDIte, Result.ok.injEq] at hi
    exact hi
  unfold copyBytes
  rw [hdl, hsl]
  have hneg : ¬ (dst.offset.toInt < 0 || src.offset.toInt < 0) := by rw [hd0, hs0]; decide
  have hdo : dst.offset.toInt.toNat = 0 := by rw [hd0]; decide
  have hso : src.offset.toInt.toNat = 0 := by rw [hs0]; decide
  have hbounds : 0 + 32 ≤ dblk.size ∧ 0 + 32 ≤ sblk.size := by omega
  simp only [hneg, Bool.false_eq_true, ↓reduceIte, hdo, hso, hbounds]
  let dblk' := dblk.mapIdx fun i b =>
    if hlt : 0 ≤ i ∧ i < 0 + 32 then sblk[0 + (i - 0)]'(by omega) else b
  refine ⟨fun k => if k = dst.alloc then some dblk' else h k, rfl,
    ⟨hd0, dblk', by simp, by dsimp only [dblk']; rw [Array.size_mapIdx]; exact hdsz⟩, ?_, ?_⟩
  · intro i
    unfold readArrByte
    have hidx : (Int64.ofInt (i.val : Int)).toInt = (i.val : Int) :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    have hcond : ¬ ((Int64.ofInt (i.val : Int)).toInt < 0 || (Int64.ofInt (i.val : Int)).toInt ≥ (32 : Nat)) := by
      rw [hidx]; simp; omega
    rw [ite_eq_right (fun htr => False.elim (hcond htr))]
    rw [ptrAdd_zero_nat dst hd0 i.val (by omega), bind_ok_eq]
    unfold readByte
    simp only [↓reduceIte, hidx]
    have hn : ¬ ((i.val : Int) < 0) := by omega
    have hlt : (i.val : Int).toNat < dblk'.size := by dsimp only [dblk']; rw [Array.size_mapIdx]; omega
    simp only [hn, ↓reduceIte, hlt, ↓reduceDIte, Result.ok.injEq]
    dsimp only [dblk']
    rw [Array.getElem_mapIdx]
    have hi32 : 0 ≤ (i.val : Int).toNat ∧ (i.val : Int).toNat < 0 + 32 := by omega
    split
    · have heqi : 0 + ((i.val : Int).toNat - 0) = i.val := by omega
      rw [array_getElem_eq_of_index_eq heqi _ (by omega)]
      exact hsrc_get i
    · rename_i hneg32; exact False.elim (hneg32 hi32)
  · intro k hk; simp [hk]

private theorem writeArrByte_32_step {h : SepHeap} {p : Ptr} {bs : Fin 32 → U8} {j : Nat} {v : U8}
    (ha : bytes32Alloc h p) (hat : bytes32At h p bs) (hj : j < 32) :
    ∃ h', writeArrByte h p 32 (Int64.ofInt (j : Int)) v = .ok h' ∧
      bytes32Alloc h' p ∧
      bytes32At h' p (fun i => if i.val = j then v else bs i) ∧
      (∀ k ≠ p.alloc, h' k = h k) := by
  rcases ha with ⟨hp, blk, hl, hsz⟩
  have hidx : (Int64.ofInt (j : Int)).toInt = (j : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hcond : ¬ ((Int64.ofInt (j : Int)).toInt < 0 || (Int64.ofInt (j : Int)).toInt ≥ (32 : Nat)) := by
    rw [hidx]; simp; omega
  have hpa := ptrAdd_zero_nat p hp j (by omega)
  have hn : ¬ ((j : Int) < 0) := by omega
  have hlt : (j : Int).toNat < blk.size := by omega
  let blk' := blk.set (j : Int).toNat v hlt
  refine ⟨fun k => if k = p.alloc then some blk' else h k, ?_,
    ⟨hp, blk', by simp, by dsimp only [blk']; rw [Array.size_set]; exact hsz⟩, ?_, ?_⟩
  · unfold writeArrByte
    rw [ite_eq_right (fun htr => False.elim (hcond htr))]
    rw [hpa, bind_ok_eq]
    unfold writeByte
    simp only [hl, hidx, hn, ↓reduceIte, hlt, ↓reduceDIte]
    rfl
  · intro i
    have hi_idx : (Int64.ofInt (i.val : Int)).toInt = (i.val : Int) :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    have hi_cond : ¬ ((Int64.ofInt (i.val : Int)).toInt < 0 || (Int64.ofInt (i.val : Int)).toInt ≥ (32 : Nat)) := by
      rw [hi_idx]; simp; omega
    have hi_pa := ptrAdd_zero_nat p hp i.val (by omega)
    have hi_orig := hat i
    unfold readArrByte at hi_orig ⊢
    rw [ite_eq_right (fun htr => False.elim (hi_cond htr))] at hi_orig ⊢
    rw [hi_pa, bind_ok_eq] at hi_orig ⊢
    unfold readByte at hi_orig ⊢
    simp only [hl, ↓reduceIte, hi_idx] at hi_orig ⊢
    have hi_neg : ¬ ((i.val : Int) < 0) := by omega
    have hi_lt : (i.val : Int).toNat < blk.size := by omega
    have hi_lt' : (i.val : Int).toNat < blk'.size := by dsimp only [blk']; rw [Array.size_set]; exact hi_lt
    simp only [hi_neg, ↓reduceIte, hi_lt, hi_lt', ↓reduceDIte, Result.ok.injEq] at hi_orig ⊢
    by_cases hij : i.val = j
    · simp only [hij, ↓reduceIte]
      exact Array.getElem_set_self hlt
    · simp only [hij, ↓reduceIte]
      have hne : (j : Int).toNat ≠ (i.val : Int).toNat := by omega
      exact (Array.getElem_set_ne hlt hi_lt hne).trans hi_orig
  · intro k hk; simp [hk]

private theorem writeArrU64LE_step {h : SepHeap} {p : Ptr} {blk : Block} {k : Nat} {v : U64}
    (hp : p.offset = 0) (hl : h p.alloc = some blk) (hsz : 40 ≤ blk.size) (hk : k < 5) :
    ∃ h' blk', writeArrU64LE h p 5 (Int64.ofInt (k : Int)) v = .ok h' ∧
      h' p.alloc = some blk' ∧ blk'.size = blk.size ∧
      (∀ id ≠ p.alloc, h' id = h id) ∧
      (∀ j : Nat, j < 5 → j ≠ k →
        readArrU64LE h' p 5 (Int64.ofInt (j : Int)) = readArrU64LE h p 5 (Int64.ofInt (j : Int))) ∧
      readArrU64LE h' p 5 (Int64.ofInt (k : Int)) = .ok v := by
  let q : Ptr := { alloc := p.alloc, offset := Int64.ofInt ((k * 8 : Nat) : Int) }
  have hqi : q.offset.toInt = ((k * 8 : Nat) : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
  have hqnat : q.offset.toInt.toNat = k * 8 := by omega
  have hki : (Int64.ofInt (k : Int)).toInt = (k : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
  have hpa := ptrAdd_zero_mul8 p hp k hk
  have hw := writeU64LE_of_lookup (h := h) (p := q) (blk := blk) (v := v) hl (by omega) (by omega)
  let blk' : Block := writeU64Block blk (k * 8) v
  let h' : SepHeap := fun id => if id = p.alloc then some blk' else h id
  refine ⟨h', blk', ?_, ?_, writeU64Block_size blk (k * 8) v, ?_, ?_, ?_⟩
  · unfold writeArrU64LE
    rw [ite_eq_right (by intro htr; rw [hki] at htr; simp at htr; omega)]
    rw [hpa, bind_ok_eq]
    simpa only [hqnat] using hw
  · simp [h']
  · intro id hid; simp [h', hid]
  · intro j hj hne
    have hji : (Int64.ofInt (j : Int)).toInt = (j : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
    let qj : Ptr := { alloc := p.alloc, offset := Int64.ofInt ((j * 8 : Nat) : Int) }
    have hqji : qj.offset.toInt = ((j * 8 : Nat) : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
    have hqjnat : qj.offset.toInt.toNat = j * 8 := by omega
    have hpaj := ptrAdd_zero_mul8 p hp j hj
    have hr1 : readU64LE h' qj = .ok (packU64LE
        (blk'[j * 8]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[j * 8 + 1]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[j * 8 + 2]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[j * 8 + 3]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[j * 8 + 4]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[j * 8 + 5]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[j * 8 + 6]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[j * 8 + 7]'(by simp [blk', writeU64Block_size]; omega))) := by
      simpa only [hqjnat] using
        readU64LE_of_lookup (h := h') (p := qj) (blk := blk') (by dsimp [qj]; simp [h']) (by omega)
          (by simp only [blk', writeU64Block_size]; omega)
    have hr0 : readU64LE h qj = .ok (packU64LE
        (blk[j * 8]'(by omega)) (blk[j * 8 + 1]'(by omega))
        (blk[j * 8 + 2]'(by omega)) (blk[j * 8 + 3]'(by omega))
        (blk[j * 8 + 4]'(by omega)) (blk[j * 8 + 5]'(by omega))
        (blk[j * 8 + 6]'(by omega)) (blk[j * 8 + 7]'(by omega))) := by
      simpa only [hqjnat] using readU64LE_of_lookup (h := h) (p := qj) (blk := blk) hl (by omega) (by omega)
    unfold readArrU64LE
    rw [ite_eq_right (by intro htr; rw [hji] at htr; simp at htr; omega)]
    rw [ite_eq_right (by intro htr; rw [hji] at htr; simp at htr; omega)]
    dsimp only [qj] at hr1 hr0
    simp only [hpaj, bind_ok_eq, hr1, hr0]
    have hdisj : ∀ r < 8, ¬ (k * 8 ≤ j * 8 + r ∧ j * 8 + r < k * 8 + 8) := fun r hr => by omega
    have ho (r : Nat) (hr' : r < 8) :
        blk'[j * 8 + r]'(by simp only [blk', writeU64Block_size]; omega) = blk[j * 8 + r]'(by omega) :=
      writeU64Block_getElem_outside (by omega) (hdisj r hr')
    have ho0 : blk'[j * 8]'(by simp only [blk', writeU64Block_size]; omega) = blk[j * 8]'(by omega) :=
      ho 0 (by decide)
    rw [ho0, ho 1 (by decide), ho 2 (by decide), ho 3 (by decide),
      ho 4 (by decide), ho 5 (by decide), ho 6 (by decide), ho 7 (by decide)]
  · unfold readArrU64LE
    have hr : readU64LE h' q = .ok (packU64LE
        (blk'[k * 8]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[k * 8 + 1]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[k * 8 + 2]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[k * 8 + 3]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[k * 8 + 4]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[k * 8 + 5]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[k * 8 + 6]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[k * 8 + 7]'(by simp [blk', writeU64Block_size]; omega))) := by
      simpa only [hqnat] using
        readU64LE_of_lookup (h := h') (p := q) (blk := blk') (by dsimp [q]; simp [h']) (by omega)
          (by simp only [blk', writeU64Block_size]; omega)
    rw [ite_eq_right (by intro htr; rw [hki] at htr; simp at htr; omega)]
    rw [hpa, bind_ok_eq, hr]
    congr 1
    have hc (r : Nat) (hr' : r < 8) :
        blk'[k * 8 + r]'(by simp only [blk', writeU64Block_size]; omega) = unpackU64LEByte v r :=
      writeU64Block_getElem_in_range hr' (by omega)
    have hc0 : blk'[k * 8]'(by simp only [blk', writeU64Block_size]; omega) = unpackU64LEByte v 0 :=
      hc 0 (by omega)
    rw [hc0, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega),
        hc 4 (by omega), hc 5 (by omega), hc 6 (by omega), hc 7 (by omega)]
    exact packU64LE_unpackU64LEByte v

private def writeFe5Limbs (h : SepHeap) (p : Ptr) (r0 r1 r2 r3 r4 : U64) : Result SepHeap := do
  let h ← writeArrU64LE h p 5 (0 : I64) r0
  let h ← writeArrU64LE h p 5 (1 : I64) r1
  let h ← writeArrU64LE h p 5 (2 : I64) r2
  let h ← writeArrU64LE h p 5 (3 : I64) r3
  writeArrU64LE h p 5 (4 : I64) r4

private theorem writeFe5Limbs_spec {h : SepHeap} {p : Ptr}
    (ha : feAlloc h p) (r0 r1 r2 r3 r4 : U64) :
    ∃ h', writeFe5Limbs h p r0 r1 r2 r3 r4 = .ok h' ∧
      feAlloc h' p ∧ feAt h' p r0 r1 r2 r3 r4 ∧
      (∀ k ≠ p.alloc, h' k = h k) := by
  rcases ha with ⟨hp, blk0, hl0, hsz0⟩
  obtain ⟨h1, blk1, hw0, hl1, hsz1, hfr1, _, hr0_1⟩ := writeArrU64LE_step (k := 0) (v := r0) hp hl0 hsz0 (by decide)
  obtain ⟨h2, blk2, hw1, hl2, hsz2, hfr2, ho2, hr1_2⟩ := writeArrU64LE_step (k := 1) (v := r1) hp hl1 (by omega) (by decide)
  obtain ⟨h3, blk3, hw2, hl3, hsz3, hfr3, ho3, hr2_3⟩ := writeArrU64LE_step (k := 2) (v := r2) hp hl2 (by omega) (by decide)
  obtain ⟨h4, blk4, hw3, hl4, hsz4, hfr4, ho4, hr3_4⟩ := writeArrU64LE_step (k := 3) (v := r3) hp hl3 (by omega) (by decide)
  obtain ⟨h5, blk5, hw4, hl5, hsz5, hfr5, ho5, hr4_5⟩ := writeArrU64LE_step (k := 4) (v := r4) hp hl4 (by omega) (by decide)
  have h0_eq : (0 : I64) = Int64.ofInt ((0 : Nat) : Int) := rfl
  have h1_eq : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := rfl
  have h2_eq : (2 : I64) = Int64.ofInt ((2 : Nat) : Int) := rfl
  have h3_eq : (3 : I64) = Int64.ofInt ((3 : Nat) : Int) := rfl
  have h4_eq : (4 : I64) = Int64.ofInt ((4 : Nat) : Int) := rfl
  refine ⟨h5, ?_, ⟨hp, blk5, hl5, by omega⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold writeFe5Limbs
    rw [h0_eq, hw0, bind_ok_eq, h1_eq, hw1, bind_ok_eq, h2_eq, hw2, bind_ok_eq, h3_eq, hw3, bind_ok_eq, h4_eq, hw4]
  · rw [h0_eq, ho5 0 (by decide) (by decide), ho4 0 (by decide) (by decide),
      ho3 0 (by decide) (by decide), ho2 0 (by decide) (by decide), hr0_1]
  · rw [h1_eq, ho5 1 (by decide) (by decide), ho4 1 (by decide) (by decide),
      ho3 1 (by decide) (by decide), hr1_2]
  · rw [h2_eq, ho5 2 (by decide) (by decide), ho4 2 (by decide) (by decide), hr2_3]
  · rw [h3_eq, ho5 3 (by decide) (by decide), hr3_4]
  · rw [h4_eq]; exact hr4_5
  · intro k hk; rw [hfr5 k hk, hfr4 k hk, hfr3 k hk, hfr2 k hk, hfr1 k hk]

private theorem allocConstU64Arr_5_spec {h : SepHeap} {id : AllocId} (v0 v1 v2 v3 v4 : U64)
    (hnone : h id = none) :
    ∃ h', allocConstU64Arr h id #[v0, v1, v2, v3, v4] = .ok h' ∧
      feAlloc h' { alloc := id, offset := (0 : I64) } ∧
      feAt h' { alloc := id, offset := (0 : I64) } v0 v1 v2 v3 v4 ∧
      (∀ k ≠ id, h' k = h k) := by
  unfold allocConstU64Arr
  rw [hnone]
  let vals : Array U64 := #[v0, v1, v2, v3, v4]
  obtain ⟨blk, hblk_def⟩ : ∃ b : Block, b = Array.ofFn (n := vals.size * 8) (fun i =>
      unpackU64LEByte (vals[i.1 / 8]'(Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.2 (Nat.mul_comm _ _)))) (i.1 % 8)) :=
    ⟨_, rfl⟩
  have hblk_sz : blk.size = 40 := by rw [hblk_def, Array.size_ofFn]; rfl
  let h' : SepHeap := fun k => if k = id then some blk else h k
  have hread : ∀ (j : Nat) (hj : j < 5),
      readArrU64LE h' { alloc := id, offset := (0 : I64) } 5 (Int64.ofInt (j : Int)) = .ok (vals[j]'hj) := by
    intro j hj
    have hj_i : (Int64.ofInt (j : Int)).toInt = (j : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
    have hcond : ¬ ((Int64.ofInt (j : Int)).toInt < 0 || (Int64.ofInt (j : Int)).toInt ≥ (5 : Nat)) := by
      rw [hj_i]; simp; omega
    have hpa := ptrAdd_zero_mul8 { alloc := id, offset := (0 : I64) } rfl j hj
    unfold readArrU64LE
    rw [ite_eq_right (fun htr => False.elim (hcond htr))]
    rw [hpa, bind_ok_eq]
    let qj : Ptr := { alloc := id, offset := Int64.ofInt ((j * 8 : Nat) : Int) }
    have hqji : qj.offset.toInt = ((j * 8 : Nat) : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
    have hqjnat : qj.offset.toInt.toNat = j * 8 := by omega
    have hr := readU64LE_of_lookup (h := h') (p := qj) (blk := blk) (by dsimp [qj, h']; simp) (by omega) (by omega)
    simp only [hqjnat] at hr
    dsimp only [qj] at hr
    rw [hr]
    congr 1
    have hbyte : ∀ (r : Nat) (hr' : r < 8),
        blk[j * 8 + r]'(by omega) = unpackU64LEByte (vals[j]'hj) r := by
      intro r hr'
      have hg : blk[j * 8 + r]'(by omega) =
          (Array.ofFn (n := vals.size * 8) (fun i =>
            unpackU64LEByte (vals[i.1 / 8]'(Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.2 (Nat.mul_comm _ _)))) (i.1 % 8)))[j * 8 + r]'(by rw [Array.size_ofFn]; show j * 8 + r < 5 * 8; omega) := by
        subst hblk_def; rfl
      rw [hg, Array.getElem_ofFn]
      have hd : (j * 8 + r) / 8 = j := by omega
      have hm : (j * 8 + r) % 8 = r := by omega
      simp only [hm]
      congr 1
      exact array_getElem_eq_of_index_eq (a := vals) hd _ hj
    have hb0 : blk[j * 8]'(by omega) = unpackU64LEByte (vals[j]'hj) 0 := hbyte 0 (by decide)
    rw [hb0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]
    exact packU64LE_unpackU64LEByte (vals[j]'hj)
  refine ⟨h', by rw [← hblk_def], ⟨rfl, blk, by dsimp only [h']; simp, by omega⟩,
    ⟨hread 0 (by decide), hread 1 (by decide), hread 2 (by decide),
     hread 3 (by decide), hread 4 (by decide)⟩, ?_⟩
  intro k hk; dsimp only [h']; simp [hk]

/-! ## Delegated `field51.odin` + `fiat.odin` specifications (reused from `Curve25519Proof`) -/

theorem fiat_cmovznz_u64_spec (cond : U8) (a b : U64) (hc : cond.toNat ≤ 1) :
    fiat_cmovznz_u64 cond a b = .ok (if cond == (0 : U8) then a else b) :=
  Curve25519Proof.fiat_cmovznz_u64_spec cond a b hc

theorem field_addcarryx_u51_spec (c : U8) (a b : U64)
    (hc : c.toNat ≤ 1) (ha : a.toNat < 2 ^ 51) (hb : b.toNat < 2 ^ 51) :
    ∃ out1 out2, field__addcarryx_u51 c a b = .ok (out1, out2) ∧
      out1.toNat < 2 ^ 51 ∧ out2.toNat ≤ 1 ∧
      out1.toNat + out2.toNat * 2 ^ 51 = c.toNat + a.toNat + b.toNat :=
  Curve25519Proof.addcarryx_u51_spec c a b hc ha hb

theorem field_subborrowx_u51_spec (b : U8) (a y : U64)
    (hb : b.toNat ≤ 1) (ha : a.toNat < 2 ^ 51) (hy : y.toNat < 2 ^ 51) :
    ∃ out1 out2, field__subborrowx_u51 b a y = .ok (out1, out2) ∧
      out1.toNat < 2 ^ 51 ∧ out2.toNat ≤ 1 ∧
      (out1.toNat : Int) - (out2.toNat : Int) * 2 ^ 51 = (a.toNat : Int) - (b.toNat : Int) - (y.toNat : Int) :=
  Curve25519Proof.subborrowx_u51_spec b a y hb ha hy

theorem field_fe_add_spec (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hb : feAt h arg2 b0 b1 b2 b3 b4)
    (hta : TightBound a0 a1 a2 a3 a4) (htb : TightBound b0 b1 b2 b3 b4) :
    ∃ h', field_fe_add h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        LooseBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 = eval51 a0 a1 a2 a3 a4 + eval51 b0 b1 b2 b3 b4 :=
  Curve25519Proof.fe_add_spec h out1 arg1 arg2 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hout ha hb hta htb

theorem field_fe_sub_spec (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hb : feAt h arg2 b0 b1 b2 b3 b4)
    (hta : TightBound a0 a1 a2 a3 a4) (htb : TightBound b0 b1 b2 b3 b4) :
    ∃ h', field_fe_sub h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        LooseBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 + eval51 b0 b1 b2 b3 b4 = eval51 a0 a1 a2 a3 a4 + 2 * p25519 :=
  Curve25519Proof.fe_sub_spec h out1 arg1 arg2 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hout ha hb hta htb

theorem field_fe_opp_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hta : TightBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_opp h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        LooseBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 + eval51 a0 a1 a2 a3 a4 = 2 * p25519 :=
  Curve25519Proof.fe_opp_spec h out1 arg1 a0 a1 a2 a3 a4 hout ha hta

theorem field_fe_carry_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hla : LooseBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_carry h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 = eval51 a0 a1 a2 a3 a4 % p25519 :=
  Curve25519Proof.fe_carry_spec h out1 arg1 a0 a1 a2 a3 a4 hout ha hla

theorem field_fe_cond_assign_spec (h : SepHeap) (out1 arg1 : Ptr) (flag : I64)
    (cur0 cur1 cur2 cur3 cur4 new0 new1 new2 new3 new4 : U64)
    (hout : feAlloc h out1)
    (hcur : feAt h out1 cur0 cur1 cur2 cur3 cur4)
    (hnew : feAt h arg1 new0 new1 new2 new3 new4)
    (hflag : flag = (0 : I64) ∨ flag = (1 : I64)) :
    ∃ h', field_fe_cond_assign h out1 arg1 flag = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1
        (if flag == (0 : I64) then cur0 else new0)
        (if flag == (0 : I64) then cur1 else new1)
        (if flag == (0 : I64) then cur2 else new2)
        (if flag == (0 : I64) then cur3 else new3)
        (if flag == (0 : I64) then cur4 else new4) :=
  Curve25519Proof.fe_cond_assign_spec h out1 arg1 flag
    cur0 cur1 cur2 cur3 cur4 new0 new1 new2 new3 new4 hout hcur hnew hflag

theorem field_fe_carry_scmul_121666_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hla : LooseBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_carry_scmul_121666 h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 = (121666 * eval51 a0 a1 a2 a3 a4) % p25519 :=
  Curve25519Proof.fe_carry_scmul_121666_spec h out1 arg1 a0 a1 a2 a3 a4 hout ha hla

theorem field_fe_carry_mul_spec (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hb : feAt h arg2 b0 b1 b2 b3 b4)
    (hla : LooseBound a0 a1 a2 a3 a4) (hlb : LooseBound b0 b1 b2 b3 b4) :
    ∃ h', field_fe_carry_mul h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 = (eval51 a0 a1 a2 a3 a4 * eval51 b0 b1 b2 b3 b4) % p25519 :=
  Curve25519Proof.fe_carry_mul_spec h out1 arg1 arg2 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hout ha hb hla hlb

theorem field_fe_carry_square_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hla : LooseBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_carry_square h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 = (eval51 a0 a1 a2 a3 a4 * eval51 a0 a1 a2 a3 a4) % p25519 :=
  Curve25519Proof.fe_carry_square_spec h out1 arg1 a0 a1 a2 a3 a4 hout ha hla

theorem field__fe_from_bytes_spec (h : SepHeap) (out1 arg1 : Ptr) (bs : Fin 32 → U8)
    (hout : feAlloc h out1) (hbytes : bytes32At h arg1 bs) :
    ∃ h', field__fe_from_bytes h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        LooseBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 = evalBytes32 bs :=
  Curve25519Proof.fe_from_bytes_spec h out1 arg1 bs hout hbytes

/-! ## `field_fe_to_bytes` for general `TightBound` limbs -/

private theorem u64ToI64_toInt_lt63 (a : U64) (ha : a.toNat < 2 ^ 63) :
    (u64ToI64 a).toInt = (a.toNat : Int) := by
  unfold u64ToI64 Int64.toInt BitVec.toInt
  have hbv : a.toInt64.toBitVec.toNat = a.toNat := rfl
  rw [hbv]
  have hc : 2 * a.toNat < 2 ^ 64 := by omega
  simp only [hc, ↓reduceIte]

private theorem u8ToI64_toInt_eq (b : U8) : (u8ToI64 b).toInt = (b.toNat : Int) := by
  unfold u8ToI64 Int64.toInt BitVec.toInt
  have hlt : b.toNat < 256 := b.toNat_lt
  have hbv : (Int64.ofNat b.toNat).toBitVec.toNat = b.toNat := by
    change b.toNat % 2 ^ 64 = b.toNat
    exact Nat.mod_eq_of_lt (by omega)
  rw [hbv]
  have hc : 2 * b.toNat < 2 ^ 64 := by omega
  simp only [hc, ↓reduceIte]

private theorem i8_neg_toU8_of_i64_51 (x : I64)
    (hlo : -(2 ^ 51 : Int) ≤ x.toInt) (hhi : x.toInt < 2 ^ 51) :
    ((0 : U8) - i8ToU8 (i64ToI8 (x >>> (51 : I64)))) =
      (if x.toInt < 0 then (1 : U8) else (0 : U8)) := by
  have hsh : (x >>> (51 : I64)).toInt = if x.toInt < 0 then -1 else 0 := by
    show (x.toBitVec.sshiftRight' (51#64 : BitVec 64)).toInt = _
    rw [BitVec.toInt_sshiftRight']
    have hs51 : (51#64 : BitVec 64).toNat = 51 := rfl
    rw [hs51, Int.shiftRight_eq_div_pow]
    by_cases hx : x.toInt < 0 <;> simp [hx] <;> omega
  by_cases hx : x.toInt < 0
  · simp only [hx, ↓reduceIte] at hsh ⊢
    have hxeq : x >>> (51 : I64) = (-1 : I64) := Int64.toInt_inj.mp (hsh.trans (by decide))
    rw [hxeq]; decide
  · simp only [hx, ↓reduceIte] at hsh ⊢
    have hxeq : x >>> (51 : I64) = (0 : I64) := Int64.toInt_inj.mp (hsh.trans (by decide))
    rw [hxeq]; decide

private theorem i64_toU64_toNat_eq (x : I64) :
    (i64ToU64 x).toNat = (x.toInt % (2 ^ 64 : Int)).toNat := by
  unfold i64ToU64
  have hlt := x.toBitVec.isLt
  have hu : x.toUInt64.toNat = x.toBitVec.toNat := rfl
  have hto : x.toInt = if 2 * x.toBitVec.toNat < 2 ^ 64 then (x.toBitVec.toNat : Int)
      else (x.toBitVec.toNat : Int) - 2 ^ 64 := rfl
  rw [hu]
  by_cases hc : 2 * x.toBitVec.toNat < 2 ^ 64 <;> simp only [hc, ↓reduceIte] at hto <;> omega

private theorem subborrowx_u51_tight (b : U8) (a y : U64)
    (hb : b.toNat ≤ 1) (ha : a.toNat < 2 ^ 51 + 2 ^ 30)
    (hylo : 2 ^ 51 - 19 ≤ y.toNat) (hyhi : y.toNat < 2 ^ 51) :
    ∃ out1 out2, field__subborrowx_u51 b a y = .ok (out1, out2) ∧
      out1.toNat < 2 ^ 51 ∧ out2.toNat ≤ 1 ∧
      (out1.toNat : Int) - (out2.toNat : Int) * 2 ^ 51 = (a.toNat : Int) - (b.toNat : Int) - (y.toNat : Int) := by
  unfold field__subborrowx_u51
  have hsh : i64Shr ((u64ToI64 a - u8ToI64 b) - u64ToI64 y) (51 : I64) =
      .ok (((u64ToI64 a - u8ToI64 b) - u64ToI64 y) >>> Int64.ofInt (51 : I64).toInt) :=
    i64Shr_lt (by decide) (by decide)
  simp only [hsh, bind_ok_eq]
  have haI := u64ToI64_toInt_lt63 a (by omega)
  have hbI := u8ToI64_toInt_eq b
  have hyI := u64ToI64_toInt_lt63 y (by omega)
  have hx1 : (u64ToI64 a - u8ToI64 b).toInt = (a.toNat : Int) - b.toNat := by
    rw [Int64.toInt_sub, haI, hbI, Int.bmod_eq_of_le] <;> omega
  have hx : ((u64ToI64 a - u8ToI64 b) - u64ToI64 y).toInt = (a.toNat : Int) - b.toNat - y.toNat := by
    rw [Int64.toInt_sub, hx1, hyI, Int.bmod_eq_of_le] <;> omega
  have h51 : Int64.ofInt (51 : I64).toInt = (51 : I64) := rfl
  rw [h51]
  let x1 := (u64ToI64 a - u8ToI64 b) - u64ToI64 y
  have hx1_val : x1.toInt = (a.toNat : Int) - b.toNat - y.toNat := hx
  let x3 := i64ToU64 x1 &&& (2251799813685247 : U64)
  let out2 := (0 : U8) - i8ToU8 (i64ToI8 (x1 >>> (51 : I64)))
  refine ⟨x3, out2, rfl, ?_, ?_, ?_⟩
  · dsimp only [x3]; rw [u64_and_mask51]; exact Nat.mod_lt _ (Nat.two_pow_pos 51)
  · have hbr := i8_neg_toU8_of_i64_51 x1 (by rw [hx1_val]; omega) (by rw [hx1_val]; omega)
    dsimp only [out2]; rw [hbr]; split <;> decide
  · have hbr := i8_neg_toU8_of_i64_51 x1 (by rw [hx1_val]; omega) (by rw [hx1_val]; omega)
    have hx3 : x3.toNat = (x1.toInt % (2 ^ 64 : Int)).toNat % 2 ^ 51 := by
      dsimp only [x3]; rw [u64_and_mask51, i64_toU64_toNat_eq]
    change (x3.toNat : Int) - (out2.toNat : Int) * 2 ^ 51 = _
    dsimp only [out2]; rw [hbr, hx3]
    by_cases hneg : x1.toInt < 0
    · simp only [hneg, ↓reduceIte]
      have h1 : (1 : U8).toNat = 1 := rfl
      have hmod : (x1.toInt % (2 ^ 64 : Int)).toNat = (x1.toInt + 2 ^ 64).toNat := by omega
      rw [h1, hmod]
      have h2 : (x1.toInt + 2 ^ 64).toNat = (x1.toInt + 2 ^ 51).toNat + (2 ^ 13 - 1) * 2 ^ 51 := by omega
      rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hneg, ↓reduceIte]
      have h0 : (0 : U8).toNat = 0 := rfl
      have hmod : (x1.toInt % (2 ^ 64 : Int)).toNat = x1.toInt.toNat := by omega
      rw [h0, hmod, Nat.mod_eq_of_lt (by omega)]
      omega

private theorem eval51_tight_lt_2p (a0 a1 a2 a3 a4 : U64)
    (ht : TightBound a0 a1 a2 a3 a4) : eval51 a0 a1 a2 a3 a4 < 2 * p25519 := by
  rcases ht with ⟨h0, h1, h2, h3, h4⟩
  unfold eval51 p25519
  omega

private theorem sub_p25519_tot (a0 a1 a2 a3 a4 x1 x3 x5 x7 x9 x2 x4 x6 x8 x10 : Nat)
    (h0 : (x1 : Int) - (x2 : Int) * 2 ^ 51 = (a0 : Int) - 0 - ((2 ^ 51 - 19 : Nat) : Int))
    (h1 : (x3 : Int) - (x4 : Int) * 2 ^ 51 = (a1 : Int) - (x2 : Int) - ((2 ^ 51 - 1 : Nat) : Int))
    (h2 : (x5 : Int) - (x6 : Int) * 2 ^ 51 = (a2 : Int) - (x4 : Int) - ((2 ^ 51 - 1 : Nat) : Int))
    (h3 : (x7 : Int) - (x8 : Int) * 2 ^ 51 = (a3 : Int) - (x6 : Int) - ((2 ^ 51 - 1 : Nat) : Int))
    (h4 : (x9 : Int) - (x10 : Int) * 2 ^ 51 = (a4 : Int) - (x8 : Int) - ((2 ^ 51 - 1 : Nat) : Int)) :
    ((x1 + x3 * 2 ^ 51 + x5 * 2 ^ 102 + x7 * 2 ^ 153 + x9 * 2 ^ 204 : Nat) : Int) - (x10 : Int) * 2 ^ 255 =
      ((a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + a4 * 2 ^ 204 : Nat) : Int) - ((2 ^ 255 - 19 : Nat) : Int) := by
  have p102 : (2 ^ 51 : Int) * 2 ^ 51 = 2 ^ 102 := by decide
  have p153 : (2 ^ 51 : Int) * 2 ^ 102 = 2 ^ 153 := by decide
  have p204 : (2 ^ 51 : Int) * 2 ^ 153 = 2 ^ 204 := by decide
  have p255 : (2 ^ 51 : Int) * 2 ^ 204 = 2 ^ 255 := by decide
  have e1 := congrArg (· * (2 ^ 51 : Int)) h1
  have e2 := congrArg (· * (2 ^ 102 : Int)) h2
  have e3 := congrArg (· * (2 ^ 153 : Int)) h3
  have e4 := congrArg (· * (2 ^ 204 : Int)) h4
  simp only [Int.sub_mul, Int.mul_assoc, p102, p153, p204, p255] at e1 e2 e3 e4
  have hp : ((2 ^ 51 - 19 : Nat) : Int) + ((2 ^ 51 - 1 : Nat) : Int) * 2 ^ 51 +
      ((2 ^ 51 - 1 : Nat) : Int) * 2 ^ 102 + ((2 ^ 51 - 1 : Nat) : Int) * 2 ^ 153 +
      ((2 ^ 51 - 1 : Nat) : Int) * 2 ^ 204 = ((2 ^ 255 - 19 : Nat) : Int) := by decide
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
  omega

private theorem add_limbs5_tot (o0 o1 o2 o3 o4 x0 x1 x2 x3 x4 m0 m1 m2 m3 m4 c1 c2 c3 c4 c5 : Nat)
    (h0 : o0 + c1 * 2 ^ 51 = 0 + x0 + m0)
    (h1 : o1 + c2 * 2 ^ 51 = c1 + x1 + m1)
    (h2 : o2 + c3 * 2 ^ 51 = c2 + x2 + m2)
    (h3 : o3 + c4 * 2 ^ 51 = c3 + x3 + m3)
    (h4 : o4 + c5 * 2 ^ 51 = c4 + x4 + m4) :
    (o0 + o1 * 2 ^ 51 + o2 * 2 ^ 102 + o3 * 2 ^ 153 + o4 * 2 ^ 204) + c5 * 2 ^ 255 =
      (x0 + x1 * 2 ^ 51 + x2 * 2 ^ 102 + x3 * 2 ^ 153 + x4 * 2 ^ 204) +
      (m0 + m1 * 2 ^ 51 + m2 * 2 ^ 102 + m3 * 2 ^ 153 + m4 * 2 ^ 204) := by
  have p102 : (2 ^ 51 : Nat) * 2 ^ 51 = 2 ^ 102 := (Nat.pow_add 2 51 51).symm
  have p153 : (2 ^ 51 : Nat) * 2 ^ 102 = 2 ^ 153 := (Nat.pow_add 2 51 102).symm
  have p204 : (2 ^ 51 : Nat) * 2 ^ 153 = 2 ^ 204 := (Nat.pow_add 2 51 153).symm
  have p255 : (2 ^ 51 : Nat) * 2 ^ 204 = 2 ^ 255 := (Nat.pow_add 2 51 204).symm
  have e1 := congrArg (· * 2 ^ 51) h1
  have e2 := congrArg (· * 2 ^ 102) h2
  have e3 := congrArg (· * 2 ^ 153) h3
  have e4 := congrArg (· * 2 ^ 204) h4
  simp only [Nat.add_mul, Nat.mul_assoc, p102, p153, p204, p255] at e1 e2 e3 e4
  omega

private theorem eval51_canon_lt_255 (l0 l1 l2 l3 l4 : Nat)
    (h0 : l0 < 2 ^ 51) (h1 : l1 < 2 ^ 51) (h2 : l2 < 2 ^ 51) (h3 : l3 < 2 ^ 51) (h4 : l4 < 2 ^ 51) :
    l0 + l1 * 2 ^ 51 + l2 * 2 ^ 102 + l3 * 2 ^ 153 + l4 * 2 ^ 204 < 2 ^ 255 := by omega

private theorem red_tight_zero (a x o c : Nat)
    (ha : a < 2 * p25519) (hx : x < 2 ^ 255) (ho : o < 2 ^ 255)
    (hsub : (x : Int) = (a : Int) - (p25519 : Int))
    (hadd : o + c * 2 ^ 255 = x) :
    o = a % p25519 ∧ o < p25519 := by
  have hP0 : 0 < p25519 := by unfold p25519; decide
  have hc0 : c = 0 := by
    by_cases hcz : c = 0
    · exact hcz
    · have hge : 1 ≤ c := Nat.pos_of_ne_zero hcz
      have hmul : 2 ^ 255 ≤ c * 2 ^ 255 := by
        calc 2 ^ 255 = 1 * 2 ^ 255 := (Nat.one_mul _).symm
          _ ≤ c * 2 ^ 255 := Nat.mul_le_mul_right _ hge
      omega
  have hox : o = x := by rw [hc0, Nat.zero_mul, Nat.add_zero] at hadd; exact hadd
  have haeq : a = o + p25519 := by omega
  have holt : o < p25519 := by omega
  refine ⟨?_, holt⟩
  rw [haeq, Nat.add_mod_right, Nat.mod_eq_of_lt holt]

private theorem red_tight_one (a x o c : Nat)
    (hx : x < 2 ^ 255) (ho : o < 2 ^ 255)
    (hsub : (x : Int) - (2 ^ 255 : Int) = (a : Int) - (p25519 : Int))
    (hadd : o + c * 2 ^ 255 = x + p25519) :
    o = a % p25519 ∧ o < p25519 := by
  have hPT : p25519 < 2 ^ 255 := by unfold p25519; decide
  have halt : a < p25519 := by omega
  have hsum : x + p25519 = a + 2 ^ 255 := by omega
  have hc1 : c = 1 := by
    have hge : 1 ≤ c := by
      by_cases hcz : c = 0
      · rw [hcz, Nat.zero_mul, Nat.add_zero] at hadd; omega
      · exact Nat.pos_of_ne_zero hcz
    have hle : c ≤ 1 := by
      by_cases hcgt : 2 ≤ c
      · have hmul : 2 * 2 ^ 255 ≤ c * 2 ^ 255 := Nat.mul_le_mul_right _ hcgt
        omega
      · omega
    omega
  have hoa : o = a := by rw [hc1, Nat.one_mul] at hadd; omega
  rw [hoa, Nat.mod_eq_of_lt halt]
  exact ⟨rfl, halt⟩

/-- Reuse `Curve25519Proof.fe_to_bytes_spec` on `Canonical51` by observing that
    `field_fe_to_bytes` with `TightBound` limbs runs Phase 1 (producing `Canonical51`
    limbs `x12..x20` representing `eval51 a % p25519`) and then Phase 2 identically to
    `field_fe_to_bytes` on the already-reduced `Canonical51` limbs `x12..x20`! -/
private theorem fe_to_bytes_phase1_canon (a0 a1 a2 a3 a4 : U64)
    (ht : TightBound a0 a1 a2 a3 a4) :
    ∃ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21,
      field__subborrowx_u51 (0 : U8) a0 (2251799813685229 : U64) = .ok (x1, x2) ∧
      field__subborrowx_u51 x2 a1 (2251799813685247 : U64) = .ok (x3, x4) ∧
      field__subborrowx_u51 x4 a2 (2251799813685247 : U64) = .ok (x5, x6) ∧
      field__subborrowx_u51 x6 a3 (2251799813685247 : U64) = .ok (x7, x8) ∧
      field__subborrowx_u51 x8 a4 (2251799813685247 : U64) = .ok (x9, x10) ∧
      fiat_cmovznz_u64 x10 (0 : U64) (18446744073709551615 : U64) =
        .ok (if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)) ∧
      field__addcarryx_u51 (0 : U8) x1 ((if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)) &&& (2251799813685229 : U64)) = .ok (x12, x13) ∧
      field__addcarryx_u51 x13 x3 ((if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)) &&& (2251799813685247 : U64)) = .ok (x14, x15) ∧
      field__addcarryx_u51 x15 x5 ((if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)) &&& (2251799813685247 : U64)) = .ok (x16, x17) ∧
      field__addcarryx_u51 x17 x7 ((if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)) &&& (2251799813685247 : U64)) = .ok (x18, x19) ∧
      field__addcarryx_u51 x19 x9 ((if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)) &&& (2251799813685247 : U64)) = .ok (x20, x21) ∧
      Canonical51 x12 x14 x16 x18 x20 ∧
      eval51 x12 x14 x16 x18 x20 = eval51 a0 a1 a2 a3 a4 % p25519 ∧
      eval51 x12 x14 x16 x18 x20 < p25519 := by
  rcases ht with ⟨ta0, ta1, ta2, ta3, ta4⟩
  have hp0 : (2251799813685229 : U64).toNat = 2 ^ 51 - 19 := by decide
  have hpm : (2251799813685247 : U64).toNat = 2 ^ 51 - 1 := by decide
  obtain ⟨x1, x2, hs0, hx1_lt, hx2_le, hx12⟩ :=
    subborrowx_u51_tight (0 : U8) a0 (2251799813685229 : U64) (by decide) ta0 (by omega) (by omega)
  obtain ⟨x3, x4, hs1, hx3_lt, hx4_le, hx34⟩ :=
    subborrowx_u51_tight x2 a1 (2251799813685247 : U64) hx2_le ta1 (by omega) (by omega)
  obtain ⟨x5, x6, hs2, hx5_lt, hx6_le, hx56⟩ :=
    subborrowx_u51_tight x4 a2 (2251799813685247 : U64) hx4_le ta2 (by omega) (by omega)
  obtain ⟨x7, x8, hs3, hx7_lt, hx8_le, hx78⟩ :=
    subborrowx_u51_tight x6 a3 (2251799813685247 : U64) hx6_le ta3 (by omega) (by omega)
  obtain ⟨x9, x10, hs4, hx9_lt, hx10_le, hx910⟩ :=
    subborrowx_u51_tight x8 a4 (2251799813685247 : U64) hx8_le ta4 (by omega) (by omega)
  let x11 := if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)
  have hcm := fiat_cmovznz_u64_spec x10 (0 : U64) (18446744073709551615 : U64) hx10_le
  have hm0 : (x11 &&& (2251799813685229 : U64)).toNat < 2 ^ 51 := by
    dsimp only [x11]; by_cases h10 : x10 == (0 : U8) <;> simp [h10] <;> decide
  have hmm : (x11 &&& (2251799813685247 : U64)).toNat < 2 ^ 51 := by
    dsimp only [x11]; by_cases h10 : x10 == (0 : U8) <;> simp [h10] <;> decide
  obtain ⟨x12, x13, ha0c, hx12_lt, hx13_le, hx123⟩ :=
    field_addcarryx_u51_spec (0 : U8) x1 (x11 &&& (2251799813685229 : U64)) (by decide) hx1_lt hm0
  obtain ⟨x14, x15, ha1c, hx14_lt, hx15_le, hx145⟩ :=
    field_addcarryx_u51_spec x13 x3 (x11 &&& (2251799813685247 : U64)) hx13_le hx3_lt hmm
  obtain ⟨x16, x17, ha2c, hx16_lt, hx17_le, hx167⟩ :=
    field_addcarryx_u51_spec x15 x5 (x11 &&& (2251799813685247 : U64)) hx15_le hx5_lt hmm
  obtain ⟨x18, x19, ha3c, hx18_lt, hx19_le, hx189⟩ :=
    field_addcarryx_u51_spec x17 x7 (x11 &&& (2251799813685247 : U64)) hx17_le hx7_lt hmm
  obtain ⟨x20, x21, ha4c, hx20_lt, hx21_le, hx201⟩ :=
    field_addcarryx_u51_spec x19 x9 (x11 &&& (2251799813685247 : U64)) hx19_le hx9_lt hmm
  have hsub_tot :
      (eval51 x1 x3 x5 x7 x9 : Int) - (x10.toNat : Int) * 2 ^ 255 =
      (eval51 a0 a1 a2 a3 a4 : Int) - (p25519 : Int) := by
    unfold eval51 p25519
    rw [hp0] at hx12; rw [hpm] at hx34 hx56 hx78 hx910
    exact sub_p25519_tot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx12 hx34 hx56 hx78 hx910
  have hev_a : eval51 a0 a1 a2 a3 a4 < 2 * p25519 :=
    eval51_tight_lt_2p a0 a1 a2 a3 a4 ⟨ta0, ta1, ta2, ta3, ta4⟩
  have hev_x : eval51 x1 x3 x5 x7 x9 < 2 ^ 255 :=
    eval51_canon_lt_255 _ _ _ _ _ hx1_lt hx3_lt hx5_lt hx7_lt hx9_lt
  have hev_o : eval51 x12 x14 x16 x18 x20 < 2 ^ 255 :=
    eval51_canon_lt_255 _ _ _ _ _ hx12_lt hx14_lt hx16_lt hx18_lt hx20_lt
  have hred : eval51 x12 x14 x16 x18 x20 = eval51 a0 a1 a2 a3 a4 % p25519 ∧
      eval51 x12 x14 x16 x18 x20 < p25519 := by
    by_cases h10 : x10 == (0 : U8)
    · have hx10_0 : x10.toNat = 0 := by have := beq_iff_eq.mp h10; simp [this]
      have hx11_0 : x11 = (0 : U64) := by dsimp only [x11]; simp [h10]
      have hm0_0 : (x11 &&& (2251799813685229 : U64)).toNat = 0 := by rw [hx11_0]; decide
      have hmm_0 : (x11 &&& (2251799813685247 : U64)).toNat = 0 := by rw [hx11_0]; decide
      rw [hm0_0] at hx123; rw [hmm_0] at hx145 hx167 hx189 hx201
      have hadd_tot : eval51 x12 x14 x16 x18 x20 + x21.toNat * 2 ^ 255 = eval51 x1 x3 x5 x7 x9 := by
        unfold eval51
        have h := add_limbs5_tot _ _ _ _ _ _ _ _ _ _ 0 0 0 0 0 _ _ _ _ _ hx123 hx145 hx167 hx189 hx201
        have hz : 0 + 0 * 2 ^ 51 + 0 * 2 ^ 102 + 0 * 2 ^ 153 + 0 * 2 ^ 204 = 0 := rfl
        rw [hz, Nat.add_zero] at h; exact h
      have hsub0 : (eval51 x1 x3 x5 x7 x9 : Int) = (eval51 a0 a1 a2 a3 a4 : Int) - (p25519 : Int) := by
        rw [hx10_0, Int.ofNat_zero, Int.zero_mul, Int.sub_zero] at hsub_tot; exact hsub_tot
      exact red_tight_zero _ _ _ _ hev_a hev_x hev_o hsub0 hadd_tot
    · have hx10_1 : x10.toNat = 1 :=
        Nat.le_antisymm hx10_le (Nat.pos_of_ne_zero fun h => h10 (beq_iff_eq.mpr (UInt8.toNat_inj.mp h)))
      have hx11_all : x11 = (18446744073709551615 : U64) := by dsimp only [x11]; simp [h10]
      have hm0_v : (x11 &&& (2251799813685229 : U64)).toNat = 2 ^ 51 - 19 := by rw [hx11_all]; decide
      have hmm_v : (x11 &&& (2251799813685247 : U64)).toNat = 2 ^ 51 - 1 := by rw [hx11_all]; decide
      rw [hm0_v] at hx123; rw [hmm_v] at hx145 hx167 hx189 hx201
      have hadd_tot : eval51 x12 x14 x16 x18 x20 + x21.toNat * 2 ^ 255 = eval51 x1 x3 x5 x7 x9 + p25519 := by
        unfold eval51
        have h := add_limbs5_tot _ _ _ _ _ _ _ _ _ _ (2 ^ 51 - 19) (2 ^ 51 - 1) (2 ^ 51 - 1) (2 ^ 51 - 1) (2 ^ 51 - 1)
          _ _ _ _ _ hx123 hx145 hx167 hx189 hx201
        have hp_eq : (2 ^ 51 - 19) + (2 ^ 51 - 1) * 2 ^ 51 + (2 ^ 51 - 1) * 2 ^ 102 +
            (2 ^ 51 - 1) * 2 ^ 153 + (2 ^ 51 - 1) * 2 ^ 204 = p25519 := by unfold p25519; decide
        rw [hp_eq] at h; exact h
      have hsub1 : (eval51 x1 x3 x5 x7 x9 : Int) - (2 ^ 255 : Int) = (eval51 a0 a1 a2 a3 a4 : Int) - (p25519 : Int) := by
        rw [hx10_1, Int.ofNat_one, Int.one_mul] at hsub_tot; exact hsub_tot
      exact red_tight_one _ _ _ _ hev_x hev_o hsub1 hadd_tot
  exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21,
    hs0, hs1, hs2, hs3, hs4, hcm, ha0c, ha1c, ha2c, ha3c, ha4c,
    ⟨hx12_lt, hx14_lt, hx16_lt, hx18_lt, hx20_lt⟩, hred.1, hred.2⟩

/-- When limbs `x12..x20` are already `< p25519` (and `Canonical51`), Phase 1 of `fe_to_bytes`
    is the identity on `(x12, x14, x16, x18, x20)`. -/
private theorem fe_to_bytes_phase1_id (c0 c1 c2 c3 c4 : U64)
    (hc : Canonical51 c0 c1 c2 c3 c4) (hlt : eval51 c0 c1 c2 c3 c4 < p25519) :
    ∃ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x15 x17 x19 x21,
      field__subborrowx_u51 (0 : U8) c0 (2251799813685229 : U64) = .ok (x1, x2) ∧
      field__subborrowx_u51 x2 c1 (2251799813685247 : U64) = .ok (x3, x4) ∧
      field__subborrowx_u51 x4 c2 (2251799813685247 : U64) = .ok (x5, x6) ∧
      field__subborrowx_u51 x6 c3 (2251799813685247 : U64) = .ok (x7, x8) ∧
      field__subborrowx_u51 x8 c4 (2251799813685247 : U64) = .ok (x9, x10) ∧
      fiat_cmovznz_u64 x10 (0 : U64) (18446744073709551615 : U64) =
        .ok (if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)) ∧
      field__addcarryx_u51 (0 : U8) x1 ((if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)) &&& (2251799813685229 : U64)) = .ok (c0, x13) ∧
      field__addcarryx_u51 x13 x3 ((if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)) &&& (2251799813685247 : U64)) = .ok (c1, x15) ∧
      field__addcarryx_u51 x15 x5 ((if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)) &&& (2251799813685247 : U64)) = .ok (c2, x17) ∧
      field__addcarryx_u51 x17 x7 ((if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)) &&& (2251799813685247 : U64)) = .ok (c3, x19) ∧
      field__addcarryx_u51 x19 x9 ((if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)) &&& (2251799813685247 : U64)) = .ok (c4, x21) := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, o0, x13, o1, x15, o2, x17, o3, x19, o4, x21,
    hs0, hs1, hs2, hs3, hs4, hcm, ha0, ha1, ha2, ha3, ha4, hco, hev, _⟩ :=
    fe_to_bytes_phase1_canon c0 c1 c2 c3 c4 (canonical_to_tight hc)
  rw [Nat.mod_eq_of_lt hlt] at hev
  -- Two Canonical51 representations with equal eval51 have equal limbs!
  rcases hc with ⟨hc0, hc1, hc2, hc3, hc4⟩
  rcases hco with ⟨ho0, ho1, ho2, ho3, ho4⟩
  unfold eval51 at hev
  have heq_nat : o0.toNat = c0.toNat ∧ o1.toNat = c1.toNat ∧ o2.toNat = c2.toNat ∧
      o3.toNat = c3.toNat ∧ o4.toNat = c4.toNat := by omega
  have h0 : o0 = c0 := UInt64.toNat_inj.mp heq_nat.1
  have h1 : o1 = c1 := UInt64.toNat_inj.mp heq_nat.2.1
  have h2 : o2 = c2 := UInt64.toNat_inj.mp heq_nat.2.2.1
  have h3 : o3 = c3 := UInt64.toNat_inj.mp heq_nat.2.2.2.1
  have h4 : o4 = c4 := UInt64.toNat_inj.mp heq_nat.2.2.2.2
  subst h0; subst h1; subst h2; subst h3; subst h4
  exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x13, x15, x17, x19, x21,
    hs0, hs1, hs2, hs3, hs4, hcm, ha0, ha1, ha2, ha3, ha4⟩

theorem field_fe_to_bytes_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : bytes32Alloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (ht : TightBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_to_bytes h out1 arg1 = .ok h' ∧ bytes32Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ bs : Fin 32 → U8, bytes32At h' out1 bs ∧
        evalBytes32 bs = eval51 a0 a1 a2 a3 a4 % p25519 ∧
        evalBytes32 bs < p25519 := by
  -- Run Phase 1 on (a0..a4) -> canonical (c0..c4) = eval51 a % p25519
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, c0, x13, c1, x15, c2, x17, c3, x19, c4, x21,
    hs0, hs1, hs2, hs3, hs4, hcm, ha0, ha1, ha2, ha3, ha4, hcc, hev_c, hlt_c⟩ :=
    fe_to_bytes_phase1_canon a0 a1 a2 a3 a4 ht
  -- Construct a fresh auxiliary heap holding (c0..c4) at a fresh slot to reuse Curve25519Proof.fe_to_bytes_spec!
  let freshId : AllocId := out1.alloc + 1
  have hne : freshId ≠ out1.alloc := Nat.succ_ne_self out1.alloc
  let hAux0 : SepHeap := fun k => if k = out1.alloc then h out1.alloc else none
  have hAux0_out : bytes32Alloc hAux0 out1 := by
    rcases hout with ⟨hp, blk, hl, hsz⟩
    exact ⟨hp, blk, by dsimp only [hAux0]; simp [hl], hsz⟩
  have hAux0_none : hAux0 freshId = none := by dsimp only [hAux0]; simp [hne]
  obtain ⟨hAux1, halloc, hfe1, hfr1⟩ := allocBlock_spec (h := hAux0) (id := freshId) (sz := 40) hAux0_none
  let pC : Ptr := { alloc := freshId, offset := (0 : I64) }
  have hpC_alloc : feAlloc hAux1 pC := by
    rcases hfe1 with ⟨blk, hl, hsz⟩; exact ⟨rfl, blk, hl, by omega⟩
  obtain ⟨hAux2, _, _, hpC_at, hfr2⟩ := writeFe5Limbs_spec hpC_alloc c0 c1 c2 c3 c4
  have hAux2_out : bytes32Alloc hAux2 out1 :=
    bytes32Alloc_of_frame (bytes32Alloc_of_frame hAux0_out (hfr1 out1.alloc hne.symm)) (hfr2 out1.alloc hne.symm)
  obtain ⟨hAux3, htb_c, hout_c, hfr_c, bs, hbs_c, hev_bs, hlt_bs⟩ :=
    Curve25519Proof.fe_to_bytes_spec hAux2 out1 pC c0 c1 c2 c3 c4 hAux2_out hpC_at hcc
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y13, y15, y17, y19, y21,
    hs0', hs1', hs2', hs3', hs4', hcm', ha0', ha1', ha2', ha3', ha4'⟩ :=
    fe_to_bytes_phase1_id c0 c1 c2 c3 c4 hcc hlt_c
  have hsame_out : hAux2 out1.alloc = h out1.alloc := by
    rw [hfr2 out1.alloc hne.symm, hfr1 out1.alloc hne.symm]
    dsimp only [hAux0]; simp
  let Preserves (f : SepHeap → Result SepHeap) : Prop :=
    ∀ (h1 h2 : SepHeap), h1 out1.alloc = h2 out1.alloc →
      match f h1, f h2 with
      | .ok h1', .ok h2' => h1' out1.alloc = h2' out1.alloc ∧
          (∀ k ≠ out1.alloc, h1' k = h1 k) ∧ (∀ k ≠ out1.alloc, h2' k = h2 k)
      | .ub _, .ub _ => True
      | _, _ => False
  have hstep_tr : ∀ (i : I64) (v : U8), Preserves (fun hX => writeArrByte hX out1 32 i v) := by
    intro i v h1 h2 heq
    dsimp only
    unfold writeArrByte
    by_cases hcond : (i.toInt < 0 || i.toInt ≥ (32 : Nat)) = true
    · simp only [hcond, ↓reduceIte]
    · simp only [hcond]
      cases hp : ptrAdd out1 i with
      | ub _ => simp [bind]
      | ok q =>
        have hqa := ptrAdd_eq_ok_alloc hp
        simp only [bind_ok_eq]
        unfold writeByte
        rw [hqa, heq]
        cases h2 out1.alloc with
        | none => trivial
        | some blk =>
          by_cases hneg : q.offset.toInt < 0
          · simp [hneg]
          · simp only [hneg, ↓reduceIte]
            by_cases hlt : q.offset.toInt.toNat < blk.size
            · simp only [hlt, ↓reduceDIte]
              refine ⟨by simp, fun k hk => by simp [hk], fun k hk => by simp [hk]⟩
            · simp only [hlt, ↓reduceDIte]; trivial
  have hbind_tr : ∀ (f g : SepHeap → Result SepHeap),
      Preserves f → Preserves g → Preserves (fun hX => f hX >>= g) := by
    intro f g hf hg h1 h2 heq
    dsimp only
    have h12 := hf h1 h2 heq
    cases hf1 : f h1 with
    | ub e1 =>
      rw [hf1] at h12
      cases hf2 : f h2 with
      | ub e2 => simp [bind]
      | ok _ => rw [hf2] at h12; exact False.elim h12
    | ok h1a =>
      rw [hf1] at h12
      cases hf2 : f h2 with
      | ub _ => rw [hf2] at h12; exact False.elim h12
      | ok h2a =>
        rw [hf2] at h12
        simp only [bind_ok_eq]
        have hg12 := hg h1a h2a h12.1
        cases hg1 : g h1a with
        | ub _ =>
          rw [hg1] at hg12
          cases hg2 : g h2a with
          | ub _ => trivial
          | ok _ => rw [hg2] at hg12; exact False.elim hg12
        | ok h1b =>
          rw [hg1] at hg12
          cases hg2 : g h2a with
          | ub _ => rw [hg2] at hg12; exact False.elim hg12
          | ok h2b =>
            rw [hg2] at hg12
            exact ⟨hg12.1, fun k hk => (hg12.2.1 k hk).trans (h12.2.1 k hk),
              fun k hk => (hg12.2.2 k hk).trans (h12.2.2 k hk)⟩
  have hwrite32 : ∀ {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : U8} {h2' : SepHeap},
      (writeArrByte hAux2 out1 32 (0 : I64) v0 >>= fun hX =>
        writeArrByte hX out1 32 (1 : I64) v1 >>= fun hX =>
        writeArrByte hX out1 32 (2 : I64) v2 >>= fun hX =>
        writeArrByte hX out1 32 (3 : I64) v3 >>= fun hX =>
        writeArrByte hX out1 32 (4 : I64) v4 >>= fun hX =>
        writeArrByte hX out1 32 (5 : I64) v5 >>= fun hX =>
        writeArrByte hX out1 32 (6 : I64) v6 >>= fun hX =>
        writeArrByte hX out1 32 (7 : I64) v7 >>= fun hX =>
        writeArrByte hX out1 32 (8 : I64) v8 >>= fun hX =>
        writeArrByte hX out1 32 (9 : I64) v9 >>= fun hX =>
        writeArrByte hX out1 32 (10 : I64) v10 >>= fun hX =>
        writeArrByte hX out1 32 (11 : I64) v11 >>= fun hX =>
        writeArrByte hX out1 32 (12 : I64) v12 >>= fun hX =>
        writeArrByte hX out1 32 (13 : I64) v13 >>= fun hX =>
        writeArrByte hX out1 32 (14 : I64) v14 >>= fun hX =>
        writeArrByte hX out1 32 (15 : I64) v15 >>= fun hX =>
        writeArrByte hX out1 32 (16 : I64) v16 >>= fun hX =>
        writeArrByte hX out1 32 (17 : I64) v17 >>= fun hX =>
        writeArrByte hX out1 32 (18 : I64) v18 >>= fun hX =>
        writeArrByte hX out1 32 (19 : I64) v19 >>= fun hX =>
        writeArrByte hX out1 32 (20 : I64) v20 >>= fun hX =>
        writeArrByte hX out1 32 (21 : I64) v21 >>= fun hX =>
        writeArrByte hX out1 32 (22 : I64) v22 >>= fun hX =>
        writeArrByte hX out1 32 (23 : I64) v23 >>= fun hX =>
        writeArrByte hX out1 32 (24 : I64) v24 >>= fun hX =>
        writeArrByte hX out1 32 (25 : I64) v25 >>= fun hX =>
        writeArrByte hX out1 32 (26 : I64) v26 >>= fun hX =>
        writeArrByte hX out1 32 (27 : I64) v27 >>= fun hX =>
        writeArrByte hX out1 32 (28 : I64) v28 >>= fun hX =>
        writeArrByte hX out1 32 (29 : I64) v29 >>= fun hX =>
        writeArrByte hX out1 32 (30 : I64) v30 >>= fun hX =>
        writeArrByte hX out1 32 (31 : I64) v31) = .ok h2' →
      ∃ h1', (writeArrByte h out1 32 (0 : I64) v0 >>= fun hX =>
        writeArrByte hX out1 32 (1 : I64) v1 >>= fun hX =>
        writeArrByte hX out1 32 (2 : I64) v2 >>= fun hX =>
        writeArrByte hX out1 32 (3 : I64) v3 >>= fun hX =>
        writeArrByte hX out1 32 (4 : I64) v4 >>= fun hX =>
        writeArrByte hX out1 32 (5 : I64) v5 >>= fun hX =>
        writeArrByte hX out1 32 (6 : I64) v6 >>= fun hX =>
        writeArrByte hX out1 32 (7 : I64) v7 >>= fun hX =>
        writeArrByte hX out1 32 (8 : I64) v8 >>= fun hX =>
        writeArrByte hX out1 32 (9 : I64) v9 >>= fun hX =>
        writeArrByte hX out1 32 (10 : I64) v10 >>= fun hX =>
        writeArrByte hX out1 32 (11 : I64) v11 >>= fun hX =>
        writeArrByte hX out1 32 (12 : I64) v12 >>= fun hX =>
        writeArrByte hX out1 32 (13 : I64) v13 >>= fun hX =>
        writeArrByte hX out1 32 (14 : I64) v14 >>= fun hX =>
        writeArrByte hX out1 32 (15 : I64) v15 >>= fun hX =>
        writeArrByte hX out1 32 (16 : I64) v16 >>= fun hX =>
        writeArrByte hX out1 32 (17 : I64) v17 >>= fun hX =>
        writeArrByte hX out1 32 (18 : I64) v18 >>= fun hX =>
        writeArrByte hX out1 32 (19 : I64) v19 >>= fun hX =>
        writeArrByte hX out1 32 (20 : I64) v20 >>= fun hX =>
        writeArrByte hX out1 32 (21 : I64) v21 >>= fun hX =>
        writeArrByte hX out1 32 (22 : I64) v22 >>= fun hX =>
        writeArrByte hX out1 32 (23 : I64) v23 >>= fun hX =>
        writeArrByte hX out1 32 (24 : I64) v24 >>= fun hX =>
        writeArrByte hX out1 32 (25 : I64) v25 >>= fun hX =>
        writeArrByte hX out1 32 (26 : I64) v26 >>= fun hX =>
        writeArrByte hX out1 32 (27 : I64) v27 >>= fun hX =>
        writeArrByte hX out1 32 (28 : I64) v28 >>= fun hX =>
        writeArrByte hX out1 32 (29 : I64) v29 >>= fun hX =>
        writeArrByte hX out1 32 (30 : I64) v30 >>= fun hX =>
        writeArrByte hX out1 32 (31 : I64) v31) = .ok h1' ∧
        h1' out1.alloc = h2' out1.alloc ∧ (∀ k ≠ out1.alloc, h1' k = h k) := by
    intro v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 h2' hf2
    have hpr := hbind_tr _ _ (hstep_tr (0 : I64) v0) (hbind_tr _ _ (hstep_tr (1 : I64) v1)
      (hbind_tr _ _ (hstep_tr (2 : I64) v2) (hbind_tr _ _ (hstep_tr (3 : I64) v3)
      (hbind_tr _ _ (hstep_tr (4 : I64) v4) (hbind_tr _ _ (hstep_tr (5 : I64) v5)
      (hbind_tr _ _ (hstep_tr (6 : I64) v6) (hbind_tr _ _ (hstep_tr (7 : I64) v7)
      (hbind_tr _ _ (hstep_tr (8 : I64) v8) (hbind_tr _ _ (hstep_tr (9 : I64) v9)
      (hbind_tr _ _ (hstep_tr (10 : I64) v10) (hbind_tr _ _ (hstep_tr (11 : I64) v11)
      (hbind_tr _ _ (hstep_tr (12 : I64) v12) (hbind_tr _ _ (hstep_tr (13 : I64) v13)
      (hbind_tr _ _ (hstep_tr (14 : I64) v14) (hbind_tr _ _ (hstep_tr (15 : I64) v15)
      (hbind_tr _ _ (hstep_tr (16 : I64) v16) (hbind_tr _ _ (hstep_tr (17 : I64) v17)
      (hbind_tr _ _ (hstep_tr (18 : I64) v18) (hbind_tr _ _ (hstep_tr (19 : I64) v19)
      (hbind_tr _ _ (hstep_tr (20 : I64) v20) (hbind_tr _ _ (hstep_tr (21 : I64) v21)
      (hbind_tr _ _ (hstep_tr (22 : I64) v22) (hbind_tr _ _ (hstep_tr (23 : I64) v23)
      (hbind_tr _ _ (hstep_tr (24 : I64) v24) (hbind_tr _ _ (hstep_tr (25 : I64) v25)
      (hbind_tr _ _ (hstep_tr (26 : I64) v26) (hbind_tr _ _ (hstep_tr (27 : I64) v27)
      (hbind_tr _ _ (hstep_tr (28 : I64) v28) (hbind_tr _ _ (hstep_tr (29 : I64) v29)
      (hbind_tr _ _ (hstep_tr (30 : I64) v30) (hstep_tr (31 : I64) v31)))))))))))))))))))))))))))))))
      h hAux2 hsame_out.symm
    dsimp only at hpr
    rw [hf2] at hpr
    cases hf1 : (writeArrByte h out1 32 (0 : I64) v0 >>= fun hX =>
        writeArrByte hX out1 32 (1 : I64) v1 >>= fun hX =>
        writeArrByte hX out1 32 (2 : I64) v2 >>= fun hX =>
        writeArrByte hX out1 32 (3 : I64) v3 >>= fun hX =>
        writeArrByte hX out1 32 (4 : I64) v4 >>= fun hX =>
        writeArrByte hX out1 32 (5 : I64) v5 >>= fun hX =>
        writeArrByte hX out1 32 (6 : I64) v6 >>= fun hX =>
        writeArrByte hX out1 32 (7 : I64) v7 >>= fun hX =>
        writeArrByte hX out1 32 (8 : I64) v8 >>= fun hX =>
        writeArrByte hX out1 32 (9 : I64) v9 >>= fun hX =>
        writeArrByte hX out1 32 (10 : I64) v10 >>= fun hX =>
        writeArrByte hX out1 32 (11 : I64) v11 >>= fun hX =>
        writeArrByte hX out1 32 (12 : I64) v12 >>= fun hX =>
        writeArrByte hX out1 32 (13 : I64) v13 >>= fun hX =>
        writeArrByte hX out1 32 (14 : I64) v14 >>= fun hX =>
        writeArrByte hX out1 32 (15 : I64) v15 >>= fun hX =>
        writeArrByte hX out1 32 (16 : I64) v16 >>= fun hX =>
        writeArrByte hX out1 32 (17 : I64) v17 >>= fun hX =>
        writeArrByte hX out1 32 (18 : I64) v18 >>= fun hX =>
        writeArrByte hX out1 32 (19 : I64) v19 >>= fun hX =>
        writeArrByte hX out1 32 (20 : I64) v20 >>= fun hX =>
        writeArrByte hX out1 32 (21 : I64) v21 >>= fun hX =>
        writeArrByte hX out1 32 (22 : I64) v22 >>= fun hX =>
        writeArrByte hX out1 32 (23 : I64) v23 >>= fun hX =>
        writeArrByte hX out1 32 (24 : I64) v24 >>= fun hX =>
        writeArrByte hX out1 32 (25 : I64) v25 >>= fun hX =>
        writeArrByte hX out1 32 (26 : I64) v26 >>= fun hX =>
        writeArrByte hX out1 32 (27 : I64) v27 >>= fun hX =>
        writeArrByte hX out1 32 (28 : I64) v28 >>= fun hX =>
        writeArrByte hX out1 32 (29 : I64) v29 >>= fun hX =>
        writeArrByte hX out1 32 (30 : I64) v30 >>= fun hX =>
        writeArrByte hX out1 32 (31 : I64) v31) with
    | ub _ => rw [hf1] at hpr; exact False.elim hpr
    | ok h1' => rw [hf1] at hpr; exact ⟨h1', rfl, hpr.1, hpr.2.1⟩
  rcases ha with ⟨r0, r1, r2, r3, r4⟩
  rcases hpC_at with ⟨rc0, rc1, rc2, rc3, rc4⟩
  change field_fe_to_bytes hAux2 out1 pC = .ok hAux3 at htb_c
  unfold field_fe_to_bytes at htb_c
  simp only [rc0, rc1, rc2, rc3, rc4, hs0', hs1', hs2', hs3', hs4', hcm',
    ha0', ha1', ha2', ha3', ha4', bind_ok_eq] at htb_c
  have hshl4 := u64Shl_lt (a := c4) (b := (4 : U64)) (by decide)
  have hshl6 := u64Shl_lt (a := c2) (b := (6 : U64)) (by decide)
  have hshl3 := u64Shl_lt (a := c1) (b := (3 : U64)) (by decide)
  have hshr8 : ∀ x : U64, u64Shr x (8 : U64) = .ok (x >>> (8 : U64)) := fun x => u64Shr_lt (by decide)
  simp only [hshl4, hshl6, hshl3, hshr8, bind_ok_eq, result_bind_pure] at htb_c
  obtain ⟨h', hf1, hsame_res, hfr_h⟩ := hwrite32 htb_c
  refine ⟨h', ?_, bytes32Alloc_of_frame hout_c hsame_res, hfr_h, bs,
    bytes32At_of_frame hbs_c hsame_res, ?_, hlt_bs⟩
  · unfold field_fe_to_bytes
    simp only [r0, r1, r2, r3, r4, hs0, hs1, hs2, hs3, hs4, hcm,
      ha0, ha1, ha2, ha3, ha4, hshl4, hshl6, hshl3, hshr8, bind_ok_eq, result_bind_pure]
    exact hf1
  · change evalBytes32 bs = eval51 c0 c1 c2 c3 c4 % p25519 at hev_bs
    rw [hev_bs, hev_c, Nat.mod_mod]

/-! ## `_scalar_bit` specification -/

private theorem scalar_bit_nat_shift (i : I64) (h0 : 0 ≤ i.toInt) (h1 : i.toInt < 256) :
    i64Shr i (3 : I64) = .ok (Int64.ofInt ((i.toInt.toNat / 8 : Nat) : Int)) ∧
    (u64ToU8 (i64ToU64 (i &&& (7 : I64)))).toNat = i.toInt.toNat % 8 := by
  have hi_nat : (i.toInt.toNat : Int) = i.toInt := by omega
  have hshr_ok : i64Shr i (3 : I64) = .ok (i >>> (3 : I64)) := by
    have := i64Shr_lt (a := i) (b := (3 : I64)) (by decide) (by decide)
    simpa only [show Int64.ofInt (3 : I64).toInt = (3 : I64) from rfl] using this
  have hshr_eq : i >>> (3 : I64) = Int64.ofInt ((i.toInt.toNat / 8 : Nat) : Int) := by
    apply Int64.toInt_inj.mp
    rw [int64_toInt_ofInt_of_range (by omega) (by omega)]
    show (i.toBitVec.sshiftRight' (3#64 : BitVec 64)).toInt = _
    rw [BitVec.toInt_sshiftRight']
    have hs3 : (3#64 : BitVec 64).toNat = 3 := rfl
    rw [hs3, Int.shiftRight_eq_div_pow]
    have hibv : i.toBitVec.toInt = (i.toInt.toNat : Int) := by
      change i.toInt = (i.toInt.toNat : Int); omega
    rw [hibv]
    change Int.ofNat (i.toInt.toNat / 8) = _
    rfl
  have hand_eq : (u64ToU8 (i64ToU64 (i &&& (7 : I64)))).toNat = i.toInt.toNat % 8 := by
    rw [u64ToU8_toNat]
    have hbv : (i64ToU64 (i &&& (7 : I64))).toNat = i.toInt.toNat % 8 := by
      unfold i64ToU64
      have h1' : (i &&& (7 : I64)).toUInt64.toNat = (i.toBitVec &&& (7 : BitVec 64)).toNat := rfl
      rw [h1', BitVec.toNat_and]
      have h7 : (7 : BitVec 64).toNat = 2 ^ 3 - 1 := by decide
      rw [h7, Nat.and_two_pow_sub_one_eq_mod]
      have hibv : i.toBitVec.toNat = i.toInt.toNat := by
        have hto : i.toInt = if 2 * i.toBitVec.toNat < 2 ^ 64 then (i.toBitVec.toNat : Int)
            else (i.toBitVec.toNat : Int) - 2 ^ 64 := rfl
        have hlt := i.toBitVec.isLt
        by_cases hc : 2 * i.toBitVec.toNat < 2 ^ 64 <;> simp only [hc, ↓reduceIte] at hto <;> omega
      rw [hibv]
    rw [hbv]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by rw [hshr_ok, hshr_eq], hand_eq⟩

theorem scalar_bit_spec (h : SepHeap) (s : Ptr) (bs : Fin 32 → U8) (i : I64)
    (hs : bytes32At h s bs) (hi0 : 0 ≤ i.toInt) (hi1 : i.toInt < 256) :
    ∃ r : U8, _scalar_bit h s i = .ok r ∧
      r.toNat = scalarBitSpec bs i.toInt.toNat ∧ r.toNat ≤ 1 := by
  have hneg : ¬ (i < (0 : I64)) := by
    intro hlt
    have : i.toInt < (0 : I64).toInt := Int64.lt_iff_toInt_lt.mp hlt
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  obtain ⟨hshr, hand⟩ := scalar_bit_nat_shift i hi0 hi1
  have hdiv_lt : i.toInt.toNat / 8 < 32 := by omega
  have hread := hs ⟨i.toInt.toNat / 8, hdiv_lt⟩
  let sh : U8 := u64ToU8 (i64ToU64 (i &&& (7 : I64)))
  have hsh_lt : sh.toNat < 8 := by dsimp only [sh]; rw [hand]; omega
  have hu8shr := u8Shr_lt (a := bs ⟨i.toInt.toNat / 8, hdiv_lt⟩) (b := sh) hsh_lt
  let r : U8 := (bs ⟨i.toInt.toNat / 8, hdiv_lt⟩ >>> sh) &&& (1 : U8)
  have hr_nat : r.toNat = scalarBitSpec bs i.toInt.toNat := by
    dsimp only [r, scalarBitSpec]
    simp only [hdiv_lt, ↓reduceDIte]
    rw [u8_and_1, UInt8.toNat_shiftRight, Nat.mod_eq_of_lt hsh_lt]
    dsimp only [sh]; rw [hand, Nat.shiftRight_eq_div_pow]
  refine ⟨r, ?_, hr_nat, by rw [hr_nat]; unfold scalarBitSpec; simp only [hdiv_lt, ↓reduceDIte]; omega⟩
  unfold _scalar_bit
  simp only [hneg, ↓reduceIte, hshr, bind_ok_eq]
  rw [hread, bind_ok_eq, hu8shr, bind_ok_eq]
  rfl

/-! ## `field_curve25519/field.odin` primitive specifications -/

theorem field_fe_zero_spec (h : SepHeap) (out1 : Ptr) (hout : feAlloc h out1) :
    ∃ h', field_fe_zero h out1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 0 0 0 0 0 ∧ TightBound 0 0 0 0 0 ∧ eval51 0 0 0 0 0 = 0 := by
  obtain ⟨h', hw, ha', hat', hfr⟩ := writeFe5Limbs_spec hout 0 0 0 0 0
  refine ⟨h', ?_, ha', hfr, hat', ⟨by decide, by decide, by decide, by decide, by decide⟩, rfl⟩
  unfold field_fe_zero
  simp only [result_bind_pure]
  simpa only [writeFe5Limbs] using hw

theorem field_fe_one_spec (h : SepHeap) (out1 : Ptr) (hout : feAlloc h out1) :
    ∃ h', field_fe_one h out1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 1 0 0 0 0 ∧ TightBound 1 0 0 0 0 ∧ eval51 1 0 0 0 0 = 1 := by
  obtain ⟨h', hw, ha', hat', hfr⟩ := writeFe5Limbs_spec hout 1 0 0 0 0
  refine ⟨h', ?_, ha', hfr, hat', ⟨by decide, by decide, by decide, by decide, by decide⟩, rfl⟩
  unfold field_fe_one
  simp only [result_bind_pure]
  simpa only [writeFe5Limbs] using hw

theorem field_fe_set_spec (h : SepHeap) (out1 arg1 : Ptr) (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4) :
    ∃ h', field_fe_set h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 a0 a1 a2 a3 a4 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe5Limbs_spec hout a0 a1 a2 a3 a4
  refine ⟨h', ?_, halloc', hfr, hat'⟩
  unfold field_fe_set
  simp only [ha0, ha1, ha2, ha3, ha4, bind_ok_eq, result_bind_pure]
  simpa only [writeFe5Limbs] using hw

private theorem u64_xor_swap_0 (a c : U64) : a ^^^ (c &&& (0 : U64)) = a := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_zero, Nat.and_zero, Nat.xor_zero]

private theorem u64_xor_swap_1l (a b : U64) :
    a ^^^ ((a ^^^ b) &&& (18446744073709551615 : U64)) = b := by
  rw [u64_and_allones]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_xor, UInt64.toNat_xor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem u64_xor_swap_1r (a b : U64) :
    b ^^^ ((a ^^^ b) &&& (18446744073709551615 : U64)) = a := by
  rw [u64_and_allones]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_xor, UInt64.toNat_xor, Nat.xor_comm a.toNat b.toNat,
    ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem field_fe_cond_swap_spec (h : SepHeap) (out1 out2 : Ptr) (flag : I64)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64)
    (hsep : out1.alloc ≠ out2.alloc)
    (ho1 : feAlloc h out1) (ho2 : feAlloc h out2)
    (ha : feAt h out1 a0 a1 a2 a3 a4) (hb : feAt h out2 b0 b1 b2 b3 b4)
    (hflag : flag = (0 : I64) ∨ flag = (1 : I64)) :
    ∃ h', field_fe_cond_swap h out1 out2 flag = .ok h' ∧
      feAlloc h' out1 ∧ feAlloc h' out2 ∧
      (∀ k, k ≠ out1.alloc → k ≠ out2.alloc → h' k = h k) ∧
      feAt h' out1
        (if flag == (0 : I64) then a0 else b0)
        (if flag == (0 : I64) then a1 else b1)
        (if flag == (0 : I64) then a2 else b2)
        (if flag == (0 : I64) then a3 else b3)
        (if flag == (0 : I64) then a4 else b4) ∧
      feAt h' out2
        (if flag == (0 : I64) then b0 else a0)
        (if flag == (0 : I64) then b1 else a1)
        (if flag == (0 : I64) then b2 else a2)
        (if flag == (0 : I64) then b3 else a3)
        (if flag == (0 : I64) then b4 else a4) := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  rcases ho1 with ⟨hp1, blk10, hl10, hsz10⟩
  rcases ho2 with ⟨hp2, blk20, hl20, hsz20⟩
  let r10 := if flag == (0 : I64) then a0 else b0
  let r20 := if flag == (0 : I64) then b0 else a0
  let r11 := if flag == (0 : I64) then a1 else b1
  let r21 := if flag == (0 : I64) then b1 else a1
  let r12 := if flag == (0 : I64) then a2 else b2
  let r22 := if flag == (0 : I64) then b2 else a2
  let r13 := if flag == (0 : I64) then a3 else b3
  let r23 := if flag == (0 : I64) then b3 else a3
  let r14 := if flag == (0 : I64) then a4 else b4
  let r24 := if flag == (0 : I64) then b4 else a4
  obtain ⟨h1, blk11, hw10, hl11, hs11, hfr1, _, hr1_0⟩ := writeArrU64LE_step (k := 0) (v := r10) hp1 hl10 hsz10 (by decide)
  have hl2_1 : h1 out2.alloc = some blk20 := by rw [hfr1 out2.alloc hsep.symm]; exact hl20
  obtain ⟨h2, blk21, hw20, hl21, hs21, hfr2, _, hr2_0⟩ := writeArrU64LE_step (k := 0) (v := r20) hp2 hl2_1 hsz20 (by decide)
  have hl1_2 : h2 out1.alloc = some blk11 := by rw [hfr2 out1.alloc hsep]; exact hl11
  obtain ⟨h3, blk12, hw11, hl12, hs12, hfr3, ho3, hr3_1⟩ := writeArrU64LE_step (k := 1) (v := r11) hp1 hl1_2 (by omega) (by decide)
  have hl2_3 : h3 out2.alloc = some blk21 := by rw [hfr3 out2.alloc hsep.symm]; exact hl21
  obtain ⟨h4, blk22, hw21, hl22, hs22, hfr4, ho4, hr4_1⟩ := writeArrU64LE_step (k := 1) (v := r21) hp2 hl2_3 (by omega) (by decide)
  have hl1_4 : h4 out1.alloc = some blk12 := by rw [hfr4 out1.alloc hsep]; exact hl12
  obtain ⟨h5, blk13, hw12, hl13, hs13, hfr5, ho5, hr5_2⟩ := writeArrU64LE_step (k := 2) (v := r12) hp1 hl1_4 (by omega) (by decide)
  have hl2_5 : h5 out2.alloc = some blk22 := by rw [hfr5 out2.alloc hsep.symm]; exact hl22
  obtain ⟨h6, blk23, hw22, hl23, hs23, hfr6, ho6, hr6_2⟩ := writeArrU64LE_step (k := 2) (v := r22) hp2 hl2_5 (by omega) (by decide)
  have hl1_6 : h6 out1.alloc = some blk13 := by rw [hfr6 out1.alloc hsep]; exact hl13
  obtain ⟨h7, blk14, hw13, hl14, hs14, hfr7, ho7, hr7_3⟩ := writeArrU64LE_step (k := 3) (v := r13) hp1 hl1_6 (by omega) (by decide)
  have hl2_7 : h7 out2.alloc = some blk23 := by rw [hfr7 out2.alloc hsep.symm]; exact hl23
  obtain ⟨h8, blk24, hw23, hl24, hs24, hfr8, ho8, hr8_3⟩ := writeArrU64LE_step (k := 3) (v := r23) hp2 hl2_7 (by omega) (by decide)
  have hl1_8 : h8 out1.alloc = some blk14 := by rw [hfr8 out1.alloc hsep]; exact hl14
  obtain ⟨h9, blk15, hw14, hl15, hs15, hfr9, ho9, hr9_4⟩ := writeArrU64LE_step (k := 4) (v := r14) hp1 hl1_8 (by omega) (by decide)
  have hl2_9 : h9 out2.alloc = some blk24 := by rw [hfr9 out2.alloc hsep.symm]; exact hl24
  obtain ⟨h10, blk25, hw24, hl25, hs25, hfr10, ho10, hr10_4⟩ := writeArrU64LE_step (k := 4) (v := r24) hp2 hl2_9 (by omega) (by decide)
  have hmask : ∀ x y : U64,
      x ^^^ ((x ^^^ y) &&& (i64ToU64 flag * (18446744073709551615 : U64))) = (if flag == (0 : I64) then x else y) ∧
      y ^^^ ((x ^^^ y) &&& (i64ToU64 flag * (18446744073709551615 : U64))) = (if flag == (0 : I64) then y else x) := by
    intro x y
    rcases hflag with rfl | rfl
    · have hm : i64ToU64 (0 : I64) * (18446744073709551615 : U64) = (0 : U64) := by decide
      simp only [beq_self_eq_true, ↓reduceIte, hm]
      exact ⟨u64_xor_swap_0 x (x ^^^ y), u64_xor_swap_0 y (x ^^^ y)⟩
    · have hm : i64ToU64 (1 : I64) * (18446744073709551615 : U64) = (18446744073709551615 : U64) := by decide
      have hne : ((1 : I64) == (0 : I64)) = false := by decide
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hm]
      exact ⟨u64_xor_swap_1l x y, u64_xor_swap_1r x y⟩
  have h0_eq : (0 : I64) = Int64.ofInt ((0 : Nat) : Int) := rfl
  have h1_eq : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := rfl
  have h2_eq : (2 : I64) = Int64.ofInt ((2 : Nat) : Int) := rfl
  have h3_eq : (3 : I64) = Int64.ofInt ((3 : Nat) : Int) := rfl
  have h4_eq : (4 : I64) = Int64.ofInt ((4 : Nat) : Int) := rfl
  refine ⟨h10, ?_, ⟨hp1, blk15, by rw [hfr10 out1.alloc hsep]; exact hl15, by omega⟩,
    ⟨hp2, blk25, hl25, by omega⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold field_fe_cond_swap
    simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, bind_ok_eq,
      (hmask a0 b0).1, (hmask a0 b0).2, (hmask a1 b1).1, (hmask a1 b1).2,
      (hmask a2 b2).1, (hmask a2 b2).2, (hmask a3 b3).1, (hmask a3 b3).2,
      (hmask a4 b4).1, (hmask a4 b4).2]
    change (writeArrU64LE h out1 5 (Int64.ofInt ((0 : Nat) : Int)) r10 >>= fun h =>
      writeArrU64LE h out2 5 (Int64.ofInt ((0 : Nat) : Int)) r20 >>= fun h =>
      writeArrU64LE h out1 5 (Int64.ofInt ((1 : Nat) : Int)) r11 >>= fun h =>
      writeArrU64LE h out2 5 (Int64.ofInt ((1 : Nat) : Int)) r21 >>= fun h =>
      writeArrU64LE h out1 5 (Int64.ofInt ((2 : Nat) : Int)) r12 >>= fun h =>
      writeArrU64LE h out2 5 (Int64.ofInt ((2 : Nat) : Int)) r22 >>= fun h =>
      writeArrU64LE h out1 5 (Int64.ofInt ((3 : Nat) : Int)) r13 >>= fun h =>
      writeArrU64LE h out2 5 (Int64.ofInt ((3 : Nat) : Int)) r23 >>= fun h =>
      writeArrU64LE h out1 5 (Int64.ofInt ((4 : Nat) : Int)) r14 >>= fun h =>
      writeArrU64LE h out2 5 (Int64.ofInt ((4 : Nat) : Int)) r24 >>= fun h => pure h) = .ok h10
    rw [hw10, bind_ok_eq, hw20, bind_ok_eq, hw11, bind_ok_eq, hw21, bind_ok_eq,
      hw12, bind_ok_eq, hw22, bind_ok_eq, hw13, bind_ok_eq, hw23, bind_ok_eq,
      hw14, bind_ok_eq, hw24, bind_ok_eq]
    rfl
  · intro k hk1 hk2
    rw [hfr10 k hk2, hfr9 k hk1, hfr8 k hk2, hfr7 k hk1, hfr6 k hk2, hfr5 k hk1,
      hfr4 k hk2, hfr3 k hk1, hfr2 k hk2, hfr1 k hk1]
  · change readArrU64LE h10 out1 5 (Int64.ofInt ((0 : Nat) : Int)) = .ok r10
    rw [readArrU64LE_of_frame (hfr10 out1.alloc hsep), ho9 0 (by decide) (by decide),
      readArrU64LE_of_frame (hfr8 out1.alloc hsep), ho7 0 (by decide) (by decide),
      readArrU64LE_of_frame (hfr6 out1.alloc hsep), ho5 0 (by decide) (by decide),
      readArrU64LE_of_frame (hfr4 out1.alloc hsep), ho3 0 (by decide) (by decide),
      readArrU64LE_of_frame (hfr2 out1.alloc hsep), hr1_0]
  · change readArrU64LE h10 out1 5 (Int64.ofInt ((1 : Nat) : Int)) = .ok r11
    rw [readArrU64LE_of_frame (hfr10 out1.alloc hsep), ho9 1 (by decide) (by decide),
      readArrU64LE_of_frame (hfr8 out1.alloc hsep), ho7 1 (by decide) (by decide),
      readArrU64LE_of_frame (hfr6 out1.alloc hsep), ho5 1 (by decide) (by decide),
      readArrU64LE_of_frame (hfr4 out1.alloc hsep), hr3_1]
  · change readArrU64LE h10 out1 5 (Int64.ofInt ((2 : Nat) : Int)) = .ok r12
    rw [readArrU64LE_of_frame (hfr10 out1.alloc hsep), ho9 2 (by decide) (by decide),
      readArrU64LE_of_frame (hfr8 out1.alloc hsep), ho7 2 (by decide) (by decide),
      readArrU64LE_of_frame (hfr6 out1.alloc hsep), hr5_2]
  · change readArrU64LE h10 out1 5 (Int64.ofInt ((3 : Nat) : Int)) = .ok r13
    rw [readArrU64LE_of_frame (hfr10 out1.alloc hsep), ho9 3 (by decide) (by decide),
      readArrU64LE_of_frame (hfr8 out1.alloc hsep), hr7_3]
  · change readArrU64LE h10 out1 5 (Int64.ofInt ((4 : Nat) : Int)) = .ok r14
    rw [readArrU64LE_of_frame (hfr10 out1.alloc hsep), hr9_4]
  · change readArrU64LE h10 out2 5 (Int64.ofInt ((0 : Nat) : Int)) = .ok r20
    rw [ho10 0 (by decide) (by decide), readArrU64LE_of_frame (hfr9 out2.alloc hsep.symm),
      ho8 0 (by decide) (by decide), readArrU64LE_of_frame (hfr7 out2.alloc hsep.symm),
      ho6 0 (by decide) (by decide), readArrU64LE_of_frame (hfr5 out2.alloc hsep.symm),
      ho4 0 (by decide) (by decide), readArrU64LE_of_frame (hfr3 out2.alloc hsep.symm), hr2_0]
  · change readArrU64LE h10 out2 5 (Int64.ofInt ((1 : Nat) : Int)) = .ok r21
    rw [ho10 1 (by decide) (by decide), readArrU64LE_of_frame (hfr9 out2.alloc hsep.symm),
      ho8 1 (by decide) (by decide), readArrU64LE_of_frame (hfr7 out2.alloc hsep.symm),
      ho6 1 (by decide) (by decide), readArrU64LE_of_frame (hfr5 out2.alloc hsep.symm), hr4_1]
  · change readArrU64LE h10 out2 5 (Int64.ofInt ((2 : Nat) : Int)) = .ok r22
    rw [ho10 2 (by decide) (by decide), readArrU64LE_of_frame (hfr9 out2.alloc hsep.symm),
      ho8 2 (by decide) (by decide), readArrU64LE_of_frame (hfr7 out2.alloc hsep.symm), hr6_2]
  · change readArrU64LE h10 out2 5 (Int64.ofInt ((3 : Nat) : Int)) = .ok r23
    rw [ho10 3 (by decide) (by decide), readArrU64LE_of_frame (hfr9 out2.alloc hsep.symm), hr8_3]
  · exact hr10_4

private theorem u64_cond_select_eq (flag : I64) (a b : U64)
    (hflag : flag = (0 : I64) ∨ flag = (1 : I64)) :
    let mask := i64ToU64 flag * (18446744073709551615 : U64)
    ((mask &&& b) ||| ((~~~mask) &&& a)) = (if flag == (0 : I64) then a else b) := by
  dsimp only
  rcases hflag with rfl | rfl
  · have h0 : i64ToU64 (0 : I64) * (18446744073709551615 : U64) = (0 : U64) := by decide
    have h1 : ~~~(0 : U64) = (18446744073709551615 : U64) := by decide
    rw [h0, h1]; simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    have hm : (18446744073709551615 : U64).toNat = 2 ^ 64 - 1 := by decide
    rw [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_and, hm, UInt64.toNat_zero,
      Nat.zero_and, Nat.zero_or, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt a.toNat_lt
  · have h0 : i64ToU64 (1 : I64) * (18446744073709551615 : U64) = (18446744073709551615 : U64) := by decide
    have h1 : ~~~(18446744073709551615 : U64) = (0 : U64) := by decide
    have hne : ((1 : I64) == (0 : I64)) = false := by decide
    rw [h0, h1, hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    have hm : (18446744073709551615 : U64).toNat = 2 ^ 64 - 1 := by decide
    rw [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_and, hm, UInt64.toNat_zero,
      Nat.zero_and, Nat.or_zero, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt b.toNat_lt

theorem field_fe_cond_select_spec (h : SepHeap) (out1 arg1 arg2 : Ptr) (flag : I64)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hb : feAt h arg2 b0 b1 b2 b3 b4)
    (hflag : flag = (0 : I64) ∨ flag = (1 : I64)) :
    ∃ h', field_fe_cond_select h out1 arg1 arg2 flag = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1
        (if flag == (0 : I64) then a0 else b0)
        (if flag == (0 : I64) then a1 else b1)
        (if flag == (0 : I64) then a2 else b2)
        (if flag == (0 : I64) then a3 else b3)
        (if flag == (0 : I64) then a4 else b4) := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe5Limbs_spec hout
    (if flag == (0 : I64) then a0 else b0)
    (if flag == (0 : I64) then a1 else b1)
    (if flag == (0 : I64) then a2 else b2)
    (if flag == (0 : I64) then a3 else b3)
    (if flag == (0 : I64) then a4 else b4)
  refine ⟨h', ?_, halloc', hfr, hat'⟩
  unfold field_fe_cond_select
  simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, bind_ok_eq, result_bind_pure,
    u64_cond_select_eq flag a0 b0 hflag, u64_cond_select_eq flag a1 b1 hflag,
    u64_cond_select_eq flag a2 b2 hflag, u64_cond_select_eq flag a3 b3 hflag,
    u64_cond_select_eq flag a4 b4 hflag]
  simpa only [writeFe5Limbs] using hw

theorem field_fe_carry_opp_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hta : TightBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_carry_opp h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        (eval51 r0 r1 r2 r3 r4 + eval51 a0 a1 a2 a3 a4) % p25519 = 0 := by
  obtain ⟨h1, hopp, ha1, hfr1, m0, m1, m2, m3, m4, hmAt, hmLB, hmVal⟩ :=
    field_fe_opp_spec h out1 arg1 a0 a1 a2 a3 a4 hout ha hta
  obtain ⟨h2, hcar, ha2, hfr2, r0, r1, r2, r3, r4, hrAt, hrTB, hrVal⟩ :=
    field_fe_carry_spec h1 out1 out1 m0 m1 m2 m3 m4 ha1 hmAt hmLB
  refine ⟨h2, ?_, ha2, fun k hk => (hfr2 k hk).trans (hfr1 k hk), r0, r1, r2, r3, r4, hrAt, hrTB, ?_⟩
  · unfold field_fe_carry_opp field_fe_relax_cast
    simp only [pure_bind_eq, bind_ok_eq, hopp, hcar]; rfl
  · rw [Nat.add_mod, hrVal, ← Nat.add_mod, hmVal, Nat.mul_mod_left]

/-! ## `field_fe_from_bytes` (with bit-255 clearing + `Canonical51` / `TightBound`) -/

private theorem evalBytes32Aux_bound (bs : Fin 32 → U8) :
    ∀ n ≤ 32, evalBytes32Aux bs n < 2 ^ (8 * n) := by
  intro n hn
  induction n with
  | zero => simp [evalBytes32Aux]
  | succ k ih =>
    unfold evalBytes32Aux
    have hk : k < 32 := by omega
    simp only [hk, ↓reduceDIte]
    have hih := ih (by omega)
    have hb := (bs ⟨k, hk⟩).toNat_lt
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have hle : (bs ⟨k, hk⟩).toNat ≤ 255 := by omega
    have hmul : (bs ⟨k, hk⟩).toNat * 2 ^ (8 * k) ≤ 255 * 2 ^ (8 * k) := Nat.mul_le_mul_right _ hle
    omega

private theorem evalBytes32_masked_lt_255 (bs : Fin 32 → U8) :
    evalBytes32 (maskTopBit32 bs) < 2 ^ 255 := by
  unfold evalBytes32
  have h31 : evalBytes32Aux (maskTopBit32 bs) 31 < 2 ^ (8 * 31) :=
    evalBytes32Aux_bound (maskTopBit32 bs) 31 (by decide)
  have hstep : evalBytes32Aux (maskTopBit32 bs) 32 =
      evalBytes32Aux (maskTopBit32 bs) 31 + (maskTopBit32 bs ⟨31, by decide⟩).toNat * 2 ^ (8 * 31) := by
    rw [evalBytes32Aux]; simp only [show (31 : Nat) < 32 by decide, ↓reduceDIte]
  have htop : (maskTopBit32 bs ⟨31, by decide⟩).toNat < 128 := by
    unfold maskTopBit32; simp only [↓reduceIte]; rw [u8_and_127]; exact Nat.mod_lt _ (by decide)
  have hpow : 2 ^ 255 = 128 * 2 ^ (8 * 31) := by
    rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_add]
  have hle : (maskTopBit32 bs ⟨31, by decide⟩).toNat ≤ 127 := by omega
  have hmul : (maskTopBit32 bs ⟨31, by decide⟩).toNat * 2 ^ (8 * 31) ≤ 127 * 2 ^ (8 * 31) :=
    Nat.mul_le_mul_right _ hle
  omega

private theorem fe_from_bytes_limbs03_lt (h : SepHeap) (out1 arg1 : Ptr) (bs : Fin 32 → U8)
    (hout : feAlloc h out1) (hbytes : bytes32At h arg1 bs)
    (h' : SepHeap) (r0 r1 r2 r3 r4 : U64)
    (hok : field__fe_from_bytes h out1 arg1 = .ok h')
    (hat : feAt h' out1 r0 r1 r2 r3 r4) :
    r0.toNat < 2 ^ 51 ∧ r1.toNat < 2 ^ 51 ∧ r2.toNat < 2 ^ 51 ∧ r3.toNat < 2 ^ 51 := by
  have hb : ∀ (i : Nat) (hi : i < 32),
      readArrByte h arg1 32 (Int64.ofInt (i : Int)) = .ok (bs ⟨i, hi⟩) := fun i hi => hbytes ⟨i, hi⟩
  have hshl2  : ∀ x, u64Shl x (2  : U64) = .ok (x <<< (2  : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl4  : ∀ x, u64Shl x (4  : U64) = .ok (x <<< (4  : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl5  : ∀ x, u64Shl x (5  : U64) = .ok (x <<< (5  : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl7  : ∀ x, u64Shl x (7  : U64) = .ok (x <<< (7  : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl8  : ∀ x, u64Shl x (8  : U64) = .ok (x <<< (8  : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl10 : ∀ x, u64Shl x (10 : U64) = .ok (x <<< (10 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl12 : ∀ x, u64Shl x (12 : U64) = .ok (x <<< (12 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl13 : ∀ x, u64Shl x (13 : U64) = .ok (x <<< (13 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl15 : ∀ x, u64Shl x (15 : U64) = .ok (x <<< (15 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl16 : ∀ x, u64Shl x (16 : U64) = .ok (x <<< (16 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl18 : ∀ x, u64Shl x (18 : U64) = .ok (x <<< (18 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl20 : ∀ x, u64Shl x (20 : U64) = .ok (x <<< (20 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl21 : ∀ x, u64Shl x (21 : U64) = .ok (x <<< (21 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl23 : ∀ x, u64Shl x (23 : U64) = .ok (x <<< (23 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl24 : ∀ x, u64Shl x (24 : U64) = .ok (x <<< (24 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl26 : ∀ x, u64Shl x (26 : U64) = .ok (x <<< (26 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl28 : ∀ x, u64Shl x (28 : U64) = .ok (x <<< (28 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl29 : ∀ x, u64Shl x (29 : U64) = .ok (x <<< (29 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl31 : ∀ x, u64Shl x (31 : U64) = .ok (x <<< (31 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl32 : ∀ x, u64Shl x (32 : U64) = .ok (x <<< (32 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl34 : ∀ x, u64Shl x (34 : U64) = .ok (x <<< (34 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl36 : ∀ x, u64Shl x (36 : U64) = .ok (x <<< (36 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl37 : ∀ x, u64Shl x (37 : U64) = .ok (x <<< (37 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl39 : ∀ x, u64Shl x (39 : U64) = .ok (x <<< (39 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl40 : ∀ x, u64Shl x (40 : U64) = .ok (x <<< (40 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl42 : ∀ x, u64Shl x (42 : U64) = .ok (x <<< (42 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl44 : ∀ x, u64Shl x (44 : U64) = .ok (x <<< (44 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl45 : ∀ x, u64Shl x (45 : U64) = .ok (x <<< (45 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl47 : ∀ x, u64Shl x (47 : U64) = .ok (x <<< (47 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl48 : ∀ x, u64Shl x (48 : U64) = .ok (x <<< (48 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshl50 : ∀ x, u64Shl x (50 : U64) = .ok (x <<< (50 : U64)) := fun _ => u64Shl_lt (by decide)
  have hshr51 : ∀ x : U64, u64Shr x (51 : U64) = .ok (x >>> (51 : U64)) := fun _ => u64Shr_lt (by decide)
  unfold field__fe_from_bytes at hok
  have hr0  := hb 0  (by decide); have hr1  := hb 1  (by decide); have hr2  := hb 2  (by decide)
  have hr3  := hb 3  (by decide); have hr4  := hb 4  (by decide); have hr5  := hb 5  (by decide)
  have hr6  := hb 6  (by decide); have hr7  := hb 7  (by decide); have hr8  := hb 8  (by decide)
  have hr9  := hb 9  (by decide); have hr10 := hb 10 (by decide); have hr11 := hb 11 (by decide)
  have hr12 := hb 12 (by decide); have hr13 := hb 13 (by decide); have hr14 := hb 14 (by decide)
  have hr15 := hb 15 (by decide); have hr16 := hb 16 (by decide); have hr17 := hb 17 (by decide)
  have hr18 := hb 18 (by decide); have hr19 := hb 19 (by decide); have hr20 := hb 20 (by decide)
  have hr21 := hb 21 (by decide); have hr22 := hb 22 (by decide); have hr23 := hb 23 (by decide)
  have hr24 := hb 24 (by decide); have hr25 := hb 25 (by decide); have hr26 := hb 26 (by decide)
  have hr27 := hb 27 (by decide); have hr28 := hb 28 (by decide); have hr29 := hb 29 (by decide)
  have hr30 := hb 30 (by decide); have hr31 := hb 31 (by decide)
  simp only [show (0 : I64) = Int64.ofInt (0 : Nat) from rfl,
    show (1 : I64) = Int64.ofInt (1 : Nat) from rfl, show (2 : I64) = Int64.ofInt (2 : Nat) from rfl,
    show (3 : I64) = Int64.ofInt (3 : Nat) from rfl, show (4 : I64) = Int64.ofInt (4 : Nat) from rfl,
    show (5 : I64) = Int64.ofInt (5 : Nat) from rfl, show (6 : I64) = Int64.ofInt (6 : Nat) from rfl,
    show (7 : I64) = Int64.ofInt (7 : Nat) from rfl, show (8 : I64) = Int64.ofInt (8 : Nat) from rfl,
    show (9 : I64) = Int64.ofInt (9 : Nat) from rfl, show (10 : I64) = Int64.ofInt (10 : Nat) from rfl,
    show (11 : I64) = Int64.ofInt (11 : Nat) from rfl, show (12 : I64) = Int64.ofInt (12 : Nat) from rfl,
    show (13 : I64) = Int64.ofInt (13 : Nat) from rfl, show (14 : I64) = Int64.ofInt (14 : Nat) from rfl,
    show (15 : I64) = Int64.ofInt (15 : Nat) from rfl, show (16 : I64) = Int64.ofInt (16 : Nat) from rfl,
    show (17 : I64) = Int64.ofInt (17 : Nat) from rfl, show (18 : I64) = Int64.ofInt (18 : Nat) from rfl,
    show (19 : I64) = Int64.ofInt (19 : Nat) from rfl, show (20 : I64) = Int64.ofInt (20 : Nat) from rfl,
    show (21 : I64) = Int64.ofInt (21 : Nat) from rfl, show (22 : I64) = Int64.ofInt (22 : Nat) from rfl,
    show (23 : I64) = Int64.ofInt (23 : Nat) from rfl, show (24 : I64) = Int64.ofInt (24 : Nat) from rfl,
    show (25 : I64) = Int64.ofInt (25 : Nat) from rfl, show (26 : I64) = Int64.ofInt (26 : Nat) from rfl,
    show (27 : I64) = Int64.ofInt (27 : Nat) from rfl, show (28 : I64) = Int64.ofInt (28 : Nat) from rfl,
    show (29 : I64) = Int64.ofInt (29 : Nat) from rfl, show (30 : I64) = Int64.ofInt (30 : Nat) from rfl,
    show (31 : I64) = Int64.ofInt (31 : Nat) from rfl,
    hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14, hr15,
    hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr27, hr28, hr29, hr30, hr31,
    hshl2, hshl4, hshl5, hshl7, hshl8, hshl10, hshl12, hshl13, hshl15, hshl16, hshl18,
    hshl20, hshl21, hshl23, hshl24, hshl26, hshl28, hshl29, hshl31, hshl32, hshl34, hshl36,
    hshl37, hshl39, hshl40, hshl42, hshl44, hshl45, hshl47, hshl48, hshl50,
    hshr51, bind_ok_eq, result_bind_pure] at hok
  obtain ⟨h'', hw, _, hat'', _⟩ := writeFe5Limbs_spec hout _ _ _ _ _
  have hok' : writeFe5Limbs h out1 _ _ _ _ _ = .ok h' := hok
  rw [hw, Result.ok.injEq] at hok'
  subst hok'
  rcases hat with ⟨a0, a1, a2, a3, _⟩
  rcases hat'' with ⟨b0, b1, b2, b3, _⟩
  rw [b0, Result.ok.injEq] at a0
  rw [b1, Result.ok.injEq] at a1
  rw [b2, Result.ok.injEq] at a2
  rw [b3, Result.ok.injEq] at a3
  subst a0; subst a1; subst a2; subst a3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [u64_and_mask51] <;> exact Nat.mod_lt _ (Nat.two_pow_pos 51)

theorem field_fe_from_bytes_spec (h : SepHeap) (stackBase : AllocId) (out1 arg1 : Ptr)
    (bs : Fin 32 → U8)
    (hsf : stackFresh h stackBase 1)
    (hout : feAlloc h out1) (harg : bytes32Alloc h arg1) (hbytes : bytes32At h arg1 bs) :
    ∃ h', field_fe_from_bytes h stackBase out1 arg1 = .ok h' ∧
      feAlloc h' out1 ∧
      stackFresh h' stackBase 1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 = evalBytes32 (maskTopBit32 bs) := by
  have hnone0 : h (stackBase + 0) = none := hsf 0 (by decide)
  have hne_out : out1.alloc ≠ stackBase + 0 := by
    intro heq; rcases hout with ⟨_, blk, hl, _⟩; rw [heq, hnone0] at hl; cases hl
  have hne_arg : arg1.alloc ≠ stackBase + 0 := by
    intro heq; rcases harg with ⟨_, blk, hl, _⟩; rw [heq, hnone0] at hl; cases hl
  obtain ⟨h1, halloc, ⟨blk0, hl0, hsz0⟩, hfr1⟩ := allocBlock_spec (sz := 32) hnone0
  let tmp1 : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have htmp1_alloc : bytes32Alloc h1 tmp1 := ⟨rfl, blk0, hl0, by omega⟩
  have harg1 : bytes32Alloc h1 arg1 := bytes32Alloc_of_frame harg (hfr1 arg1.alloc hne_arg)
  have hbytes1 : bytes32At h1 arg1 bs := bytes32At_of_frame hbytes (hfr1 arg1.alloc hne_arg)
  obtain ⟨h2, hcopy, htmp2_alloc, htmp2_at, hfr2⟩ := copyBytes_32_spec htmp1_alloc harg1 hbytes1
  have hread31 : readArrByte h2 tmp1 32 (31 : I64) = .ok (bs ⟨31, by decide⟩) :=
    htmp2_at ⟨31, by decide⟩
  obtain ⟨h3, hwrite31, htmp3_alloc, htmp3_at, hfr3⟩ :=
    writeArrByte_32_step (j := 31) (v := bs ⟨31, by decide⟩ &&& (127 : U8)) htmp2_alloc htmp2_at (by decide)
  have htmp3_mask : bytes32At h3 tmp1 (maskTopBit32 bs) := by
    intro i
    have hi := htmp3_at i
    have heq : (if i.val = 31 then bs ⟨31, by decide⟩ &&& (127 : U8) else bs i) = maskTopBit32 bs i := by
      unfold maskTopBit32
      by_cases h31 : i.val = 31
      · simp only [h31, ↓reduceIte]
        have : i = ⟨31, by decide⟩ := Fin.ext h31
        rw [this]
      · simp [h31]
    rw [← heq]; exact hi
  have hout3 : feAlloc h3 out1 :=
    feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame hout (hfr1 out1.alloc hne_out))
      (hfr2 out1.alloc hne_out)) (hfr3 out1.alloc hne_out)
  obtain ⟨h4, hfb, hout4, hfr4, r0, r1, r2, r3, r4, hrAt4, _, hrVal4⟩ :=
    field__fe_from_bytes_spec h3 out1 tmp1 (maskTopBit32 bs) hout3 htmp3_mask
  have hlt03 := fe_from_bytes_limbs03_lt h3 out1 tmp1 (maskTopBit32 bs) hout3 htmp3_mask h4 r0 r1 r2 r3 r4 hfb hrAt4
  have hr4_lt : r4.toNat < 2 ^ 51 := by
    have hlt255 := evalBytes32_masked_lt_255 bs
    rw [← hrVal4] at hlt255
    unfold eval51 at hlt255
    have h255 : 2 ^ 51 * 2 ^ 204 = 2 ^ 255 := (Nat.pow_add 2 51 204).symm
    omega
  have htb : TightBound r0 r1 r2 r3 r4 :=
    canonical_to_tight ⟨hlt03.1, hlt03.2.1, hlt03.2.2.1, hlt03.2.2.2, hr4_lt⟩
  have htmp4_alloc : bytes32Alloc h4 tmp1 :=
    bytes32Alloc_of_frame htmp3_alloc (hfr4 tmp1.alloc hne_out.symm)
  obtain ⟨h5, hzero, ⟨blk5, hl5, _⟩, hfr5⟩ := zeroBytes_spec (p := tmp1) (n := 32) rfl htmp4_alloc.2
  obtain ⟨h6, hfree, hnone6, hfr6⟩ := freeBlock_spec (h := h5) (id := stackBase + 0) ⟨blk5, hl5⟩
  have hfr_all : ∀ k ≠ out1.alloc, h6 k = h k := by
    intro k hk
    by_cases hks : k = stackBase + 0
    · rw [hks, hnone6, hnone0]
    · rw [hfr6 k hks, hfr5 k hks, hfr4 k hk, hfr3 k hks, hfr2 k hks, hfr1 k hks]
  refine ⟨h6, ?_, feAlloc_of_frame (feAlloc_of_frame hout4 (hfr5 out1.alloc hne_out)) (hfr6 out1.alloc hne_out),
    ?_, hfr_all, r0, r1, r2, r3, r4,
    feAt_of_frame (feAt_of_frame hrAt4 (hfr5 out1.alloc hne_out)) (hfr6 out1.alloc hne_out), htb, hrVal4⟩
  · unfold field_fe_from_bytes
    dsimp only [tmp1] at hcopy hread31 hwrite31 hfb hzero
    simp only [halloc, hcopy, hread31, bind_ok_eq]
    have h31i : (31 : I64) = Int64.ofInt ((31 : Nat) : Int) := rfl
    rw [h31i, hwrite31, bind_ok_eq, hfb, bind_ok_eq, hzero, bind_ok_eq, hfree]
    rfl
  · intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0]; exact hnone6

/-! ## `field_fe_carry_pow2k`, `field_fe_equal_bytes`, `field_fe_is_negative`, `field_fe_cond_negate`, `field_fe_carry_abs` -/

private theorem pow2k_loop_spec (out1 : Ptr) :
    ∀ (rem cur : Nat) (h : SepHeap) (a0 a1 a2 a3 a4 : U64),
      feAlloc h out1 → feAt h out1 a0 a1 a2 a3 a4 → TightBound a0 a1 a2 a3 a4 →
      ∃ h', rangeLoopNatU64 (ρ := SepHeap) cur rem h
          (fun _ __bst_370 => do
            let __hupd_371 ← field_fe_carry_square __bst_370 out1 (← field_fe_relax_cast __bst_370 out1)
            return LoopStep.cont __hupd_371) = .ok (.done h') ∧
        feAlloc h' out1 ∧
        (∀ k ≠ out1.alloc, h' k = h k) ∧
        ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
          TightBound r0 r1 r2 r3 r4 ∧
          eval51 r0 r1 r2 r3 r4 % p25519 = (eval51 a0 a1 a2 a3 a4 ^ (2 ^ rem)) % p25519 := by
  intro rem
  induction rem with
  | zero =>
    intro cur h a0 a1 a2 a3 a4 hout ha hta
    refine ⟨h, rfl, hout, fun _ _ => rfl, a0, a1, a2, a3, a4, ha, hta, by rw [Nat.pow_zero, Nat.pow_one]⟩
  | succ k ih =>
    intro cur h a0 a1 a2 a3 a4 hout ha hta
    obtain ⟨h1, hsq, hout1, hfr1, b0, b1, b2, b3, b4, hbAt, hbTB, hbVal⟩ :=
      field_fe_carry_square_spec h out1 out1 a0 a1 a2 a3 a4 hout ha (tight_to_loose hta)
    obtain ⟨h2, hloop, hout2, hfr2, r0, r1, r2, r3, r4, hrAt, hrTB, hrVal⟩ :=
      ih (cur + 1) h1 b0 b1 b2 b3 b4 hout1 hbAt hbTB
    refine ⟨h2, ?_, hout2, fun j hj => (hfr2 j hj).trans (hfr1 j hj), r0, r1, r2, r3, r4, hrAt, hrTB, ?_⟩
    · unfold rangeLoopNatU64
      have hbody : (do
          let __hupd_371 ← field_fe_carry_square h out1 (← field_fe_relax_cast h out1)
          return (LoopStep.cont __hupd_371 : LoopStep SepHeap SepHeap)) = .ok (LoopStep.cont h1) := by
        unfold field_fe_relax_cast; simp only [pure_bind_eq, bind_ok_eq, hsq]; rfl
      rw [hbody, bind_ok_eq]
      exact hloop
    · rw [hrVal]
      have hpow_mod : ∀ x y e : Nat, x % p25519 = y % p25519 → (x ^ e) % p25519 = (y ^ e) % p25519 := by
        intro x y e hxy
        induction e with
        | zero => rfl
        | succ m ihm => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihm, hxy, ← Nat.mul_mod]
      rw [hpow_mod _ _ (2 ^ k) hbVal]
      have hsq_pow : eval51 a0 a1 a2 a3 a4 * eval51 a0 a1 a2 a3 a4 = eval51 a0 a1 a2 a3 a4 ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_one]
      rw [hsq_pow, ← Nat.pow_mul, ← Nat.pow_succ']

theorem field_fe_carry_pow2k_spec (h : SepHeap) (out1 arg1 : Ptr) (k : U64)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hla : LooseBound a0 a1 a2 a3 a4) (hk : 1 ≤ k.toNat) :
    ∃ h', field_fe_carry_pow2k h out1 arg1 k = .ok h' ∧ feAlloc h' out1 ∧
      (∀ id ≠ out1.alloc, h' id = h id) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 = (eval51 a0 a1 a2 a3 a4 ^ (2 ^ k.toNat)) % p25519 := by
  have hk0 : (k == (0 : U64)) = false := by
    cases hbeq : (k == (0 : U64))
    · rfl
    · have : k = 0 := beq_iff_eq.mp hbeq
      rw [this] at hk
      have : (0 : U64).toNat = 0 := rfl
      omega
  obtain ⟨h1, hsq1, hout1, hfr1, b0, b1, b2, b3, b4, hbAt, hbTB, hbVal⟩ :=
    field_fe_carry_square_spec h out1 arg1 a0 a1 a2 a3 a4 hout ha hla
  by_cases hk1 : k.toNat = 1
  · refine ⟨h1, ?_, hout1, hfr1, b0, b1, b2, b3, b4, hbAt, hbTB, ?_⟩
    · unfold field_fe_carry_pow2k
      simp only [hk0, Bool.false_eq_true, ↓reduceIte, hsq1, bind_ok_eq]
      unfold rangeLoopU64
      have hlt : ¬ ((1 : U64).toNat < k.toNat) := by
        have : (1 : U64).toNat = 1 := rfl; omega
      simp only [hlt, ↓reduceIte, bind_ok_eq]; rfl
    · rw [hk1, hbVal, show 2 ^ 1 = 2 from rfl, Nat.pow_succ, Nat.pow_one]
  · have hlt : (1 : U64).toNat < k.toNat := by have : (1 : U64).toNat = 1 := rfl; omega
    obtain ⟨h2, hloop, hout2, hfr2, r0, r1, r2, r3, r4, hrAt, hrTB, hrVal⟩ :=
      pow2k_loop_spec out1 (k.toNat - 1) 1 h1 b0 b1 b2 b3 b4 hout1 hbAt hbTB
    refine ⟨h2, ?_, hout2, fun id hid => (hfr2 id hid).trans (hfr1 id hid), r0, r1, r2, r3, r4, hrAt, hrTB, ?_⟩
    · unfold field_fe_carry_pow2k
      simp only [hk0, Bool.false_eq_true, ↓reduceIte, hsq1, bind_ok_eq]
      unfold rangeLoopU64
      simp only [hlt, ↓reduceIte]
      have h1nat : (1 : U64).toNat = 1 := rfl
      rw [h1nat]
      rw [hloop, bind_ok_eq]; rfl
    · rw [hrVal]
      have hpow_mod : ∀ x y e : Nat, x % p25519 = y % p25519 → (x ^ e) % p25519 = (y ^ e) % p25519 := by
        intro x y e hxy
        induction e with
        | zero => rfl
        | succ m ihm => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihm, hxy, ← Nat.mul_mod]
      rw [hpow_mod _ _ (2 ^ (k.toNat - 1)) hbVal]
      have hsq_pow : eval51 a0 a1 a2 a3 a4 * eval51 a0 a1 a2 a3 a4 = eval51 a0 a1 a2 a3 a4 ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_one]
      rw [hsq_pow, ← Nat.pow_mul, ← Nat.pow_succ', show (k.toNat - 1).succ = k.toNat by omega]

private theorem compareBytesCTAux_eq_zero_iff {b1 b2 : Block} {o1 o2 : Nat} (n : Nat)
    (h1 : o1 + n ≤ b1.size) (h2 : o2 + n ≤ b2.size) :
    ∀ (k : Nat) (hk : k ≤ n) (acc : U8),
      compareBytesCTAux b1 b2 o1 o2 h1 h2 k hk acc = (0 : U8) ↔
        acc = (0 : U8) ∧ ∀ j : Nat, (hj1 : n - k ≤ j) → (hj2 : j < n) →
          b1[o1 + j]'(by omega) = b2[o2 + j]'(by omega) := by
  intro k
  induction k with
  | zero =>
    intro hk acc
    unfold compareBytesCTAux
    constructor
    · intro h; exact ⟨h, fun j hj1 hj2 => by omega⟩
    · intro ⟨h, _⟩; exact h
  | succ m ih =>
    intro hk acc
    unfold compareBytesCTAux
    rw [ih (by omega)]
    have hor_zero : ∀ x y : U8, (x ||| y) = (0 : U8) ↔ x = (0 : U8) ∧ y = (0 : U8) := by
      intro x y
      constructor
      · intro h
        have hnat : (x.toNat ||| y.toNat) = 0 := by
          have := congrArg UInt8.toNat h
          rw [UInt8.toNat_or] at this; exact this
        have hx : x.toNat = 0 := by
          have hle : x.toNat ≤ x.toNat ||| y.toNat := Nat.left_le_or
          omega
        have hy : y.toNat = 0 := by
          have hle : y.toNat ≤ x.toNat ||| y.toNat := Nat.right_le_or
          omega
        exact ⟨UInt8.toNat_inj.mp hx, UInt8.toNat_inj.mp hy⟩
      · rintro ⟨rfl, rfl⟩; decide
    have hxor_zero : ∀ x y : U8, (x ^^^ y) = (0 : U8) ↔ x = y := by
      intro x y
      constructor
      · intro h
        apply UInt8.toNat_inj.mp
        have hnat : (x.toNat ^^^ y.toNat) = 0 := by
          have := congrArg UInt8.toNat h
          rw [UInt8.toNat_xor] at this; exact this
        apply Nat.eq_of_testBit_eq
        intro b
        have hb := congrArg (fun z => Nat.testBit z b) hnat
        rw [Nat.testBit_xor, Nat.zero_testBit] at hb
        cases hx : Nat.testBit x.toNat b <;> cases hy : Nat.testBit y.toNat b <;> simp [hx, hy] at hb ⊢
      · rintro rfl
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_xor, Nat.xor_self]; rfl
    rw [hor_zero, hxor_zero]
    constructor
    · rintro ⟨⟨hacc, hcur⟩, hrest⟩
      refine ⟨hacc, fun j hj1 hj2 => ?_⟩
      by_cases hje : j = n - (m + 1)
      · subst hje; exact hcur
      · exact hrest j (by omega) hj2
    · rintro ⟨hacc, hall⟩
      exact ⟨⟨hacc, hall (n - (m + 1)) (by omega) (by omega)⟩,
        fun j hj1 hj2 => hall j (by omega) hj2⟩

private theorem evalBytes32_inj (bs1 bs2 : Fin 32 → U8)
    (heq : evalBytes32 bs1 = evalBytes32 bs2) : ∀ i : Fin 32, bs1 i = bs2 i := by
  have haux : ∀ n (hn : n ≤ 32), evalBytes32Aux bs1 n = evalBytes32Aux bs2 n →
      ∀ j (hj : j < n), bs1 ⟨j, by omega⟩ = bs2 ⟨j, by omega⟩ := by
    intro n
    induction n with
    | zero => intro _ _ j hj; omega
    | succ k ih =>
      intro hle heq'
      have hk : k < 32 := by omega
      unfold evalBytes32Aux at heq'
      simp only [hk, ↓reduceDIte] at heq'
      have hb1 := evalBytes32Aux_bound bs1 k (by omega)
      have hb2 := evalBytes32Aux_bound bs2 k (by omega)
      have hmod : evalBytes32Aux bs1 k = evalBytes32Aux bs2 k := by
        have hm1 := congrArg (· % 2 ^ (8 * k)) heq'
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hm1
        exact hm1
      have htop : (bs1 ⟨k, hk⟩).toNat = (bs2 ⟨k, hk⟩).toNat := by
        rw [hmod] at heq'
        have hpos : 0 < 2 ^ (8 * k) := Nat.two_pow_pos (8 * k)
        exact Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel heq')
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact UInt8.toNat_inj.mp htop
      · exact ih (by omega) hmod j (by omega)
  intro i
  exact haux 32 (Nat.le_refl 32) heq i.val i.isLt

theorem field_fe_equal_bytes_spec (h : SepHeap) (stackBase : AllocId) (arg1 arg2 : Ptr)
    (a0 a1 a2 a3 a4 : U64) (bs2 : Fin 32 → U8)
    (hsf : stackFresh h stackBase 1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hta : TightBound a0 a1 a2 a3 a4)
    (harg2 : bytes32Alloc h arg2) (hbs2 : bytes32At h arg2 bs2) :
    ∃ ret h', field_fe_equal_bytes h stackBase arg1 arg2 = .ok (ret, h') ∧
      (∀ k, h' k = h k) ∧
      ret = (if eval51 a0 a1 a2 a3 a4 % p25519 = evalBytes32 bs2 then (1 : I64) else (0 : I64)) := by
  have hnone0 : h (stackBase + 0) = none := hsf 0 (by decide)
  have hne_a1 : arg1.alloc ≠ stackBase + 0 := feAt_alloc_ne_of_none ha hnone0
  have hne_a2 : arg2.alloc ≠ stackBase + 0 := by
    intro heq; rcases harg2 with ⟨_, blk, hl, _⟩; rw [heq, hnone0] at hl; cases hl
  obtain ⟨h1, halloc, ⟨blk0, hl0, hsz0⟩, hfr1⟩ := allocBlock_spec (sz := 32) hnone0
  let tmp1 : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have htmp1_alloc : bytes32Alloc h1 tmp1 := ⟨rfl, blk0, hl0, by omega⟩
  have ha1 : feAt h1 arg1 a0 a1 a2 a3 a4 := feAt_of_frame ha (hfr1 arg1.alloc hne_a1)
  obtain ⟨h2, htb, htmp2_alloc, hfr2, bs1, hbs1, hev1, _⟩ :=
    field_fe_to_bytes_spec h1 tmp1 arg1 a0 a1 a2 a3 a4 htmp1_alloc ha1 hta
  have harg2_2 : bytes32Alloc h2 arg2 :=
    bytes32Alloc_of_frame (bytes32Alloc_of_frame harg2 (hfr1 arg2.alloc hne_a2)) (hfr2 arg2.alloc hne_a2)
  have hbs2_2 : bytes32At h2 arg2 bs2 :=
    bytes32At_of_frame (bytes32At_of_frame hbs2 (hfr1 arg2.alloc hne_a2)) (hfr2 arg2.alloc hne_a2)
  -- Compare bytes CT
  rcases htmp2_alloc with ⟨ht0, b1, hb1l, hb1sz⟩
  rcases harg2_2 with ⟨ha20, b2, hb2l, hb2sz⟩
  have hget : ∀ (hX : SepHeap) (p : Ptr) (blk : Block) (bs : Fin 32 → U8),
      p.offset = 0 → hX p.alloc = some blk → (hsz : 32 ≤ blk.size) → bytes32At hX p bs →
      ∀ i : Fin 32, blk[i.val]'(by have := i.isLt; omega) = bs i := by
    intro hX p blk bs hp hl hsz hat i
    have hi := hat i
    unfold readArrByte at hi
    have hidx : (Int64.ofInt (i.val : Int)).toInt = (i.val : Int) :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    have hcond : ¬ ((Int64.ofInt (i.val : Int)).toInt < 0 || (Int64.ofInt (i.val : Int)).toInt ≥ (32 : Nat)) := by
      rw [hidx]; simp; omega
    have hpa := ptrAdd_zero_nat p hp i.val (by omega)
    rw [ite_eq_right (fun htr => False.elim (hcond htr))] at hi
    rw [hpa, bind_ok_eq] at hi; unfold readByte at hi
    simp only [hl, hidx] at hi
    have hn : ¬ ((i.val : Int) < 0) := by omega
    have hlt : (i.val : Int).toNat < blk.size := by omega
    simp only [hn, ↓reduceIte, hlt, ↓reduceDIte, Result.ok.injEq] at hi
    exact hi
  have hcmp : compareBytesCT h2 tmp1 arg2 32 =
      .ok (if eval51 a0 a1 a2 a3 a4 % p25519 = evalBytes32 bs2 then (1 : I64) else (0 : I64)) := by
    unfold compareBytesCT
    rw [hb1l, hb2l]
    have hneg : ¬ (tmp1.offset.toInt < 0 || arg2.offset.toInt < 0) := by rw [ht0, ha20]; decide
    have ho1 : tmp1.offset.toInt.toNat = 0 := by rw [ht0]; decide
    have ho2 : arg2.offset.toInt.toNat = 0 := by rw [ha20]; decide
    have hbounds : 0 + 32 ≤ b1.size ∧ 0 + 32 ≤ b2.size := by omega
    simp only [hneg, Bool.false_eq_true, ↓reduceIte, ho1, ho2, hbounds]
    congr 1
    have hiff := compareBytesCTAux_eq_zero_iff 32 hbounds.1 hbounds.2 32 (Nat.le_refl 32) (0 : U8)
    have heq_iff : compareBytesCTAux b1 b2 0 0 hbounds.1 hbounds.2 32 (Nat.le_refl 32) (0 : U8) = (0 : U8) ↔
        eval51 a0 a1 a2 a3 a4 % p25519 = evalBytes32 bs2 := by
      rw [hiff, ← hev1]
      constructor
      · rintro ⟨_, hall⟩
        congr 1; funext i
        have hbi := hall i.val (by omega) i.isLt
        have h1' : b1[0 + i.val]'(by omega) = b1[i.val]'(by have := i.isLt; omega) :=
          array_getElem_eq_of_index_eq (Nat.zero_add _) _ _
        have h2' : b2[0 + i.val]'(by omega) = b2[i.val]'(by have := i.isLt; omega) :=
          array_getElem_eq_of_index_eq (Nat.zero_add _) _ _
        rw [h1', h2'] at hbi
        rw [← hget h2 tmp1 b1 bs1 ht0 hb1l hb1sz hbs1 i, ← hget h2 arg2 b2 bs2 ha20 hb2l hb2sz hbs2_2 i]
        exact hbi
      · intro hev
        refine ⟨rfl, fun j _ hj => ?_⟩
        have h1' : b1[0 + j]'(by omega) = b1[j]'(by omega) :=
          array_getElem_eq_of_index_eq (Nat.zero_add _) _ _
        have h2' : b2[0 + j]'(by omega) = b2[j]'(by omega) :=
          array_getElem_eq_of_index_eq (Nat.zero_add _) _ _
        rw [h1', h2', hget h2 tmp1 b1 bs1 ht0 hb1l hb1sz hbs1 ⟨j, hj⟩,
          hget h2 arg2 b2 bs2 ha20 hb2l hb2sz hbs2_2 ⟨j, hj⟩]
        exact evalBytes32_inj bs1 bs2 hev ⟨j, hj⟩
    by_cases hcond : eval51 a0 a1 a2 a3 a4 % p25519 = evalBytes32 bs2
    · have hz := heq_iff.mpr hcond
      simp [hcond, hz]
    · have hnz : compareBytesCTAux b1 b2 0 0 hbounds.1 hbounds.2 32 (Nat.le_refl 32) (0 : U8) ≠ (0 : U8) :=
        fun hz => hcond (heq_iff.mp hz)
      have hbf : (compareBytesCTAux b1 b2 0 0 hbounds.1 hbounds.2 32 (Nat.le_refl 32) (0 : U8) == (0 : U8)) = false := by
        cases hb : (compareBytesCTAux b1 b2 0 0 hbounds.1 hbounds.2 32 (Nat.le_refl 32) (0 : U8) == (0 : U8))
        · rfl
        · exact False.elim (hnz (beq_iff_eq.mp hb))
      simp [hcond, hbf]
  obtain ⟨h3, hzero, ⟨blk3, hl3, _⟩, hfr3⟩ := zeroBytes_spec (p := tmp1) (n := 32) rfl ⟨b1, hb1l, hb1sz⟩
  obtain ⟨h4, hfree, hnone4, hfr4⟩ := freeBlock_spec (h := h3) (id := stackBase + 0) ⟨blk3, hl3⟩
  refine ⟨_, h4, ?_, ?_, rfl⟩
  · unfold field_fe_equal_bytes
    dsimp only [tmp1] at htb hcmp hzero
    simp only [halloc, htb, hcmp, hzero, hfree, bind_ok_eq]; rfl
  · intro k
    by_cases hk : k = stackBase + 0
    · rw [hk, hnone4, hnone0]
    · rw [hfr4 k hk, hfr3 k hk, hfr2 k hk, hfr1 k hk]

private theorem evalBytes32_mod_2 (bs : Fin 32 → U8) :
    evalBytes32 bs % 2 = (bs ⟨0, by decide⟩).toNat % 2 := by
  have haux : ∀ n, 1 ≤ n → n ≤ 32 → evalBytes32Aux bs n % 2 = (bs ⟨0, by decide⟩).toNat % 2 := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hle
      unfold evalBytes32Aux
      have hk : k < 32 := by omega
      simp only [hk, ↓reduceDIte]
      cases k with
      | zero => unfold evalBytes32Aux; simp
      | succ m =>
        have hdvd : 2 ∣ 2 ^ (8 * (m + 1)) := by
          have : 8 * (m + 1) = 1 + (8 * m + 7) := by omega
          rw [this, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right 2 _
        rcases hdvd with ⟨q, hq⟩
        rw [hq, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
        exact ih (by omega) (by omega)
  exact haux 32 (by decide) (by decide)

theorem field_fe_is_negative_spec (h : SepHeap) (stackBase : AllocId) (arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hsf : stackFresh h stackBase 1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hta : TightBound a0 a1 a2 a3 a4) :
    ∃ ret h', field_fe_is_negative h stackBase arg1 = .ok (ret, h') ∧
      (∀ k, h' k = h k) ∧
      ret = (if (eval51 a0 a1 a2 a3 a4 % p25519) % 2 = 0 then (0 : I64) else (1 : I64)) := by
  have hnone0 : h (stackBase + 0) = none := hsf 0 (by decide)
  have hne_a1 : arg1.alloc ≠ stackBase + 0 := feAt_alloc_ne_of_none ha hnone0
  obtain ⟨h1, halloc, ⟨blk0, hl0, hsz0⟩, hfr1⟩ := allocBlock_spec (sz := 32) hnone0
  let tmp1 : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have htmp1_alloc : bytes32Alloc h1 tmp1 := ⟨rfl, blk0, hl0, by omega⟩
  have ha1 : feAt h1 arg1 a0 a1 a2 a3 a4 := feAt_of_frame ha (hfr1 arg1.alloc hne_a1)
  obtain ⟨h2, htb, htmp2_alloc, hfr2, bs, hbs, hev, _⟩ :=
    field_fe_to_bytes_spec h1 tmp1 arg1 a0 a1 a2 a3 a4 htmp1_alloc ha1 hta
  have hread0 : readArrByte h2 tmp1 32 (0 : I64) = .ok (bs ⟨0, by decide⟩) := hbs ⟨0, by decide⟩
  obtain ⟨h3, hzero, ⟨blk3, hl3, _⟩, hfr3⟩ := zeroBytes_spec (p := tmp1) (n := 32) rfl htmp2_alloc.2
  obtain ⟨h4, hfree, hnone4, hfr4⟩ := freeBlock_spec (h := h3) (id := stackBase + 0) ⟨blk3, hl3⟩
  have hret : u8ToI64 (bs ⟨0, by decide⟩ &&& (1 : U8)) =
      (if (eval51 a0 a1 a2 a3 a4 % p25519) % 2 = 0 then (0 : I64) else (1 : I64)) := by
    have hbit : (bs ⟨0, by decide⟩ &&& (1 : U8)).toNat = (eval51 a0 a1 a2 a3 a4 % p25519) % 2 := by
      rw [u8_and_1, ← evalBytes32_mod_2 bs, hev]
    by_cases h0 : (eval51 a0 a1 a2 a3 a4 % p25519) % 2 = 0
    · simp only [h0, ↓reduceIte]
      have hz0 : (0 : U8).toNat = 0 := rfl
      have : bs ⟨0, by decide⟩ &&& (1 : U8) = (0 : U8) := UInt8.toNat_inj.mp (by omega)
      rw [this]; rfl
    · simp only [h0, ↓reduceIte]
      have hz1 : (1 : U8).toNat = 1 := rfl
      have : bs ⟨0, by decide⟩ &&& (1 : U8) = (1 : U8) := UInt8.toNat_inj.mp (by omega)
      rw [this]; rfl
  refine ⟨_, h4, ?_, ?_, hret⟩
  · unfold field_fe_is_negative
    dsimp only [tmp1] at htb hread0 hzero
    simp only [halloc, htb, hread0, hzero, hfree, bind_ok_eq]; rfl
  · intro k
    by_cases hk : k = stackBase + 0
    · rw [hk, hnone4, hnone0]
    · rw [hfr4 k hk, hfr3 k hk, hfr2 k hk, hfr1 k hk]

theorem field_fe_cond_negate_spec (h : SepHeap) (stackBase : AllocId) (out1 arg1 : Ptr) (ctrl : I64)
    (a0 a1 a2 a3 a4 : U64)
    (hsf : stackFresh h stackBase 1)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4) (hta : TightBound a0 a1 a2 a3 a4)
    (hctrl : ctrl = (0 : I64) ∨ ctrl = (1 : I64)) :
    ∃ h', field_fe_cond_negate h stackBase out1 arg1 ctrl = .ok h' ∧
      feAlloc h' out1 ∧
      stackFresh h' stackBase 1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        (if ctrl == (0 : I64) then
          eval51 r0 r1 r2 r3 r4 % p25519 = eval51 a0 a1 a2 a3 a4 % p25519
        else
          (eval51 r0 r1 r2 r3 r4 + eval51 a0 a1 a2 a3 a4) % p25519 = 0) := by
  have hnone0 : h (stackBase + 0) = none := hsf 0 (by decide)
  have hne_out : out1.alloc ≠ stackBase + 0 := by
    intro heq; rcases hout with ⟨_, blk, hl, _⟩; rw [heq, hnone0] at hl; cases hl
  have hne_a1 : arg1.alloc ≠ stackBase + 0 := feAt_alloc_ne_of_none ha hnone0
  obtain ⟨h1, halloc, ⟨blk0, hl0, hsz0⟩, hfr1⟩ := allocBlock_spec (sz := 40) hnone0
  let tmp1 : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have htmp1_alloc : feAlloc h1 tmp1 := ⟨rfl, blk0, hl0, by omega⟩
  have ha1 : feAt h1 arg1 a0 a1 a2 a3 a4 := feAt_of_frame ha (hfr1 arg1.alloc hne_a1)
  obtain ⟨h2, hopp, htmp2_alloc, hfr2, n0, n1, n2, n3, n4, hnAt, hnTB, hnVal⟩ :=
    field_fe_carry_opp_spec h1 tmp1 arg1 a0 a1 a2 a3 a4 htmp1_alloc ha1 hta
  have hout2 : feAlloc h2 out1 :=
    feAlloc_of_frame (feAlloc_of_frame hout (hfr1 out1.alloc hne_out)) (hfr2 out1.alloc hne_out)
  have ha2 : feAt h2 arg1 a0 a1 a2 a3 a4 := feAt_of_frame ha1 (hfr2 arg1.alloc hne_a1)
  obtain ⟨h3, hsel, hout3, hfr3, hrAt3⟩ :=
    field_fe_cond_select_spec h2 out1 arg1 tmp1 ctrl a0 a1 a2 a3 a4 n0 n1 n2 n3 n4 hout2 ha2 hnAt hctrl
  have htmp3_alloc : feAlloc h3 tmp1 := feAlloc_of_frame htmp2_alloc (hfr3 tmp1.alloc hne_out.symm)
  obtain ⟨h4, hzero, ⟨blk4, hl4, _⟩, hfr4⟩ := zeroBytes_spec (p := tmp1) (n := 40) rfl htmp3_alloc.2
  obtain ⟨h5, hfree, hnone5, hfr5⟩ := freeBlock_spec (h := h4) (id := stackBase + 0) ⟨blk4, hl4⟩
  refine ⟨h5, ?_, feAlloc_of_frame (feAlloc_of_frame hout3 (hfr4 out1.alloc hne_out)) (hfr5 out1.alloc hne_out),
    ?_, ?_, _, _, _, _, _,
    feAt_of_frame (feAt_of_frame hrAt3 (hfr4 out1.alloc hne_out)) (hfr5 out1.alloc hne_out), ?_, ?_⟩
  · unfold field_fe_cond_negate
    dsimp only [tmp1] at hopp hsel hzero
    simp only [halloc, hopp, hsel, hzero, hfree, bind_ok_eq]; rfl
  · intro j hj; have hj0 : j = 0 := by omega
    rw [hj0]; exact hnone5
  · intro k hk
    by_cases hks : k = stackBase + 0
    · rw [hks, hnone5, hnone0]
    · rw [hfr5 k hks, hfr4 k hks, hfr3 k hk, hfr2 k hks, hfr1 k hks]
  · rcases hctrl with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]; exact hta
    · simp only [show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hnTB
  · rcases hctrl with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
    · simp only [show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hnVal

theorem field_fe_carry_abs_spec (h : SepHeap) (stackBase : AllocId) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hsf : stackFresh h stackBase 1)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4) (hta : TightBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_carry_abs h stackBase out1 arg1 = .ok h' ∧
      feAlloc h' out1 ∧
      stackFresh h' stackBase 1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        (eval51 r0 r1 r2 r3 r4 * eval51 r0 r1 r2 r3 r4) % p25519 =
          (eval51 a0 a1 a2 a3 a4 * eval51 a0 a1 a2 a3 a4) % p25519 := by
  obtain ⟨ctrl, h1, hneg, hfr1, hctrl_eq⟩ :=
    field_fe_is_negative_spec h stackBase arg1 a0 a1 a2 a3 a4 hsf ha hta
  have hctrl : ctrl = (0 : I64) ∨ ctrl = (1 : I64) := by
    rw [hctrl_eq]; split
    · left; rfl
    · right; rfl
  have hsf1 : stackFresh h1 stackBase 1 := stackFresh_of_frame hsf (fun j _ => hfr1 _)
  have hout1 : feAlloc h1 out1 := feAlloc_of_frame hout (hfr1 out1.alloc)
  have ha1 : feAt h1 arg1 a0 a1 a2 a3 a4 := feAt_of_frame ha (hfr1 arg1.alloc)
  obtain ⟨h2, hcneg, hout2, hsf2, hfr2, r0, r1, r2, r3, r4, hrAt, hrTB, hrRel⟩ :=
    field_fe_cond_negate_spec h1 stackBase out1 arg1 ctrl a0 a1 a2 a3 a4 hsf1 hout1 ha1 hta hctrl
  refine ⟨h2, ?_, hout2, hsf2, fun k hk => (hfr2 k hk).trans (hfr1 k), r0, r1, r2, r3, r4, hrAt, hrTB, ?_⟩
  · unfold field_fe_carry_abs
    rw [Nat.add_zero]
    simp only [hneg, bind_ok_eq, hcneg]; rfl
  · rcases hctrl with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hrRel
      rw [Nat.mul_mod, hrRel, ← Nat.mul_mod]
    · simp only [show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte] at hrRel
      -- (r + a) % p = 0 → r^2 ≡ a^2 (mod p) because r^2 + a*r = r*(r+a) ≡ 0 and a*r + a^2 = a*(r+a) ≡ 0
      let r := eval51 r0 r1 r2 r3 r4
      let a := eval51 a0 a1 a2 a3 a4
      have hrp : (r * (r + a)) % p25519 = 0 := by rw [Nat.mul_mod, hrRel, Nat.mul_zero, Nat.zero_mod]
      have hap : (a * (r + a)) % p25519 = 0 := by rw [Nat.mul_mod, hrRel, Nat.mul_zero, Nat.zero_mod]
      have h1' : (r * r + r * a) % p25519 = 0 := by rw [← Nat.mul_add]; exact hrp
      have h2' : (a * r + a * a) % p25519 = 0 := by rw [← Nat.mul_add]; exact hap
      have h3' : (r * r + r * a + a * a) % p25519 = (r * r) % p25519 := by
        rw [Nat.add_assoc, Nat.mul_comm r a, Nat.add_mod, h2', Nat.add_zero, Nat.mod_mod]
      have h4' : (r * r + r * a + a * a) % p25519 = (a * a) % p25519 := by
        rw [Nat.add_mod, h1', Nat.zero_add, Nat.mod_mod]
      rw [← h3', h4']

/-! ## Modular arithmetic helpers for `sqrt_ratio_m1`, `inv`, and Montgomery ladder -/

private theorem mod_pow_congr {x y : Nat} (e : Nat) (hxy : x % p25519 = y % p25519) :
    (x ^ e) % p25519 = (y ^ e) % p25519 := by
  induction e with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, hxy, ← Nat.mul_mod]

private theorem mod_mul_congr {a b c d : Nat}
    (h1 : a % p25519 = b % p25519) (h2 : c % p25519 = d % p25519) :
    (a * c) % p25519 = (b * d) % p25519 := by
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

private theorem mod_add_congr {a b c d : Nat}
    (h1 : a % p25519 = b % p25519) (h2 : c % p25519 = d % p25519) :
    (a + c) % p25519 = (b + d) % p25519 := by
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

private theorem chain_pow_step {x y w a k : Nat}
    (hx : x % p25519 = (w ^ a) % p25519)
    (hy : y % p25519 = (x ^ (2 ^ k)) % p25519) :
    y % p25519 = (w ^ (a * 2 ^ k)) % p25519 := by
  rw [hy, mod_pow_congr (2 ^ k) hx, ← Nat.pow_mul]

private theorem chain_mul_step {x y z w a b : Nat}
    (hx : x % p25519 = (w ^ a) % p25519)
    (hy : y % p25519 = (w ^ b) % p25519)
    (hz : z % p25519 = (x * y) % p25519) :
    z % p25519 = (w ^ (a + b)) % p25519 := by
  rw [hz, mod_mul_congr hx hy, ← Nat.pow_add]

private theorem pow2_sub1_step (a b : Nat) :
    (2 ^ a - 1) * 2 ^ b + (2 ^ b - 1) = 2 ^ (a + b) - 1 := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
  have hle : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left b a)
  omega

private theorem pow2_sub1_step2 (a b : Nat) :
    (2 ^ a - 1) * 2 ^ b + (2 ^ b - 1) = 2 ^ (a + b) - 1 := pow2_sub1_step a b

private theorem pow250_to_252_sub3 : (2 ^ 250 - 1) * 2 ^ 2 + 1 = 2 ^ 252 - 3 := by
  have h1 : 1 ≤ 2 ^ 250 := Nat.one_le_two_pow
  rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]

private theorem feSqrtM1_sq_mod : (feSqrtM1Val * feSqrtM1Val) % p25519 = p25519 - 1 :=
  Curve25519Proof.fe_sqrt_m1_square_mod_p25519

private theorem mod_neg_iff {x y : Nat} (hsum : (x + y) % p25519 = 0) (z : Nat) :
    (x % p25519 = z % p25519) ↔ (z + y) % p25519 = 0 := by
  have hP0 : 0 < p25519 := by unfold p25519; decide
  have hx := Nat.mod_lt x hP0
  have hy := Nat.mod_lt y hP0
  have hz := Nat.mod_lt z hP0
  have hs : (x % p25519 + y % p25519) % p25519 = 0 := by rw [← Nat.add_mod]; exact hsum
  have hcase : (x % p25519 = 0 ∧ y % p25519 = 0) ∨ x % p25519 + y % p25519 = p25519 := by
    by_cases h0 : x % p25519 + y % p25519 = 0
    · left; omega
    · right
      have hlt2 : x % p25519 + y % p25519 < 2 * p25519 := by omega
      by_cases hlt1 : x % p25519 + y % p25519 < p25519
      · rw [Nat.mod_eq_of_lt hlt1] at hs; omega
      · have hsub : (x % p25519 + y % p25519 - p25519) % p25519 = 0 := by
          have := Nat.mod_eq_sub_mod (by omega : p25519 ≤ x % p25519 + y % p25519)
          rw [← this]; exact hs
        rw [Nat.mod_eq_of_lt (by omega)] at hsub; omega
  constructor
  · intro heq
    rw [Nat.add_mod, ← heq, ← Nat.add_mod]; exact hsum
  · intro hzsum
    have hzs : (z % p25519 + y % p25519) % p25519 = 0 := by rw [← Nat.add_mod]; exact hzsum
    have hzcase : (z % p25519 = 0 ∧ y % p25519 = 0) ∨ z % p25519 + y % p25519 = p25519 := by
      by_cases h0 : z % p25519 + y % p25519 = 0
      · left; omega
      · right
        by_cases hlt1 : z % p25519 + y % p25519 < p25519
        · rw [Nat.mod_eq_of_lt hlt1] at hzs; omega
        · have hsub : (z % p25519 + y % p25519 - p25519) % p25519 = 0 := by
            have := Nat.mod_eq_sub_mod (by omega : p25519 ≤ z % p25519 + y % p25519)
            rw [← this]; exact hzs
          rw [Nat.mod_eq_of_lt (by omega)] at hsub; omega
    rcases hcase with ⟨hx0, hy0⟩ | hxp <;> rcases hzcase with ⟨hz0, _⟩ | hzp <;> omega

private theorem mod_mul_neg_eq_zero {x y c : Nat} (hsum : (x + y) % p25519 = 0) :
    (x * c + y * c) % p25519 = 0 := by
  rw [← Nat.add_mul, Nat.mul_mod, hsum, Nat.zero_mul, Nat.zero_mod]

/-! ## `field_fe_carry_sqrt_ratio_m1` and `field_fe_carry_inv` -/

private theorem fe_carry_sqrt_chain_spec (h : SepHeap)
    (w tmp1 tmp2 tmp3 arg1 : Ptr)
    (w0 w1 w2 w3 w4 u0 u1 u2 u3 u4 : U64)
    (hw1 : w.alloc ≠ tmp1.alloc) (hw2 : w.alloc ≠ tmp2.alloc) (hw3 : w.alloc ≠ tmp3.alloc)
    (h12 : tmp1.alloc ≠ tmp2.alloc) (h13 : tmp1.alloc ≠ tmp3.alloc) (h23 : tmp2.alloc ≠ tmp3.alloc)
    (ha1 : arg1.alloc ≠ tmp1.alloc) (ha2 : arg1.alloc ≠ tmp2.alloc) (ha3 : arg1.alloc ≠ tmp3.alloc)
    (hwAlloc : feAlloc h w) (ht1Alloc : feAlloc h tmp1) (ht2Alloc : feAlloc h tmp2) (ht3Alloc : feAlloc h tmp3)
    (hwAt : feAt h w w0 w1 w2 w3 w4) (hwTB : TightBound w0 w1 w2 w3 w4)
    (huAt : feAt h arg1 u0 u1 u2 u3 u4) (huLB : LooseBound u0 u1 u2 u3 u4) :
    ∃ h', (∀ {α : Type} (k : SepHeap → Result α), (do
      let h ← field_fe_carry_pow2k h tmp1 (← field_fe_relax_cast h w) (1 : U64)
      let h ← field_fe_carry_pow2k h tmp2 (← field_fe_relax_cast h tmp1) (2 : U64)
      let h ← field_fe_carry_mul h tmp2 (← field_fe_relax_cast h w) (← field_fe_relax_cast h tmp2)
      let h ← field_fe_carry_mul h tmp1 (← field_fe_relax_cast h tmp1) (← field_fe_relax_cast h tmp2)
      let h ← field_fe_carry_pow2k h tmp1 (← field_fe_relax_cast h tmp1) (1 : U64)
      let h ← field_fe_carry_mul h tmp1 (← field_fe_relax_cast h tmp2) (← field_fe_relax_cast h tmp1)
      let h ← field_fe_carry_pow2k h tmp2 (← field_fe_relax_cast h tmp1) (5 : U64)
      let h ← field_fe_carry_mul h tmp1 (← field_fe_relax_cast h tmp2) (← field_fe_relax_cast h tmp1)
      let h ← field_fe_carry_pow2k h tmp2 (← field_fe_relax_cast h tmp1) (10 : U64)
      let h ← field_fe_carry_mul h tmp2 (← field_fe_relax_cast h tmp2) (← field_fe_relax_cast h tmp1)
      let h ← field_fe_carry_pow2k h tmp3 (← field_fe_relax_cast h tmp2) (20 : U64)
      let h ← field_fe_carry_mul h tmp2 (← field_fe_relax_cast h tmp3) (← field_fe_relax_cast h tmp2)
      let h ← field_fe_carry_pow2k h tmp2 (← field_fe_relax_cast h tmp2) (10 : U64)
      let h ← field_fe_carry_mul h tmp1 (← field_fe_relax_cast h tmp2) (← field_fe_relax_cast h tmp1)
      let h ← field_fe_carry_pow2k h tmp2 (← field_fe_relax_cast h tmp1) (50 : U64)
      let h ← field_fe_carry_mul h tmp2 (← field_fe_relax_cast h tmp2) (← field_fe_relax_cast h tmp1)
      let h ← field_fe_carry_pow2k h tmp3 (← field_fe_relax_cast h tmp2) (100 : U64)
      let h ← field_fe_carry_mul h tmp2 (← field_fe_relax_cast h tmp3) (← field_fe_relax_cast h tmp2)
      let h ← field_fe_carry_pow2k h tmp2 (← field_fe_relax_cast h tmp2) (50 : U64)
      let h ← field_fe_carry_mul h tmp1 (← field_fe_relax_cast h tmp2) (← field_fe_relax_cast h tmp1)
      let h ← field_fe_carry_pow2k h tmp1 (← field_fe_relax_cast h tmp1) (2 : U64)
      let h ← field_fe_carry_mul h tmp1 (← field_fe_relax_cast h tmp1) (← field_fe_relax_cast h w)
      let h ← field_fe_carry_mul h tmp1 (← field_fe_relax_cast h tmp1) arg1
      k h) = k h') ∧
      feAlloc h' w ∧ feAlloc h' tmp1 ∧ feAlloc h' tmp2 ∧ feAlloc h' tmp3 ∧
      (∀ k, k ≠ tmp1.alloc → k ≠ tmp2.alloc → k ≠ tmp3.alloc → h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' tmp1 r0 r1 r2 r3 r4 ∧ TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 = (eval51 u0 u1 u2 u3 u4 * (eval51 w0 w1 w2 w3 w4 ^ (2 ^ 252 - 3))) % p25519 := by
  let W := eval51 w0 w1 w2 w3 w4
  have hW1 : eval51 w0 w1 w2 w3 w4 % p25519 = (W ^ 1) % p25519 := by simp [W]
  -- Step 1: tmp1 = w^2
  obtain ⟨h1, s1, ht1_1, f1, a1_0, a1_1, a1_2, a1_3, a1_4, ha1_1, htb1_1, hv1⟩ :=
    field_fe_carry_pow2k_spec h tmp1 w (1 : U64) w0 w1 w2 w3 w4 ht1Alloc hwAt (tight_to_loose hwTB) (by decide)
  have he1 : eval51 a1_0 a1_1 a1_2 a1_3 a1_4 % p25519 = (W ^ 2) % p25519 := hv1
  -- Step 2: tmp2 = tmp1^4 = w^8
  have ht2_1 := feAlloc_of_frame ht2Alloc (f1 tmp2.alloc h12.symm)
  obtain ⟨h2, s2, ht2_2, f2, b1_0, b1_1, b1_2, b1_3, b1_4, hb1_2, htb2_2, hv2⟩ :=
    field_fe_carry_pow2k_spec h1 tmp2 tmp1 (2 : U64) a1_0 a1_1 a1_2 a1_3 a1_4 ht2_1 ha1_1 (tight_to_loose htb1_1) (by decide)
  have he2 : eval51 b1_0 b1_1 b1_2 b1_3 b1_4 % p25519 = (W ^ 8) % p25519 := chain_pow_step he1 hv2
  -- Step 3: tmp2 = w * tmp2 = w^9
  have hw_2 := feAt_of_frame (feAt_of_frame hwAt (f1 w.alloc hw1)) (f2 w.alloc hw2)
  obtain ⟨h3, s3, ht2_3, f3, b2_0, b2_1, b2_2, b2_3, b2_4, hb2_3, htb2_3, hv3⟩ :=
    field_fe_carry_mul_spec h2 tmp2 w tmp2 w0 w1 w2 w3 w4 b1_0 b1_1 b1_2 b1_3 b1_4 ht2_2 hw_2 hb1_2 (tight_to_loose hwTB) (tight_to_loose htb2_2)
  have he3 : eval51 b2_0 b2_1 b2_2 b2_3 b2_4 % p25519 = (W ^ 9) % p25519 := chain_mul_step hW1 he2 hv3
  -- Step 4: tmp1 = tmp1 * tmp2 = w^11
  have ht1_3 := feAlloc_of_frame (feAlloc_of_frame ht1_1 (f2 tmp1.alloc h12)) (f3 tmp1.alloc h12)
  have ha1_3 := feAt_of_frame (feAt_of_frame ha1_1 (f2 tmp1.alloc h12)) (f3 tmp1.alloc h12)
  obtain ⟨h4, s4, ht1_4, f4, a2_0, a2_1, a2_2, a2_3, a2_4, ha2_4, htb1_4, hv4⟩ :=
    field_fe_carry_mul_spec h3 tmp1 tmp1 tmp2 a1_0 a1_1 a1_2 a1_3 a1_4 b2_0 b2_1 b2_2 b2_3 b2_4 ht1_3 ha1_3 hb2_3 (tight_to_loose htb1_1) (tight_to_loose htb2_3)
  have he4 : eval51 a2_0 a2_1 a2_2 a2_3 a2_4 % p25519 = (W ^ 11) % p25519 := chain_mul_step he1 he3 hv4
  -- Step 5: tmp1 = tmp1^2 = w^22
  obtain ⟨h5, s5, ht1_5, f5, a3_0, a3_1, a3_2, a3_3, a3_4, ha3_5, htb1_5, hv5⟩ :=
    field_fe_carry_pow2k_spec h4 tmp1 tmp1 (1 : U64) a2_0 a2_1 a2_2 a2_3 a2_4 ht1_4 ha2_4 (tight_to_loose htb1_4) (by decide)
  have he5 : eval51 a3_0 a3_1 a3_2 a3_3 a3_4 % p25519 = (W ^ 22) % p25519 := chain_pow_step he4 hv5
  -- Step 6: tmp1 = tmp2 * tmp1 = w^31 = w^(2^5 - 1)
  have hb2_5 := feAt_of_frame (feAt_of_frame hb2_3 (f4 tmp2.alloc h12.symm)) (f5 tmp2.alloc h12.symm)
  obtain ⟨h6, s6, ht1_6, f6, a4_0, a4_1, a4_2, a4_3, a4_4, ha4_6, htb1_6, hv6⟩ :=
    field_fe_carry_mul_spec h5 tmp1 tmp2 tmp1 b2_0 b2_1 b2_2 b2_3 b2_4 a3_0 a3_1 a3_2 a3_3 a3_4 ht1_5 hb2_5 ha3_5 (tight_to_loose htb2_3) (tight_to_loose htb1_5)
  have he6 : eval51 a4_0 a4_1 a4_2 a4_3 a4_4 % p25519 = (W ^ (2 ^ 5 - 1)) % p25519 := chain_mul_step he3 he5 hv6
  -- Step 7: tmp2 = tmp1^(2^5)
  have ht2_6 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht2_3 (f4 tmp2.alloc h12.symm)) (f5 tmp2.alloc h12.symm)) (f6 tmp2.alloc h12.symm)
  obtain ⟨h7, s7, ht2_7, f7, b3_0, b3_1, b3_2, b3_3, b3_4, hb3_7, htb2_7, hv7⟩ :=
    field_fe_carry_pow2k_spec h6 tmp2 tmp1 (5 : U64) a4_0 a4_1 a4_2 a4_3 a4_4 ht2_6 ha4_6 (tight_to_loose htb1_6) (by decide)
  have he7 : eval51 b3_0 b3_1 b3_2 b3_3 b3_4 % p25519 = (W ^ ((2 ^ 5 - 1) * 2 ^ 5)) % p25519 := chain_pow_step he6 hv7
  -- Step 8: tmp1 = tmp2 * tmp1 = w^(2^10 - 1)
  have ht1_7 := feAlloc_of_frame ht1_6 (f7 tmp1.alloc h12)
  have ha4_7 := feAt_of_frame ha4_6 (f7 tmp1.alloc h12)
  obtain ⟨h8, s8, ht1_8, f8, a5_0, a5_1, a5_2, a5_3, a5_4, ha5_8, htb1_8, hv8⟩ :=
    field_fe_carry_mul_spec h7 tmp1 tmp2 tmp1 b3_0 b3_1 b3_2 b3_3 b3_4 a4_0 a4_1 a4_2 a4_3 a4_4 ht1_7 hb3_7 ha4_7 (tight_to_loose htb2_7) (tight_to_loose htb1_6)
  have he8 : eval51 a5_0 a5_1 a5_2 a5_3 a5_4 % p25519 = (W ^ (2 ^ 10 - 1)) % p25519 := by
    rw [chain_mul_step he7 he6 hv8, pow2_sub1_step 5 5]
  -- Step 9: tmp2 = tmp1^(2^10)
  have ht2_8 := feAlloc_of_frame ht2_7 (f8 tmp2.alloc h12.symm)
  obtain ⟨h9, s9, ht2_9, f9, b4_0, b4_1, b4_2, b4_3, b4_4, hb4_9, htb2_9, hv9⟩ :=
    field_fe_carry_pow2k_spec h8 tmp2 tmp1 (10 : U64) a5_0 a5_1 a5_2 a5_3 a5_4 ht2_8 ha5_8 (tight_to_loose htb1_8) (by decide)
  have he9 : eval51 b4_0 b4_1 b4_2 b4_3 b4_4 % p25519 = (W ^ ((2 ^ 10 - 1) * 2 ^ 10)) % p25519 := chain_pow_step he8 hv9
  -- Step 10: tmp2 = tmp2 * tmp1 = w^(2^20 - 1)
  have ha5_9 := feAt_of_frame ha5_8 (f9 tmp1.alloc h12)
  obtain ⟨h10, s10, ht2_10, f10, b5_0, b5_1, b5_2, b5_3, b5_4, hb5_10, htb2_10, hv10⟩ :=
    field_fe_carry_mul_spec h9 tmp2 tmp2 tmp1 b4_0 b4_1 b4_2 b4_3 b4_4 a5_0 a5_1 a5_2 a5_3 a5_4 ht2_9 hb4_9 ha5_9 (tight_to_loose htb2_9) (tight_to_loose htb1_8)
  have he10 : eval51 b5_0 b5_1 b5_2 b5_3 b5_4 % p25519 = (W ^ (2 ^ 20 - 1)) % p25519 := by
    rw [chain_mul_step he9 he8 hv10, pow2_sub1_step 10 10]
  -- Step 11: tmp3 = tmp2^(2^20)
  have hfr_1_10 : ∀ k, k ≠ tmp1.alloc → k ≠ tmp2.alloc → h10 k = h k := fun k hk1 hk2 => by
    rw [f10 k hk2, f9 k hk2, f8 k hk1, f7 k hk2, f6 k hk1, f5 k hk1, f4 k hk1, f3 k hk2, f2 k hk2, f1 k hk1]
  have ht3_10 := feAlloc_of_frame ht3Alloc (hfr_1_10 tmp3.alloc h13.symm h23.symm)
  obtain ⟨h11, s11, ht3_11, f11, c1_0, c1_1, c1_2, c1_3, c1_4, hc1_11, htb3_11, hv11⟩ :=
    field_fe_carry_pow2k_spec h10 tmp3 tmp2 (20 : U64) b5_0 b5_1 b5_2 b5_3 b5_4 ht3_10 hb5_10 (tight_to_loose htb2_10) (by decide)
  have he11 : eval51 c1_0 c1_1 c1_2 c1_3 c1_4 % p25519 = (W ^ ((2 ^ 20 - 1) * 2 ^ 20)) % p25519 := chain_pow_step he10 hv11
  -- Step 12: tmp2 = tmp3 * tmp2 = w^(2^40 - 1)
  have ht2_11 := feAlloc_of_frame ht2_10 (f11 tmp2.alloc h23)
  have hb5_11 := feAt_of_frame hb5_10 (f11 tmp2.alloc h23)
  obtain ⟨h12', s12, ht2_12, f12, b6_0, b6_1, b6_2, b6_3, b6_4, hb6_12, htb2_12, hv12⟩ :=
    field_fe_carry_mul_spec h11 tmp2 tmp3 tmp2 c1_0 c1_1 c1_2 c1_3 c1_4 b5_0 b5_1 b5_2 b5_3 b5_4 ht2_11 hc1_11 hb5_11 (tight_to_loose htb3_11) (tight_to_loose htb2_10)
  have he12 : eval51 b6_0 b6_1 b6_2 b6_3 b6_4 % p25519 = (W ^ (2 ^ 40 - 1)) % p25519 := by
    rw [chain_mul_step he11 he10 hv12, pow2_sub1_step 20 20]
  -- Step 13: tmp2 = tmp2^(2^10)
  obtain ⟨h13', s13, ht2_13, f13, b7_0, b7_1, b7_2, b7_3, b7_4, hb7_13, htb2_13, hv13⟩ :=
    field_fe_carry_pow2k_spec h12' tmp2 tmp2 (10 : U64) b6_0 b6_1 b6_2 b6_3 b6_4 ht2_12 hb6_12 (tight_to_loose htb2_12) (by decide)
  have he13 : eval51 b7_0 b7_1 b7_2 b7_3 b7_4 % p25519 = (W ^ ((2 ^ 40 - 1) * 2 ^ 10)) % p25519 := chain_pow_step he12 hv13
  -- Step 14: tmp1 = tmp2 * tmp1 = w^(2^50 - 1)
  have ht1_13 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht1_8 (f9 tmp1.alloc h12)) (f10 tmp1.alloc h12)) (f11 tmp1.alloc h13)) (f12 tmp1.alloc h12)) (f13 tmp1.alloc h12)
  have ha5_13 := feAt_of_frame (feAt_of_frame (feAt_of_frame (feAt_of_frame ha5_9 (f10 tmp1.alloc h12)) (f11 tmp1.alloc h13)) (f12 tmp1.alloc h12)) (f13 tmp1.alloc h12)
  obtain ⟨h14, s14, ht1_14, f14, a6_0, a6_1, a6_2, a6_3, a6_4, ha6_14, htb1_14, hv14⟩ :=
    field_fe_carry_mul_spec h13' tmp1 tmp2 tmp1 b7_0 b7_1 b7_2 b7_3 b7_4 a5_0 a5_1 a5_2 a5_3 a5_4 ht1_13 hb7_13 ha5_13 (tight_to_loose htb2_13) (tight_to_loose htb1_8)
  have he14 : eval51 a6_0 a6_1 a6_2 a6_3 a6_4 % p25519 = (W ^ (2 ^ 50 - 1)) % p25519 := by
    rw [chain_mul_step he13 he8 hv14, pow2_sub1_step 40 10]
  -- Step 15: tmp2 = tmp1^(2^50)
  have ht2_14 := feAlloc_of_frame ht2_13 (f14 tmp2.alloc h12.symm)
  obtain ⟨h15, s15, ht2_15, f15, b8_0, b8_1, b8_2, b8_3, b8_4, hb8_15, htb2_15, hv15⟩ :=
    field_fe_carry_pow2k_spec h14 tmp2 tmp1 (50 : U64) a6_0 a6_1 a6_2 a6_3 a6_4 ht2_14 ha6_14 (tight_to_loose htb1_14) (by decide)
  have he15 : eval51 b8_0 b8_1 b8_2 b8_3 b8_4 % p25519 = (W ^ ((2 ^ 50 - 1) * 2 ^ 50)) % p25519 := chain_pow_step he14 hv15
  -- Step 16: tmp2 = tmp2 * tmp1 = w^(2^100 - 1)
  have ha6_15 := feAt_of_frame ha6_14 (f15 tmp1.alloc h12)
  obtain ⟨h16, s16, ht2_16, f16, b9_0, b9_1, b9_2, b9_3, b9_4, hb9_16, htb2_16, hv16⟩ :=
    field_fe_carry_mul_spec h15 tmp2 tmp2 tmp1 b8_0 b8_1 b8_2 b8_3 b8_4 a6_0 a6_1 a6_2 a6_3 a6_4 ht2_15 hb8_15 ha6_15 (tight_to_loose htb2_15) (tight_to_loose htb1_14)
  have he16 : eval51 b9_0 b9_1 b9_2 b9_3 b9_4 % p25519 = (W ^ (2 ^ 100 - 1)) % p25519 := by
    rw [chain_mul_step he15 he14 hv16, pow2_sub1_step 50 50]
  -- Step 17: tmp3 = tmp2^(2^100)
  have ht3_16 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht3_11 (f12 tmp3.alloc h23.symm)) (f13 tmp3.alloc h23.symm)) (f14 tmp3.alloc h13.symm)) (f15 tmp3.alloc h23.symm)) (f16 tmp3.alloc h23.symm)
  obtain ⟨h17, s17, ht3_17, f17, c2_0, c2_1, c2_2, c2_3, c2_4, hc2_17, htb3_17, hv17⟩ :=
    field_fe_carry_pow2k_spec h16 tmp3 tmp2 (100 : U64) b9_0 b9_1 b9_2 b9_3 b9_4 ht3_16 hb9_16 (tight_to_loose htb2_16) (by decide)
  have he17 : eval51 c2_0 c2_1 c2_2 c2_3 c2_4 % p25519 = (W ^ ((2 ^ 100 - 1) * 2 ^ 100)) % p25519 := chain_pow_step he16 hv17
  -- Step 18: tmp2 = tmp3 * tmp2 = w^(2^200 - 1)
  have ht2_17 := feAlloc_of_frame ht2_16 (f17 tmp2.alloc h23)
  have hb9_17 := feAt_of_frame hb9_16 (f17 tmp2.alloc h23)
  obtain ⟨h18, s18, ht2_18, f18, b10_0, b10_1, b10_2, b10_3, b10_4, hb10_18, htb2_18, hv18⟩ :=
    field_fe_carry_mul_spec h17 tmp2 tmp3 tmp2 c2_0 c2_1 c2_2 c2_3 c2_4 b9_0 b9_1 b9_2 b9_3 b9_4 ht2_17 hc2_17 hb9_17 (tight_to_loose htb3_17) (tight_to_loose htb2_16)
  have he18 : eval51 b10_0 b10_1 b10_2 b10_3 b10_4 % p25519 = (W ^ (2 ^ 200 - 1)) % p25519 := by
    rw [chain_mul_step he17 he16 hv18, pow2_sub1_step 100 100]
  -- Step 19: tmp2 = tmp2^(2^50)
  obtain ⟨h19, s19, ht2_19, f19, b11_0, b11_1, b11_2, b11_3, b11_4, hb11_19, htb2_19, hv19⟩ :=
    field_fe_carry_pow2k_spec h18 tmp2 tmp2 (50 : U64) b10_0 b10_1 b10_2 b10_3 b10_4 ht2_18 hb10_18 (tight_to_loose htb2_18) (by decide)
  have he19 : eval51 b11_0 b11_1 b11_2 b11_3 b11_4 % p25519 = (W ^ ((2 ^ 200 - 1) * 2 ^ 50)) % p25519 := chain_pow_step he18 hv19
  -- Step 20: tmp1 = tmp2 * tmp1 = w^(2^250 - 1)
  have ht1_19 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht1_14 (f15 tmp1.alloc h12)) (f16 tmp1.alloc h12)) (f17 tmp1.alloc h13)) (f18 tmp1.alloc h12)) (f19 tmp1.alloc h12)
  have ha6_19 := feAt_of_frame (feAt_of_frame (feAt_of_frame (feAt_of_frame ha6_15 (f16 tmp1.alloc h12)) (f17 tmp1.alloc h13)) (f18 tmp1.alloc h12)) (f19 tmp1.alloc h12)
  obtain ⟨h20, s20, ht1_20, f20, a7_0, a7_1, a7_2, a7_3, a7_4, ha7_20, htb1_20, hv20⟩ :=
    field_fe_carry_mul_spec h19 tmp1 tmp2 tmp1 b11_0 b11_1 b11_2 b11_3 b11_4 a6_0 a6_1 a6_2 a6_3 a6_4 ht1_19 hb11_19 ha6_19 (tight_to_loose htb2_19) (tight_to_loose htb1_14)
  have he20 : eval51 a7_0 a7_1 a7_2 a7_3 a7_4 % p25519 = (W ^ (2 ^ 250 - 1)) % p25519 := by
    rw [chain_mul_step he19 he14 hv20, pow2_sub1_step 200 50]
  -- Step 21: tmp1 = tmp1^(2^2)
  obtain ⟨h21, s21, ht1_21, f21, a8_0, a8_1, a8_2, a8_3, a8_4, ha8_21, htb1_21, hv21⟩ :=
    field_fe_carry_pow2k_spec h20 tmp1 tmp1 (2 : U64) a7_0 a7_1 a7_2 a7_3 a7_4 ht1_20 ha7_20 (tight_to_loose htb1_20) (by decide)
  have he21 : eval51 a8_0 a8_1 a8_2 a8_3 a8_4 % p25519 = (W ^ ((2 ^ 250 - 1) * 2 ^ 2)) % p25519 := chain_pow_step he20 hv21
  -- Step 22: tmp1 = tmp1 * w = w^(2^252 - 3)
  have hfr_1_21 : ∀ k, k ≠ tmp1.alloc → k ≠ tmp2.alloc → k ≠ tmp3.alloc → h21 k = h k := fun k hk1 hk2 hk3 => by
    rw [f21 k hk1, f20 k hk1, f19 k hk2, f18 k hk2, f17 k hk3, f16 k hk2, f15 k hk2,
      f14 k hk1, f13 k hk2, f12 k hk2, f11 k hk3, hfr_1_10 k hk1 hk2]
  have hw_21 := feAt_of_frame hwAt (hfr_1_21 w.alloc hw1 hw2 hw3)
  obtain ⟨h22, s22, ht1_22, f22, a9_0, a9_1, a9_2, a9_3, a9_4, ha9_22, htb1_22, hv22⟩ :=
    field_fe_carry_mul_spec h21 tmp1 tmp1 w a8_0 a8_1 a8_2 a8_3 a8_4 w0 w1 w2 w3 w4 ht1_21 ha8_21 hw_21 (tight_to_loose htb1_21) (tight_to_loose hwTB)
  have he22 : eval51 a9_0 a9_1 a9_2 a9_3 a9_4 % p25519 = (W ^ (2 ^ 252 - 3)) % p25519 := by
    rw [chain_mul_step he21 hW1 hv22, pow250_to_252_sub3]
  -- Step 23: tmp1 = tmp1 * arg1 = u * w^(2^252 - 3)
  have hu_22 := feAt_of_frame huAt ((f22 arg1.alloc ha1).trans (hfr_1_21 arg1.alloc ha1 ha2 ha3))
  obtain ⟨h23', s23, ht1_23, f23, r0, r1, r2, r3, r4, hr_23, htb_23, hv23⟩ :=
    field_fe_carry_mul_spec h22 tmp1 tmp1 arg1 a9_0 a9_1 a9_2 a9_3 a9_4 u0 u1 u2 u3 u4 ht1_22 ha9_22 hu_22 (tight_to_loose htb1_22) huLB
  have hfr_all : ∀ k, k ≠ tmp1.alloc → k ≠ tmp2.alloc → k ≠ tmp3.alloc → h23' k = h k := fun k hk1 hk2 hk3 => by
    rw [f23 k hk1, f22 k hk1, hfr_1_21 k hk1 hk2 hk3]
  refine ⟨h23', ?_, feAlloc_of_frame hwAlloc (hfr_all w.alloc hw1 hw2 hw3), ht1_23,
    feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht2_19 (f20 tmp2.alloc h12.symm)) (f21 tmp2.alloc h12.symm)) (f22 tmp2.alloc h12.symm)) (f23 tmp2.alloc h12.symm),
    feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht3_17 (f18 tmp3.alloc h23.symm)) (f19 tmp3.alloc h23.symm)) (f20 tmp3.alloc h13.symm)) (f21 tmp3.alloc h13.symm)) (f22 tmp3.alloc h13.symm)) (f23 tmp3.alloc h13.symm),
    hfr_all, r0, r1, r2, r3, r4, hr_23, htb_23, ?_⟩
  · intro α k
    unfold field_fe_relax_cast
    simp only [pure_bind_eq, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
      s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, bind_ok_eq]
  · rw [hv23, Nat.mul_comm, mod_mul_congr rfl he22]

theorem field_fe_carry_sqrt_ratio_m1_spec (h : SepHeap) (stackBase : AllocId)
    (out1 arg1 arg2 : Ptr)
    (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : U64)
    (hsf : stackFresh h stackBase 7)
    (hout : feAlloc h out1)
    (hu : feAt h arg1 u0 u1 u2 u3 u4) (hv : feAt h arg2 v0 v1 v2 v3 v4)
    (huLB : LooseBound u0 u1 u2 u3 u4) (hvLB : LooseBound v0 v1 v2 v3 v4) :
    ∃ ret h', field_fe_carry_sqrt_ratio_m1 h stackBase out1 arg1 arg2 = .ok (ret, h') ∧
      feAlloc h' out1 ∧
      stackFresh h' stackBase 7 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧ TightBound r0 r1 r2 r3 r4 ∧
        let U := eval51 u0 u1 u2 u3 u4
        let V := eval51 v0 v1 v2 v3 v4
        let rInit := (U * ((U * V) ^ (2 ^ 252 - 3))) % p25519
        let chk := (rInit * rInit * V) % p25519
        (eval51 r0 r1 r2 r3 r4 * eval51 r0 r1 r2 r3 r4) % p25519 =
          (if (chk + U) % p25519 = 0 ∨ (chk + U * feSqrtM1Val) % p25519 = 0 then
            (rInit * rInit * (feSqrtM1Val * feSqrtM1Val)) % p25519
          else (rInit * rInit) % p25519) := by
  have hnone : ∀ j < 7, h (stackBase + j) = none := hsf
  have hne_out : ∀ j < 7, out1.alloc ≠ stackBase + j := fun j hj heq => by
    rcases hout with ⟨_, blk, hl, _⟩; rw [heq, hnone j hj] at hl; cases hl
  have hne_u : ∀ j < 7, arg1.alloc ≠ stackBase + j := fun j hj => feAt_alloc_ne_of_none hu (hnone j hj)
  have hne_v : ∀ j < 7, arg2.alloc ≠ stackBase + j := fun j hj => feAt_alloc_ne_of_none hv (hnone j hj)
  have hslot_ne : ∀ i j : Nat, i ≠ j → stackBase + i ≠ stackBase + j := fun _ _ hij heq => hij (Nat.add_left_cancel heq)
  -- Allocate rodata FE_SQRT_M1 at stackBase + 0
  obtain ⟨h1, hro, hroAlloc, hroAt, fro⟩ := allocConstU64Arr_5_spec
    (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
    (2117202627021982 : U64) (765476049583133 : U64) (hnone 0 (by decide))
  let roP : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have hroLB : LooseBound (1718705420411056 : U64) (234908883556509 : U64)
      (2233514472574048 : U64) (2117202627021982 : U64) (765476049583133 : U64) :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  -- Allocate w at stackBase + 1 and compute w = arg1 * arg2
  have hn1 : h1 (stackBase + 1) = none := by rw [fro _ (hslot_ne 1 0 (by decide))]; exact hnone 1 (by decide)
  obtain ⟨h2, haw, ⟨blkw, hlw, hszw⟩, fw⟩ := allocBlock_spec (sz := 40) hn1
  let wP : Ptr := { alloc := stackBase + 1, offset := (0 : I64) }
  have hwAlloc2 : feAlloc h2 wP := ⟨rfl, blkw, hlw, by omega⟩
  have hu2 := feAt_of_frame (feAt_of_frame hu (fro _ (hne_u 0 (by decide)))) (fw _ (hne_u 1 (by decide)))
  have hv2 := feAt_of_frame (feAt_of_frame hv (fro _ (hne_v 0 (by decide)))) (fw _ (hne_v 1 (by decide)))
  obtain ⟨h3, hmw, hwAlloc3, fmw, w0, w1, w2, w3, w4, hwAt3, hwTB3, hwVal3⟩ :=
    field_fe_carry_mul_spec h2 wP arg1 arg2 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hwAlloc2 hu2 hv2 huLB hvLB
  -- Allocate tmp1, tmp2, tmp3 at stackBase + 2, 3, 4
  have hfr_03 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → h3 k = h k := fun k h0 h1' => by
    rw [fmw k h1', fw k h1', fro k h0]
  obtain ⟨h4, hat1, ⟨blkt1, hlt1, hszt1⟩, ft1⟩ :=
    allocBlock_spec (h := h3) (id := stackBase + 2) (sz := 40) (by rw [hfr_03 _ (hslot_ne 2 0 (by decide)) (hslot_ne 2 1 (by decide))]; exact hnone 2 (by decide))
  obtain ⟨h5, hat2, ⟨blkt2, hlt2, hszt2⟩, ft2⟩ :=
    allocBlock_spec (h := h4) (id := stackBase + 3) (sz := 40) (by rw [ft1 _ (hslot_ne 3 2 (by decide)), hfr_03 _ (hslot_ne 3 0 (by decide)) (hslot_ne 3 1 (by decide))]; exact hnone 3 (by decide))
  obtain ⟨h6, hat3, ⟨blkt3, hlt3, hszt3⟩, ft3⟩ :=
    allocBlock_spec (h := h5) (id := stackBase + 4) (sz := 40) (by rw [ft2 _ (hslot_ne 4 3 (by decide)), ft1 _ (hslot_ne 4 2 (by decide)), hfr_03 _ (hslot_ne 4 0 (by decide)) (hslot_ne 4 1 (by decide))]; exact hnone 4 (by decide))
  let t1P : Ptr := { alloc := stackBase + 2, offset := (0 : I64) }
  let t2P : Ptr := { alloc := stackBase + 3, offset := (0 : I64) }
  let t3P : Ptr := { alloc := stackBase + 4, offset := (0 : I64) }
  have hfr_36 : ∀ k, k ≠ stackBase + 2 → k ≠ stackBase + 3 → k ≠ stackBase + 4 → h6 k = h3 k := fun k h2' h3' h4' => by
    rw [ft3 k h4', ft2 k h3', ft1 k h2']
  have hwAlloc6 := feAlloc_of_frame (h' := h6) hwAlloc3 (hfr_36 _ (hslot_ne 1 2 (by decide)) (hslot_ne 1 3 (by decide)) (hslot_ne 1 4 (by decide)))
  have hwAt6 := feAt_of_frame (h' := h6) hwAt3 (hfr_36 _ (hslot_ne 1 2 (by decide)) (hslot_ne 1 3 (by decide)) (hslot_ne 1 4 (by decide)))
  have ht1Alloc6 : feAlloc h6 t1P :=
    feAlloc_of_frame (feAlloc_of_frame ⟨rfl, blkt1, hlt1, by omega⟩ (ft2 _ (hslot_ne 2 3 (by decide)))) (ft3 _ (hslot_ne 2 4 (by decide)))
  have ht2Alloc6 : feAlloc h6 t2P :=
    feAlloc_of_frame ⟨rfl, blkt2, hlt2, by omega⟩ (ft3 _ (hslot_ne 3 4 (by decide)))
  have ht3Alloc6 : feAlloc h6 t3P := ⟨rfl, blkt3, hlt3, by omega⟩
  have hu6 := feAt_of_frame (h' := h6) hu (by rw [hfr_36 _ (hne_u 2 (by decide)) (hne_u 3 (by decide)) (hne_u 4 (by decide)), hfr_03 _ (hne_u 0 (by decide)) (hne_u 1 (by decide))])
  -- Run 23-step addition chain
  obtain ⟨h7, hchain, hwAlloc7, ht1Alloc7, ht2Alloc7, ht3Alloc7, fchain, r0, r1, r2, r3, r4, hrAt7, hrTB7, hrVal7⟩ :=
    fe_carry_sqrt_chain_spec h6 wP t1P t2P t3P arg1 w0 w1 w2 w3 w4 u0 u1 u2 u3 u4
      (hslot_ne 1 2 (by decide)) (hslot_ne 1 3 (by decide)) (hslot_ne 1 4 (by decide))
      (hslot_ne 2 3 (by decide)) (hslot_ne 2 4 (by decide)) (hslot_ne 3 4 (by decide))
      (hne_u 2 (by decide)) (hne_u 3 (by decide)) (hne_u 4 (by decide))
      hwAlloc6 ht1Alloc6 ht2Alloc6 ht3Alloc6 hwAt6 hwTB3 hu6 huLB
  have hfr_07 : ∀ k, (∀ j < 5, k ≠ stackBase + j) → h7 k = h k := fun k hall => by
    rw [fchain k (hall 2 (by decide)) (hall 3 (by decide)) (hall 4 (by decide)),
      hfr_36 k (hall 2 (by decide)) (hall 3 (by decide)) (hall 4 (by decide)),
      hfr_03 k (hall 0 (by decide)) (hall 1 (by decide))]
  have hri_eq : eval51 r0 r1 r2 r3 r4 % p25519 =
      (eval51 u0 u1 u2 u3 u4 * ((eval51 u0 u1 u2 u3 u4 * eval51 v0 v1 v2 v3 v4) ^ (2 ^ 252 - 3))) % p25519 := by
    rw [hrVal7, mod_mul_congr rfl (mod_pow_congr (2 ^ 252 - 3) hwVal3)]
  -- Allocate b at stackBase + 5 (32 bytes)
  obtain ⟨h8, hab, ⟨blkb, hlb, hszb⟩, fb⟩ :=
    allocBlock_spec (h := h7) (id := stackBase + 5) (sz := 32) (by rw [hfr_07 _ (fun j hj => hslot_ne 5 j (Nat.ne_of_gt hj))]; exact hnone 5 (by decide))
  let bP : Ptr := { alloc := stackBase + 5, offset := (0 : I64) }
  -- check (t2P) = r^2 * arg2; b = to_bytes check
  have ht2Alloc8 := feAlloc_of_frame ht2Alloc7 (fb _ (hslot_ne 3 5 (by decide)))
  have hrAt8 := feAt_of_frame hrAt7 (fb _ (hslot_ne 2 5 (by decide)))
  obtain ⟨h9, hcsq, ht2Alloc9, fcsq, q0, q1, q2, q3, q4, hqAt9, hqTB9, hqVal9⟩ :=
    field_fe_carry_square_spec h8 t2P t1P r0 r1 r2 r3 r4 ht2Alloc8 hrAt8 (tight_to_loose hrTB7)
  have hv9 := feAt_of_frame (h' := h9) hv (by rw [fcsq _ (hne_v 3 (by decide)), fb _ (hne_v 5 (by decide)), hfr_07 _ (fun j hj => hne_v j (Nat.lt_trans hj (by decide)))])
  obtain ⟨h10, hcmul, ht2Alloc10, fcmul, k0, k1, k2, k3, k4, hkAt10, hkTB10, hkVal10⟩ :=
    field_fe_carry_mul_spec h9 t2P t2P arg2 q0 q1 q2 q3 q4 v0 v1 v2 v3 v4 ht2Alloc9 hqAt9 hv9 (tight_to_loose hqTB9) hvLB
  have hchk_eq : eval51 k0 k1 k2 k3 k4 % p25519 =
      ((eval51 r0 r1 r2 r3 r4 * eval51 r0 r1 r2 r3 r4) * eval51 v0 v1 v2 v3 v4) % p25519 := by
    rw [hkVal10, mod_mul_congr hqVal9 rfl]
  have hbAlloc10 : bytes32Alloc h10 bP :=
    bytes32Alloc_of_frame (bytes32Alloc_of_frame ⟨rfl, blkb, hlb, by omega⟩ (fcsq _ (hslot_ne 5 3 (by decide)))) (fcmul _ (hslot_ne 5 3 (by decide)))
  obtain ⟨h11, htb_b, hbAlloc11, ftb, bsB, hbsB11, hevB, hltB⟩ :=
    field_fe_to_bytes_spec h10 bP t2P k0 k1 k2 k3 k4 hbAlloc10 hkAt10 hkTB10
  -- u (t3P) = carry arg1; neg_u (wP) = carry_opp u; neg_u_i (t2P) = neg_u * FE_SQRT_M1
  have hfr_7_11 : ∀ k, k ≠ stackBase + 3 → k ≠ stackBase + 5 → h11 k = h7 k := fun k h3' h5' => by
    rw [ftb k h5', fcmul k h3', fcsq k h3', fb k h5']
  have ht3Alloc11 := feAlloc_of_frame ht3Alloc7 (hfr_7_11 _ (hslot_ne 4 3 (by decide)) (hslot_ne 4 5 (by decide)))
  have hu11 := feAt_of_frame (h' := h11) hu (by rw [hfr_7_11 _ (hne_u 3 (by decide)) (hne_u 5 (by decide)), hfr_07 _ (fun j hj => hne_u j (Nat.lt_trans hj (by decide)))])
  obtain ⟨h12, hcu, ht3Alloc12, fcu, uc0, uc1, uc2, uc3, uc4, hucAt12, hucTB12, hucVal12⟩ :=
    field_fe_carry_spec h11 t3P arg1 u0 u1 u2 u3 u4 ht3Alloc11 hu11 huLB
  have hwAlloc12 := feAlloc_of_frame (feAlloc_of_frame hwAlloc7 (hfr_7_11 _ (hslot_ne 1 3 (by decide)) (hslot_ne 1 5 (by decide)))) (fcu _ (hslot_ne 1 4 (by decide)))
  obtain ⟨h13, hnegu, hwAlloc13, fnegu, nu0, nu1, nu2, nu3, nu4, hnuAt13, hnuTB13, hnuVal13⟩ :=
    field_fe_carry_opp_spec h12 wP t3P uc0 uc1 uc2 uc3 uc4 hwAlloc12 hucAt12 hucTB12
  have hnu_sum : (eval51 nu0 nu1 nu2 nu3 nu4 + eval51 u0 u1 u2 u3 u4) % p25519 = 0 := by
    rw [Nat.add_mod, ← hucVal12, ← Nat.add_mod]; exact hnuVal13
  have ht2Alloc13 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht2Alloc10 (ftb _ (hslot_ne 3 5 (by decide)))) (fcu _ (hslot_ne 3 4 (by decide)))) (fnegu _ (hslot_ne 3 1 (by decide)))
  have hroAt13 := feAt_of_frame (h' := h13) hroAt (by
    rw [fnegu _ (hslot_ne 0 1 (by decide)), fcu _ (hslot_ne 0 4 (by decide)),
      hfr_7_11 _ (hslot_ne 0 3 (by decide)) (hslot_ne 0 5 (by decide)),
      fchain _ (hslot_ne 0 2 (by decide)) (hslot_ne 0 3 (by decide)) (hslot_ne 0 4 (by decide)),
      hfr_36 _ (hslot_ne 0 2 (by decide)) (hslot_ne 0 3 (by decide)) (hslot_ne 0 4 (by decide)),
      fmw _ (hslot_ne 0 1 (by decide)), fw _ (hslot_ne 0 1 (by decide))])
  obtain ⟨h14, hnegui, ht2Alloc14, fnegui, nui0, nui1, nui2, nui3, nui4, hnuiAt14, hnuiTB14, hnuiVal14⟩ :=
    field_fe_carry_mul_spec h13 t2P wP roP nu0 nu1 nu2 nu3 nu4
      (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
      (2117202627021982 : U64) (765476049583133 : U64)
      ht2Alloc13 hnuAt13 hroAt13 (tight_to_loose hnuTB13) hroLB
  have hnui_sum : (eval51 nui0 nui1 nui2 nui3 nui4 + eval51 u0 u1 u2 u3 u4 * feSqrtM1Val) % p25519 = 0 := by
    rw [Nat.add_mod, hnuiVal14, ← Nat.add_mod]
    exact mod_mul_neg_eq_zero hnu_sum
  -- Three constant-time byte comparisons using stackBase + 6
  have hfr_11_14 : ∀ k, k ≠ stackBase + 4 → k ≠ stackBase + 1 → k ≠ stackBase + 3 → h14 k = h11 k := fun k h4' h1' h3' => by
    rw [fnegui k h3', fnegu k h1', fcu k h4']
  have hsf14 : stackFresh h14 (stackBase + 6) 1 := by
    intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    rw [hj0, Nat.add_zero, hfr_11_14 _ (hslot_ne 6 4 (by decide)) (hslot_ne 6 1 (by decide)) (hslot_ne 6 3 (by decide)),
      hfr_7_11 _ (hslot_ne 6 3 (by decide)) (hslot_ne 6 5 (by decide)),
      hfr_07 _ (fun m hm => hslot_ne 6 m (Nat.ne_of_gt (Nat.lt_trans hm (by decide))))]
    exact hnone 6 (by decide)
  have hbAlloc14 := bytes32Alloc_of_frame hbAlloc11 (hfr_11_14 _ (hslot_ne 5 4 (by decide)) (hslot_ne 5 1 (by decide)) (hslot_ne 5 3 (by decide)))
  have hbsB14 := bytes32At_of_frame hbsB11 (hfr_11_14 _ (hslot_ne 5 4 (by decide)) (hslot_ne 5 1 (by decide)) (hslot_ne 5 3 (by decide)))
  have hucAt14 := feAt_of_frame (feAt_of_frame hucAt12 (fnegu _ (hslot_ne 4 1 (by decide)))) (fnegui _ (hslot_ne 4 3 (by decide)))
  obtain ⟨c_ok, h15, heq1, f15, hc_ok⟩ :=
    field_fe_equal_bytes_spec h14 (stackBase + 6) t3P bP uc0 uc1 uc2 uc3 uc4 bsB hsf14 hucAt14 hucTB12 hbAlloc14 hbsB14
  have hsf15 : stackFresh h15 (stackBase + 6) 1 := stackFresh_of_frame hsf14 (fun _ _ => f15 _)
  have hnuAt15 := feAt_of_frame (feAt_of_frame hnuAt13 (fnegui _ (hslot_ne 1 3 (by decide)))) (f15 _)
  obtain ⟨c_fl, h16, heq2, f16, hc_fl⟩ :=
    field_fe_equal_bytes_spec h15 (stackBase + 6) wP bP nu0 nu1 nu2 nu3 nu4 bsB hsf15 hnuAt15 hnuTB13
      (bytes32Alloc_of_frame hbAlloc14 (f15 _)) (bytes32At_of_frame hbsB14 (f15 _))
  have hsf16 : stackFresh h16 (stackBase + 6) 1 := stackFresh_of_frame hsf15 (fun _ _ => f16 _)
  have hnuiAt16 := feAt_of_frame (feAt_of_frame hnuiAt14 (f15 _)) (f16 _)
  obtain ⟨c_fli, h17, heq3, f17, hc_fli⟩ :=
    field_fe_equal_bytes_spec h16 (stackBase + 6) t2P bP nui0 nui1 nui2 nui3 nui4 bsB hsf16 hnuiAt16 hnuiTB14
      (bytes32Alloc_of_frame hbAlloc14 ((f16 _).trans (f15 _))) (bytes32At_of_frame hbsB14 ((f16 _).trans (f15 _)))
  have hfr_14_17 : ∀ k, h17 k = h14 k := fun k => (f17 k).trans ((f16 k).trans (f15 k))
  -- r_prime (t2P) = r * FE_SQRT_M1; cond_assign r r_prime (c_fl ||| c_fli)
  have ht2Alloc17 := feAlloc_of_frame ht2Alloc14 (hfr_14_17 _)
  have hrAt17 := feAt_of_frame (h' := h17) hrAt7 (by rw [hfr_14_17 _, hfr_11_14 _ (hslot_ne 2 4 (by decide)) (hslot_ne 2 1 (by decide)) (hslot_ne 2 3 (by decide)), hfr_7_11 _ (hslot_ne 2 3 (by decide)) (hslot_ne 2 5 (by decide))])
  have hroAt17 := feAt_of_frame (h' := h17) hroAt13 (by rw [hfr_14_17 _, fnegui _ (hslot_ne 0 3 (by decide))])
  obtain ⟨h18, hrp, ht2Alloc18, frp, rp0, rp1, rp2, rp3, rp4, hrpAt18, hrpTB18, hrpVal18⟩ :=
    field_fe_carry_mul_spec h17 t2P t1P roP r0 r1 r2 r3 r4
      (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
      (2117202627021982 : U64) (765476049583133 : U64)
      ht2Alloc17 hrAt17 hroAt17 (tight_to_loose hrTB7) hroLB
  have hflag_or : (c_fl ||| c_fli) = (0 : I64) ∨ (c_fl ||| c_fli) = (1 : I64) := by
    rw [hc_fl, hc_fli]
    split <;> split <;> first | (left; decide) | (right; decide)
  have ht1Alloc18 := feAlloc_of_frame (h' := h18) ht1Alloc7 (by
    rw [frp _ (hslot_ne 2 3 (by decide)), hfr_14_17 _,
      hfr_11_14 _ (hslot_ne 2 4 (by decide)) (hslot_ne 2 1 (by decide)) (hslot_ne 2 3 (by decide)),
      hfr_7_11 _ (hslot_ne 2 3 (by decide)) (hslot_ne 2 5 (by decide))])
  have hrAt18 := feAt_of_frame hrAt17 (frp _ (hslot_ne 2 3 (by decide)))
  obtain ⟨h19, hca, ht1Alloc19, fca, hrSelAt19⟩ :=
    field_fe_cond_assign_spec h18 t1P t2P (c_fl ||| c_fli) r0 r1 r2 r3 r4 rp0 rp1 rp2 rp3 rp4
      ht1Alloc18 hrAt18 hrpAt18 hflag_or
  have hrSelTB : TightBound
      (if (c_fl ||| c_fli) == (0 : I64) then r0 else rp0)
      (if (c_fl ||| c_fli) == (0 : I64) then r1 else rp1)
      (if (c_fl ||| c_fli) == (0 : I64) then r2 else rp2)
      (if (c_fl ||| c_fli) == (0 : I64) then r3 else rp3)
      (if (c_fl ||| c_fli) == (0 : I64) then r4 else rp4) := by
    rcases hflag_or with h0 | h1'
    · rw [h0]; simp only [beq_self_eq_true, ↓reduceIte]; exact hrTB7
    · rw [h1']; simp only [show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hrpTB18
  -- out1 = fe_carry_abs r
  have hfr_0_19 : ∀ k, (∀ j < 6, k ≠ stackBase + j) → h19 k = h k := fun k hall => by
    rw [fca k (hall 2 (by decide)), frp k (hall 3 (by decide)), hfr_14_17 k,
      hfr_11_14 k (hall 4 (by decide)) (hall 1 (by decide)) (hall 3 (by decide)),
      hfr_7_11 k (hall 3 (by decide)) (hall 5 (by decide)),
      hfr_07 k (fun m hm => hall m (Nat.lt_trans hm (by decide)))]
  have hsf19 : stackFresh h19 (stackBase + 6) 1 := by
    intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    rw [hj0, Nat.add_zero, hfr_0_19 _ (fun m hm => hslot_ne 6 m (Nat.ne_of_gt hm))]
    exact hnone 6 (by decide)
  have hout19 := feAlloc_of_frame hout (hfr_0_19 _ (fun m hm => hne_out m (Nat.lt_trans hm (by decide))))
  obtain ⟨h20, habs, hout20, hsf20, fabs, o0, o1, o2, o3, o4, hoAt20, hoTB20, hoSq20⟩ :=
    field_fe_carry_abs_spec h19 (stackBase + 6) out1 t1P _ _ _ _ _ hsf19 hout19 hrSelAt19 hrSelTB
  -- Zero and free stackBase + 0..5
  have hfr_14_20 : ∀ j < 6, h20 (stackBase + j) = h19 (stackBase + j) := fun j hj =>
    fabs _ (hne_out j (Nat.lt_trans hj (by decide))).symm
  have hwAlloc20 := feAlloc_of_frame (h' := h20) hwAlloc13 (by rw [hfr_14_20 1 (by decide), fca _ (hslot_ne 1 2 (by decide)), frp _ (hslot_ne 1 3 (by decide)), hfr_14_17 _, fnegui _ (hslot_ne 1 3 (by decide))])
  have ht1Alloc20 := feAlloc_of_frame ht1Alloc19 (hfr_14_20 2 (by decide))
  have ht2Alloc20 := feAlloc_of_frame (h' := h20) ht2Alloc18 (by rw [hfr_14_20 3 (by decide), fca _ (hslot_ne 3 2 (by decide))])
  have ht3Alloc20 := feAlloc_of_frame (h' := h20) ht3Alloc12 (by rw [hfr_14_20 4 (by decide), fca _ (hslot_ne 4 2 (by decide)), frp _ (hslot_ne 4 3 (by decide)), hfr_14_17 _, fnegui _ (hslot_ne 4 3 (by decide)), fnegu _ (hslot_ne 4 1 (by decide))])
  have hbAlloc20 := bytes32Alloc_of_frame (h' := h20) hbAlloc14 (by rw [hfr_14_20 5 (by decide), fca _ (hslot_ne 5 2 (by decide)), frp _ (hslot_ne 5 3 (by decide)), hfr_14_17 _])
  have hroAlloc20 := feAlloc_of_frame (h' := h20) hroAlloc (by
    rw [hfr_14_20 0 (by decide), fca _ (hslot_ne 0 2 (by decide)), frp _ (hslot_ne 0 3 (by decide)), hfr_14_17 _,
      fnegui _ (hslot_ne 0 3 (by decide)), fnegu _ (hslot_ne 0 1 (by decide)), fcu _ (hslot_ne 0 4 (by decide)),
      hfr_7_11 _ (hslot_ne 0 3 (by decide)) (hslot_ne 0 5 (by decide)),
      fchain _ (hslot_ne 0 2 (by decide)) (hslot_ne 0 3 (by decide)) (hslot_ne 0 4 (by decide)),
      hfr_36 _ (hslot_ne 0 2 (by decide)) (hslot_ne 0 3 (by decide)) (hslot_ne 0 4 (by decide)),
      fmw _ (hslot_ne 0 1 (by decide)), fw _ (hslot_ne 0 1 (by decide))])
  obtain ⟨h21, hz1, hzw1, fz1⟩ := zeroBytes_spec (p := wP) (n := 40) rfl hwAlloc20.2
  obtain ⟨h22, hz2, hzt1, fz2⟩ := zeroBytes_spec (p := t1P) (n := 40) rfl (feAlloc_of_frame ht1Alloc20 (fz1 _ (hslot_ne 2 1 (by decide)))).2
  obtain ⟨h23, hz3, hzt2, fz3⟩ := zeroBytes_spec (p := t2P) (n := 40) rfl (feAlloc_of_frame ht2Alloc20 ((fz2 _ (hslot_ne 3 2 (by decide))).trans (fz1 _ (hslot_ne 3 1 (by decide))))).2
  obtain ⟨h24, hz4, hzt3, fz4⟩ := zeroBytes_spec (p := t3P) (n := 40) rfl (feAlloc_of_frame ht3Alloc20 ((fz3 _ (hslot_ne 4 3 (by decide))).trans ((fz2 _ (hslot_ne 4 2 (by decide))).trans (fz1 _ (hslot_ne 4 1 (by decide)))))).2
  obtain ⟨h25, hz5, hzb5, fz5⟩ := zeroBytes_spec (p := bP) (n := 32) rfl (bytes32Alloc_of_frame hbAlloc20 ((fz4 _ (hslot_ne 5 4 (by decide))).trans ((fz3 _ (hslot_ne 5 3 (by decide))).trans ((fz2 _ (hslot_ne 5 2 (by decide))).trans (fz1 _ (hslot_ne 5 1 (by decide))))))).2
  obtain ⟨h26, hf5, hn5', ff5⟩ := freeBlock_spec (h := h25) (id := stackBase + 5) (let ⟨b, hl, _⟩ := hzb5; ⟨b, hl⟩)
  obtain ⟨h27, hf4, hn4', ff4⟩ := freeBlock_spec (h := h26) (id := stackBase + 4) (let ⟨b, hl, _⟩ := hzt3; ⟨b, by rw [ff5 _ (hslot_ne 4 5 (by decide)), fz5 _ (hslot_ne 4 5 (by decide))]; exact hl⟩)
  obtain ⟨h28, hf3, hn3', ff3⟩ := freeBlock_spec (h := h27) (id := stackBase + 3) (let ⟨b, hl, _⟩ := hzt2; ⟨b, by rw [ff4 _ (hslot_ne 3 4 (by decide)), ff5 _ (hslot_ne 3 5 (by decide)), fz5 _ (hslot_ne 3 5 (by decide)), fz4 _ (hslot_ne 3 4 (by decide))]; exact hl⟩)
  obtain ⟨h29, hf2, hn2', ff2⟩ := freeBlock_spec (h := h28) (id := stackBase + 2) (let ⟨b, hl, _⟩ := hzt1; ⟨b, by rw [ff3 _ (hslot_ne 2 3 (by decide)), ff4 _ (hslot_ne 2 4 (by decide)), ff5 _ (hslot_ne 2 5 (by decide)), fz5 _ (hslot_ne 2 5 (by decide)), fz4 _ (hslot_ne 2 4 (by decide)), fz3 _ (hslot_ne 2 3 (by decide))]; exact hl⟩)
  obtain ⟨h30, hf1, hn1', ff1⟩ := freeBlock_spec (h := h29) (id := stackBase + 1) (let ⟨b, hl, _⟩ := hzw1; ⟨b, by rw [ff2 _ (hslot_ne 1 2 (by decide)), ff3 _ (hslot_ne 1 3 (by decide)), ff4 _ (hslot_ne 1 4 (by decide)), ff5 _ (hslot_ne 1 5 (by decide)), fz5 _ (hslot_ne 1 5 (by decide)), fz4 _ (hslot_ne 1 4 (by decide)), fz3 _ (hslot_ne 1 3 (by decide)), fz2 _ (hslot_ne 1 2 (by decide))]; exact hl⟩)
  obtain ⟨h31, hf0, hn0', ff0⟩ := freeBlock_spec (h := h30) (id := stackBase + 0) (let ⟨_, b, hl, _⟩ := hroAlloc20; ⟨b, by rw [ff1 _ (hslot_ne 0 1 (by decide)), ff2 _ (hslot_ne 0 2 (by decide)), ff3 _ (hslot_ne 0 3 (by decide)), ff4 _ (hslot_ne 0 4 (by decide)), ff5 _ (hslot_ne 0 5 (by decide)), fz5 _ (hslot_ne 0 5 (by decide)), fz4 _ (hslot_ne 0 4 (by decide)), fz3 _ (hslot_ne 0 3 (by decide)), fz2 _ (hslot_ne 0 2 (by decide)), fz1 _ (hslot_ne 0 1 (by decide))]; exact hl⟩)
  have hfr_20_31 : ∀ k, (∀ j < 6, k ≠ stackBase + j) → h31 k = h20 k := fun k hall => by
    rw [ff0 k (hall 0 (by decide)), ff1 k (hall 1 (by decide)), ff2 k (hall 2 (by decide)),
      ff3 k (hall 3 (by decide)), ff4 k (hall 4 (by decide)), ff5 k (hall 5 (by decide)),
      fz5 k (hall 5 (by decide)), fz4 k (hall 4 (by decide)), fz3 k (hall 3 (by decide)),
      fz2 k (hall 2 (by decide)), fz1 k (hall 1 (by decide))]
  have hsf31 : stackFresh h31 stackBase 7 := by
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn0'
    · rw [ff0 _ (hslot_ne 1 0 (by decide))]; exact hn1'
    · rw [ff0 _ (hslot_ne 2 0 (by decide)), ff1 _ (hslot_ne 2 1 (by decide))]; exact hn2'
    · rw [ff0 _ (hslot_ne 3 0 (by decide)), ff1 _ (hslot_ne 3 1 (by decide)), ff2 _ (hslot_ne 3 2 (by decide))]; exact hn3'
    · rw [ff0 _ (hslot_ne 4 0 (by decide)), ff1 _ (hslot_ne 4 1 (by decide)), ff2 _ (hslot_ne 4 2 (by decide)), ff3 _ (hslot_ne 4 3 (by decide))]; exact hn4'
    · rw [ff0 _ (hslot_ne 5 0 (by decide)), ff1 _ (hslot_ne 5 1 (by decide)), ff2 _ (hslot_ne 5 2 (by decide)), ff3 _ (hslot_ne 5 3 (by decide)), ff4 _ (hslot_ne 5 4 (by decide))]; exact hn5'
    · rw [hfr_20_31 _ (fun m hm => hslot_ne 6 m (Nat.ne_of_gt hm))]
      simpa only [Nat.add_zero] using hsf20 0 (by decide)
  have hfr_final : ∀ k ≠ out1.alloc, h31 k = h k := fun k hk => by
    by_cases hslot : ∃ j < 7, k = stackBase + j
    · rcases hslot with ⟨j, hj, rfl⟩
      rw [hsf31 j hj, hnone j hj]
    · have hall : ∀ j < 6, k ≠ stackBase + j := fun j hj heq => hslot ⟨j, Nat.lt_trans hj (by decide), heq⟩
      rw [hfr_20_31 k hall, fabs k hk, hfr_0_19 k hall]
  -- Connect c_fl ||| c_fli with the algebraic conditions on chk
  let U := eval51 u0 u1 u2 u3 u4
  let V := eval51 v0 v1 v2 v3 v4
  let rInit := (U * ((U * V) ^ (2 ^ 252 - 3))) % p25519
  let chk := (rInit * rInit * V) % p25519
  have hevB_chk : evalBytes32 bsB = chk := by
    rw [hevB, hchk_eq]
    dsimp only [chk, rInit, U, V]
    rw [mod_mul_congr (mod_mul_congr hri_eq hri_eq) rfl]
    rw [mod_mul_congr (mod_mul_congr (Nat.mod_mod _ _).symm (Nat.mod_mod _ _).symm) rfl]
  have hfl_iff : eval51 nu0 nu1 nu2 nu3 nu4 % p25519 = evalBytes32 bsB ↔ (chk + U) % p25519 = 0 := by
    rw [hevB_chk]
    have h1' := mod_neg_iff hnu_sum chk
    have hchk_mod : chk % p25519 = chk := Nat.mod_eq_of_lt (Nat.mod_lt _ (by unfold p25519; decide))
    rw [hchk_mod] at h1'; exact h1'
  have hfli_iff : eval51 nui0 nui1 nui2 nui3 nui4 % p25519 = evalBytes32 bsB ↔ (chk + U * feSqrtM1Val) % p25519 = 0 := by
    rw [hevB_chk]
    have h1' := mod_neg_iff hnui_sum chk
    have hchk_mod : chk % p25519 = chk := Nat.mod_eq_of_lt (Nat.mod_lt _ (by unfold p25519; decide))
    rw [hchk_mod] at h1'; exact h1'
  have hor_cond : ((c_fl ||| c_fli) == (0 : I64)) = false ↔
      ((chk + U) % p25519 = 0 ∨ (chk + U * feSqrtM1Val) % p25519 = 0) := by
    rw [hc_fl, hc_fli]
    by_cases hA : eval51 nu0 nu1 nu2 nu3 nu4 % p25519 = evalBytes32 bsB <;>
    by_cases hB : eval51 nui0 nui1 nui2 nui3 nui4 % p25519 = evalBytes32 bsB
    · simp only [hA, hB, ↓reduceIte, hfl_iff.mp hA, true_or, iff_true]; decide
    · simp only [hA, hB, ↓reduceIte, hfl_iff.mp hA, true_or, iff_true]; decide
    · simp only [hA, hB, ↓reduceIte, hfli_iff.mp hB, or_true, iff_true]; decide
    · have hnA : ¬ ((chk + U) % p25519 = 0) := fun h => hA (hfl_iff.mpr h)
      have hnB : ¬ ((chk + U * feSqrtM1Val) % p25519 = 0) := fun h => hB (hfli_iff.mpr h)
      simp only [hA, hB, ↓reduceIte, hnA, hnB, or_self, iff_false]; decide
  refine ⟨c_ok ||| c_fl, h31, ?_,
    feAlloc_of_frame hout20 (hfr_20_31 _ (fun m hm => hne_out m (Nat.lt_trans hm (by decide)))),
    hsf31, hfr_final, o0, o1, o2, o3, o4,
    feAt_of_frame hoAt20 (hfr_20_31 _ (fun m hm => hne_out m (Nat.lt_trans hm (by decide)))), hoTB20, ?_⟩
  · unfold field_fe_carry_sqrt_ratio_m1
    dsimp only [roP, wP, t1P, t2P, t3P, bP] at hmw hchain hcsq hcmul htb_b hcu hnegu hnegui heq1 heq2 heq3 hrp hca habs hz1 hz2 hz3 hz4 hz5
    simp only [hro, haw, hmw, hat1, hat2, hat3, bind_ok_eq]
    rw [hchain]
    unfold field_fe_relax_cast
    simp only [pure_bind_eq, bind_ok_eq, hab, hcsq, hcmul, htb_b, hcu, hnegu, hnegui, heq1, heq2, heq3,
      hrp, hca, habs, hz1, hz2, hz3, hz4, hz5, hf5, hf4, hf3, hf2, hf1, hf0]; rfl
  · rw [hoSq20]
    by_cases hcond : (chk + U) % p25519 = 0 ∨ (chk + U * feSqrtM1Val) % p25519 = 0
    · dsimp only
      have hcond' : (chk + U) % p25519 = 0 ∨ (chk + U * feSqrtM1Val) % p25519 = 0 := hcond
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcond'))]
      have hbf := hor_cond.mpr hcond
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hsm1 : eval51 (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
          (2117202627021982 : U64) (765476049583133 : U64) = feSqrtM1Val := rfl
      rw [mod_mul_congr hrpVal18 hrpVal18, hsm1]
      have hre : eval51 r0 r1 r2 r3 r4 * feSqrtM1Val * (eval51 r0 r1 r2 r3 r4 * feSqrtM1Val) =
          (eval51 r0 r1 r2 r3 r4 * eval51 r0 r1 r2 r3 r4) * (feSqrtM1Val * feSqrtM1Val) := by
        rw [Nat.mul_assoc (eval51 r0 r1 r2 r3 r4), Nat.mul_left_comm feSqrtM1Val (eval51 r0 r1 r2 r3 r4), ← Nat.mul_assoc]
      rw [hre, mod_mul_congr (mod_mul_congr hri_eq hri_eq) rfl]
      rw [mod_mul_congr (mod_mul_congr (Nat.mod_mod _ _).symm (Nat.mod_mod _ _).symm) rfl]
    · dsimp only
      have hcond' : ¬ ((chk + U) % p25519 = 0 ∨ (chk + U * feSqrtM1Val) % p25519 = 0) := hcond
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hcond' h))]
      have hbt : ((c_fl ||| c_fli) == (0 : I64)) = true := by
        cases hb : ((c_fl ||| c_fli) == (0 : I64))
        · exact False.elim (hcond (hor_cond.mp hb))
        · rfl
      simp only [hbt, ↓reduceIte]
      rw [mod_mul_congr hri_eq hri_eq]
      rw [mod_mul_congr (Nat.mod_mod _ _).symm (Nat.mod_mod _ _).symm]

/-! ## `field_fe_carry_inv` -/

private theorem pred_sq_mod (p : Nat) (hp : 2 ≤ p) : ((p - 1) * (p - 1)) % p = 1 := by
  have h1 : (p - 1) * (p - 1) = (p - 2) * p + 1 := by
    have h2 : (p - 1) * (p - 1) = p * (p - 1) - (p - 1) := by rw [Nat.sub_mul, Nat.one_mul]
    have h3 : p * (p - 1) = p * p - p := by rw [Nat.mul_sub, Nat.mul_one]
    have h4 : (p - 2) * p = p * p - 2 * p := by rw [Nat.sub_mul]
    have h5 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
    omega
  rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem inv_exp_ident (a : Nat) :
    ((a * a) ^ (2 ^ 252 - 3) * (a * a) ^ (2 ^ 252 - 3)) * (a * a) = a ^ ((p25519 - 1) / 2) := by
  have hsq : a * a = a ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
  rw [hsq, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  congr 1

private theorem inv_from_euler (r a : Nat)
    (heuler : eulerNonZeroP25519 a)
    (hinv : (r * a) % p25519 = 1) :
    r % p25519 = (a ^ (p25519 - 2)) % p25519 := by
  have hP0 : 0 < p25519 := by unfold p25519; decide
  have ha_fermat : (a ^ (p25519 - 1)) % p25519 = 1 := by
    have heq : p25519 - 1 = (p25519 - 1) / 2 + (p25519 - 1) / 2 := by
      unfold p25519
      have h1 : 2 ^ 255 = 2 * 2 ^ 254 := by rw [show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.pow_add]
      omega
    rw [heq, Nat.pow_add, Nat.mul_mod]
    rcases heuler with h1 | hm1
    · rw [h1]; decide
    · rw [hm1]
      exact pred_sq_mod p25519 (by unfold p25519; decide)
  have h1 : (a ^ (p25519 - 2)) % p25519 = (1 * a ^ (p25519 - 2)) % p25519 := by rw [Nat.one_mul]
  have h2 : (r * a * a ^ (p25519 - 2)) % p25519 = (r * a ^ (p25519 - 1)) % p25519 := by
    rw [Nat.mul_assoc, ← Nat.pow_succ', Nat.succ_eq_add_one,
      show p25519 - 2 + 1 = p25519 - 1 by unfold p25519; have : 2 ^ 5 ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by decide); omega]
  calc r % p25519
      = (r * 1) % p25519 := by rw [Nat.mul_one]
    _ = (r * a ^ (p25519 - 1)) % p25519 := mod_mul_congr rfl ha_fermat.symm
    _ = (r * a * a ^ (p25519 - 2)) % p25519 := h2.symm
    _ = (1 * a ^ (p25519 - 2)) % p25519 := mod_mul_congr hinv rfl
    _ = (a ^ (p25519 - 2)) % p25519 := h1.symm

theorem field_fe_carry_inv_spec (h : SepHeap) (stackBase : AllocId) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hsf : stackFresh h stackBase 9)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4) (hla : LooseBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_carry_inv h stackBase out1 arg1 = .ok h' ∧
      feAlloc h' out1 ∧
      stackFresh h' stackBase 9 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧ TightBound r0 r1 r2 r3 r4 ∧
        (eval51 a0 a1 a2 a3 a4 % p25519 = 0 → eval51 r0 r1 r2 r3 r4 % p25519 = 0) ∧
        (eulerNonZeroP25519 (eval51 a0 a1 a2 a3 a4) →
          (eval51 r0 r1 r2 r3 r4 * eval51 a0 a1 a2 a3 a4) % p25519 = 1 ∧
          eval51 r0 r1 r2 r3 r4 % p25519 = (eval51 a0 a1 a2 a3 a4 ^ (p25519 - 2)) % p25519) := by
  have hne_out : ∀ j < 9, out1.alloc ≠ stackBase + j := fun j hj heq => by
    rcases hout with ⟨_, blk, hl, _⟩; rw [heq, hsf j hj] at hl; cases hl
  have hne_a : ∀ j < 9, arg1.alloc ≠ stackBase + j := fun j hj => feAt_alloc_ne_of_none ha (hsf j hj)
  have hslot_ne : ∀ i j : Nat, i ≠ j → stackBase + i ≠ stackBase + j := fun _ _ hij heq => hij (Nat.add_left_cancel heq)
  obtain ⟨h1, hro, hroAlloc, hroAt, fro⟩ :=
    allocConstU64Arr_5_spec (1 : U64) (0 : U64) (0 : U64) (0 : U64) (0 : U64) (hsf 0 (by decide))
  let roP : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have hroLB : LooseBound (1 : U64) (0 : U64) (0 : U64) (0 : U64) (0 : U64) :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨h2, hat1, ⟨blkt1, hlt1, hszt1⟩, ft1⟩ :=
    allocBlock_spec (h := h1) (id := stackBase + 1) (sz := 40) (by rw [fro _ (hslot_ne 1 0 (by decide))]; exact hsf 1 (by decide))
  let t1P : Ptr := { alloc := stackBase + 1, offset := (0 : I64) }
  have ht1Alloc2 : feAlloc h2 t1P := ⟨rfl, blkt1, hlt1, by omega⟩
  have ha2 := feAt_of_frame (feAt_of_frame ha (fro _ (hne_a 0 (by decide)))) (ft1 _ (hne_a 1 (by decide)))
  obtain ⟨h3, hsq1, ht1Alloc3, fsq1, v0, v1, v2, v3, v4, hvAt3, hvTB3, hvVal3⟩ :=
    field_fe_carry_square_spec h2 t1P arg1 a0 a1 a2 a3 a4 ht1Alloc2 ha2 hla
  have hsf3 : stackFresh h3 (stackBase + 2) 7 := by
    intro j hj
    rw [Nat.add_assoc, fsq1 _ (hslot_ne (2 + j) 1 (by omega)), ft1 _ (hslot_ne (2 + j) 1 (by omega)),
      fro _ (hslot_ne (2 + j) 0 (by omega))]
    exact hsf (2 + j) (by omega)
  have hroAt3 := feAt_of_frame (feAt_of_frame hroAt (ft1 _ (hslot_ne 0 1 (by decide)))) (fsq1 _ (hslot_ne 0 1 (by decide)))
  obtain ⟨_, h4, hsqrt, ht1Alloc4, hsf4, fsqrt, s0, s1, s2, s3, s4, hsAt4, hsTB4, hsSq4⟩ :=
    field_fe_carry_sqrt_ratio_m1_spec h3 (stackBase + 2) t1P roP t1P
      (1 : U64) (0 : U64) (0 : U64) (0 : U64) (0 : U64) v0 v1 v2 v3 v4
      hsf3 ht1Alloc3 hroAt3 hvAt3 hroLB (tight_to_loose hvTB3)
  obtain ⟨h5, hsq2, ht1Alloc5, fsq2, q0, q1, q2, q3, q4, hqAt5, hqTB5, hqVal5⟩ :=
    field_fe_carry_square_spec h4 t1P t1P s0 s1 s2 s3 s4 ht1Alloc4 hsAt4 (tight_to_loose hsTB4)
  have hfr_05 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → h5 k = h k := fun k h0 h1' => by
    rw [fsq2 k h1', fsqrt k h1', fsq1 k h1', ft1 k h1', fro k h0]
  have hout5 := feAlloc_of_frame hout (hfr_05 _ (hne_out 0 (by decide)) (hne_out 1 (by decide)))
  have ha5 := feAt_of_frame ha (hfr_05 _ (hne_a 0 (by decide)) (hne_a 1 (by decide)))
  obtain ⟨h6, hmul, hout6, fmul, r0, r1, r2, r3, r4, hrAt6, hrTB6, hrVal6⟩ :=
    field_fe_carry_mul_spec h5 out1 t1P arg1 q0 q1 q2 q3 q4 a0 a1 a2 a3 a4 hout5 hqAt5 ha5 (tight_to_loose hqTB5) hla
  have ht1Alloc6 := feAlloc_of_frame ht1Alloc5 (fmul _ (hne_out 1 (by decide)).symm)
  obtain ⟨h7, hzero, ⟨blk7, hl7, _⟩, fz⟩ := zeroBytes_spec (p := t1P) (n := 40) rfl ht1Alloc6.2
  obtain ⟨h8, hf1, hn1', ff1⟩ := freeBlock_spec (h := h7) (id := stackBase + 1) ⟨blk7, hl7⟩
  have hroAlloc8 := feAlloc_of_frame (h' := h8) hroAlloc (by
    rw [ff1 _ (hslot_ne 0 1 (by decide)), fz _ (hslot_ne 0 1 (by decide)), fmul _ (hne_out 0 (by decide)).symm,
      fsq2 _ (hslot_ne 0 1 (by decide)), fsqrt _ (hslot_ne 0 1 (by decide)), fsq1 _ (hslot_ne 0 1 (by decide)),
      ft1 _ (hslot_ne 0 1 (by decide))])
  obtain ⟨h9, hf0, hn0', ff0⟩ := freeBlock_spec (h := h8) (id := stackBase + 0) (let ⟨_, b, hl, _⟩ := hroAlloc8; ⟨b, hl⟩)
  have hfr_69 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → h9 k = h6 k := fun k h0 h1' => by
    rw [ff0 k h0, ff1 k h1', fz k h1']
  have hsf9 : stackFresh h9 stackBase 9 := by
    intro j hj
    by_cases hj0 : j = 0
    · rw [hj0]; exact hn0'
    · by_cases hj1 : j = 1
      · rw [hj1, ff0 _ (hslot_ne 1 0 (by decide))]; exact hn1'
      · have hjeq : stackBase + j = (stackBase + 2) + (j - 2) := by
          rw [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
        rw [hfr_69 _ (hslot_ne j 0 hj0) (hslot_ne j 1 hj1), fmul _ (hne_out j hj).symm,
          fsq2 _ (hslot_ne j 1 hj1), hjeq]
        exact hsf4 (j - 2) (by omega)
  have hfr_final : ∀ k ≠ out1.alloc, h9 k = h k := fun k hk => by
    by_cases h0 : k = stackBase + 0
    · rw [h0, hn0', hsf 0 (by decide)]
    · by_cases h1' : k = stackBase + 1
      · rw [h1', ff0 _ (hslot_ne 1 0 (by decide)), hn1', hsf 1 (by decide)]
      · rw [hfr_69 k h0 h1', fmul k hk, hfr_05 k h0 h1']
  refine ⟨h9, ?_, feAlloc_of_frame hout6 (hfr_69 _ (hne_out 0 (by decide)) (hne_out 1 (by decide))),
    hsf9, hfr_final, r0, r1, r2, r3, r4,
    feAt_of_frame hrAt6 (hfr_69 _ (hne_out 0 (by decide)) (hne_out 1 (by decide))), hrTB6, ?_, ?_⟩
  · unfold field_fe_carry_inv field_fe_relax_cast
    dsimp only [roP, t1P] at hsq1 hsqrt hsq2 hmul hzero
    simp only [hro, hat1, hsq1, hsqrt, hsq2, hmul, hzero, hf1, hf0, bind_ok_eq, pure_bind_eq]; rfl
  · intro ha0
    rw [hrVal6, Nat.mul_mod, ha0, Nat.mul_zero, Nat.zero_mod]
  · intro heuler
    let A := eval51 a0 a1 a2 a3 a4
    have h1val : eval51 (1 : U64) (0 : U64) (0 : U64) (0 : U64) (0 : U64) = 1 := rfl
    dsimp only at hsSq4
    rw [h1val, Nat.one_mul, Nat.one_mul] at hsSq4
    have hv_pow : (eval51 v0 v1 v2 v3 v4 ^ (2 ^ 252 - 3)) % p25519 = ((A * A) ^ (2 ^ 252 - 3)) % p25519 :=
      mod_pow_congr (2 ^ 252 - 3) hvVal3
    have hvp1 : (eval51 v0 v1 v2 v3 v4 ^ (2 ^ 252 - 3)) % p25519 % p25519 =
        ((A * A) ^ (2 ^ 252 - 3)) % p25519 := by
      rw [Nat.mod_mod, hv_pow]
    have hchk_euler : (((eval51 v0 v1 v2 v3 v4 ^ (2 ^ 252 - 3)) % p25519 *
        ((eval51 v0 v1 v2 v3 v4 ^ (2 ^ 252 - 3)) % p25519) * eval51 v0 v1 v2 v3 v4) % p25519) =
        (A ^ ((p25519 - 1) / 2)) % p25519 := by
      rw [mod_mul_congr (mod_mul_congr hvp1 hvp1) hvVal3, inv_exp_ident A]
    have hinv_one : (eval51 r0 r1 r2 r3 r4 * A) % p25519 = 1 := by
      have hprod : (eval51 r0 r1 r2 r3 r4 * A) % p25519 =
          ((eval51 s0 s1 s2 s3 s4 * eval51 s0 s1 s2 s3 s4) * eval51 v0 v1 v2 v3 v4) % p25519 := by
        rw [mod_mul_congr hrVal6 rfl, Nat.mul_assoc, mod_mul_congr hqVal5 hvVal3.symm]
      rw [hchk_euler] at hsSq4
      rcases heuler with hpos | hneg
      · rw [hpos] at hsSq4
        have hno1 : ¬ ((1 + 1) % p25519 = 0) := by unfold p25519; decide
        have hno2 : ¬ ((1 + 1 * feSqrtM1Val) % p25519 = 0) := by unfold p25519 feSqrtM1Val eval51; decide
        simp only [hno1, hno2, or_self, ↓reduceIte] at hsSq4
        rw [hprod, mod_mul_congr hsSq4 rfl]
        exact hchk_euler.trans hpos
      · rw [hneg] at hsSq4
        have hyes : (p25519 - 1 + 1) % p25519 = 0 := by
          have hP0 : 1 ≤ p25519 := by unfold p25519; decide
          rw [Nat.sub_add_cancel hP0, Nat.mod_self]
        simp only [hyes, true_or, ↓reduceIte] at hsSq4
        rw [hprod, mod_mul_congr hsSq4 rfl]
        have hre : (eval51 v0 v1 v2 v3 v4 ^ (2 ^ 252 - 3) % p25519 *
            (eval51 v0 v1 v2 v3 v4 ^ (2 ^ 252 - 3) % p25519) *
            (feSqrtM1Val * feSqrtM1Val) * eval51 v0 v1 v2 v3 v4) % p25519 =
            ((eval51 v0 v1 v2 v3 v4 ^ (2 ^ 252 - 3) % p25519 *
            (eval51 v0 v1 v2 v3 v4 ^ (2 ^ 252 - 3) % p25519) * eval51 v0 v1 v2 v3 v4) *
            (feSqrtM1Val * feSqrtM1Val)) % p25519 := by
          rw [Nat.mul_assoc, Nat.mul_comm (feSqrtM1Val * feSqrtM1Val), ← Nat.mul_assoc]
        have hneg' : A ^ ((p25519 - 1) / 2) % p25519 = (p25519 - 1) % p25519 := by
          rw [hneg, Nat.mod_eq_of_lt (by unfold p25519; decide)]
        have hsq_m1 : (feSqrtM1Val * feSqrtM1Val) % p25519 = (p25519 - 1) % p25519 := by
          rw [feSqrtM1_sq_mod, Nat.mod_eq_of_lt (by unfold p25519; decide)]
        rw [hre, mod_mul_congr (hchk_euler.trans hneg') hsq_m1]
        exact pred_sq_mod p25519 (by unfold p25519; decide)
    exact ⟨hinv_one, inv_from_euler (eval51 r0 r1 r2 r3 r4) A heuler hinv_one⟩

/-! ## Montgomery ladder equivalence & `_scalarmult` verification -/

private theorem modSubP_aux (p rm am bm : Nat) (hrm : rm < p) (ham : am < p) (hbm : bm < p)
    (hsum : (rm + bm) % p = am) : rm = (am + p - bm) % p := by
  by_cases hle : bm ≤ am
  · have hsub : am + p - bm = (am - bm) + p := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : rm + bm < p
    · rw [Nat.mod_eq_of_lt h1] at hsum; omega
    · have hm := Nat.mod_eq_sub_mod (by omega : p ≤ rm + bm)
      rw [hsum, Nat.mod_eq_of_lt (by omega : rm + bm - p < p)] at hm; omega
  · have hge : p ≤ rm + bm := by
      by_cases h1 : rm + bm < p
      · rw [Nat.mod_eq_of_lt h1] at hsum; omega
      · omega
    have hm := Nat.mod_eq_sub_mod hge
    rw [hsum, Nat.mod_eq_of_lt (by omega : rm + bm - p < p)] at hm
    rw [Nat.mod_eq_of_lt (by omega : am + p - bm < p)]
    omega

private theorem modSubP_of_add_eq {r a b a' b' : Nat}
    (hr : r + b = a + 2 * p25519)
    (ha : a % p25519 = a' % p25519) (hb : b % p25519 = b' % p25519) :
    r % p25519 = modSubP a' b' := by
  unfold modSubP
  have hP0 : 0 < p25519 := by unfold p25519; decide
  have hsum : (r % p25519 + b' % p25519) % p25519 = a' % p25519 := by
    rw [← hb, ← Nat.add_mod, hr, Nat.add_mul_mod_self_right, ha]
  exact modSubP_aux p25519 (r % p25519) (a' % p25519) (b' % p25519)
    (Nat.mod_lt r hP0) (Nat.mod_lt a' hP0) (Nat.mod_lt b' hP0) hsum

private theorem modSubP_mod (a b : Nat) : modSubP a b % p25519 = modSubP a b :=
  Nat.mod_mod _ _

private theorem modSubP_add_cancel (a b : Nat) :
    (b + modSubP a b) % p25519 = a % p25519 := by
  unfold modSubP
  have hP0 : 0 < p25519 := by unfold p25519; decide
  have ham := Nat.mod_lt a hP0
  have hbm := Nat.mod_lt b hP0
  have h1 : b % p25519 + (a % p25519 + p25519 - b % p25519) = a % p25519 + p25519 := by omega
  calc (b + (a % p25519 + p25519 - b % p25519) % p25519) % p25519
      = (b % p25519 + (a % p25519 + p25519 - b % p25519) % p25519 % p25519) % p25519 := Nat.add_mod _ _ _
    _ = (b % p25519 % p25519 + (a % p25519 + p25519 - b % p25519) % p25519) % p25519 := by rw [Nat.mod_mod, Nat.mod_mod]
    _ = (b % p25519 + (a % p25519 + p25519 - b % p25519)) % p25519 := (Nat.add_mod _ _ _).symm
    _ = (a % p25519 + p25519) % p25519 := by rw [h1]
    _ = a % p25519 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ham]

/-- Monocypher's `E * (BB + 121666 * E)` used by official Odin `core:crypto/x25519` is
    algebraically identical mod `p25519` to RFC 7748 §5's `E * (AA + 121665 * E)`. -/
theorem montLadderStep_eq_rfc7748 (x1 x2 z2 x3 z3 : Nat) :
    let st := montLadderStep x1 x2 z2 x3 z3
    let A  := (x2 + z2) % p25519
    let AA := (A * A) % p25519
    let B  := modSubP x2 z2
    let BB := (B * B) % p25519
    let E  := modSubP AA BB
    st.1 = (AA * BB) % p25519 ∧
    st.2.1 = (E * ((AA + 121665 * E) % p25519)) % p25519 := by
  dsimp only [montLadderStep]
  refine ⟨rfl, ?_⟩
  let A  := (x2 + z2) % p25519
  let AA := (A * A) % p25519
  let B  := modSubP x2 z2
  let BB := (B * B) % p25519
  let E  := modSubP AA BB
  have hinner : (BB + (121666 * E) % p25519) % p25519 = (AA + 121665 * E) % p25519 := by
    have h121 : 121666 * E = E + 121665 * E := by omega
    calc (BB + (121666 * E) % p25519) % p25519
        = (BB + 121666 * E) % p25519 := by rw [Nat.add_mod BB, Nat.mod_mod (121666 * E), ← Nat.add_mod]
      _ = ((BB + E) + 121665 * E) % p25519 := by rw [h121, ← Nat.add_assoc]
      _ = ((BB + E) % p25519 + (121665 * E) % p25519) % p25519 := Nat.add_mod _ _ _
      _ = (AA % p25519 + (121665 * E) % p25519) % p25519 := by rw [modSubP_add_cancel AA BB]
      _ = (AA + 121665 * E) % p25519 := (Nat.add_mod _ _ _).symm
  exact mod_mul_congr rfl (by rw [Nat.mod_mod, Nat.mod_mod]; exact hinner)

private theorem x25519_ladder_arith_spec (h : SepHeap)
    (x1 x2 x3 z2 z3 t0 t1 : Ptr)
    (x1_0 x1_1 x1_2 x1_3 x1_4 : U64)
    (u2_0 u2_1 u2_2 u2_3 u2_4 : U64)
    (v2_0 v2_1 v2_2 v2_3 v2_4 : U64)
    (u3_0 u3_1 u3_2 u3_3 u3_4 : U64)
    (v3_0 v3_1 v3_2 v3_3 v3_4 : U64)
    (X1 U2 V2 U3 V3 : Nat)
    (hx1A : feAlloc h x1) (hx2A : feAlloc h x2) (hx3A : feAlloc h x3)
    (hz2A : feAlloc h z2) (hz3A : feAlloc h z3) (ht0A : feAlloc h t0) (ht1A : feAlloc h t1)
    (hx1At : feAt h x1 x1_0 x1_1 x1_2 x1_3 x1_4) (hx1TB : TightBound x1_0 x1_1 x1_2 x1_3 x1_4)
    (hx2At : feAt h x2 u2_0 u2_1 u2_2 u2_3 u2_4) (hx2TB : TightBound u2_0 u2_1 u2_2 u2_3 u2_4)
    (hz2At : feAt h z2 v2_0 v2_1 v2_2 v2_3 v2_4) (hz2TB : TightBound v2_0 v2_1 v2_2 v2_3 v2_4)
    (hx3At : feAt h x3 u3_0 u3_1 u3_2 u3_3 u3_4) (hx3TB : TightBound u3_0 u3_1 u3_2 u3_3 u3_4)
    (hz3At : feAt h z3 v3_0 v3_1 v3_2 v3_3 v3_4) (hz3TB : TightBound v3_0 v3_1 v3_2 v3_3 v3_4)
    (hX1 : eval51 x1_0 x1_1 x1_2 x1_3 x1_4 % p25519 = X1 % p25519)
    (hU2 : eval51 u2_0 u2_1 u2_2 u2_3 u2_4 % p25519 = U2 % p25519)
    (hV2 : eval51 v2_0 v2_1 v2_2 v2_3 v2_4 % p25519 = V2 % p25519)
    (hU3 : eval51 u3_0 u3_1 u3_2 u3_3 u3_4 % p25519 = U3 % p25519)
    (hV3 : eval51 v3_0 v3_1 v3_2 v3_3 v3_4 % p25519 = V3 % p25519)
    (hne01 : x1.alloc ≠ x2.alloc) (hne02 : x1.alloc ≠ x3.alloc) (hne03 : x1.alloc ≠ z2.alloc)
    (hne04 : x1.alloc ≠ z3.alloc) (hne05 : x1.alloc ≠ t0.alloc) (hne06 : x1.alloc ≠ t1.alloc)
    (hne12 : x2.alloc ≠ x3.alloc) (hne13 : x2.alloc ≠ z2.alloc) (hne14 : x2.alloc ≠ z3.alloc)
    (hne15 : x2.alloc ≠ t0.alloc) (hne16 : x2.alloc ≠ t1.alloc)
    (hne23 : x3.alloc ≠ z2.alloc) (hne24 : x3.alloc ≠ z3.alloc) (hne25 : x3.alloc ≠ t0.alloc) (hne26 : x3.alloc ≠ t1.alloc)
    (hne34 : z2.alloc ≠ z3.alloc) (hne35 : z2.alloc ≠ t0.alloc) (hne36 : z2.alloc ≠ t1.alloc)
    (hne45 : z3.alloc ≠ t0.alloc) (hne46 : z3.alloc ≠ t1.alloc)
    (hne56 : t0.alloc ≠ t1.alloc) :
    ∃ h', (∀ {α : Type} (k : SepHeap → Result α), (do
      let h ← field_fe_sub h t0 x3 z3
      let h ← field_fe_sub h t1 x2 z2
      let h ← field_fe_add h (← field_fe_relax_cast h x2) x2 z2
      let h ← field_fe_add h (← field_fe_relax_cast h z2) x3 z3
      let h ← field_fe_carry_mul h z3 t0 (← field_fe_relax_cast h x2)
      let h ← field_fe_carry_mul h z2 (← field_fe_relax_cast h z2) t1
      let h ← field_fe_carry_square h (← field_fe_tighten_cast h t0) t1
      let h ← field_fe_carry_square h (← field_fe_tighten_cast h t1) (← field_fe_relax_cast h x2)
      let h ← field_fe_add h (← field_fe_relax_cast h x3) z3 z2
      let h ← field_fe_sub h (← field_fe_relax_cast h z2) z3 z2
      let h ← field_fe_carry_mul h x2 t1 t0
      let h ← field_fe_sub h t1 (← field_fe_tighten_cast h t1) (← field_fe_tighten_cast h t0)
      let h ← field_fe_carry_square h z2 (← field_fe_relax_cast h z2)
      let h ← field_fe_carry_scmul_121666 h z3 t1
      let h ← field_fe_carry_square h x3 (← field_fe_relax_cast h x3)
      let h ← field_fe_add h t0 (← field_fe_tighten_cast h t0) z3
      let h ← field_fe_carry_mul h z3 (← field_fe_relax_cast h x1) (← field_fe_relax_cast h z2)
      let h ← field_fe_carry_mul h z2 t1 t0
      k h) = k h') ∧
      feAlloc h' x1 ∧ feAlloc h' x2 ∧ feAlloc h' x3 ∧ feAlloc h' z2 ∧ feAlloc h' z3 ∧ feAlloc h' t0 ∧ feAlloc h' t1 ∧
      (∀ id, id ≠ x2.alloc → id ≠ x3.alloc → id ≠ z2.alloc → id ≠ z3.alloc → id ≠ t0.alloc → id ≠ t1.alloc → h' id = h id) ∧
      ∃ nx2_0 nx2_1 nx2_2 nx2_3 nx2_4 nz2_0 nz2_1 nz2_2 nz2_3 nz2_4
        nx3_0 nx3_1 nx3_2 nx3_3 nx3_4 nz3_0 nz3_1 nz3_2 nz3_3 nz3_4 : U64,
        feAt h' x2 nx2_0 nx2_1 nx2_2 nx2_3 nx2_4 ∧ TightBound nx2_0 nx2_1 nx2_2 nx2_3 nx2_4 ∧
        feAt h' z2 nz2_0 nz2_1 nz2_2 nz2_3 nz2_4 ∧ TightBound nz2_0 nz2_1 nz2_2 nz2_3 nz2_4 ∧
        feAt h' x3 nx3_0 nx3_1 nx3_2 nx3_3 nx3_4 ∧ TightBound nx3_0 nx3_1 nx3_2 nx3_3 nx3_4 ∧
        feAt h' z3 nz3_0 nz3_1 nz3_2 nz3_3 nz3_4 ∧ TightBound nz3_0 nz3_1 nz3_2 nz3_3 nz3_4 ∧
        let (rx2, rz2, rx3, rz3) := montLadderStep X1 U2 V2 U3 V3
        eval51 nx2_0 nx2_1 nx2_2 nx2_3 nx2_4 % p25519 = rx2 % p25519 ∧
        eval51 nz2_0 nz2_1 nz2_2 nz2_3 nz2_4 % p25519 = rz2 % p25519 ∧
        eval51 nx3_0 nx3_1 nx3_2 nx3_3 nx3_4 % p25519 = rx3 % p25519 ∧
        eval51 nz3_0 nz3_1 nz3_2 nz3_3 nz3_4 % p25519 = rz3 % p25519 := by
  have hP0 : 0 < p25519 := by unfold p25519; decide
  -- 1. t0 = x3 - z3 (= D)
  obtain ⟨h1, s1, ht0A1, f1, d0, d1, d2, d3, d4, hdAt1, hdLB, hdEq⟩ :=
    field_fe_sub_spec h t0 x3 z3 u3_0 u3_1 u3_2 u3_3 u3_4 v3_0 v3_1 v3_2 v3_3 v3_4 ht0A hx3At hz3At hx3TB hz3TB
  have hdMod : eval51 d0 d1 d2 d3 d4 % p25519 = modSubP U3 V3 := modSubP_of_add_eq hdEq hU3 hV3
  -- 2. t1 = x2 - z2 (= B)
  have ht1A1 := feAlloc_of_frame ht1A (f1 _ hne56.symm)
  have hx2At1 := feAt_of_frame hx2At (f1 _ hne15)
  have hz2At1 := feAt_of_frame hz2At (f1 _ hne35)
  obtain ⟨h2, s2, ht1A2, f2, b0, b1, b2, b3, b4, hbAt2, hbLB, hbEq⟩ :=
    field_fe_sub_spec h1 t1 x2 z2 u2_0 u2_1 u2_2 u2_3 u2_4 v2_0 v2_1 v2_2 v2_3 v2_4 ht1A1 hx2At1 hz2At1 hx2TB hz2TB
  have hbMod : eval51 b0 b1 b2 b3 b4 % p25519 = modSubP U2 V2 := modSubP_of_add_eq hbEq hU2 hV2
  -- 3. x2 = x2 + z2 (= A)
  have hx2A2 := feAlloc_of_frame (feAlloc_of_frame hx2A (f1 _ hne15)) (f2 _ hne16)
  have hx2At2 := feAt_of_frame hx2At1 (f2 _ hne16)
  have hz2At2 := feAt_of_frame hz2At1 (f2 _ hne36)
  obtain ⟨h3, s3, hx2A3, f3, a0, a1, a2, a3, a4, haAt3, haLB, haEq⟩ :=
    field_fe_add_spec h2 x2 x2 z2 u2_0 u2_1 u2_2 u2_3 u2_4 v2_0 v2_1 v2_2 v2_3 v2_4 hx2A2 hx2At2 hz2At2 hx2TB hz2TB
  have haMod : eval51 a0 a1 a2 a3 a4 % p25519 = (U2 + V2) % p25519 := by rw [haEq, mod_add_congr hU2 hV2]
  -- 4. z2 = x3 + z3 (= C)
  have hfr_03 : ∀ id, id ≠ t0.alloc → id ≠ t1.alloc → id ≠ x2.alloc → h3 id = h id := fun id h5 h6 h1' => by
    rw [f3 id h1', f2 id h6, f1 id h5]
  have hz2A3 := feAlloc_of_frame hz2A (hfr_03 _ hne35 hne36 hne13.symm)
  have hx3At3 := feAt_of_frame hx3At (hfr_03 _ hne25 hne26 hne12.symm)
  have hz3At3 := feAt_of_frame hz3At (hfr_03 _ hne45 hne46 hne14.symm)
  obtain ⟨h4, s4, hz2A4, f4, c0, c1, c2, c3, c4, hcAt4, hcLB, hcEq⟩ :=
    field_fe_add_spec h3 z2 x3 z3 u3_0 u3_1 u3_2 u3_3 u3_4 v3_0 v3_1 v3_2 v3_3 v3_4 hz2A3 hx3At3 hz3At3 hx3TB hz3TB
  have hcMod : eval51 c0 c1 c2 c3 c4 % p25519 = (U3 + V3) % p25519 := by rw [hcEq, mod_add_congr hU3 hV3]
  -- 5. z3 = t0 * x2 (= D * A = DA)
  have hz3A4 := feAlloc_of_frame (feAlloc_of_frame hz3A (hfr_03 _ hne45 hne46 hne14.symm)) (f4 _ hne34.symm)
  have hdAt4 := feAt_of_frame (feAt_of_frame (feAt_of_frame hdAt1 (f2 _ hne56)) (f3 _ hne15.symm)) (f4 _ hne35.symm)
  have haAt4 := feAt_of_frame haAt3 (f4 _ hne13)
  obtain ⟨h5, s5, hz3A5, f5, da0, da1, da2, da3, da4, hdaAt5, hdaTB, hdaVal⟩ :=
    field_fe_carry_mul_spec h4 z3 t0 x2 d0 d1 d2 d3 d4 a0 a1 a2 a3 a4 hz3A4 hdAt4 haAt4 hdLB haLB
  have hdaMod : eval51 da0 da1 da2 da3 da4 % p25519 = (modSubP U3 V3 * ((U2 + V2) % p25519)) % p25519 := by
    have hdM : eval51 d0 d1 d2 d3 d4 % p25519 = modSubP U3 V3 % p25519 := by rw [hdMod, modSubP_mod]
    have haM : eval51 a0 a1 a2 a3 a4 % p25519 = ((U2 + V2) % p25519) % p25519 := by rw [haMod, Nat.mod_mod]
    rw [hdaVal, mod_mul_congr hdM haM]
  -- 6. z2 = z2 * t1 (= C * B = CB)
  have hz2A5 := feAlloc_of_frame hz2A4 (f5 _ hne34)
  have hcAt5 := feAt_of_frame hcAt4 (f5 _ hne34)
  have hbAt5 := feAt_of_frame (feAt_of_frame (feAt_of_frame hbAt2 (f3 _ hne16.symm)) (f4 _ hne36.symm)) (f5 _ hne46.symm)
  obtain ⟨h6, s6, hz2A6, f6, cb0, cb1, cb2, cb3, cb4, hcbAt6, hcbTB, hcbVal⟩ :=
    field_fe_carry_mul_spec h5 z2 z2 t1 c0 c1 c2 c3 c4 b0 b1 b2 b3 b4 hz2A5 hcAt5 hbAt5 hcLB hbLB
  have hcbMod : eval51 cb0 cb1 cb2 cb3 cb4 % p25519 = (((U3 + V3) % p25519) * modSubP U2 V2) % p25519 := by
    have hcM : eval51 c0 c1 c2 c3 c4 % p25519 = ((U3 + V3) % p25519) % p25519 := by rw [hcMod, Nat.mod_mod]
    have hbM : eval51 b0 b1 b2 b3 b4 % p25519 = modSubP U2 V2 % p25519 := by rw [hbMod, modSubP_mod]
    rw [hcbVal, mod_mul_congr hcM hbM]
  -- 7. t0 = t1^2 (= B^2 = BB)
  have ht0A6 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht0A1 (f2 _ hne56)) (f3 _ hne15.symm)) (f4 _ hne35.symm)) (f5 _ hne45.symm)) (f6 _ hne35.symm)
  have hbAt6 := feAt_of_frame hbAt5 (f6 _ hne36.symm)
  obtain ⟨h7, s7, ht0A7, f7, bb0, bb1, bb2, bb3, bb4, hbbAt7, hbbTB, hbbVal⟩ :=
    field_fe_carry_square_spec h6 t0 t1 b0 b1 b2 b3 b4 ht0A6 hbAt6 hbLB
  have hbbMod : eval51 bb0 bb1 bb2 bb3 bb4 % p25519 = (modSubP U2 V2 * modSubP U2 V2) % p25519 := by
    have hbMod' : eval51 b0 b1 b2 b3 b4 % p25519 = modSubP U2 V2 % p25519 := by rw [hbMod]; unfold modSubP; rw [Nat.mod_mod]
    rw [hbbVal, mod_mul_congr hbMod' hbMod']
  -- 8. t1 = x2^2 (= A^2 = AA)
  have ht1A7 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht1A2 (f3 _ hne16.symm)) (f4 _ hne36.symm)) (f5 _ hne46.symm)) (f6 _ hne36.symm)) (f7 _ hne56.symm)
  have haAt7 := feAt_of_frame (feAt_of_frame (feAt_of_frame haAt4 (f5 _ hne14)) (f6 _ hne13)) (f7 _ hne15)
  obtain ⟨h8, s8, ht1A8, f8, aa0, aa1, aa2, aa3, aa4, haaAt8, haaTB, haaVal⟩ :=
    field_fe_carry_square_spec h7 t1 x2 a0 a1 a2 a3 a4 ht1A7 haAt7 haLB
  have haaMod : eval51 aa0 aa1 aa2 aa3 aa4 % p25519 = (((U2 + V2) % p25519) * ((U2 + V2) % p25519)) % p25519 := by
    have haMod' : eval51 a0 a1 a2 a3 a4 % p25519 = ((U2 + V2) % p25519) % p25519 := by rw [haMod, Nat.mod_mod]
    rw [haaVal, mod_mul_congr haMod' haMod']
  -- 9. x3 = z3 + z2 (= DA + CB)
  have hfr_08 : ∀ id, id ≠ x2.alloc → id ≠ z2.alloc → id ≠ z3.alloc → id ≠ t0.alloc → id ≠ t1.alloc → h8 id = h id :=
    fun id h1' h3' h4' h5' h6' => by
      rw [f8 id h6', f7 id h5', f6 id h3', f5 id h4', f4 id h3', hfr_03 id h5' h6' h1']
  have hx3A8 := feAlloc_of_frame hx3A (hfr_08 _ hne12.symm hne23 hne24 hne25 hne26)
  have hdaAt8 := feAt_of_frame (feAt_of_frame (feAt_of_frame hdaAt5 (f6 _ hne34.symm)) (f7 _ hne45)) (f8 _ hne46)
  have hcbAt8 := feAt_of_frame (feAt_of_frame hcbAt6 (f7 _ hne35)) (f8 _ hne36)
  obtain ⟨h9, s9, hx3A9, f9, sp0, sp1, sp2, sp3, sp4, hspAt9, hspLB, hspEq⟩ :=
    field_fe_add_spec h8 x3 z3 z2 da0 da1 da2 da3 da4 cb0 cb1 cb2 cb3 cb4 hx3A8 hdaAt8 hcbAt8 hdaTB hcbTB
  -- 10. z2 = z3 - z2 (= DA - CB = diff)
  have hz2A9 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame hz2A6 (f7 _ hne35)) (f8 _ hne36)) (f9 _ hne23.symm)
  have hdaAt9 := feAt_of_frame hdaAt8 (f9 _ hne24.symm)
  have hcbAt9 := feAt_of_frame hcbAt8 (f9 _ hne23.symm)
  obtain ⟨h10, s10, hz2A10, f10, df0, df1, df2, df3, df4, hdfAt10, hdfLB, hdfEq⟩ :=
    field_fe_sub_spec h9 z2 z3 z2 da0 da1 da2 da3 da4 cb0 cb1 cb2 cb3 cb4 hz2A9 hdaAt9 hcbAt9 hdaTB hcbTB
  -- 11. x2 = t1 * t0 (= AA * BB = x2')
  have hx2A10 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame hx2A3 (f4 _ hne13)) (f5 _ hne14)) (f6 _ hne13)) (f7 _ hne15)) (f8 _ hne16)) (f9 _ hne12)) (f10 _ hne13)
  have haaAt10 := feAt_of_frame (feAt_of_frame haaAt8 (f9 _ hne26.symm)) (f10 _ hne36.symm)
  have hbbAt10 := feAt_of_frame (feAt_of_frame (feAt_of_frame hbbAt7 (f8 _ hne56)) (f9 _ hne25.symm)) (f10 _ hne35.symm)
  obtain ⟨h11, s11, hx2A11, f11, nx2_0, nx2_1, nx2_2, nx2_3, nx2_4, hnx2At11, hnx2TB, hnx2Val⟩ :=
    field_fe_carry_mul_spec h10 x2 t1 t0 aa0 aa1 aa2 aa3 aa4 bb0 bb1 bb2 bb3 bb4 hx2A10 haaAt10 hbbAt10 (tight_to_loose haaTB) (tight_to_loose hbbTB)
  -- 12. t1 = t1 - t0 (= AA - BB = E)
  have ht1A11 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht1A8 (f9 _ hne26.symm)) (f10 _ hne36.symm)) (f11 _ hne16.symm)
  have haaAt11 := feAt_of_frame haaAt10 (f11 _ hne16.symm)
  have hbbAt11 := feAt_of_frame hbbAt10 (f11 _ hne15.symm)
  obtain ⟨h12, s12, ht1A12, f12, e0, e1, e2, e3, e4, heAt12, heLB, heEq⟩ :=
    field_fe_sub_spec h11 t1 t1 t0 aa0 aa1 aa2 aa3 aa4 bb0 bb1 bb2 bb3 bb4 ht1A11 haaAt11 hbbAt11 haaTB hbbTB
  -- 13. z2 = z2^2 (= diff^2)
  have hz2A12 := feAlloc_of_frame (feAlloc_of_frame hz2A10 (f11 _ hne13.symm)) (f12 _ hne36)
  have hdfAt12 := feAt_of_frame (feAt_of_frame hdfAt10 (f11 _ hne13.symm)) (f12 _ hne36)
  obtain ⟨h13, s13, hz2A13, f13, ds0, ds1, ds2, ds3, ds4, hdsAt13, hdsTB, hdsVal⟩ :=
    field_fe_carry_square_spec h12 z2 z2 df0 df1 df2 df3 df4 hz2A12 hdfAt12 hdfLB
  -- 14. z3 = 121666 * t1 (= 121666 * E)
  have hz3A13 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame hz3A5 (f6 _ hne34.symm)) (f7 _ hne45)) (f8 _ hne46)) (f9 _ hne24.symm)) (f10 _ hne34.symm)) (f11 _ hne14.symm)) (f12 _ hne46)) (f13 _ hne34.symm)
  have heAt13 := feAt_of_frame heAt12 (f13 _ hne36.symm)
  obtain ⟨h14, s14, hz3A14, f14, ae0, ae1, ae2, ae3, ae4, haeAt14, haeTB, haeVal⟩ :=
    field_fe_carry_scmul_121666_spec h13 z3 t1 e0 e1 e2 e3 e4 hz3A13 heAt13 heLB
  -- 15. x3 = x3^2 (= (DA + CB)^2 = x3')
  have hfr_9_14 : ∀ id, id ≠ z2.alloc → id ≠ x2.alloc → id ≠ t1.alloc → id ≠ z3.alloc → h14 id = h9 id :=
    fun id h3' h1' h6' h4' => by
      rw [f14 id h4', f13 id h3', f12 id h6', f11 id h1', f10 id h3']
  have hx3A14 := feAlloc_of_frame hx3A9 (hfr_9_14 _ hne23 hne12.symm hne26 hne24)
  have hspAt14 := feAt_of_frame hspAt9 (hfr_9_14 _ hne23 hne12.symm hne26 hne24)
  obtain ⟨h15, s15, hx3A15, f15, nx3_0, nx3_1, nx3_2, nx3_3, nx3_4, hnx3At15, hnx3TB, hnx3Val⟩ :=
    field_fe_carry_square_spec h14 x3 x3 sp0 sp1 sp2 sp3 sp4 hx3A14 hspAt14 hspLB
  -- 16. t0 = t0 + z3 (= BB + 121666 * E)
  have ht0A15 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht0A7 (f8 _ hne56)) (f9 _ hne25.symm)) (hfr_9_14 _ hne35.symm hne15.symm hne56 hne45.symm)) (f15 _ hne25.symm)
  have hbbAt15 := feAt_of_frame (h' := h15) hbbAt11 (by rw [f15 _ hne25.symm, f14 _ hne45.symm, f13 _ hne35.symm, f12 _ hne56])
  have haeAt15 := feAt_of_frame haeAt14 (f15 _ hne24.symm)
  obtain ⟨h16, s16, ht0A16, f16, bt0, bt1, bt2, bt3, bt4, hbtAt16, hbtLB, hbtEq⟩ :=
    field_fe_add_spec h15 t0 t0 z3 bb0 bb1 bb2 bb3 bb4 ae0 ae1 ae2 ae3 ae4 ht0A15 hbbAt15 haeAt15 hbbTB haeTB
  -- 17. z3 = x1 * z2 (= X1 * diff^2 = z3')
  have hfr_0_16 : ∀ id, id ≠ x2.alloc → id ≠ x3.alloc → id ≠ z2.alloc → id ≠ z3.alloc → id ≠ t0.alloc → id ≠ t1.alloc → h16 id = h id :=
    fun id h1' h2' h3' h4' h5' h6' => by
      rw [f16 id h5', f15 id h2', hfr_9_14 id h3' h1' h6' h4', f9 id h2', hfr_08 id h1' h3' h4' h5' h6']
  have hz3A16 := feAlloc_of_frame (feAlloc_of_frame hz3A14 (f15 _ hne24.symm)) (f16 _ hne45)
  have hx1At16 := feAt_of_frame hx1At (hfr_0_16 _ hne01 hne02 hne03 hne04 hne05 hne06)
  have hdsAt16 := feAt_of_frame (feAt_of_frame (feAt_of_frame hdsAt13 (f14 _ hne34)) (f15 _ hne23.symm)) (f16 _ hne35)
  obtain ⟨h17, s17, hz3A17, f17, nz3_0, nz3_1, nz3_2, nz3_3, nz3_4, hnz3At17, hnz3TB, hnz3Val⟩ :=
    field_fe_carry_mul_spec h16 z3 x1 z2 x1_0 x1_1 x1_2 x1_3 x1_4 ds0 ds1 ds2 ds3 ds4 hz3A16 hx1At16 hdsAt16 (tight_to_loose hx1TB) (tight_to_loose hdsTB)
  -- 18. z2 = t1 * t0 (= E * (BB + 121666 * E) = z2')
  have hz2A17 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame hz2A13 (f14 _ hne34)) (f15 _ hne23.symm)) (f16 _ hne35)) (f17 _ hne34)
  have heAt17 := feAt_of_frame (feAt_of_frame (feAt_of_frame (feAt_of_frame heAt13 (f14 _ hne46.symm)) (f15 _ hne26.symm)) (f16 _ hne56.symm)) (f17 _ hne46.symm)
  have hbtAt17 := feAt_of_frame hbtAt16 (f17 _ hne45.symm)
  obtain ⟨h18, s18, hz2A18, f18, nz2_0, nz2_1, nz2_2, nz2_3, nz2_4, hnz2At18, hnz2TB, hnz2Val⟩ :=
    field_fe_carry_mul_spec h17 z2 t1 t0 e0 e1 e2 e3 e4 bt0 bt1 bt2 bt3 bt4 hz2A17 heAt17 hbtAt17 heLB hbtLB
  -- Assemble final frame & allocs
  have hfr_all : ∀ id, id ≠ x2.alloc → id ≠ x3.alloc → id ≠ z2.alloc → id ≠ z3.alloc → id ≠ t0.alloc → id ≠ t1.alloc → h18 id = h id :=
    fun id h1' h2' h3' h4' h5' h6' => by
      rw [f18 id h3', f17 id h4', hfr_0_16 id h1' h2' h3' h4' h5' h6']
  have hfr_11_18 : ∀ id, id ≠ t1.alloc → id ≠ z2.alloc → id ≠ z3.alloc → id ≠ x3.alloc → id ≠ t0.alloc → h18 id = h11 id :=
    fun id h6' h3' h4' h2' h5' => by
      rw [f18 id h3', f17 id h4', f16 id h5', f15 id h2', f14 id h4', f13 id h3', f12 id h6']
  have hfr_15_18 : ∀ id, id ≠ t0.alloc → id ≠ z3.alloc → id ≠ z2.alloc → h18 id = h15 id :=
    fun id h5' h4' h3' => by
      rw [f18 id h3', f17 id h4', f16 id h5']
  refine ⟨h18, ?_,
    feAlloc_of_frame hx1A (hfr_all _ hne01 hne02 hne03 hne04 hne05 hne06),
    feAlloc_of_frame hx2A11 (hfr_11_18 _ hne16 hne13 hne14 hne12 hne15),
    feAlloc_of_frame hx3A15 (hfr_15_18 _ hne25 hne24 hne23),
    hz2A18,
    feAlloc_of_frame hz3A17 (f18 _ hne34.symm),
    feAlloc_of_frame (feAlloc_of_frame ht0A16 (f17 _ hne45.symm)) (f18 _ hne35.symm),
    feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht1A12 (f13 _ hne36.symm)) (f14 _ hne46.symm)) (f15 _ hne26.symm)) (f16 _ hne56.symm)) (f17 _ hne46.symm)) (f18 _ hne36.symm),
    hfr_all,
    nx2_0, nx2_1, nx2_2, nx2_3, nx2_4, nz2_0, nz2_1, nz2_2, nz2_3, nz2_4,
    nx3_0, nx3_1, nx3_2, nx3_3, nx3_4, nz3_0, nz3_1, nz3_2, nz3_3, nz3_4,
    feAt_of_frame hnx2At11 (hfr_11_18 _ hne16 hne13 hne14 hne12 hne15), hnx2TB,
    hnz2At18, hnz2TB,
    feAt_of_frame hnx3At15 (hfr_15_18 _ hne25 hne24 hne23), hnx3TB,
    feAt_of_frame hnz3At17 (f18 _ hne34.symm), hnz3TB, ?_⟩
  · intro α k
    unfold field_fe_relax_cast field_fe_tighten_cast
    simp only [pure_bind_eq, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
      s14, s15, s16, s17, s18, bind_ok_eq]
  · dsimp only [montLadderStep]
    have hEmod : eval51 e0 e1 e2 e3 e4 % p25519 =
        modSubP (((U2 + V2) % p25519 * ((U2 + V2) % p25519)) % p25519)
                ((modSubP U2 V2 * modSubP U2 V2) % p25519) := by
      have haa' : eval51 aa0 aa1 aa2 aa3 aa4 % p25519 = (((U2 + V2) % p25519 * ((U2 + V2) % p25519)) % p25519) % p25519 := by
        rw [Nat.mod_mod]; exact haaMod
      have hbb' : eval51 bb0 bb1 bb2 bb3 bb4 % p25519 = ((modSubP U2 V2 * modSubP U2 V2) % p25519) % p25519 := by
        rw [Nat.mod_mod]; exact hbbMod
      exact modSubP_of_add_eq heEq haa' hbb'
    have hdiffMod : eval51 df0 df1 df2 df3 df4 % p25519 =
        modSubP ((modSubP U3 V3 * ((U2 + V2) % p25519)) % p25519)
                ((((U3 + V3) % p25519) * modSubP U2 V2) % p25519) := by
      have hda' : eval51 da0 da1 da2 da3 da4 % p25519 = ((modSubP U3 V3 * ((U2 + V2) % p25519)) % p25519) % p25519 := by
        rw [Nat.mod_mod]; exact hdaMod
      have hcb' : eval51 cb0 cb1 cb2 cb3 cb4 % p25519 = ((((U3 + V3) % p25519) * modSubP U2 V2) % p25519) % p25519 := by
        rw [Nat.mod_mod]; exact hcbMod
      exact modSubP_of_add_eq hdfEq hda' hcb'
    have hEmod' : eval51 e0 e1 e2 e3 e4 % p25519 =
        modSubP (((U2 + V2) % p25519 * ((U2 + V2) % p25519)) % p25519)
                ((modSubP U2 V2 * modSubP U2 V2) % p25519) % p25519 := by
      rw [hEmod, modSubP_mod]
    have hdiffMod' : eval51 df0 df1 df2 df3 df4 % p25519 =
        modSubP ((modSubP U3 V3 * ((U2 + V2) % p25519)) % p25519)
                ((((U3 + V3) % p25519) * modSubP U2 V2) % p25519) % p25519 := by
      rw [hdiffMod, modSubP_mod]
    have haaM : eval51 aa0 aa1 aa2 aa3 aa4 % p25519 = (((U2 + V2) % p25519 * ((U2 + V2) % p25519)) % p25519) % p25519 := by
      rw [haaMod, Nat.mod_mod]
    have hbbM : eval51 bb0 bb1 bb2 bb3 bb4 % p25519 = ((modSubP U2 V2 * modSubP U2 V2) % p25519) % p25519 := by
      rw [hbbMod, Nat.mod_mod]
    have hdaM : eval51 da0 da1 da2 da3 da4 % p25519 = ((modSubP U3 V3 * ((U2 + V2) % p25519)) % p25519) % p25519 := by
      rw [hdaMod, Nat.mod_mod]
    have hcbM : eval51 cb0 cb1 cb2 cb3 cb4 % p25519 = ((((U3 + V3) % p25519) * modSubP U2 V2) % p25519) % p25519 := by
      rw [hcbMod, Nat.mod_mod]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hnx2Val, Nat.mod_mod, mod_mul_congr haaM hbbM]
    · have hae' : eval51 ae0 ae1 ae2 ae3 ae4 % p25519 =
          ((121666 * modSubP (((U2 + V2) % p25519 * ((U2 + V2) % p25519)) % p25519) ((modSubP U2 V2 * modSubP U2 V2) % p25519)) % p25519) % p25519 := by
        rw [Nat.mod_mod, haeVal, mod_mul_congr rfl hEmod']
      have hbt' : eval51 bt0 bt1 bt2 bt3 bt4 % p25519 =
          (((modSubP U2 V2 * modSubP U2 V2) % p25519 + (121666 * modSubP (((U2 + V2) % p25519 * ((U2 + V2) % p25519)) % p25519) ((modSubP U2 V2 * modSubP U2 V2) % p25519)) % p25519) % p25519) % p25519 := by
        rw [Nat.mod_mod, hbtEq, mod_add_congr hbbM hae']
      rw [hnz2Val, Nat.mod_mod, mod_mul_congr hEmod' hbt']
    · have hsp' : eval51 sp0 sp1 sp2 sp3 sp4 % p25519 =
          ((modSubP U3 V3 * ((U2 + V2) % p25519)) % p25519 + (((U3 + V3) % p25519) * modSubP U2 V2) % p25519) % p25519 := by
        rw [hspEq, mod_add_congr hdaM hcbM]
      rw [hnx3Val, Nat.mod_mod, mod_mul_congr hsp' hsp']
    · have hds' : eval51 ds0 ds1 ds2 ds3 ds4 % p25519 =
          ((modSubP ((modSubP U3 V3 * ((U2 + V2) % p25519)) % p25519) ((((U3 + V3) % p25519) * modSubP U2 V2) % p25519) *
            modSubP ((modSubP U3 V3 * ((U2 + V2) % p25519)) % p25519) ((((U3 + V3) % p25519) * modSubP U2 V2) % p25519)) % p25519) % p25519 := by
        rw [Nat.mod_mod, hdsVal, mod_mul_congr hdiffMod' hdiffMod']
      rw [hnz3Val, Nat.mod_mod, mod_mul_congr hX1 hds']

private theorem i64_xor_01_cases (s b : I64) (hs : s = (0 : I64) ∨ s = (1 : I64)) (hb : b = (0 : I64) ∨ b = (1 : I64)) :
    (s ^^^ b = (0 : I64) ∨ s ^^^ b = (1 : I64)) ∧
    (((s ^^^ b) == (0 : I64)) = true ↔ s = b) := by
  rcases hs with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem u8ToI64_bit_cases (r : U8) (hr : r.toNat ≤ 1) :
    (u8ToI64 r = (0 : I64) ∧ r.toNat = 0) ∨ (u8ToI64 r = (1 : I64) ∧ r.toNat = 1) := by
  have hc : r.toNat = 0 ∨ r.toNat = 1 := by omega
  rcases hc with h0 | h1
  · left
    have hr0 : r = (0 : U8) := UInt8.toNat_inj.mp h0
    rw [hr0]; exact ⟨rfl, rfl⟩
  · right
    have hr1 : r = (1 : U8) := UInt8.toNat_inj.mp h1
    rw [hr1]; exact ⟨rfl, rfl⟩

private def LadderMem (h : SepHeap) (stackBase : AllocId) (X1 X2 Z2 X3 Z3 : Nat) (swap : I64) : Prop :=
  let x1 : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  let x2 : Ptr := { alloc := stackBase + 1, offset := (0 : I64) }
  let x3 : Ptr := { alloc := stackBase + 2, offset := (0 : I64) }
  let z2 : Ptr := { alloc := stackBase + 3, offset := (0 : I64) }
  let z3 : Ptr := { alloc := stackBase + 4, offset := (0 : I64) }
  let t0 : Ptr := { alloc := stackBase + 5, offset := (0 : I64) }
  let t1 : Ptr := { alloc := stackBase + 6, offset := (0 : I64) }
  (swap = (0 : I64) ∨ swap = (1 : I64)) ∧
  feAlloc h x1 ∧ feAlloc h x2 ∧ feAlloc h x3 ∧ feAlloc h z2 ∧ feAlloc h z3 ∧ feAlloc h t0 ∧ feAlloc h t1 ∧
  (∃ x1_0 x1_1 x1_2 x1_3 x1_4 : U64, feAt h x1 x1_0 x1_1 x1_2 x1_3 x1_4 ∧ TightBound x1_0 x1_1 x1_2 x1_3 x1_4 ∧
    eval51 x1_0 x1_1 x1_2 x1_3 x1_4 % p25519 = X1 % p25519) ∧
  ∃ x2_0 x2_1 x2_2 x2_3 x2_4 z2_0 z2_1 z2_2 z2_3 z2_4
    x3_0 x3_1 x3_2 x3_3 x3_4 z3_0 z3_1 z3_2 z3_3 z3_4 : U64,
    feAt h x2 x2_0 x2_1 x2_2 x2_3 x2_4 ∧ TightBound x2_0 x2_1 x2_2 x2_3 x2_4 ∧
    feAt h z2 z2_0 z2_1 z2_2 z2_3 z2_4 ∧ TightBound z2_0 z2_1 z2_2 z2_3 z2_4 ∧
    feAt h x3 x3_0 x3_1 x3_2 x3_3 x3_4 ∧ TightBound x3_0 x3_1 x3_2 x3_3 x3_4 ∧
    feAt h z3 z3_0 z3_1 z3_2 z3_3 z3_4 ∧ TightBound z3_0 z3_1 z3_2 z3_3 z3_4 ∧
    (if swap == (0 : I64) then
      eval51 x2_0 x2_1 x2_2 x2_3 x2_4 % p25519 = X2 % p25519 ∧
      eval51 z2_0 z2_1 z2_2 z2_3 z2_4 % p25519 = Z2 % p25519 ∧
      eval51 x3_0 x3_1 x3_2 x3_3 x3_4 % p25519 = X3 % p25519 ∧
      eval51 z3_0 z3_1 z3_2 z3_3 z3_4 % p25519 = Z3 % p25519
    else
      eval51 x2_0 x2_1 x2_2 x2_3 x2_4 % p25519 = X3 % p25519 ∧
      eval51 z2_0 z2_1 z2_2 z2_3 z2_4 % p25519 = Z3 % p25519 ∧
      eval51 x3_0 x3_1 x3_2 x3_3 x3_4 % p25519 = X2 % p25519 ∧
      eval51 z3_0 z3_1 z3_2 z3_3 z3_4 % p25519 = Z2 % p25519)

private theorem int64_ofInt_nat_toInt (k : Nat) (hk : k < 256) :
    (Int64.ofInt (k : Int)).toInt = (k : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 18446744073709551616 := rfl
  exact Int.bmod_eq_of_le (by rw [hsz]; omega) (by rw [hsz]; omega)

private theorem int64_ofInt_nat_bounds (k : Nat) (hk : k < 256) :
    0 ≤ (Int64.ofInt (k : Int)).toInt ∧
    (Int64.ofInt (k : Int)).toInt < 256 ∧
    (Int64.ofInt (k : Int)).toInt.toNat = k := by
  rw [int64_ofInt_nat_toInt k hk]; omega

private theorem int64_ofInt_sub_one (k : Nat) (hk1 : 1 ≤ k) (hk : k < 256) :
    Int64.ofInt (k : Int) - (1 : I64) = Int64.ofInt ((k - 1 : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  have hsz : (Int64.size : Int) = 18446744073709551616 := rfl
  rw [Int64.toInt_sub, int64_ofInt_nat_toInt k hk, int64_ofInt_nat_toInt (k - 1) (by omega),
    show ((1 : I64).toInt) = 1 from rfl]
  rw [Int.bmod_eq_of_le (by rw [hsz]; omega) (by rw [hsz]; omega)]
  omega

private theorem x25519_ladder_loop_spec (stackBase : AllocId) (scalar : Ptr) (sbs : Fin 32 → U8) (X1 : Nat)
    (hne_sc : ∀ j < 7, scalar.alloc ≠ stackBase + j) :
    ∀ (rem : Nat) (cur : Int) (h : SepHeap) (pos swap : I64) (X2 Z2 X3 Z3 : Nat),
      rem ≤ 255 →
      (∀ k, rem = k + 1 → pos = Int64.ofInt (k : Int)) →
      bytes32At h scalar sbs →
      LadderMem h stackBase X1 X2 Z2 X3 Z3 swap →
      ∃ h' pos' swap',
        @rangeLoopDownNat (SepHeap × I64 × I64) SepHeap cur rem (h, pos, swap)
          (fun (_pos : I64) (__bst_657 : (SepHeap × I64 × I64)) => do
            let (__bst_657_h, __bst_657_pos, __bst_657_swap) := __bst_657
            let mut h : SepHeap := __bst_657_h
            let mut pos : I64 := __bst_657_pos
            let mut swap : I64 := __bst_657_swap
            let __init_658 : I64 := (u8ToI64 ((← _scalar_bit h (scalar) (pos))))
            let mut b : I64 := __init_658
            let __asgn_659 : I64 := b
            let __upd_660 : I64 := (swap ^^^ __asgn_659)
            swap := __upd_660
            let __hupd_661 : SepHeap := (← field_fe_cond_swap h ({ alloc := stackBase + 1, offset := (0 : I64) }) ({ alloc := stackBase + 2, offset := (0 : I64) }) (swap))
            h := __hupd_661
            let __hupd_662 : SepHeap := (← field_fe_cond_swap h ({ alloc := stackBase + 3, offset := (0 : I64) }) ({ alloc := stackBase + 4, offset := (0 : I64) }) (swap))
            h := __hupd_662
            let __asgn_663 : I64 := b
            swap := __asgn_663
            let __hupd_664 : SepHeap := (← field_fe_sub h ({ alloc := stackBase + 5, offset := (0 : I64) }) ({ alloc := stackBase + 2, offset := (0 : I64) }) ({ alloc := stackBase + 4, offset := (0 : I64) }))
            h := __hupd_664
            let __hupd_665 : SepHeap := (← field_fe_sub h ({ alloc := stackBase + 6, offset := (0 : I64) }) ({ alloc := stackBase + 1, offset := (0 : I64) }) ({ alloc := stackBase + 3, offset := (0 : I64) }))
            h := __hupd_665
            let __hupd_666 : SepHeap := (← field_fe_add h ((← field_fe_relax_cast h ({ alloc := stackBase + 1, offset := (0 : I64) }))) ({ alloc := stackBase + 1, offset := (0 : I64) }) ({ alloc := stackBase + 3, offset := (0 : I64) }))
            h := __hupd_666
            let __hupd_667 : SepHeap := (← field_fe_add h ((← field_fe_relax_cast h ({ alloc := stackBase + 3, offset := (0 : I64) }))) ({ alloc := stackBase + 2, offset := (0 : I64) }) ({ alloc := stackBase + 4, offset := (0 : I64) }))
            h := __hupd_667
            let __hupd_668 : SepHeap := (← field_fe_carry_mul h ({ alloc := stackBase + 4, offset := (0 : I64) }) ({ alloc := stackBase + 5, offset := (0 : I64) }) ((← field_fe_relax_cast h ({ alloc := stackBase + 1, offset := (0 : I64) }))))
            h := __hupd_668
            let __hupd_669 : SepHeap := (← field_fe_carry_mul h ({ alloc := stackBase + 3, offset := (0 : I64) }) ((← field_fe_relax_cast h ({ alloc := stackBase + 3, offset := (0 : I64) }))) ({ alloc := stackBase + 6, offset := (0 : I64) }))
            h := __hupd_669
            let __hupd_670 : SepHeap := (← field_fe_carry_square h ((← field_fe_tighten_cast h ({ alloc := stackBase + 5, offset := (0 : I64) }))) ({ alloc := stackBase + 6, offset := (0 : I64) }))
            h := __hupd_670
            let __hupd_671 : SepHeap := (← field_fe_carry_square h ((← field_fe_tighten_cast h ({ alloc := stackBase + 6, offset := (0 : I64) }))) ((← field_fe_relax_cast h ({ alloc := stackBase + 1, offset := (0 : I64) }))))
            h := __hupd_671
            let __hupd_672 : SepHeap := (← field_fe_add h ((← field_fe_relax_cast h ({ alloc := stackBase + 2, offset := (0 : I64) }))) ({ alloc := stackBase + 4, offset := (0 : I64) }) ({ alloc := stackBase + 3, offset := (0 : I64) }))
            h := __hupd_672
            let __hupd_673 : SepHeap := (← field_fe_sub h ((← field_fe_relax_cast h ({ alloc := stackBase + 3, offset := (0 : I64) }))) ({ alloc := stackBase + 4, offset := (0 : I64) }) ({ alloc := stackBase + 3, offset := (0 : I64) }))
            h := __hupd_673
            let __hupd_674 : SepHeap := (← field_fe_carry_mul h ({ alloc := stackBase + 1, offset := (0 : I64) }) ({ alloc := stackBase + 6, offset := (0 : I64) }) ({ alloc := stackBase + 5, offset := (0 : I64) }))
            h := __hupd_674
            let __hupd_675 : SepHeap := (← field_fe_sub h ({ alloc := stackBase + 6, offset := (0 : I64) }) ((← field_fe_tighten_cast h ({ alloc := stackBase + 6, offset := (0 : I64) }))) ((← field_fe_tighten_cast h ({ alloc := stackBase + 5, offset := (0 : I64) }))))
            h := __hupd_675
            let __hupd_676 : SepHeap := (← field_fe_carry_square h ({ alloc := stackBase + 3, offset := (0 : I64) }) ((← field_fe_relax_cast h ({ alloc := stackBase + 3, offset := (0 : I64) }))))
            h := __hupd_676
            let __hupd_677 : SepHeap := (← field_fe_carry_scmul_121666 h ({ alloc := stackBase + 4, offset := (0 : I64) }) ({ alloc := stackBase + 6, offset := (0 : I64) }))
            h := __hupd_677
            let __hupd_678 : SepHeap := (← field_fe_carry_square h ({ alloc := stackBase + 2, offset := (0 : I64) }) ((← field_fe_relax_cast h ({ alloc := stackBase + 2, offset := (0 : I64) }))))
            h := __hupd_678
            let __hupd_679 : SepHeap := (← field_fe_add h ({ alloc := stackBase + 5, offset := (0 : I64) }) ((← field_fe_tighten_cast h ({ alloc := stackBase + 5, offset := (0 : I64) }))) ({ alloc := stackBase + 4, offset := (0 : I64) }))
            h := __hupd_679
            let __hupd_680 : SepHeap := (← field_fe_carry_mul h ({ alloc := stackBase + 4, offset := (0 : I64) }) ((← field_fe_relax_cast h ({ alloc := stackBase + 0, offset := (0 : I64) }))) ((← field_fe_relax_cast h ({ alloc := stackBase + 3, offset := (0 : I64) }))))
            h := __hupd_680
            let __hupd_681 : SepHeap := (← field_fe_carry_mul h ({ alloc := stackBase + 3, offset := (0 : I64) }) ({ alloc := stackBase + 6, offset := (0 : I64) }) ({ alloc := stackBase + 5, offset := (0 : I64) }))
            h := __hupd_681
            let __asgn_682 : I64 := (pos - (1 : I64))
            pos := __asgn_682
            return LoopStep.cont (h, pos, swap)) = .ok (.done (h', pos', swap')) ∧
        (∀ id, (∀ j < 7, id ≠ stackBase + j) → h' id = h id) ∧
        let (fX2, fZ2, fX3, fZ3) := montLadderLoop X1 sbs rem (X2, Z2, X3, Z3)
        LadderMem h' stackBase X1 fX2 fZ2 fX3 fZ3 swap' := by
  have hslot_ne : ∀ i j : Nat, i ≠ j → stackBase + i ≠ stackBase + j := fun _ _ hij heq => hij (Nat.add_left_cancel heq)
  intro rem
  induction rem with
  | zero =>
    intro cur h pos swap X2 Z2 X3 Z3 _ _ _ hlm
    exact ⟨h, pos, swap, rfl, fun _ _ => rfl, hlm⟩
  | succ k ih =>
    intro cur h pos swap X2 Z2 X3 Z3 hrem hpos hsc hlm
    have hpos_eq : pos = Int64.ofInt (k : Int) := hpos k rfl
    have hk256 : k < 256 := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_trans hrem (by decide))
    obtain ⟨hpos0, hpos1, hpos_nat⟩ := int64_ofInt_nat_bounds k hk256
    rw [← hpos_eq] at hpos0 hpos1 hpos_nat
    obtain ⟨rb, hsb, hrb_eq, hrb_le1⟩ := scalar_bit_spec h scalar sbs pos hsc hpos0 hpos1
    rw [hpos_nat] at hrb_eq
    let b : I64 := u8ToI64 rb
    have hb_cases : (b = (0 : I64) ∧ scalarBitSpec sbs k = 0) ∨ (b = (1 : I64) ∧ scalarBitSpec sbs k = 1) := by
      rcases u8ToI64_bit_cases rb hrb_le1 with ⟨hb0, hr0⟩ | ⟨hb1, hr1⟩
      · left; exact ⟨hb0, hrb_eq.symm.trans hr0⟩
      · right; exact ⟨hb1, hrb_eq.symm.trans hr1⟩
    have hb01 : b = (0 : I64) ∨ b = (1 : I64) := by rcases hb_cases with ⟨h0, _⟩ | ⟨h1, _⟩; exact Or.inl h0; exact Or.inr h1
    rcases hlm with ⟨hsw01, hx1A, hx2A, hx3A, hz2A, hz3A, ht0A, ht1A,
      ⟨x1_0, x1_1, x1_2, x1_3, x1_4, hx1At, hx1TB, hX1⟩,
      x2_0, x2_1, x2_2, x2_3, x2_4, z2_0, z2_1, z2_2, z2_3, z2_4,
      x3_0, x3_1, x3_2, x3_3, x3_4, z3_0, z3_1, z3_2, z3_3, z3_4,
      hx2At, hx2TB, hz2At, hz2TB, hx3At, hx3TB, hz3At, hz3TB, hvals⟩
    obtain ⟨hdelta01, hdelta_iff⟩ := i64_xor_01_cases swap b hsw01 hb01
    let x1P : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
    let x2P : Ptr := { alloc := stackBase + 1, offset := (0 : I64) }
    let x3P : Ptr := { alloc := stackBase + 2, offset := (0 : I64) }
    let z2P : Ptr := { alloc := stackBase + 3, offset := (0 : I64) }
    let z3P : Ptr := { alloc := stackBase + 4, offset := (0 : I64) }
    let t0P : Ptr := { alloc := stackBase + 5, offset := (0 : I64) }
    let t1P : Ptr := { alloc := stackBase + 6, offset := (0 : I64) }
    -- Conditional swaps on (x2, x3) and (z2, z3)
    obtain ⟨h1, hswX, hx2A1, hx3A1, fswX, hx2At1, hx3At1⟩ :=
      field_fe_cond_swap_spec h x2P x3P (swap ^^^ b)
        x2_0 x2_1 x2_2 x2_3 x2_4 x3_0 x3_1 x3_2 x3_3 x3_4
        (hslot_ne 1 2 (by decide)) hx2A hx3A hx2At hx3At hdelta01
    have hz2A1 := feAlloc_of_frame hz2A (fswX _ (hslot_ne 3 1 (by decide)) (hslot_ne 3 2 (by decide)))
    have hz3A1 := feAlloc_of_frame hz3A (fswX _ (hslot_ne 4 1 (by decide)) (hslot_ne 4 2 (by decide)))
    have hz2At1 := feAt_of_frame hz2At (fswX _ (hslot_ne 3 1 (by decide)) (hslot_ne 3 2 (by decide)))
    have hz3At1 := feAt_of_frame hz3At (fswX _ (hslot_ne 4 1 (by decide)) (hslot_ne 4 2 (by decide)))
    obtain ⟨h2, hswZ, hz2A2, hz3A2, fswZ, hz2At2, hz3At2⟩ :=
      field_fe_cond_swap_spec h1 z2P z3P (swap ^^^ b)
        z2_0 z2_1 z2_2 z2_3 z2_4 z3_0 z3_1 z3_2 z3_3 z3_4
        (hslot_ne 3 4 (by decide)) hz2A1 hz3A1 hz2At1 hz3At1 hdelta01
    have hfr_02 : ∀ id, id ≠ stackBase + 1 → id ≠ stackBase + 2 → id ≠ stackBase + 3 → id ≠ stackBase + 4 → h2 id = h id :=
      fun id h1' h2' h3' h4' => by rw [fswZ id h3' h4', fswX id h1' h2']
    have hx1A2 := feAlloc_of_frame hx1A (hfr_02 _ (hslot_ne 0 1 (by decide)) (hslot_ne 0 2 (by decide)) (hslot_ne 0 3 (by decide)) (hslot_ne 0 4 (by decide)))
    have hx1At2 := feAt_of_frame hx1At (hfr_02 _ (hslot_ne 0 1 (by decide)) (hslot_ne 0 2 (by decide)) (hslot_ne 0 3 (by decide)) (hslot_ne 0 4 (by decide)))
    have hx2A2 := feAlloc_of_frame hx2A1 (fswZ _ (hslot_ne 1 3 (by decide)) (hslot_ne 1 4 (by decide)))
    have hx3A2 := feAlloc_of_frame hx3A1 (fswZ _ (hslot_ne 2 3 (by decide)) (hslot_ne 2 4 (by decide)))
    have hx2At2 := feAt_of_frame hx2At1 (fswZ _ (hslot_ne 1 3 (by decide)) (hslot_ne 1 4 (by decide)))
    have hx3At2 := feAt_of_frame hx3At1 (fswZ _ (hslot_ne 2 3 (by decide)) (hslot_ne 2 4 (by decide)))
    have ht0A2 := feAlloc_of_frame ht0A (hfr_02 _ (hslot_ne 5 1 (by decide)) (hslot_ne 5 2 (by decide)) (hslot_ne 5 3 (by decide)) (hslot_ne 5 4 (by decide)))
    have ht1A2 := feAlloc_of_frame ht1A (hfr_02 _ (hslot_ne 6 1 (by decide)) (hslot_ne 6 2 (by decide)) (hslot_ne 6 3 (by decide)) (hslot_ne 6 4 (by decide)))
    -- Establish post-swap TightBounds and values matching U2/V2/U3/V3 = if b=0 then (X2,Z2,X3,Z3) else (X3,Z3,X2,Z2)
    let U2 := if scalarBitSpec sbs k = 0 then X2 else X3
    let V2 := if scalarBitSpec sbs k = 0 then Z2 else Z3
    let U3 := if scalarBitSpec sbs k = 0 then X3 else X2
    let V3 := if scalarBitSpec sbs k = 0 then Z3 else Z2
    have hsw_bounds_vals :
        TightBound (if (swap ^^^ b) == (0 : I64) then x2_0 else x3_0) (if (swap ^^^ b) == (0 : I64) then x2_1 else x3_1)
          (if (swap ^^^ b) == (0 : I64) then x2_2 else x3_2) (if (swap ^^^ b) == (0 : I64) then x2_3 else x3_3)
          (if (swap ^^^ b) == (0 : I64) then x2_4 else x3_4) ∧
        TightBound (if (swap ^^^ b) == (0 : I64) then z2_0 else z3_0) (if (swap ^^^ b) == (0 : I64) then z2_1 else z3_1)
          (if (swap ^^^ b) == (0 : I64) then z2_2 else z3_2) (if (swap ^^^ b) == (0 : I64) then z2_3 else z3_3)
          (if (swap ^^^ b) == (0 : I64) then z2_4 else z3_4) ∧
        TightBound (if (swap ^^^ b) == (0 : I64) then x3_0 else x2_0) (if (swap ^^^ b) == (0 : I64) then x3_1 else x2_1)
          (if (swap ^^^ b) == (0 : I64) then x3_2 else x2_2) (if (swap ^^^ b) == (0 : I64) then x3_3 else x2_3)
          (if (swap ^^^ b) == (0 : I64) then x3_4 else x2_4) ∧
        TightBound (if (swap ^^^ b) == (0 : I64) then z3_0 else z2_0) (if (swap ^^^ b) == (0 : I64) then z3_1 else z2_1)
          (if (swap ^^^ b) == (0 : I64) then z3_2 else z2_2) (if (swap ^^^ b) == (0 : I64) then z3_3 else z2_3)
          (if (swap ^^^ b) == (0 : I64) then z3_4 else z2_4) ∧
        eval51 (if (swap ^^^ b) == (0 : I64) then x2_0 else x3_0) (if (swap ^^^ b) == (0 : I64) then x2_1 else x3_1)
          (if (swap ^^^ b) == (0 : I64) then x2_2 else x3_2) (if (swap ^^^ b) == (0 : I64) then x2_3 else x3_3)
          (if (swap ^^^ b) == (0 : I64) then x2_4 else x3_4) % p25519 = U2 % p25519 ∧
        eval51 (if (swap ^^^ b) == (0 : I64) then z2_0 else z3_0) (if (swap ^^^ b) == (0 : I64) then z2_1 else z3_1)
          (if (swap ^^^ b) == (0 : I64) then z2_2 else z3_2) (if (swap ^^^ b) == (0 : I64) then z2_3 else z3_3)
          (if (swap ^^^ b) == (0 : I64) then z2_4 else z3_4) % p25519 = V2 % p25519 ∧
        eval51 (if (swap ^^^ b) == (0 : I64) then x3_0 else x2_0) (if (swap ^^^ b) == (0 : I64) then x3_1 else x2_1)
          (if (swap ^^^ b) == (0 : I64) then x3_2 else x2_2) (if (swap ^^^ b) == (0 : I64) then x3_3 else x2_3)
          (if (swap ^^^ b) == (0 : I64) then x3_4 else x2_4) % p25519 = U3 % p25519 ∧
        eval51 (if (swap ^^^ b) == (0 : I64) then z3_0 else z2_0) (if (swap ^^^ b) == (0 : I64) then z3_1 else z2_1)
          (if (swap ^^^ b) == (0 : I64) then z3_2 else z2_2) (if (swap ^^^ b) == (0 : I64) then z3_3 else z2_3)
          (if (swap ^^^ b) == (0 : I64) then z3_4 else z2_4) % p25519 = V3 % p25519 := by
      dsimp only [U2, V2, U3, V3]
      rcases hsw01 with rfl | rfl <;> rcases hb_cases with ⟨hb0, hbit0⟩ | ⟨hb1, hbit1⟩
      · rw [hb0, hbit0]; simp only [show ((0 : I64) ^^^ (0 : I64)) = (0 : I64) from rfl, beq_self_eq_true, ↓reduceIte] at hvals ⊢
        exact ⟨hx2TB, hz2TB, hx3TB, hz3TB, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2⟩
      · rw [hb1, hbit1]; simp only [show ((0 : I64) ^^^ (1 : I64)) = (1 : I64) from rfl, beq_self_eq_true, show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, show ¬ (1 = 0) by decide, ↓reduceIte] at hvals ⊢
        exact ⟨hx3TB, hz3TB, hx2TB, hz2TB, hvals.2.2.1, hvals.2.2.2, hvals.1, hvals.2.1⟩
      · rw [hb0, hbit0]; simp only [show ((1 : I64) ^^^ (0 : I64)) = (1 : I64) from rfl, show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte] at hvals ⊢
        exact ⟨hx3TB, hz3TB, hx2TB, hz2TB, hvals.2.2.1, hvals.2.2.2, hvals.1, hvals.2.1⟩
      · rw [hb1, hbit1]; simp only [show ((1 : I64) ^^^ (1 : I64)) = (0 : I64) from rfl, beq_self_eq_true, show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, show ¬ (1 = 0) by decide, ↓reduceIte] at hvals ⊢
        exact ⟨hx2TB, hz2TB, hx3TB, hz3TB, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2⟩
    rcases hsw_bounds_vals with ⟨hu2TB, hv2TB, hu3TB, hv3TB, hu2V, hv2V, hu3V, hv3V⟩
    -- Run 18-op ladder arithmetic
    obtain ⟨h3, harith, hx1A3, hx2A3, hx3A3, hz2A3, hz3A3, ht0A3, ht1A3, farith,
      nx2_0, nx2_1, nx2_2, nx2_3, nx2_4, nz2_0, nz2_1, nz2_2, nz2_3, nz2_4,
      nx3_0, nx3_1, nx3_2, nx3_3, nx3_4, nz3_0, nz3_1, nz3_2, nz3_3, nz3_4,
      hnx2At, hnx2TB, hnz2At, hnz2TB, hnx3At, hnx3TB, hnz3At, hnz3TB, hstep_vals⟩ :=
      x25519_ladder_arith_spec h2 x1P x2P x3P z2P z3P t0P t1P
        x1_0 x1_1 x1_2 x1_3 x1_4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        X1 U2 V2 U3 V3
        hx1A2 hx2A2 hx3A2 hz2A2 hz3A2 ht0A2 ht1A2
        hx1At2 hx1TB hx2At2 hu2TB hz2At2 hv2TB hx3At2 hu3TB hz3At2 hv3TB
        hX1 hu2V hv2V hu3V hv3V
        (hslot_ne 0 1 (by decide)) (hslot_ne 0 2 (by decide)) (hslot_ne 0 3 (by decide))
        (hslot_ne 0 4 (by decide)) (hslot_ne 0 5 (by decide)) (hslot_ne 0 6 (by decide))
        (hslot_ne 1 2 (by decide)) (hslot_ne 1 3 (by decide)) (hslot_ne 1 4 (by decide))
        (hslot_ne 1 5 (by decide)) (hslot_ne 1 6 (by decide))
        (hslot_ne 2 3 (by decide)) (hslot_ne 2 4 (by decide)) (hslot_ne 2 5 (by decide)) (hslot_ne 2 6 (by decide))
        (hslot_ne 3 4 (by decide)) (hslot_ne 3 5 (by decide)) (hslot_ne 3 6 (by decide))
        (hslot_ne 4 5 (by decide)) (hslot_ne 4 6 (by decide))
        (hslot_ne 5 6 (by decide))
    have hfr_step : ∀ id, (∀ j < 7, id ≠ stackBase + j) → h3 id = h id := fun id hall => by
      rw [farith id (hall 1 (by decide)) (hall 2 (by decide)) (hall 3 (by decide)) (hall 4 (by decide)) (hall 5 (by decide)) (hall 6 (by decide)),
        hfr_02 id (hall 1 (by decide)) (hall 2 (by decide)) (hall 3 (by decide)) (hall 4 (by decide))]
    have hx1At3 := feAt_of_frame hx1At2 (farith _ (hslot_ne 0 1 (by decide)) (hslot_ne 0 2 (by decide)) (hslot_ne 0 3 (by decide)) (hslot_ne 0 4 (by decide)) (hslot_ne 0 5 (by decide)) (hslot_ne 0 6 (by decide)))
    have hsc3 := bytes32At_of_frame hsc (hfr_step _ hne_sc)
    -- Next mathematical state (nx2, nz2, nx3, nz3) matches LadderMem at swap = b
    let stNext :=
      if scalarBitSpec sbs k = 0 then
        montLadderStep X1 X2 Z2 X3 Z3
      else
        let (rx3, rz3, rx2, rz2) := montLadderStep X1 X3 Z3 X2 Z2
        (rx2, rz2, rx3, rz3)
    have hlm3 : LadderMem h3 stackBase X1 stNext.1 stNext.2.1 stNext.2.2.1 stNext.2.2.2 b := by
      refine ⟨hb01, hx1A3, hx2A3, hx3A3, hz2A3, hz3A3, ht0A3, ht1A3,
        ⟨x1_0, x1_1, x1_2, x1_3, x1_4, hx1At3, hx1TB, hX1⟩,
        nx2_0, nx2_1, nx2_2, nx2_3, nx2_4, nz2_0, nz2_1, nz2_2, nz2_3, nz2_4,
        nx3_0, nx3_1, nx3_2, nx3_3, nx3_4, nz3_0, nz3_1, nz3_2, nz3_3, nz3_4,
        hnx2At, hnx2TB, hnz2At, hnz2TB, hnx3At, hnx3TB, hnz3At, hnz3TB, ?_⟩
      dsimp only [stNext, U2, V2, U3, V3] at hstep_vals ⊢
      rcases hb_cases with ⟨hb0, hbit0⟩ | ⟨hb1, hbit1⟩
      · rw [hbit0] at hstep_vals ⊢
        rw [hb0]
        simp only [beq_self_eq_true, ↓reduceIte] at hstep_vals ⊢
        exact hstep_vals
      · rw [hbit1] at hstep_vals ⊢
        rw [hb1]
        simp only [show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, show ¬ (1 = 0) by decide, ↓reduceIte] at hstep_vals ⊢
        exact hstep_vals
    -- Apply induction hypothesis for remaining `k` iterations
    have hpos_next : ∀ m, k = m + 1 → pos - (1 : I64) = Int64.ofInt (m : Int) := by
      intro m hm
      rw [hpos_eq, hm]
      exact int64_ofInt_sub_one (m + 1) (Nat.succ_pos m) (by rw [← hm]; exact hk256)
    obtain ⟨h', pos', swap', hloop_rest, frest, hlm_end⟩ :=
      ih (cur - 1) h3 (pos - (1 : I64)) b stNext.1 stNext.2.1 stNext.2.2.1 stNext.2.2.2
        (Nat.le_of_succ_le hrem) hpos_next hsc3 hlm3
    refine ⟨h', pos', swap', ?_, fun id hall => (frest id hall).trans (hfr_step id hall), ?_⟩
    · unfold rangeLoopDownNat
      dsimp only [b] at hswX hswZ hloop_rest
      dsimp only [x1P, x2P, x3P, z2P, z3P, t0P, t1P] at hswX hswZ harith
      simp only [hsb, bind_ok_eq, hswX, hswZ]
      rw [harith]
      exact hloop_rest
    · simpa only [montLadderLoop, stNext] using hlm_end

theorem x25519_scalarmult_spec (h : SepHeap) (stackBase : AllocId)
    (out scalar point : Ptr) (sbs pbs : Fin 32 → U8)
    (hsf : stackFresh h stackBase 16)
    (hout : bytes32Alloc h out)
    (hscalar : bytes32At h scalar sbs)
    (hpoint_alloc : bytes32Alloc h point) (hpoint : bytes32At h point pbs) :
    ∃ h', _scalarmult h stackBase out scalar point = .ok h' ∧
      bytes32Alloc h' out ∧
      stackFresh h' stackBase 16 ∧
      (∀ k ≠ out.alloc, h' k = h k) ∧
      ∃ obs : Fin 32 → U8, bytes32At h' out obs ∧ evalBytes32 obs < p25519 ∧
        let u := evalBytes32 (maskTopBit32 pbs)
        let ml := montLadder u sbs
        (ml.2.1 % p25519 = 0 → evalBytes32 obs = 0) ∧
        (eulerNonZeroP25519 ml.2.1 →
          (evalBytes32 obs * ml.2.1) % p25519 = ml.1 % p25519 ∧
          evalBytes32 obs = (ml.1 * (ml.2.1 ^ (p25519 - 2))) % p25519) := by
  have hslot_ne : ∀ i j : Nat, i ≠ j → stackBase + i ≠ stackBase + j := fun _ _ hij heq => hij (Nat.add_left_cancel heq)
  have hne_out : ∀ j < 16, out.alloc ≠ stackBase + j := fun j hj heq => by
    rcases hout with ⟨_, blk, hl, _⟩; rw [heq, hsf j hj] at hl; cases hl
  have hne_sc : ∀ j < 16, scalar.alloc ≠ stackBase + j := fun j hj heq => by
    have h0 := hscalar ⟨0, by decide⟩
    unfold readArrByte at h0
    have hcond0 : (decide ((Int64.ofInt (0 : Nat)).toInt < 0) || decide ((Int64.ofInt (0 : Nat)).toInt ≥ (32 : Nat))) = false := by decide
    simp only [hcond0, Bool.false_eq_true, ↓reduceIte] at h0
    cases hp : ptrAdd scalar (Int64.ofInt (0 : Nat)) with
    | ub _ => rw [hp] at h0; cases h0
    | ok q =>
      rw [hp, bind_ok_eq] at h0
      unfold readByte at h0
      rw [ptrAdd_eq_ok_alloc hp, heq, hsf j hj] at h0; cases h0
  have hne_pt : ∀ j < 16, point.alloc ≠ stackBase + j := fun j hj heq => by
    rcases hpoint_alloc with ⟨_, blk, hl, _⟩; rw [heq, hsf j hj] at hl; cases hl
  -- Allocate x1 (slot 0) and decode point into x1 using slot 1
  obtain ⟨h1, ha0, ⟨blk0, hl0, hsz0⟩, f0⟩ := allocBlock_spec (h := h) (id := stackBase + 0) (sz := 40) (hsf 0 (by decide))
  let x1P : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have hx1A1 : feAlloc h1 x1P := ⟨rfl, blk0, hl0, by omega⟩
  have hsf1_fb : stackFresh h1 (stackBase + 1) 1 := by
    intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    rw [hj0, Nat.add_zero, f0 _ (hslot_ne 1 0 (by decide))]; exact hsf 1 (by decide)
  have hptA1 := bytes32Alloc_of_frame hpoint_alloc (f0 _ (hne_pt 0 (by decide)))
  have hptAt1 := bytes32At_of_frame hpoint (f0 _ (hne_pt 0 (by decide)))
  obtain ⟨h2, hfb, hx1A2, hsf2_fb, ffb, x1_0, x1_1, x1_2, x1_3, x1_4, hx1At2, hx1TB, hx1Val⟩ :=
    field_fe_from_bytes_spec h1 (stackBase + 1) x1P point pbs hsf1_fb hx1A1 hptA1 hptAt1
  have hfr_02 : ∀ k, k ≠ stackBase + 0 → h2 k = h k := fun k hk => by rw [ffb k hk, f0 k hk]
  -- Allocate x2..t1 (slots 1..6)
  obtain ⟨h3, ha1, ⟨blk1, hl1, hsz1⟩, f1⟩ := allocBlock_spec (h := h2) (id := stackBase + 1) (sz := 40) (by rw [hfr_02 _ (hslot_ne 1 0 (by decide))]; exact hsf 1 (by decide))
  obtain ⟨h4, ha2, ⟨blk2, hl2, hsz2⟩, f2⟩ := allocBlock_spec (h := h3) (id := stackBase + 2) (sz := 40) (by rw [f1 _ (hslot_ne 2 1 (by decide)), hfr_02 _ (hslot_ne 2 0 (by decide))]; exact hsf 2 (by decide))
  obtain ⟨h5, ha3, ⟨blk3, hl3, hsz3⟩, f3⟩ := allocBlock_spec (h := h4) (id := stackBase + 3) (sz := 40) (by rw [f2 _ (hslot_ne 3 2 (by decide)), f1 _ (hslot_ne 3 1 (by decide)), hfr_02 _ (hslot_ne 3 0 (by decide))]; exact hsf 3 (by decide))
  obtain ⟨h6, ha4, ⟨blk4, hl4, hsz4⟩, f4⟩ := allocBlock_spec (h := h5) (id := stackBase + 4) (sz := 40) (by rw [f3 _ (hslot_ne 4 3 (by decide)), f2 _ (hslot_ne 4 2 (by decide)), f1 _ (hslot_ne 4 1 (by decide)), hfr_02 _ (hslot_ne 4 0 (by decide))]; exact hsf 4 (by decide))
  obtain ⟨h7, ha5, ⟨blk5, hl5, hsz5⟩, f5⟩ := allocBlock_spec (h := h6) (id := stackBase + 5) (sz := 40) (by rw [f4 _ (hslot_ne 5 4 (by decide)), f3 _ (hslot_ne 5 3 (by decide)), f2 _ (hslot_ne 5 2 (by decide)), f1 _ (hslot_ne 5 1 (by decide)), hfr_02 _ (hslot_ne 5 0 (by decide))]; exact hsf 5 (by decide))
  obtain ⟨h8, ha6, ⟨blk6, hl6, hsz6⟩, f6⟩ := allocBlock_spec (h := h7) (id := stackBase + 6) (sz := 40) (by rw [f5 _ (hslot_ne 6 5 (by decide)), f4 _ (hslot_ne 6 4 (by decide)), f3 _ (hslot_ne 6 3 (by decide)), f2 _ (hslot_ne 6 2 (by decide)), f1 _ (hslot_ne 6 1 (by decide)), hfr_02 _ (hslot_ne 6 0 (by decide))]; exact hsf 6 (by decide))
  let x2P : Ptr := { alloc := stackBase + 1, offset := (0 : I64) }
  let x3P : Ptr := { alloc := stackBase + 2, offset := (0 : I64) }
  let z2P : Ptr := { alloc := stackBase + 3, offset := (0 : I64) }
  let z3P : Ptr := { alloc := stackBase + 4, offset := (0 : I64) }
  let t0P : Ptr := { alloc := stackBase + 5, offset := (0 : I64) }
  let t1P : Ptr := { alloc := stackBase + 6, offset := (0 : I64) }
  have hfr_28 : ∀ k, (∀ j, 1 ≤ j → j < 7 → k ≠ stackBase + j) → h8 k = h2 k := fun k hall => by
    rw [f6 k (hall 6 (by decide) (by decide)), f5 k (hall 5 (by decide) (by decide)),
      f4 k (hall 4 (by decide) (by decide)), f3 k (hall 3 (by decide) (by decide)),
      f2 k (hall 2 (by decide) (by decide)), f1 k (hall 1 (by decide) (by decide))]
  have hx1A8 := feAlloc_of_frame hx1A2 (hfr_28 _ (fun j hj _ => hslot_ne 0 j (Nat.ne_of_lt hj)))
  have hx1At8 := feAt_of_frame hx1At2 (hfr_28 _ (fun j hj _ => hslot_ne 0 j (Nat.ne_of_lt hj)))
  have hx2A8 : feAlloc h8 x2P := feAlloc_of_frame (h' := h8) ⟨rfl, blk1, hl1, by omega⟩ (by rw [f6 _ (hslot_ne 1 6 (by decide)), f5 _ (hslot_ne 1 5 (by decide)), f4 _ (hslot_ne 1 4 (by decide)), f3 _ (hslot_ne 1 3 (by decide)), f2 _ (hslot_ne 1 2 (by decide))])
  have hx3A8 : feAlloc h8 x3P := feAlloc_of_frame (h' := h8) ⟨rfl, blk2, hl2, by omega⟩ (by rw [f6 _ (hslot_ne 2 6 (by decide)), f5 _ (hslot_ne 2 5 (by decide)), f4 _ (hslot_ne 2 4 (by decide)), f3 _ (hslot_ne 2 3 (by decide))])
  have hz2A8 : feAlloc h8 z2P := feAlloc_of_frame (h' := h8) ⟨rfl, blk3, hl3, by omega⟩ (by rw [f6 _ (hslot_ne 3 6 (by decide)), f5 _ (hslot_ne 3 5 (by decide)), f4 _ (hslot_ne 3 4 (by decide))])
  have hz3A8 : feAlloc h8 z3P := feAlloc_of_frame (h' := h8) ⟨rfl, blk4, hl4, by omega⟩ (by rw [f6 _ (hslot_ne 4 6 (by decide)), f5 _ (hslot_ne 4 5 (by decide))])
  have ht0A8 : feAlloc h8 t0P := feAlloc_of_frame (h' := h8) ⟨rfl, blk5, hl5, by omega⟩ (f6 _ (hslot_ne 5 6 (by decide)))
  have ht1A8 : feAlloc h8 t1P := ⟨rfl, blk6, hl6, by omega⟩
  -- Initialize x2 = 1, z2 = 0, x3 = x1, z3 = 1
  obtain ⟨h9, hi1, hx2A9, fi1, hx2At9, hx2TB9, hx2V9⟩ := field_fe_one_spec h8 x2P hx2A8
  have hz2A9 := feAlloc_of_frame hz2A8 (fi1 _ (hslot_ne 3 1 (by decide)))
  obtain ⟨h10, hi2, hz2A10, fi2, hz2At10, hz2TB10, hz2V10⟩ := field_fe_zero_spec h9 z2P hz2A9
  have hx3A10 := feAlloc_of_frame (feAlloc_of_frame hx3A8 (fi1 _ (hslot_ne 2 1 (by decide)))) (fi2 _ (hslot_ne 2 3 (by decide)))
  have hx1At10 := feAt_of_frame (feAt_of_frame hx1At8 (fi1 _ (hslot_ne 0 1 (by decide)))) (fi2 _ (hslot_ne 0 3 (by decide)))
  obtain ⟨h11, hi3, hx3A11, fi3, hx3At11⟩ := field_fe_set_spec h10 x3P x1P x1_0 x1_1 x1_2 x1_3 x1_4 hx3A10 hx1At10
  have hz3A11 := feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame hz3A8 (fi1 _ (hslot_ne 4 1 (by decide)))) (fi2 _ (hslot_ne 4 3 (by decide)))) (fi3 _ (hslot_ne 4 2 (by decide)))
  obtain ⟨h12, hi4, hz3A12, fi4, hz3At12, hz3TB12, hz3V12⟩ := field_fe_one_spec h11 z3P hz3A11
  have hfr_8_12 : ∀ k, k ≠ stackBase + 1 → k ≠ stackBase + 2 → k ≠ stackBase + 3 → k ≠ stackBase + 4 → h12 k = h8 k :=
    fun k h1' h2' h3' h4' => by rw [fi4 k h4', fi3 k h2', fi2 k h3', fi1 k h1']
  have hfr_0_12 : ∀ k, (∀ j < 7, k ≠ stackBase + j) → h12 k = h k := fun k hall => by
    rw [hfr_8_12 k (hall 1 (by decide)) (hall 2 (by decide)) (hall 3 (by decide)) (hall 4 (by decide)),
      hfr_28 k (fun j _ hj => hall j hj), hfr_02 k (hall 0 (by decide))]
  let u := evalBytes32 (maskTopBit32 pbs)
  have hlm12 : LadderMem h12 stackBase (u % p25519) 1 0 (u % p25519) 1 (0 : I64) := by
    refine ⟨Or.inl rfl,
      feAlloc_of_frame hx1A8 (hfr_8_12 _ (hslot_ne 0 1 (by decide)) (hslot_ne 0 2 (by decide)) (hslot_ne 0 3 (by decide)) (hslot_ne 0 4 (by decide))),
      feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame hx2A9 (fi2 _ (hslot_ne 1 3 (by decide)))) (fi3 _ (hslot_ne 1 2 (by decide)))) (fi4 _ (hslot_ne 1 4 (by decide))),
      feAlloc_of_frame hx3A11 (fi4 _ (hslot_ne 2 4 (by decide))),
      feAlloc_of_frame (feAlloc_of_frame hz2A10 (fi3 _ (hslot_ne 3 2 (by decide)))) (fi4 _ (hslot_ne 3 4 (by decide))),
      hz3A12,
      feAlloc_of_frame ht0A8 (hfr_8_12 _ (hslot_ne 5 1 (by decide)) (hslot_ne 5 2 (by decide)) (hslot_ne 5 3 (by decide)) (hslot_ne 5 4 (by decide))),
      feAlloc_of_frame ht1A8 (hfr_8_12 _ (hslot_ne 6 1 (by decide)) (hslot_ne 6 2 (by decide)) (hslot_ne 6 3 (by decide)) (hslot_ne 6 4 (by decide))),
      ⟨x1_0, x1_1, x1_2, x1_3, x1_4,
        feAt_of_frame hx1At8 (hfr_8_12 _ (hslot_ne 0 1 (by decide)) (hslot_ne 0 2 (by decide)) (hslot_ne 0 3 (by decide)) (hslot_ne 0 4 (by decide))),
        hx1TB, by rw [hx1Val, Nat.mod_mod]⟩,
      1, 0, 0, 0, 0, 0, 0, 0, 0, 0, x1_0, x1_1, x1_2, x1_3, x1_4, 1, 0, 0, 0, 0,
      feAt_of_frame (feAt_of_frame (feAt_of_frame hx2At9 (fi2 _ (hslot_ne 1 3 (by decide)))) (fi3 _ (hslot_ne 1 2 (by decide)))) (fi4 _ (hslot_ne 1 4 (by decide))), hx2TB9,
      feAt_of_frame (feAt_of_frame hz2At10 (fi3 _ (hslot_ne 3 2 (by decide)))) (fi4 _ (hslot_ne 3 4 (by decide))), hz2TB10,
      feAt_of_frame hx3At11 (fi4 _ (hslot_ne 2 4 (by decide))), hx1TB,
      hz3At12, hz3TB12, ?_⟩
    dsimp only [u]
    simp only [beq_self_eq_true, ↓reduceIte, hx2V9, hz2V10, hx1Val, Nat.mod_mod, and_self]
  -- Run the 255-iteration Montgomery ladder loop
  have hsc12 := bytes32At_of_frame hscalar (hfr_0_12 _ (fun j hj => hne_sc j (Nat.lt_trans hj (by decide))))
  obtain ⟨h13, pos13, swap13, hloop, floop, hlm13⟩ :=
    x25519_ladder_loop_spec stackBase scalar sbs (u % p25519) (fun j hj => hne_sc j (Nat.lt_trans hj (by decide)))
      255 (254 : Int) h12 ((255 : I64) - (1 : I64)) (0 : I64) 1 0 (u % p25519) 1
      (Nat.le_refl 255) (fun k hk => by cases hk; decide) hsc12 hlm12
  -- Extract final LadderMem and do the final unswap
  rcases hml_eq : montLadder u sbs with ⟨mX2, mZ2, mX3, mZ3⟩
  have hml_loop_eq : montLadderLoop (u % p25519) sbs 255 (1, 0, u % p25519, 1) = (mX2, mZ2, mX3, mZ3) := hml_eq
  rw [hml_loop_eq] at hlm13
  rcases hlm13 with ⟨hsw13, hx1A13, hx2A13, hx3A13, hz2A13, hz3A13, ht0A13, ht1A13, _,
    fx2_0, fx2_1, fx2_2, fx2_3, fx2_4, fz2_0, fz2_1, fz2_2, fz2_3, fz2_4,
    fx3_0, fx3_1, fx3_2, fx3_3, fx3_4, fz3_0, fz3_1, fz3_2, fz3_3, fz3_4,
    hfx2At, hfx2TB, hfz2At, hfz2TB, hfx3At, hfx3TB, hfz3At, hfz3TB, hfvals⟩
  obtain ⟨h14, hswX_end, hx2A14, hx3A14, fswX_end, hx2At14, _⟩ :=
    field_fe_cond_swap_spec h13 x2P x3P swap13
      fx2_0 fx2_1 fx2_2 fx2_3 fx2_4 fx3_0 fx3_1 fx3_2 fx3_3 fx3_4
      (hslot_ne 1 2 (by decide)) hx2A13 hx3A13 hfx2At hfx3At hsw13
  have hz2A14 := feAlloc_of_frame hz2A13 (fswX_end _ (hslot_ne 3 1 (by decide)) (hslot_ne 3 2 (by decide)))
  have hz3A14 := feAlloc_of_frame hz3A13 (fswX_end _ (hslot_ne 4 1 (by decide)) (hslot_ne 4 2 (by decide)))
  have hz2At14 := feAt_of_frame hfz2At (fswX_end _ (hslot_ne 3 1 (by decide)) (hslot_ne 3 2 (by decide)))
  have hz3At14 := feAt_of_frame hfz3At (fswX_end _ (hslot_ne 4 1 (by decide)) (hslot_ne 4 2 (by decide)))
  obtain ⟨h15, hswZ_end, hz2A15, hz3A15, fswZ_end, hz2At15, _⟩ :=
    field_fe_cond_swap_spec h14 z2P z3P swap13
      fz2_0 fz2_1 fz2_2 fz2_3 fz2_4 fz3_0 fz3_1 fz3_2 fz3_3 fz3_4
      (hslot_ne 3 4 (by decide)) hz2A14 hz3A14 hz2At14 hz3At14 hsw13
  have hfr_0_15 : ∀ k, (∀ j < 7, k ≠ stackBase + j) → h15 k = h k := fun k hall => by
    rw [fswZ_end k (hall 3 (by decide)) (hall 4 (by decide)),
      fswX_end k (hall 1 (by decide)) (hall 2 (by decide)),
      floop k hall, hfr_0_12 k hall]
  have hux2_TB_val :
      TightBound (if swap13 == (0 : I64) then fx2_0 else fx3_0) (if swap13 == (0 : I64) then fx2_1 else fx3_1)
        (if swap13 == (0 : I64) then fx2_2 else fx3_2) (if swap13 == (0 : I64) then fx2_3 else fx3_3)
        (if swap13 == (0 : I64) then fx2_4 else fx3_4) ∧
      TightBound (if swap13 == (0 : I64) then fz2_0 else fz3_0) (if swap13 == (0 : I64) then fz2_1 else fz3_1)
        (if swap13 == (0 : I64) then fz2_2 else fz3_2) (if swap13 == (0 : I64) then fz2_3 else fz3_3)
        (if swap13 == (0 : I64) then fz2_4 else fz3_4) ∧
      eval51 (if swap13 == (0 : I64) then fx2_0 else fx3_0) (if swap13 == (0 : I64) then fx2_1 else fx3_1)
        (if swap13 == (0 : I64) then fx2_2 else fx3_2) (if swap13 == (0 : I64) then fx2_3 else fx3_3)
        (if swap13 == (0 : I64) then fx2_4 else fx3_4) % p25519 = mX2 % p25519 ∧
      eval51 (if swap13 == (0 : I64) then fz2_0 else fz3_0) (if swap13 == (0 : I64) then fz2_1 else fz3_1)
        (if swap13 == (0 : I64) then fz2_2 else fz3_2) (if swap13 == (0 : I64) then fz2_3 else fz3_3)
        (if swap13 == (0 : I64) then fz2_4 else fz3_4) % p25519 = mZ2 % p25519 := by
    rcases hsw13 with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hfvals ⊢
      exact ⟨hfx2TB, hfz2TB, hfvals.1, hfvals.2.1⟩
    · simp only [show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte] at hfvals ⊢
      exact ⟨hfx3TB, hfz3TB, hfvals.2.2.1, hfvals.2.2.2⟩
  rcases hux2_TB_val with ⟨hux2TB, huz2TB, hux2V, huz2V⟩
  -- Invert z2 using slots 7..15, multiply x2 = x2 * z2, serialize to out
  have hsf15_inv : stackFresh h15 (stackBase + 7) 9 := by
    intro j hj
    rw [Nat.add_assoc, hfr_0_15 _ (fun m hm => hslot_ne (7 + j) m (Nat.ne_of_gt (Nat.lt_of_lt_of_le hm (Nat.le_add_right 7 j))))]
    exact hsf (7 + j) (Nat.add_lt_add_left hj 7)
  obtain ⟨h16, hinv, hz2A16, hsf16_inv, finv, iz0, iz1, iz2, iz3, iz4, hizAt16, hizTB, hizZero, hizEuler⟩ :=
    field_fe_carry_inv_spec h15 (stackBase + 7) z2P z2P _ _ _ _ _ hsf15_inv hz2A15 hz2At15 (tight_to_loose huz2TB)
  have hx2A16 := feAlloc_of_frame (feAlloc_of_frame hx2A14 (fswZ_end _ (hslot_ne 1 3 (by decide)) (hslot_ne 1 4 (by decide)))) (finv _ (hslot_ne 1 3 (by decide)))
  have hx2At16 := feAt_of_frame (feAt_of_frame hx2At14 (fswZ_end _ (hslot_ne 1 3 (by decide)) (hslot_ne 1 4 (by decide)))) (finv _ (hslot_ne 1 3 (by decide)))
  obtain ⟨h17, hmul_fin, hx2A17, fmul_fin, r0, r1, r2, r3, r4, hrAt17, hrTB, hrVal⟩ :=
    field_fe_carry_mul_spec h16 x2P x2P z2P _ _ _ _ _ iz0 iz1 iz2 iz3 iz4 hx2A16 hx2At16 hizAt16 (tight_to_loose hux2TB) (tight_to_loose hizTB)
  have hfr_0_17 : ∀ k, (∀ j < 7, k ≠ stackBase + j) → h17 k = h k := fun k hall => by
    rw [fmul_fin k (hall 1 (by decide)), finv k (hall 3 (by decide)), hfr_0_15 k hall]
  have hout17 := bytes32Alloc_of_frame hout (hfr_0_17 _ (fun j hj => hne_out j (Nat.lt_trans hj (by decide))))
  obtain ⟨h18, htb_out, hout18, ftb_out, obs, hobsAt18, hobsEv, hobsLt⟩ :=
    field_fe_to_bytes_spec h17 out x2P r0 r1 r2 r3 r4 hout17 hrAt17 hrTB
  -- Zeroize and free stackBase + 0..6
  have hfr_15_18_slot : ∀ j < 7, h18 (stackBase + j) = h17 (stackBase + j) := fun j hj =>
    ftb_out _ (hne_out j (Nat.lt_trans hj (by decide))).symm
  have hx1A18 := feAlloc_of_frame (h' := h18) hx1A13 (by rw [hfr_15_18_slot 0 (by decide), fmul_fin _ (hslot_ne 0 1 (by decide)), finv _ (hslot_ne 0 3 (by decide)), fswZ_end _ (hslot_ne 0 3 (by decide)) (hslot_ne 0 4 (by decide)), fswX_end _ (hslot_ne 0 1 (by decide)) (hslot_ne 0 2 (by decide))])
  have hx2A18 := feAlloc_of_frame hx2A17 (hfr_15_18_slot 1 (by decide))
  have hx3A18 := feAlloc_of_frame (h' := h18) hx3A14 (by rw [hfr_15_18_slot 2 (by decide), fmul_fin _ (hslot_ne 2 1 (by decide)), finv _ (hslot_ne 2 3 (by decide)), fswZ_end _ (hslot_ne 2 3 (by decide)) (hslot_ne 2 4 (by decide))])
  have hz2A18 := feAlloc_of_frame (h' := h18) hz2A16 (by rw [hfr_15_18_slot 3 (by decide), fmul_fin _ (hslot_ne 3 1 (by decide))])
  have hz3A18 := feAlloc_of_frame (h' := h18) hz3A15 (by rw [hfr_15_18_slot 4 (by decide), fmul_fin _ (hslot_ne 4 1 (by decide)), finv _ (hslot_ne 4 3 (by decide))])
  have ht0A18 := feAlloc_of_frame (h' := h18) ht0A13 (by rw [hfr_15_18_slot 5 (by decide), fmul_fin _ (hslot_ne 5 1 (by decide)), finv _ (hslot_ne 5 3 (by decide)), fswZ_end _ (hslot_ne 5 3 (by decide)) (hslot_ne 5 4 (by decide)), fswX_end _ (hslot_ne 5 1 (by decide)) (hslot_ne 5 2 (by decide))])
  have ht1A18 := feAlloc_of_frame (h' := h18) ht1A13 (by rw [hfr_15_18_slot 6 (by decide), fmul_fin _ (hslot_ne 6 1 (by decide)), finv _ (hslot_ne 6 3 (by decide)), fswZ_end _ (hslot_ne 6 3 (by decide)) (hslot_ne 6 4 (by decide)), fswX_end _ (hslot_ne 6 1 (by decide)) (hslot_ne 6 2 (by decide))])
  obtain ⟨h19, hz0, hzw0, fz0⟩ := zeroBytes_spec (p := x1P) (n := 40) rfl hx1A18.2
  obtain ⟨h20, hz1, hzw1, fz1⟩ := zeroBytes_spec (p := x2P) (n := 40) rfl (feAlloc_of_frame hx2A18 (fz0 _ (hslot_ne 1 0 (by decide)))).2
  obtain ⟨h21, hz2, hzw2, fz2⟩ := zeroBytes_spec (p := x3P) (n := 40) rfl (feAlloc_of_frame hx3A18 ((fz1 _ (hslot_ne 2 1 (by decide))).trans (fz0 _ (hslot_ne 2 0 (by decide))))).2
  obtain ⟨h22, hz3, hzw3, fz3⟩ := zeroBytes_spec (p := z2P) (n := 40) rfl (feAlloc_of_frame hz2A18 ((fz2 _ (hslot_ne 3 2 (by decide))).trans ((fz1 _ (hslot_ne 3 1 (by decide))).trans (fz0 _ (hslot_ne 3 0 (by decide)))))).2
  obtain ⟨h23, hz4, hzw4, fz4⟩ := zeroBytes_spec (p := z3P) (n := 40) rfl (feAlloc_of_frame hz3A18 ((fz3 _ (hslot_ne 4 3 (by decide))).trans ((fz2 _ (hslot_ne 4 2 (by decide))).trans ((fz1 _ (hslot_ne 4 1 (by decide))).trans (fz0 _ (hslot_ne 4 0 (by decide))))))).2
  obtain ⟨h24, hz5, hzw5, fz5⟩ := zeroBytes_spec (p := t0P) (n := 40) rfl (feAlloc_of_frame ht0A18 ((fz4 _ (hslot_ne 5 4 (by decide))).trans ((fz3 _ (hslot_ne 5 3 (by decide))).trans ((fz2 _ (hslot_ne 5 2 (by decide))).trans ((fz1 _ (hslot_ne 5 1 (by decide))).trans (fz0 _ (hslot_ne 5 0 (by decide)))))))).2
  obtain ⟨h25, hz6, hzw6, fz6⟩ := zeroBytes_spec (p := t1P) (n := 40) rfl (feAlloc_of_frame ht1A18 ((fz5 _ (hslot_ne 6 5 (by decide))).trans ((fz4 _ (hslot_ne 6 4 (by decide))).trans ((fz3 _ (hslot_ne 6 3 (by decide))).trans ((fz2 _ (hslot_ne 6 2 (by decide))).trans ((fz1 _ (hslot_ne 6 1 (by decide))).trans (fz0 _ (hslot_ne 6 0 (by decide))))))))).2
  obtain ⟨h26, hf6, hn6', ff6⟩ := freeBlock_spec (h := h25) (id := stackBase + 6) (let ⟨b, hl, _⟩ := hzw6; ⟨b, hl⟩)
  obtain ⟨h27, hf5, hn5', ff5⟩ := freeBlock_spec (h := h26) (id := stackBase + 5) (let ⟨b, hl, _⟩ := hzw5; ⟨b, by rw [ff6 _ (hslot_ne 5 6 (by decide)), fz6 _ (hslot_ne 5 6 (by decide))]; exact hl⟩)
  obtain ⟨h28, hf4, hn4', ff4⟩ := freeBlock_spec (h := h27) (id := stackBase + 4) (let ⟨b, hl, _⟩ := hzw4; ⟨b, by rw [ff5 _ (hslot_ne 4 5 (by decide)), ff6 _ (hslot_ne 4 6 (by decide)), fz6 _ (hslot_ne 4 6 (by decide)), fz5 _ (hslot_ne 4 5 (by decide))]; exact hl⟩)
  obtain ⟨h29, hf3, hn3', ff3⟩ := freeBlock_spec (h := h28) (id := stackBase + 3) (let ⟨b, hl, _⟩ := hzw3; ⟨b, by rw [ff4 _ (hslot_ne 3 4 (by decide)), ff5 _ (hslot_ne 3 5 (by decide)), ff6 _ (hslot_ne 3 6 (by decide)), fz6 _ (hslot_ne 3 6 (by decide)), fz5 _ (hslot_ne 3 5 (by decide)), fz4 _ (hslot_ne 3 4 (by decide))]; exact hl⟩)
  obtain ⟨h30, hf2, hn2', ff2⟩ := freeBlock_spec (h := h29) (id := stackBase + 2) (let ⟨b, hl, _⟩ := hzw2; ⟨b, by rw [ff3 _ (hslot_ne 2 3 (by decide)), ff4 _ (hslot_ne 2 4 (by decide)), ff5 _ (hslot_ne 2 5 (by decide)), ff6 _ (hslot_ne 2 6 (by decide)), fz6 _ (hslot_ne 2 6 (by decide)), fz5 _ (hslot_ne 2 5 (by decide)), fz4 _ (hslot_ne 2 4 (by decide)), fz3 _ (hslot_ne 2 3 (by decide))]; exact hl⟩)
  obtain ⟨h31, hf1, hn1', ff1⟩ := freeBlock_spec (h := h30) (id := stackBase + 1) (let ⟨b, hl, _⟩ := hzw1; ⟨b, by rw [ff2 _ (hslot_ne 1 2 (by decide)), ff3 _ (hslot_ne 1 3 (by decide)), ff4 _ (hslot_ne 1 4 (by decide)), ff5 _ (hslot_ne 1 5 (by decide)), ff6 _ (hslot_ne 1 6 (by decide)), fz6 _ (hslot_ne 1 6 (by decide)), fz5 _ (hslot_ne 1 5 (by decide)), fz4 _ (hslot_ne 1 4 (by decide)), fz3 _ (hslot_ne 1 3 (by decide)), fz2 _ (hslot_ne 1 2 (by decide))]; exact hl⟩)
  obtain ⟨h32, hf0, hn0', ff0⟩ := freeBlock_spec (h := h31) (id := stackBase + 0) (let ⟨b, hl, _⟩ := hzw0; ⟨b, by rw [ff1 _ (hslot_ne 0 1 (by decide)), ff2 _ (hslot_ne 0 2 (by decide)), ff3 _ (hslot_ne 0 3 (by decide)), ff4 _ (hslot_ne 0 4 (by decide)), ff5 _ (hslot_ne 0 5 (by decide)), ff6 _ (hslot_ne 0 6 (by decide)), fz6 _ (hslot_ne 0 6 (by decide)), fz5 _ (hslot_ne 0 5 (by decide)), fz4 _ (hslot_ne 0 4 (by decide)), fz3 _ (hslot_ne 0 3 (by decide)), fz2 _ (hslot_ne 0 2 (by decide)), fz1 _ (hslot_ne 0 1 (by decide))]; exact hl⟩)
  have hfr_18_32 : ∀ k, (∀ j < 7, k ≠ stackBase + j) → h32 k = h18 k := fun k hall => by
    rw [ff0 k (hall 0 (by decide)), ff1 k (hall 1 (by decide)), ff2 k (hall 2 (by decide)),
      ff3 k (hall 3 (by decide)), ff4 k (hall 4 (by decide)), ff5 k (hall 5 (by decide)), ff6 k (hall 6 (by decide)),
      fz6 k (hall 6 (by decide)), fz5 k (hall 5 (by decide)), fz4 k (hall 4 (by decide)),
      fz3 k (hall 3 (by decide)), fz2 k (hall 2 (by decide)), fz1 k (hall 1 (by decide)), fz0 k (hall 0 (by decide))]
  have hsf32 : stackFresh h32 stackBase 16 := by
    intro j hj
    by_cases hj7 : j < 7
    · have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hn0'
      · rw [ff0 _ (hslot_ne 1 0 (by decide))]; exact hn1'
      · rw [ff0 _ (hslot_ne 2 0 (by decide)), ff1 _ (hslot_ne 2 1 (by decide))]; exact hn2'
      · rw [ff0 _ (hslot_ne 3 0 (by decide)), ff1 _ (hslot_ne 3 1 (by decide)), ff2 _ (hslot_ne 3 2 (by decide))]; exact hn3'
      · rw [ff0 _ (hslot_ne 4 0 (by decide)), ff1 _ (hslot_ne 4 1 (by decide)), ff2 _ (hslot_ne 4 2 (by decide)), ff3 _ (hslot_ne 4 3 (by decide))]; exact hn4'
      · rw [ff0 _ (hslot_ne 5 0 (by decide)), ff1 _ (hslot_ne 5 1 (by decide)), ff2 _ (hslot_ne 5 2 (by decide)), ff3 _ (hslot_ne 5 3 (by decide)), ff4 _ (hslot_ne 5 4 (by decide))]; exact hn5'
      · rw [ff0 _ (hslot_ne 6 0 (by decide)), ff1 _ (hslot_ne 6 1 (by decide)), ff2 _ (hslot_ne 6 2 (by decide)), ff3 _ (hslot_ne 6 3 (by decide)), ff4 _ (hslot_ne 6 4 (by decide)), ff5 _ (hslot_ne 6 5 (by decide))]; exact hn6'
    · have hge7 : 7 ≤ j := Nat.le_of_not_lt hj7
      rw [hfr_18_32 _ (fun m hm => hslot_ne j m (Nat.ne_of_gt (Nat.lt_of_lt_of_le hm hge7))),
        ftb_out _ (hne_out j hj).symm,
        fmul_fin _ (hslot_ne j 1 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge7))),
        show stackBase + j = (stackBase + 7) + (j - 7) by rw [Nat.add_assoc, Nat.add_sub_of_le hge7]]
      exact hsf16_inv (j - 7) (by omega)
  have hfr_final : ∀ k ≠ out.alloc, h32 k = h k := fun k hk => by
    by_cases hslot : ∃ j < 16, k = stackBase + j
    · rcases hslot with ⟨j, hj, rfl⟩
      rw [hsf32 j hj, hsf j hj]
    · have hall : ∀ j < 7, k ≠ stackBase + j := fun j hj heq => hslot ⟨j, Nat.lt_trans hj (by decide), heq⟩
      rw [hfr_18_32 k hall, ftb_out k hk, hfr_0_17 k hall]
  refine ⟨h32, ?_,
    bytes32Alloc_of_frame hout18 (hfr_18_32 _ (fun j hj => hne_out j (Nat.lt_trans hj (by decide)))),
    hsf32, hfr_final, obs,
    bytes32At_of_frame hobsAt18 (hfr_18_32 _ (fun j hj => hne_out j (Nat.lt_trans hj (by decide)))),
    hobsLt, ?_⟩
  · unfold _scalarmult
    dsimp only [x1P, x2P, x3P, z2P, z3P, t0P, t1P] at hfb hi1 hi2 hi3 hi4 hswX_end hswZ_end hinv hmul_fin htb_out hz0 hz1 hz2 hz3 hz4 hz5 hz6
    simp only [ha0, hfb, ha1, ha2, ha3, ha4, ha5, ha6, hi1, hi2, hi3, hi4, bind_ok_eq]
    have hrl : @rangeLoopDown (SepHeap × I64 × I64) SepHeap ((255 : I64) - (1 : I64)) (0 : I64) (h12, (255 : I64) - (1 : I64), (0 : I64))
        (fun (pos : I64) (__bst_657 : (SepHeap × I64 × I64)) => do
          let (__bst_657_h, __bst_657_pos, __bst_657_swap) := __bst_657
          let mut h : SepHeap := __bst_657_h
          let mut pos : I64 := __bst_657_pos
          let mut swap : I64 := __bst_657_swap
          let __init_658 : I64 := (u8ToI64 ((← _scalar_bit h (scalar) (pos))))
          let mut b : I64 := __init_658
          let __asgn_659 : I64 := b
          let __upd_660 : I64 := (swap ^^^ __asgn_659)
          swap := __upd_660
          let __hupd_661 : SepHeap := (← field_fe_cond_swap h ({ alloc := stackBase + 1, offset := (0 : I64) }) ({ alloc := stackBase + 2, offset := (0 : I64) }) (swap))
          h := __hupd_661
          let __hupd_662 : SepHeap := (← field_fe_cond_swap h ({ alloc := stackBase + 3, offset := (0 : I64) }) ({ alloc := stackBase + 4, offset := (0 : I64) }) (swap))
          h := __hupd_662
          let __asgn_663 : I64 := b
          swap := __asgn_663
          let __hupd_664 : SepHeap := (← field_fe_sub h ({ alloc := stackBase + 5, offset := (0 : I64) }) ({ alloc := stackBase + 2, offset := (0 : I64) }) ({ alloc := stackBase + 4, offset := (0 : I64) }))
          h := __hupd_664
          let __hupd_665 : SepHeap := (← field_fe_sub h ({ alloc := stackBase + 6, offset := (0 : I64) }) ({ alloc := stackBase + 1, offset := (0 : I64) }) ({ alloc := stackBase + 3, offset := (0 : I64) }))
          h := __hupd_665
          let __hupd_666 : SepHeap := (← field_fe_add h ((← field_fe_relax_cast h ({ alloc := stackBase + 1, offset := (0 : I64) }))) ({ alloc := stackBase + 1, offset := (0 : I64) }) ({ alloc := stackBase + 3, offset := (0 : I64) }))
          h := __hupd_666
          let __hupd_667 : SepHeap := (← field_fe_add h ((← field_fe_relax_cast h ({ alloc := stackBase + 3, offset := (0 : I64) }))) ({ alloc := stackBase + 2, offset := (0 : I64) }) ({ alloc := stackBase + 4, offset := (0 : I64) }))
          h := __hupd_667
          let __hupd_668 : SepHeap := (← field_fe_carry_mul h ({ alloc := stackBase + 4, offset := (0 : I64) }) ({ alloc := stackBase + 5, offset := (0 : I64) }) ((← field_fe_relax_cast h ({ alloc := stackBase + 1, offset := (0 : I64) }))))
          h := __hupd_668
          let __hupd_669 : SepHeap := (← field_fe_carry_mul h ({ alloc := stackBase + 3, offset := (0 : I64) }) ((← field_fe_relax_cast h ({ alloc := stackBase + 3, offset := (0 : I64) }))) ({ alloc := stackBase + 6, offset := (0 : I64) }))
          h := __hupd_669
          let __hupd_670 : SepHeap := (← field_fe_carry_square h ((← field_fe_tighten_cast h ({ alloc := stackBase + 5, offset := (0 : I64) }))) ({ alloc := stackBase + 6, offset := (0 : I64) }))
          h := __hupd_670
          let __hupd_671 : SepHeap := (← field_fe_carry_square h ((← field_fe_tighten_cast h ({ alloc := stackBase + 6, offset := (0 : I64) }))) ((← field_fe_relax_cast h ({ alloc := stackBase + 1, offset := (0 : I64) }))))
          h := __hupd_671
          let __hupd_672 : SepHeap := (← field_fe_add h ((← field_fe_relax_cast h ({ alloc := stackBase + 2, offset := (0 : I64) }))) ({ alloc := stackBase + 4, offset := (0 : I64) }) ({ alloc := stackBase + 3, offset := (0 : I64) }))
          h := __hupd_672
          let __hupd_673 : SepHeap := (← field_fe_sub h ((← field_fe_relax_cast h ({ alloc := stackBase + 3, offset := (0 : I64) }))) ({ alloc := stackBase + 4, offset := (0 : I64) }) ({ alloc := stackBase + 3, offset := (0 : I64) }))
          h := __hupd_673
          let __hupd_674 : SepHeap := (← field_fe_carry_mul h ({ alloc := stackBase + 1, offset := (0 : I64) }) ({ alloc := stackBase + 6, offset := (0 : I64) }) ({ alloc := stackBase + 5, offset := (0 : I64) }))
          h := __hupd_674
          let __hupd_675 : SepHeap := (← field_fe_sub h ({ alloc := stackBase + 6, offset := (0 : I64) }) ((← field_fe_tighten_cast h ({ alloc := stackBase + 6, offset := (0 : I64) }))) ((← field_fe_tighten_cast h ({ alloc := stackBase + 5, offset := (0 : I64) }))))
          h := __hupd_675
          let __hupd_676 : SepHeap := (← field_fe_carry_square h ({ alloc := stackBase + 3, offset := (0 : I64) }) ((← field_fe_relax_cast h ({ alloc := stackBase + 3, offset := (0 : I64) }))))
          h := __hupd_676
          let __hupd_677 : SepHeap := (← field_fe_carry_scmul_121666 h ({ alloc := stackBase + 4, offset := (0 : I64) }) ({ alloc := stackBase + 6, offset := (0 : I64) }))
          h := __hupd_677
          let __hupd_678 : SepHeap := (← field_fe_carry_square h ({ alloc := stackBase + 2, offset := (0 : I64) }) ((← field_fe_relax_cast h ({ alloc := stackBase + 2, offset := (0 : I64) }))))
          h := __hupd_678
          let __hupd_679 : SepHeap := (← field_fe_add h ({ alloc := stackBase + 5, offset := (0 : I64) }) ((← field_fe_tighten_cast h ({ alloc := stackBase + 5, offset := (0 : I64) }))) ({ alloc := stackBase + 4, offset := (0 : I64) }))
          h := __hupd_679
          let __hupd_680 : SepHeap := (← field_fe_carry_mul h ({ alloc := stackBase + 4, offset := (0 : I64) }) ((← field_fe_relax_cast h ({ alloc := stackBase + 0, offset := (0 : I64) }))) ((← field_fe_relax_cast h ({ alloc := stackBase + 3, offset := (0 : I64) }))))
          h := __hupd_680
          let __hupd_681 : SepHeap := (← field_fe_carry_mul h ({ alloc := stackBase + 3, offset := (0 : I64) }) ({ alloc := stackBase + 6, offset := (0 : I64) }) ({ alloc := stackBase + 5, offset := (0 : I64) }))
          h := __hupd_681
          let __asgn_682 : I64 := (pos - (1 : I64))
          pos := __asgn_682
          return LoopStep.cont (h, pos, swap)) = .ok (.done (h13, pos13, swap13)) := by
      unfold rangeLoopDown
      exact hloop
    rw [hrl]
    unfold field_fe_relax_cast
    simp only [bind_ok_eq, pure_bind_eq, hswX_end, hswZ_end, hinv, hmul_fin, htb_out,
      hz0, hz1, hz2, hz3, hz4, hz5, hz6, hf6, hf5, hf4, hf3, hf2, hf1, hf0]; rfl
  · dsimp only [u] at hml_eq ⊢
    rw [hml_eq]
    refine ⟨?_, ?_⟩
    · intro hz0'
      have hiz0 : eval51 iz0 iz1 iz2 iz3 iz4 % p25519 = 0 := hizZero (huz2V.trans hz0')
      rw [hobsEv, hrVal, Nat.mul_mod, hiz0, Nat.mul_zero, Nat.zero_mod]
    · intro heuler
      have heuler_z : eulerNonZeroP25519 (eval51 (if swap13 == (0 : I64) then fz2_0 else fz3_0)
          (if swap13 == (0 : I64) then fz2_1 else fz3_1) (if swap13 == (0 : I64) then fz2_2 else fz3_2)
          (if swap13 == (0 : I64) then fz2_3 else fz3_3) (if swap13 == (0 : I64) then fz2_4 else fz3_4)) := by
        unfold eulerNonZeroP25519 at heuler ⊢
        rw [mod_pow_congr ((p25519 - 1) / 2) huz2V]
        exact heuler
      obtain ⟨hiz_one, hiz_pow⟩ := hizEuler heuler_z
      have hiz_one' : (eval51 iz0 iz1 iz2 iz3 iz4 * mZ2) % p25519 = 1 := by
        rw [← mod_mul_congr rfl huz2V]; exact hiz_one
      have hiz_pow' : eval51 iz0 iz1 iz2 iz3 iz4 % p25519 = (mZ2 ^ (p25519 - 2)) % p25519 := by
        rw [hiz_pow, mod_pow_congr (p25519 - 2) huz2V]
      constructor
      · dsimp only
        have hrVal' : eval51 r0 r1 r2 r3 r4 % p25519 % p25519 =
            (eval51 (if swap13 == (0 : I64) then fx2_0 else fx3_0) (if swap13 == (0 : I64) then fx2_1 else fx3_1)
              (if swap13 == (0 : I64) then fx2_2 else fx3_2) (if swap13 == (0 : I64) then fx2_3 else fx3_3)
              (if swap13 == (0 : I64) then fx2_4 else fx3_4) * eval51 iz0 iz1 iz2 iz3 iz4) % p25519 := by
          rw [Nat.mod_mod]; exact hrVal
        have h1m : (eval51 iz0 iz1 iz2 iz3 iz4 * mZ2) % p25519 = 1 % p25519 := by
          rw [hiz_one', Nat.mod_eq_of_lt (by unfold p25519; decide)]
        rw [hobsEv, mod_mul_congr hrVal' rfl, Nat.mul_assoc, mod_mul_congr hux2V h1m, Nat.mul_one]
      · dsimp only
        rw [hobsEv, hrVal, mod_mul_congr hux2V hiz_pow']


/-! ## RFC 7748 §5.2 Test Vector 1 end-to-end verification -/

private def montLadderRun (x1 : Nat) (s : Fin 32 → U8) (start : Nat) :
    Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, st => st
  | n + 1, (x2, z2, x3, z3) =>
    let b := scalarBitSpec s (start + n)
    let (nx2, nz2, nx3, nz3) :=
      if b = 0 then montLadderStep x1 x2 z2 x3 z3
      else
        let (rx3, rz3, rx2, rz2) := montLadderStep x1 x3 z3 x2 z2
        (rx2, rz2, rx3, rz3)
    montLadderRun x1 s start n (nx2, nz2, nx3, nz3)

private theorem montLadderLoop_chunk (x1 : Nat) (s : Fin 32 → U8) (k : Nat) :
    ∀ (n : Nat) (st : Nat × Nat × Nat × Nat),
      montLadderLoop x1 s (k + n) st = montLadderLoop x1 s k (montLadderRun x1 s k n st) := by
  intro n
  induction n with
  | zero => intro st; rfl
  | succ m ih => intro st; exact ih _

private def powModRun : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, st => st
  | n + 1, (b, e, a) =>
    let a' := if e % 2 = 1 then (a * b) % p25519 else a
    let b' := (b * b) % p25519
    powModRun n (b', e / 2, a')

private theorem powModP25519Aux_chunk (k : Nat) :
    ∀ (n b e a : Nat),
      let st := powModRun n (b, e, a)
      powModP25519Aux (k + n) b e a = powModP25519Aux k st.1 st.2.1 st.2.2 := by
  intro n
  induction n with
  | zero => intro b e a; rfl
  | succ m ih => intro b e a; exact ih _ _ _

private theorem powModP25519Aux_spec : ∀ (k b e acc : Nat),
    powModP25519Aux k b e acc % p25519 = (acc * (b ^ (e % 2 ^ k))) % p25519 := by
  intro k
  induction k with
  | zero =>
    intro b e acc
    simp only [powModP25519Aux, Nat.pow_zero, Nat.mod_one, Nat.mul_one]
  | succ k ih =>
    intro b e acc
    unfold powModP25519Aux
    rw [ih]
    have hdiv : e % 2 ^ (k + 1) = 2 * ((e / 2) % 2 ^ k) + e % 2 := by
      have h1 : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      have h2 : e / 2 = 2 ^ k * (e / 2 / 2 ^ k) + (e / 2) % 2 ^ k := (Nat.div_add_mod (e / 2) (2 ^ k)).symm
      have hlt : 2 * ((e / 2) % 2 ^ k) + e % 2 < 2 ^ (k + 1) := by
        have hm1 : (e / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have hm2 : e % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [Nat.pow_succ]; omega
      have heq : e = 2 ^ (k + 1) * (e / 2 / 2 ^ k) + (2 * ((e / 2) % 2 ^ k) + e % 2) := by
        rw [Nat.pow_succ]; rw [h2] at h1; rw [Nat.mul_add] at h1
        have hassoc : 2 * (2 ^ k * (e / 2 / 2 ^ k)) = 2 ^ k * 2 * (e / 2 / 2 ^ k) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
        omega
      calc e % 2 ^ (k + 1)
          = (2 ^ (k + 1) * (e / 2 / 2 ^ k) + (2 * ((e / 2) % 2 ^ k) + e % 2)) % 2 ^ (k + 1) := by rw [← heq]
        _ = (2 * ((e / 2) % 2 ^ k) + e % 2) % 2 ^ (k + 1) := Nat.mul_add_mod _ _ _
        _ = 2 * ((e / 2) % 2 ^ k) + e % 2 := Nat.mod_eq_of_lt hlt
    have hsq : ((b * b) % p25519) ^ ((e / 2) % 2 ^ k) % p25519 = (b ^ (2 * ((e / 2) % 2 ^ k))) % p25519 := by
      rw [mod_pow_congr _ (Nat.mod_mod _ _), show b * b = b ^ 2 by rw [Nat.pow_succ, Nat.pow_one], ← Nat.pow_mul]
    by_cases hodd : e % 2 = 1
    · simp only [hodd, ↓reduceIte]
      rw [mod_mul_congr (Nat.mod_mod _ _) hsq, Nat.mul_assoc, ← Nat.pow_succ', Nat.succ_eq_add_one, hdiv, hodd]
    · have hev : e % 2 = 0 := by omega
      simp only [hodd, ↓reduceIte]
      rw [mod_mul_congr rfl hsq, hdiv, hev, Nat.add_zero]

private theorem powModP25519_eq_pow (b e : Nat) (he : e < 2 ^ 256) :
    powModP25519 b e % p25519 = (b ^ e) % p25519 := by
  unfold powModP25519
  rw [powModP25519Aux_spec, Nat.mod_eq_of_lt he, Nat.one_mul, mod_pow_congr e (Nat.mod_mod _ _)]

private def vec1U : Nat := 34426434033919594451155107781188821651316167215306631574996226621102155684838
private def vec1X2 : Nat := 40720446656044610887007743526168351200949085573335588056034522313589005102685
private def vec1Z2 : Nat := 1913421194926468280838932077950181047858614286606652195677699455974229136423
private def vec1X3 : Nat := 45198403963383475001499220223294015390359985422632949493664307348747558308726
private def vec1Z3 : Nat := 36379949606018683717551128537890270090677201059301795776972403754422640538679

private theorem vec1_u_eq : evalBytes32 (maskTopBit32 rfc7748Vec1Point) % p25519 = vec1U := rfl

private theorem vec1_c0 : montLadderRun vec1U rfc7748Vec1Scalar 248 7 (1, 0, vec1U, 1) = (39049790983105414427884870913402080418877858306147097673773721134107049259440, 34198835921740855207153552679971481345079345834769138701181842467428191930326, 13370727021256554152553804865325742051732844048641023059620849858214694557918, 20758490276893897655916951884506217256093738543961956389798283329622101632100) := rfl
private theorem vec1_c1 : montLadderRun vec1U rfc7748Vec1Scalar 240 8 (39049790983105414427884870913402080418877858306147097673773721134107049259440, 34198835921740855207153552679971481345079345834769138701181842467428191930326, 13370727021256554152553804865325742051732844048641023059620849858214694557918, 20758490276893897655916951884506217256093738543961956389798283329622101632100) = (38823908460797657666483361503277475781630144149615523375485563982676228946860, 45105876714468267868065793491380380295499983917718258397975650028406915136873, 50454248067513615812927998578169643763859376317470679755687255942542258482887, 35693578470779519018683144706185675651036495956288485204069773902678061483881) := rfl
private theorem vec1_c2 : montLadderRun vec1U rfc7748Vec1Scalar 232 8 (38823908460797657666483361503277475781630144149615523375485563982676228946860, 45105876714468267868065793491380380295499983917718258397975650028406915136873, 50454248067513615812927998578169643763859376317470679755687255942542258482887, 35693578470779519018683144706185675651036495956288485204069773902678061483881) = (9948799899112372226282576393065403734529640724981732133509122019533280613758, 30464927815100198529925675864590627556778054256567552181398224859788073113808, 2247977245815009823638246472318960368724792643347835450262183173155435650966, 35749587705576969644749692103858307612028845280176127413908047742427805499568) := rfl
private theorem vec1_c3 : montLadderRun vec1U rfc7748Vec1Scalar 224 8 (9948799899112372226282576393065403734529640724981732133509122019533280613758, 30464927815100198529925675864590627556778054256567552181398224859788073113808, 2247977245815009823638246472318960368724792643347835450262183173155435650966, 35749587705576969644749692103858307612028845280176127413908047742427805499568) = (21588118703205049205538191641328265183115430480270447063795872429067718513274, 20242577523572378765511801732754597007591124662334217242947122186827249661595, 16021645796406145339996438956971960860009584330635839996974249680737000117777, 41012379495792192683556616466900084036350619578739941529525283314809643850362) := rfl
private theorem vec1_c4 : montLadderRun vec1U rfc7748Vec1Scalar 216 8 (21588118703205049205538191641328265183115430480270447063795872429067718513274, 20242577523572378765511801732754597007591124662334217242947122186827249661595, 16021645796406145339996438956971960860009584330635839996974249680737000117777, 41012379495792192683556616466900084036350619578739941529525283314809643850362) = (8857415967034040386418347258910363172005078926404857835320993435967197032234, 49094433422705916098240112774238605385321186564363083154281503794566565729789, 55365296270172064700812524313880572276695359493671313900170790221166889806877, 28586805055082462220733137809286975960504856167590995032444543045695546853007) := rfl
private theorem vec1_c5 : montLadderRun vec1U rfc7748Vec1Scalar 208 8 (8857415967034040386418347258910363172005078926404857835320993435967197032234, 49094433422705916098240112774238605385321186564363083154281503794566565729789, 55365296270172064700812524313880572276695359493671313900170790221166889806877, 28586805055082462220733137809286975960504856167590995032444543045695546853007) = (39790063224376029210797192183388348040896003330662691438501339146967358187232, 12904475084568603799091593542766303095889544679672310960000622947795182139768, 38833225123518053351548809535519888714332172409548581911716932448204894881203, 43191366854841784798729675396781332246808178260113379560914121423822982344610) := rfl
private theorem vec1_c6 : montLadderRun vec1U rfc7748Vec1Scalar 200 8 (39790063224376029210797192183388348040896003330662691438501339146967358187232, 12904475084568603799091593542766303095889544679672310960000622947795182139768, 38833225123518053351548809535519888714332172409548581911716932448204894881203, 43191366854841784798729675396781332246808178260113379560914121423822982344610) = (53104623063345920629440135168024706469722279865598045665830111225846126259268, 15446179633628391317496895751049070143341802481539169496695190078692693304723, 20289537756590309123728126703793022520132991819151137335362108816796744137028, 2150178081604306621398545815971262859613063360174461774686329196082237382306) := rfl
private theorem vec1_c7 : montLadderRun vec1U rfc7748Vec1Scalar 192 8 (53104623063345920629440135168024706469722279865598045665830111225846126259268, 15446179633628391317496895751049070143341802481539169496695190078692693304723, 20289537756590309123728126703793022520132991819151137335362108816796744137028, 2150178081604306621398545815971262859613063360174461774686329196082237382306) = (14386908155146363180911762391510229155068469829732379165382941931585741609688, 38386067532511037776955255325011332118792761740473269363483270487641647151691, 24488756893979660142413458462030305721213166507872796610740368599461383765419, 49485162150331436794299702907053607169945987619864218021737213077050868577719) := rfl
private theorem vec1_c8 : montLadderRun vec1U rfc7748Vec1Scalar 184 8 (14386908155146363180911762391510229155068469829732379165382941931585741609688, 38386067532511037776955255325011332118792761740473269363483270487641647151691, 24488756893979660142413458462030305721213166507872796610740368599461383765419, 49485162150331436794299702907053607169945987619864218021737213077050868577719) = (15840665143571749812781901992731787432588746554083723238651494262775378373642, 3412867691687515336050093851533203640038771594672493348696840626959908912275, 14563465654871427634216809089830754612158202120908715921840790247302758717119, 17983264325940877563373362582804030056570779744111588604961648983520441284310) := rfl
private theorem vec1_c9 : montLadderRun vec1U rfc7748Vec1Scalar 176 8 (15840665143571749812781901992731787432588746554083723238651494262775378373642, 3412867691687515336050093851533203640038771594672493348696840626959908912275, 14563465654871427634216809089830754612158202120908715921840790247302758717119, 17983264325940877563373362582804030056570779744111588604961648983520441284310) = (4870725231288172624120285094280325864739784964218379097513397030324284322655, 52878594925508273095917231420259170309156796495036311009789213463899951595153, 48815548867605312860040384587423594699455158333870366653665905057455604443994, 47944746980940535787749981624796936074836461598141367992634899413920519418960) := rfl
private theorem vec1_c10 : montLadderRun vec1U rfc7748Vec1Scalar 168 8 (4870725231288172624120285094280325864739784964218379097513397030324284322655, 52878594925508273095917231420259170309156796495036311009789213463899951595153, 48815548867605312860040384587423594699455158333870366653665905057455604443994, 47944746980940535787749981624796936074836461598141367992634899413920519418960) = (52958943098966320964368495681548335540228391518189249051616959082501327201537, 10928615418981677373770194285334379738098312675168511711816435576401890988739, 37079213281132330021531840162684580964470891639393738573945827788776919820775, 592140298122784495525635932114483084357876812321353602656969048395221377199) := rfl
private theorem vec1_c11 : montLadderRun vec1U rfc7748Vec1Scalar 160 8 (52958943098966320964368495681548335540228391518189249051616959082501327201537, 10928615418981677373770194285334379738098312675168511711816435576401890988739, 37079213281132330021531840162684580964470891639393738573945827788776919820775, 592140298122784495525635932114483084357876812321353602656969048395221377199) = (6571748526583884459844607502741022403407953765728840195593010438979195359646, 18070518196950340794186690751717347035540447521436381166521402003249219234361, 10488052478739294133515348349007922927164619629733448273404520783685529906621, 28908351578197484516790237379693025854140020500837906561423150394018572124342) := rfl
private theorem vec1_c12 : montLadderRun vec1U rfc7748Vec1Scalar 152 8 (6571748526583884459844607502741022403407953765728840195593010438979195359646, 18070518196950340794186690751717347035540447521436381166521402003249219234361, 10488052478739294133515348349007922927164619629733448273404520783685529906621, 28908351578197484516790237379693025854140020500837906561423150394018572124342) = (36518553537505296627552802467104652710795681224045605986158834220819847187880, 52151247391146647319618493122142839908614620205869129963230028593799847145136, 38203059953996746023170533611578237561581598819949441438481327044829127936613, 787157791041462602653965762624273855475593223457462623223063799061089429295) := rfl
private theorem vec1_c13 : montLadderRun vec1U rfc7748Vec1Scalar 144 8 (36518553537505296627552802467104652710795681224045605986158834220819847187880, 52151247391146647319618493122142839908614620205869129963230028593799847145136, 38203059953996746023170533611578237561581598819949441438481327044829127936613, 787157791041462602653965762624273855475593223457462623223063799061089429295) = (27159408280598426990239892896995983665997124679440224390599364138814740455247, 29124261556701619165808897100099692141030846898074675529164463673649958692951, 12433743472035667691345540145796476160034757180247155207472460649982671739535, 542401048262342798211547713293982679340281235968978163085148458373804532168) := rfl
private theorem vec1_c14 : montLadderRun vec1U rfc7748Vec1Scalar 136 8 (27159408280598426990239892896995983665997124679440224390599364138814740455247, 29124261556701619165808897100099692141030846898074675529164463673649958692951, 12433743472035667691345540145796476160034757180247155207472460649982671739535, 542401048262342798211547713293982679340281235968978163085148458373804532168) = (49927470761042840305952928743965728245473561075926049960989768252780788545668, 21010005461657130326835110929273849921433260301415106957047649400449565909062, 47020864555651940720466020953157981875105601107216250041670451511193967547483, 13088709686752661564902226622939447660962031993695730845435911091954506932455) := rfl
private theorem vec1_c15 : montLadderRun vec1U rfc7748Vec1Scalar 128 8 (49927470761042840305952928743965728245473561075926049960989768252780788545668, 21010005461657130326835110929273849921433260301415106957047649400449565909062, 47020864555651940720466020953157981875105601107216250041670451511193967547483, 13088709686752661564902226622939447660962031993695730845435911091954506932455) = (12273113687399783458090445508247347303518486877616106943150178457021156160311, 20830596731544029613566762908599058634939455946190896119493085843017194920189, 37203075658977514372119235100398331265662260634407721465066636863817442440525, 8390466953679132758429396908407456993168486332256468055684321633474373673777) := rfl
private theorem vec1_c16 : montLadderRun vec1U rfc7748Vec1Scalar 120 8 (12273113687399783458090445508247347303518486877616106943150178457021156160311, 20830596731544029613566762908599058634939455946190896119493085843017194920189, 37203075658977514372119235100398331265662260634407721465066636863817442440525, 8390466953679132758429396908407456993168486332256468055684321633474373673777) = (442976050587679741140283186821474094950908529783794433272710463706210094406, 27021284736884179627475649532269436963792322494231470646180417553631810154474, 32767147832854158832422751334682619503068083022139555870013097890195778391205, 14934983904070004255261220360669838263310817449087400669987125373888288499941) := rfl
private theorem vec1_c17 : montLadderRun vec1U rfc7748Vec1Scalar 112 8 (442976050587679741140283186821474094950908529783794433272710463706210094406, 27021284736884179627475649532269436963792322494231470646180417553631810154474, 32767147832854158832422751334682619503068083022139555870013097890195778391205, 14934983904070004255261220360669838263310817449087400669987125373888288499941) = (50823977155127520355253680827343658338694440598552474332905053761672134083216, 17030577551853733917678053480309666799651031746549419746306343132310123324666, 23205863043294392813648160566646975435702979292249073862298831336707724818804, 9512355468296223503511504838551972866542047013843904473556037137889980790247) := rfl
private theorem vec1_c18 : montLadderRun vec1U rfc7748Vec1Scalar 104 8 (50823977155127520355253680827343658338694440598552474332905053761672134083216, 17030577551853733917678053480309666799651031746549419746306343132310123324666, 23205863043294392813648160566646975435702979292249073862298831336707724818804, 9512355468296223503511504838551972866542047013843904473556037137889980790247) = (24834498967061658561637616000813241331982295744537203648871948748131307088839, 43584147800134668909506417223041935639844150910099696198177113957887781864903, 40284737155649109296333631089359745393895968508162334543518899332570896568405, 14906650541589144312509569506729513899815013039101623082044294396395620968352) := rfl
private theorem vec1_c19 : montLadderRun vec1U rfc7748Vec1Scalar 96 8 (24834498967061658561637616000813241331982295744537203648871948748131307088839, 43584147800134668909506417223041935639844150910099696198177113957887781864903, 40284737155649109296333631089359745393895968508162334543518899332570896568405, 14906650541589144312509569506729513899815013039101623082044294396395620968352) = (12163694504708475096462433914880420593987998954239464855851361246540831337107, 54063196845965152240294387773783593898376331426615335044430681476060192540167, 27973374136150672542084809252833499074776638724680746430738254792623204183681, 32042762475843430388988622435224795737923596283275425915944332251864783742841) := rfl
private theorem vec1_c20 : montLadderRun vec1U rfc7748Vec1Scalar 88 8 (12163694504708475096462433914880420593987998954239464855851361246540831337107, 54063196845965152240294387773783593898376331426615335044430681476060192540167, 27973374136150672542084809252833499074776638724680746430738254792623204183681, 32042762475843430388988622435224795737923596283275425915944332251864783742841) = (4563731733535286026806890809450693859064749035278447898225029874675062313025, 46591012057865968118070164077514612552605911826800709089223675809264057443927, 48248604160588476762776348864786087945540428677534094927350853477230057661281, 50885064595519070856685101433346022353942793603871550272506800714479638804262) := rfl
private theorem vec1_c21 : montLadderRun vec1U rfc7748Vec1Scalar 80 8 (4563731733535286026806890809450693859064749035278447898225029874675062313025, 46591012057865968118070164077514612552605911826800709089223675809264057443927, 48248604160588476762776348864786087945540428677534094927350853477230057661281, 50885064595519070856685101433346022353942793603871550272506800714479638804262) = (54450761833586618533590155512243795892812916798834190302417626717449961697787, 16776790733760198617483314224003594142090900840783968902431114593338762639166, 54202060174962311330253083688392234065281335465631025980682837857706206022579, 26581189519096948769101047581285269236603032507082529652155505949276018635075) := rfl
private theorem vec1_c22 : montLadderRun vec1U rfc7748Vec1Scalar 72 8 (54450761833586618533590155512243795892812916798834190302417626717449961697787, 16776790733760198617483314224003594142090900840783968902431114593338762639166, 54202060174962311330253083688392234065281335465631025980682837857706206022579, 26581189519096948769101047581285269236603032507082529652155505949276018635075) = (2359425595579287449021863423620187773380128115350293976123799079305372308715, 6363123539190880530885914136687765057546831252643262604935807661287028912766, 43096852888879620297707081279651260284437158203527611301838091286396372716989, 9321086894323171889095894188064709799904596502240543505461572914802737189736) := rfl
private theorem vec1_c23 : montLadderRun vec1U rfc7748Vec1Scalar 64 8 (2359425595579287449021863423620187773380128115350293976123799079305372308715, 6363123539190880530885914136687765057546831252643262604935807661287028912766, 43096852888879620297707081279651260284437158203527611301838091286396372716989, 9321086894323171889095894188064709799904596502240543505461572914802737189736) = (32166022648882969684459144164213896108601447687208484967775653377126745925329, 39858335836203738700613717657088812604722345325229606654977822335739399142687, 41095459881722819379563081856407973466546089548010244144669879864940602471671, 56846123090749705188330574102831262755203594994678223246055504916042439622459) := rfl
private theorem vec1_c24 : montLadderRun vec1U rfc7748Vec1Scalar 56 8 (32166022648882969684459144164213896108601447687208484967775653377126745925329, 39858335836203738700613717657088812604722345325229606654977822335739399142687, 41095459881722819379563081856407973466546089548010244144669879864940602471671, 56846123090749705188330574102831262755203594994678223246055504916042439622459) = (40801515458828462598649895342582567180976083401428978575967865164032739862478, 15571567885738882213454528404421165431172859374810287255481857335118872991074, 31878973026726904923809801916218700201778996113870581695272486539240145301932, 46832850454231091050639783381295918801256911196010828686117879775218418991794) := rfl
private theorem vec1_c25 : montLadderRun vec1U rfc7748Vec1Scalar 48 8 (40801515458828462598649895342582567180976083401428978575967865164032739862478, 15571567885738882213454528404421165431172859374810287255481857335118872991074, 31878973026726904923809801916218700201778996113870581695272486539240145301932, 46832850454231091050639783381295918801256911196010828686117879775218418991794) = (39967239244201475196509249783248341795713886949665496294985126610739298109658, 851924680100552185835906826819059367557014173334960129631921801020903707664, 40083580058337080371327133955902143982839637679395336881628672971519318039446, 36336447917846593930621186783289387665508284051764025897631214156973254995402) := rfl
private theorem vec1_c26 : montLadderRun vec1U rfc7748Vec1Scalar 40 8 (39967239244201475196509249783248341795713886949665496294985126610739298109658, 851924680100552185835906826819059367557014173334960129631921801020903707664, 40083580058337080371327133955902143982839637679395336881628672971519318039446, 36336447917846593930621186783289387665508284051764025897631214156973254995402) = (11223008308240757252544040379761217647469152776601674149734208567560902480441, 9992932372767623528132425870167105247558592153856461017098206815646221358352, 10345921347495948715301188068727786376713056189562399450447587133935278965655, 54517397250216952606198773534184164913048104864855108605548427514618681266087) := rfl
private theorem vec1_c27 : montLadderRun vec1U rfc7748Vec1Scalar 32 8 (11223008308240757252544040379761217647469152776601674149734208567560902480441, 9992932372767623528132425870167105247558592153856461017098206815646221358352, 10345921347495948715301188068727786376713056189562399450447587133935278965655, 54517397250216952606198773534184164913048104864855108605548427514618681266087) = (34876550513956022585536797567823471086622187271470759126108219624878832484108, 18785058899758380079267416218275247857339103024581114824093446989695055854458, 31428853914958636970845194039698244563870017698618059855690581526352586960895, 47812059330257713644891374000042758139855994540872648654590737029557247903071) := rfl
private theorem vec1_c28 : montLadderRun vec1U rfc7748Vec1Scalar 24 8 (34876550513956022585536797567823471086622187271470759126108219624878832484108, 18785058899758380079267416218275247857339103024581114824093446989695055854458, 31428853914958636970845194039698244563870017698618059855690581526352586960895, 47812059330257713644891374000042758139855994540872648654590737029557247903071) = (53371748776174746298293267421841808643114884662421508127820303317795975586714, 57678676586808275990533195450971137806158269024509627671344298040642372462962, 48781667219526445934527652638621018646439201741192723548696550025505886068796, 19139857920822551216222633131836536441132937985844471739675393537192973752197) := rfl
private theorem vec1_c29 : montLadderRun vec1U rfc7748Vec1Scalar 16 8 (53371748776174746298293267421841808643114884662421508127820303317795975586714, 57678676586808275990533195450971137806158269024509627671344298040642372462962, 48781667219526445934527652638621018646439201741192723548696550025505886068796, 19139857920822551216222633131836536441132937985844471739675393537192973752197) = (39222595283516370442641886920083344055704796933615246676126393486592020172670, 27696797961793439761854370614893471224152520670277043361413447120419937218325, 31617337520025745544014540764468039910395391914450037412063948263483953379421, 40611002877699428352948990719928171283564644300575445127480999645610805741698) := rfl
private theorem vec1_c30 : montLadderRun vec1U rfc7748Vec1Scalar 8 8 (39222595283516370442641886920083344055704796933615246676126393486592020172670, 27696797961793439761854370614893471224152520670277043361413447120419937218325, 31617337520025745544014540764468039910395391914450037412063948263483953379421, 40611002877699428352948990719928171283564644300575445127480999645610805741698) = (50981441547525584133468257546689282348261543594765931378230612051975835808116, 7248439488934910095956476949677163790782772639692102552871205124360617872667, 22715797146704064779119496123894101682628304506304797197098413973832712684906, 43600629780754964192040600478465474535999928711661890238631867124154666887007) := rfl
private theorem vec1_c31 : montLadderRun vec1U rfc7748Vec1Scalar 0 8 (50981441547525584133468257546689282348261543594765931378230612051975835808116, 7248439488934910095956476949677163790782772639692102552871205124360617872667, 22715797146704064779119496123894101682628304506304797197098413973832712684906, 43600629780754964192040600478465474535999928711661890238631867124154666887007) = (vec1X2, vec1Z2, vec1X3, vec1Z3) := rfl

private theorem vec1_ladder_eq : montLadder (evalBytes32 (maskTopBit32 rfc7748Vec1Point)) rfc7748Vec1Scalar = (vec1X2, vec1Z2, vec1X3, vec1Z3) := by
  unfold montLadder
  rw [vec1_u_eq]
  rw [show (255 : Nat) = 248 + 7 from rfl, montLadderLoop_chunk, vec1_c0]
  rw [show (248 : Nat) = 240 + 8 from rfl, montLadderLoop_chunk, vec1_c1]
  rw [show (240 : Nat) = 232 + 8 from rfl, montLadderLoop_chunk, vec1_c2]
  rw [show (232 : Nat) = 224 + 8 from rfl, montLadderLoop_chunk, vec1_c3]
  rw [show (224 : Nat) = 216 + 8 from rfl, montLadderLoop_chunk, vec1_c4]
  rw [show (216 : Nat) = 208 + 8 from rfl, montLadderLoop_chunk, vec1_c5]
  rw [show (208 : Nat) = 200 + 8 from rfl, montLadderLoop_chunk, vec1_c6]
  rw [show (200 : Nat) = 192 + 8 from rfl, montLadderLoop_chunk, vec1_c7]
  rw [show (192 : Nat) = 184 + 8 from rfl, montLadderLoop_chunk, vec1_c8]
  rw [show (184 : Nat) = 176 + 8 from rfl, montLadderLoop_chunk, vec1_c9]
  rw [show (176 : Nat) = 168 + 8 from rfl, montLadderLoop_chunk, vec1_c10]
  rw [show (168 : Nat) = 160 + 8 from rfl, montLadderLoop_chunk, vec1_c11]
  rw [show (160 : Nat) = 152 + 8 from rfl, montLadderLoop_chunk, vec1_c12]
  rw [show (152 : Nat) = 144 + 8 from rfl, montLadderLoop_chunk, vec1_c13]
  rw [show (144 : Nat) = 136 + 8 from rfl, montLadderLoop_chunk, vec1_c14]
  rw [show (136 : Nat) = 128 + 8 from rfl, montLadderLoop_chunk, vec1_c15]
  rw [show (128 : Nat) = 120 + 8 from rfl, montLadderLoop_chunk, vec1_c16]
  rw [show (120 : Nat) = 112 + 8 from rfl, montLadderLoop_chunk, vec1_c17]
  rw [show (112 : Nat) = 104 + 8 from rfl, montLadderLoop_chunk, vec1_c18]
  rw [show (104 : Nat) = 96 + 8 from rfl, montLadderLoop_chunk, vec1_c19]
  rw [show (96 : Nat) = 88 + 8 from rfl, montLadderLoop_chunk, vec1_c20]
  rw [show (88 : Nat) = 80 + 8 from rfl, montLadderLoop_chunk, vec1_c21]
  rw [show (80 : Nat) = 72 + 8 from rfl, montLadderLoop_chunk, vec1_c22]
  rw [show (72 : Nat) = 64 + 8 from rfl, montLadderLoop_chunk, vec1_c23]
  rw [show (64 : Nat) = 56 + 8 from rfl, montLadderLoop_chunk, vec1_c24]
  rw [show (56 : Nat) = 48 + 8 from rfl, montLadderLoop_chunk, vec1_c25]
  rw [show (48 : Nat) = 40 + 8 from rfl, montLadderLoop_chunk, vec1_c26]
  rw [show (40 : Nat) = 32 + 8 from rfl, montLadderLoop_chunk, vec1_c27]
  rw [show (32 : Nat) = 24 + 8 from rfl, montLadderLoop_chunk, vec1_c28]
  rw [show (24 : Nat) = 16 + 8 from rfl, montLadderLoop_chunk, vec1_c29]
  rw [show (16 : Nat) = 8 + 8 from rfl, montLadderLoop_chunk, vec1_c30]
  rw [show (8 : Nat) = 0 + 8 from rfl, montLadderLoop_chunk, vec1_c31]
  rfl

private theorem vec1_e0 : powModRun 16 (1913421194926468280838932077950181047858614286606652195677699455974229136423, 28948022309329048855892746252171976963317496166410141009864396001978282409974, 1) = (31214595297503732798242820746093462534722683187006555901644328687151900136603, 441711766194596082395824375185729628956870974218904739530401550323154943, 44619975107107642562980673513535892442794709854670136716323597726193490601269) := rfl
private theorem vec1_e1 : powModRun 16 (31214595297503732798242820746093462534722683187006555901644328687151900136603, 441711766194596082395824375185729628956870974218904739530401550323154943, 44619975107107642562980673513535892442794709854670136716323597726193490601269) = (1996328471388186193422235996582753949457183580129589213417131480378023768558, 6739986666787659948666753771754907668409286105635143120275902562303, 54185234963587798645266974887813211366382459167277687456592101918735658527710) := rfl
private theorem vec1_e2 : powModRun 16 (1996328471388186193422235996582753949457183580129589213417131480378023768558, 6739986666787659948666753771754907668409286105635143120275902562303, 54185234963587798645266974887813211366382459167277687456592101918735658527710) = (30340552086715673593065742306524166118883792264975886728104634809712360230970, 102844034832575377634685573909834406561420991602098741459288063, 19540973243539481111920127621104609308655376275527107394635359649348894619396) := rfl
private theorem vec1_e3 : powModRun 16 (30340552086715673593065742306524166118883792264975886728104634809712360230970, 102844034832575377634685573909834406561420991602098741459288063, 19540973243539481111920127621104609308655376275527107394635359649348894619396) = (39793250034581073617481661114286091404898135317015635406735476171368638631249, 1569275433846670190958947355801916604025588861116008628223, 17555966685559918357404007454707181629269047414233739093124160958876206135566) := rfl
private theorem vec1_e4 : powModRun 16 (39793250034581073617481661114286091404898135317015635406735476171368638631249, 1569275433846670190958947355801916604025588861116008628223, 17555966685559918357404007454707181629269047414233739093124160958876206135566) = (20835987025031718687838821434776930685207092588634241430131696715633979907405, 23945242826029513411849172299223580994042798784118783, 57091545260884155695251361510724906182484142813771202325447394004039950998973) := rfl
private theorem vec1_e5 : powModRun 16 (20835987025031718687838821434776930685207092588634241430131696715633979907405, 23945242826029513411849172299223580994042798784118783, 57091545260884155695251361510724906182484142813771202325447394004039950998973) = (48336937178868171363668338643847092413289937765730873060526715608955495235245, 365375409332725729550921208179070754913983135743, 11747137010759144294009304029573221755435804167931932029803334797594995993843) := rfl
private theorem vec1_e6 : powModRun 16 (48336937178868171363668338643847092413289937765730873060526715608955495235245, 365375409332725729550921208179070754913983135743, 11747137010759144294009304029573221755435804167931932029803334797594995993843) = (6280754762754981720939286936653656228749185834375164926313433075104353350988, 5575186299632655785383929568162090376495103, 15854594406788894071116315699702206591553125755289379938247619539246226068218) := rfl
private theorem vec1_e7 : powModRun 16 (6280754762754981720939286936653656228749185834375164926313433075104353350988, 5575186299632655785383929568162090376495103, 15854594406788894071116315699702206591553125755289379938247619539246226068218) = (19651092055080914310374513952015440767234547951887785363780419621602935861057, 85070591730234615865843651857942052863, 52374332171514760678914568209699302154901527553186026412752545930090977239518) := rfl
private theorem vec1_e8 : powModRun 16 (19651092055080914310374513952015440767234547951887785363780419621602935861057, 85070591730234615865843651857942052863, 52374332171514760678914568209699302154901527553186026412752545930090977239518) = (31122671648412726816785337505008753518656767302133089647326925843317944058147, 1298074214633706907132624082305023, 51678324494640925438076238036621964214120289892828585502493130440347852819120) := rfl
private theorem vec1_e9 : powModRun 16 (31122671648412726816785337505008753518656767302133089647326925843317944058147, 1298074214633706907132624082305023, 51678324494640925438076238036621964214120289892828585502493130440347852819120) = (47533807491910726948002342606144866684936510376132506984514908144358954661182, 19807040628566084398385987583, 5267262741875614198919722493170788662294603037823427089004080915807134656341) := rfl
private theorem vec1_e10 : powModRun 16 (47533807491910726948002342606144866684936510376132506984514908144358954661182, 19807040628566084398385987583, 5267262741875614198919722493170788662294603037823427089004080915807134656341) = (54349240051502710880882309048301752296436909941328048753783704771466226903602, 302231454903657293676543, 38340119210306444008590101089226220212549833572731298637866999601371442384058) := rfl
private theorem vec1_e11 : powModRun 16 (54349240051502710880882309048301752296436909941328048753783704771466226903602, 302231454903657293676543, 38340119210306444008590101089226220212549833572731298637866999601371442384058) = (31277302864352353613099887961497897140959656603010345726505038535241641915938, 4611686018427387903, 33844349703772151214673832452507167631613997564299729974405141777965274329451) := rfl
private theorem vec1_e12 : powModRun 16 (31277302864352353613099887961497897140959656603010345726505038535241641915938, 4611686018427387903, 33844349703772151214673832452507167631613997564299729974405141777965274329451) = (22293826780031335992846785326827846668533952467464097057345293337718418188344, 70368744177663, 15258451641030972167614276831508231965842477020247241356145682099896072958550) := rfl
private theorem vec1_e13 : powModRun 16 (22293826780031335992846785326827846668533952467464097057345293337718418188344, 70368744177663, 15258451641030972167614276831508231965842477020247241356145682099896072958550) = (196076230181421720662042489159284020717611601084415545051047946725408837258, 1073741823, 4157113975045397254963185231826128899827679906251889096247313511733061911683) := rfl
private theorem vec1_e14 : powModRun 16 (196076230181421720662042489159284020717611601084415545051047946725408837258, 1073741823, 4157113975045397254963185231826128899827679906251889096247313511733061911683) = (48288170301577467360612963299628429800495240175815484095133496254356810526372, 16383, 21668732142957484219950035718977566406288125662180741476240327030257066984778) := rfl
private theorem vec1_e15 : powModRun 16 (48288170301577467360612963299628429800495240175815484095133496254356810526372, 16383, 21668732142957484219950035718977566406288125662180741476240327030257066984778) = (52924793727417256908227775365179247016763404005912533326345737524456549034967, 0, 1) := rfl

private theorem vec1_z2_euler : eulerNonZeroP25519 vec1Z2 := by
  left
  have hpow : powModP25519 vec1Z2 ((p25519 - 1) / 2) = 1 := by
    unfold powModP25519
    rw [show vec1Z2 % p25519 = 1913421194926468280838932077950181047858614286606652195677699455974229136423 from rfl, show (p25519 - 1) / 2 = 28948022309329048855892746252171976963317496166410141009864396001978282409974 from rfl]
    rw [show (256 : Nat) = 240 + 16 from rfl, powModP25519Aux_chunk, vec1_e0]
    rw [show (240 : Nat) = 224 + 16 from rfl, powModP25519Aux_chunk, vec1_e1]
    rw [show (224 : Nat) = 208 + 16 from rfl, powModP25519Aux_chunk, vec1_e2]
    rw [show (208 : Nat) = 192 + 16 from rfl, powModP25519Aux_chunk, vec1_e3]
    rw [show (192 : Nat) = 176 + 16 from rfl, powModP25519Aux_chunk, vec1_e4]
    rw [show (176 : Nat) = 160 + 16 from rfl, powModP25519Aux_chunk, vec1_e5]
    rw [show (160 : Nat) = 144 + 16 from rfl, powModP25519Aux_chunk, vec1_e6]
    rw [show (144 : Nat) = 128 + 16 from rfl, powModP25519Aux_chunk, vec1_e7]
    rw [show (128 : Nat) = 112 + 16 from rfl, powModP25519Aux_chunk, vec1_e8]
    rw [show (112 : Nat) = 96 + 16 from rfl, powModP25519Aux_chunk, vec1_e9]
    rw [show (96 : Nat) = 80 + 16 from rfl, powModP25519Aux_chunk, vec1_e10]
    rw [show (80 : Nat) = 64 + 16 from rfl, powModP25519Aux_chunk, vec1_e11]
    rw [show (64 : Nat) = 48 + 16 from rfl, powModP25519Aux_chunk, vec1_e12]
    rw [show (48 : Nat) = 32 + 16 from rfl, powModP25519Aux_chunk, vec1_e13]
    rw [show (32 : Nat) = 16 + 16 from rfl, powModP25519Aux_chunk, vec1_e14]
    rw [show (16 : Nat) = 0 + 16 from rfl, powModP25519Aux_chunk, vec1_e15]
    rfl
  have hlt : (p25519 - 1) / 2 < 2 ^ 256 := by unfold p25519; decide
  rw [← powModP25519_eq_pow vec1Z2 ((p25519 - 1) / 2) hlt, hpow]
  unfold p25519; decide

private theorem vec1_affine_check : (rfc7748Vec1Expected * vec1Z2) % p25519 = vec1X2 % p25519 := rfl
private theorem vec1_exp_lt : rfc7748Vec1Expected < p25519 := by unfold rfc7748Vec1Expected rfc7748Vec1ExpectedArr arrToBytes32 evalBytes32 evalBytes32Aux p25519; decide

private theorem vec1_ladder_x2 : (montLadder (evalBytes32 (maskTopBit32 rfc7748Vec1Point)) rfc7748Vec1Scalar).1 = vec1X2 :=
  congrArg (fun t => t.1) vec1_ladder_eq

private theorem vec1_ladder_z2 : (montLadder (evalBytes32 (maskTopBit32 rfc7748Vec1Point)) rfc7748Vec1Scalar).2.1 = vec1Z2 :=
  congrArg (fun t => t.2.1) vec1_ladder_eq

private theorem affine_eq_of_euler (obs exp x z : Nat)
    (heuler : eulerNonZeroP25519 z)
    (hmul : (obs * z) % p25519 = x % p25519)
    (haff : (exp * z) % p25519 = x % p25519)
    (hobsLt : obs < p25519)
    (hexpLt : exp < p25519) :
    obs = exp := by
  have hfermat : (z ^ (p25519 - 1)) % p25519 = 1 := by
    have heq : p25519 - 1 = (p25519 - 1) / 2 + (p25519 - 1) / 2 := by
      unfold p25519
      have h1 : 2 ^ 255 = 2 * 2 ^ 254 := by rw [show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.pow_add]
      omega
    rw [heq, Nat.pow_add, Nat.mul_mod]
    rcases heuler with h1 | hm1
    · rw [h1]; decide
    · rw [hm1]; exact pred_sq_mod p25519 (by unfold p25519; decide)
  have hmul_inv : (z * (z ^ (p25519 - 2))) % p25519 = 1 % p25519 := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one,
      show p25519 - 2 + 1 = p25519 - 1 by unfold p25519; have : 2 ^ 5 ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by decide); omega,
      hfermat, Nat.mod_eq_of_lt (by unfold p25519; decide)]
  have cancel : ∀ a, a < p25519 → (a * z) % p25519 = x % p25519 → a = (x * (z ^ (p25519 - 2))) % p25519 := by
    intro a ha hma
    calc a
        = a % p25519 := (Nat.mod_eq_of_lt ha).symm
      _ = (a * 1) % p25519 := by rw [Nat.mul_one]
      _ = (a * (z * z ^ (p25519 - 2))) % p25519 := mod_mul_congr rfl hmul_inv.symm
      _ = ((a * z) * z ^ (p25519 - 2)) % p25519 := by rw [Nat.mul_assoc]
      _ = (x * z ^ (p25519 - 2)) % p25519 := mod_mul_congr hma rfl
  exact (cancel obs hobsLt hmul).trans (cancel exp hexpLt haff).symm

/-- RFC 7748 §5.2 Test Vector 1 verified end-to-end through unmodified official Odin `core:crypto/x25519._scalarmult`. -/
theorem x25519_rfc7748_vector1_spec (h : SepHeap) (stackBase : AllocId)
    (out scalar point : Ptr)
    (hsf : stackFresh h stackBase 16)
    (hout : bytes32Alloc h out)
    (hscalar : bytes32At h scalar rfc7748Vec1Scalar)
    (hpoint_alloc : bytes32Alloc h point) (hpoint : bytes32At h point rfc7748Vec1Point) :
    ∃ h', _scalarmult h stackBase out scalar point = .ok h' ∧
      bytes32Alloc h' out ∧
      stackFresh h' stackBase 16 ∧
      (∀ k ≠ out.alloc, h' k = h k) ∧
      ∃ obs : Fin 32 → U8, bytes32At h' out obs ∧
        evalBytes32 obs = rfc7748Vec1Expected := by
  obtain ⟨h', hrun, hout', hsf', hfr, obs, hobsAt, hobsLt, _, heuler_imp⟩ :=
    x25519_scalarmult_spec h stackBase out scalar point rfc7748Vec1Scalar rfc7748Vec1Point hsf hout hscalar hpoint_alloc hpoint
  rw [vec1_ladder_x2, vec1_ladder_z2] at heuler_imp
  obtain ⟨hmul_obs, _⟩ := heuler_imp vec1_z2_euler
  exact ⟨h', hrun, hout', hsf', hfr, obs, hobsAt,
    affine_eq_of_euler (evalBytes32 obs) rfc7748Vec1Expected vec1X2 vec1Z2 vec1_z2_euler hmul_obs vec1_affine_check hobsLt vec1_exp_lt⟩

end CryptoVerified.X25519Proof
