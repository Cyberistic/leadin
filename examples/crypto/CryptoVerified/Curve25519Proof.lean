import CryptoVerified.Curve25519Captured
import CryptoVerified.Curve25519Spec

namespace CryptoVerified.Curve25519Proof

open LeadinTrusted
open CryptoVerified.Curve25519Captured
open CryptoVerified.Curve25519Spec

private theorem bind_ok_eq {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

private theorem result_bind_pure {α : Type} (x : Result α) : (x >>= pure) = x := by
  cases x <;> rfl

private theorem u64Shr_lt {a b : U64} (hb : b.toNat < 64) :
    u64Shr a b = .ok (a >>> b) := by
  unfold u64Shr
  have hn : ¬ (b.toNat ≥ 64) := by omega
  simp [hn]

private theorem u64Shl_lt {a b : U64} (hb : b.toNat < 64) :
    u64Shl a b = .ok (a <<< b) := by
  unfold u64Shl
  have hn : ¬ (b.toNat ≥ 64) := by omega
  simp [hn]

private theorem u64Shr_51 (a : U64) : u64Shr a (51 : U64) = .ok (a >>> (51 : U64)) :=
  u64Shr_lt (by decide)

private theorem u64Shl_13 (a : U64) : u64Shl a (13 : U64) = .ok (a <<< (13 : U64)) :=
  u64Shl_lt (by decide)

private theorem u64Shr_8 (a : U64) : u64Shr a (8 : U64) = .ok (a >>> (8 : U64)) :=
  u64Shr_lt (by decide)

private theorem i64Shr_lt {a b : I64} (hb0 : 0 ≤ b.toInt) (hb1 : b.toInt < 64) :
    i64Shr a b = .ok (a >>> Int64.ofInt b.toInt) := by
  unfold i64Shr
  have hn : ¬ (b.toInt < 0 ∨ b.toInt ≥ 64) := by omega
  simp [hn]

private theorem u8ToU64_toNat (x : U8) : (u8ToU64 x).toNat = x.toNat := by
  unfold u8ToU64
  rw [UInt8.toNat_toUInt64]

private theorem u64ToU8_toNat (x : U64) : (u64ToU8 x).toNat = x.toNat % 256 := by
  unfold u64ToU8
  rw [UInt64.toNat_toUInt8]

private theorem u64_add_toNat (x y : U64) :
    (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 64 :=
  UInt64.toNat_add x y

private theorem u64_sub_toNat (x y : U64) (hle : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat :=
  UInt64.toNat_sub_of_le x y (UInt64.le_iff_toNat_le.mpr hle)

private theorem u64_mul_toNat (x y : U64) :
    (x * y).toNat = (x.toNat * y.toNat) % 2 ^ 64 :=
  UInt64.toNat_mul x y

private theorem u64_and_mask51 (x : U64) :
    (x &&& (2251799813685247 : U64)).toNat = x.toNat % 2 ^ 51 := by
  have hm : (2251799813685247 : U64).toNat = 2 ^ 51 - 1 := by decide
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_shr_nat (x : U64) (s : Nat) (hs : s < 64) :
    (x >>> UInt64.ofNat s).toNat = x.toNat / 2 ^ s := by
  rw [UInt64.toNat_shiftRight]
  have h1 : (UInt64.ofNat s).toNat = s := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : s % 64 = s := Nat.mod_eq_of_lt hs
  rw [h1, h2, Nat.shiftRight_eq_div_pow]

private theorem u64_shl_nat (x : U64) (s : Nat) (hs : s < 64) :
    (x <<< UInt64.ofNat s).toNat = (x.toNat * 2 ^ s) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft]
  have h1 : (UInt64.ofNat s).toNat = s := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : s % 64 = s := Nat.mod_eq_of_lt hs
  rw [h1, h2, Nat.shiftLeft_eq]

private theorem u64_shr51 (x : U64) :
    (x >>> (51 : U64)).toNat = x.toNat / 2 ^ 51 :=
  u64_shr_nat x 51 (by decide)

private theorem u64_shr8 (x : U64) :
    (x >>> (8 : U64)).toNat = x.toNat / 256 :=
  u64_shr_nat x 8 (by decide)

private theorem u64ToU8_and_255 (x : U64) :
    (u64ToU8 x &&& (255 : U8)).toNat = x.toNat % 256 := by
  have h255 : (255 : U8).toNat = 2 ^ 8 - 1 := rfl
  rw [UInt8.toNat_and, u64ToU8_toNat, h255, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem u64ToU8_add_shr8 (w : U64) :
    (u64ToU8 w &&& (255 : U8)).toNat + (w >>> (8 : U64)).toNat * 256 = w.toNat := by
  rw [u64ToU8_and_255, u64_shr8]
  omega

/-! ## Reusable SepHeap array helpers -/

private theorem ptrAdd_zero_mul8 (p : Ptr) (hp : p.offset = 0) (k : Nat) (hk : k < 5) :
    ptrAdd p (Int64.ofInt ((Int64.ofInt (k : Int)).toInt * 8)) =
      .ok { alloc := p.alloc, offset := Int64.ofInt (↑(k * 8) : Int) } := by
  have hkI : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hp0 : p.offset.toInt = 0 := by rw [hp]; rfl
  have hm : (Int64.ofInt ((Int64.ofInt (k : Int)).toInt * 8)).toInt = ((k * 8 : Nat) : Int) := by
    rw [hkI]
    exact int64_toInt_ofInt_of_range (by omega) (by omega)
  have hlo : i64MinInt ≤ p.offset.toInt + (Int64.ofInt ((Int64.ofInt (k : Int)).toInt * 8)).toInt := by
    unfold i64MinInt; omega
  have hhi : p.offset.toInt + (Int64.ofInt ((Int64.ofInt (k : Int)).toInt * 8)).toInt ≤ i64MaxInt := by
    unfold i64MaxInt; omega
  rw [ptrAdd_of_in_range hlo hhi, hp0, hm, Int.zero_add]

private theorem ptrAdd_zero_byte (p : Ptr) (hp : p.offset = 0) (k : Nat) (hk : k < 32) :
    ptrAdd p (Int64.ofInt (k : Int)) = .ok { alloc := p.alloc, offset := Int64.ofInt (k : Int) } := by
  have hp0 : p.offset.toInt = 0 := by rw [hp]; rfl
  have hkI : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hlo : i64MinInt ≤ p.offset.toInt + (Int64.ofInt (k : Int)).toInt := by
    unfold i64MinInt; omega
  have hhi : p.offset.toInt + (Int64.ofInt (k : Int)).toInt ≤ i64MaxInt := by
    unfold i64MaxInt; omega
  rw [ptrAdd_of_in_range hlo hhi, hp0, hkI, Int.zero_add]

private theorem writeArrU64LE_step {h : SepHeap} {p : Ptr} {blk : Block} {k : Nat} {v : U64}
    (hp : p.offset = 0) (hl : h p.alloc = some blk) (hb : 40 ≤ blk.size) (hk : k < 5) :
    ∃ h' blk', writeArrU64LE h p 5 (Int64.ofInt (k : Int)) v = .ok h' ∧
      h' p.alloc = some blk' ∧ blk'.size = blk.size ∧
      (∀ a ≠ p.alloc, h' a = h a) ∧
      (∀ i < 5, i ≠ k → readArrU64LE h' p 5 (Int64.ofInt (i : Int)) = readArrU64LE h p 5 (Int64.ofInt (i : Int))) ∧
      readArrU64LE h' p 5 (Int64.ofInt (k : Int)) = .ok v := by
  let q : Ptr := { alloc := p.alloc, offset := Int64.ofInt (↑(k * 8) : Int) }
  have hqi : q.offset.toInt = ((k * 8 : Nat) : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hqnat : q.offset.toInt.toNat = k * 8 := by omega
  have hki : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  have hpa : ptrAdd p (Int64.ofInt ((Int64.ofInt (k : Int)).toInt * 8)) = .ok q :=
    ptrAdd_zero_mul8 p hp k hk
  have hw := writeU64LE_of_lookup (h := h) (p := q) (blk := blk) (v := v) hl (by omega) (by omega)
  let blk' : Block := writeU64Block blk (k * 8) v
  let h' : SepHeap := fun a => if a = p.alloc then some blk' else h a
  refine ⟨h', blk', ?_, ?_, writeU64Block_size blk (k * 8) v, ?_, ?_, ?_⟩
  · unfold writeArrU64LE
    rw [ite_eq_right (by intro htr; rw [hki] at htr; simp at htr; omega)]
    rw [hpa, bind_ok_eq]
    simpa only [hqnat] using hw
  · simp [h']
  · intro a ha
    simp [h', ha]
  · intro i hi hne
    have hii : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    let qi : Ptr := { alloc := p.alloc, offset := Int64.ofInt (↑(i * 8) : Int) }
    have hqii : qi.offset.toInt = ((i * 8 : Nat) : Int) :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    have hqinat : qi.offset.toInt.toNat = i * 8 := by omega
    have hpai : ptrAdd p (Int64.ofInt ((Int64.ofInt (i : Int)).toInt * 8)) = .ok qi :=
      ptrAdd_zero_mul8 p hp i hi
    have hri1 : readU64LE h' qi = .ok (packU64LE (blk'[i * 8]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[i * 8 + 1]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[i * 8 + 2]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[i * 8 + 3]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[i * 8 + 4]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[i * 8 + 5]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[i * 8 + 6]'(by simp [blk', writeU64Block_size]; omega))
        (blk'[i * 8 + 7]'(by simp [blk', writeU64Block_size]; omega))) := by
      simpa only [hqinat] using
        readU64LE_of_lookup (h := h') (p := qi) (blk := blk') (by dsimp [qi]; simp [h']) (by omega)
          (by simp only [blk', writeU64Block_size]; omega)
    have hri0 : readU64LE h qi = .ok (packU64LE (blk[i * 8]'(by omega))
        (blk[i * 8 + 1]'(by omega)) (blk[i * 8 + 2]'(by omega)) (blk[i * 8 + 3]'(by omega))
        (blk[i * 8 + 4]'(by omega)) (blk[i * 8 + 5]'(by omega)) (blk[i * 8 + 6]'(by omega))
        (blk[i * 8 + 7]'(by omega))) := by
      simpa only [hqinat] using readU64LE_of_lookup (h := h) (p := qi) (blk := blk) hl (by omega) (by omega)
    unfold readArrU64LE
    rw [ite_eq_right (by intro htr; rw [hii] at htr; simp at htr; omega)]
    rw [ite_eq_right (by intro htr; rw [hii] at htr; simp at htr; omega)]
    simp only [hpai, bind_ok_eq, hri1, hri0]
    congr 2 <;> exact writeU64Block_getElem_outside (by omega) (by omega)
  · unfold readArrU64LE
    have hr : readU64LE h' q = .ok (packU64LE (blk'[k * 8]'(by simp [blk', writeU64Block_size]; omega))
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
    have hc (j : Nat) (hj : j < 8) :
        blk'[k * 8 + j]'(by simp only [blk', writeU64Block_size]; omega) = unpackU64LEByte v j :=
      writeU64Block_getElem_in_range hj (by omega)
    have hc0 : blk'[k * 8]'(by simp only [blk', writeU64Block_size]; omega) = unpackU64LEByte v 0 :=
      hc 0 (by omega)
    rw [hc0, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega),
        hc 4 (by omega), hc 5 (by omega), hc 6 (by omega), hc 7 (by omega)]
    exact packU64LE_unpackU64LEByte v

private def writeFeLimbs (h : SepHeap) (p : Ptr) (v0 v1 v2 v3 v4 : U64) : Result SepHeap := do
  let h ← writeArrU64LE h p 5 (0 : I64) v0
  let h ← writeArrU64LE h p 5 (1 : I64) v1
  let h ← writeArrU64LE h p 5 (2 : I64) v2
  let h ← writeArrU64LE h p 5 (3 : I64) v3
  let h ← writeArrU64LE h p 5 (4 : I64) v4
  pure h

private theorem writeFeLimbs_spec {h : SepHeap} {p : Ptr} (hp : feAlloc h p) (v0 v1 v2 v3 v4 : U64) :
    ∃ h', writeFeLimbs h p v0 v1 v2 v3 v4 = .ok h' ∧
      feAlloc h' p ∧ feAt h' p v0 v1 v2 v3 v4 ∧ (∀ k ≠ p.alloc, h' k = h k) := by
  rcases hp with ⟨hp0, blk, hlk, hsz⟩
  obtain ⟨h1, blk1, hw0, hl1, hs1, hfr1, hoth1, hself1⟩ := writeArrU64LE_step (k := 0) (v := v0) hp0 hlk hsz (by decide)
  obtain ⟨h2, blk2, hw1, hl2, hs2, hfr2, hoth2, hself2⟩ := writeArrU64LE_step (k := 1) (v := v1) hp0 hl1 (by omega) (by decide)
  obtain ⟨h3, blk3, hw2, hl3, hs3, hfr3, hoth3, hself3⟩ := writeArrU64LE_step (k := 2) (v := v2) hp0 hl2 (by omega) (by decide)
  obtain ⟨h4, blk4, hw3, hl4, hs4, hfr4, hoth4, hself4⟩ := writeArrU64LE_step (k := 3) (v := v3) hp0 hl3 (by omega) (by decide)
  obtain ⟨h5, blk5, hw4, hl5, hs5, hfr5, hoth5, hself5⟩ := writeArrU64LE_step (k := 4) (v := v4) hp0 hl4 (by omega) (by decide)
  have h0_eq : (0 : I64) = Int64.ofInt ((0 : Nat) : Int) := rfl
  have h1_eq : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := rfl
  have h2_eq : (2 : I64) = Int64.ofInt ((2 : Nat) : Int) := rfl
  have h3_eq : (3 : I64) = Int64.ofInt ((3 : Nat) : Int) := rfl
  have h4_eq : (4 : I64) = Int64.ofInt ((4 : Nat) : Int) := rfl
  refine ⟨h5, ?_, ⟨hp0, blk5, hl5, by omega⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold writeFeLimbs
    rw [h0_eq, hw0, bind_ok_eq, h1_eq, hw1, bind_ok_eq, h2_eq, hw2, bind_ok_eq,
        h3_eq, hw3, bind_ok_eq, h4_eq, hw4]
  · rw [h0_eq, hoth5 0 (by decide) (by decide), hoth4 0 (by decide) (by decide),
        hoth3 0 (by decide) (by decide), hoth2 0 (by decide) (by decide), hself1]
  · rw [h1_eq, hoth5 1 (by decide) (by decide), hoth4 1 (by decide) (by decide),
        hoth3 1 (by decide) (by decide), hself2]
  · rw [h2_eq, hoth5 2 (by decide) (by decide), hoth4 2 (by decide) (by decide), hself3]
  · rw [h3_eq, hoth5 3 (by decide) (by decide), hself4]
  · rw [h4_eq]; exact hself5
  · intro k hk
    rw [hfr5 k hk, hfr4 k hk, hfr3 k hk, hfr2 k hk, hfr1 k hk]

private theorem writeArrByte_step {h : SepHeap} {p : Ptr} {blk : Block} {k : Nat} {v : U8}
    (hp : p.offset = 0) (hl : h p.alloc = some blk) (hb : 32 ≤ blk.size) (hk : k < 32) :
    ∃ h' blk', writeArrByte h p 32 (Int64.ofInt (k : Int)) v = .ok h' ∧
      h' p.alloc = some blk' ∧ blk'.size = blk.size ∧
      (∀ a ≠ p.alloc, h' a = h a) ∧
      (∀ i < 32, i ≠ k → readArrByte h' p 32 (Int64.ofInt (i : Int)) = readArrByte h p 32 (Int64.ofInt (i : Int))) ∧
      readArrByte h' p 32 (Int64.ofInt (k : Int)) = .ok v := by
  let q : Ptr := { alloc := p.alloc, offset := Int64.ofInt (k : Int) }
  have hqi : q.offset.toInt = (k : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
  have hqnat : q.offset.toInt.toNat = k := by omega
  have hpa : ptrAdd p (Int64.ofInt (k : Int)) = .ok q := ptrAdd_zero_byte p hp k hk
  have hw := writeByte_of_lookup (h := h) (p := q) (blk := blk) (v := v) hl (by omega) (by omega)
  let blk' : Block := blk.set k v (by omega)
  let h' : SepHeap := fun a => if a = p.alloc then some blk' else h a
  refine ⟨h', blk', ?_, ?_, Array.size_set _, ?_, ?_, ?_⟩
  · unfold writeArrByte
    rw [ite_eq_right (by intro htr; change (_ = true) at htr; rw [show (Int64.ofInt (k : Int)).toInt = (k : Int) from hqi] at htr; simp at htr; omega)]
    rw [hpa, bind_ok_eq]
    simpa only [hqnat] using hw
  · simp [h']
  · intro a ha
    simp [h', ha]
  · intro i hi hne
    have hii : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    let qi : Ptr := { alloc := p.alloc, offset := Int64.ofInt (i : Int) }
    have hqii : qi.offset.toInt = (i : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
    have hqinat : qi.offset.toInt.toNat = i := by omega
    have hpai : ptrAdd p (Int64.ofInt (i : Int)) = .ok qi := ptrAdd_zero_byte p hp i hi
    have hri1 : readByte h' qi = .ok (blk'[i]'(by simp [blk', Array.size_set]; omega)) := by
      simpa only [hqinat] using readByte_of_lookup (h := h') (p := qi) (blk := blk') (by dsimp [qi]; simp [h'])
        (by omega) (by simp only [blk', Array.size_set]; omega)
    have hri0 : readByte h qi = .ok (blk[i]'(by omega)) := by
      simpa only [hqinat] using readByte_of_lookup (h := h) (p := qi) (blk := blk) hl (by omega) (by omega)
    unfold readArrByte
    rw [ite_eq_right (by intro htr; rw [hii] at htr; simp at htr; omega)]
    rw [ite_eq_right (by intro htr; rw [hii] at htr; simp at htr; omega)]
    simp only [hpai, bind_ok_eq, hri1, hri0]
    congr 1
    exact Array.getElem_set_ne _ _ (by omega)
  · unfold readArrByte
    have hr : readByte h' q = .ok (blk'[k]'(by simp [blk', Array.size_set]; omega)) := by
      simpa only [hqnat] using readByte_of_lookup (h := h') (p := q) (blk := blk') (by dsimp [q]; simp [h'])
        (by omega) (by simp only [blk', Array.size_set]; omega)
    rw [ite_eq_right (by intro htr; change (_ = true) at htr; rw [show (Int64.ofInt (k : Int)).toInt = (k : Int) from hqi] at htr; simp at htr; omega)]
    rw [hpa, bind_ok_eq, hr]
    congr 1
    exact Array.getElem_set_self _

/-! ## Carry/Borrow/Select & 51-bit Field Arithmetic Proofs -/

theorem addcarryx_u51_spec (c : U8) (a b : U64)
    (hc : c.toNat ≤ 1) (ha : a.toNat < 2 ^ 51) (hb : b.toNat < 2 ^ 51) :
    ∃ out1 : U64, ∃ out2 : U8,
      _addcarryx_u51 c a b = .ok (out1, out2) ∧
      out1.toNat < 2 ^ 51 ∧ out2.toNat ≤ 1 ∧
      out1.toNat + out2.toNat * 2 ^ 51 = c.toNat + a.toNat + b.toNat := by
  unfold _addcarryx_u51
  have hsh : u64Shr ((u8ToU64 c + a) + b) (51 : U64) = .ok (((u8ToU64 c + a) + b) >>> (51 : U64)) :=
    u64Shr_lt (by decide)
  simp only [hsh, bind_ok_eq]
  have hsum : ((u8ToU64 c + a) + b).toNat = c.toNat + a.toNat + b.toNat := by
    rw [u64_add_toNat, u64_add_toNat, u8ToU64_toNat]
    have hm1 : (c.toNat + a.toNat) % 2 ^ 64 = c.toNat + a.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hm1]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨((u8ToU64 c + a) + b) &&& (2251799813685247 : U64),
    u64ToU8 (((u8ToU64 c + a) + b) >>> (51 : U64)), rfl, ?_, ?_, ?_⟩
  · rw [u64_and_mask51]; omega
  · rw [u64ToU8_toNat, u64_shr51, hsum]; omega
  · rw [u64_and_mask51, u64ToU8_toNat, u64_shr51, hsum]; omega

private theorem u64ToI64_toInt (x : U64) (hx : x.toNat < 2 ^ 63) :
    (u64ToI64 x).toInt = (x.toNat : Int) := by
  unfold u64ToI64
  change x.toBitVec.toInt = (x.toNat : Int)
  rw [BitVec.toInt_eq_toNat_cond]
  have hn : x.toBitVec.toNat = x.toNat := rfl
  have hlt : 2 * x.toNat < 2 ^ 64 := by omega
  simp [hn, hlt]

private theorem u8ToI64_toInt (x : U8) : (u8ToI64 x).toInt = (x.toNat : Int) := by
  unfold u8ToI64
  change (Int64.ofInt (x.toNat : Int)).toInt = (x.toNat : Int)
  exact int64_toInt_ofInt_of_range (by omega) (by have := UInt8.toNat_lt x; omega)

private theorem i64_toU64_toNat (x : I64) :
    (i64ToU64 x).toNat = (x.toInt % (2 ^ 64 : Int)).toNat := by
  unfold i64ToU64
  change x.toBitVec.toNat = _
  rw [Int64.toInt, BitVec.toInt_eq_toNat_cond]
  have hb : x.toBitVec.toNat < 2 ^ 64 := x.toBitVec.isLt
  by_cases h : 2 * x.toBitVec.toNat < 2 ^ 64
  · simp [h]; omega
  · simp [h]; omega

private theorem i8_neg_toU8_of_i64 (x : I64) (h0 : -(2 ^ 51 : Int) ≤ x.toInt) (h1 : x.toInt < 2 ^ 51) :
    ((0 : U8) - i8ToU8 (i64ToI8 (x >>> (51 : I64)))).toNat = (if x.toInt < 0 then 1 else 0) := by
  have hsh : (x >>> (51 : I64)).toInt = (if x.toInt < 0 then (-1 : Int) else (0 : Int)) := by
    change (x.toBitVec.sshiftRight' ((51 : I64).toBitVec.smod 64)).toInt = _
    rw [show ((51 : I64).toBitVec.smod 64) = (51#64 : BitVec 64) from rfl]
    rw [BitVec.toInt_sshiftRight']
    have hs51 : (51#64 : BitVec 64).toNat = 51 := rfl
    rw [hs51, Int.shiftRight_eq_div_pow]
    by_cases hx : x.toInt < 0 <;> simp [hx] <;> omega
  by_cases hx : x.toInt < 0
  · simp only [hx, ↓reduceIte] at hsh ⊢
    have hxeq : x >>> (51 : I64) = (-1 : I64) := by
      apply Int64.toInt_inj.mp
      exact hsh.trans (by decide)
    rw [hxeq]
    decide
  · simp only [hx, ↓reduceIte] at hsh ⊢
    have hxeq : x >>> (51 : I64) = (0 : I64) := by
      apply Int64.toInt_inj.mp
      exact hsh.trans (by decide)
    rw [hxeq]
    decide

private theorem subborrowx_u51_gen (b : U8) (a y : U64)
    (hb : b.toNat ≤ 1) (ha : a.toNat < 2 ^ 62) (hy : y.toNat < 2 ^ 51)
    (hlo : -(2 ^ 51 : Int) ≤ (a.toNat : Int) - b.toNat - y.toNat)
    (hhi : (a.toNat : Int) - b.toNat - y.toNat < 2 ^ 51) :
    ∃ out1 : U64, ∃ out2 : U8,
      _subborrowx_u51 b a y = .ok (out1, out2) ∧
      out1.toNat < 2 ^ 51 ∧ out2.toNat ≤ 1 ∧
      (out1.toNat : Int) - (out2.toNat : Int) * 2 ^ 51 = (a.toNat : Int) - b.toNat - y.toNat := by
  unfold _subborrowx_u51
  have hsh : i64Shr ((u64ToI64 a - u8ToI64 b) - u64ToI64 y) (51 : I64) =
      .ok (((u64ToI64 a - u8ToI64 b) - u64ToI64 y) >>> Int64.ofInt (51 : I64).toInt) :=
    i64Shr_lt (by decide) (by decide)
  simp only [hsh, bind_ok_eq]
  have haI := u64ToI64_toInt a (Nat.lt_trans ha (by decide))
  have hbI := u8ToI64_toInt b
  have hyI := u64ToI64_toInt y (Nat.lt_trans hy (by decide))
  have hx1 : (u64ToI64 a - u8ToI64 b).toInt = (a.toNat : Int) - b.toNat := by
    rw [Int64.toInt_sub, haI, hbI, Int.bmod_eq_of_le] <;> omega
  have hx : ((u64ToI64 a - u8ToI64 b) - u64ToI64 y).toInt = (a.toNat : Int) - b.toNat - y.toNat := by
    rw [Int64.toInt_sub, hx1, hyI, Int.bmod_eq_of_le] <;> omega
  have h51 : Int64.ofInt (51 : I64).toInt = (51 : I64) := rfl
  rw [h51]
  obtain ⟨x1, hx1_def⟩ : ∃ v : I64, v = (u64ToI64 a - u8ToI64 b) - u64ToI64 y := ⟨_, rfl⟩
  have hx1_val : x1.toInt = (a.toNat : Int) - b.toNat - y.toNat := hx1_def ▸ hx
  have hlo' : -(2 ^ 51 : Int) ≤ x1.toInt := hx1_val ▸ hlo
  have hhi' : x1.toInt < 2 ^ 51 := hx1_val ▸ hhi
  let x3 := i64ToU64 x1 &&& (2251799813685247 : U64)
  let out2 := (0 : U8) - i8ToU8 (i64ToI8 (x1 >>> (51 : I64)))
  refine ⟨x3, out2, by rw [← hx1_def]; rfl, ?_, ?_, ?_⟩
  · dsimp only [x3]; rw [u64_and_mask51]; exact Nat.mod_lt _ (Nat.two_pow_pos 51)
  · have hbr := i8_neg_toU8_of_i64 x1 hlo' hhi'
    dsimp only [out2]; rw [hbr]; split <;> decide
  · have hbr := i8_neg_toU8_of_i64 x1 hlo' hhi'
    have hx3 : x3.toNat = (x1.toInt % (2 ^ 64 : Int)).toNat % 2 ^ 51 := by
      dsimp only [x3]; rw [u64_and_mask51, i64_toU64_toNat]
    change (x3.toNat : Int) - (out2.toNat : Int) * 2 ^ 51 = _
    dsimp only [out2]; rw [hbr, hx3, ← hx1_val]
    have hfin (z : Int) (hz0 : -(2 ^ 51 : Int) ≤ z) (hz1 : z < 2 ^ 51) :
        (((z % (2 ^ 64 : Int)).toNat % 2 ^ 51 : Nat) : Int) -
          ((if z < 0 then 1 else 0 : Nat) : Int) * 2 ^ 51 = z := by
      by_cases hneg : z < 0
      · simp only [hneg, ↓reduceIte]
        have hm1 : z % (2 ^ 64 : Int) = 2 ^ 64 + z := by omega
        have hsub : (2 ^ 64 + z).toNat = (2 ^ 51 + z).toNat + (2 ^ 13 - 1) * 2 ^ 51 := by omega
        rw [hm1, hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [hneg, ↓reduceIte]
        have hm1 : z % (2 ^ 64 : Int) = z := by omega
        rw [hm1, Nat.mod_eq_of_lt (by omega)]; omega
    exact hfin x1.toInt hlo' hhi'

theorem subborrowx_u51_spec (b : U8) (a y : U64)
    (hb : b.toNat ≤ 1) (ha : a.toNat < 2 ^ 51) (hy : y.toNat < 2 ^ 51) :
    ∃ out1 : U64, ∃ out2 : U8,
      _subborrowx_u51 b a y = .ok (out1, out2) ∧
      out1.toNat < 2 ^ 51 ∧ out2.toNat ≤ 1 ∧
      (out1.toNat : Int) - (out2.toNat : Int) * 2 ^ 51 = (a.toNat : Int) - b.toNat - y.toNat :=
  subborrowx_u51_gen b a y hb (Nat.lt_trans ha (by decide)) hy (by omega) (by omega)

theorem fiat_cmovznz_u64_spec (cond : U8) (a b : U64) (hc : cond.toNat ≤ 1) :
    fiat_cmovznz_u64 cond a b = .ok (if cond == 0 then a else b) := by
  unfold fiat_cmovznz_u64
  have hc_cases : cond = 0 ∨ cond = 1 := by
    have : cond.toNat = 0 ∨ cond.toNat = 1 := by omega
    rcases this with h0 | h1
    · left; exact UInt8.toNat_inj.mp h0
    · right; exact UInt8.toNat_inj.mp h1
  rcases hc_cases with rfl | rfl
  · change Result.ok _ = _
    have h0 : ((u8ToU64 (0 : U8) * (18446744073709551615 : U64))) = (0 : U64) := by decide
    simp only [beq_self_eq_true, ↓reduceIte, h0]
    congr 1
    apply UInt64.toNat_inj.mp
    have hmax : (~~~(0 : U64)) = (18446744073709551615 : U64) := by decide
    rw [UInt64.toNat_or, UInt64.zero_and, hmax, UInt64.toNat_and, Nat.and_comm]
    have hmask : (18446744073709551615 : U64).toNat = 2 ^ 64 - 1 := by decide
    have h0' : (0 : U64).toNat = 0 := rfl
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, h0', Nat.zero_or, Nat.mod_eq_of_lt (UInt64.toNat_lt a)]
  · change Result.ok _ = _
    have hc1 : ((1 : U8) == (0 : U8)) = false := by decide
    have h1 : (u8ToU64 (1 : U8) * (18446744073709551615 : U64)) = (18446744073709551615 : U64) := by decide
    have hnot : (~~~(18446744073709551615 : U64)) = (0 : U64) := by decide
    simp only [hc1, Bool.false_eq_true, ↓reduceIte, h1, hnot]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_or, UInt64.zero_and, UInt64.toNat_and, Nat.and_comm]
    have hmask : (18446744073709551615 : U64).toNat = 2 ^ 64 - 1 := by decide
    have h0' : (0 : U64).toNat = 0 := rfl
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, h0', Nat.or_zero, Nat.mod_eq_of_lt (UInt64.toNat_lt b)]

/-! ## Field Operations (Add, Sub, Opp, Carry, CondAssign) -/

private theorem eval51_mod_two_pow_255 (l0 l1 l2 l3 l4 : U64) :
    eval51 l0 l1 l2 l3 l4 = l0.toNat + l1.toNat * 2 ^ 51 + l2.toNat * 2 ^ 102 +
      l3.toNat * 2 ^ 153 + l4.toNat * 2 ^ 204 := rfl

private theorem mul19_u64_toNat (x : U64) (hx : x.toNat < 2 ^ 54) :
    (x * (19 : U64)).toNat = x.toNat * 19 := by
  rw [u64_mul_toNat, show (19 : U64).toNat = 19 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u64_add_eq_nat {x y : U64} (hlt : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [u64_add_toNat]; exact Nat.mod_eq_of_lt hlt

private theorem eval_two_p255 (c0 c1 c2 c3 c4 : Nat) :
    c0 + 4503599627370458 + (c1 + 4503599627370494) * 2 ^ 51 + (c2 + 4503599627370494) * 2 ^ 102 +
      (c3 + 4503599627370494) * 2 ^ 153 + (c4 + 4503599627370494) * 2 ^ 204 =
      c0 + c1 * 2 ^ 51 + c2 * 2 ^ 102 + c3 * 2 ^ 153 + c4 * 2 ^ 204 + 2 * p25519 := by
  unfold p25519
  omega

theorem fe_add_spec (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hb : feAt h arg2 b0 b1 b2 b3 b4)
    (hta : TightBound a0 a1 a2 a3 a4) (htb : TightBound b0 b1 b2 b3 b4) :
    ∃ h', fe_add h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        LooseBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 = eval51 a0 a1 a2 a3 a4 + eval51 b0 b1 b2 b3 b4 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  rcases hta with ⟨ta0, ta1, ta2, ta3, ta4⟩
  rcases htb with ⟨tb0, tb1, tb2, tb3, tb4⟩
  obtain ⟨h', hw, halloc', hat', hfr⟩ :=
    writeFeLimbs_spec hout (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4)
  refine ⟨h', ?_, halloc', hfr, a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4, hat', ?_, ?_⟩
  · unfold fe_add
    simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, bind_ok_eq, result_bind_pure]
    simpa only [writeFeLimbs] using hw
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [u64_add_eq_nat (by omega)] <;> omega
  · unfold eval51
    rw [u64_add_eq_nat (by omega), u64_add_eq_nat (by omega), u64_add_eq_nat (by omega),
        u64_add_eq_nat (by omega), u64_add_eq_nat (by omega)]
    omega

theorem fe_sub_spec (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hb : feAt h arg2 b0 b1 b2 b3 b4)
    (hta : TightBound a0 a1 a2 a3 a4) (htb : TightBound b0 b1 b2 b3 b4) :
    ∃ h', fe_sub h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        LooseBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 + eval51 b0 b1 b2 b3 b4 = eval51 a0 a1 a2 a3 a4 + 2 * p25519 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  rcases hta with ⟨ta0, ta1, ta2, ta3, ta4⟩
  rcases htb with ⟨tb0, tb1, tb2, tb3, tb4⟩
  let r0 := ((4503599627370458 : U64) + a0) - b0
  let r1 := ((4503599627370494 : U64) + a1) - b1
  let r2 := ((4503599627370494 : U64) + a2) - b2
  let r3 := ((4503599627370494 : U64) + a3) - b3
  let r4 := ((4503599627370494 : U64) + a4) - b4
  have hc0 : (4503599627370458 : U64).toNat = 4503599627370458 := by decide
  have hc1 : (4503599627370494 : U64).toNat = 4503599627370494 := by decide
  have hr0 : r0.toNat = 4503599627370458 + a0.toNat - b0.toNat := by
    dsimp only [r0]
    rw [u64_sub_toNat, u64_add_eq_nat, hc0]
    · rw [hc0]; omega
    · rw [u64_add_eq_nat, hc0]; omega; rw [hc0]; omega
  have hr1 : r1.toNat = 4503599627370494 + a1.toNat - b1.toNat := by
    dsimp only [r1]
    rw [u64_sub_toNat, u64_add_eq_nat, hc1]
    · rw [hc1]; omega
    · rw [u64_add_eq_nat, hc1]; omega; rw [hc1]; omega
  have hr2 : r2.toNat = 4503599627370494 + a2.toNat - b2.toNat := by
    dsimp only [r2]
    rw [u64_sub_toNat, u64_add_eq_nat, hc1]
    · rw [hc1]; omega
    · rw [u64_add_eq_nat, hc1]; omega; rw [hc1]; omega
  have hr3 : r3.toNat = 4503599627370494 + a3.toNat - b3.toNat := by
    dsimp only [r3]
    rw [u64_sub_toNat, u64_add_eq_nat, hc1]
    · rw [hc1]; omega
    · rw [u64_add_eq_nat, hc1]; omega; rw [hc1]; omega
  have hr4 : r4.toNat = 4503599627370494 + a4.toNat - b4.toNat := by
    dsimp only [r4]
    rw [u64_sub_toNat, u64_add_eq_nat, hc1]
    · rw [hc1]; omega
    · rw [u64_add_eq_nat, hc1]; omega; rw [hc1]; omega
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFeLimbs_spec hout r0 r1 r2 r3 r4
  refine ⟨h', ?_, halloc', hfr, r0, r1, r2, r3, r4, hat', ?_, ?_⟩
  · unfold fe_sub
    simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, bind_ok_eq, result_bind_pure]
    simpa only [writeFeLimbs] using hw
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · unfold eval51
    rw [hr0, hr1, hr2, hr3, hr4]
    have h2p := eval_two_p255 a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat
    omega

theorem fe_opp_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hta : TightBound a0 a1 a2 a3 a4) :
    ∃ h', fe_opp h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        LooseBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 + eval51 a0 a1 a2 a3 a4 = 2 * p25519 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hta with ⟨ta0, ta1, ta2, ta3, ta4⟩
  let r0 := (4503599627370458 : U64) - a0
  let r1 := (4503599627370494 : U64) - a1
  let r2 := (4503599627370494 : U64) - a2
  let r3 := (4503599627370494 : U64) - a3
  let r4 := (4503599627370494 : U64) - a4
  have hc0 : (4503599627370458 : U64).toNat = 4503599627370458 := by decide
  have hc1 : (4503599627370494 : U64).toNat = 4503599627370494 := by decide
  have hr0 : r0.toNat = 4503599627370458 - a0.toNat := by dsimp only [r0]; rw [u64_sub_toNat, hc0]; omega
  have hr1 : r1.toNat = 4503599627370494 - a1.toNat := by dsimp only [r1]; rw [u64_sub_toNat, hc1]; omega
  have hr2 : r2.toNat = 4503599627370494 - a2.toNat := by dsimp only [r2]; rw [u64_sub_toNat, hc1]; omega
  have hr3 : r3.toNat = 4503599627370494 - a3.toNat := by dsimp only [r3]; rw [u64_sub_toNat, hc1]; omega
  have hr4 : r4.toNat = 4503599627370494 - a4.toNat := by dsimp only [r4]; rw [u64_sub_toNat, hc1]; omega
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFeLimbs_spec hout r0 r1 r2 r3 r4
  refine ⟨h', ?_, halloc', hfr, r0, r1, r2, r3, r4, hat', ?_, ?_⟩
  · unfold fe_opp
    simp only [ha0, ha1, ha2, ha3, ha4, bind_ok_eq, result_bind_pure]
    simpa only [writeFeLimbs] using hw
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · unfold eval51
    rw [hr0, hr1, hr2, hr3, hr4]
    have h2p := eval_two_p255 0 0 0 0 0
    omega

private def carry5 (c0 c1 c2 c3 c4 : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let q0 := c0 / 2 ^ 51
  let r0 := c0 % 2 ^ 51
  let s1 := c1 + q0
  let q1 := s1 / 2 ^ 51
  let r1 := s1 % 2 ^ 51
  let s2 := c2 + q1
  let q2 := s2 / 2 ^ 51
  let r2 := s2 % 2 ^ 51
  let s3 := c3 + q2
  let q3 := s3 / 2 ^ 51
  let r3 := s3 % 2 ^ 51
  let s4 := c4 + q3
  let q4 := s4 / 2 ^ 51
  let r4 := s4 % 2 ^ 51
  let t0 := r0 + q4 * 19
  let qq0 := t0 / 2 ^ 51
  let o0 := t0 % 2 ^ 51
  let t1 := r1 + qq0
  let qq1 := t1 / 2 ^ 51
  let o1 := t1 % 2 ^ 51
  let o2 := r2 + qq1
  (o0, o1, o2, r3, r4, q4)

private theorem carry5_mod_p25519 (c0 c1 c2 c3 c4 : Nat) :
    let (o0, o1, o2, o3, o4, _) := carry5 c0 c1 c2 c3 c4
    (o0 + o1 * 2 ^ 51 + o2 * 2 ^ 102 + o3 * 2 ^ 153 + o4 * 2 ^ 204) % p25519 =
      (c0 + c1 * 2 ^ 51 + c2 * 2 ^ 102 + c3 * 2 ^ 153 + c4 * 2 ^ 204) % p25519 := by
  dsimp only [carry5]
  have hdiv0 : c0 % 2 ^ 51 + (c0 / 2 ^ 51) * 2 ^ 51 = c0 := by omega
  have hdiv1 : (c1 + c0 / 2 ^ 51) % 2 ^ 51 + ((c1 + c0 / 2 ^ 51) / 2 ^ 51) * 2 ^ 51 = c1 + c0 / 2 ^ 51 := by omega
  have hdiv2 : (c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51) % 2 ^ 51 + ((c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) * 2 ^ 51 = c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51 := by omega
  have hdiv3 : (c3 + (c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51 + ((c3 + (c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) * 2 ^ 51 = c3 + (c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 := by omega
  have hdiv4 : (c4 + (c3 + (c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51 + ((c4 + (c3 + (c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) * 2 ^ 51 = c4 + (c3 + (c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 := by omega
  let q4 := (c4 + (c3 + (c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51
  let t0 := c0 % 2 ^ 51 + q4 * 19
  let t1 := (c1 + c0 / 2 ^ 51) % 2 ^ 51 + t0 / 2 ^ 51
  have hdiv5 : t0 % 2 ^ 51 + (t0 / 2 ^ 51) * 2 ^ 51 = t0 := by omega
  have hdiv6 : t1 % 2 ^ 51 + (t1 / 2 ^ 51) * 2 ^ 51 = t1 := by omega
  have hid :
      t0 % 2 ^ 51 + t1 % 2 ^ 51 * 2 ^ 51 +
        ((c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51) % 2 ^ 51 + t1 / 2 ^ 51) * 2 ^ 102 +
        (c3 + (c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51 * 2 ^ 153 +
        (c4 + (c3 + (c2 + (c1 + c0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51 * 2 ^ 204 +
        q4 * p25519 =
      c0 + c1 * 2 ^ 51 + c2 * 2 ^ 102 + c3 * 2 ^ 153 + c4 * 2 ^ 204 := by
    unfold p25519
    omega
  rw [← hid, Nat.add_mul_mod_self_right]

private theorem carry_add_shr51 (x a : U64) (hx : x.toNat < 2 ^ 54) (ha : a.toNat < 2 ^ 53) :
    ((x >>> (51 : U64)) + a).toNat = a.toNat + x.toNat / 2 ^ 51 ∧
    ((x >>> (51 : U64)) + a).toNat < 2 ^ 54 := by
  have h1 : (x >>> (51 : U64)).toNat = x.toNat / 2 ^ 51 := u64_shr51 x
  have hlt : (x >>> (51 : U64)).toNat + a.toNat < 2 ^ 64 := by rw [h1]; omega
  have heq : ((x >>> (51 : U64)) + a).toNat = a.toNat + x.toNat / 2 ^ 51 := by
    rw [u64_add_eq_nat hlt, h1, Nat.add_comm]
  exact ⟨heq, by omega⟩

private theorem carry5_wrap_u64 (q4 r0 r1 r2 : U64)
    (hq4 : q4.toNat < 2 ^ 59) (hr0 : r0.toNat < 2 ^ 51) (hr1 : r1.toNat < 2 ^ 51) (hr2 : r2.toNat < 2 ^ 51) :
    let u0 := r0 + (q4 * (19 : U64))
    let q0' := u0 >>> (51 : U64)
    let o0 := u0 &&& (2251799813685247 : U64)
    let u1 := q0' + r1
    let c1' := u64ToU8 (u1 >>> (51 : U64))
    let o1 := u1 &&& (2251799813685247 : U64)
    let o2 := u8ToU64 c1' + r2
    o0.toNat = (r0.toNat + q4.toNat * 19) % 2 ^ 51 ∧
    o1.toNat = (r1.toNat + (r0.toNat + q4.toNat * 19) / 2 ^ 51) % 2 ^ 51 ∧
    o2.toNat = r2.toNat + (r1.toNat + (r0.toNat + q4.toNat * 19) / 2 ^ 51) / 2 ^ 51 ∧
    o0.toNat < 2 ^ 51 + 2 ^ 30 ∧ o1.toNat < 2 ^ 51 + 2 ^ 30 ∧ o2.toNat < 2 ^ 51 + 2 ^ 30 := by
  have ht : (q4 * (19 : U64)).toNat = q4.toNat * 19 := by
    rw [u64_mul_toNat, show (19 : U64).toNat = 19 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u0, hu0_def⟩ : ∃ v : U64, v = r0 + (q4 * (19 : U64)) := ⟨_, rfl⟩
  have hu0 : u0.toNat = r0.toNat + q4.toNat * 19 := by
    rw [hu0_def, u64_add_eq_nat (by rw [ht]; omega), ht]
  have hu0_div : u0.toNat / 2 ^ 51 < 2 ^ 13 := by rw [hu0]; omega
  obtain ⟨u1, hu1_def⟩ : ∃ v : U64, v = (u0 >>> (51 : U64)) + r1 := ⟨_, rfl⟩
  have hu1 : u1.toNat = r1.toNat + u0.toNat / 2 ^ 51 := by
    rw [hu1_def, u64_add_eq_nat (by rw [u64_shr51]; omega), u64_shr51, Nat.add_comm]
  have hu1_div : u1.toNat / 2 ^ 51 < 2 := by rw [hu1]; omega
  have hc1' : (u8ToU64 (u64ToU8 (u1 >>> (51 : U64)))).toNat = u1.toNat / 2 ^ 51 := by
    rw [u8ToU64_toNat, u64ToU8_toNat, u64_shr51]
    exact Nat.mod_eq_of_lt (by omega)
  have ho0 : (u0 &&& (2251799813685247 : U64)).toNat = u0.toNat % 2 ^ 51 := u64_and_mask51 u0
  have ho1 : (u1 &&& (2251799813685247 : U64)).toNat = u1.toNat % 2 ^ 51 := u64_and_mask51 u1
  have ho2 : (u8ToU64 (u64ToU8 (u1 >>> (51 : U64))) + r2).toNat = r2.toNat + u1.toNat / 2 ^ 51 := by
    rw [u64_add_eq_nat (by rw [hc1']; omega), hc1', Nat.add_comm]
  have ho0_lt : (u0 &&& (2251799813685247 : U64)).toNat < 2 ^ 51 + 2 ^ 30 :=
    Nat.lt_trans (ho0 ▸ Nat.mod_lt _ (Nat.two_pow_pos 51)) (by decide)
  have ho1_lt : (u1 &&& (2251799813685247 : U64)).toNat < 2 ^ 51 + 2 ^ 30 :=
    Nat.lt_trans (ho1 ▸ Nat.mod_lt _ (Nat.two_pow_pos 51)) (by decide)
  have ho2_lt : (u8ToU64 (u64ToU8 (u1 >>> (51 : U64))) + r2).toNat < 2 ^ 51 + 2 ^ 30 := by omega
  dsimp only
  rw [← hu0_def, ← hu1_def]
  exact ⟨by rw [ho0, hu0], by rw [ho1, hu1, hu0], by rw [ho2, hu1, hu0], ho0_lt, ho1_lt, ho2_lt⟩

private theorem carry5_wrap_u8 (q4 r0 r1 r2 : U64)
    (hq4 : q4.toNat < 2 ^ 25) (hr0 : r0.toNat < 2 ^ 51) (hr1 : r1.toNat < 2 ^ 51) (hr2 : r2.toNat < 2 ^ 51) :
    let u0 := r0 + (q4 * (19 : U64))
    let c0' := u64ToU8 (u0 >>> (51 : U64))
    let o0 := u0 &&& (2251799813685247 : U64)
    let u1 := u8ToU64 c0' + r1
    let c1' := u64ToU8 (u1 >>> (51 : U64))
    let o1 := u1 &&& (2251799813685247 : U64)
    let o2 := u8ToU64 c1' + r2
    o0.toNat = (r0.toNat + q4.toNat * 19) % 2 ^ 51 ∧
    o1.toNat = (r1.toNat + (r0.toNat + q4.toNat * 19) / 2 ^ 51) % 2 ^ 51 ∧
    o2.toNat = r2.toNat + (r1.toNat + (r0.toNat + q4.toNat * 19) / 2 ^ 51) / 2 ^ 51 ∧
    o0.toNat < 2 ^ 51 + 2 ^ 30 ∧ o1.toNat < 2 ^ 51 + 2 ^ 30 ∧ o2.toNat < 2 ^ 51 + 2 ^ 30 := by
  have ht : (q4 * (19 : U64)).toNat = q4.toNat * 19 := by
    rw [u64_mul_toNat, show (19 : U64).toNat = 19 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u0, hu0_def⟩ : ∃ v : U64, v = r0 + (q4 * (19 : U64)) := ⟨_, rfl⟩
  have hu0 : u0.toNat = r0.toNat + q4.toNat * 19 := by
    rw [hu0_def, u64_add_eq_nat (by rw [ht]; omega), ht]
  have hu0_div : u0.toNat / 2 ^ 51 < 2 := by rw [hu0]; omega
  have hc0' : (u8ToU64 (u64ToU8 (u0 >>> (51 : U64)))).toNat = u0.toNat / 2 ^ 51 := by
    rw [u8ToU64_toNat, u64ToU8_toNat, u64_shr51]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u1, hu1_def⟩ : ∃ v : U64, v = u8ToU64 (u64ToU8 (u0 >>> (51 : U64))) + r1 := ⟨_, rfl⟩
  have hu1 : u1.toNat = r1.toNat + u0.toNat / 2 ^ 51 := by
    rw [hu1_def, u64_add_eq_nat (by rw [hc0']; omega), hc0', Nat.add_comm]
  have hu1_div : u1.toNat / 2 ^ 51 < 2 := by rw [hu1]; omega
  have hc1' : (u8ToU64 (u64ToU8 (u1 >>> (51 : U64)))).toNat = u1.toNat / 2 ^ 51 := by
    rw [u8ToU64_toNat, u64ToU8_toNat, u64_shr51]
    exact Nat.mod_eq_of_lt (by omega)
  have ho0 : (u0 &&& (2251799813685247 : U64)).toNat = u0.toNat % 2 ^ 51 := u64_and_mask51 u0
  have ho1 : (u1 &&& (2251799813685247 : U64)).toNat = u1.toNat % 2 ^ 51 := u64_and_mask51 u1
  have ho2 : (u8ToU64 (u64ToU8 (u1 >>> (51 : U64))) + r2).toNat = r2.toNat + u1.toNat / 2 ^ 51 := by
    rw [u64_add_eq_nat (by rw [hc1']; omega), hc1', Nat.add_comm]
  have ho0_lt : (u0 &&& (2251799813685247 : U64)).toNat < 2 ^ 51 + 2 ^ 30 :=
    Nat.lt_trans (ho0 ▸ Nat.mod_lt _ (Nat.two_pow_pos 51)) (by decide)
  have ho1_lt : (u1 &&& (2251799813685247 : U64)).toNat < 2 ^ 51 + 2 ^ 30 :=
    Nat.lt_trans (ho1 ▸ Nat.mod_lt _ (Nat.two_pow_pos 51)) (by decide)
  have ho2_lt : (u8ToU64 (u64ToU8 (u1 >>> (51 : U64))) + r2).toNat < 2 ^ 51 + 2 ^ 30 := by omega
  dsimp only
  rw [← hu0_def, ← hu1_def]
  exact ⟨by rw [ho0, hu0], by rw [ho1, hu1, hu0], by rw [ho2, hu1, hu0], ho0_lt, ho1_lt, ho2_lt⟩

theorem fe_carry_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hla : LooseBound a0 a1 a2 a3 a4) :
    ∃ h', fe_carry h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 = eval51 a0 a1 a2 a3 a4 % p25519 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hla with ⟨la0, la1, la2, la3, la4⟩
  have la0' : a0.toNat < 2 ^ 54 := Nat.lt_trans la0 (by decide)
  obtain ⟨x2, hx2_def⟩ : ∃ v : U64, v = (a0 >>> (51 : U64)) + a1 := ⟨_, rfl⟩
  have ⟨hx2v, hx2_lt⟩ := carry_add_shr51 a0 a1 la0' la1
  rw [← hx2_def] at hx2v hx2_lt
  obtain ⟨x3, hx3_def⟩ : ∃ v : U64, v = (x2 >>> (51 : U64)) + a2 := ⟨_, rfl⟩
  have ⟨hx3v, hx3_lt⟩ := carry_add_shr51 x2 a2 hx2_lt la2
  rw [← hx3_def] at hx3v hx3_lt
  obtain ⟨x4, hx4_def⟩ : ∃ v : U64, v = (x3 >>> (51 : U64)) + a3 := ⟨_, rfl⟩
  have ⟨hx4v, hx4_lt⟩ := carry_add_shr51 x3 a3 hx3_lt la3
  rw [← hx4_def] at hx4v hx4_lt
  obtain ⟨x5, hx5_def⟩ : ∃ v : U64, v = (x4 >>> (51 : U64)) + a4 := ⟨_, rfl⟩
  have ⟨hx5v, hx5_lt⟩ := carry_add_shr51 x4 a4 hx4_lt la4
  rw [← hx5_def] at hx5v hx5_lt
  have hq4 : (x5 >>> (51 : U64)).toNat = x5.toNat / 2 ^ 51 := u64_shr51 x5
  have hq4_lt : (x5 >>> (51 : U64)).toNat < 2 ^ 25 :=
    hq4 ▸ Nat.div_lt_of_lt_mul (Nat.lt_trans hx5_lt (by decide))
  have hr0_v : (a0 &&& (2251799813685247 : U64)).toNat = a0.toNat % 2 ^ 51 := u64_and_mask51 a0
  have hr1_v : (x2 &&& (2251799813685247 : U64)).toNat = x2.toNat % 2 ^ 51 := u64_and_mask51 x2
  have hr2_v : (x3 &&& (2251799813685247 : U64)).toNat = x3.toNat % 2 ^ 51 := u64_and_mask51 x3
  have hr3_v : (x4 &&& (2251799813685247 : U64)).toNat = x4.toNat % 2 ^ 51 := u64_and_mask51 x4
  have hr4_v : (x5 &&& (2251799813685247 : U64)).toNat = x5.toNat % 2 ^ 51 := u64_and_mask51 x5
  have hwrap := carry5_wrap_u8 (x5 >>> (51 : U64)) (a0 &&& (2251799813685247 : U64))
    (x2 &&& (2251799813685247 : U64)) (x3 &&& (2251799813685247 : U64)) hq4_lt
    (hr0_v ▸ Nat.mod_lt _ (Nat.two_pow_pos 51)) (hr1_v ▸ Nat.mod_lt _ (Nat.two_pow_pos 51))
    (hr2_v ▸ Nat.mod_lt _ (Nat.two_pow_pos 51))
  dsimp only at hwrap
  let x6 := (a0 &&& (2251799813685247 : U64)) + ((x5 >>> (51 : U64)) * (19 : U64))
  let x7 := u8ToU64 (u64ToU8 (x6 >>> (51 : U64))) + (x2 &&& (2251799813685247 : U64))
  let x8 := x6 &&& (2251799813685247 : U64)
  let x9 := x7 &&& (2251799813685247 : U64)
  let x10 := u8ToU64 (u64ToU8 (x7 >>> (51 : U64))) + (x3 &&& (2251799813685247 : U64))
  let x11 := x4 &&& (2251799813685247 : U64)
  let x12 := x5 &&& (2251799813685247 : U64)
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFeLimbs_spec hout x8 x9 x10 x11 x12
  refine ⟨h', ?_, halloc', hfr, x8, x9, x10, x11, x12, hat', ?_, ?_⟩
  · unfold fe_carry
    simp only [ha0, ha1, ha2, ha3, ha4, u64Shr_51, bind_ok_eq, result_bind_pure]
    rw [← hx2_def, ← hx3_def, ← hx4_def, ← hx5_def]
    simpa only [writeFeLimbs] using hw
  · exact ⟨hwrap.2.2.2.1, hwrap.2.2.2.2.1, hwrap.2.2.2.2.2,
      Nat.lt_trans (hr3_v ▸ Nat.mod_lt _ (Nat.two_pow_pos 51)) (by decide),
      Nat.lt_trans (hr4_v ▸ Nat.mod_lt _ (Nat.two_pow_pos 51)) (by decide)⟩
  · unfold eval51
    rw [hwrap.1, hwrap.2.1, hwrap.2.2.1, hr3_v, hr4_v, hr0_v, hr1_v, hr2_v, hq4, hx5v, hx4v, hx3v, hx2v]
    exact carry5_mod_p25519 a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat

theorem fe_cond_assign_spec (h : SepHeap) (out1 arg1 : Ptr) (flag : I64)
    (cur0 cur1 cur2 cur3 cur4 new0 new1 new2 new3 new4 : U64)
    (hout : feAlloc h out1)
    (hcur : feAt h out1 cur0 cur1 cur2 cur3 cur4)
    (hnew : feAt h arg1 new0 new1 new2 new3 new4)
    (hflag : flag = 0 ∨ flag = 1) :
    ∃ h', fe_cond_assign h out1 arg1 flag = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1
        (if flag == 0 then cur0 else new0)
        (if flag == 0 then cur1 else new1)
        (if flag == 0 then cur2 else new2)
        (if flag == 0 then cur3 else new3)
        (if flag == 0 then cur4 else new4) := by
  rcases hcur with ⟨hc0, hc1, hc2, hc3, hc4⟩
  rcases hnew with ⟨hn0, hn1, hn2, hn3, hn4⟩
  have hf8 : i64ToU8 flag = (if flag == 0 then (0 : U8) else (1 : U8)) := by
    rcases hflag with rfl | rfl <;> decide
  have hf_le : (i64ToU8 flag).toNat ≤ 1 := by
    rw [hf8]; split <;> decide
  have hcm0 := fiat_cmovznz_u64_spec (i64ToU8 flag) cur0 new0 hf_le
  have hcm1 := fiat_cmovznz_u64_spec (i64ToU8 flag) cur1 new1 hf_le
  have hcm2 := fiat_cmovznz_u64_spec (i64ToU8 flag) cur2 new2 hf_le
  have hcm3 := fiat_cmovznz_u64_spec (i64ToU8 flag) cur3 new3 hf_le
  have hcm4 := fiat_cmovznz_u64_spec (i64ToU8 flag) cur4 new4 hf_le
  have heq (x y : U64) : (if i64ToU8 flag == (0 : U8) then x else y) = (if flag == 0 then x else y) := by
    rcases hflag with rfl | rfl <;> simp [hf8]
  rw [heq] at hcm0 hcm1 hcm2 hcm3 hcm4
  obtain ⟨h', hw, halloc', hat', hfr⟩ :=
    writeFeLimbs_spec hout
      (if flag == 0 then cur0 else new0)
      (if flag == 0 then cur1 else new1)
      (if flag == 0 then cur2 else new2)
      (if flag == 0 then cur3 else new3)
      (if flag == 0 then cur4 else new4)
  refine ⟨h', ?_, halloc', hfr, hat'⟩
  unfold fe_cond_assign
  simp only [hc0, hc1, hc2, hc3, hc4, hn0, hn1, hn2, hn3, hn4, hcm0, hcm1, hcm2, hcm3, hcm4, bind_ok_eq, result_bind_pure]
  simpa only [writeFeLimbs] using hw

/-! ## 128-bit Carry Helpers and Scalar/Field Multiplication -/

private def val128 (hi lo : U64) : Nat := hi.toNat * 2 ^ 64 + lo.toNat

private theorem val128_u64MulHiLo (a b : U64) :
    val128 (u64MulHiLo a b).1 (u64MulHiLo a b).2 = a.toNat * b.toNat := by
  unfold val128 u64MulHiLo
  have ha : a.toNat < 2 ^ 64 := UInt64.toNat_lt a
  have hb : b.toNat < 2 ^ 64 := UInt64.toNat_lt b
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := by
    calc a.toNat * b.toNat ≤ (2 ^ 64 - 1) * b.toNat := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 * 2 ^ 64 := by omega
  have hhi : (UInt64.ofNat (a.toNat * b.toNat / 2 ^ 64)).toNat = a.toNat * b.toNat / 2 ^ 64 := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hprod)
  have hlo : (UInt64.ofNat (a.toNat * b.toNat % 2 ^ 64)).toNat = a.toNat * b.toNat % 2 ^ 64 := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  rw [hhi, hlo]
  omega

private theorem u64AddCarry_eq (x y c : U64) (hc : c.toNat ≤ 1) :
    (u64AddCarry x y c).1.toNat + (u64AddCarry x y c).2.toNat * 2 ^ 64 = x.toNat + y.toNat + c.toNat ∧
    (u64AddCarry x y c).2.toNat ≤ 1 := by
  unfold u64AddCarry
  have hx := UInt64.toNat_lt x
  have hy := UInt64.toNat_lt y
  have hsum1 : (UInt64.ofNat (x.toNat + y.toNat)).toNat = (x.toNat + y.toNat) % 2 ^ 64 :=
    UInt64.toNat_ofNat'
  have hsum2 : (UInt64.ofNat ((UInt64.ofNat (x.toNat + y.toNat)).toNat + c.toNat)).toNat =
      ((x.toNat + y.toNat) % 2 ^ 64 + c.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_ofNat', hsum1]
  by_cases hc1 : x.toNat + y.toNat ≥ 2 ^ 64 <;> by_cases hc2 : (x.toNat + y.toNat) % 2 ^ 64 + c.toNat ≥ 2 ^ 64
  · simp [hc1, hc2]; omega
  · simp [hc1, hc2]; omega
  · simp [hc1, hc2]; omega
  · simp [hc1, hc2]; omega

private theorem add128_eq (hi1 lo1 hi2 lo2 : U64)
    (hlt : val128 hi1 lo1 + val128 hi2 lo2 < 2 ^ 128) :
    let p1 := u64AddCarry lo1 lo2 (0 : U64)
    let p2 := u64AddCarry hi1 hi2 (u8ToU64 (u64ToU8 p1.2))
    val128 p2.1 p1.1 = val128 hi1 lo1 + val128 hi2 lo2 := by
  have h1 := u64AddCarry_eq lo1 lo2 (0 : U64) (by decide)
  have h0 : (0 : U64).toNat = 0 := rfl
  have hc1_le : (u64AddCarry lo1 lo2 (0 : U64)).2.toNat ≤ 1 := h1.2
  have hc1_u8 : (u8ToU64 (u64ToU8 (u64AddCarry lo1 lo2 (0 : U64)).2)).toNat =
      (u64AddCarry lo1 lo2 (0 : U64)).2.toNat := by
    rw [u8ToU64_toNat, u64ToU8_toNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 := u64AddCarry_eq hi1 hi2 (u8ToU64 (u64ToU8 (u64AddCarry lo1 lo2 (0 : U64)).2)) (by omega)
  unfold val128 at hlt ⊢
  have htop_lt : hi1.toNat + hi2.toNat + (u64AddCarry lo1 lo2 (0 : U64)).2.toNat < 2 ^ 64 := by omega
  have hc2_zero : (u64AddCarry hi1 hi2 (u8ToU64 (u64ToU8 (u64AddCarry lo1 lo2 (0 : U64)).2))).2.toNat = 0 := by omega
  omega

private theorem addCarry128_eq (c hi lo : U64)
    (hlt : c.toNat + val128 hi lo < 2 ^ 128) :
    let p1 := u64AddCarry c lo (0 : U64)
    let hi' := u8ToU64 (u64ToU8 p1.2) + hi
    val128 hi' p1.1 = c.toNat + val128 hi lo := by
  have h1 := u64AddCarry_eq c lo (0 : U64) (by decide)
  have h0 : (0 : U64).toNat = 0 := rfl
  have hc1_le : (u64AddCarry c lo (0 : U64)).2.toNat ≤ 1 := h1.2
  have hc1_u8 : (u8ToU64 (u64ToU8 (u64AddCarry c lo (0 : U64)).2)).toNat =
      (u64AddCarry c lo (0 : U64)).2.toNat := by
    rw [u8ToU64_toNat, u64ToU8_toNat]
    exact Nat.mod_eq_of_lt (by omega)
  unfold val128 at hlt ⊢
  dsimp only
  have htop_lt : (u8ToU64 (u64ToU8 (u64AddCarry c lo (0 : U64)).2)).toNat + hi.toNat < 2 ^ 64 := by omega
  rw [u64_add_eq_nat htop_lt]
  omega

private theorem or_mul_pow2_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  have hsh : b * 2 ^ k = b <<< k := (Nat.shiftLeft_eq b k).symm
  rw [hsh]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · have hfa : decide (k ≤ i) = false := by simp; omega
    have hmod : (a + b <<< k) / 2 ^ i % 2 = a / 2 ^ i % 2 := by
      have hk1 : (b <<< k) % 2 ^ k = 0 := by rw [← hsh]; exact Nat.mul_mod_left b (2 ^ k)
      have hdiv : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      have h1 : (b <<< k) = (b * 2 ^ (k - i)) * 2 ^ i := by
        rw [← hsh, show 2 ^ k = 2 ^ (k - i) * 2 ^ i from by rw [← Nat.pow_add]; congr 1; omega]
        rw [Nat.mul_assoc]
      have h2 : (a + (b * 2 ^ (k - i)) * 2 ^ i) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
      rw [h1, h2]
      have h3 : (b * 2 ^ (k - i)) % 2 = 0 := by
        have hk2 : k - i = (k - i - 1) + 1 := by omega
        rw [hk2, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
      omega
    have hband : ∀ n : Nat, (1 &&& n) = n % 2 := fun n => by rw [Nat.and_comm, Nat.and_one_is_mod]
    unfold Nat.testBit
    simp only [hfa, Nat.shiftRight_eq_div_pow, hband, hmod, Bool.false_and, Bool.or_false]
  · have htr : decide (k ≤ i) = true := by simp; omega
    have hlow : Nat.testBit a i = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
    have hdiv : (a + b <<< k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [← hsh]
      have hk_le : i = k + (i - k) := by omega
      have hp : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, ← hk_le]
      rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt ha, Nat.zero_add]
    have hband : ∀ n : Nat, (1 &&& n) = n % 2 := fun n => by rw [Nat.and_comm, Nat.and_one_is_mod]
    unfold Nat.testBit at hlow
    simp only [Nat.shiftRight_eq_div_pow, hband] at hlow
    unfold Nat.testBit
    simp only [htr, Nat.shiftRight_eq_div_pow, hband, hdiv, hlow, Bool.false_or, Bool.true_and]

private theorem split128_51_eq (hi lo : U64) (hhi : hi.toNat < 2 ^ 51) :
    let q := (lo >>> (51 : U64)) ||| ((hi <<< (13 : U64)) &&& (18446744073709551615 : U64))
    let r := lo &&& (2251799813685247 : U64)
    q.toNat = val128 hi lo / 2 ^ 51 ∧ r.toNat = val128 hi lo % 2 ^ 51 ∧
    r.toNat < 2 ^ 51 ∧ q.toNat * 2 ^ 51 + r.toNat = val128 hi lo := by
  have hmask64 : (hi <<< (13 : U64)) &&& (18446744073709551615 : U64) = hi <<< (13 : U64) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (18446744073709551615 : U64).toNat = 2 ^ 64 - 1 from by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  have hshl : (hi <<< (13 : U64)).toNat = hi.toNat * 2 ^ 13 := by
    change (hi <<< UInt64.ofNat 13).toNat = _
    rw [u64_shl_nat hi 13 (by decide)]
    exact Nat.mod_eq_of_lt (by omega)
  have hshr : (lo >>> (51 : U64)).toNat = lo.toNat / 2 ^ 51 := u64_shr51 lo
  have hshr_lt : (lo >>> (51 : U64)).toNat < 2 ^ 13 := by rw [hshr]; have := UInt64.toNat_lt lo; omega
  have hq : ((lo >>> (51 : U64)) ||| ((hi <<< (13 : U64)) &&& (18446744073709551615 : U64))).toNat =
      val128 hi lo / 2 ^ 51 := by
    rw [hmask64, UInt64.toNat_or, hshl, or_mul_pow2_eq_add _ _ 13 hshr_lt, hshr]
    unfold val128
    have h64 : (2 : Nat) ^ 64 = 2 ^ 13 * 2 ^ 51 := by decide
    rw [h64, ← Nat.mul_assoc, Nat.add_comm (lo.toNat / 2 ^ 51),
        Nat.add_comm (hi.toNat * 2 ^ 13 * 2 ^ 51)]
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
    omega
  have hr : (lo &&& (2251799813685247 : U64)).toNat = val128 hi lo % 2 ^ 51 := by
    rw [u64_and_mask51]
    unfold val128
    have h64 : (2 : Nat) ^ 64 = 2 ^ 13 * 2 ^ 51 := by decide
    rw [h64, ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
  refine ⟨hq, hr, ?_, ?_⟩ <;> omega

private theorem mul_columns_mod_p25519 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    let c0 := a0 * b0 + a1 * (b4 * 19) + a2 * (b3 * 19) + a3 * (b2 * 19) + a4 * (b1 * 19)
    let c1 := a0 * b1 + a1 * b0 + a2 * (b4 * 19) + a3 * (b3 * 19) + a4 * (b2 * 19)
    let c2 := a0 * b2 + a1 * b1 + a2 * b0 + a3 * (b4 * 19) + a4 * (b3 * 19)
    let c3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * (b4 * 19)
    let c4 := a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0
    (c0 + c1 * 2 ^ 51 + c2 * 2 ^ 102 + c3 * 2 ^ 153 + c4 * 2 ^ 204) % p25519 =
      ((a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + a4 * 2 ^ 204) *
       (b0 + b1 * 2 ^ 51 + b2 * 2 ^ 102 + b3 * 2 ^ 153 + b4 * 2 ^ 204)) % p25519 := by
  let K := a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 +
    (a2 * b4 + a3 * b3 + a4 * b2) * 2 ^ 51 +
    (a3 * b4 + a4 * b3) * 2 ^ 102 +
    (a4 * b4) * 2 ^ 153
  let T := b0 + b1 * 2 ^ 51 + b2 * 2 ^ 102 + b3 * 2 ^ 153 + b4 * 2 ^ 204
  have pm (a k1 b k2 k3 : Nat) (hk : k1 * k2 = k3) : (a * k1) * (b * k2) = (a * b) * k3 := by
    rw [← hk, Nat.mul_assoc a k1 (b * k2), ← Nat.mul_assoc k1 b k2, Nat.mul_comm k1 b,
      Nat.mul_assoc b k1 k2, ← Nat.mul_assoc a b (k1 * k2)]
  have h11 : (2 : Nat) ^ 51 * 2 ^ 51 = 2 ^ 102 := by decide
  have h12 : (2 : Nat) ^ 51 * 2 ^ 102 = 2 ^ 153 := by decide
  have h13 : (2 : Nat) ^ 51 * 2 ^ 153 = 2 ^ 204 := by decide
  have h14 : (2 : Nat) ^ 51 * 2 ^ 204 = 2 ^ 255 := by decide
  have h21 : (2 : Nat) ^ 102 * 2 ^ 51 = 2 ^ 153 := by decide
  have h22 : (2 : Nat) ^ 102 * 2 ^ 102 = 2 ^ 204 := by decide
  have h23 : (2 : Nat) ^ 102 * 2 ^ 153 = 2 ^ 255 := by decide
  have h24 : (2 : Nat) ^ 102 * 2 ^ 204 = 2 ^ 51 * 2 ^ 255 := by decide
  have h31 : (2 : Nat) ^ 153 * 2 ^ 51 = 2 ^ 204 := by decide
  have h32 : (2 : Nat) ^ 153 * 2 ^ 102 = 2 ^ 255 := by decide
  have h33 : (2 : Nat) ^ 153 * 2 ^ 153 = 2 ^ 51 * 2 ^ 255 := by decide
  have h34 : (2 : Nat) ^ 153 * 2 ^ 204 = 2 ^ 102 * 2 ^ 255 := by decide
  have h41 : (2 : Nat) ^ 204 * 2 ^ 51 = 2 ^ 255 := by decide
  have h42 : (2 : Nat) ^ 204 * 2 ^ 102 = 2 ^ 51 * 2 ^ 255 := by decide
  have h43 : (2 : Nat) ^ 204 * 2 ^ 153 = 2 ^ 102 * 2 ^ 255 := by decide
  have h44 : (2 : Nat) ^ 204 * 2 ^ 204 = 2 ^ 153 * 2 ^ 255 := by decide
  have r0 : a0 * T = a0 * b0 + (a0 * b1) * 2 ^ 51 + (a0 * b2) * 2 ^ 102 +
      (a0 * b3) * 2 ^ 153 + (a0 * b4) * 2 ^ 204 := by
    dsimp only [T]; simp only [Nat.mul_add, Nat.mul_assoc]
  have r1 : (a1 * 2 ^ 51) * T = (a1 * b0) * 2 ^ 51 + (a1 * b1) * 2 ^ 102 +
      (a1 * b2) * 2 ^ 153 + (a1 * b3) * 2 ^ 204 + (a1 * b4) * 2 ^ 255 := by
    dsimp only [T]
    simp only [Nat.mul_add]
    rw [Nat.mul_right_comm a1 (2 ^ 51) b0,
        pm _ _ _ _ _ h11, pm _ _ _ _ _ h12, pm _ _ _ _ _ h13, pm _ _ _ _ _ h14]
  have r2 : (a2 * 2 ^ 102) * T = (a2 * b0) * 2 ^ 102 + (a2 * b1) * 2 ^ 153 +
      (a2 * b2) * 2 ^ 204 + (a2 * b3) * 2 ^ 255 + (a2 * b4) * (2 ^ 51 * 2 ^ 255) := by
    dsimp only [T]; simp only [Nat.mul_add]
    rw [Nat.mul_right_comm a2 (2 ^ 102) b0,
        pm _ _ _ _ _ h21, pm _ _ _ _ _ h22, pm _ _ _ _ _ h23, pm _ _ _ _ _ h24]
  have r3 : (a3 * 2 ^ 153) * T = (a3 * b0) * 2 ^ 153 + (a3 * b1) * 2 ^ 204 +
      (a3 * b2) * 2 ^ 255 + (a3 * b3) * (2 ^ 51 * 2 ^ 255) + (a3 * b4) * (2 ^ 102 * 2 ^ 255) := by
    dsimp only [T]; simp only [Nat.mul_add]
    rw [Nat.mul_right_comm a3 (2 ^ 153) b0,
        pm _ _ _ _ _ h31, pm _ _ _ _ _ h32, pm _ _ _ _ _ h33, pm _ _ _ _ _ h34]
  have r4 : (a4 * 2 ^ 204) * T = (a4 * b0) * 2 ^ 204 + (a4 * b1) * 2 ^ 255 +
      (a4 * b2) * (2 ^ 51 * 2 ^ 255) + (a4 * b3) * (2 ^ 102 * 2 ^ 255) +
      (a4 * b4) * (2 ^ 153 * 2 ^ 255) := by
    dsimp only [T]; simp only [Nat.mul_add]
    rw [Nat.mul_right_comm a4 (2 ^ 204) b0,
        pm _ _ _ _ _ h41, pm _ _ _ _ _ h42, pm _ _ _ _ _ h43, pm _ _ _ _ _ h44]
  have hp : (2 : Nat) ^ 255 = p25519 + 19 := by unfold p25519; omega
  have h19 (x : Nat) : x * (2 : Nat) ^ 255 = x * 19 + x * p25519 := by rw [hp, Nat.mul_add, Nat.add_comm]
  have h19_k (x k : Nat) : x * (k * (2 : Nat) ^ 255) = x * (19 * k) + x * (k * p25519) := by
    rw [hp, Nat.mul_add, Nat.mul_add, Nat.add_comm, Nat.mul_comm k 19]
  have h19_1 (x : Nat) := h19_k x (2 ^ 51)
  have h19_2 (x : Nat) := h19_k x (2 ^ 102)
  have h19_3 (x : Nat) := h19_k x (2 ^ 153)
  have hexp :
      (a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + a4 * 2 ^ 204) *
        (b0 + b1 * 2 ^ 51 + b2 * 2 ^ 102 + b3 * 2 ^ 153 + b4 * 2 ^ 204) =
      (a0 * b0 + a1 * (b4 * 19) + a2 * (b3 * 19) + a3 * (b2 * 19) + a4 * (b1 * 19)) +
        (a0 * b1 + a1 * b0 + a2 * (b4 * 19) + a3 * (b3 * 19) + a4 * (b2 * 19)) * 2 ^ 51 +
        (a0 * b2 + a1 * b1 + a2 * b0 + a3 * (b4 * 19) + a4 * (b3 * 19)) * 2 ^ 102 +
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * (b4 * 19)) * 2 ^ 153 +
        (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) * 2 ^ 204 +
        K * p25519 := by
    change (a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + a4 * 2 ^ 204) * T = _
    dsimp only [K]
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, r0, r1, r2, r3, r4]
    simp only [h19_1, h19_2, h19_3]
    simp only [h19]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  rw [hexp, Nat.add_mul_mod_self_right]

private theorem hi_lt_of_val128_lt {hi lo : U64} {n : Nat}
    (hv : val128 hi lo = n) (hn : n < 2 ^ 51 * 2 ^ 64) : hi.toNat < 2 ^ 51 := by
  unfold val128 at hv
  have hmul : hi.toNat * 2 ^ 64 < 2 ^ 51 * 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hv)) hn
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem div_pow51_lt {n k : Nat} (hn : n < k * 2 ^ 51) : n / 2 ^ 51 < k :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)

private theorem carry_stage_u128 (q_in c_lo c_hi : U64) (c qn : Nat)
    (hq : q_in.toNat = qn) (hc : val128 c_hi c_lo = c)
    (hsum : c + qn < 2 ^ 51 * 2 ^ 64) :
    let s := u64AddCarry q_in c_lo (0 : U64)
    let h := u8ToU64 (u64ToU8 s.2) + c_hi
    let q := (s.1 >>> (51 : U64)) ||| ((h <<< (13 : U64)) &&& (18446744073709551615 : U64))
    let r := s.1 &&& (2251799813685247 : U64)
    q.toNat = (c + qn) / 2 ^ 51 ∧ r.toNat = (c + qn) % 2 ^ 51 ∧ r.toNat < 2 ^ 51 := by
  have hlt128 : q_in.toNat + val128 c_hi c_lo < 2 ^ 128 := by
    rw [hq, hc]; exact Nat.lt_trans (by rw [Nat.add_comm]; exact hsum) (by decide)
  have hv := addCarry128_eq q_in c_hi c_lo hlt128
  dsimp only at hv
  rw [hc, hq, Nat.add_comm] at hv
  have hhi_lt := hi_lt_of_val128_lt hv hsum
  have hsp := split128_51_eq (u8ToU64 (u64ToU8 (u64AddCarry q_in c_lo (0 : U64)).2) + c_hi)
    (u64AddCarry q_in c_lo (0 : U64)).1 hhi_lt
  rw [hv] at hsp
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩

private theorem scmul_bound_add {a q : Nat} (ha : a < 2 ^ 53) (hq : q < 2 ^ 25) :
    121666 * a + q < 2 ^ 25 * 2 ^ 51 ∧ 121666 * a + q < 2 ^ 51 * 2 ^ 64 := by
  constructor <;> omega

theorem fe_carry_scmul_121666_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hla : LooseBound a0 a1 a2 a3 a4) :
    ∃ h', fe_carry_scmul_121666 h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 = (121666 * eval51 a0 a1 a2 a3 a4) % p25519 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hla with ⟨la0, la1, la2, la3, la4⟩
  have h121 : (121666 : U64).toNat = 121666 := rfl
  let p4 := u64MulHiLo (121666 : U64) a4
  let p3 := u64MulHiLo (121666 : U64) a3
  let p2 := u64MulHiLo (121666 : U64) a2
  let p1 := u64MulHiLo (121666 : U64) a1
  let p0 := u64MulHiLo (121666 : U64) a0
  have hv4 : val128 p4.1 p4.2 = 121666 * a4.toNat := h121 ▸ val128_u64MulHiLo 121666 a4
  have hv3 : val128 p3.1 p3.2 = 121666 * a3.toNat := h121 ▸ val128_u64MulHiLo 121666 a3
  have hv2 : val128 p2.1 p2.2 = 121666 * a2.toNat := h121 ▸ val128_u64MulHiLo 121666 a2
  have hv1 : val128 p1.1 p1.2 = 121666 * a1.toNat := h121 ▸ val128_u64MulHiLo 121666 a1
  have hv0 : val128 p0.1 p0.2 = 121666 * a0.toNat := h121 ▸ val128_u64MulHiLo 121666 a0
  have hb0 := scmul_bound_add la0 (by decide : 0 < 2 ^ 25)
  have hlt_p0 : p0.1.toNat < 2 ^ 51 := hi_lt_of_val128_lt hv0 (by simpa using hb0.2)
  have hs0 := split128_51_eq p0.1 p0.2 hlt_p0
  let x11 := (p0.2 >>> (51 : U64)) ||| ((p0.1 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let x12 := p0.2 &&& (2251799813685247 : U64)
  have hx11 : x11.toNat = (121666 * a0.toNat) / 2 ^ 51 := hv0 ▸ hs0.1
  have hx12 : x12.toNat = (121666 * a0.toNat) % 2 ^ 51 := hv0 ▸ hs0.2.1
  have hx12_lt : x12.toNat < 2 ^ 51 := hs0.2.2.1
  have hx11_lt : x11.toNat < 2 ^ 25 := hx11 ▸ div_pow51_lt (by simpa using hb0.1)
  have hb1 := scmul_bound_add la1 hx11_lt
  have hs1 := carry_stage_u128 x11 p1.2 p1.1 (121666 * a1.toNat) x11.toNat rfl hv1 hb1.2
  dsimp only at hs1
  let a1_lo := u64AddCarry x11 p1.2 (0 : U64)
  let x15 := u8ToU64 (u64ToU8 a1_lo.2) + p1.1
  let x16 := (a1_lo.1 >>> (51 : U64)) ||| ((x15 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let x17 := a1_lo.1 &&& (2251799813685247 : U64)
  have hx16 : x16.toNat = (121666 * a1.toNat + x11.toNat) / 2 ^ 51 := hs1.1
  have hx17 : x17.toNat = (121666 * a1.toNat + x11.toNat) % 2 ^ 51 := hs1.2.1
  have hx17_lt : x17.toNat < 2 ^ 51 := hs1.2.2
  have hx16_lt : x16.toNat < 2 ^ 25 := hx16 ▸ div_pow51_lt hb1.1
  have hb2 := scmul_bound_add la2 hx16_lt
  have hs2 := carry_stage_u128 x16 p2.2 p2.1 (121666 * a2.toNat) x16.toNat rfl hv2 hb2.2
  dsimp only at hs2
  let a2_lo := u64AddCarry x16 p2.2 (0 : U64)
  let x20 := u8ToU64 (u64ToU8 a2_lo.2) + p2.1
  let x21 := (a2_lo.1 >>> (51 : U64)) ||| ((x20 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let x22 := a2_lo.1 &&& (2251799813685247 : U64)
  have hx21 : x21.toNat = (121666 * a2.toNat + x16.toNat) / 2 ^ 51 := hs2.1
  have hx22 : x22.toNat = (121666 * a2.toNat + x16.toNat) % 2 ^ 51 := hs2.2.1
  have hx22_lt : x22.toNat < 2 ^ 51 := hs2.2.2
  have hx21_lt : x21.toNat < 2 ^ 25 := hx21 ▸ div_pow51_lt hb2.1
  have hb3 := scmul_bound_add la3 hx21_lt
  have hs3 := carry_stage_u128 x21 p3.2 p3.1 (121666 * a3.toNat) x21.toNat rfl hv3 hb3.2
  dsimp only at hs3
  let a3_lo := u64AddCarry x21 p3.2 (0 : U64)
  let x25 := u8ToU64 (u64ToU8 a3_lo.2) + p3.1
  let x26 := (a3_lo.1 >>> (51 : U64)) ||| ((x25 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let x27 := a3_lo.1 &&& (2251799813685247 : U64)
  have hx26 : x26.toNat = (121666 * a3.toNat + x21.toNat) / 2 ^ 51 := hs3.1
  have hx27 : x27.toNat = (121666 * a3.toNat + x21.toNat) % 2 ^ 51 := hs3.2.1
  have hx27_lt : x27.toNat < 2 ^ 51 := hs3.2.2
  have hx26_lt : x26.toNat < 2 ^ 25 := hx26 ▸ div_pow51_lt hb3.1
  have hb4 := scmul_bound_add la4 hx26_lt
  have hs4 := carry_stage_u128 x26 p4.2 p4.1 (121666 * a4.toNat) x26.toNat rfl hv4 hb4.2
  dsimp only at hs4
  let a4_lo := u64AddCarry x26 p4.2 (0 : U64)
  let x30 := u8ToU64 (u64ToU8 a4_lo.2) + p4.1
  let x31 := (a4_lo.1 >>> (51 : U64)) ||| ((x30 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let x32 := a4_lo.1 &&& (2251799813685247 : U64)
  have hx31 : x31.toNat = (121666 * a4.toNat + x26.toNat) / 2 ^ 51 := hs4.1
  have hx32 : x32.toNat = (121666 * a4.toNat + x26.toNat) % 2 ^ 51 := hs4.2.1
  have hx32_lt : x32.toNat < 2 ^ 51 := hs4.2.2
  have hx31_lt : x31.toNat < 2 ^ 25 := hx31 ▸ div_pow51_lt hb4.1
  have hwrap := carry5_wrap_u8 x31 x12 x17 x22 hx31_lt hx12_lt hx17_lt hx22_lt
  dsimp only at hwrap
  let x33 := x31 * (19 : U64)
  let x34 := x12 + x33
  let x35 := u64ToU8 (x34 >>> (51 : U64))
  let x36 := x34 &&& (2251799813685247 : U64)
  let x37 := u8ToU64 x35 + x17
  let x38 := u64ToU8 (x37 >>> (51 : U64))
  let x39 := x37 &&& (2251799813685247 : U64)
  let x40 := u8ToU64 x38 + x22
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFeLimbs_spec hout x36 x39 x40 x27 x32
  refine ⟨h', ?_, halloc', hfr, x36, x39, x40, x27, x32, hat', ?_, ?_⟩
  · unfold fe_carry_scmul_121666
    simp only [ha0, ha1, ha2, ha3, ha4, u64Shr_51, u64Shl_13, bind_ok_eq, result_bind_pure]
    simpa only [writeFeLimbs] using hw
  · exact ⟨hwrap.2.2.2.1, hwrap.2.2.2.2.1, hwrap.2.2.2.2.2,
      Nat.lt_trans hx27_lt (by decide), Nat.lt_trans hx32_lt (by decide)⟩
  · unfold eval51
    rw [hwrap.1, hwrap.2.1, hwrap.2.2.1, hx27, hx32, hx31, hx26, hx22, hx21, hx17, hx16, hx12, hx11]
    have hc := carry5_mod_p25519 (121666 * a0.toNat) (121666 * a1.toNat) (121666 * a2.toNat)
      (121666 * a3.toNat) (121666 * a4.toNat)
    dsimp only [carry5] at hc
    rw [hc]
    have hm (b0 b1 b2 b3 b4 : Nat) :
        121666 * (b0 + b1 * 2 ^ 51 + b2 * 2 ^ 102 + b3 * 2 ^ 153 + b4 * 2 ^ 204) =
        121666 * b0 + (121666 * b1) * 2 ^ 51 + (121666 * b2) * 2 ^ 102 +
          (121666 * b3) * 2 ^ 153 + (121666 * b4) * 2 ^ 204 := by
      simp only [Nat.mul_add, Nat.mul_assoc]
    rw [hm]

private theorem add128_eq' (hi1 lo1 hi2 lo2 : U64) (a b : Nat)
    (h1 : val128 hi1 lo1 = a) (h2 : val128 hi2 lo2 = b)
    (hlt : a + b < 2 ^ 128) :
    val128 (u64AddCarry hi1 hi2 (u8ToU64 (u64ToU8 (u64AddCarry lo1 lo2 (0 : U64)).2))).1
      (u64AddCarry lo1 lo2 (0 : U64)).1 = a + b := by
  have h := add128_eq hi1 lo1 hi2 lo2 (by rw [h1, h2]; exact hlt)
  dsimp only at h
  rw [h, h1, h2]

private def carry5U128 (q0 r0 c1_lo c1_hi c2_lo c2_hi c3_lo c3_hi c4_lo c4_hi : U64) :
    U64 × U64 × U64 × U64 × U64 :=
  let s1 := u64AddCarry q0 c1_lo (0 : U64)
  let h1 := u8ToU64 (u64ToU8 s1.2) + c1_hi
  let q1 := (s1.1 >>> (51 : U64)) ||| ((h1 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let r1 := s1.1 &&& (2251799813685247 : U64)
  let s2 := u64AddCarry q1 c2_lo (0 : U64)
  let h2 := u8ToU64 (u64ToU8 s2.2) + c2_hi
  let q2 := (s2.1 >>> (51 : U64)) ||| ((h2 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let r2 := s2.1 &&& (2251799813685247 : U64)
  let s3 := u64AddCarry q2 c3_lo (0 : U64)
  let h3 := u8ToU64 (u64ToU8 s3.2) + c3_hi
  let q3 := (s3.1 >>> (51 : U64)) ||| ((h3 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let r3 := s3.1 &&& (2251799813685247 : U64)
  let s4 := u64AddCarry q3 c4_lo (0 : U64)
  let h4 := u8ToU64 (u64ToU8 s4.2) + c4_hi
  let q4 := (s4.1 >>> (51 : U64)) ||| ((h4 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let r4 := s4.1 &&& (2251799813685247 : U64)
  let t := q4 * (19 : U64)
  let u0 := r0 + t
  let q0' := u0 >>> (51 : U64)
  let o0 := u0 &&& (2251799813685247 : U64)
  let u1 := q0' + r1
  let c1' := u64ToU8 (u1 >>> (51 : U64))
  let o1 := u1 &&& (2251799813685247 : U64)
  let o2 := u8ToU64 c1' + r2
  (o0, o1, o2, r3, r4)

private theorem carry5_stage_bound {c q : Nat} (hc : c < 2 ^ 113) (hq : q < 2 ^ 63) :
    c + q < 2 ^ 63 * 2 ^ 51 ∧ c + q < 2 ^ 51 * 2 ^ 64 := by
  constructor <;> omega

private theorem carry5_stage4_bound {c q : Nat} (hc : c < 2 ^ 109) (hq : q < 2 ^ 63) :
    c + q < 2 ^ 59 * 2 ^ 51 ∧ c + q < 2 ^ 51 * 2 ^ 64 := by
  constructor <;> omega

private theorem carry5U128_spec (q0 r0 c1_lo c1_hi c2_lo c2_hi c3_lo c3_hi c4_lo c4_hi : U64)
    (c0 c1 c2 c3 c4 : Nat)
    (hq0 : q0.toNat = c0 / 2 ^ 51) (hr0 : r0.toNat = c0 % 2 ^ 51)
    (hc1 : val128 c1_hi c1_lo = c1) (hc2 : val128 c2_hi c2_lo = c2)
    (hc3 : val128 c3_hi c3_lo = c3) (hc4 : val128 c4_hi c4_lo = c4)
    (hb0 : c0 < 2 ^ 113) (hb1 : c1 < 2 ^ 113) (hb2 : c2 < 2 ^ 113)
    (hb3 : c3 < 2 ^ 113) (hb4 : c4 < 2 ^ 109) :
    let res := carry5U128 q0 r0 c1_lo c1_hi c2_lo c2_hi c3_lo c3_hi c4_lo c4_hi
    TightBound res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2 ∧
    eval51 res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2 % p25519 =
      (c0 + c1 * 2 ^ 51 + c2 * 2 ^ 102 + c3 * 2 ^ 153 + c4 * 2 ^ 204) % p25519 := by
  dsimp only [carry5U128]
  have hr0_lt : r0.toNat < 2 ^ 51 := hr0 ▸ Nat.mod_lt _ (Nat.two_pow_pos 51)
  have hq0_lt : q0.toNat < 2 ^ 63 := hq0 ▸ div_pow51_lt (Nat.lt_trans hb0 (by decide))
  -- Stage 1
  have hst1 := carry5_stage_bound hb1 hq0_lt
  have hs1 := carry_stage_u128 q0 c1_lo c1_hi c1 q0.toNat rfl hc1 hst1.2
  dsimp only at hs1
  let s1 := u64AddCarry q0 c1_lo (0 : U64)
  let h1 := u8ToU64 (u64ToU8 s1.2) + c1_hi
  let q1 := (s1.1 >>> (51 : U64)) ||| ((h1 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let r1 := s1.1 &&& (2251799813685247 : U64)
  have hq1 : q1.toNat = (c1 + q0.toNat) / 2 ^ 51 := hs1.1
  have hr1 : r1.toNat = (c1 + q0.toNat) % 2 ^ 51 := hs1.2.1
  have hr1_lt : r1.toNat < 2 ^ 51 := hs1.2.2
  have hq1_lt : q1.toNat < 2 ^ 63 := hq1 ▸ div_pow51_lt hst1.1
  -- Stage 2
  have hst2 := carry5_stage_bound hb2 hq1_lt
  have hs2 := carry_stage_u128 q1 c2_lo c2_hi c2 q1.toNat rfl hc2 hst2.2
  dsimp only at hs2
  let s2 := u64AddCarry q1 c2_lo (0 : U64)
  let h2 := u8ToU64 (u64ToU8 s2.2) + c2_hi
  let q2 := (s2.1 >>> (51 : U64)) ||| ((h2 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let r2 := s2.1 &&& (2251799813685247 : U64)
  have hq2 : q2.toNat = (c2 + q1.toNat) / 2 ^ 51 := hs2.1
  have hr2 : r2.toNat = (c2 + q1.toNat) % 2 ^ 51 := hs2.2.1
  have hr2_lt : r2.toNat < 2 ^ 51 := hs2.2.2
  have hq2_lt : q2.toNat < 2 ^ 63 := hq2 ▸ div_pow51_lt hst2.1
  -- Stage 3
  have hst3 := carry5_stage_bound hb3 hq2_lt
  have hs3 := carry_stage_u128 q2 c3_lo c3_hi c3 q2.toNat rfl hc3 hst3.2
  dsimp only at hs3
  let s3 := u64AddCarry q2 c3_lo (0 : U64)
  let h3 := u8ToU64 (u64ToU8 s3.2) + c3_hi
  let q3 := (s3.1 >>> (51 : U64)) ||| ((h3 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let r3 := s3.1 &&& (2251799813685247 : U64)
  have hq3 : q3.toNat = (c3 + q2.toNat) / 2 ^ 51 := hs3.1
  have hr3 : r3.toNat = (c3 + q2.toNat) % 2 ^ 51 := hs3.2.1
  have hr3_lt : r3.toNat < 2 ^ 51 := hs3.2.2
  have hq3_lt : q3.toNat < 2 ^ 63 := hq3 ▸ div_pow51_lt hst3.1
  -- Stage 4
  have hst4 := carry5_stage4_bound hb4 hq3_lt
  have hs4 := carry_stage_u128 q3 c4_lo c4_hi c4 q3.toNat rfl hc4 hst4.2
  dsimp only at hs4
  let s4 := u64AddCarry q3 c4_lo (0 : U64)
  let h4 := u8ToU64 (u64ToU8 s4.2) + c4_hi
  let q4 := (s4.1 >>> (51 : U64)) ||| ((h4 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let r4 := s4.1 &&& (2251799813685247 : U64)
  have hq4 : q4.toNat = (c4 + q3.toNat) / 2 ^ 51 := hs4.1
  have hr4 : r4.toNat = (c4 + q3.toNat) % 2 ^ 51 := hs4.2.1
  have hr4_lt : r4.toNat < 2 ^ 51 := hs4.2.2
  have hq4_lt : q4.toNat < 2 ^ 59 := hq4 ▸ div_pow51_lt hst4.1
  -- Wraparound + second pass
  have hwrap := carry5_wrap_u64 q4 r0 r1 r2 hq4_lt hr0_lt hr1_lt hr2_lt
  dsimp only at hwrap
  let t := q4 * (19 : U64)
  let u0 := r0 + t
  let q0' := u0 >>> (51 : U64)
  let o0 := u0 &&& (2251799813685247 : U64)
  let u1 := q0' + r1
  let c1' := u64ToU8 (u1 >>> (51 : U64))
  let o1 := u1 &&& (2251799813685247 : U64)
  let o2 := u8ToU64 c1' + r2
  change TightBound o0 o1 o2 r3 r4 ∧
    eval51 o0 o1 o2 r3 r4 % p25519 =
      (c0 + c1 * 2 ^ 51 + c2 * 2 ^ 102 + c3 * 2 ^ 153 + c4 * 2 ^ 204) % p25519
  refine ⟨⟨hwrap.2.2.2.1, hwrap.2.2.2.2.1, hwrap.2.2.2.2.2,
      Nat.lt_trans hr3_lt (by decide), Nat.lt_trans hr4_lt (by decide)⟩, ?_⟩
  · unfold eval51
    rw [hwrap.1, hwrap.2.1, hwrap.2.2.1, hr3, hr4, hr0, hq4, hr2, hq3, hq2, hr1, hq1, hq0]
    have hc := carry5_mod_p25519 c0 c1 c2 c3 c4
    dsimp only [carry5] at hc
    exact hc

private theorem mul_bound53 (x y : Nat) (hx : x < 2 ^ 53) (hy : y < 2 ^ 53) : x * y < 2 ^ 106 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)

private theorem mul_bound53_k (x y k : Nat) (hx : x < 2 ^ 53) (hy : y < 2 ^ 53) (hk : 0 < k) :
    x * (y * k) < k * 2 ^ 106 := by
  have h1 : x * (y * k) = k * (x * y) := by
    rw [Nat.mul_comm y k, Nat.mul_left_comm]
  rw [h1]
  exact Nat.mul_lt_mul_of_pos_left (mul_bound53 x y hx hy) hk

private theorem sum5_u128_spec (p0 p1 p2 p3 p4 : U64 × U64) (v0 v1 v2 v3 v4 : Nat)
    (hv0 : val128 p0.1 p0.2 = v0) (hv1 : val128 p1.1 p1.2 = v1)
    (hv2 : val128 p2.1 p2.2 = v2) (hv3 : val128 p3.1 p3.2 = v3)
    (hv4 : val128 p4.1 p4.2 = v4)
    (hsum : v0 + v1 + v2 + v3 + v4 < 2 ^ 113) :
    let sa_lo := u64AddCarry p3.2 p4.2 (0 : U64)
    let sa_hi := u64AddCarry p3.1 p4.1 (u8ToU64 (u64ToU8 sa_lo.2))
    let sb_lo := u64AddCarry p2.2 sa_lo.1 (0 : U64)
    let sb_hi := u64AddCarry p2.1 sa_hi.1 (u8ToU64 (u64ToU8 sb_lo.2))
    let sc_lo := u64AddCarry p1.2 sb_lo.1 (0 : U64)
    let sc_hi := u64AddCarry p1.1 sb_hi.1 (u8ToU64 (u64ToU8 sc_lo.2))
    let c_lo := u64AddCarry p0.2 sc_lo.1 (0 : U64)
    let c_hi := u64AddCarry p0.1 sc_hi.1 (u8ToU64 (u64ToU8 c_lo.2))
    val128 c_hi.1 c_lo.1 = v0 + v1 + v2 + v3 + v4 := by
  have hsa := add128_eq' _ _ _ _ _ _ hv3 hv4 (by omega)
  have hsb := add128_eq' _ _ _ _ _ _ hv2 hsa (by omega)
  have hsc := add128_eq' _ _ _ _ _ _ hv1 hsb (by omega)
  have hc := add128_eq' _ _ _ _ _ _ hv0 hsc (by omega)
  dsimp only; rw [hc]; omega

private theorem sum3_u128_spec (p0 p1 p2 : U64 × U64) (v0 v1 v2 : Nat)
    (hv0 : val128 p0.1 p0.2 = v0) (hv1 : val128 p1.1 p1.2 = v1)
    (hv2 : val128 p2.1 p2.2 = v2)
    (hsum : v0 + v1 + v2 < 2 ^ 113) :
    let sa_lo := u64AddCarry p1.2 p2.2 (0 : U64)
    let sa_hi := u64AddCarry p1.1 p2.1 (u8ToU64 (u64ToU8 sa_lo.2))
    let c_lo := u64AddCarry p0.2 sa_lo.1 (0 : U64)
    let c_hi := u64AddCarry p0.1 sa_hi.1 (u8ToU64 (u64ToU8 c_lo.2))
    val128 c_hi.1 c_lo.1 = v0 + v1 + v2 := by
  have hsa := add128_eq' _ _ _ _ _ _ hv1 hv2 (by omega)
  have hc := add128_eq' _ _ _ _ _ _ hv0 hsa (by omega)
  dsimp only; rw [hc]; omega

private theorem sum5_lt_113 {v0 v1 v2 v3 v4 : Nat}
    (h0 : v0 < 19 * 2 ^ 106) (h1 : v1 < 19 * 2 ^ 106) (h2 : v2 < 19 * 2 ^ 106)
    (h3 : v3 < 19 * 2 ^ 106) (h4 : v4 < 19 * 2 ^ 106) :
    v0 + v1 + v2 + v3 + v4 < 2 ^ 113 := by omega

private theorem sum5_lt_109 {v0 v1 v2 v3 v4 : Nat}
    (h0 : v0 < 2 ^ 106) (h1 : v1 < 2 ^ 106) (h2 : v2 < 2 ^ 106)
    (h3 : v3 < 2 ^ 106) (h4 : v4 < 2 ^ 106) :
    v0 + v1 + v2 + v3 + v4 < 2 ^ 109 := by omega

private theorem sum3_lt_113 {v0 v1 v2 : Nat}
    (h0 : v0 < 38 * 2 ^ 106) (h1 : v1 < 38 * 2 ^ 106) (h2 : v2 < 38 * 2 ^ 106) :
    v0 + v1 + v2 < 2 ^ 113 := by omega

private theorem mul_double_eq (x y : Nat) : x * (y * 2) = x * y + y * x := by
  rw [show y * 2 = y + y from by omega, Nat.mul_add, Nat.mul_comm x y]

private theorem mul_double19_eq (x y : Nat) : x * (y * 19 * 2) = x * (y * 19) + y * (x * 19) := by
  rw [show y * 19 * 2 = y * 19 + y * 19 from by omega, Nat.mul_add]
  congr 1; rw [← Nat.mul_assoc, Nat.mul_comm x y, Nat.mul_assoc]

theorem fe_carry_mul_spec (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hb : feAt h arg2 b0 b1 b2 b3 b4)
    (hla : LooseBound a0 a1 a2 a3 a4) (hlb : LooseBound b0 b1 b2 b3 b4) :
    ∃ h', fe_carry_mul h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 =
          (eval51 a0 a1 a2 a3 a4 * eval51 b0 b1 b2 b3 b4) % p25519 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  rcases hla with ⟨la0, la1, la2, la3, la4⟩
  rcases hlb with ⟨lb0, lb1, lb2, lb3, lb4⟩
  have hm4 := mul19_u64_toNat b4 (Nat.lt_trans lb4 (by decide))
  have hm3 := mul19_u64_toNat b3 (Nat.lt_trans lb3 (by decide))
  have hm2 := mul19_u64_toNat b2 (Nat.lt_trans lb2 (by decide))
  have hm1 := mul19_u64_toNat b1 (Nat.lt_trans lb1 (by decide))
  -- All 25 partial products
  let p44 := u64MulHiLo a4 (b4 * (19 : U64))
  let p43 := u64MulHiLo a4 (b3 * (19 : U64))
  let p42 := u64MulHiLo a4 (b2 * (19 : U64))
  let p41 := u64MulHiLo a4 (b1 * (19 : U64))
  let p34 := u64MulHiLo a3 (b4 * (19 : U64))
  let p33 := u64MulHiLo a3 (b3 * (19 : U64))
  let p32 := u64MulHiLo a3 (b2 * (19 : U64))
  let p24 := u64MulHiLo a2 (b4 * (19 : U64))
  let p23 := u64MulHiLo a2 (b3 * (19 : U64))
  let p14 := u64MulHiLo a1 (b4 * (19 : U64))
  let p40 := u64MulHiLo a4 b0
  let p31 := u64MulHiLo a3 b1
  let p30 := u64MulHiLo a3 b0
  let p22 := u64MulHiLo a2 b2
  let p21 := u64MulHiLo a2 b1
  let p20 := u64MulHiLo a2 b0
  let p13 := u64MulHiLo a1 b3
  let p12 := u64MulHiLo a1 b2
  let p11 := u64MulHiLo a1 b1
  let p10 := u64MulHiLo a1 b0
  let p04 := u64MulHiLo a0 b4
  let p03 := u64MulHiLo a0 b3
  let p02 := u64MulHiLo a0 b2
  let p01 := u64MulHiLo a0 b1
  let p00 := u64MulHiLo a0 b0
  have hv44 : val128 p44.1 p44.2 = a4.toNat * (b4.toNat * 19) := hm4 ▸ val128_u64MulHiLo a4 _
  have hv43 : val128 p43.1 p43.2 = a4.toNat * (b3.toNat * 19) := hm3 ▸ val128_u64MulHiLo a4 _
  have hv42 : val128 p42.1 p42.2 = a4.toNat * (b2.toNat * 19) := hm2 ▸ val128_u64MulHiLo a4 _
  have hv41 : val128 p41.1 p41.2 = a4.toNat * (b1.toNat * 19) := hm1 ▸ val128_u64MulHiLo a4 _
  have hv34 : val128 p34.1 p34.2 = a3.toNat * (b4.toNat * 19) := hm4 ▸ val128_u64MulHiLo a3 _
  have hv33 : val128 p33.1 p33.2 = a3.toNat * (b3.toNat * 19) := hm3 ▸ val128_u64MulHiLo a3 _
  have hv32 : val128 p32.1 p32.2 = a3.toNat * (b2.toNat * 19) := hm2 ▸ val128_u64MulHiLo a3 _
  have hv24 : val128 p24.1 p24.2 = a2.toNat * (b4.toNat * 19) := hm4 ▸ val128_u64MulHiLo a2 _
  have hv23 : val128 p23.1 p23.2 = a2.toNat * (b3.toNat * 19) := hm3 ▸ val128_u64MulHiLo a2 _
  have hv14 : val128 p14.1 p14.2 = a1.toNat * (b4.toNat * 19) := hm4 ▸ val128_u64MulHiLo a1 _
  have hv40 : val128 p40.1 p40.2 = a4.toNat * b0.toNat := val128_u64MulHiLo a4 b0
  have hv31 : val128 p31.1 p31.2 = a3.toNat * b1.toNat := val128_u64MulHiLo a3 b1
  have hv30 : val128 p30.1 p30.2 = a3.toNat * b0.toNat := val128_u64MulHiLo a3 b0
  have hv22 : val128 p22.1 p22.2 = a2.toNat * b2.toNat := val128_u64MulHiLo a2 b2
  have hv21 : val128 p21.1 p21.2 = a2.toNat * b1.toNat := val128_u64MulHiLo a2 b1
  have hv20 : val128 p20.1 p20.2 = a2.toNat * b0.toNat := val128_u64MulHiLo a2 b0
  have hv13 : val128 p13.1 p13.2 = a1.toNat * b3.toNat := val128_u64MulHiLo a1 b3
  have hv12 : val128 p12.1 p12.2 = a1.toNat * b2.toNat := val128_u64MulHiLo a1 b2
  have hv11 : val128 p11.1 p11.2 = a1.toNat * b1.toNat := val128_u64MulHiLo a1 b1
  have hv10 : val128 p10.1 p10.2 = a1.toNat * b0.toNat := val128_u64MulHiLo a1 b0
  have hv04 : val128 p04.1 p04.2 = a0.toNat * b4.toNat := val128_u64MulHiLo a0 b4
  have hv03 : val128 p03.1 p03.2 = a0.toNat * b3.toNat := val128_u64MulHiLo a0 b3
  have hv02 : val128 p02.1 p02.2 = a0.toNat * b2.toNat := val128_u64MulHiLo a0 b2
  have hv01 : val128 p01.1 p01.2 = a0.toNat * b1.toNat := val128_u64MulHiLo a0 b1
  have hv00 : val128 p00.1 p00.2 = a0.toNat * b0.toNat := val128_u64MulHiLo a0 b0
  have lift19 {v : Nat} (h : v < 2 ^ 106) : v < 19 * 2 ^ 106 := Nat.lt_trans h (by decide)
  -- Column 0
  let c0 := a0.toNat * b0.toNat + a1.toNat * (b4.toNat * 19) + a2.toNat * (b3.toNat * 19) +
    a3.toNat * (b2.toNat * 19) + a4.toNat * (b1.toNat * 19)
  have hc0_lt : c0 < 2 ^ 113 := sum5_lt_113 (lift19 (mul_bound53 _ _ la0 lb0))
    (mul_bound53_k _ _ 19 la1 lb4 (by decide)) (mul_bound53_k _ _ 19 la2 lb3 (by decide))
    (mul_bound53_k _ _ 19 la3 lb2 (by decide)) (mul_bound53_k _ _ 19 la4 lb1 (by decide))
  have hc0_eq := sum5_u128_spec p00 p14 p23 p32 p41 _ _ _ _ _ hv00 hv14 hv23 hv32 hv41 hc0_lt
  dsimp only at hc0_eq
  let s0a_lo := u64AddCarry p32.2 p41.2 (0 : U64)
  let s0a_hi := u64AddCarry p32.1 p41.1 (u8ToU64 (u64ToU8 s0a_lo.2))
  let s0b_lo := u64AddCarry p23.2 s0a_lo.1 (0 : U64)
  let s0b_hi := u64AddCarry p23.1 s0a_hi.1 (u8ToU64 (u64ToU8 s0b_lo.2))
  let s0c_lo := u64AddCarry p14.2 s0b_lo.1 (0 : U64)
  let s0c_hi := u64AddCarry p14.1 s0b_hi.1 (u8ToU64 (u64ToU8 s0c_lo.2))
  let c0_lo := u64AddCarry p00.2 s0c_lo.1 (0 : U64)
  let c0_hi := u64AddCarry p00.1 s0c_hi.1 (u8ToU64 (u64ToU8 c0_lo.2))
  change val128 c0_hi.1 c0_lo.1 = c0 at hc0_eq
  have hc0_hi_lt : c0_hi.1.toNat < 2 ^ 51 :=
    hi_lt_of_val128_lt hc0_eq (Nat.lt_trans hc0_lt (by decide))
  have hsp0 := split128_51_eq c0_hi.1 c0_lo.1 hc0_hi_lt
  let x67 := (c0_lo.1 >>> (51 : U64)) ||| ((c0_hi.1 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let x68 := c0_lo.1 &&& (2251799813685247 : U64)
  have hx67 : x67.toNat = c0 / 2 ^ 51 := by rw [← hc0_eq]; exact hsp0.1
  have hx68 : x68.toNat = c0 % 2 ^ 51 := by rw [← hc0_eq]; exact hsp0.2.1
  -- Column 4
  let c4 := a0.toNat * b4.toNat + a1.toNat * b3.toNat + a2.toNat * b2.toNat +
    a3.toNat * b1.toNat + a4.toNat * b0.toNat
  have hc4_lt : c4 < 2 ^ 109 := sum5_lt_109 (mul_bound53 _ _ la0 lb4) (mul_bound53 _ _ la1 lb3)
    (mul_bound53 _ _ la2 lb2) (mul_bound53 _ _ la3 lb1) (mul_bound53 _ _ la4 lb0)
  have hc4_eq := sum5_u128_spec p04 p13 p22 p31 p40 _ _ _ _ _ hv04 hv13 hv22 hv31 hv40
    (Nat.lt_trans hc4_lt (by decide))
  dsimp only at hc4_eq
  let s4a_lo := u64AddCarry p31.2 p40.2 (0 : U64)
  let s4a_hi := u64AddCarry p31.1 p40.1 (u8ToU64 (u64ToU8 s4a_lo.2))
  let s4b_lo := u64AddCarry p22.2 s4a_lo.1 (0 : U64)
  let s4b_hi := u64AddCarry p22.1 s4a_hi.1 (u8ToU64 (u64ToU8 s4b_lo.2))
  let s4c_lo := u64AddCarry p13.2 s4b_lo.1 (0 : U64)
  let s4c_hi := u64AddCarry p13.1 s4b_hi.1 (u8ToU64 (u64ToU8 s4c_lo.2))
  let c4_lo := u64AddCarry p04.2 s4c_lo.1 (0 : U64)
  let c4_hi := u64AddCarry p04.1 s4c_hi.1 (u8ToU64 (u64ToU8 c4_lo.2))
  -- Column 3
  let c3 := a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat +
    a3.toNat * b0.toNat + a4.toNat * (b4.toNat * 19)
  have hc3_lt : c3 < 2 ^ 113 := sum5_lt_113 (lift19 (mul_bound53 _ _ la0 lb3))
    (lift19 (mul_bound53 _ _ la1 lb2)) (lift19 (mul_bound53 _ _ la2 lb1))
    (lift19 (mul_bound53 _ _ la3 lb0)) (mul_bound53_k _ _ 19 la4 lb4 (by decide))
  have hc3_eq := sum5_u128_spec p03 p12 p21 p30 p44 _ _ _ _ _ hv03 hv12 hv21 hv30 hv44 hc3_lt
  dsimp only at hc3_eq
  let s3a_lo := u64AddCarry p30.2 p44.2 (0 : U64)
  let s3a_hi := u64AddCarry p30.1 p44.1 (u8ToU64 (u64ToU8 s3a_lo.2))
  let s3b_lo := u64AddCarry p21.2 s3a_lo.1 (0 : U64)
  let s3b_hi := u64AddCarry p21.1 s3a_hi.1 (u8ToU64 (u64ToU8 s3b_lo.2))
  let s3c_lo := u64AddCarry p12.2 s3b_lo.1 (0 : U64)
  let s3c_hi := u64AddCarry p12.1 s3b_hi.1 (u8ToU64 (u64ToU8 s3c_lo.2))
  let c3_lo := u64AddCarry p03.2 s3c_lo.1 (0 : U64)
  let c3_hi := u64AddCarry p03.1 s3c_hi.1 (u8ToU64 (u64ToU8 c3_lo.2))
  -- Column 2
  let c2 := a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat +
    a3.toNat * (b4.toNat * 19) + a4.toNat * (b3.toNat * 19)
  have hc2_lt : c2 < 2 ^ 113 := sum5_lt_113 (lift19 (mul_bound53 _ _ la0 lb2))
    (lift19 (mul_bound53 _ _ la1 lb1)) (lift19 (mul_bound53 _ _ la2 lb0))
    (mul_bound53_k _ _ 19 la3 lb4 (by decide)) (mul_bound53_k _ _ 19 la4 lb3 (by decide))
  have hc2_eq := sum5_u128_spec p02 p11 p20 p34 p43 _ _ _ _ _ hv02 hv11 hv20 hv34 hv43 hc2_lt
  dsimp only at hc2_eq
  let s2a_lo := u64AddCarry p34.2 p43.2 (0 : U64)
  let s2a_hi := u64AddCarry p34.1 p43.1 (u8ToU64 (u64ToU8 s2a_lo.2))
  let s2b_lo := u64AddCarry p20.2 s2a_lo.1 (0 : U64)
  let s2b_hi := u64AddCarry p20.1 s2a_hi.1 (u8ToU64 (u64ToU8 s2b_lo.2))
  let s2c_lo := u64AddCarry p11.2 s2b_lo.1 (0 : U64)
  let s2c_hi := u64AddCarry p11.1 s2b_hi.1 (u8ToU64 (u64ToU8 s2c_lo.2))
  let c2_lo := u64AddCarry p02.2 s2c_lo.1 (0 : U64)
  let c2_hi := u64AddCarry p02.1 s2c_hi.1 (u8ToU64 (u64ToU8 c2_lo.2))
  -- Column 1
  let c1 := a0.toNat * b1.toNat + a1.toNat * b0.toNat + a2.toNat * (b4.toNat * 19) +
    a3.toNat * (b3.toNat * 19) + a4.toNat * (b2.toNat * 19)
  have hc1_lt : c1 < 2 ^ 113 := sum5_lt_113 (lift19 (mul_bound53 _ _ la0 lb1))
    (lift19 (mul_bound53 _ _ la1 lb0)) (mul_bound53_k _ _ 19 la2 lb4 (by decide))
    (mul_bound53_k _ _ 19 la3 lb3 (by decide)) (mul_bound53_k _ _ 19 la4 lb2 (by decide))
  have hc1_eq := sum5_u128_spec p01 p10 p24 p33 p42 _ _ _ _ _ hv01 hv10 hv24 hv33 hv42 hc1_lt
  dsimp only at hc1_eq
  let s1a_lo := u64AddCarry p33.2 p42.2 (0 : U64)
  let s1a_hi := u64AddCarry p33.1 p42.1 (u8ToU64 (u64ToU8 s1a_lo.2))
  let s1b_lo := u64AddCarry p24.2 s1a_lo.1 (0 : U64)
  let s1b_hi := u64AddCarry p24.1 s1a_hi.1 (u8ToU64 (u64ToU8 s1b_lo.2))
  let s1c_lo := u64AddCarry p10.2 s1b_lo.1 (0 : U64)
  let s1c_hi := u64AddCarry p10.1 s1b_hi.1 (u8ToU64 (u64ToU8 s1c_lo.2))
  let c1_lo := u64AddCarry p01.2 s1c_lo.1 (0 : U64)
  let c1_hi := u64AddCarry p01.1 s1c_hi.1 (u8ToU64 (u64ToU8 c1_lo.2))
  -- Apply shared carry chain
  have ⟨htb, hmod⟩ := carry5U128_spec x67 x68 c1_lo.1 c1_hi.1 c2_lo.1 c2_hi.1 c3_lo.1 c3_hi.1 c4_lo.1 c4_hi.1
    c0 c1 c2 c3 c4 hx67 hx68 hc1_eq hc2_eq hc3_eq hc4_eq hc0_lt hc1_lt hc2_lt hc3_lt hc4_lt
  let res := carry5U128 x67 x68 c1_lo.1 c1_hi.1 c2_lo.1 c2_hi.1 c3_lo.1 c3_hi.1 c4_lo.1 c4_hi.1
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFeLimbs_spec hout res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2
  refine ⟨h', ?_, halloc', hfr, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2, hat', htb, ?_⟩
  · unfold fe_carry_mul
    simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, u64Shr_51, u64Shl_13, bind_ok_eq, result_bind_pure]
    exact hw
  · rw [hmod]
    unfold eval51
    exact mul_columns_mod_p25519 a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat
      b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat

private theorem sq_rearr0 (u v w x y : Nat) : u + (v + y) + (w + x) = u + v + w + x + y := by omega
private theorem sq_rearr4 (u v w x y : Nat) : (u + y) + (v + x) + w = u + v + w + x + y := by omega
private theorem sq_rearr3 (u v w x y : Nat) : (u + x) + (v + w) + y = u + v + w + x + y := by omega
private theorem sq_rearr2 (u v w x y : Nat) : (u + w) + v + (x + y) = u + v + w + x + y := by omega
private theorem sq_rearr1 (u v w x y : Nat) : (u + v) + (w + y) + x = u + v + w + x + y := by omega

theorem fe_carry_square_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hla : LooseBound a0 a1 a2 a3 a4) :
    ∃ h', fe_carry_square h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 =
          (eval51 a0 a1 a2 a3 a4 * eval51 a0 a1 a2 a3 a4) % p25519 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hla with ⟨la0, la1, la2, la3, la4⟩
  have mul2_eq (x : U64) (hx : x.toNat < 2 ^ 60) : (x * (2 : U64)).toNat = x.toNat * 2 := by
    rw [u64_mul_toNat, show (2 : U64).toNat = 2 from rfl]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hx (by decide)) (by decide))
  let x1 := a4 * (19 : U64)
  let x2 := x1 * (2 : U64)
  let x3 := a4 * (2 : U64)
  let x4 := a3 * (19 : U64)
  let x5 := x4 * (2 : U64)
  let x6 := a3 * (2 : U64)
  let x7 := a2 * (2 : U64)
  let x8 := a1 * (2 : U64)
  have hx1 : x1.toNat = a4.toNat * 19 := mul19_u64_toNat a4 (Nat.lt_trans la4 (by decide))
  have hx2 : x2.toNat = a4.toNat * 19 * 2 := by
    have hlt1 : x1.toNat < 2 ^ 60 := hx1 ▸ Nat.lt_trans (Nat.mul_lt_mul_of_pos_right la4 (by decide : 0 < 19)) (by decide)
    exact hx1 ▸ mul2_eq x1 hlt1
  have hx3 : x3.toNat = a4.toNat * 2 := mul2_eq a4 (Nat.lt_trans la4 (by decide))
  have hx4 : x4.toNat = a3.toNat * 19 := mul19_u64_toNat a3 (Nat.lt_trans la3 (by decide))
  have hx5 : x5.toNat = a3.toNat * 19 * 2 := by
    have hlt4 : x4.toNat < 2 ^ 60 := hx4 ▸ Nat.lt_trans (Nat.mul_lt_mul_of_pos_right la3 (by decide : 0 < 19)) (by decide)
    exact hx4 ▸ mul2_eq x4 hlt4
  have hx6 : x6.toNat = a3.toNat * 2 := mul2_eq a3 (Nat.lt_trans la3 (by decide))
  have hx7 : x7.toNat = a2.toNat * 2 := mul2_eq a2 (Nat.lt_trans la2 (by decide))
  have hx8 : x8.toNat = a1.toNat * 2 := mul2_eq a1 (Nat.lt_trans la1 (by decide))
  let p4x1 := u64MulHiLo a4 x1
  let p3x2 := u64MulHiLo a3 x2
  let p3x4 := u64MulHiLo a3 x4
  let p2x2 := u64MulHiLo a2 x2
  let p2x5 := u64MulHiLo a2 x5
  let p22  := u64MulHiLo a2 a2
  let p1x2 := u64MulHiLo a1 x2
  let p1x6 := u64MulHiLo a1 x6
  let p1x7 := u64MulHiLo a1 x7
  let p11  := u64MulHiLo a1 a1
  let p0x3 := u64MulHiLo a0 x3
  let p0x6 := u64MulHiLo a0 x6
  let p0x7 := u64MulHiLo a0 x7
  let p0x8 := u64MulHiLo a0 x8
  let p00  := u64MulHiLo a0 a0
  have hv4x1 : val128 p4x1.1 p4x1.2 = a4.toNat * (a4.toNat * 19) := hx1 ▸ val128_u64MulHiLo a4 x1
  have hv3x2 : val128 p3x2.1 p3x2.2 = a3.toNat * (a4.toNat * 19 * 2) := hx2 ▸ val128_u64MulHiLo a3 x2
  have hv3x4 : val128 p3x4.1 p3x4.2 = a3.toNat * (a3.toNat * 19) := hx4 ▸ val128_u64MulHiLo a3 x4
  have hv2x2 : val128 p2x2.1 p2x2.2 = a2.toNat * (a4.toNat * 19 * 2) := hx2 ▸ val128_u64MulHiLo a2 x2
  have hv2x5 : val128 p2x5.1 p2x5.2 = a2.toNat * (a3.toNat * 19 * 2) := hx5 ▸ val128_u64MulHiLo a2 x5
  have hv22  : val128 p22.1  p22.2  = a2.toNat * a2.toNat := val128_u64MulHiLo a2 a2
  have hv1x2 : val128 p1x2.1 p1x2.2 = a1.toNat * (a4.toNat * 19 * 2) := hx2 ▸ val128_u64MulHiLo a1 x2
  have hv1x6 : val128 p1x6.1 p1x6.2 = a1.toNat * (a3.toNat * 2) := hx6 ▸ val128_u64MulHiLo a1 x6
  have hv1x7 : val128 p1x7.1 p1x7.2 = a1.toNat * (a2.toNat * 2) := hx7 ▸ val128_u64MulHiLo a1 x7
  have hv11  : val128 p11.1  p11.2  = a1.toNat * a1.toNat := val128_u64MulHiLo a1 a1
  have hv0x3 : val128 p0x3.1 p0x3.2 = a0.toNat * (a4.toNat * 2) := hx3 ▸ val128_u64MulHiLo a0 x3
  have hv0x6 : val128 p0x6.1 p0x6.2 = a0.toNat * (a3.toNat * 2) := hx6 ▸ val128_u64MulHiLo a0 x6
  have hv0x7 : val128 p0x7.1 p0x7.2 = a0.toNat * (a2.toNat * 2) := hx7 ▸ val128_u64MulHiLo a0 x7
  have hv0x8 : val128 p0x8.1 p0x8.2 = a0.toNat * (a1.toNat * 2) := hx8 ▸ val128_u64MulHiLo a0 x8
  have hv00  : val128 p00.1  p00.2  = a0.toNat * a0.toNat := val128_u64MulHiLo a0 a0
  have l38_1 {v : Nat} (h : v < 2 ^ 106) : v < 38 * 2 ^ 106 := Nat.lt_trans h (by decide)
  have l38_2 {v : Nat} (h : v < 2 * 2 ^ 106) : v < 38 * 2 ^ 106 := Nat.lt_trans h (by decide)
  have l38_19 {v : Nat} (h : v < 19 * 2 ^ 106) : v < 38 * 2 ^ 106 := Nat.lt_trans h (by decide)
  have hb38 (x y : Nat) (hx : x < 2 ^ 53) (hy : y < 2 ^ 53) : x * (y * 19 * 2) < 38 * 2 ^ 106 := by
    rw [Nat.mul_assoc y 19 2]; exact mul_bound53_k x y 38 hx hy (by decide)
  have l19_1 {v : Nat} (h : v < 2 ^ 106) : v < 19 * 2 ^ 106 := Nat.lt_trans h (by decide)
  -- Col 0
  have hs0_lt := sum3_lt_113 (l38_1 (mul_bound53 _ _ la0 la0)) (hb38 _ _ la1 la4) (hb38 _ _ la2 la3)
  have hc0_raw := sum3_u128_spec p00 p1x2 p2x5 _ _ _ hv00 hv1x2 hv2x5 hs0_lt
  dsimp only at hc0_raw
  let s0a_lo := u64AddCarry p1x2.2 p2x5.2 (0 : U64)
  let s0a_hi := u64AddCarry p1x2.1 p2x5.1 (u8ToU64 (u64ToU8 s0a_lo.2))
  let c0_lo := u64AddCarry p00.2 s0a_lo.1 (0 : U64)
  let c0_hi := u64AddCarry p00.1 s0a_hi.1 (u8ToU64 (u64ToU8 c0_lo.2))
  let c0 := a0.toNat * a0.toNat + a1.toNat * (a4.toNat * 19) + a2.toNat * (a3.toNat * 19) +
    a3.toNat * (a2.toNat * 19) + a4.toNat * (a1.toNat * 19)
  have hc0_eq : val128 c0_hi.1 c0_lo.1 = c0 := by
    rw [hc0_raw, mul_double19_eq, mul_double19_eq]; exact sq_rearr0 _ _ _ _ _
  have hc0_lt : c0 < 2 ^ 113 := sum5_lt_113 (l19_1 (mul_bound53 _ _ la0 la0))
    (mul_bound53_k _ _ 19 la1 la4 (by decide)) (mul_bound53_k _ _ 19 la2 la3 (by decide))
    (mul_bound53_k _ _ 19 la3 la2 (by decide)) (mul_bound53_k _ _ 19 la4 la1 (by decide))
  have hc0_hi_lt : c0_hi.1.toNat < 2 ^ 51 :=
    hi_lt_of_val128_lt hc0_eq (Nat.lt_trans hc0_lt (by decide))
  have hsp0 := split128_51_eq c0_hi.1 c0_lo.1 hc0_hi_lt
  let x47 := (c0_lo.1 >>> (51 : U64)) ||| ((c0_hi.1 <<< (13 : U64)) &&& (18446744073709551615 : U64))
  let x48 := c0_lo.1 &&& (2251799813685247 : U64)
  have hx47 : x47.toNat = c0 / 2 ^ 51 := hc0_eq ▸ hsp0.1
  have hx48 : x48.toNat = c0 % 2 ^ 51 := hc0_eq ▸ hsp0.2.1
  -- Col 4
  have hs4_lt := sum3_lt_113 (l38_2 (mul_bound53_k _ _ 2 la0 la4 (by decide)))
    (l38_2 (mul_bound53_k _ _ 2 la1 la3 (by decide))) (l38_1 (mul_bound53 _ _ la2 la2))
  have hc4_raw := sum3_u128_spec p0x3 p1x6 p22 _ _ _ hv0x3 hv1x6 hv22 hs4_lt
  dsimp only at hc4_raw
  let s4a_lo := u64AddCarry p1x6.2 p22.2 (0 : U64)
  let s4a_hi := u64AddCarry p1x6.1 p22.1 (u8ToU64 (u64ToU8 s4a_lo.2))
  let c4_lo := u64AddCarry p0x3.2 s4a_lo.1 (0 : U64)
  let c4_hi := u64AddCarry p0x3.1 s4a_hi.1 (u8ToU64 (u64ToU8 c4_lo.2))
  let c4 := a0.toNat * a4.toNat + a1.toNat * a3.toNat + a2.toNat * a2.toNat +
    a3.toNat * a1.toNat + a4.toNat * a0.toNat
  have hc4_eq : val128 c4_hi.1 c4_lo.1 = c4 := by
    rw [hc4_raw, mul_double_eq, mul_double_eq]; exact sq_rearr4 _ _ _ _ _
  have hc4_lt : c4 < 2 ^ 109 := sum5_lt_109 (mul_bound53 _ _ la0 la4) (mul_bound53 _ _ la1 la3)
    (mul_bound53 _ _ la2 la2) (mul_bound53 _ _ la3 la1) (mul_bound53 _ _ la4 la0)
  -- Col 3
  have hs3_lt := sum3_lt_113 (l38_2 (mul_bound53_k _ _ 2 la0 la3 (by decide)))
    (l38_2 (mul_bound53_k _ _ 2 la1 la2 (by decide))) (l38_19 (mul_bound53_k _ _ 19 la4 la4 (by decide)))
  have hc3_raw := sum3_u128_spec p0x6 p1x7 p4x1 _ _ _ hv0x6 hv1x7 hv4x1 hs3_lt
  dsimp only at hc3_raw
  let s3a_lo := u64AddCarry p1x7.2 p4x1.2 (0 : U64)
  let s3a_hi := u64AddCarry p1x7.1 p4x1.1 (u8ToU64 (u64ToU8 s3a_lo.2))
  let c3_lo := u64AddCarry p0x6.2 s3a_lo.1 (0 : U64)
  let c3_hi := u64AddCarry p0x6.1 s3a_hi.1 (u8ToU64 (u64ToU8 c3_lo.2))
  let c3 := a0.toNat * a3.toNat + a1.toNat * a2.toNat + a2.toNat * a1.toNat +
    a3.toNat * a0.toNat + a4.toNat * (a4.toNat * 19)
  have hc3_eq : val128 c3_hi.1 c3_lo.1 = c3 := by
    rw [hc3_raw, mul_double_eq, mul_double_eq]; exact sq_rearr3 _ _ _ _ _
  have hc3_lt : c3 < 2 ^ 113 := sum5_lt_113 (l19_1 (mul_bound53 _ _ la0 la3))
    (l19_1 (mul_bound53 _ _ la1 la2)) (l19_1 (mul_bound53 _ _ la2 la1))
    (l19_1 (mul_bound53 _ _ la3 la0)) (mul_bound53_k _ _ 19 la4 la4 (by decide))
  -- Col 2
  have hs2_lt := sum3_lt_113 (l38_2 (mul_bound53_k _ _ 2 la0 la2 (by decide)))
    (l38_1 (mul_bound53 _ _ la1 la1)) (hb38 _ _ la3 la4)
  have hc2_raw := sum3_u128_spec p0x7 p11 p3x2 _ _ _ hv0x7 hv11 hv3x2 hs2_lt
  dsimp only at hc2_raw
  let s2a_lo := u64AddCarry p11.2 p3x2.2 (0 : U64)
  let s2a_hi := u64AddCarry p11.1 p3x2.1 (u8ToU64 (u64ToU8 s2a_lo.2))
  let c2_lo := u64AddCarry p0x7.2 s2a_lo.1 (0 : U64)
  let c2_hi := u64AddCarry p0x7.1 s2a_hi.1 (u8ToU64 (u64ToU8 c2_lo.2))
  let c2 := a0.toNat * a2.toNat + a1.toNat * a1.toNat + a2.toNat * a0.toNat +
    a3.toNat * (a4.toNat * 19) + a4.toNat * (a3.toNat * 19)
  have hc2_eq : val128 c2_hi.1 c2_lo.1 = c2 := by
    rw [hc2_raw, mul_double_eq, mul_double19_eq]; exact sq_rearr2 _ _ _ _ _
  have hc2_lt : c2 < 2 ^ 113 := sum5_lt_113 (l19_1 (mul_bound53 _ _ la0 la2))
    (l19_1 (mul_bound53 _ _ la1 la1)) (l19_1 (mul_bound53 _ _ la2 la0))
    (mul_bound53_k _ _ 19 la3 la4 (by decide)) (mul_bound53_k _ _ 19 la4 la3 (by decide))
  -- Col 1
  have hs1_lt := sum3_lt_113 (l38_2 (mul_bound53_k _ _ 2 la0 la1 (by decide)))
    (hb38 _ _ la2 la4) (l38_19 (mul_bound53_k _ _ 19 la3 la3 (by decide)))
  have hc1_raw := sum3_u128_spec p0x8 p2x2 p3x4 _ _ _ hv0x8 hv2x2 hv3x4 hs1_lt
  dsimp only at hc1_raw
  let s1a_lo := u64AddCarry p2x2.2 p3x4.2 (0 : U64)
  let s1a_hi := u64AddCarry p2x2.1 p3x4.1 (u8ToU64 (u64ToU8 s1a_lo.2))
  let c1_lo := u64AddCarry p0x8.2 s1a_lo.1 (0 : U64)
  let c1_hi := u64AddCarry p0x8.1 s1a_hi.1 (u8ToU64 (u64ToU8 c1_lo.2))
  let c1 := a0.toNat * a1.toNat + a1.toNat * a0.toNat + a2.toNat * (a4.toNat * 19) +
    a3.toNat * (a3.toNat * 19) + a4.toNat * (a2.toNat * 19)
  have hc1_eq : val128 c1_hi.1 c1_lo.1 = c1 := by
    rw [hc1_raw, mul_double_eq, mul_double19_eq]; exact sq_rearr1 _ _ _ _ _
  have hc1_lt : c1 < 2 ^ 113 := sum5_lt_113 (l19_1 (mul_bound53 _ _ la0 la1))
    (l19_1 (mul_bound53 _ _ la1 la0)) (mul_bound53_k _ _ 19 la2 la4 (by decide))
    (mul_bound53_k _ _ 19 la3 la3 (by decide)) (mul_bound53_k _ _ 19 la4 la2 (by decide))
  have ⟨htb, hmod⟩ := carry5U128_spec x47 x48 c1_lo.1 c1_hi.1 c2_lo.1 c2_hi.1 c3_lo.1 c3_hi.1 c4_lo.1 c4_hi.1
    c0 c1 c2 c3 c4 hx47 hx48 hc1_eq hc2_eq hc3_eq hc4_eq hc0_lt hc1_lt hc2_lt hc3_lt hc4_lt
  let res := carry5U128 x47 x48 c1_lo.1 c1_hi.1 c2_lo.1 c2_hi.1 c3_lo.1 c3_hi.1 c4_lo.1 c4_hi.1
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFeLimbs_spec hout res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2
  refine ⟨h', ?_, halloc', hfr, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2, hat', htb, ?_⟩
  · unfold fe_carry_square
    simp only [ha0, ha1, ha2, ha3, ha4, u64Shr_51, u64Shl_13, bind_ok_eq, result_bind_pure]
    exact hw
  · rw [hmod]
    unfold eval51
    exact mul_columns_mod_p25519 a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat
      a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat

theorem fe_sqrt_m1_square_mod_p25519 :
    (eval51 feSqrtM1Limbs.1 feSqrtM1Limbs.2.1 feSqrtM1Limbs.2.2.1 feSqrtM1Limbs.2.2.2.1 feSqrtM1Limbs.2.2.2.2 *
     eval51 feSqrtM1Limbs.1 feSqrtM1Limbs.2.1 feSqrtM1Limbs.2.2.1 feSqrtM1Limbs.2.2.2.1 feSqrtM1Limbs.2.2.2.2) %
      p25519 = p25519 - 1 := by
  decide

private def Bytes32WriteInv (h0 h : SepHeap) (p : Ptr) (bs : Fin 32 → U8) (k : Nat) : Prop :=
  bytes32Alloc h p ∧ (∀ a ≠ p.alloc, h a = h0 a) ∧
  ∀ i (hi : i < 32), i < k → readArrByte h p 32 (Int64.ofInt (i : Int)) = .ok (bs ⟨i, hi⟩)

private theorem bytes32WriteInv_init {h : SepHeap} {p : Ptr} (hp : bytes32Alloc h p) (bs : Fin 32 → U8) :
    Bytes32WriteInv h h p bs 0 :=
  ⟨hp, fun _ _ => rfl, fun _ _ hlt => by omega⟩

private theorem bytes32WriteInv_step {h0 h : SepHeap} {p : Ptr} {bs : Fin 32 → U8} {k : Nat}
    (hk : k < 32) (idx : I64) (hidx : Int64.ofInt (k : Int) = idx)
    (v : U8) (hv : v = bs ⟨k, hk⟩) (hinv : Bytes32WriteInv h0 h p bs k) :
    ∃ h', writeArrByte h p 32 idx v = .ok h' ∧ Bytes32WriteInv h0 h' p bs (k + 1) := by
  rcases hinv with ⟨⟨hp0, blk, hlk, hsz⟩, hfr, hprev⟩
  obtain ⟨h', blk', hw, hlk', hsz', hfr', hoth, hself⟩ :=
    writeArrByte_step (k := k) (v := v) hp0 hlk hsz hk
  refine ⟨h', by rw [← hidx]; exact hw, ⟨hp0, blk', hlk', by omega⟩,
    fun a ha => by rw [hfr' a ha, hfr a ha], fun i hi hlt => ?_⟩
  by_cases heq : i = k
  · subst heq; rw [hself, hv]
  · rw [hoth i hi heq, hprev i hi (by omega)]

private theorem evalBytes32_eq_sum (bs : Fin 32 → U8) :
    evalBytes32 bs =
      (bs ⟨0, by decide⟩).toNat + (bs ⟨1, by decide⟩).toNat * 2 ^ 8 +
      (bs ⟨2, by decide⟩).toNat * 2 ^ 16 + (bs ⟨3, by decide⟩).toNat * 2 ^ 24 +
      (bs ⟨4, by decide⟩).toNat * 2 ^ 32 + (bs ⟨5, by decide⟩).toNat * 2 ^ 40 +
      (bs ⟨6, by decide⟩).toNat * 2 ^ 48 + (bs ⟨7, by decide⟩).toNat * 2 ^ 56 +
      (bs ⟨8, by decide⟩).toNat * 2 ^ 64 + (bs ⟨9, by decide⟩).toNat * 2 ^ 72 +
      (bs ⟨10, by decide⟩).toNat * 2 ^ 80 + (bs ⟨11, by decide⟩).toNat * 2 ^ 88 +
      (bs ⟨12, by decide⟩).toNat * 2 ^ 96 + (bs ⟨13, by decide⟩).toNat * 2 ^ 104 +
      (bs ⟨14, by decide⟩).toNat * 2 ^ 112 + (bs ⟨15, by decide⟩).toNat * 2 ^ 120 +
      (bs ⟨16, by decide⟩).toNat * 2 ^ 128 + (bs ⟨17, by decide⟩).toNat * 2 ^ 136 +
      (bs ⟨18, by decide⟩).toNat * 2 ^ 144 + (bs ⟨19, by decide⟩).toNat * 2 ^ 152 +
      (bs ⟨20, by decide⟩).toNat * 2 ^ 160 + (bs ⟨21, by decide⟩).toNat * 2 ^ 168 +
      (bs ⟨22, by decide⟩).toNat * 2 ^ 176 + (bs ⟨23, by decide⟩).toNat * 2 ^ 184 +
      (bs ⟨24, by decide⟩).toNat * 2 ^ 192 + (bs ⟨25, by decide⟩).toNat * 2 ^ 200 +
      (bs ⟨26, by decide⟩).toNat * 2 ^ 208 + (bs ⟨27, by decide⟩).toNat * 2 ^ 216 +
      (bs ⟨28, by decide⟩).toNat * 2 ^ 224 + (bs ⟨29, by decide⟩).toNat * 2 ^ 232 +
      (bs ⟨30, by decide⟩).toNat * 2 ^ 240 + (bs ⟨31, by decide⟩).toNat * 2 ^ 248 := by
  simp only [evalBytes32, evalBytes32Aux, Nat.reduceLT, ↓reduceDIte, Nat.zero_add,
    Nat.mul_zero, Nat.pow_zero, Nat.mul_one]

private theorem chunks_to_eval51 (C0 C1 C2 C3 C4 c0 c1 c2 c3 l0 l1 l2 l3 l4 : Nat)
    (h0 : C0 + c0 * 2 ^ 48 = l0)
    (h1 : C1 + c1 * 2 ^ 48 = l1 * 8 + c0)
    (h2 : C2 + c2 * 2 ^ 56 = l2 * 64 + c1)
    (h3 : C3 + c3 * 2 ^ 48 = l3 * 2 + c2)
    (h4 : C4 = l4 * 16 + c3) :
    C0 + C1 * 2 ^ 48 + C2 * 2 ^ 96 + C3 * 2 ^ 152 + C4 * 2 ^ 200 =
      l0 + l1 * 2 ^ 51 + l2 * 2 ^ 102 + l3 * 2 ^ 153 + l4 * 2 ^ 204 := by
  omega

private theorem step_shr8 (w : U64) :
    ∃ w' : U64, u64Shr w (8 : U64) = .ok w' ∧ w' = w >>> (8 : U64) :=
  ⟨w >>> (8 : U64), u64Shr_lt (by decide), rfl⟩

private theorem step_shl (w k : U64) (hk : k.toNat < 64) :
    ∃ w' : U64, u64Shl w k = .ok w' ∧ w' = w <<< k :=
  ⟨w <<< k, u64Shl_lt hk, rfl⟩

private theorem step_shr51 (w : U64) :
    ∃ w' : U64, u64Shr w (51 : U64) = .ok w' ∧ w' = w >>> (51 : U64) :=
  ⟨w >>> (51 : U64), u64Shr_51 w, rfl⟩

private theorem unpack6_eq (w w1 w2 w3 w4 w5 w6 : U64) (hw : w.toNat < 2 ^ 56)
    (h1 : w1 = w >>> (8 : U64)) (h2 : w2 = w1 >>> (8 : U64))
    (h3 : w3 = w2 >>> (8 : U64)) (h4 : w4 = w3 >>> (8 : U64))
    (h5 : w5 = w4 >>> (8 : U64)) (h6 : w6 = w5 >>> (8 : U64)) :
    (u64ToU8 w &&& (255 : U8)).toNat +
      (u64ToU8 w1 &&& (255 : U8)).toNat * 2 ^ 8 +
      (u64ToU8 w2 &&& (255 : U8)).toNat * 2 ^ 16 +
      (u64ToU8 w3 &&& (255 : U8)).toNat * 2 ^ 24 +
      (u64ToU8 w4 &&& (255 : U8)).toNat * 2 ^ 32 +
      (u64ToU8 w5 &&& (255 : U8)).toNat * 2 ^ 40 +
      (u64ToU8 w6).toNat * 2 ^ 48 = w.toNat := by
  have e0 := u64ToU8_add_shr8 w; rw [← h1] at e0
  have e1 := u64ToU8_add_shr8 w1; rw [← h2] at e1
  have e2 := u64ToU8_add_shr8 w2; rw [← h3] at e2
  have e3 := u64ToU8_add_shr8 w3; rw [← h4] at e3
  have e4 := u64ToU8_add_shr8 w4; rw [← h5] at e4
  have e5 := u64ToU8_add_shr8 w5; rw [← h6] at e5
  have hw1 : w1.toNat = w.toNat / 2 ^ 8 := by rw [h1, u64_shr8]
  have hw2 : w2.toNat = w1.toNat / 2 ^ 8 := by rw [h2, u64_shr8]
  have hw3 : w3.toNat = w2.toNat / 2 ^ 8 := by rw [h3, u64_shr8]
  have hw4 : w4.toNat = w3.toNat / 2 ^ 8 := by rw [h4, u64_shr8]
  have hw5 : w5.toNat = w4.toNat / 2 ^ 8 := by rw [h5, u64_shr8]
  have hw6 : w6.toNat = w5.toNat / 2 ^ 8 := by rw [h6, u64_shr8]
  have h6_lt : w6.toNat < 2 ^ 8 := by omega
  have hc : (u64ToU8 w6).toNat = w6.toNat := by
    rw [u64ToU8_toNat]; exact Nat.mod_eq_of_lt h6_lt
  omega

private theorem unpack7_eq (w w1 w2 w3 w4 w5 w6 w7 : U64) (hw : w.toNat < 2 ^ 64)
    (h1 : w1 = w >>> (8 : U64)) (h2 : w2 = w1 >>> (8 : U64))
    (h3 : w3 = w2 >>> (8 : U64)) (h4 : w4 = w3 >>> (8 : U64))
    (h5 : w5 = w4 >>> (8 : U64)) (h6 : w6 = w5 >>> (8 : U64))
    (h7 : w7 = w6 >>> (8 : U64)) :
    (u64ToU8 w &&& (255 : U8)).toNat +
      (u64ToU8 w1 &&& (255 : U8)).toNat * 2 ^ 8 +
      (u64ToU8 w2 &&& (255 : U8)).toNat * 2 ^ 16 +
      (u64ToU8 w3 &&& (255 : U8)).toNat * 2 ^ 24 +
      (u64ToU8 w4 &&& (255 : U8)).toNat * 2 ^ 32 +
      (u64ToU8 w5 &&& (255 : U8)).toNat * 2 ^ 40 +
      (u64ToU8 w6 &&& (255 : U8)).toNat * 2 ^ 48 +
      (u64ToU8 w7).toNat * 2 ^ 56 = w.toNat := by
  have hw1 : w1.toNat < 2 ^ 56 := by rw [h1, u64_shr8]; omega
  have hsub := unpack6_eq w1 w2 w3 w4 w5 w6 w7 hw1 h2 h3 h4 h5 h6 h7
  have e0 := u64ToU8_add_shr8 w; rw [← h1] at e0
  omega

private theorem step_sub (A B X Y c c_out P Q s b : Int)
    (h1 : A - c * s = X - P)
    (h2 : B - c_out * b = Y - c - Q) :
    (A + B * s) - c_out * (b * s) = (X + Y * s) - (P + Q * s) := by
  have h2_mul : B * s - c_out * (b * s) = Y * s - c * s - Q * s := by
    rw [← Int.mul_assoc, ← Int.sub_mul, h2, Int.sub_mul, Int.sub_mul]
  omega

private theorem step_add (A o X x M m c c_out s b : Nat)
    (h1 : A + c * s = X + M)
    (h2 : o + c_out * b = c + x + m) :
    (A + o * s) + c_out * (b * s) = (X + x * s) + (M + m * s) := by
  have h2_mul : o * s + c_out * (b * s) = c * s + x * s + m * s := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, h2, Nat.add_mul, Nat.add_mul]
  omega

private theorem eval51_lt_255 (l0 l1 l2 l3 l4 : Nat)
    (h0 : l0 < 2 ^ 51) (h1 : l1 < 2 ^ 51) (h2 : l2 < 2 ^ 51)
    (h3 : l3 < 2 ^ 51) (h4 : l4 < 2 ^ 51) :
    l0 + l1 * 2 ^ 51 + l2 * 2 ^ 102 + l3 * 2 ^ 153 + l4 * 2 ^ 204 < 2 ^ 255 := by
  have step (A l s b : Nat) (hA : A < s) (hl : l < b) : A + l * s < b * s := by
    have : l + 1 ≤ b := hl
    calc A + l * s < s + l * s := Nat.add_lt_add_right hA _
      _ = (l + 1) * s := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ b * s := Nat.mul_le_mul_right s this
  have s1 := step l0 l1 (2 ^ 51) (2 ^ 51) h0 h1
  have s2 := step _ l2 (2 ^ 102) (2 ^ 51) (by simpa only [← Nat.pow_add] using s1) h2
  have s3 := step _ l3 (2 ^ 153) (2 ^ 51) (by simpa only [← Nat.pow_add] using s2) h3
  have s4 := step _ l4 (2 ^ 204) (2 ^ 51) (by simpa only [← Nat.pow_add] using s3) h4
  simpa only [← Nat.pow_add] using s4

private theorem sub_p25519_tot (x1 x3 x5 x7 x9 a0 a1 a2 a3 a4 x2 x4 x6 x8 x10 : Nat)
    (h0 : (x1 : Int) - (x2 : Int) * 2 ^ 51 = (a0 : Int) - 0 - ((2 ^ 51 - 19 : Nat) : Int))
    (h1 : (x3 : Int) - (x4 : Int) * 2 ^ 51 = (a1 : Int) - (x2 : Int) - ((2 ^ 51 - 1 : Nat) : Int))
    (h2 : (x5 : Int) - (x6 : Int) * 2 ^ 51 = (a2 : Int) - (x4 : Int) - ((2 ^ 51 - 1 : Nat) : Int))
    (h3 : (x7 : Int) - (x8 : Int) * 2 ^ 51 = (a3 : Int) - (x6 : Int) - ((2 ^ 51 - 1 : Nat) : Int))
    (h4 : (x9 : Int) - (x10 : Int) * 2 ^ 51 = (a4 : Int) - (x8 : Int) - ((2 ^ 51 - 1 : Nat) : Int)) :
    ((x1 + x3 * 2 ^ 51 + x5 * 2 ^ 102 + x7 * 2 ^ 153 + x9 * 2 ^ 204 : Nat) : Int) -
      (x10 : Int) * 2 ^ 255 =
    ((a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + a4 * 2 ^ 204 : Nat) : Int) -
      ((2 ^ 255 - 19 : Nat) : Int) := by
  have s0 : (x1 : Int) - (x2 : Int) * (2 ^ 51 : Int) = (a0 : Int) - ((2 ^ 51 - 19 : Nat) : Int) := by
    rw [Int.sub_zero] at h0; exact h0
  have s1 := step_sub _ _ _ _ _ _ _ _ (2 ^ 51 : Int) (2 ^ 51 : Int) s0 h1
  have s2 := step_sub _ _ _ _ _ _ _ _ (2 ^ 51 * 2 ^ 51 : Int) (2 ^ 51 : Int) s1 h2
  have s3 := step_sub _ _ _ _ _ _ _ _ (2 ^ 51 * (2 ^ 51 * 2 ^ 51) : Int) (2 ^ 51 : Int) s2 h3
  have s4 := step_sub _ _ _ _ _ _ _ _ (2 ^ 51 * (2 ^ 51 * (2 ^ 51 * 2 ^ 51)) : Int) (2 ^ 51 : Int) s3 h4
  have hp : ((2 ^ 51 - 19 : Nat) : Int) + ((2 ^ 51 - 1 : Nat) : Int) * (2 ^ 51 : Int) +
      ((2 ^ 51 - 1 : Nat) : Int) * (2 ^ 51 * 2 ^ 51 : Int) +
      ((2 ^ 51 - 1 : Nat) : Int) * (2 ^ 51 * (2 ^ 51 * 2 ^ 51) : Int) +
      ((2 ^ 51 - 1 : Nat) : Int) * (2 ^ 51 * (2 ^ 51 * (2 ^ 51 * 2 ^ 51)) : Int) =
      ((2 ^ 255 - 19 : Nat) : Int) := by decide
  have e2 : (2 ^ 51 * 2 ^ 51 : Int) = 2 ^ 102 := by decide
  have e3 : (2 ^ 51 * (2 ^ 51 * 2 ^ 51) : Int) = 2 ^ 153 := by decide
  have e4 : (2 ^ 51 * (2 ^ 51 * (2 ^ 51 * 2 ^ 51)) : Int) = 2 ^ 204 := by decide
  have e5 : (2 ^ 51 * (2 ^ 51 * (2 ^ 51 * (2 ^ 51 * 2 ^ 51))) : Int) = 2 ^ 255 := by decide
  rw [hp, e5, e4, e3, e2] at s4
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  exact s4

private theorem add_limbs5_tot (o0 o1 o2 o3 o4 x0 x1 x2 x3 x4 m0 m1 m2 m3 m4 c1 c2 c3 c4 c5 : Nat)
    (h0 : o0 + c1 * 2 ^ 51 = 0 + x0 + m0)
    (h1 : o1 + c2 * 2 ^ 51 = c1 + x1 + m1)
    (h2 : o2 + c3 * 2 ^ 51 = c2 + x2 + m2)
    (h3 : o3 + c4 * 2 ^ 51 = c3 + x3 + m3)
    (h4 : o4 + c5 * 2 ^ 51 = c4 + x4 + m4) :
    o0 + o1 * 2 ^ 51 + o2 * 2 ^ 102 + o3 * 2 ^ 153 + o4 * 2 ^ 204 + c5 * 2 ^ 255 =
    (x0 + x1 * 2 ^ 51 + x2 * 2 ^ 102 + x3 * 2 ^ 153 + x4 * 2 ^ 204) +
    (m0 + m1 * 2 ^ 51 + m2 * 2 ^ 102 + m3 * 2 ^ 153 + m4 * 2 ^ 204) := by
  have s0 : o0 + c1 * 2 ^ 51 = x0 + m0 := by simpa only [Nat.zero_add] using h0
  have s1 := step_add _ _ _ _ _ _ _ _ (2 ^ 51) (2 ^ 51) s0 h1
  have s2 := step_add _ _ _ _ _ _ _ _ (2 ^ 51 * 2 ^ 51) (2 ^ 51) s1 h2
  have s3 := step_add _ _ _ _ _ _ _ _ (2 ^ 51 * (2 ^ 51 * 2 ^ 51)) (2 ^ 51) s2 h3
  have s4 := step_add _ _ _ _ _ _ _ _ (2 ^ 51 * (2 ^ 51 * (2 ^ 51 * 2 ^ 51))) (2 ^ 51) s3 h4
  have e2 : 2 ^ 51 * 2 ^ 51 = 2 ^ 102 := by decide
  have e3 : 2 ^ 51 * (2 ^ 51 * 2 ^ 51) = 2 ^ 153 := by decide
  have e4 : 2 ^ 51 * (2 ^ 51 * (2 ^ 51 * 2 ^ 51)) = 2 ^ 204 := by decide
  have e5 : 2 ^ 51 * (2 ^ 51 * (2 ^ 51 * (2 ^ 51 * 2 ^ 51))) = 2 ^ 255 := by decide
  rw [e5, e4, e3, e2] at s4
  exact s4

private theorem eval51_tight_lt_2p (a0 a1 a2 a3 a4 : U64)
    (ht : TightBound a0 a1 a2 a3 a4) : eval51 a0 a1 a2 a3 a4 < 2 * p25519 := by
  rcases ht with ⟨h0, h1, h2, h3, h4⟩
  unfold eval51 p25519
  omega

private theorem red_mod_p_zero (A X O P T c : Nat)
    (hP0 : 0 < P) (_hPT : P < T)
    (hA : A < 2 * P) (_hX : X < T) (_hO : O < T)
    (hsub : (X : Int) = (A : Int) - (P : Int))
    (hadd : O + c * T = X) :
    O = A % P ∧ O < P := by
  have hc : c = 0 := by
    cases c with
    | zero => rfl
    | succ k =>
      have : T ≤ (k + 1) * T := Nat.le_mul_of_pos_left T (Nat.succ_pos k)
      omega
  subst hc
  have hOX : O = X := by omega
  have hge : P ≤ A := by omega
  have hXeq : X = A - P := by omega
  have hlt : A - P < P := by omega
  rw [hOX, hXeq]
  refine ⟨?_, hlt⟩
  have hq1 : A / P = 1 := Nat.le_antisymm
    (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
    (Nat.div_pos hge hP0)
  have hdiv := Nat.mod_add_div A P
  rw [hq1] at hdiv
  omega

private theorem red_mod_p_one (A X O P T c : Nat)
    (hPT : P < T) (hX : X < T) (hO : O < T)
    (hsub : (X : Int) - (T : Int) = (A : Int) - (P : Int))
    (hadd : O + c * T = X + P) :
    O = A % P ∧ O < P := by
  have hc : c = 1 := by
    match c with
    | 0 => omega
    | 1 => rfl
    | k + 2 =>
      have : 2 * T ≤ (k + 2) * T := Nat.mul_le_mul_right T (by omega)
      omega
  subst hc
  have hlt : A < P := by omega
  have hOA : O = A := by omega
  rw [hOA]
  exact ⟨(Nat.mod_eq_of_lt hlt).symm, hlt⟩

private theorem mul_add_lt {a b k m : Nat} (ha : a < m) (hb : b < k) : a * k + b < m * k := by
  have : a + 1 ≤ m := ha
  calc a * k + b < a * k + k := Nat.add_lt_add_left hb _
    _ = (a + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ m * k := Nat.mul_le_mul_right k this

private theorem carry_lt_of_sum {C c m w k : Nat}
    (h : C + c * m = w) (hw : w < k * m) : c < k := by
  have hmul : c * m < k * m := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h)) hw
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem fe_to_bytes_tight_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : bytes32Alloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (ht : TightBound a0 a1 a2 a3 a4) :
    ∃ h', fe_to_bytes h out1 arg1 = .ok h' ∧ bytes32Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ bs : Fin 32 → U8, bytes32At h' out1 bs ∧
        evalBytes32 bs = eval51 a0 a1 a2 a3 a4 % p25519 ∧
        evalBytes32 bs < p25519 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  have hev_a : eval51 a0 a1 a2 a3 a4 < 2 * p25519 := eval51_tight_lt_2p a0 a1 a2 a3 a4 ht
  rcases ht with ⟨ta0, ta1, ta2, ta3, ta4⟩
  have hp0 : (2251799813685229 : U64).toNat = 2 ^ 51 - 19 := by decide
  have hpm : (2251799813685247 : U64).toNat = 2 ^ 51 - 1 := by decide
  have hz0 : (0 : U8).toNat = 0 := rfl
  -- Phase 1: conditional subtraction of p25519
  obtain ⟨x1, x2, hs0, hx1_lt, hx2_le, hx12⟩ :=
    subborrowx_u51_gen (0 : U8) a0 (2251799813685229 : U64) (by decide)
      (Nat.lt_trans ta0 (by decide)) (by decide) (by rw [hp0, hz0]; omega) (by rw [hp0, hz0]; omega)
  obtain ⟨x3, x4, hs1, hx3_lt, hx4_le, hx34⟩ :=
    subborrowx_u51_gen x2 a1 (2251799813685247 : U64) hx2_le
      (Nat.lt_trans ta1 (by decide)) (by decide) (by rw [hpm]; omega) (by rw [hpm]; omega)
  obtain ⟨x5, x6, hs2, hx5_lt, hx6_le, hx56⟩ :=
    subborrowx_u51_gen x4 a2 (2251799813685247 : U64) hx4_le
      (Nat.lt_trans ta2 (by decide)) (by decide) (by rw [hpm]; omega) (by rw [hpm]; omega)
  obtain ⟨x7, x8, hs3, hx7_lt, hx8_le, hx78⟩ :=
    subborrowx_u51_gen x6 a3 (2251799813685247 : U64) hx6_le
      (Nat.lt_trans ta3 (by decide)) (by decide) (by rw [hpm]; omega) (by rw [hpm]; omega)
  obtain ⟨x9, x10, hs4, hx9_lt, hx10_le, hx910⟩ :=
    subborrowx_u51_gen x8 a4 (2251799813685247 : U64) hx8_le
      (Nat.lt_trans ta4 (by decide)) (by decide) (by rw [hpm]; omega) (by rw [hpm]; omega)
  let x11 := if x10 == (0 : U8) then (0 : U64) else (18446744073709551615 : U64)
  have hcm := fiat_cmovznz_u64_spec x10 (0 : U64) (18446744073709551615 : U64) hx10_le
  have hm0 : ((x11 &&& (2251799813685229 : U64))).toNat < 2 ^ 51 := by
    dsimp only [x11]; by_cases h10 : x10 == (0 : U8) <;> simp [h10] <;> decide
  have hmm : ((x11 &&& (2251799813685247 : U64))).toNat < 2 ^ 51 := by
    dsimp only [x11]; by_cases h10 : x10 == (0 : U8) <;> simp [h10] <;> decide
  obtain ⟨x12, x13, ha0c, hx12_lt, hx13_le, hx123⟩ :=
    addcarryx_u51_spec (0 : U8) x1 (x11 &&& (2251799813685229 : U64)) (by decide) hx1_lt hm0
  obtain ⟨x14, x15, ha1c, hx14_lt, hx15_le, hx145⟩ :=
    addcarryx_u51_spec x13 x3 (x11 &&& (2251799813685247 : U64)) hx13_le hx3_lt hmm
  obtain ⟨x16, x17, ha2c, hx16_lt, hx17_le, hx167⟩ :=
    addcarryx_u51_spec x15 x5 (x11 &&& (2251799813685247 : U64)) hx15_le hx5_lt hmm
  obtain ⟨x18, x19, ha3c, hx18_lt, hx19_le, hx189⟩ :=
    addcarryx_u51_spec x17 x7 (x11 &&& (2251799813685247 : U64)) hx17_le hx7_lt hmm
  obtain ⟨x20, x21, ha4c, hx20_lt, hx21_le, hx201⟩ :=
    addcarryx_u51_spec x19 x9 (x11 &&& (2251799813685247 : U64)) hx19_le hx9_lt hmm
  have hsub_tot :
      (eval51 x1 x3 x5 x7 x9 : Int) - (x10.toNat : Int) * 2 ^ 255 =
      (eval51 a0 a1 a2 a3 a4 : Int) - (p25519 : Int) := by
    unfold eval51 p25519
    rw [hp0] at hx12
    rw [hpm] at hx34 hx56 hx78 hx910
    have hx12' : (x1.toNat : Int) - (x2.toNat : Int) * 2 ^ 51 =
        (a0.toNat : Int) - 0 - ((2 ^ 51 - 19 : Nat) : Int) := hx12
    exact sub_p25519_tot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx12' hx34 hx56 hx78 hx910
  have heval_red : eval51 x12 x14 x16 x18 x20 = eval51 a0 a1 a2 a3 a4 % p25519 ∧
      eval51 x12 x14 x16 x18 x20 < p25519 := by
    have hev_x : eval51 x1 x3 x5 x7 x9 < 2 ^ 255 := eval51_lt_255 _ _ _ _ _ hx1_lt hx3_lt hx5_lt hx7_lt hx9_lt
    have hev_o : eval51 x12 x14 x16 x18 x20 < 2 ^ 255 := eval51_lt_255 _ _ _ _ _ hx12_lt hx14_lt hx16_lt hx18_lt hx20_lt
    have hP0 : 0 < p25519 := by decide
    have hPT : p25519 < 2 ^ 255 := by decide
    by_cases h10 : x10 == (0 : U8)
    · have hx10_0 : x10.toNat = 0 := by
        have := beq_iff_eq.mp h10; simp [this]
      have hx11_0 : x11 = (0 : U64) := by dsimp only [x11]; simp [h10]
      have hm0_0 : (x11 &&& (2251799813685229 : U64)).toNat = 0 := by rw [hx11_0]; decide
      have hmm_0 : (x11 &&& (2251799813685247 : U64)).toNat = 0 := by rw [hx11_0]; decide
      rw [hm0_0] at hx123; rw [hmm_0] at hx145 hx167 hx189 hx201
      have hadd_tot : eval51 x12 x14 x16 x18 x20 + x21.toNat * 2 ^ 255 = eval51 x1 x3 x5 x7 x9 := by
        unfold eval51
        have h := add_limbs5_tot _ _ _ _ _ _ _ _ _ _ 0 0 0 0 0 _ _ _ _ _ hx123 hx145 hx167 hx189 hx201
        have hz : 0 + 0 * 2 ^ 51 + 0 * 2 ^ 102 + 0 * 2 ^ 153 + 0 * 2 ^ 204 = 0 := rfl
        rw [hz, Nat.add_zero] at h
        exact h
      have hsub0 : (eval51 x1 x3 x5 x7 x9 : Int) = (eval51 a0 a1 a2 a3 a4 : Int) - (p25519 : Int) := by
        rw [hx10_0, Int.ofNat_zero, Int.zero_mul, Int.sub_zero] at hsub_tot
        exact hsub_tot
      exact red_mod_p_zero _ _ _ _ _ _ hP0 hPT hev_a hev_x hev_o hsub0 hadd_tot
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
            (2 ^ 51 - 1) * 2 ^ 153 + (2 ^ 51 - 1) * 2 ^ 204 = p25519 := by decide
        rw [hp_eq] at h; exact h
      have hsub1 : (eval51 x1 x3 x5 x7 x9 : Int) - (2 ^ 255 : Int) = (eval51 a0 a1 a2 a3 a4 : Int) - (p25519 : Int) := by
        rw [hx10_1, Int.ofNat_one, Int.one_mul] at hsub_tot
        exact hsub_tot
      exact red_mod_p_one _ _ _ _ _ _ hPT hev_x hev_o hsub1 hadd_tot
  -- Phase 2: pack 5 51-bit limbs into 32 bytes (opaque intermediates keep AST strictly linear)
  obtain ⟨x22, hs22, hx22_def⟩ := step_shl x20 (4 : U64) (by decide)
  obtain ⟨x23, hx23_def⟩ : ∃ v : U64, v = x18 * (2 : U64) := ⟨_, rfl⟩
  obtain ⟨x24, hs24, hx24_def⟩ := step_shl x16 (6 : U64) (by decide)
  obtain ⟨x25, hs25, hx25_def⟩ := step_shl x14 (3 : U64) (by decide)
  have hx22 : x22.toNat = x20.toNat * 16 := by
    rw [hx22_def]; change (x20 <<< UInt64.ofNat 4).toNat = _
    rw [u64_shl_nat x20 4 (by decide)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx20_lt (by decide)) (by decide))
  have hx23 : x23.toNat = x18.toNat * 2 := by
    rw [hx23_def, u64_mul_toNat, show (2 : U64).toNat = 2 from rfl]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx18_lt (by decide)) (by decide))
  have hx24 : x24.toNat = x16.toNat * 64 := by
    rw [hx24_def]; change (x16 <<< UInt64.ofNat 6).toNat = _
    rw [u64_shl_nat x16 6 (by decide)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx16_lt (by decide)) (by decide))
  have hx25 : x25.toNat = x14.toNat * 8 := by
    rw [hx25_def]; change (x14 <<< UInt64.ofNat 3).toNat = _
    rw [u64_shl_nat x14 3 (by decide)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx14_lt (by decide)) (by decide))
  -- Chunk 0
  obtain ⟨x27, hs27, hx27_def⟩ := step_shr8 x12
  obtain ⟨x29, hs29, hx29_def⟩ := step_shr8 x27
  obtain ⟨x31, hs31, hx31_def⟩ := step_shr8 x29
  obtain ⟨x33, hs33, hx33_def⟩ := step_shr8 x31
  obtain ⟨x35, hs35, hx35_def⟩ := step_shr8 x33
  obtain ⟨x37w, hs37, hx37w_def⟩ := step_shr8 x35
  let x26 := u64ToU8 x12 &&& (255 : U8)
  let x28 := u64ToU8 x27 &&& (255 : U8)
  let x30 := u64ToU8 x29 &&& (255 : U8)
  let x32 := u64ToU8 x31 &&& (255 : U8)
  let x34 := u64ToU8 x33 &&& (255 : U8)
  let x36 := u64ToU8 x35 &&& (255 : U8)
  let x37 := u64ToU8 x37w
  have hc0' := unpack6_eq x12 x27 x29 x31 x33 x35 x37w (Nat.lt_of_lt_of_le hx12_lt (by decide))
    hx27_def hx29_def hx31_def hx33_def hx35_def hx37w_def
  have hx37_lt : x37.toNat < 8 := carry_lt_of_sum hc0' (Nat.lt_of_lt_of_le hx12_lt (by decide))
  -- Chunk 1
  obtain ⟨x38, hx38_def⟩ : ∃ v : U64, v = x25 + u8ToU64 (u64ToU8 x37w) := ⟨_, rfl⟩
  have hx38 : x38.toNat = x14.toNat * 8 + x37.toNat := by
    rw [hx38_def, u64_add_eq_nat (by rw [hx25, u8ToU64_toNat]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hx14_lt (by decide)) hx37_lt) (by decide)), hx25]
    rfl
  obtain ⟨x40, hs40, hx40_def⟩ := step_shr8 x38
  obtain ⟨x42, hs42, hx42_def⟩ := step_shr8 x40
  obtain ⟨x44, hs44, hx44_def⟩ := step_shr8 x42
  obtain ⟨x46, hs46, hx46_def⟩ := step_shr8 x44
  obtain ⟨x48, hs48, hx48_def⟩ := step_shr8 x46
  obtain ⟨x50w, hs50, hx50w_def⟩ := step_shr8 x48
  let x39 := u64ToU8 x38 &&& (255 : U8)
  let x41 := u64ToU8 x40 &&& (255 : U8)
  let x43 := u64ToU8 x42 &&& (255 : U8)
  let x45 := u64ToU8 x44 &&& (255 : U8)
  let x47 := u64ToU8 x46 &&& (255 : U8)
  let x49 := u64ToU8 x48 &&& (255 : U8)
  let x50 := u64ToU8 x50w
  have hx38_lt : x38.toNat < 64 * 2 ^ 48 := by
    rw [hx38]
    exact Nat.lt_of_lt_of_le (mul_add_lt hx14_lt hx37_lt) (by decide)
  have hc1' := unpack6_eq x38 x40 x42 x44 x46 x48 x50w (Nat.lt_of_lt_of_le hx38_lt (by decide))
    hx40_def hx42_def hx44_def hx46_def hx48_def hx50w_def
  have hx50_lt : x50.toNat < 64 := carry_lt_of_sum hc1' hx38_lt
  -- Chunk 2 (7 bytes + carry)
  obtain ⟨x51, hx51_def⟩ : ∃ v : U64, v = x24 + u8ToU64 (u64ToU8 x50w) := ⟨_, rfl⟩
  have hx51 : x51.toNat = x16.toNat * 64 + x50.toNat := by
    rw [hx51_def, u64_add_eq_nat (by rw [hx24, u8ToU64_toNat]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hx16_lt (by decide)) hx50_lt) (by decide)), hx24]
    rfl
  obtain ⟨x53, hs53, hx53_def⟩ := step_shr8 x51
  obtain ⟨x55, hs55, hx55_def⟩ := step_shr8 x53
  obtain ⟨x57, hs57, hx57_def⟩ := step_shr8 x55
  obtain ⟨x59, hs59, hx59_def⟩ := step_shr8 x57
  obtain ⟨x61, hs61, hx61_def⟩ := step_shr8 x59
  obtain ⟨x63, hs63, hx63_def⟩ := step_shr8 x61
  obtain ⟨x65w, hs65, hx65w_def⟩ := step_shr8 x63
  let x52 := u64ToU8 x51 &&& (255 : U8)
  let x54 := u64ToU8 x53 &&& (255 : U8)
  let x56 := u64ToU8 x55 &&& (255 : U8)
  let x58 := u64ToU8 x57 &&& (255 : U8)
  let x60 := u64ToU8 x59 &&& (255 : U8)
  let x62 := u64ToU8 x61 &&& (255 : U8)
  let x64 := u64ToU8 x63 &&& (255 : U8)
  let x65 := u64ToU8 x65w
  have hx51_lt : x51.toNat < 2 * 2 ^ 56 := by
    rw [hx51]
    exact Nat.lt_of_lt_of_le (mul_add_lt hx16_lt hx50_lt) (by decide)
  have hc2' := unpack7_eq x51 x53 x55 x57 x59 x61 x63 x65w (Nat.lt_of_lt_of_le hx51_lt (by decide))
    hx53_def hx55_def hx57_def hx59_def hx61_def hx63_def hx65w_def
  have hx65_lt : x65.toNat < 2 := carry_lt_of_sum hc2' hx51_lt
  -- Chunk 3
  obtain ⟨x66, hx66_def⟩ : ∃ v : U64, v = x23 + u8ToU64 (u64ToU8 x65w) := ⟨_, rfl⟩
  have hx66 : x66.toNat = x18.toNat * 2 + x65.toNat := by
    rw [hx66_def, u64_add_eq_nat (by rw [hx23, u8ToU64_toNat]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hx18_lt (by decide)) hx65_lt) (by decide)), hx23]
    rfl
  obtain ⟨x68, hs68, hx68_def⟩ := step_shr8 x66
  obtain ⟨x70, hs70, hx70_def⟩ := step_shr8 x68
  obtain ⟨x72, hs72, hx72_def⟩ := step_shr8 x70
  obtain ⟨x74, hs74, hx74_def⟩ := step_shr8 x72
  obtain ⟨x76, hs76, hx76_def⟩ := step_shr8 x74
  obtain ⟨x78w, hs78, hx78w_def⟩ := step_shr8 x76
  let x67 := u64ToU8 x66 &&& (255 : U8)
  let x69 := u64ToU8 x68 &&& (255 : U8)
  let x71 := u64ToU8 x70 &&& (255 : U8)
  let x73 := u64ToU8 x72 &&& (255 : U8)
  let x75 := u64ToU8 x74 &&& (255 : U8)
  let x77 := u64ToU8 x76 &&& (255 : U8)
  let x78 := u64ToU8 x78w
  have hx66_lt : x66.toNat < 16 * 2 ^ 48 := by
    rw [hx66]
    exact Nat.lt_of_lt_of_le (mul_add_lt hx18_lt hx65_lt) (by decide)
  have hc3' := unpack6_eq x66 x68 x70 x72 x74 x76 x78w (Nat.lt_of_lt_of_le hx66_lt (by decide))
    hx68_def hx70_def hx72_def hx74_def hx76_def hx78w_def
  have hx78_lt : x78.toNat < 16 := carry_lt_of_sum hc3' hx66_lt
  -- Chunk 4
  obtain ⟨x79, hx79_def⟩ : ∃ v : U64, v = x22 + u8ToU64 (u64ToU8 x78w) := ⟨_, rfl⟩
  have hx79 : x79.toNat = x20.toNat * 16 + x78.toNat := by
    rw [hx79_def, u64_add_eq_nat (by rw [hx22, u8ToU64_toNat]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hx20_lt (by decide)) hx78_lt) (by decide)), hx22]
    rfl
  obtain ⟨x81, hs81, hx81_def⟩ := step_shr8 x79
  obtain ⟨x83, hs83, hx83_def⟩ := step_shr8 x81
  obtain ⟨x85, hs85, hx85_def⟩ := step_shr8 x83
  obtain ⟨x87, hs87, hx87_def⟩ := step_shr8 x85
  obtain ⟨x89, hs89, hx89_def⟩ := step_shr8 x87
  obtain ⟨x91w, hs91, hx91w_def⟩ := step_shr8 x89
  let x80 := u64ToU8 x79 &&& (255 : U8)
  let x82 := u64ToU8 x81 &&& (255 : U8)
  let x84 := u64ToU8 x83 &&& (255 : U8)
  let x86 := u64ToU8 x85 &&& (255 : U8)
  let x88 := u64ToU8 x87 &&& (255 : U8)
  let x90 := u64ToU8 x89 &&& (255 : U8)
  let x91 := u64ToU8 x91w
  have hx79_lt : x79.toNat < 2 ^ 56 := by
    rw [hx79]
    exact Nat.lt_of_lt_of_le (mul_add_lt hx20_lt hx78_lt) (by decide)
  have hc4' := unpack6_eq x79 x81 x83 x85 x87 x89 x91w hx79_lt
    hx81_def hx83_def hx85_def hx87_def hx89_def hx91w_def
  let bs : Fin 32 → U8 := fun i =>
    match i.1 with
    | 0 => x26 | 1 => x28 | 2 => x30 | 3 => x32 | 4 => x34 | 5 => x36
    | 6 => x39 | 7 => x41 | 8 => x43 | 9 => x45 | 10 => x47 | 11 => x49
    | 12 => x52 | 13 => x54 | 14 => x56 | 15 => x58 | 16 => x60 | 17 => x62 | 18 => x64
    | 19 => x67 | 20 => x69 | 21 => x71 | 22 => x73 | 23 => x75 | 24 => x77
    | 25 => x80 | 26 => x82 | 27 => x84 | 28 => x86 | 29 => x88 | 30 => x90
    | _ => x91
  obtain ⟨h0,  hw0,  hi0⟩  := bytes32WriteInv_step (k := 0)  (by decide) (0  : I64) (by decide) (u64ToU8 x12 &&& (255 : U8)) rfl (bytes32WriteInv_init hout bs)
  obtain ⟨h1,  hw1,  hi1⟩  := bytes32WriteInv_step (k := 1)  (by decide) (1  : I64) (by decide) (u64ToU8 x27 &&& (255 : U8)) rfl hi0
  obtain ⟨h2,  hw2,  hi2⟩  := bytes32WriteInv_step (k := 2)  (by decide) (2  : I64) (by decide) (u64ToU8 x29 &&& (255 : U8)) rfl hi1
  obtain ⟨h3,  hw3,  hi3⟩  := bytes32WriteInv_step (k := 3)  (by decide) (3  : I64) (by decide) (u64ToU8 x31 &&& (255 : U8)) rfl hi2
  obtain ⟨h4,  hw4,  hi4⟩  := bytes32WriteInv_step (k := 4)  (by decide) (4  : I64) (by decide) (u64ToU8 x33 &&& (255 : U8)) rfl hi3
  obtain ⟨h5,  hw5,  hi5⟩  := bytes32WriteInv_step (k := 5)  (by decide) (5  : I64) (by decide) (u64ToU8 x35 &&& (255 : U8)) rfl hi4
  obtain ⟨h6,  hw6,  hi6⟩  := bytes32WriteInv_step (k := 6)  (by decide) (6  : I64) (by decide) (u64ToU8 x38 &&& (255 : U8)) rfl hi5
  obtain ⟨h7,  hw7,  hi7⟩  := bytes32WriteInv_step (k := 7)  (by decide) (7  : I64) (by decide) (u64ToU8 x40 &&& (255 : U8)) rfl hi6
  obtain ⟨h8,  hw8,  hi8⟩  := bytes32WriteInv_step (k := 8)  (by decide) (8  : I64) (by decide) (u64ToU8 x42 &&& (255 : U8)) rfl hi7
  obtain ⟨h9,  hw9,  hi9⟩  := bytes32WriteInv_step (k := 9)  (by decide) (9  : I64) (by decide) (u64ToU8 x44 &&& (255 : U8)) rfl hi8
  obtain ⟨h10, hw10, hi10⟩ := bytes32WriteInv_step (k := 10) (by decide) (10 : I64) (by decide) (u64ToU8 x46 &&& (255 : U8)) rfl hi9
  obtain ⟨h11, hw11, hi11⟩ := bytes32WriteInv_step (k := 11) (by decide) (11 : I64) (by decide) (u64ToU8 x48 &&& (255 : U8)) rfl hi10
  obtain ⟨h12, hw12, hi12⟩ := bytes32WriteInv_step (k := 12) (by decide) (12 : I64) (by decide) (u64ToU8 x51 &&& (255 : U8)) rfl hi11
  obtain ⟨h13, hw13, hi13⟩ := bytes32WriteInv_step (k := 13) (by decide) (13 : I64) (by decide) (u64ToU8 x53 &&& (255 : U8)) rfl hi12
  obtain ⟨h14, hw14, hi14⟩ := bytes32WriteInv_step (k := 14) (by decide) (14 : I64) (by decide) (u64ToU8 x55 &&& (255 : U8)) rfl hi13
  obtain ⟨h15, hw15, hi15⟩ := bytes32WriteInv_step (k := 15) (by decide) (15 : I64) (by decide) (u64ToU8 x57 &&& (255 : U8)) rfl hi14
  obtain ⟨h16, hw16, hi16⟩ := bytes32WriteInv_step (k := 16) (by decide) (16 : I64) (by decide) (u64ToU8 x59 &&& (255 : U8)) rfl hi15
  obtain ⟨h17, hw17, hi17⟩ := bytes32WriteInv_step (k := 17) (by decide) (17 : I64) (by decide) (u64ToU8 x61 &&& (255 : U8)) rfl hi16
  obtain ⟨h18, hw18, hi18⟩ := bytes32WriteInv_step (k := 18) (by decide) (18 : I64) (by decide) (u64ToU8 x63 &&& (255 : U8)) rfl hi17
  obtain ⟨h19, hw19, hi19⟩ := bytes32WriteInv_step (k := 19) (by decide) (19 : I64) (by decide) (u64ToU8 x66 &&& (255 : U8)) rfl hi18
  obtain ⟨h20, hw20, hi20⟩ := bytes32WriteInv_step (k := 20) (by decide) (20 : I64) (by decide) (u64ToU8 x68 &&& (255 : U8)) rfl hi19
  obtain ⟨h21, hw21, hi21⟩ := bytes32WriteInv_step (k := 21) (by decide) (21 : I64) (by decide) (u64ToU8 x70 &&& (255 : U8)) rfl hi20
  obtain ⟨h22, hw22, hi22⟩ := bytes32WriteInv_step (k := 22) (by decide) (22 : I64) (by decide) (u64ToU8 x72 &&& (255 : U8)) rfl hi21
  obtain ⟨h23, hw23, hi23⟩ := bytes32WriteInv_step (k := 23) (by decide) (23 : I64) (by decide) (u64ToU8 x74 &&& (255 : U8)) rfl hi22
  obtain ⟨h24, hw24, hi24⟩ := bytes32WriteInv_step (k := 24) (by decide) (24 : I64) (by decide) (u64ToU8 x76 &&& (255 : U8)) rfl hi23
  obtain ⟨h25, hw25, hi25⟩ := bytes32WriteInv_step (k := 25) (by decide) (25 : I64) (by decide) (u64ToU8 x79 &&& (255 : U8)) rfl hi24
  obtain ⟨h26, hw26, hi26⟩ := bytes32WriteInv_step (k := 26) (by decide) (26 : I64) (by decide) (u64ToU8 x81 &&& (255 : U8)) rfl hi25
  obtain ⟨h27, hw27, hi27⟩ := bytes32WriteInv_step (k := 27) (by decide) (27 : I64) (by decide) (u64ToU8 x83 &&& (255 : U8)) rfl hi26
  obtain ⟨h28, hw28, hi28⟩ := bytes32WriteInv_step (k := 28) (by decide) (28 : I64) (by decide) (u64ToU8 x85 &&& (255 : U8)) rfl hi27
  obtain ⟨h29, hw29, hi29⟩ := bytes32WriteInv_step (k := 29) (by decide) (29 : I64) (by decide) (u64ToU8 x87 &&& (255 : U8)) rfl hi28
  obtain ⟨h30, hw30, hi30⟩ := bytes32WriteInv_step (k := 30) (by decide) (30 : I64) (by decide) (u64ToU8 x89 &&& (255 : U8)) rfl hi29
  obtain ⟨h31, hw31, halloc', hfr, hat'⟩ := bytes32WriteInv_step (k := 31) (by decide) (31 : I64) (by decide) (u64ToU8 x91w) rfl hi30
  have heval_b : evalBytes32 bs = eval51 x12 x14 x16 x18 x20 := by
    rw [evalBytes32_eq_sum]
    dsimp only [bs]
    change x26.toNat + x28.toNat * 2 ^ 8 + x30.toNat * 2 ^ 16 + x32.toNat * 2 ^ 24 +
      x34.toNat * 2 ^ 32 + x36.toNat * 2 ^ 40 + x39.toNat * 2 ^ 48 + x41.toNat * 2 ^ 56 +
      x43.toNat * 2 ^ 64 + x45.toNat * 2 ^ 72 + x47.toNat * 2 ^ 80 + x49.toNat * 2 ^ 88 +
      x52.toNat * 2 ^ 96 + x54.toNat * 2 ^ 104 + x56.toNat * 2 ^ 112 + x58.toNat * 2 ^ 120 +
      x60.toNat * 2 ^ 128 + x62.toNat * 2 ^ 136 + x64.toNat * 2 ^ 144 + x67.toNat * 2 ^ 152 +
      x69.toNat * 2 ^ 160 + x71.toNat * 2 ^ 168 + x73.toNat * 2 ^ 176 + x75.toNat * 2 ^ 184 +
      x77.toNat * 2 ^ 192 + x80.toNat * 2 ^ 200 + x82.toNat * 2 ^ 208 + x84.toNat * 2 ^ 216 +
      x86.toNat * 2 ^ 224 + x88.toNat * 2 ^ 232 + x90.toNat * 2 ^ 240 + x91.toNat * 2 ^ 248 =
      eval51 x12 x14 x16 x18 x20
    have hchunk := chunks_to_eval51
      (x26.toNat + x28.toNat * 2 ^ 8 + x30.toNat * 2 ^ 16 + x32.toNat * 2 ^ 24 +
        x34.toNat * 2 ^ 32 + x36.toNat * 2 ^ 40)
      (x39.toNat + x41.toNat * 2 ^ 8 + x43.toNat * 2 ^ 16 + x45.toNat * 2 ^ 24 +
        x47.toNat * 2 ^ 32 + x49.toNat * 2 ^ 40)
      (x52.toNat + x54.toNat * 2 ^ 8 + x56.toNat * 2 ^ 16 + x58.toNat * 2 ^ 24 +
        x60.toNat * 2 ^ 32 + x62.toNat * 2 ^ 40 + x64.toNat * 2 ^ 48)
      (x67.toNat + x69.toNat * 2 ^ 8 + x71.toNat * 2 ^ 16 + x73.toNat * 2 ^ 24 +
        x75.toNat * 2 ^ 32 + x77.toNat * 2 ^ 40)
      (x80.toNat + x82.toNat * 2 ^ 8 + x84.toNat * 2 ^ 16 + x86.toNat * 2 ^ 24 +
        x88.toNat * 2 ^ 32 + x90.toNat * 2 ^ 40 + x91.toNat * 2 ^ 48)
      x37.toNat x50.toNat x65.toNat x78.toNat
      x12.toNat x14.toNat x16.toNat x18.toNat x20.toNat
      hc0' (hc1'.trans hx38) (hc2'.trans hx51) (hc3'.trans hx66) (hc4'.trans hx79)
    unfold eval51
    rw [← hchunk]
    simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.reduceAdd, Nat.add_assoc]
  refine ⟨h31, ?_, halloc', hfr, bs, fun i => hat' i.1 i.2 i.2, heval_b.trans heval_red.1, heval_b ▸ heval_red.2⟩
  unfold fe_to_bytes
  dsimp only [x11] at ha0c ha1c ha2c ha3c ha4c
  simp only [ha0, ha1, ha2, ha3, ha4, hs0, hs1, hs2, hs3, hs4, hcm,
    ha0c, ha1c, ha2c, ha3c, ha4c, hs22, hs24, hs25, bind_ok_eq]
  rw [← hx23_def, hs27, bind_ok_eq, hs29, bind_ok_eq, hs31, bind_ok_eq,
      hs33, bind_ok_eq, hs35, bind_ok_eq, hs37, bind_ok_eq, ← hx38_def,
      hs40, bind_ok_eq, hs42, bind_ok_eq, hs44, bind_ok_eq,
      hs46, bind_ok_eq, hs48, bind_ok_eq, hs50, bind_ok_eq, ← hx51_def,
      hs53, bind_ok_eq, hs55, bind_ok_eq, hs57, bind_ok_eq,
      hs59, bind_ok_eq, hs61, bind_ok_eq, hs63, bind_ok_eq, hs65, bind_ok_eq, ← hx66_def,
      hs68, bind_ok_eq, hs70, bind_ok_eq, hs72, bind_ok_eq,
      hs74, bind_ok_eq, hs76, bind_ok_eq, hs78, bind_ok_eq, ← hx79_def,
      hs81, bind_ok_eq, hs83, bind_ok_eq, hs85, bind_ok_eq,
      hs87, bind_ok_eq, hs89, bind_ok_eq, hs91, bind_ok_eq,
      hw0, bind_ok_eq, hw1, bind_ok_eq, hw2, bind_ok_eq, hw3, bind_ok_eq,
      hw4, bind_ok_eq, hw5, bind_ok_eq, hw6, bind_ok_eq, hw7, bind_ok_eq,
      hw8, bind_ok_eq, hw9, bind_ok_eq, hw10, bind_ok_eq, hw11, bind_ok_eq,
      hw12, bind_ok_eq, hw13, bind_ok_eq, hw14, bind_ok_eq, hw15, bind_ok_eq,
      hw16, bind_ok_eq, hw17, bind_ok_eq, hw18, bind_ok_eq, hw19, bind_ok_eq,
      hw20, bind_ok_eq, hw21, bind_ok_eq, hw22, bind_ok_eq, hw23, bind_ok_eq,
      hw24, bind_ok_eq, hw25, bind_ok_eq, hw26, bind_ok_eq, hw27, bind_ok_eq,
      hw28, bind_ok_eq, hw29, bind_ok_eq, hw30, bind_ok_eq, hw31, bind_ok_eq]
  rfl

theorem fe_to_bytes_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : bytes32Alloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hc : Canonical51 a0 a1 a2 a3 a4) :
    ∃ h', fe_to_bytes h out1 arg1 = .ok h' ∧ bytes32Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ bs : Fin 32 → U8, bytes32At h' out1 bs ∧
        evalBytes32 bs = eval51 a0 a1 a2 a3 a4 % p25519 ∧
        evalBytes32 bs < p25519 :=
  fe_to_bytes_tight_spec h out1 arg1 a0 a1 a2 a3 a4 hout ha
    ⟨Nat.lt_trans hc.1 (by decide), Nat.lt_trans hc.2.1 (by decide),
     Nat.lt_trans hc.2.2.1 (by decide), Nat.lt_trans hc.2.2.2.1 (by decide),
     Nat.lt_trans hc.2.2.2.2 (by decide)⟩

private theorem add6_toNat (a b c d e f g : U64)
    (hlt : a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat < 2 ^ 64) :
    (a + (b + (c + (d + (e + (f + g)))))).toNat =
      a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat := by
  have h1 : (f + g).toNat = f.toNat + g.toNat := u64_add_eq_nat (by omega)
  have h2 : (e + (f + g)).toNat = e.toNat + f.toNat + g.toNat := by rw [u64_add_eq_nat (by omega), h1]; omega
  have h3 : (d + (e + (f + g))).toNat = d.toNat + e.toNat + f.toNat + g.toNat := by rw [u64_add_eq_nat (by omega), h2]; omega
  have h4 : (c + (d + (e + (f + g)))).toNat = c.toNat + d.toNat + e.toNat + f.toNat + g.toNat := by rw [u64_add_eq_nat (by omega), h3]; omega
  have h5 : (b + (c + (d + (e + (f + g))))).toNat = b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat := by rw [u64_add_eq_nat (by omega), h4]; omega
  rw [u64_add_eq_nat (by omega), h5]; omega

private theorem add7_toNat (a b c d e f g h : U64)
    (hlt : a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat < 2 ^ 64) :
    (a + (b + (c + (d + (e + (f + (g + h))))))).toNat =
      a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat := by
  have h6 := add6_toNat b c d e f g h (by omega)
  rw [u64_add_eq_nat (by omega), h6]; omega

private theorem limbs_from_chunks_eq (L0 S1 S2 S3 S4 : Nat) :
    L0 % 2 ^ 51 + (L0 / 2 ^ 51 + S1) % 2 ^ 51 * 2 ^ 51 +
      ((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) % 2 ^ 51 * 2 ^ 102 +
      (((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) / 2 ^ 51 + S3) % 2 ^ 51 * 2 ^ 153 +
      ((((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) / 2 ^ 51 + S3) / 2 ^ 51 + S4) * 2 ^ 204 =
    L0 + S1 * 2 ^ 51 + S2 * 2 ^ 102 + S3 * 2 ^ 153 + S4 * 2 ^ 204 := by
  have h3 := Nat.mod_add_div (((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) / 2 ^ 51 + S3) (2 ^ 51)
  have h2 := Nat.mod_add_div ((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) (2 ^ 51)
  have h1 := Nat.mod_add_div (L0 / 2 ^ 51 + S1) (2 ^ 51)
  have h0 := Nat.mod_add_div L0 (2 ^ 51)
  omega

private theorem u8Shl_val (b : U8) (k : Nat) (hk : k ≤ 56) :
    (u8ToU64 b <<< UInt64.ofNat k).toNat = b.toNat * 2 ^ k := by
  rw [u64_shl_nat _ k (by omega), u8ToU64_toNat]
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  have hpow : 2 ^ k ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hk
  have hlt : b.toNat * 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide)))
      (Nat.le_trans (Nat.mul_le_mul_left 256 hpow) (by decide))
  exact Nat.mod_eq_of_lt hlt

private theorem rev7_add (x0 x1 x2 x3 x4 x5 c : Nat) :
    x5 + x4 + x3 + x2 + x1 + x0 + c = c + (x0 + x1 + x2 + x3 + x4 + x5) := by omega

private theorem rev8_add (x0 x1 x2 x3 x4 x5 x6 c : Nat) :
    x6 + x5 + x4 + x3 + x2 + x1 + x0 + c = c + (x0 + x1 + x2 + x3 + x4 + x5 + x6) := by omega

private theorem pow2_add_step {acc x k : Nat} (ha : acc < 2 ^ k) (hx : x < 256) :
    acc + x * 2 ^ k < 2 ^ (k + 8) := by
  have hle : x ≤ 255 := Nat.le_of_lt_succ hx
  have hm : x * 2 ^ k ≤ 255 * 2 ^ k := Nat.mul_le_mul_right _ hle
  have hpow : 2 ^ (k + 8) = 2 ^ k + 255 * 2 ^ k := by
    rw [Nat.pow_add, Nat.mul_comm, show (2 ^ 8 : Nat) = 1 + 255 from rfl, Nat.add_mul, Nat.one_mul]
  rw [hpow]; exact Nat.add_lt_add_of_lt_of_le ha hm

private theorem pow2_le_add256_lt64 {k : Nat} (hk : k ≤ 58) : 2 ^ k + 256 < 2 ^ 64 := by
  have h1 : 2 ^ k ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) hk
  have h2 : (256 : Nat) < 2 ^ 58 := by
    have hlt : 2 ^ 8 < 2 ^ 58 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact hlt
  have h3 : 2 ^ k + 256 < 2 ^ 58 + 2 ^ 58 := Nat.add_lt_add_of_le_of_lt h1 h2
  have h4 : 2 ^ 58 + 2 ^ 58 = 2 ^ 59 := by
    rw [show (59 : Nat) = 58 + 1 from rfl, Nat.pow_succ, Nat.mul_two]
  have h5 : 2 ^ 59 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by decide)
  exact Nat.lt_of_lt_of_le (h4 ▸ h3) h5

private theorem byte_sum6_lt {b0 b1 b2 b3 b4 b5 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) (h4 : b4 < 256) (h5 : b5 < 256) :
    b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 + b4 * 2 ^ 32 + b5 * 2 ^ 40 < 2 ^ 48 := by
  have h0' : b0 < 2 ^ 8 := h0
  have s1 := pow2_add_step h0' h1
  have s2 := pow2_add_step s1 h2
  have s3 := pow2_add_step s2 h3
  have s4 := pow2_add_step s3 h4
  exact pow2_add_step s4 h5

private theorem byte_sum7_lt {b0 b1 b2 b3 b4 b5 b6 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) :
    b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 + b4 * 2 ^ 32 + b5 * 2 ^ 40 + b6 * 2 ^ 48 < 2 ^ 56 :=
  pow2_add_step (byte_sum6_lt h0 h1 h2 h3 h4 h5) h6

private theorem fb_sum6_spec (a b c d e f g : U64) (s : Nat) (b0 b1 b2 b3 b4 b5 cin : Nat)
    (ha : a.toNat = b5 * 2 ^ (s + 40)) (hb : b.toNat = b4 * 2 ^ (s + 32))
    (hc : c.toNat = b3 * 2 ^ (s + 24)) (hd : d.toNat = b2 * 2 ^ (s + 16))
    (he : e.toNat = b1 * 2 ^ (s + 8)) (hf : f.toNat = b0 * 2 ^ s) (hg : g.toNat = cin)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (hcin : cin < 256) (hs : s ≤ 8) :
    (a + (b + (c + (d + (e + (f + g)))))).toNat =
      cin + (b0 * 2 ^ s + b1 * 2 ^ (s + 8) + b2 * 2 ^ (s + 16) +
        b3 * 2 ^ (s + 24) + b4 * 2 ^ (s + 32) + b5 * 2 ^ (s + 40)) ∧
    (a + (b + (c + (d + (e + (f + g)))))).toNat < 2 ^ (s + 48) + 256 := by
  have hsum_le :
      b0 * 2 ^ s + b1 * 2 ^ (s + 8) + b2 * 2 ^ (s + 16) +
        b3 * 2 ^ (s + 24) + b4 * 2 ^ (s + 32) + b5 * 2 ^ (s + 40) < 2 ^ (s + 48) := by
    have hmul := Nat.mul_lt_mul_of_pos_right (byte_sum6_lt h0 h1 h2 h3 h4 h5) (Nat.two_pow_pos s)
    simp only [Nat.add_mul, Nat.mul_assoc] at hmul
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at hmul
    rw [Nat.add_comm 8 s, Nat.add_comm 16 s, Nat.add_comm 24 s, Nat.add_comm 32 s, Nat.add_comm 40 s, Nat.add_comm 48 s] at hmul
    exact hmul
  have htot_lt : cin + (b0 * 2 ^ s + b1 * 2 ^ (s + 8) + b2 * 2 ^ (s + 16) +
      b3 * 2 ^ (s + 24) + b4 * 2 ^ (s + 32) + b5 * 2 ^ (s + 40)) < 2 ^ (s + 48) + 256 := by
    rw [Nat.add_comm (2 ^ (s + 48)) 256]
    exact Nat.add_lt_add hcin hsum_le
  have hlt64 : a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat < 2 ^ 64 := by
    rw [ha, hb, hc, hd, he, hf, hg, rev7_add]
    exact Nat.lt_trans htot_lt (pow2_le_add256_lt64 (Nat.le_trans (Nat.add_le_add_right hs 48) (by decide)))
  have heq := add6_toNat a b c d e f g hlt64
  rw [ha, hb, hc, hd, he, hf, hg, rev7_add] at heq
  exact ⟨heq, heq.symm ▸ htot_lt⟩

private theorem fb_sum7_spec (a b c d e f g k : U64) (s : Nat) (b0 b1 b2 b3 b4 b5 b6 cin : Nat)
    (ha : a.toNat = b6 * 2 ^ (s + 48)) (hb : b.toNat = b5 * 2 ^ (s + 40))
    (hc : c.toNat = b4 * 2 ^ (s + 32)) (hd : d.toNat = b3 * 2 ^ (s + 24))
    (he : e.toNat = b2 * 2 ^ (s + 16)) (hf : f.toNat = b1 * 2 ^ (s + 8))
    (hg : g.toNat = b0 * 2 ^ s) (hk : k.toNat = cin)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (hcin : cin < 256) (hs : s ≤ 2) :
    (a + (b + (c + (d + (e + (f + (g + k))))))).toNat =
      cin + (b0 * 2 ^ s + b1 * 2 ^ (s + 8) + b2 * 2 ^ (s + 16) +
        b3 * 2 ^ (s + 24) + b4 * 2 ^ (s + 32) + b5 * 2 ^ (s + 40) + b6 * 2 ^ (s + 48)) ∧
    (a + (b + (c + (d + (e + (f + (g + k))))))).toNat < 2 ^ (s + 56) + 256 := by
  have hsum_le :
      b0 * 2 ^ s + b1 * 2 ^ (s + 8) + b2 * 2 ^ (s + 16) +
        b3 * 2 ^ (s + 24) + b4 * 2 ^ (s + 32) + b5 * 2 ^ (s + 40) + b6 * 2 ^ (s + 48) < 2 ^ (s + 56) := by
    have hmul := Nat.mul_lt_mul_of_pos_right (byte_sum7_lt h0 h1 h2 h3 h4 h5 h6) (Nat.two_pow_pos s)
    simp only [Nat.add_mul, Nat.mul_assoc] at hmul
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at hmul
    rw [Nat.add_comm 8 s, Nat.add_comm 16 s, Nat.add_comm 24 s, Nat.add_comm 32 s, Nat.add_comm 40 s, Nat.add_comm 48 s, Nat.add_comm 56 s] at hmul
    exact hmul
  have htot_lt : cin + (b0 * 2 ^ s + b1 * 2 ^ (s + 8) + b2 * 2 ^ (s + 16) +
      b3 * 2 ^ (s + 24) + b4 * 2 ^ (s + 32) + b5 * 2 ^ (s + 40) + b6 * 2 ^ (s + 48)) < 2 ^ (s + 56) + 256 := by
    rw [Nat.add_comm (2 ^ (s + 56)) 256]
    exact Nat.add_lt_add hcin hsum_le
  have hlt64 : a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + k.toNat < 2 ^ 64 := by
    rw [ha, hb, hc, hd, he, hf, hg, hk, rev8_add]
    exact Nat.lt_trans htot_lt (pow2_le_add256_lt64 (Nat.add_le_add_right hs 56))
  have heq := add7_toNat a b c d e f g k hlt64
  rw [ha, hb, hc, hd, he, hf, hg, hk, rev8_add] at heq
  exact ⟨heq, heq.symm ▸ htot_lt⟩

private theorem fb_carry_u8 (x : U64) (hx : x.toNat < 2 ^ 59) :
    (u8ToU64 (u64ToU8 (x >>> (51 : U64)))).toNat = x.toNat / 2 ^ 51 ∧
    x.toNat / 2 ^ 51 < 256 := by
  have hdiv : x.toNat / 2 ^ 51 < 256 := div_pow51_lt (Nat.lt_of_lt_of_eq hx (by decide))
  refine ⟨?_, hdiv⟩
  rw [u8ToU64_toNat, u64ToU8_toNat, u64_shr51]
  exact Nat.mod_eq_of_lt hdiv

theorem fe_from_bytes_tight_spec (h : SepHeap) (out1 arg1 : Ptr) (bs : Fin 32 → U8)
    (hout : feAlloc h out1) (hbytes : bytes32At h arg1 bs) :
    ∃ h', _fe_from_bytes h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        r0.toNat < 2 ^ 51 ∧ r1.toNat < 2 ^ 51 ∧ r2.toNat < 2 ^ 51 ∧
        r3.toNat < 2 ^ 51 ∧ r4.toNat < 2 ^ 52 + 256 ∧
        eval51 r0 r1 r2 r3 r4 = evalBytes32 bs := by
  have hb (i : Nat) (hi : i < 32) :
      readArrByte h arg1 32 (Int64.ofInt (i : Int)) = .ok (bs ⟨i, hi⟩) := hbytes ⟨i, hi⟩
  let b (i : Nat) (hi : i < 32) : U8 := bs ⟨i, hi⟩
  have hbt (i : Nat) (hi : i < 32) : (b i hi).toNat < 256 := UInt8.toNat_lt _
  -- Shifts of bytes 1..31 (opaque intermediates keep AST strictly linear)
  obtain ⟨x1,  hs1,  hx1_def⟩  := step_shl (u8ToU64 (b 31 (by decide))) (44 : U64) (by decide)
  obtain ⟨x2,  hs2,  hx2_def⟩  := step_shl (u8ToU64 (b 30 (by decide))) (36 : U64) (by decide)
  obtain ⟨x3,  hs3,  hx3_def⟩  := step_shl (u8ToU64 (b 29 (by decide))) (28 : U64) (by decide)
  obtain ⟨x4,  hs4,  hx4_def⟩  := step_shl (u8ToU64 (b 28 (by decide))) (20 : U64) (by decide)
  obtain ⟨x5,  hs5,  hx5_def⟩  := step_shl (u8ToU64 (b 27 (by decide))) (12 : U64) (by decide)
  obtain ⟨x6,  hs6,  hx6_def⟩  := step_shl (u8ToU64 (b 26 (by decide))) (4  : U64) (by decide)
  obtain ⟨x7,  hs7,  hx7_def⟩  := step_shl (u8ToU64 (b 25 (by decide))) (47 : U64) (by decide)
  obtain ⟨x8,  hs8,  hx8_def⟩  := step_shl (u8ToU64 (b 24 (by decide))) (39 : U64) (by decide)
  obtain ⟨x9,  hs9,  hx9_def⟩  := step_shl (u8ToU64 (b 23 (by decide))) (31 : U64) (by decide)
  obtain ⟨x10, hs10, hx10_def⟩ := step_shl (u8ToU64 (b 22 (by decide))) (23 : U64) (by decide)
  obtain ⟨x11, hs11, hx11_def⟩ := step_shl (u8ToU64 (b 21 (by decide))) (15 : U64) (by decide)
  obtain ⟨x12, hs12, hx12_def⟩ := step_shl (u8ToU64 (b 20 (by decide))) (7  : U64) (by decide)
  obtain ⟨x13, hs13, hx13_def⟩ := step_shl (u8ToU64 (b 19 (by decide))) (50 : U64) (by decide)
  obtain ⟨x14, hs14, hx14_def⟩ := step_shl (u8ToU64 (b 18 (by decide))) (42 : U64) (by decide)
  obtain ⟨x15, hs15, hx15_def⟩ := step_shl (u8ToU64 (b 17 (by decide))) (34 : U64) (by decide)
  obtain ⟨x16, hs16, hx16_def⟩ := step_shl (u8ToU64 (b 16 (by decide))) (26 : U64) (by decide)
  obtain ⟨x17, hs17, hx17_def⟩ := step_shl (u8ToU64 (b 15 (by decide))) (18 : U64) (by decide)
  obtain ⟨x18, hs18, hx18_def⟩ := step_shl (u8ToU64 (b 14 (by decide))) (10 : U64) (by decide)
  obtain ⟨x19, hs19, hx19_def⟩ := step_shl (u8ToU64 (b 13 (by decide))) (2  : U64) (by decide)
  obtain ⟨x20, hs20, hx20_def⟩ := step_shl (u8ToU64 (b 12 (by decide))) (45 : U64) (by decide)
  obtain ⟨x21, hs21, hx21_def⟩ := step_shl (u8ToU64 (b 11 (by decide))) (37 : U64) (by decide)
  obtain ⟨x22, hs22, hx22_def⟩ := step_shl (u8ToU64 (b 10 (by decide))) (29 : U64) (by decide)
  obtain ⟨x23, hs23, hx23_def⟩ := step_shl (u8ToU64 (b 9  (by decide))) (21 : U64) (by decide)
  obtain ⟨x24, hs24, hx24_def⟩ := step_shl (u8ToU64 (b 8  (by decide))) (13 : U64) (by decide)
  obtain ⟨x25, hs25, hx25_def⟩ := step_shl (u8ToU64 (b 7  (by decide))) (5  : U64) (by decide)
  obtain ⟨x26, hs26, hx26_def⟩ := step_shl (u8ToU64 (b 6  (by decide))) (48 : U64) (by decide)
  obtain ⟨x27, hs27, hx27_def⟩ := step_shl (u8ToU64 (b 5  (by decide))) (40 : U64) (by decide)
  obtain ⟨x28, hs28, hx28_def⟩ := step_shl (u8ToU64 (b 4  (by decide))) (32 : U64) (by decide)
  obtain ⟨x29, hs29, hx29_def⟩ := step_shl (u8ToU64 (b 3  (by decide))) (24 : U64) (by decide)
  obtain ⟨x30, hs30, hx30_def⟩ := step_shl (u8ToU64 (b 2  (by decide))) (16 : U64) (by decide)
  obtain ⟨x31, hs31, hx31_def⟩ := step_shl (u8ToU64 (b 1  (by decide))) (8  : U64) (by decide)
  let x32 := b 0 (by decide)
  have hx1  : x1.toNat  = (b 31 (by decide)).toNat * 2 ^ 44 := hx1_def  ▸ u8Shl_val _ 44 (by decide)
  have hx2  : x2.toNat  = (b 30 (by decide)).toNat * 2 ^ 36 := hx2_def  ▸ u8Shl_val _ 36 (by decide)
  have hx3  : x3.toNat  = (b 29 (by decide)).toNat * 2 ^ 28 := hx3_def  ▸ u8Shl_val _ 28 (by decide)
  have hx4  : x4.toNat  = (b 28 (by decide)).toNat * 2 ^ 20 := hx4_def  ▸ u8Shl_val _ 20 (by decide)
  have hx5  : x5.toNat  = (b 27 (by decide)).toNat * 2 ^ 12 := hx5_def  ▸ u8Shl_val _ 12 (by decide)
  have hx6  : x6.toNat  = (b 26 (by decide)).toNat * 2 ^ 4  := hx6_def  ▸ u8Shl_val _ 4  (by decide)
  have hx7  : x7.toNat  = (b 25 (by decide)).toNat * 2 ^ 47 := hx7_def  ▸ u8Shl_val _ 47 (by decide)
  have hx8  : x8.toNat  = (b 24 (by decide)).toNat * 2 ^ 39 := hx8_def  ▸ u8Shl_val _ 39 (by decide)
  have hx9  : x9.toNat  = (b 23 (by decide)).toNat * 2 ^ 31 := hx9_def  ▸ u8Shl_val _ 31 (by decide)
  have hx10 : x10.toNat = (b 22 (by decide)).toNat * 2 ^ 23 := hx10_def ▸ u8Shl_val _ 23 (by decide)
  have hx11 : x11.toNat = (b 21 (by decide)).toNat * 2 ^ 15 := hx11_def ▸ u8Shl_val _ 15 (by decide)
  have hx12 : x12.toNat = (b 20 (by decide)).toNat * 2 ^ 7  := hx12_def ▸ u8Shl_val _ 7  (by decide)
  have hx13 : x13.toNat = (b 19 (by decide)).toNat * 2 ^ 50 := hx13_def ▸ u8Shl_val _ 50 (by decide)
  have hx14 : x14.toNat = (b 18 (by decide)).toNat * 2 ^ 42 := hx14_def ▸ u8Shl_val _ 42 (by decide)
  have hx15 : x15.toNat = (b 17 (by decide)).toNat * 2 ^ 34 := hx15_def ▸ u8Shl_val _ 34 (by decide)
  have hx16 : x16.toNat = (b 16 (by decide)).toNat * 2 ^ 26 := hx16_def ▸ u8Shl_val _ 26 (by decide)
  have hx17 : x17.toNat = (b 15 (by decide)).toNat * 2 ^ 18 := hx17_def ▸ u8Shl_val _ 18 (by decide)
  have hx18 : x18.toNat = (b 14 (by decide)).toNat * 2 ^ 10 := hx18_def ▸ u8Shl_val _ 10 (by decide)
  have hx19 : x19.toNat = (b 13 (by decide)).toNat * 2 ^ 2  := hx19_def ▸ u8Shl_val _ 2  (by decide)
  have hx20 : x20.toNat = (b 12 (by decide)).toNat * 2 ^ 45 := hx20_def ▸ u8Shl_val _ 45 (by decide)
  have hx21 : x21.toNat = (b 11 (by decide)).toNat * 2 ^ 37 := hx21_def ▸ u8Shl_val _ 37 (by decide)
  have hx22 : x22.toNat = (b 10 (by decide)).toNat * 2 ^ 29 := hx22_def ▸ u8Shl_val _ 29 (by decide)
  have hx23 : x23.toNat = (b 9  (by decide)).toNat * 2 ^ 21 := hx23_def ▸ u8Shl_val _ 21 (by decide)
  have hx24 : x24.toNat = (b 8  (by decide)).toNat * 2 ^ 13 := hx24_def ▸ u8Shl_val _ 13 (by decide)
  have hx25 : x25.toNat = (b 7  (by decide)).toNat * 2 ^ 5  := hx25_def ▸ u8Shl_val _ 5  (by decide)
  have hx26 : x26.toNat = (b 6  (by decide)).toNat * 2 ^ 48 := hx26_def ▸ u8Shl_val _ 48 (by decide)
  have hx27 : x27.toNat = (b 5  (by decide)).toNat * 2 ^ 40 := hx27_def ▸ u8Shl_val _ 40 (by decide)
  have hx28 : x28.toNat = (b 4  (by decide)).toNat * 2 ^ 32 := hx28_def ▸ u8Shl_val _ 32 (by decide)
  have hx29 : x29.toNat = (b 3  (by decide)).toNat * 2 ^ 24 := hx29_def ▸ u8Shl_val _ 24 (by decide)
  have hx30 : x30.toNat = (b 2  (by decide)).toNat * 2 ^ 16 := hx30_def ▸ u8Shl_val _ 16 (by decide)
  have hx31 : x31.toNat = (b 1  (by decide)).toNat * 2 ^ 8  := hx31_def ▸ u8Shl_val _ 8  (by decide)
  have hx32u : (u8ToU64 x32).toNat = (b 0 (by decide)).toNat := u8ToU64_toNat x32
  -- Limb 0
  obtain ⟨x38, hx38_def⟩ : ∃ v : U64,
      v = x26 + (x27 + (x28 + (x29 + (x30 + (x31 + u8ToU64 x32))))) := ⟨_, rfl⟩
  let L0 := (b 0 (by decide)).toNat + ((b 1 (by decide)).toNat * 2 ^ 8 +
    (b 2 (by decide)).toNat * 2 ^ 16 + (b 3 (by decide)).toNat * 2 ^ 24 +
    (b 4 (by decide)).toNat * 2 ^ 32 + (b 5 (by decide)).toNat * 2 ^ 40 +
    (b 6 (by decide)).toNat * 2 ^ 48)
  have ⟨hx38, hx38_lt⟩ := fb_sum6_spec x26 x27 x28 x29 x30 x31 (u8ToU64 x32) 8
    _ _ _ _ _ _ _ hx26 hx27 hx28 hx29 hx30 hx31 hx32u
    (hbt 1 (by decide)) (hbt 2 (by decide)) (hbt 3 (by decide))
    (hbt 4 (by decide)) (hbt 5 (by decide)) (hbt 6 (by decide)) (hbt 0 (by decide)) (by decide)
  rw [← hx38_def] at hx38 hx38_lt
  change x38.toNat = L0 at hx38
  let x39 := x38 &&& (2251799813685247 : U64)
  obtain ⟨x40w, hs40, hx40w_def⟩ := step_shr51 x38
  have hx39 : x39.toNat = L0 % 2 ^ 51 := hx38 ▸ u64_and_mask51 x38
  have ⟨hx40_raw, hx40_lt⟩ := fb_carry_u8 x38 (Nat.lt_trans hx38_lt (by decide))
  have hx40 : (u8ToU64 (u64ToU8 x40w)).toNat = L0 / 2 ^ 51 := by rw [hx40w_def, hx40_raw, hx38]
  have hx40_lt' : L0 / 2 ^ 51 < 256 := hx38 ▸ hx40_lt
  -- Limb 1
  obtain ⟨x46, hx46_def⟩ : ∃ v : U64,
      v = x20 + (x21 + (x22 + (x23 + (x24 + (x25 + u8ToU64 (u64ToU8 x40w)))))) := ⟨_, rfl⟩
  let S1 := (b 7 (by decide)).toNat * 2 ^ 5 + (b 8 (by decide)).toNat * 2 ^ 13 +
    (b 9 (by decide)).toNat * 2 ^ 21 + (b 10 (by decide)).toNat * 2 ^ 29 +
    (b 11 (by decide)).toNat * 2 ^ 37 + (b 12 (by decide)).toNat * 2 ^ 45
  have ⟨hx46, hx46_lt⟩ := fb_sum6_spec x20 x21 x22 x23 x24 x25 (u8ToU64 (u64ToU8 x40w)) 5
    _ _ _ _ _ _ _ hx20 hx21 hx22 hx23 hx24 hx25 hx40
    (hbt 7 (by decide)) (hbt 8 (by decide)) (hbt 9 (by decide))
    (hbt 10 (by decide)) (hbt 11 (by decide)) (hbt 12 (by decide)) hx40_lt' (by decide)
  rw [← hx46_def] at hx46 hx46_lt
  change x46.toNat = L0 / 2 ^ 51 + S1 at hx46
  let x47 := x46 &&& (2251799813685247 : U64)
  obtain ⟨x48w, hs48, hx48w_def⟩ := step_shr51 x46
  have hx47 : x47.toNat = (L0 / 2 ^ 51 + S1) % 2 ^ 51 := hx46 ▸ u64_and_mask51 x46
  have ⟨hx48_raw, hx48_lt⟩ := fb_carry_u8 x46 (Nat.lt_trans hx46_lt (by decide))
  have hx48 : (u8ToU64 (u64ToU8 x48w)).toNat = (L0 / 2 ^ 51 + S1) / 2 ^ 51 := by rw [hx48w_def, hx48_raw, hx46]
  have hx48_lt' : (L0 / 2 ^ 51 + S1) / 2 ^ 51 < 256 := hx46 ▸ hx48_lt
  -- Limb 2
  obtain ⟨x55, hx55_def⟩ : ∃ v : U64,
      v = x13 + (x14 + (x15 + (x16 + (x17 + (x18 + (x19 + u8ToU64 (u64ToU8 x48w))))))) := ⟨_, rfl⟩
  let S2 := (b 13 (by decide)).toNat * 2 ^ 2 + (b 14 (by decide)).toNat * 2 ^ 10 +
    (b 15 (by decide)).toNat * 2 ^ 18 + (b 16 (by decide)).toNat * 2 ^ 26 +
    (b 17 (by decide)).toNat * 2 ^ 34 + (b 18 (by decide)).toNat * 2 ^ 42 +
    (b 19 (by decide)).toNat * 2 ^ 50
  have ⟨hx55, hx55_lt⟩ := fb_sum7_spec x13 x14 x15 x16 x17 x18 x19 (u8ToU64 (u64ToU8 x48w)) 2
    _ _ _ _ _ _ _ _ hx13 hx14 hx15 hx16 hx17 hx18 hx19 hx48
    (hbt 13 (by decide)) (hbt 14 (by decide)) (hbt 15 (by decide))
    (hbt 16 (by decide)) (hbt 17 (by decide)) (hbt 18 (by decide)) (hbt 19 (by decide)) hx48_lt' (by decide)
  rw [← hx55_def] at hx55 hx55_lt
  change x55.toNat = (L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2 at hx55
  let x56 := x55 &&& (2251799813685247 : U64)
  obtain ⟨x57w, hs57, hx57w_def⟩ := step_shr51 x55
  have hx56 : x56.toNat = ((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) % 2 ^ 51 := hx55 ▸ u64_and_mask51 x55
  have ⟨hx57_raw, hx57_lt⟩ := fb_carry_u8 x55 (Nat.lt_trans hx55_lt (by decide))
  have hx57 : (u8ToU64 (u64ToU8 x57w)).toNat = ((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) / 2 ^ 51 := by rw [hx57w_def, hx57_raw, hx55]
  have hx57_lt' : ((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) / 2 ^ 51 < 256 := hx55 ▸ hx57_lt
  -- Limb 3
  obtain ⟨x63, hx63_def⟩ : ∃ v : U64,
      v = x7 + (x8 + (x9 + (x10 + (x11 + (x12 + u8ToU64 (u64ToU8 x57w)))))) := ⟨_, rfl⟩
  let S3 := (b 20 (by decide)).toNat * 2 ^ 7 + (b 21 (by decide)).toNat * 2 ^ 15 +
    (b 22 (by decide)).toNat * 2 ^ 23 + (b 23 (by decide)).toNat * 2 ^ 31 +
    (b 24 (by decide)).toNat * 2 ^ 39 + (b 25 (by decide)).toNat * 2 ^ 47
  have ⟨hx63, hx63_lt⟩ := fb_sum6_spec x7 x8 x9 x10 x11 x12 (u8ToU64 (u64ToU8 x57w)) 7
    _ _ _ _ _ _ _ hx7 hx8 hx9 hx10 hx11 hx12 hx57
    (hbt 20 (by decide)) (hbt 21 (by decide)) (hbt 22 (by decide))
    (hbt 23 (by decide)) (hbt 24 (by decide)) (hbt 25 (by decide)) hx57_lt' (by decide)
  rw [← hx63_def] at hx63 hx63_lt
  change x63.toNat = ((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) / 2 ^ 51 + S3 at hx63
  let x64 := x63 &&& (2251799813685247 : U64)
  obtain ⟨x65w, hs65, hx65w_def⟩ := step_shr51 x63
  have hx64 : x64.toNat = (((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) / 2 ^ 51 + S3) % 2 ^ 51 := hx63 ▸ u64_and_mask51 x63
  have ⟨hx65_raw, hx65_lt⟩ := fb_carry_u8 x63 (Nat.lt_trans hx63_lt (by decide))
  have hx65 : (u8ToU64 (u64ToU8 x65w)).toNat = (((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) / 2 ^ 51 + S3) / 2 ^ 51 := by rw [hx65w_def, hx65_raw, hx63]
  have hx65_lt' : (((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) / 2 ^ 51 + S3) / 2 ^ 51 < 256 := hx63 ▸ hx65_lt
  -- Limb 4
  obtain ⟨x71, hx71_def⟩ : ∃ v : U64,
      v = x1 + (x2 + (x3 + (x4 + (x5 + (x6 + u8ToU64 (u64ToU8 x65w)))))) := ⟨_, rfl⟩
  let S4 := (b 26 (by decide)).toNat * 2 ^ 4 + (b 27 (by decide)).toNat * 2 ^ 12 +
    (b 28 (by decide)).toNat * 2 ^ 20 + (b 29 (by decide)).toNat * 2 ^ 28 +
    (b 30 (by decide)).toNat * 2 ^ 36 + (b 31 (by decide)).toNat * 2 ^ 44
  have ⟨hx71, hx71_lt⟩ := fb_sum6_spec x1 x2 x3 x4 x5 x6 (u8ToU64 (u64ToU8 x65w)) 4
    _ _ _ _ _ _ _ hx1 hx2 hx3 hx4 hx5 hx6 hx65
    (hbt 26 (by decide)) (hbt 27 (by decide)) (hbt 28 (by decide))
    (hbt 29 (by decide)) (hbt 30 (by decide)) (hbt 31 (by decide)) hx65_lt' (by decide)
  rw [← hx71_def] at hx71 hx71_lt
  change x71.toNat = (((L0 / 2 ^ 51 + S1) / 2 ^ 51 + S2) / 2 ^ 51 + S3) / 2 ^ 51 + S4 at hx71
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFeLimbs_spec hout x39 x47 x56 x64 x71
  refine ⟨h', ?_, halloc', hfr, x39, x47, x56, x64, x71, hat',
    hx39 ▸ Nat.mod_lt _ (Nat.two_pow_pos 51),
    hx47 ▸ Nat.mod_lt _ (Nat.two_pow_pos 51),
    hx56 ▸ Nat.mod_lt _ (Nat.two_pow_pos 51),
    hx64 ▸ Nat.mod_lt _ (Nat.two_pow_pos 51),
    hx71_lt, ?_⟩
  · unfold _fe_from_bytes
    have hr31 : readArrByte h arg1 32 (31 : I64) = .ok (b 31 (by decide)) := hb 31 (by decide)
    have hr30 : readArrByte h arg1 32 (30 : I64) = .ok (b 30 (by decide)) := hb 30 (by decide)
    have hr29 : readArrByte h arg1 32 (29 : I64) = .ok (b 29 (by decide)) := hb 29 (by decide)
    have hr28 : readArrByte h arg1 32 (28 : I64) = .ok (b 28 (by decide)) := hb 28 (by decide)
    have hr27 : readArrByte h arg1 32 (27 : I64) = .ok (b 27 (by decide)) := hb 27 (by decide)
    have hr26 : readArrByte h arg1 32 (26 : I64) = .ok (b 26 (by decide)) := hb 26 (by decide)
    have hr25 : readArrByte h arg1 32 (25 : I64) = .ok (b 25 (by decide)) := hb 25 (by decide)
    have hr24 : readArrByte h arg1 32 (24 : I64) = .ok (b 24 (by decide)) := hb 24 (by decide)
    have hr23 : readArrByte h arg1 32 (23 : I64) = .ok (b 23 (by decide)) := hb 23 (by decide)
    have hr22 : readArrByte h arg1 32 (22 : I64) = .ok (b 22 (by decide)) := hb 22 (by decide)
    have hr21 : readArrByte h arg1 32 (21 : I64) = .ok (b 21 (by decide)) := hb 21 (by decide)
    have hr20 : readArrByte h arg1 32 (20 : I64) = .ok (b 20 (by decide)) := hb 20 (by decide)
    have hr19 : readArrByte h arg1 32 (19 : I64) = .ok (b 19 (by decide)) := hb 19 (by decide)
    have hr18 : readArrByte h arg1 32 (18 : I64) = .ok (b 18 (by decide)) := hb 18 (by decide)
    have hr17 : readArrByte h arg1 32 (17 : I64) = .ok (b 17 (by decide)) := hb 17 (by decide)
    have hr16 : readArrByte h arg1 32 (16 : I64) = .ok (b 16 (by decide)) := hb 16 (by decide)
    have hr15 : readArrByte h arg1 32 (15 : I64) = .ok (b 15 (by decide)) := hb 15 (by decide)
    have hr14 : readArrByte h arg1 32 (14 : I64) = .ok (b 14 (by decide)) := hb 14 (by decide)
    have hr13 : readArrByte h arg1 32 (13 : I64) = .ok (b 13 (by decide)) := hb 13 (by decide)
    have hr12 : readArrByte h arg1 32 (12 : I64) = .ok (b 12 (by decide)) := hb 12 (by decide)
    have hr11 : readArrByte h arg1 32 (11 : I64) = .ok (b 11 (by decide)) := hb 11 (by decide)
    have hr10 : readArrByte h arg1 32 (10 : I64) = .ok (b 10 (by decide)) := hb 10 (by decide)
    have hr9  : readArrByte h arg1 32 (9  : I64) = .ok (b 9  (by decide)) := hb 9  (by decide)
    have hr8  : readArrByte h arg1 32 (8  : I64) = .ok (b 8  (by decide)) := hb 8  (by decide)
    have hr7  : readArrByte h arg1 32 (7  : I64) = .ok (b 7  (by decide)) := hb 7  (by decide)
    have hr6  : readArrByte h arg1 32 (6  : I64) = .ok (b 6  (by decide)) := hb 6  (by decide)
    have hr5  : readArrByte h arg1 32 (5  : I64) = .ok (b 5  (by decide)) := hb 5  (by decide)
    have hr4  : readArrByte h arg1 32 (4  : I64) = .ok (b 4  (by decide)) := hb 4  (by decide)
    have hr3  : readArrByte h arg1 32 (3  : I64) = .ok (b 3  (by decide)) := hb 3  (by decide)
    have hr2  : readArrByte h arg1 32 (2  : I64) = .ok (b 2  (by decide)) := hb 2  (by decide)
    have hr1  : readArrByte h arg1 32 (1  : I64) = .ok (b 1  (by decide)) := hb 1  (by decide)
    have hr0  : readArrByte h arg1 32 (0  : I64) = .ok x32 := hb 0 (by decide)
    simp only [hr31, hr30, hr29, hr28, hr27, hr26, hr25, hr24,
      hr23, hr22, hr21, hr20, hr19, hr18, hr17, hr16,
      hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8,
      hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, bind_ok_eq, result_bind_pure]
    rw [hs1, bind_ok_eq, hs2, bind_ok_eq, hs3, bind_ok_eq, hs4, bind_ok_eq,
      hs5, bind_ok_eq, hs6, bind_ok_eq, hs7, bind_ok_eq, hs8, bind_ok_eq,
      hs9, bind_ok_eq, hs10, bind_ok_eq, hs11, bind_ok_eq, hs12, bind_ok_eq,
      hs13, bind_ok_eq, hs14, bind_ok_eq, hs15, bind_ok_eq, hs16, bind_ok_eq,
      hs17, bind_ok_eq, hs18, bind_ok_eq, hs19, bind_ok_eq, hs20, bind_ok_eq,
      hs21, bind_ok_eq, hs22, bind_ok_eq, hs23, bind_ok_eq, hs24, bind_ok_eq,
      hs25, bind_ok_eq, hs26, bind_ok_eq, hs27, bind_ok_eq, hs28, bind_ok_eq,
      hs29, bind_ok_eq, hs30, bind_ok_eq, hs31, bind_ok_eq,
      ← hx38_def, hs40, bind_ok_eq, ← hx46_def, hs48, bind_ok_eq,
      ← hx55_def, hs57, bind_ok_eq, ← hx63_def, hs65, bind_ok_eq, ← hx71_def]
    dsimp only [writeFeLimbs] at hw
    dsimp only [x39, x47, x56, x64] at hw
    simpa only [result_bind_pure] using hw
  · unfold eval51
    rw [hx39, hx47, hx56, hx64, hx71, limbs_from_chunks_eq]
    rw [evalBytes32_eq_sum]
    dsimp only [L0, S1, S2, S3, S4, b]
    simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.reduceAdd, Nat.add_assoc]

theorem fe_from_bytes_spec (h : SepHeap) (out1 arg1 : Ptr) (bs : Fin 32 → U8)
    (hout : feAlloc h out1) (hbytes : bytes32At h arg1 bs) :
    ∃ h', _fe_from_bytes h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        LooseBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 = evalBytes32 bs := by
  obtain ⟨h', hok, ha, hfr, r0, r1, r2, r3, r4, hat, h0, h1, h2, h3, h4, hev⟩ :=
    fe_from_bytes_tight_spec h out1 arg1 bs hout hbytes
  exact ⟨h', hok, ha, hfr, r0, r1, r2, r3, r4, hat,
    ⟨Nat.lt_trans h0 (by decide), Nat.lt_trans h1 (by decide),
     Nat.lt_trans h2 (by decide), Nat.lt_trans h3 (by decide),
     Nat.lt_trans h4 (by decide)⟩, hev⟩

end CryptoVerified.Curve25519Proof
