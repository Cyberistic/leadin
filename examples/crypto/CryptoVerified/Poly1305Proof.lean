import CryptoVerified.Poly1305Captured
import CryptoVerified.Poly1305Spec

namespace CryptoVerified.Poly1305Proof

open LeadinTrusted
open CryptoVerified.Poly1305Captured
open CryptoVerified.Poly1305Spec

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

private theorem u64Shr_44 (a : U64) : u64Shr a (44 : U64) = .ok (a >>> (44 : U64)) :=
  u64Shr_lt (by decide)

private theorem u64Shr_43 (a : U64) : u64Shr a (43 : U64) = .ok (a >>> (43 : U64)) :=
  u64Shr_lt (by decide)

private theorem u64Shr_23 (a : U64) : u64Shr a (23 : U64) = .ok (a >>> (23 : U64)) :=
  u64Shr_lt (by decide)

private theorem u64Shl_20 (a : U64) : u64Shl a (20 : U64) = .ok (a <<< (20 : U64)) :=
  u64Shl_lt (by decide)

private theorem u64Shl_21 (a : U64) : u64Shl a (21 : U64) = .ok (a <<< (21 : U64)) :=
  u64Shl_lt (by decide)

private theorem u64Shl_41 (a : U64) : u64Shl a (41 : U64) = .ok (a <<< (41 : U64)) :=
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

private theorem u64_add_eq_nat {x y : U64} (hlt : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [u64_add_toNat]
  exact Nat.mod_eq_of_lt hlt

private theorem u64_sub_toNat (x y : U64) (hle : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat :=
  UInt64.toNat_sub_of_le x y (UInt64.le_iff_toNat_le.mpr hle)

private theorem u64_mul_toNat (x y : U64) :
    (x * y).toNat = (x.toNat * y.toNat) % 2 ^ 64 :=
  UInt64.toNat_mul x y

private theorem u64_and_mask44 (x : U64) :
    (x &&& (17592186044415 : U64)).toNat = x.toNat % 2 ^ 44 := by
  have hm : (17592186044415 : U64).toNat = 2 ^ 44 - 1 := by decide
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_and_mask43 (x : U64) :
    (x &&& (8796093022207 : U64)).toNat = x.toNat % 2 ^ 43 := by
  have hm : (8796093022207 : U64).toNat = 2 ^ 43 - 1 := by decide
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_and_allones (x : U64) :
    x &&& (18446744073709551615 : U64) = x := by
  apply UInt64.toNat_inj.mp
  have hm : (18446744073709551615 : U64).toNat = 2 ^ 64 - 1 := by decide
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt x.toNat_lt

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

private theorem u64_shr44 (x : U64) : (x >>> (44 : U64)).toNat = x.toNat / 2 ^ 44 :=
  u64_shr_nat x 44 (by decide)

private theorem u64_shr43 (x : U64) : (x >>> (43 : U64)).toNat = x.toNat / 2 ^ 43 :=
  u64_shr_nat x 43 (by decide)

private theorem u64_shr23 (x : U64) : (x >>> (23 : U64)).toNat = x.toNat / 2 ^ 23 :=
  u64_shr_nat x 23 (by decide)

private theorem u64_shr8 (x : U64) : (x >>> (8 : U64)).toNat = x.toNat / 256 :=
  u64_shr_nat x 8 (by decide)

private theorem u64ToU8_and_255 (x : U64) :
    (u64ToU8 x &&& (255 : U8)).toNat = x.toNat % 256 := by
  have h255 : (255 : U8).toNat = 2 ^ 8 - 1 := rfl
  rw [UInt8.toNat_and, u64ToU8_toNat, h255, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem nat_lor_disjoint_pow (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  have hsh : b * 2 ^ k = b <<< k := (Nat.shiftLeft_eq b k).symm
  rw [hsh]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · have hfa : decide (k ≤ i) = false := by simp; omega
    have hmod : (a + b <<< k) / 2 ^ i % 2 = a / 2 ^ i % 2 := by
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

/-! ## Reusable SepHeap array helpers for 3-limb field elements and 32-byte buffers -/

private theorem ptrAdd_zero_mul8 (p : Ptr) (hp : p.offset = 0) (k : Nat) (hk : k < 3) :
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
    (hp : p.offset = 0) (hl : h p.alloc = some blk) (hb : 24 ≤ blk.size) (hk : k < 3) :
    ∃ h' blk', writeArrU64LE h p 3 (Int64.ofInt (k : Int)) v = .ok h' ∧
      h' p.alloc = some blk' ∧ blk'.size = blk.size ∧
      (∀ a ≠ p.alloc, h' a = h a) ∧
      (∀ i < 3, i ≠ k → readArrU64LE h' p 3 (Int64.ofInt (i : Int)) = readArrU64LE h p 3 (Int64.ofInt (i : Int))) ∧
      readArrU64LE h' p 3 (Int64.ofInt (k : Int)) = .ok v := by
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

private def writeFe3Limbs (h : SepHeap) (p : Ptr) (v0 v1 v2 : U64) : Result SepHeap := do
  let h ← writeArrU64LE h p 3 (0 : I64) v0
  let h ← writeArrU64LE h p 3 (1 : I64) v1
  let h ← writeArrU64LE h p 3 (2 : I64) v2
  pure h

private theorem writeFe3Limbs_spec {h : SepHeap} {p : Ptr}
    (hall : fe3Alloc h p) (v0 v1 v2 : U64) :
    ∃ h', writeFe3Limbs h p v0 v1 v2 = .ok h' ∧
      fe3Alloc h' p ∧ fe3At h' p v0 v1 v2 ∧
      (∀ a ≠ p.alloc, h' a = h a) := by
  rcases hall with ⟨hp, blk0, hl0, hb0⟩
  obtain ⟨h1, blk1, hw0, hl1, hs1, hfr1, _, hr10⟩ := writeArrU64LE_step (k := 0) (v := v0) hp hl0 hb0 (by decide)
  obtain ⟨h2, blk2, hw1, hl2, hs2, hfr2, ho2, hr21⟩ := writeArrU64LE_step (k := 1) (v := v1) hp hl1 (by omega) (by decide)
  obtain ⟨h3, blk3, hw2, hl3, hs3, hfr3, ho3, hr32⟩ := writeArrU64LE_step (k := 2) (v := v2) hp hl2 (by omega) (by decide)
  have h0_eq : (0 : I64) = Int64.ofInt ((0 : Nat) : Int) := rfl
  have h1_eq : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := rfl
  have h2_eq : (2 : I64) = Int64.ofInt ((2 : Nat) : Int) := rfl
  refine ⟨h3, ?_, ⟨hp, blk3, hl3, by omega⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold writeFe3Limbs
    rw [h0_eq, hw0, bind_ok_eq, h1_eq, hw1, bind_ok_eq, h2_eq, hw2]
  · rw [h0_eq, ho3 0 (by decide) (by decide), ho2 0 (by decide) (by decide), hr10]
  · rw [h1_eq, ho3 1 (by decide) (by decide), hr21]
  · rw [h2_eq]; exact hr32
  · intro a ha
    rw [hfr3 a ha, hfr2 a ha, hfr1 a ha]

private theorem readArrU64LE_of_frame {h h' : SepHeap} {p : Ptr} {idx : I64}
    (hfr : h' p.alloc = h p.alloc) :
    readArrU64LE h' p 3 idx = readArrU64LE h p 3 idx := by
  unfold readArrU64LE
  split
  · rfl
  · cases hpa : ptrAdd p (Int64.ofInt (idx.toInt * 8)) with
    | ub msg => rfl
    | ok q =>
      have hqa : q.alloc = p.alloc := by
        dsimp only [ptrAdd] at hpa
        split at hpa
        · cases hpa
        · injection hpa with hq; rw [← hq]
      simp only [bind_ok_eq, readU64LE, hqa, hfr]

private theorem fe3At_of_frame {h h' : SepHeap} {p : Ptr} {l0 l1 l2 : U64}
    (hat : fe3At h p l0 l1 l2) (hfr : h' p.alloc = h p.alloc) :
    fe3At h' p l0 l1 l2 := by
  rcases hat with ⟨h0, h1, h2⟩
  exact ⟨by rw [readArrU64LE_of_frame hfr]; exact h0,
         by rw [readArrU64LE_of_frame hfr]; exact h1,
         by rw [readArrU64LE_of_frame hfr]; exact h2⟩

private theorem fe3Alloc_of_frame {h h' : SepHeap} {p : Ptr}
    (hall : fe3Alloc h p) (hfr : h' p.alloc = h p.alloc) :
    fe3Alloc h' p := by
  rcases hall with ⟨hp, blk, hl, hb⟩
  exact ⟨hp, blk, by rw [hfr]; exact hl, hb⟩

private theorem bytes32Alloc_of_frame {h h' : SepHeap} {p : Ptr}
    (hall : bytes32Alloc h p) (hfr : h' p.alloc = h p.alloc) :
    bytes32Alloc h' p := by
  rcases hall with ⟨hp, blk, hl, hb⟩
  exact ⟨hp, blk, by rw [hfr]; exact hl, hb⟩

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

/-! ## Helper arithmetic proofs: `_addcarryx_u44`, `_subborrowx_u44`, `_addcarryx_u43`, `_subborrowx_u43`, `fiat_cmovznz_u64` -/

theorem addcarryx_u44_spec (arg1 : U8) (arg2 arg3 : U64)
    (hc : arg1.toNat ≤ 1) (h2 : arg2.toNat < 2 ^ 44) (h3 : arg3.toNat < 2 ^ 44) :
    ∃ r c, _addcarryx_u44 arg1 arg2 arg3 = .ok (r, c) ∧
      r.toNat < 2 ^ 44 ∧ c.toNat ≤ 1 ∧
      r.toNat + c.toNat * 2 ^ 44 = arg1.toNat + arg2.toNat + arg3.toNat := by
  let x1 : U64 := u8ToU64 arg1 + arg2 + arg3
  let x2 : U64 := x1 &&& (17592186044415 : U64)
  let x3 : U8 := u64ToU8 (x1 >>> (44 : U64))
  have hx1 : x1.toNat = arg1.toNat + arg2.toNat + arg3.toNat := by
    have h1 : (u8ToU64 arg1 + arg2).toNat = arg1.toNat + arg2.toNat := by
      rw [u64_add_toNat, u8ToU64_toNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [u64_add_toNat, h1]; exact Nat.mod_eq_of_lt (by omega)
  have hx2 : x2.toNat = x1.toNat % 2 ^ 44 := u64_and_mask44 x1
  have hx3 : x3.toNat = x1.toNat / 2 ^ 44 := by
    rw [u64ToU8_toNat, u64_shr44]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨x2, x3, ?_, by omega, by omega, by omega⟩
  unfold _addcarryx_u44
  simp only [u64Shr_44, bind_ok_eq]
  rfl

theorem addcarryx_u43_spec (arg1 : U8) (arg2 arg3 : U64)
    (hc : arg1.toNat ≤ 1) (h2 : arg2.toNat < 2 ^ 43) (h3 : arg3.toNat < 2 ^ 43) :
    ∃ r c, _addcarryx_u43 arg1 arg2 arg3 = .ok (r, c) ∧
      r.toNat < 2 ^ 43 ∧ c.toNat ≤ 1 ∧
      r.toNat + c.toNat * 2 ^ 43 = arg1.toNat + arg2.toNat + arg3.toNat := by
  let x1 : U64 := u8ToU64 arg1 + arg2 + arg3
  let x2 : U64 := x1 &&& (8796093022207 : U64)
  let x3 : U8 := u64ToU8 (x1 >>> (43 : U64))
  have hx1 : x1.toNat = arg1.toNat + arg2.toNat + arg3.toNat := by
    have h1 : (u8ToU64 arg1 + arg2).toNat = arg1.toNat + arg2.toNat := by
      rw [u64_add_toNat, u8ToU64_toNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [u64_add_toNat, h1]; exact Nat.mod_eq_of_lt (by omega)
  have hx2 : x2.toNat = x1.toNat % 2 ^ 43 := u64_and_mask43 x1
  have hx3 : x3.toNat = x1.toNat / 2 ^ 43 := by
    rw [u64ToU8_toNat, u64_shr43]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨x2, x3, ?_, by omega, by omega, by omega⟩
  unfold _addcarryx_u43
  simp only [u64Shr_43, bind_ok_eq]
  rfl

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

private theorem i8_neg_toU8_44 (x : I64) (h0 : -(2 ^ 44 : Int) ≤ x.toInt) (h1 : x.toInt < 2 ^ 44) :
    ((0 : U8) - i8ToU8 (i64ToI8 (x >>> (44 : I64)))).toNat = (if x.toInt < 0 then 1 else 0) := by
  have hsh : (x >>> (44 : I64)).toInt = (if x.toInt < 0 then (-1 : Int) else (0 : Int)) := by
    change (x.toBitVec.sshiftRight' ((44 : I64).toBitVec.smod 64)).toInt = _
    rw [show ((44 : I64).toBitVec.smod 64) = (44#64 : BitVec 64) from rfl, BitVec.toInt_sshiftRight']
    have hs44 : (44#64 : BitVec 64).toNat = 44 := rfl
    rw [hs44, Int.shiftRight_eq_div_pow]
    by_cases hx : x.toInt < 0 <;> simp [hx] <;> omega
  by_cases hx : x.toInt < 0
  · simp only [hx, ↓reduceIte] at hsh ⊢
    have hxeq : x >>> (44 : I64) = (-1 : I64) := Int64.toInt_inj.mp (hsh.trans (by decide))
    rw [hxeq]; decide
  · simp only [hx, ↓reduceIte] at hsh ⊢
    have hxeq : x >>> (44 : I64) = (0 : I64) := Int64.toInt_inj.mp (hsh.trans (by decide))
    rw [hxeq]; decide

private theorem i8_neg_toU8_43 (x : I64) (h0 : -(2 ^ 43 : Int) ≤ x.toInt) (h1 : x.toInt < 2 ^ 43) :
    ((0 : U8) - i8ToU8 (i64ToI8 (x >>> (43 : I64)))).toNat = (if x.toInt < 0 then 1 else 0) := by
  have hsh : (x >>> (43 : I64)).toInt = (if x.toInt < 0 then (-1 : Int) else (0 : Int)) := by
    change (x.toBitVec.sshiftRight' ((43 : I64).toBitVec.smod 64)).toInt = _
    rw [show ((43 : I64).toBitVec.smod 64) = (43#64 : BitVec 64) from rfl, BitVec.toInt_sshiftRight']
    have hs43 : (43#64 : BitVec 64).toNat = 43 := rfl
    rw [hs43, Int.shiftRight_eq_div_pow]
    by_cases hx : x.toInt < 0 <;> simp [hx] <;> omega
  by_cases hx : x.toInt < 0
  · simp only [hx, ↓reduceIte] at hsh ⊢
    have hxeq : x >>> (43 : I64) = (-1 : I64) := Int64.toInt_inj.mp (hsh.trans (by decide))
    rw [hxeq]; decide
  · simp only [hx, ↓reduceIte] at hsh ⊢
    have hxeq : x >>> (43 : I64) = (0 : I64) := Int64.toInt_inj.mp (hsh.trans (by decide))
    rw [hxeq]; decide

theorem subborrowx_u44_spec (arg1 : U8) (arg2 arg3 : U64)
    (hc : arg1.toNat ≤ 1) (h2 : arg2.toNat < 2 ^ 44) (h3 : arg3.toNat < 2 ^ 44) :
    ∃ r b, _subborrowx_u44 arg1 arg2 arg3 = .ok (r, b) ∧
      r.toNat < 2 ^ 44 ∧ b.toNat ≤ 1 ∧
      (r.toNat : Int) - (b.toNat : Int) * (2 ^ 44 : Int) =
        (arg2.toNat : Int) - (arg1.toNat : Int) - (arg3.toNat : Int) := by
  unfold _subborrowx_u44
  have hsh : i64Shr ((u64ToI64 arg2 - u8ToI64 arg1) - u64ToI64 arg3) (44 : I64) =
      .ok (((u64ToI64 arg2 - u8ToI64 arg1) - u64ToI64 arg3) >>> Int64.ofInt (44 : I64).toInt) :=
    i64Shr_lt (by decide) (by decide)
  simp only [hsh, bind_ok_eq]
  have h44 : Int64.ofInt (44 : I64).toInt = (44 : I64) := rfl
  rw [h44]
  let x1 : I64 := (u64ToI64 arg2 - u8ToI64 arg1) - u64ToI64 arg3
  have haI := u64ToI64_toInt arg2 (by omega)
  have hbI := u8ToI64_toInt arg1
  have hyI := u64ToI64_toInt arg3 (by omega)
  have hx1_1 : (u64ToI64 arg2 - u8ToI64 arg1).toInt = (arg2.toNat : Int) - arg1.toNat := by
    rw [Int64.toInt_sub, haI, hbI, Int.bmod_eq_of_le] <;> omega
  have hx1 : x1.toInt = (arg2.toNat : Int) - arg1.toNat - arg3.toNat := by
    dsimp only [x1]; rw [Int64.toInt_sub, hx1_1, hyI, Int.bmod_eq_of_le] <;> omega
  let x3 : U64 := i64ToU64 x1 &&& (17592186044415 : U64)
  let b : U8 := (0 : U8) - i8ToU8 (i64ToI8 (x1 >>> (44 : I64)))
  have hb_val : b.toNat = (if x1.toInt < 0 then 1 else 0) := i8_neg_toU8_44 x1 (by omega) (by omega)
  have hx3_val : x3.toNat = (x1.toInt % (2 ^ 64 : Int)).toNat % 2 ^ 44 := by
    dsimp only [x3]; rw [u64_and_mask44, i64_toU64_toNat]
  refine ⟨x3, b, rfl, by omega, by rw [hb_val]; split <;> omega, ?_⟩
  by_cases hneg : x1.toInt < 0
  · simp only [hneg, ↓reduceIte] at hb_val
    have hmod : (x1.toInt % (2 ^ 64 : Int)).toNat = (x1.toInt + (2 ^ 64 : Int)).toNat := by omega
    rw [hmod] at hx3_val; omega
  · simp only [hneg, ↓reduceIte] at hb_val
    have hmod : (x1.toInt % (2 ^ 64 : Int)).toNat = x1.toInt.toNat := by omega
    rw [hmod] at hx3_val; omega

theorem subborrowx_u43_spec (arg1 : U8) (arg2 arg3 : U64)
    (hc : arg1.toNat ≤ 1) (h2 : arg2.toNat ≤ 2 ^ 43) (h3 : arg3.toNat < 2 ^ 43)
    (hdiff : (arg2.toNat : Int) - (arg1.toNat : Int) - (arg3.toNat : Int) < (2 ^ 43 : Int)) :
    ∃ r b, _subborrowx_u43 arg1 arg2 arg3 = .ok (r, b) ∧
      r.toNat < 2 ^ 43 ∧ b.toNat ≤ 1 ∧
      (r.toNat : Int) - (b.toNat : Int) * (2 ^ 43 : Int) =
        (arg2.toNat : Int) - (arg1.toNat : Int) - (arg3.toNat : Int) := by
  unfold _subborrowx_u43
  have hsh : i64Shr ((u64ToI64 arg2 - u8ToI64 arg1) - u64ToI64 arg3) (43 : I64) =
      .ok (((u64ToI64 arg2 - u8ToI64 arg1) - u64ToI64 arg3) >>> Int64.ofInt (43 : I64).toInt) :=
    i64Shr_lt (by decide) (by decide)
  simp only [hsh, bind_ok_eq]
  have h43 : Int64.ofInt (43 : I64).toInt = (43 : I64) := rfl
  rw [h43]
  let x1 : I64 := (u64ToI64 arg2 - u8ToI64 arg1) - u64ToI64 arg3
  have haI := u64ToI64_toInt arg2 (by omega)
  have hbI := u8ToI64_toInt arg1
  have hyI := u64ToI64_toInt arg3 (by omega)
  have hx1_1 : (u64ToI64 arg2 - u8ToI64 arg1).toInt = (arg2.toNat : Int) - arg1.toNat := by
    rw [Int64.toInt_sub, haI, hbI, Int.bmod_eq_of_le] <;> omega
  have hx1 : x1.toInt = (arg2.toNat : Int) - arg1.toNat - arg3.toNat := by
    dsimp only [x1]; rw [Int64.toInt_sub, hx1_1, hyI, Int.bmod_eq_of_le] <;> omega
  let x3 : U64 := i64ToU64 x1 &&& (8796093022207 : U64)
  let b : U8 := (0 : U8) - i8ToU8 (i64ToI8 (x1 >>> (43 : I64)))
  have hb_val : b.toNat = (if x1.toInt < 0 then 1 else 0) := i8_neg_toU8_43 x1 (by omega) (by omega)
  have hx3_val : x3.toNat = (x1.toInt % (2 ^ 64 : Int)).toNat % 2 ^ 43 := by
    dsimp only [x3]; rw [u64_and_mask43, i64_toU64_toNat]
  refine ⟨x3, b, rfl, by omega, by rw [hb_val]; split <;> omega, ?_⟩
  by_cases hneg : x1.toInt < 0
  · simp only [hneg, ↓reduceIte] at hb_val
    have hmod : (x1.toInt % (2 ^ 64 : Int)).toNat = (x1.toInt + (2 ^ 64 : Int)).toNat := by omega
    rw [hmod] at hx3_val; omega
  · simp only [hneg, ↓reduceIte] at hb_val
    have hmod : (x1.toInt % (2 ^ 64 : Int)).toNat = x1.toInt.toNat := by omega
    rw [hmod] at hx3_val; omega

theorem fiat_cmovznz_u64_spec (arg1 : U8) (arg2 arg3 : U64) (hb : arg1.toNat ≤ 1) :
    fiat_cmovznz_u64 arg1 arg2 arg3 = .ok (if arg1 = 0 then arg2 else arg3) := by
  unfold fiat_cmovznz_u64
  have hcases : arg1 = 0 ∨ arg1 = 1 := by
    have : arg1.toNat = 0 ∨ arg1.toNat = 1 := by omega
    rcases this with h0 | h1
    · left; exact UInt8.toNat_inj.mp h0
    · right; exact UInt8.toNat_inj.mp h1
  rcases hcases with rfl | rfl
  · simp only [↓reduceIte]
    change Result.ok (((0 : U64) * (18446744073709551615 : U64) &&& arg3) |||
      ((~~~((0 : U64) * (18446744073709551615 : U64))) &&& arg2)) = .ok arg2
    congr 1
    have h0 : (0 : U64) * (18446744073709551615 : U64) = (0 : U64) := by decide
    have h1 : ~~~(0 : U64) = (18446744073709551615 : U64) := by decide
    rw [h0, h1]
    apply UInt64.toNat_inj.mp
    have hm : (18446744073709551615 : U64).toNat = 2 ^ 64 - 1 := by decide
    rw [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_and, hm]
    simp only [UInt64.toNat_zero, Nat.zero_and, Nat.zero_or]
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt arg2.toNat_lt
  · have hne : (1 : U8) ≠ (0 : U8) := by decide
    simp only [hne, ↓reduceIte]
    change Result.ok (((1 : U64) * (18446744073709551615 : U64) &&& arg3) |||
      ((~~~((1 : U64) * (18446744073709551615 : U64))) &&& arg2)) = .ok arg3
    congr 1
    have h0 : (1 : U64) * (18446744073709551615 : U64) = (18446744073709551615 : U64) := by decide
    have h1 : ~~~(18446744073709551615 : U64) = (0 : U64) := by decide
    rw [h0, h1]
    apply UInt64.toNat_inj.mp
    have hm : (18446744073709551615 : U64).toNat = 2 ^ 64 - 1 := by decide
    rw [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_and, hm]
    simp only [UInt64.toNat_zero, Nat.zero_and, Nat.or_zero]
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt arg3.toNat_lt

/-! ## Basic field element operations: `fe_zero`, `fe_set`, `fe_relax`, `fe_cond_assign`, `fe_cond_swap` -/

theorem fe_zero_spec (h : SepHeap) (out1 : Ptr) (hout : fe3Alloc h out1) :
    ∃ h', fe_zero h out1 = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      fe3At h' out1 0 0 0 ∧ TightOut4344 0 0 0 ∧ eval4344 0 0 0 = 0 := by
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe3Limbs_spec hout 0 0 0
  refine ⟨h', ?_, halloc', hfr, hat', ⟨by decide, by decide, by decide⟩, rfl⟩
  unfold fe_zero
  simp only [result_bind_pure]
  simpa only [writeFe3Limbs] using hw

theorem fe_set_spec (h : SepHeap) (out1 arg1 : Ptr) (a0 a1 a2 : U64)
    (hout : fe3Alloc h out1) (ha : fe3At h arg1 a0 a1 a2) :
    ∃ h', fe_set h out1 arg1 = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      fe3At h' out1 a0 a1 a2 := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe3Limbs_spec hout a0 a1 a2
  refine ⟨h', ?_, halloc', hfr, hat'⟩
  unfold fe_set
  simp only [ha0, ha1, ha2, bind_ok_eq, result_bind_pure]
  simpa only [writeFe3Limbs] using hw

theorem fe_relax_spec (h : SepHeap) (out1 arg1 : Ptr) (a0 a1 a2 : U64)
    (hout : fe3Alloc h out1) (ha : fe3At h arg1 a0 a1 a2) (hb : TightBound4344 a0 a1 a2) :
    ∃ h', fe_relax h out1 arg1 = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      fe3At h' out1 a0 a1 a2 ∧ LooseBound4344 a0 a1 a2 := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, hb2⟩
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe3Limbs_spec hout a0 a1 a2
  refine ⟨h', ?_, halloc', hfr, hat', ⟨by omega, by omega, by omega⟩⟩
  unfold fe_relax
  simp only [ha0, ha1, ha2, bind_ok_eq, result_bind_pure]
  simpa only [writeFe3Limbs] using hw

theorem fe_cond_assign_spec (h : SepHeap) (out1 arg1 : Ptr)
    (o0 o1 o2 a0 a1 a2 : U64) (cond : OdinBool)
    (hout : fe3Alloc h out1)
    (ho : fe3At h out1 o0 o1 o2) (ha : fe3At h arg1 a0 a1 a2) :
    ∃ h', fe_cond_assign h out1 arg1 cond = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      fe3At h' out1 (if cond then a0 else o0) (if cond then a1 else o1) (if cond then a2 else o2) := by
  rcases ho with ⟨ho0, ho1, ho2⟩
  rcases ha with ⟨ha0, ha1, ha2⟩
  have hbu : (boolToU8 cond).toNat ≤ 1 := by cases cond <;> decide
  have hcm0 := fiat_cmovznz_u64_spec (boolToU8 cond) o0 a0 hbu
  have hcm1 := fiat_cmovznz_u64_spec (boolToU8 cond) o1 a1 hbu
  have hcm2 := fiat_cmovznz_u64_spec (boolToU8 cond) o2 a2 hbu
  have hite : ∀ x y : U64, (if boolToU8 cond = 0 then x else y) = (if cond then y else x) := by
    intro x y; cases cond <;> rfl
  rw [hite] at hcm0 hcm1 hcm2
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe3Limbs_spec hout
    (if cond then a0 else o0) (if cond then a1 else o1) (if cond then a2 else o2)
  refine ⟨h', ?_, halloc', hfr, hat'⟩
  unfold fe_cond_assign
  simp only [ho0, ho1, ho2, ha0, ha1, ha2, hcm0, hcm1, hcm2, bind_ok_eq, result_bind_pure]
  simpa only [writeFe3Limbs] using hw

private theorem u64_xor_swap_false (a c : U64) :
    a ^^^ (c &&& (0 : U64)) = a := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_zero, Nat.and_zero, Nat.xor_zero]

private theorem u64_xor_swap_true (a b : U64) :
    a ^^^ ((a ^^^ b) &&& (18446744073709551615 : U64)) = b := by
  rw [u64_and_allones]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_xor, UInt64.toNat_xor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem u64_xor_swap_true_r (a b : U64) :
    b ^^^ ((a ^^^ b) &&& (18446744073709551615 : U64)) = a := by
  rw [u64_and_allones]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_xor, UInt64.toNat_xor, Nat.xor_comm a.toNat b.toNat,
    ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem fe_cond_swap_spec (h : SepHeap) (out1 out2 : Ptr)
    (a0 a1 a2 b0 b1 b2 : U64) (cond : OdinBool)
    (hsep : out1.alloc ≠ out2.alloc)
    (ho1 : fe3Alloc h out1) (ho2 : fe3Alloc h out2)
    (ha : fe3At h out1 a0 a1 a2) (hb : fe3At h out2 b0 b1 b2) :
    ∃ h', fe_cond_swap h out1 out2 cond = .ok h' ∧
      fe3Alloc h' out1 ∧ fe3Alloc h' out2 ∧
      (∀ k, k ≠ out1.alloc → k ≠ out2.alloc → h' k = h k) ∧
      fe3At h' out1 (if cond then b0 else a0) (if cond then b1 else a1) (if cond then b2 else a2) ∧
      fe3At h' out2 (if cond then a0 else b0) (if cond then a1 else b1) (if cond then a2 else b2) := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, hb2⟩
  rcases ho1 with ⟨hp1, blk10, hl10, hsz10⟩
  rcases ho2 with ⟨hp2, blk20, hl20, hsz20⟩
  let r10 := if cond then b0 else a0
  let r20 := if cond then a0 else b0
  let r11 := if cond then b1 else a1
  let r21 := if cond then a1 else b1
  let r12 := if cond then b2 else a2
  let r22 := if cond then a2 else b2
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
  have hmask_eq : ∀ x y : U64,
      x ^^^ ((x ^^^ y) &&& (boolToU64 cond * (18446744073709551615 : U64))) = (if cond then y else x) ∧
      y ^^^ ((x ^^^ y) &&& (boolToU64 cond * (18446744073709551615 : U64))) = (if cond then x else y) := by
    intro x y
    cases cond
    · have hm : boolToU64 false * (18446744073709551615 : U64) = (0 : U64) := by decide
      rw [hm]; exact ⟨u64_xor_swap_false x (x ^^^ y), u64_xor_swap_false y (x ^^^ y)⟩
    · have hm : boolToU64 true * (18446744073709551615 : U64) = (18446744073709551615 : U64) := by decide
      rw [hm]; exact ⟨u64_xor_swap_true x y, u64_xor_swap_true_r x y⟩
  have h0_eq : (0 : I64) = Int64.ofInt ((0 : Nat) : Int) := rfl
  have h1_eq : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := rfl
  have h2_eq : (2 : I64) = Int64.ofInt ((2 : Nat) : Int) := rfl
  refine ⟨h6, ?_, ⟨hp1, blk13, by rw [hfr6 out1.alloc hsep]; exact hl13, by omega⟩,
    ⟨hp2, blk23, hl23, by omega⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold fe_cond_swap
    simp only [ha0, ha1, ha2, hb0, hb1, hb2, bind_ok_eq,
      (hmask_eq a0 b0).1, (hmask_eq a0 b0).2,
      (hmask_eq a1 b1).1, (hmask_eq a1 b1).2,
      (hmask_eq a2 b2).1, (hmask_eq a2 b2).2]
    rw [h0_eq, hw10, bind_ok_eq, hw20, bind_ok_eq, h1_eq, hw11, bind_ok_eq, hw21, bind_ok_eq, h2_eq, hw12, bind_ok_eq, hw22]
    rfl
  · intro k hk1 hk2
    rw [hfr6 k hk2, hfr5 k hk1, hfr4 k hk2, hfr3 k hk1, hfr2 k hk2, hfr1 k hk1]
  · rw [h0_eq, readArrU64LE_of_frame (hfr6 out1.alloc hsep), ho5 0 (by decide) (by decide),
      readArrU64LE_of_frame (hfr4 out1.alloc hsep), ho3 0 (by decide) (by decide),
      readArrU64LE_of_frame (hfr2 out1.alloc hsep), hr1_0]
  · rw [h1_eq, readArrU64LE_of_frame (hfr6 out1.alloc hsep), ho5 1 (by decide) (by decide),
      readArrU64LE_of_frame (hfr4 out1.alloc hsep), hr3_1]
  · rw [h2_eq, readArrU64LE_of_frame (hfr6 out1.alloc hsep), hr5_2]
  · rw [h0_eq, ho6 0 (by decide) (by decide), readArrU64LE_of_frame (hfr5 out2.alloc hsep.symm),
      ho4 0 (by decide) (by decide), readArrU64LE_of_frame (hfr3 out2.alloc hsep.symm), hr2_0]
  · rw [h1_eq, ho6 1 (by decide) (by decide), readArrU64LE_of_frame (hfr5 out2.alloc hsep.symm), hr4_1]
  · rw [h2_eq]; exact hr6_2

/-! ## Linear field operations: `fe_add`, `fe_sub`, `fe_opp` -/

theorem fe_add_spec (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (a0 a1 a2 b0 b1 b2 : U64)
    (hout : fe3Alloc h out1)
    (ha : fe3At h arg1 a0 a1 a2) (hb : fe3At h arg2 b0 b1 b2)
    (hba : TightBound4344 a0 a1 a2) (hbb : TightBound4344 b0 b1 b2) :
    ∃ h', fe_add h out1 arg1 arg2 = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2, fe3At h' out1 r0 r1 r2 ∧
        LooseBound4344 r0 r1 r2 ∧
        eval4344 r0 r1 r2 = eval4344 a0 a1 a2 + eval4344 b0 b1 b2 := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, hb2⟩
  rcases hba with ⟨hba0, hba1, hba2⟩
  rcases hbb with ⟨hbb0, hbb1, hbb2⟩
  let r0 := a0 + b0
  let r1 := a1 + b1
  let r2 := a2 + b2
  have hr0 : r0.toNat = a0.toNat + b0.toNat := u64_add_eq_nat (by omega)
  have hr1 : r1.toNat = a1.toNat + b1.toNat := u64_add_eq_nat (by omega)
  have hr2 : r2.toNat = a2.toNat + b2.toNat := u64_add_eq_nat (by omega)
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe3Limbs_spec hout r0 r1 r2
  refine ⟨h', ?_, halloc', hfr, r0, r1, r2, hat', ⟨by omega, by omega, by omega⟩, ?_⟩
  · unfold fe_add
    simp only [ha0, ha1, ha2, hb0, hb1, hb2, bind_ok_eq, result_bind_pure]
    simpa only [writeFe3Limbs] using hw
  · unfold eval4344; omega

theorem fe_sub_spec (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (a0 a1 a2 b0 b1 b2 : U64)
    (hout : fe3Alloc h out1)
    (ha : fe3At h arg1 a0 a1 a2) (hb : fe3At h arg2 b0 b1 b2)
    (hba : TightBound4344 a0 a1 a2) (hbb : TightBound4344 b0 b1 b2) :
    ∃ h', fe_sub h out1 arg1 arg2 = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2, fe3At h' out1 r0 r1 r2 ∧
        LooseBound4344 r0 r1 r2 ∧
        (eval4344 r0 r1 r2 + eval4344 b0 b1 b2) % p1305 = eval4344 a0 a1 a2 % p1305 := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, hb2⟩
  rcases hba with ⟨hba0, hba1, hba2⟩
  rcases hbb with ⟨hbb0, hbb1, hbb2⟩
  let c0 : U64 := (35184372088822 : U64)
  let c1 : U64 := (17592186044414 : U64)
  have hc0 : c0.toNat = 35184372088822 := by decide
  have hc1 : c1.toNat = 17592186044414 := by decide
  let r0 := c0 + a0 - b0
  let r1 := c1 + a1 - b1
  let r2 := c1 + a2 - b2
  have hs0 : (c0 + a0).toNat = c0.toNat + a0.toNat := u64_add_eq_nat (by omega)
  have hs1 : (c1 + a1).toNat = c1.toNat + a1.toNat := u64_add_eq_nat (by omega)
  have hs2 : (c1 + a2).toNat = c1.toNat + a2.toNat := u64_add_eq_nat (by omega)
  have hr0 : r0.toNat = 35184372088822 + a0.toNat - b0.toNat := by
    rw [u64_sub_toNat _ _ (by omega), hs0, hc0]
  have hr1 : r1.toNat = 17592186044414 + a1.toNat - b1.toNat := by
    rw [u64_sub_toNat _ _ (by omega), hs1, hc1]
  have hr2 : r2.toNat = 17592186044414 + a2.toNat - b2.toNat := by
    rw [u64_sub_toNat _ _ (by omega), hs2, hc1]
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe3Limbs_spec hout r0 r1 r2
  refine ⟨h', ?_, halloc', hfr, r0, r1, r2, hat', ⟨by omega, by omega, by omega⟩, ?_⟩
  · unfold fe_sub
    simp only [ha0, ha1, ha2, hb0, hb1, hb2, bind_ok_eq, result_bind_pure]
    simpa only [writeFe3Limbs] using hw
  · have hsum : eval4344 r0 r1 r2 + eval4344 b0 b1 b2 = eval4344 a0 a1 a2 + 2 * p1305 := by
      unfold eval4344 p1305
      omega
    rw [hsum, Nat.add_mul_mod_self_right]

theorem fe_opp_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 : U64)
    (hout : fe3Alloc h out1)
    (ha : fe3At h arg1 a0 a1 a2) (hba : TightBound4344 a0 a1 a2) :
    ∃ h', fe_opp h out1 arg1 = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2, fe3At h' out1 r0 r1 r2 ∧
        LooseBound4344 r0 r1 r2 ∧
        (eval4344 r0 r1 r2 + eval4344 a0 a1 a2) % p1305 = 0 := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hba with ⟨hba0, hba1, hba2⟩
  let c0 : U64 := (35184372088822 : U64)
  let c1 : U64 := (17592186044414 : U64)
  have hc0 : c0.toNat = 35184372088822 := by decide
  have hc1 : c1.toNat = 17592186044414 := by decide
  let r0 := c0 - a0
  let r1 := c1 - a1
  let r2 := c1 - a2
  have hr0 : r0.toNat = 35184372088822 - a0.toNat := by
    rw [u64_sub_toNat _ _ (by omega), hc0]
  have hr1 : r1.toNat = 17592186044414 - a1.toNat := by
    rw [u64_sub_toNat _ _ (by omega), hc1]
  have hr2 : r2.toNat = 17592186044414 - a2.toNat := by
    rw [u64_sub_toNat _ _ (by omega), hc1]
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe3Limbs_spec hout r0 r1 r2
  refine ⟨h', ?_, halloc', hfr, r0, r1, r2, hat', ⟨by omega, by omega, by omega⟩, ?_⟩
  · unfold fe_opp
    simp only [ha0, ha1, ha2, bind_ok_eq, result_bind_pure]
    simpa only [writeFe3Limbs] using hw
  · have hsum : eval4344 r0 r1 r2 + eval4344 a0 a1 a2 = 2 * p1305 := by
      unfold eval4344 p1305
      omega
    rw [hsum, Nat.mul_mod_left]

/-! ## Carry propagation mod `p1305 = 2^130 - 5` -/

private theorem two_pow_130_mod_p1305 : (2 ^ 130) % p1305 = 5 := by
  unfold p1305; decide

private theorem mul_two_pow_130_mod (q : Nat) :
    (q * 2 ^ 130) % p1305 = (q * 5) % p1305 := by
  have h5 : 5 % p1305 = 5 := Nat.mod_eq_of_lt (by unfold p1305; decide)
  rw [Nat.mul_mod q (2 ^ 130), two_pow_130_mod_p1305, Nat.mul_mod q 5, h5]

private theorem carry3_mod_p1305 (c0 c1 c2 : Nat) :
    let q0 := c0 / 2 ^ 44
    let r0 := c0 % 2 ^ 44
    let s1 := q0 + c1
    let q1 := s1 / 2 ^ 43
    let r1 := s1 % 2 ^ 43
    let s2 := q1 + c2
    let q2 := s2 / 2 ^ 43
    let r2 := s2 % 2 ^ 43
    let u0 := r0 + q2 * 5
    let o0 := u0 % 2 ^ 44
    let u1 := u0 / 2 ^ 44 + r1
    let o1 := u1 % 2 ^ 43
    let o2 := u1 / 2 ^ 43 + r2
    (o0 + o1 * 2 ^ 44 + o2 * 2 ^ 87) % p1305 = (c0 + c1 * 2 ^ 44 + c2 * 2 ^ 87) % p1305 := by
  dsimp only
  let q0 := c0 / 2 ^ 44
  let r0 := c0 % 2 ^ 44
  let s1 := q0 + c1
  let q1 := s1 / 2 ^ 43
  let r1 := s1 % 2 ^ 43
  let s2 := q1 + c2
  let q2 := s2 / 2 ^ 43
  let r2 := s2 % 2 ^ 43
  let u0 := r0 + q2 * 5
  let o0 := u0 % 2 ^ 44
  let u1 := u0 / 2 ^ 44 + r1
  let o1 := u1 % 2 ^ 43
  let o2 := u1 / 2 ^ 43 + r2
  have h1 : o0 + o1 * 2 ^ 44 + o2 * 2 ^ 87 = r0 + q2 * 5 + r1 * 2 ^ 44 + r2 * 2 ^ 87 := by
    have ha : o0 + (u0 / 2 ^ 44) * 2 ^ 44 = u0 := by omega
    have hb : o1 + (u1 / 2 ^ 43) * 2 ^ 43 = u1 := by omega
    have hpow : 2 ^ 43 * 2 ^ 44 = 2 ^ 87 := (Nat.pow_add 2 43 44).symm
    calc
      o0 + o1 * 2 ^ 44 + (u1 / 2 ^ 43 + r2) * 2 ^ 87
        = o0 + (o1 + (u1 / 2 ^ 43) * 2 ^ 43) * 2 ^ 44 + r2 * 2 ^ 87 := by
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, hpow]; omega
      _ = o0 + u1 * 2 ^ 44 + r2 * 2 ^ 87 := by rw [hb]
      _ = (o0 + (u0 / 2 ^ 44) * 2 ^ 44) + r1 * 2 ^ 44 + r2 * 2 ^ 87 := by
          dsimp only [u1]; rw [Nat.add_mul]; omega
      _ = u0 + r1 * 2 ^ 44 + r2 * 2 ^ 87 := by rw [ha]
      _ = r0 + q2 * 5 + r1 * 2 ^ 44 + r2 * 2 ^ 87 := rfl
  have h2 : c0 + c1 * 2 ^ 44 + c2 * 2 ^ 87 = r0 + r1 * 2 ^ 44 + r2 * 2 ^ 87 + q2 * 2 ^ 130 := by
    have hc0 : r0 + q0 * 2 ^ 44 = c0 := by omega
    have hs1 : r1 + q1 * 2 ^ 43 = q0 + c1 := by omega
    have hs2 : r2 + q2 * 2 ^ 43 = q1 + c2 := by omega
    have hp1 : 2 ^ 43 * 2 ^ 44 = 2 ^ 87 := (Nat.pow_add 2 43 44).symm
    have hp2 : 2 ^ 43 * 2 ^ 87 = 2 ^ 130 := (Nat.pow_add 2 43 87).symm
    calc
      c0 + c1 * 2 ^ 44 + c2 * 2 ^ 87
        = r0 + (q0 + c1) * 2 ^ 44 + c2 * 2 ^ 87 := by
          rw [← hc0, Nat.add_mul]; omega
      _ = r0 + (r1 + q1 * 2 ^ 43) * 2 ^ 44 + c2 * 2 ^ 87 := by rw [hs1]
      _ = r0 + r1 * 2 ^ 44 + (q1 + c2) * 2 ^ 87 := by
          rw [Nat.add_mul, Nat.mul_assoc, hp1, Nat.add_mul]; omega
      _ = r0 + r1 * 2 ^ 44 + (r2 + q2 * 2 ^ 43) * 2 ^ 87 := by rw [hs2]
      _ = r0 + r1 * 2 ^ 44 + r2 * 2 ^ 87 + q2 * 2 ^ 130 := by
          rw [Nat.add_mul, Nat.mul_assoc, hp2]; omega
  change (o0 + o1 * 2 ^ 44 + o2 * 2 ^ 87) % p1305 = (c0 + c1 * 2 ^ 44 + c2 * 2 ^ 87) % p1305
  rw [h1, h2]
  have hre : r0 + q2 * 5 + r1 * 2 ^ 44 + r2 * 2 ^ 87 = (r0 + r1 * 2 ^ 44 + r2 * 2 ^ 87) + q2 * 5 := by omega
  rw [hre, Nat.add_mod, Nat.add_mod (r0 + r1 * 2 ^ 44 + r2 * 2 ^ 87) (q2 * 2 ^ 130), mul_two_pow_130_mod]

theorem fe_carry_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 : U64)
    (hout : fe3Alloc h out1)
    (ha : fe3At h arg1 a0 a1 a2) (hba : LooseBound4344 a0 a1 a2) :
    ∃ h', fe_carry h out1 arg1 = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2, fe3At h' out1 r0 r1 r2 ∧
        TightOut4344 r0 r1 r2 ∧
        eval4344 r0 r1 r2 % p1305 = eval4344 a0 a1 a2 % p1305 := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hba with ⟨hba0, hba1, hba2⟩
  let x1 := a0
  let x2 := (x1 >>> (44 : U64)) + a1
  let x3 := (x2 >>> (43 : U64)) + a2
  let x4 := (x1 &&& (17592186044415 : U64)) + ((x3 >>> (43 : U64)) * (5 : U64))
  let x5 := u8ToU64 (u64ToU8 (x4 >>> (44 : U64))) + (x2 &&& (8796093022207 : U64))
  let x6 := x4 &&& (17592186044415 : U64)
  let x7 := x5 &&& (8796093022207 : U64)
  let x8 := u8ToU64 (u64ToU8 (x5 >>> (43 : U64))) + (x3 &&& (8796093022207 : U64))
  have hx2 : x2.toNat = a0.toNat / 2 ^ 44 + a1.toNat := by
    dsimp only [x2, x1]; rw [u64_add_eq_nat (by rw [u64_shr44]; omega), u64_shr44]
  have hx3 : x3.toNat = x2.toNat / 2 ^ 43 + a2.toNat := by
    dsimp only [x3]; rw [u64_add_eq_nat (by rw [u64_shr43]; omega), u64_shr43]
  have hx3_shr : (x3 >>> (43 : U64)).toNat = x3.toNat / 2 ^ 43 := u64_shr43 x3
  have hm5 : ((x3 >>> (43 : U64)) * (5 : U64)).toNat = (x3.toNat / 2 ^ 43) * 5 := by
    rw [u64_mul_toNat, hx3_shr, show (5 : U64).toNat = 5 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hx4 : x4.toNat = a0.toNat % 2 ^ 44 + (x3.toNat / 2 ^ 43) * 5 := by
    dsimp only [x4, x1]
    rw [u64_add_eq_nat (by rw [u64_and_mask44, hm5]; omega), u64_and_mask44, hm5]
  have hc4 : (u8ToU64 (u64ToU8 (x4 >>> (44 : U64)))).toNat = x4.toNat / 2 ^ 44 := by
    rw [u8ToU64_toNat, u64ToU8_toNat, u64_shr44]
    exact Nat.mod_eq_of_lt (by omega)
  have hx5 : x5.toNat = x4.toNat / 2 ^ 44 + x2.toNat % 2 ^ 43 := by
    dsimp only [x5]
    rw [u64_add_eq_nat (by rw [hc4, u64_and_mask43]; omega), hc4, u64_and_mask43]
  have hc5 : (u8ToU64 (u64ToU8 (x5 >>> (43 : U64)))).toNat = x5.toNat / 2 ^ 43 := by
    rw [u8ToU64_toNat, u64ToU8_toNat, u64_shr43]
    exact Nat.mod_eq_of_lt (by omega)
  have hx6 : x6.toNat = x4.toNat % 2 ^ 44 := u64_and_mask44 x4
  have hx7 : x7.toNat = x5.toNat % 2 ^ 43 := u64_and_mask43 x5
  have hx8 : x8.toNat = x5.toNat / 2 ^ 43 + x3.toNat % 2 ^ 43 := by
    dsimp only [x8]
    rw [u64_add_eq_nat (by rw [hc5, u64_and_mask43]; omega), hc5, u64_and_mask43]
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe3Limbs_spec hout x6 x7 x8
  refine ⟨h', ?_, halloc', hfr, x6, x7, x8, hat', ⟨by omega, by omega, by omega⟩, ?_⟩
  · unfold fe_carry
    simp only [ha0, ha1, ha2, u64Shr_44, u64Shr_43, bind_ok_eq, result_bind_pure]
    simpa only [writeFe3Limbs] using hw
  · unfold eval4344
    rw [hx6, hx7, hx8, hx5, hx4, hx3, hx2]
    exact carry3_mod_p1305 a0.toNat a1.toNat a2.toNat

/-! ## 128-bit widening multiplication & carry helpers for `fe_carry_mul` and `fe_carry_square` -/

private def val128 (hi lo : U64) : Nat := hi.toNat * 2 ^ 64 + lo.toNat

private theorem u64MulHiLo_val128 (a b : U64) :
    val128 (u64MulHiLo a b).1 (u64MulHiLo a b).2 = a.toNat * b.toNat := by
  unfold u64MulHiLo val128
  dsimp only
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have h1 : (UInt64.ofNat ((a.toNat * b.toNat) / 2 ^ 64)).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
    rw [UInt64.toNat_ofNat']
    have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (UInt64.ofNat ((a.toNat * b.toNat) % 2 ^ 64)).toNat = (a.toNat * b.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  rw [h1, h2]
  have hdiv := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
  rw [Nat.mul_comm (2 ^ 64)] at hdiv
  exact hdiv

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

private theorem add128_eq' (hi1 lo1 hi2 lo2 : U64) (a b : Nat)
    (h1 : val128 hi1 lo1 = a) (h2 : val128 hi2 lo2 = b)
    (hlt : a + b < 2 ^ 128) :
    val128 (u64AddCarry hi1 hi2 (u8ToU64 (u64ToU8 (u64AddCarry lo1 lo2 (0 : U64)).2))).1
      (u64AddCarry lo1 lo2 (0 : U64)).1 = a + b := by
  have h := add128_eq hi1 lo1 hi2 lo2 (by rw [h1, h2]; exact hlt)
  dsimp only at h
  rw [h, h1, h2]

private theorem addCarry128_eq (c hi lo : U64)
    (hlt : c.toNat + val128 hi lo < 2 ^ 128) :
    val128 (u8ToU64 (u64ToU8 (u64AddCarry c lo (0 : U64)).2) + hi)
      (u64AddCarry c lo (0 : U64)).1 = c.toNat + val128 hi lo := by
  have h1 := u64AddCarry_eq c lo (0 : U64) (by decide)
  have h0 : (0 : U64).toNat = 0 := rfl
  have hc1_le : (u64AddCarry c lo (0 : U64)).2.toNat ≤ 1 := h1.2
  have hc1_u8 : (u8ToU64 (u64ToU8 (u64AddCarry c lo (0 : U64)).2)).toNat =
      (u64AddCarry c lo (0 : U64)).2.toNat := by
    rw [u8ToU64_toNat, u64ToU8_toNat]
    exact Nat.mod_eq_of_lt (by omega)
  unfold val128 at hlt ⊢
  have htop_lt : (u8ToU64 (u64ToU8 (u64AddCarry c lo (0 : U64)).2)).toNat + hi.toNat < 2 ^ 64 := by omega
  rw [u64_add_eq_nat htop_lt]
  omega

private theorem split128_44_eq (hi lo : U64) (hhi : hi.toNat < 2 ^ 44) :
    ((lo >>> (44 : U64)) ||| ((hi <<< (20 : U64)) &&& (18446744073709551615 : U64))).toNat =
      val128 hi lo / 2 ^ 44 ∧
    (lo &&& (17592186044415 : U64)).toNat = val128 hi lo % 2 ^ 44 := by
  rw [u64_and_allones]
  have hlo_shr : (lo >>> (44 : U64)).toNat = lo.toNat / 2 ^ 44 := u64_shr44 lo
  have hhi_shl : (hi <<< (20 : U64)).toNat = hi.toNat * 2 ^ 20 := by
    change (hi <<< UInt64.ofNat 20).toNat = _
    rw [u64_shl_nat hi 20 (by decide)]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt20 : (lo >>> (44 : U64)).toNat < 2 ^ 20 := by
    rw [hlo_shr]; have := lo.toNat_lt; omega
  have hor : ((lo >>> (44 : U64)) ||| (hi <<< (20 : U64))).toNat =
      lo.toNat / 2 ^ 44 + hi.toNat * 2 ^ 20 := by
    rw [UInt64.toNat_or, hhi_shl, nat_lor_disjoint_pow _ _ 20 hlt20, hlo_shr]
  unfold val128
  constructor
  · rw [hor]
    have hpow : (2 ^ 64 : Nat) = 2 ^ 20 * 2 ^ 44 := by decide
    rw [hpow, ← Nat.mul_assoc, Nat.add_comm (hi.toNat * 2 ^ 20 * 2 ^ 44) lo.toNat,
      Nat.add_mul_div_right _ _ (by decide)]
  · rw [u64_and_mask44]
    have hpow : (2 ^ 64 : Nat) = 2 ^ 20 * 2 ^ 44 := by decide
    rw [hpow, ← Nat.mul_assoc, Nat.mul_add_mod_self_right]

private theorem split128_43_eq (hi lo : U64) (hhi : hi.toNat < 2 ^ 43) :
    ((lo >>> (43 : U64)) ||| ((hi <<< (21 : U64)) &&& (18446744073709551615 : U64))).toNat =
      val128 hi lo / 2 ^ 43 ∧
    (lo &&& (8796093022207 : U64)).toNat = val128 hi lo % 2 ^ 43 := by
  rw [u64_and_allones]
  have hlo_shr : (lo >>> (43 : U64)).toNat = lo.toNat / 2 ^ 43 := u64_shr43 lo
  have hhi_shl : (hi <<< (21 : U64)).toNat = hi.toNat * 2 ^ 21 := by
    change (hi <<< UInt64.ofNat 21).toNat = _
    rw [u64_shl_nat hi 21 (by decide)]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt21 : (lo >>> (43 : U64)).toNat < 2 ^ 21 := by
    rw [hlo_shr]; have := lo.toNat_lt; omega
  have hor : ((lo >>> (43 : U64)) ||| (hi <<< (21 : U64))).toNat =
      lo.toNat / 2 ^ 43 + hi.toNat * 2 ^ 21 := by
    rw [UInt64.toNat_or, hhi_shl, nat_lor_disjoint_pow _ _ 21 hlt21, hlo_shr]
  unfold val128
  constructor
  · rw [hor]
    have hpow : (2 ^ 64 : Nat) = 2 ^ 21 * 2 ^ 43 := by decide
    rw [hpow, ← Nat.mul_assoc, Nat.add_comm (hi.toNat * 2 ^ 21 * 2 ^ 43) lo.toNat,
      Nat.add_mul_div_right _ _ (by decide)]
  · rw [u64_and_mask43]
    have hpow : (2 ^ 64 : Nat) = 2 ^ 21 * 2 ^ 43 := by decide
    rw [hpow, ← Nat.mul_assoc, Nat.mul_add_mod_self_right]

private def carry3U128 (q0 r0 c1_lo c1_hi c2_lo c2_hi : U64) : U64 × U64 × U64 :=
  let s1 := u64AddCarry q0 c1_lo (0 : U64)
  let h1 := u8ToU64 (u64ToU8 s1.2) + c1_hi
  let q1 := (s1.1 >>> (43 : U64)) ||| ((h1 <<< (21 : U64)) &&& (18446744073709551615 : U64))
  let r1 := s1.1 &&& (8796093022207 : U64)
  let s2 := u64AddCarry q1 c2_lo (0 : U64)
  let h2 := u8ToU64 (u64ToU8 s2.2) + c2_hi
  let q2 := (s2.1 >>> (43 : U64)) ||| ((h2 <<< (21 : U64)) &&& (18446744073709551615 : U64))
  let r2 := s2.1 &&& (8796093022207 : U64)
  let t := q2 * (5 : U64)
  let u0 := r0 + t
  let q0' := u0 >>> (44 : U64)
  let o0 := u0 &&& (17592186044415 : U64)
  let u1 := q0' + r1
  let c1' := u64ToU8 (u1 >>> (43 : U64))
  let o1 := u1 &&& (8796093022207 : U64)
  let o2 := u8ToU64 c1' + r2
  (o0, o1, o2)

private theorem carry3U128_b1 (c0 c1 : Nat) (hb0 : c0 < 2 ^ 97) (hb1 : c1 < 2 ^ 96) :
    c0 / 2 ^ 44 + c1 < 2 ^ 128 := by omega

private theorem carry3U128_hi_lt (hi lo c : Nat) (hv : hi * 2 ^ 64 + lo = c) (hc : c < 2 ^ 107) :
    hi < 2 ^ 43 := by omega

private theorem carry3U128_b2 (c0 c1 c2 : Nat) (hb0 : c0 < 2 ^ 97) (hb1 : c1 < 2 ^ 96) (hb2 : c2 < 2 ^ 95) :
    (c0 / 2 ^ 44 + c1) / 2 ^ 43 + c2 < 2 ^ 128 := by omega

private theorem carry3U128_sum1_lt (c0 c1 : Nat) (hb0 : c0 < 2 ^ 97) (hb1 : c1 < 2 ^ 96) :
    c0 / 2 ^ 44 + c1 < 2 ^ 107 := by omega

private theorem carry3U128_sum2_lt (c0 c1 c2 : Nat) (hb0 : c0 < 2 ^ 97) (hb1 : c1 < 2 ^ 96) (hb2 : c2 < 2 ^ 95) :
    (c0 / 2 ^ 44 + c1) / 2 ^ 43 + c2 < 2 ^ 107 := by omega

private theorem carry3U128_q2_lt (c0 c1 c2 : Nat) (hb0 : c0 < 2 ^ 97) (hb1 : c1 < 2 ^ 96) (hb2 : c2 < 2 ^ 95) :
    ((c0 / 2 ^ 44 + c1) / 2 ^ 43 + c2) / 2 ^ 43 < 2 ^ 53 := by omega

private theorem carry3U128_tail_bounds (r0 r1 r2 q2 : Nat)
    (hr0 : r0 < 2 ^ 44) (hr1 : r1 < 2 ^ 43) (hr2 : r2 < 2 ^ 43) (hq2 : q2 < 2 ^ 53) :
    q2 * 5 < 2 ^ 64 ∧
    r0 + q2 * 5 < 2 ^ 64 ∧
    (r0 + q2 * 5) / 2 ^ 44 + r1 < 2 ^ 64 ∧
    ((r0 + q2 * 5) / 2 ^ 44 + r1) / 2 ^ 43 < 256 ∧
    ((r0 + q2 * 5) / 2 ^ 44 + r1) / 2 ^ 43 + r2 < 2 ^ 64 ∧
    (r0 + q2 * 5) % 2 ^ 44 < 2 ^ 44 ∧
    ((r0 + q2 * 5) / 2 ^ 44 + r1) % 2 ^ 43 < 2 ^ 43 ∧
    ((r0 + q2 * 5) / 2 ^ 44 + r1) / 2 ^ 43 + r2 ≤ 2 ^ 43 := by omega

private theorem carry3U128_spec (q0 r0 c1_lo c1_hi c2_lo c2_hi : U64)
    (c0 c1 c2 : Nat)
    (hq0 : q0.toNat = c0 / 2 ^ 44) (hr0 : r0.toNat = c0 % 2 ^ 44)
    (hc1 : val128 c1_hi c1_lo = c1) (hc2 : val128 c2_hi c2_lo = c2)
    (hb0 : c0 < 2 ^ 97) (hb1 : c1 < 2 ^ 96) (hb2 : c2 < 2 ^ 95) :
    let res := carry3U128 q0 r0 c1_lo c1_hi c2_lo c2_hi
    TightOut4344 res.1 res.2.1 res.2.2 ∧
    eval4344 res.1 res.2.1 res.2.2 % p1305 = (c0 + c1 * 2 ^ 44 + c2 * 2 ^ 87) % p1305 := by
  dsimp only [carry3U128]
  obtain ⟨s1, hs1_def⟩ : ∃ v, v = u64AddCarry q0 c1_lo (0 : U64) := ⟨_, rfl⟩
  obtain ⟨h1, hh1_def⟩ : ∃ v, v = u8ToU64 (u64ToU8 s1.2) + c1_hi := ⟨_, rfl⟩
  have hv1 : val128 h1 s1.1 = c0 / 2 ^ 44 + c1 := by
    rw [hh1_def, hs1_def]
    have hlt1 : q0.toNat + val128 c1_hi c1_lo < 2 ^ 128 := by
      rw [hq0, hc1]; exact carry3U128_b1 c0 c1 hb0 hb1
    have h := addCarry128_eq q0 c1_hi c1_lo hlt1
    rw [hc1, hq0] at h; exact h
  have hh1_lt : h1.toNat < 2 ^ 43 :=
    carry3U128_hi_lt h1.toNat s1.1.toNat _ hv1 (carry3U128_sum1_lt c0 c1 hb0 hb1)
  have hs1 := split128_43_eq h1 s1.1 hh1_lt
  obtain ⟨q1, hq1_def⟩ : ∃ v, v = (s1.1 >>> (43 : U64)) ||| ((h1 <<< (21 : U64)) &&& (18446744073709551615 : U64)) := ⟨_, rfl⟩
  obtain ⟨r1, hr1_def⟩ : ∃ v, v = s1.1 &&& (8796093022207 : U64) := ⟨_, rfl⟩
  have hq1 : q1.toNat = (c0 / 2 ^ 44 + c1) / 2 ^ 43 := by rw [hq1_def, ← hv1]; exact hs1.1
  have hr1 : r1.toNat = (c0 / 2 ^ 44 + c1) % 2 ^ 43 := by rw [hr1_def, ← hv1]; exact hs1.2
  obtain ⟨s2, hs2_def⟩ : ∃ v, v = u64AddCarry q1 c2_lo (0 : U64) := ⟨_, rfl⟩
  obtain ⟨h2, hh2_def⟩ : ∃ v, v = u8ToU64 (u64ToU8 s2.2) + c2_hi := ⟨_, rfl⟩
  have hv2 : val128 h2 s2.1 = (c0 / 2 ^ 44 + c1) / 2 ^ 43 + c2 := by
    rw [hh2_def, hs2_def]
    have hlt2 : q1.toNat + val128 c2_hi c2_lo < 2 ^ 128 := by
      rw [hq1, hc2]; exact carry3U128_b2 c0 c1 c2 hb0 hb1 hb2
    have h := addCarry128_eq q1 c2_hi c2_lo hlt2
    rw [hc2, hq1] at h; exact h
  have hh2_lt : h2.toNat < 2 ^ 43 :=
    carry3U128_hi_lt h2.toNat s2.1.toNat _ hv2 (carry3U128_sum2_lt c0 c1 c2 hb0 hb1 hb2)
  have hs2 := split128_43_eq h2 s2.1 hh2_lt
  obtain ⟨q2, hq2_def⟩ : ∃ v, v = (s2.1 >>> (43 : U64)) ||| ((h2 <<< (21 : U64)) &&& (18446744073709551615 : U64)) := ⟨_, rfl⟩
  obtain ⟨r2, hr2_def⟩ : ∃ v, v = s2.1 &&& (8796093022207 : U64) := ⟨_, rfl⟩
  have hq2 : q2.toNat = ((c0 / 2 ^ 44 + c1) / 2 ^ 43 + c2) / 2 ^ 43 := by rw [hq2_def, ← hv2]; exact hs2.1
  have hr2 : r2.toNat = ((c0 / 2 ^ 44 + c1) / 2 ^ 43 + c2) % 2 ^ 43 := by rw [hr2_def, ← hv2]; exact hs2.2
  have htb := carry3U128_tail_bounds r0.toNat r1.toNat r2.toNat q2.toNat
    (by rw [hr0]; exact Nat.mod_lt _ (by decide))
    (by rw [hr1]; exact Nat.mod_lt _ (by decide))
    (by rw [hr2]; exact Nat.mod_lt _ (by decide))
    (by rw [hq2]; exact carry3U128_q2_lt c0 c1 c2 hb0 hb1 hb2)
  obtain ⟨t, ht_def⟩ : ∃ v, v = q2 * (5 : U64) := ⟨_, rfl⟩
  obtain ⟨u0, hu0_def⟩ : ∃ v, v = r0 + t := ⟨_, rfl⟩
  obtain ⟨q0', hq0'_def⟩ : ∃ v, v = u0 >>> (44 : U64) := ⟨_, rfl⟩
  obtain ⟨o0, ho0_def⟩ : ∃ v, v = u0 &&& (17592186044415 : U64) := ⟨_, rfl⟩
  obtain ⟨u1, hu1_def⟩ : ∃ v, v = q0' + r1 := ⟨_, rfl⟩
  obtain ⟨c1', hc1'_def⟩ : ∃ v, v = u64ToU8 (u1 >>> (43 : U64)) := ⟨_, rfl⟩
  obtain ⟨o1, ho1_def⟩ : ∃ v, v = u1 &&& (8796093022207 : U64) := ⟨_, rfl⟩
  obtain ⟨o2, ho2_def⟩ : ∃ v, v = u8ToU64 c1' + r2 := ⟨_, rfl⟩
  have ht : t.toNat = q2.toNat * 5 := by
    rw [ht_def, u64_mul_toNat, show (5 : U64).toNat = 5 from rfl]
    exact Nat.mod_eq_of_lt htb.1
  have hu0 : u0.toNat = r0.toNat + q2.toNat * 5 := by
    rw [hu0_def, u64_add_eq_nat (by rw [ht]; exact htb.2.1), ht]
  have hq0' : q0'.toNat = u0.toNat / 2 ^ 44 := by rw [hq0'_def]; exact u64_shr44 u0
  have ho0 : o0.toNat = u0.toNat % 2 ^ 44 := by rw [ho0_def]; exact u64_and_mask44 u0
  have hu1 : u1.toNat = u0.toNat / 2 ^ 44 + r1.toNat := by
    rw [hu1_def, u64_add_eq_nat (by rw [hq0', hu0]; exact htb.2.2.1), hq0']
  have hc1' : (u8ToU64 c1').toNat = u1.toNat / 2 ^ 43 := by
    rw [hc1'_def, u8ToU64_toNat, u64ToU8_toNat, u64_shr43]
    exact Nat.mod_eq_of_lt (by rw [hu1, hu0]; exact htb.2.2.2.1)
  have ho1 : o1.toNat = u1.toNat % 2 ^ 43 := by rw [ho1_def]; exact u64_and_mask43 u1
  have ho2 : o2.toNat = u1.toNat / 2 ^ 43 + r2.toNat := by
    rw [ho2_def, u64_add_eq_nat (by rw [hc1', hu1, hu0]; exact htb.2.2.2.2.1), hc1']
  rw [← hs1_def, ← hh1_def, ← hq1_def, ← hr1_def, ← hs2_def, ← hh2_def, ← hq2_def, ← hr2_def,
    ← ht_def, ← hu0_def, ← hq0'_def, ← ho0_def, ← hu1_def, ← hc1'_def, ← ho1_def, ← ho2_def]
  refine ⟨⟨by rw [ho0, hu0]; exact htb.2.2.2.2.2.1,
    by rw [ho1, hu1, hu0]; exact htb.2.2.2.2.2.2.1,
    by rw [ho2, hu1, hu0]; exact htb.2.2.2.2.2.2.2⟩, ?_⟩
  unfold eval4344
  rw [ho0, ho1, ho2, hu1, hu0, hq2, hr2, hr1, hr0]
  exact carry3_mod_p1305 c0 c1 c2

/-! ## `fe_carry_mul` and `fe_carry_square` -/

private theorem poly1305_mul_identity (a0 a1 a2 b0 b1 b2 : Nat) :
    ((a0 * b0 + (a1 * (b2 * 10) + a2 * (b1 * 10))) +
     (a0 * b1 + (a1 * b0 + a2 * (b2 * 5))) * 2 ^ 44 +
     (a0 * b2 + (a1 * (b1 * 2) + a2 * b0)) * 2 ^ 87) % p1305 =
    ((a0 + a1 * 2 ^ 44 + a2 * 2 ^ 87) * (b0 + b1 * 2 ^ 44 + b2 * 2 ^ 87)) % p1305 := by
  have hexp :
      (a0 + a1 * 2 ^ 44 + a2 * 2 ^ 87) * (b0 + b1 * 2 ^ 44 + b2 * 2 ^ 87) =
      (a0 * b0 + (a0 * b1 + a1 * b0) * 2 ^ 44 + (a0 * b2 + a1 * (b1 * 2) + a2 * b0) * 2 ^ 87) +
      (2 * a1 * b2 + 2 * a2 * b1 + a2 * b2 * 2 ^ 44) * 2 ^ 130 := by
    have h88 : (2 ^ 44 : Nat) * 2 ^ 44 = 2 * 2 ^ 87 := by
      rw [← Nat.pow_add, show (44 + 44 : Nat) = 1 + 87 from rfl, Nat.pow_add, Nat.pow_one]
    have h131 : (2 ^ 44 : Nat) * 2 ^ 87 = 2 * 2 ^ 130 := by
      rw [← Nat.pow_add, show (44 + 87 : Nat) = 1 + 130 from rfl, Nat.pow_add, Nat.pow_one]
    have h174 : (2 ^ 87 : Nat) * 2 ^ 87 = 2 ^ 44 * 2 ^ 130 :=
      (Nat.pow_add 2 87 87).symm.trans (Nat.pow_add 2 44 130)
    simp only [Nat.add_mul, Nat.mul_add]
    have t11 : a1 * 2 ^ 44 * (b1 * 2 ^ 44) = a1 * (b1 * 2) * 2 ^ 87 := by
      calc a1 * 2 ^ 44 * (b1 * 2 ^ 44)
          = a1 * (2 ^ 44 * (b1 * 2 ^ 44)) := Nat.mul_assoc _ _ _
        _ = a1 * (b1 * (2 ^ 44 * 2 ^ 44)) := by rw [Nat.mul_left_comm (2 ^ 44) b1 (2 ^ 44)]
        _ = a1 * (b1 * (2 * 2 ^ 87)) := by rw [h88]
        _ = a1 * (b1 * 2) * 2 ^ 87 := by rw [← Nat.mul_assoc b1 2 (2 ^ 87), ← Nat.mul_assoc]
    have t12 : a1 * 2 ^ 44 * (b2 * 2 ^ 87) = 2 * a1 * b2 * 2 ^ 130 := by
      calc a1 * 2 ^ 44 * (b2 * 2 ^ 87)
          = a1 * (2 ^ 44 * (b2 * 2 ^ 87)) := Nat.mul_assoc _ _ _
        _ = a1 * (b2 * (2 ^ 44 * 2 ^ 87)) := by rw [Nat.mul_left_comm (2 ^ 44) b2 (2 ^ 87)]
        _ = a1 * (b2 * (2 * 2 ^ 130)) := by rw [h131]
        _ = a1 * (2 * (b2 * 2 ^ 130)) := by rw [Nat.mul_left_comm b2 2 (2 ^ 130)]
        _ = 2 * (a1 * (b2 * 2 ^ 130)) := Nat.mul_left_comm a1 2 _
        _ = 2 * a1 * b2 * 2 ^ 130 := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have t21 : a2 * 2 ^ 87 * (b1 * 2 ^ 44) = 2 * a2 * b1 * 2 ^ 130 := by
      calc a2 * 2 ^ 87 * (b1 * 2 ^ 44)
          = a2 * (2 ^ 87 * (b1 * 2 ^ 44)) := Nat.mul_assoc _ _ _
        _ = a2 * (b1 * (2 ^ 44 * 2 ^ 87)) := by rw [Nat.mul_left_comm (2 ^ 87) b1 (2 ^ 44), Nat.mul_comm (2 ^ 87) (2 ^ 44)]
        _ = a2 * (b1 * (2 * 2 ^ 130)) := by rw [h131]
        _ = a2 * (2 * (b1 * 2 ^ 130)) := by rw [Nat.mul_left_comm b1 2 (2 ^ 130)]
        _ = 2 * (a2 * (b1 * 2 ^ 130)) := Nat.mul_left_comm a2 2 _
        _ = 2 * a2 * b1 * 2 ^ 130 := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have t22 : a2 * 2 ^ 87 * (b2 * 2 ^ 87) = a2 * b2 * 2 ^ 44 * 2 ^ 130 := by
      calc a2 * 2 ^ 87 * (b2 * 2 ^ 87)
          = a2 * (2 ^ 87 * (b2 * 2 ^ 87)) := Nat.mul_assoc _ _ _
        _ = a2 * (b2 * (2 ^ 87 * 2 ^ 87)) := by rw [Nat.mul_left_comm (2 ^ 87) b2 (2 ^ 87)]
        _ = a2 * (b2 * (2 ^ 44 * 2 ^ 130)) := by rw [h174]
        _ = a2 * b2 * 2 ^ 44 * 2 ^ 130 := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have t01 : a0 * (b1 * 2 ^ 44) = a0 * b1 * 2 ^ 44 := (Nat.mul_assoc _ _ _).symm
    have t10 : a1 * 2 ^ 44 * b0 = a1 * b0 * 2 ^ 44 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 44) b0, ← Nat.mul_assoc]
    have t02 : a0 * (b2 * 2 ^ 87) = a0 * b2 * 2 ^ 87 := (Nat.mul_assoc _ _ _).symm
    have t20 : a2 * 2 ^ 87 * b0 = a2 * b0 * 2 ^ 87 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 87) b0, ← Nat.mul_assoc]
    rw [t01, t10, t02, t11, t12, t20, t21, t22]
    omega
  have hlhs :
      (a0 * b0 + (a1 * (b2 * 10) + a2 * (b1 * 10))) +
      (a0 * b1 + (a1 * b0 + a2 * (b2 * 5))) * 2 ^ 44 +
      (a0 * b2 + (a1 * (b1 * 2) + a2 * b0)) * 2 ^ 87 =
      (a0 * b0 + (a0 * b1 + a1 * b0) * 2 ^ 44 + (a0 * b2 + a1 * (b1 * 2) + a2 * b0) * 2 ^ 87) +
      (2 * a1 * b2 + 2 * a2 * b1 + a2 * b2 * 2 ^ 44) * 5 := by
    have s1 : a1 * (b2 * 10) = 2 * a1 * b2 * 5 := by
      rw [show (10 : Nat) = 2 * 5 from rfl, ← Nat.mul_assoc b2 2 5, Nat.mul_comm b2 2,
        ← Nat.mul_assoc a1 (2 * b2) 5, ← Nat.mul_assoc a1 2 b2, Nat.mul_comm a1 2]
    have s2 : a2 * (b1 * 10) = 2 * a2 * b1 * 5 := by
      rw [show (10 : Nat) = 2 * 5 from rfl, ← Nat.mul_assoc b1 2 5, Nat.mul_comm b1 2,
        ← Nat.mul_assoc a2 (2 * b1) 5, ← Nat.mul_assoc a2 2 b1, Nat.mul_comm a2 2]
    have s3 : a2 * (b2 * 5) * 2 ^ 44 = a2 * b2 * 2 ^ 44 * 5 := by
      rw [← Nat.mul_assoc a2 b2 5, Nat.mul_assoc (a2 * b2) 5 (2 ^ 44), Nat.mul_comm 5 (2 ^ 44), ← Nat.mul_assoc]
    simp only [Nat.add_mul]
    rw [s1, s2, s3]
    omega
  rw [hexp, hlhs, Nat.add_mod, Nat.add_mod _ (_ * 2 ^ 130), mul_two_pow_130_mod]

private theorem nat_add_lt_of_lt {a b A B C : Nat} (ha : a < A) (hb : b < B) (hC : A + B ≤ C) :
    a + b < C := by omega

private theorem val128_hi_lt44 {hi lo : U64} {c : Nat} (hv : val128 hi lo = c) (hc : c < 2 ^ 97) :
    hi.toNat < 2 ^ 44 := by
  unfold val128 at hv; omega

theorem fe_carry_mul_spec (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (a0 a1 a2 b0 b1 b2 : U64)
    (hout : fe3Alloc h out1)
    (ha : fe3At h arg1 a0 a1 a2) (hb : fe3At h arg2 b0 b1 b2)
    (hba : LooseBound4344 a0 a1 a2) (hbb : LooseBound4344 b0 b1 b2) :
    ∃ h', fe_carry_mul h out1 arg1 arg2 = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2, fe3At h' out1 r0 r1 r2 ∧
        TightOut4344 r0 r1 r2 ∧
        eval4344 r0 r1 r2 % p1305 = (eval4344 a0 a1 a2 * eval4344 b0 b1 b2) % p1305 := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, hb2⟩
  rcases hba with ⟨hba0, hba1, hba2⟩
  rcases hbb with ⟨hbb0, hbb1, hbb2⟩
  have hb2_5 : (b2 * (5 : U64)).toNat = b2.toNat * 5 := by
    rw [u64_mul_toNat, show (5 : U64).toNat = 5 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hb1_10 : (b1 * (10 : U64)).toNat = b1.toNat * 10 := by
    rw [u64_mul_toNat, show (10 : U64).toNat = 10 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hb2_10 : (b2 * (10 : U64)).toNat = b2.toNat * 10 := by
    rw [u64_mul_toNat, show (10 : U64).toNat = 10 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hb1_2 : (b1 * (2 : U64)).toNat = b1.toNat * 2 := by
    rw [u64_mul_toNat, show (2 : U64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  let p1 := u64MulHiLo a2 (b2 * (5 : U64))
  let p2 := u64MulHiLo a2 (b1 * (10 : U64))
  let p3 := u64MulHiLo a1 (b2 * (10 : U64))
  let p4 := u64MulHiLo a2 b0
  let p5 := u64MulHiLo a1 (b1 * (2 : U64))
  let p6 := u64MulHiLo a1 b0
  let p7 := u64MulHiLo a0 b2
  let p8 := u64MulHiLo a0 b1
  let p9 := u64MulHiLo a0 b0
  have hv1 : val128 p1.1 p1.2 = a2.toNat * (b2.toNat * 5) := by rw [u64MulHiLo_val128, hb2_5]
  have hv2 : val128 p2.1 p2.2 = a2.toNat * (b1.toNat * 10) := by rw [u64MulHiLo_val128, hb1_10]
  have hv3 : val128 p3.1 p3.2 = a1.toNat * (b2.toNat * 10) := by rw [u64MulHiLo_val128, hb2_10]
  have hv4 : val128 p4.1 p4.2 = a2.toNat * b0.toNat := u64MulHiLo_val128 a2 b0
  have hv5 : val128 p5.1 p5.2 = a1.toNat * (b1.toNat * 2) := by rw [u64MulHiLo_val128, hb1_2]
  have hv6 : val128 p6.1 p6.2 = a1.toNat * b0.toNat := u64MulHiLo_val128 a1 b0
  have hv7 : val128 p7.1 p7.2 = a0.toNat * b2.toNat := u64MulHiLo_val128 a0 b2
  have hv8 : val128 p8.1 p8.2 = a0.toNat * b1.toNat := u64MulHiLo_val128 a0 b1
  have hv9 : val128 p9.1 p9.2 = a0.toNat * b0.toNat := u64MulHiLo_val128 a0 b0
  have hm_lt : ∀ x y M N : Nat, x < M → y < N → x * y < M * N := fun _ _ _ _ hx hy => Nat.mul_lt_mul'' hx hy
  have hb_p1 : a2.toNat * (b2.toNat * 5) < 2 ^ 45 * (2 ^ 45 * 5) := hm_lt _ _ _ _ hba2 (by omega)
  have hb_p2 : a2.toNat * (b1.toNat * 10) < 2 ^ 45 * (2 ^ 45 * 10) := hm_lt _ _ _ _ hba2 (by omega)
  have hb_p3 : a1.toNat * (b2.toNat * 10) < 2 ^ 45 * (2 ^ 45 * 10) := hm_lt _ _ _ _ hba1 (by omega)
  have hb_p4 : a2.toNat * b0.toNat < 2 ^ 45 * 2 ^ 46 := hm_lt _ _ _ _ hba2 hbb0
  have hb_p5 : a1.toNat * (b1.toNat * 2) < 2 ^ 45 * (2 ^ 45 * 2) := hm_lt _ _ _ _ hba1 (by omega)
  have hb_p6 : a1.toNat * b0.toNat < 2 ^ 45 * 2 ^ 46 := hm_lt _ _ _ _ hba1 hbb0
  have hb_p7 : a0.toNat * b2.toNat < 2 ^ 46 * 2 ^ 45 := hm_lt _ _ _ _ hba0 hbb2
  have hb_p8 : a0.toNat * b1.toNat < 2 ^ 46 * 2 ^ 45 := hm_lt _ _ _ _ hba0 hbb1
  have hb_p9 : a0.toNat * b0.toNat < 2 ^ 46 * 2 ^ 46 := hm_lt _ _ _ _ hba0 hbb0
  let s0a_lo := u64AddCarry p3.2 p2.2 (0 : U64)
  let s0a_hi := u64AddCarry p3.1 p2.1 (u8ToU64 (u64ToU8 s0a_lo.2))
  have hb_s0a : a1.toNat * (b2.toNat * 10) + a2.toNat * (b1.toNat * 10) < 2 ^ 95 :=
    nat_add_lt_of_lt hb_p3 hb_p2 (by decide)
  have hs0a : val128 s0a_hi.1 s0a_lo.1 = a1.toNat * (b2.toNat * 10) + a2.toNat * (b1.toNat * 10) :=
    add128_eq' _ _ _ _ _ _ hv3 hv2 (Nat.lt_trans hb_s0a (by decide))
  let s0_lo := u64AddCarry p9.2 s0a_lo.1 (0 : U64)
  let s0_hi := u64AddCarry p9.1 s0a_hi.1 (u8ToU64 (u64ToU8 s0_lo.2))
  let c0 := a0.toNat * b0.toNat + (a1.toNat * (b2.toNat * 10) + a2.toNat * (b1.toNat * 10))
  have hb_c0 : c0 < 2 ^ 97 := nat_add_lt_of_lt hb_p9 hb_s0a (by decide)
  have hs0 : val128 s0_hi.1 s0_lo.1 = c0 := add128_eq' _ _ _ _ _ _ hv9 hs0a (Nat.lt_trans hb_c0 (by decide))
  have hs0_hi_lt : s0_hi.1.toNat < 2 ^ 44 := val128_hi_lt44 hs0 hb_c0
  have hsp0 := split128_44_eq s0_hi.1 s0_lo.1 hs0_hi_lt
  let x27 := (s0_lo.1 >>> (44 : U64)) ||| ((s0_hi.1 <<< (20 : U64)) &&& (18446744073709551615 : U64))
  let x28 := s0_lo.1 &&& (17592186044415 : U64)
  let s2a_lo := u64AddCarry p5.2 p4.2 (0 : U64)
  let s2a_hi := u64AddCarry p5.1 p4.1 (u8ToU64 (u64ToU8 s2a_lo.2))
  have hb_s2a : a1.toNat * (b1.toNat * 2) + a2.toNat * b0.toNat < 2 ^ 93 :=
    nat_add_lt_of_lt hb_p5 hb_p4 (by decide)
  have hs2a : val128 s2a_hi.1 s2a_lo.1 = a1.toNat * (b1.toNat * 2) + a2.toNat * b0.toNat :=
    add128_eq' _ _ _ _ _ _ hv5 hv4 (Nat.lt_trans hb_s2a (by decide))
  let s2_lo := u64AddCarry p7.2 s2a_lo.1 (0 : U64)
  let s2_hi := u64AddCarry p7.1 s2a_hi.1 (u8ToU64 (u64ToU8 s2_lo.2))
  let c2 := a0.toNat * b2.toNat + (a1.toNat * (b1.toNat * 2) + a2.toNat * b0.toNat)
  have hb_c2 : c2 < 2 ^ 95 := nat_add_lt_of_lt hb_p7 hb_s2a (by decide)
  have hs2 : val128 s2_hi.1 s2_lo.1 = c2 := add128_eq' _ _ _ _ _ _ hv7 hs2a (Nat.lt_trans hb_c2 (by decide))
  let s1a_lo := u64AddCarry p6.2 p1.2 (0 : U64)
  let s1a_hi := u64AddCarry p6.1 p1.1 (u8ToU64 (u64ToU8 s1a_lo.2))
  have hb_s1a : a1.toNat * b0.toNat + a2.toNat * (b2.toNat * 5) < 2 ^ 94 :=
    nat_add_lt_of_lt hb_p6 hb_p1 (by decide)
  have hs1a : val128 s1a_hi.1 s1a_lo.1 = a1.toNat * b0.toNat + a2.toNat * (b2.toNat * 5) :=
    add128_eq' _ _ _ _ _ _ hv6 hv1 (Nat.lt_trans hb_s1a (by decide))
  let s1_lo := u64AddCarry p8.2 s1a_lo.1 (0 : U64)
  let s1_hi := u64AddCarry p8.1 s1a_hi.1 (u8ToU64 (u64ToU8 s1_lo.2))
  let c1 := a0.toNat * b1.toNat + (a1.toNat * b0.toNat + a2.toNat * (b2.toNat * 5))
  have hb_c1 : c1 < 2 ^ 96 := nat_add_lt_of_lt hb_p8 hb_s1a (by decide)
  have hs1 : val128 s1_hi.1 s1_lo.1 = c1 := add128_eq' _ _ _ _ _ _ hv8 hs1a (Nat.lt_trans hb_c1 (by decide))
  have hcarry := carry3U128_spec x27 x28 s1_lo.1 s1_hi.1 s2_lo.1 s2_hi.1 c0 c1 c2
    (by rw [← hs0]; exact hsp0.1) (by rw [← hs0]; exact hsp0.2) hs1 hs2
    hb_c0 hb_c1 hb_c2
  dsimp only at hcarry
  let res := carry3U128 x27 x28 s1_lo.1 s1_hi.1 s2_lo.1 s2_hi.1
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe3Limbs_spec hout res.1 res.2.1 res.2.2
  refine ⟨h', ?_, halloc', hfr, res.1, res.2.1, res.2.2, hat', hcarry.1, ?_⟩
  · unfold fe_carry_mul
    simp only [ha0, ha1, ha2, hb0, hb1, hb2, u64Shr_44, u64Shr_43, u64Shl_20, u64Shl_21,
      bind_ok_eq, result_bind_pure]
    simpa only [writeFe3Limbs, res, carry3U128] using hw
  · rw [hcarry.2]
    unfold eval4344
    exact poly1305_mul_identity a0.toNat a1.toNat a2.toNat b0.toNat b1.toNat b2.toNat

private theorem poly1305_sq_rearrange (a0 a1 a2 : Nat) :
    (a0 * a0 + a1 * (a2 * 20)) +
    (a0 * (a1 * 2) + a2 * (a2 * 5)) * 2 ^ 44 +
    (a0 * (a2 * 2) + a1 * (a1 * 2)) * 2 ^ 87 =
    (a0 * a0 + (a1 * (a2 * 10) + a2 * (a1 * 10))) +
    (a0 * a1 + (a1 * a0 + a2 * (a2 * 5))) * 2 ^ 44 +
    (a0 * a2 + (a1 * (a1 * 2) + a2 * a0)) * 2 ^ 87 := by
  have e1 : a1 * (a2 * 20) = a1 * (a2 * 10) + a2 * (a1 * 10) := by
    have : a2 * (a1 * 10) = a1 * (a2 * 10) := Nat.mul_left_comm _ _ _
    rw [this, show a2 * 20 = a2 * 10 + a2 * 10 by omega, Nat.mul_add]
  have e2 : a0 * (a1 * 2) = a0 * a1 + a1 * a0 := by
    have : a1 * a0 = a0 * a1 := Nat.mul_comm _ _
    rw [this, show a1 * 2 = a1 + a1 by omega, Nat.mul_add]
  have e3 : a0 * (a2 * 2) = a0 * a2 + a2 * a0 := by
    have : a2 * a0 = a0 * a2 := Nat.mul_comm _ _
    rw [this, show a2 * 2 = a2 + a2 by omega, Nat.mul_add]
  rw [e1, e2, e3, Nat.add_assoc (a0 * a1) (a1 * a0), Nat.add_assoc (a0 * a2) (a2 * a0),
    Nat.add_comm (a2 * a0) (a1 * (a1 * 2))]

theorem fe_carry_square_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 : U64)
    (hout : fe3Alloc h out1)
    (ha : fe3At h arg1 a0 a1 a2) (hba : LooseBound4344 a0 a1 a2) :
    ∃ h', fe_carry_square h out1 arg1 = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2, fe3At h' out1 r0 r1 r2 ∧
        TightOut4344 r0 r1 r2 ∧
        eval4344 r0 r1 r2 % p1305 = (eval4344 a0 a1 a2 * eval4344 a0 a1 a2) % p1305 := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hba with ⟨hba0, hba1, hba2⟩
  let x1 := a2 * (5 : U64)
  let x2 := x1 * (2 : U64)
  let x3 := a2 * (2 : U64)
  let x4 := a1 * (2 : U64)
  have hx1 : x1.toNat = a2.toNat * 5 := by
    dsimp only [x1]; rw [u64_mul_toNat, show (5 : U64).toNat = 5 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hx2 : x2.toNat = a2.toNat * 10 := by
    dsimp only [x2]; rw [u64_mul_toNat, hx1, show (2 : U64).toNat = 2 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hx2_2 : (x2 * (2 : U64)).toNat = a2.toNat * 20 := by
    rw [u64_mul_toNat, hx2, show (2 : U64).toNat = 2 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hx3 : x3.toNat = a2.toNat * 2 := by
    dsimp only [x3]; rw [u64_mul_toNat, show (2 : U64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hx4 : x4.toNat = a1.toNat * 2 := by
    dsimp only [x4]; rw [u64_mul_toNat, show (2 : U64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  let p1 := u64MulHiLo a2 x1
  let p2 := u64MulHiLo a1 (x2 * (2 : U64))
  let p3 := u64MulHiLo a1 (a1 * (2 : U64))
  let p4 := u64MulHiLo a0 x3
  let p5 := u64MulHiLo a0 x4
  let p6 := u64MulHiLo a0 a0
  have hv1 : val128 p1.1 p1.2 = a2.toNat * (a2.toNat * 5) := by rw [u64MulHiLo_val128, hx1]
  have hv2 : val128 p2.1 p2.2 = a1.toNat * (a2.toNat * 20) := by rw [u64MulHiLo_val128, hx2_2]
  have hv3 : val128 p3.1 p3.2 = a1.toNat * (a1.toNat * 2) := by rw [u64MulHiLo_val128, hx4]
  have hv4 : val128 p4.1 p4.2 = a0.toNat * (a2.toNat * 2) := by rw [u64MulHiLo_val128, hx3]
  have hv5 : val128 p5.1 p5.2 = a0.toNat * (a1.toNat * 2) := by rw [u64MulHiLo_val128, hx4]
  have hv6 : val128 p6.1 p6.2 = a0.toNat * a0.toNat := u64MulHiLo_val128 a0 a0
  have hm_lt : ∀ x y M N : Nat, x < M → y < N → x * y < M * N := fun _ _ _ _ hx hy => Nat.mul_lt_mul'' hx hy
  have hb_p1 : a2.toNat * (a2.toNat * 5) < 2 ^ 45 * (2 ^ 45 * 5) := hm_lt _ _ _ _ hba2 (by omega)
  have hb_p2 : a1.toNat * (a2.toNat * 20) < 2 ^ 45 * (2 ^ 45 * 20) := hm_lt _ _ _ _ hba1 (by omega)
  have hb_p3 : a1.toNat * (a1.toNat * 2) < 2 ^ 45 * (2 ^ 45 * 2) := hm_lt _ _ _ _ hba1 (by omega)
  have hb_p4 : a0.toNat * (a2.toNat * 2) < 2 ^ 46 * (2 ^ 45 * 2) := hm_lt _ _ _ _ hba0 (by omega)
  have hb_p5 : a0.toNat * (a1.toNat * 2) < 2 ^ 46 * (2 ^ 45 * 2) := hm_lt _ _ _ _ hba0 (by omega)
  have hb_p6 : a0.toNat * a0.toNat < 2 ^ 46 * 2 ^ 46 := hm_lt _ _ _ _ hba0 hba0
  let s0_lo := u64AddCarry p6.2 p2.2 (0 : U64)
  let s0_hi := u64AddCarry p6.1 p2.1 (u8ToU64 (u64ToU8 s0_lo.2))
  let c0 := a0.toNat * a0.toNat + a1.toNat * (a2.toNat * 20)
  have hb_c0 : c0 < 2 ^ 97 := nat_add_lt_of_lt hb_p6 hb_p2 (by decide)
  have hs0 : val128 s0_hi.1 s0_lo.1 = c0 := add128_eq' _ _ _ _ _ _ hv6 hv2 (Nat.lt_trans hb_c0 (by decide))
  have hs0_hi_lt : s0_hi.1.toNat < 2 ^ 44 := val128_hi_lt44 hs0 hb_c0
  have hsp0 := split128_44_eq s0_hi.1 s0_lo.1 hs0_hi_lt
  let x21 := (s0_lo.1 >>> (44 : U64)) ||| ((s0_hi.1 <<< (20 : U64)) &&& (18446744073709551615 : U64))
  let x22 := s0_lo.1 &&& (17592186044415 : U64)
  let s2_lo := u64AddCarry p4.2 p3.2 (0 : U64)
  let s2_hi := u64AddCarry p4.1 p3.1 (u8ToU64 (u64ToU8 s2_lo.2))
  let c2 := a0.toNat * (a2.toNat * 2) + a1.toNat * (a1.toNat * 2)
  have hb_c2 : c2 < 2 ^ 95 := nat_add_lt_of_lt hb_p4 hb_p3 (by decide)
  have hs2 : val128 s2_hi.1 s2_lo.1 = c2 := add128_eq' _ _ _ _ _ _ hv4 hv3 (Nat.lt_trans hb_c2 (by decide))
  let s1_lo := u64AddCarry p5.2 p1.2 (0 : U64)
  let s1_hi := u64AddCarry p5.1 p1.1 (u8ToU64 (u64ToU8 s1_lo.2))
  let c1 := a0.toNat * (a1.toNat * 2) + a2.toNat * (a2.toNat * 5)
  have hb_c1 : c1 < 2 ^ 96 := nat_add_lt_of_lt hb_p5 hb_p1 (by decide)
  have hs1 : val128 s1_hi.1 s1_lo.1 = c1 := add128_eq' _ _ _ _ _ _ hv5 hv1 (Nat.lt_trans hb_c1 (by decide))
  have hcarry := carry3U128_spec x21 x22 s1_lo.1 s1_hi.1 s2_lo.1 s2_hi.1 c0 c1 c2
    (by rw [← hs0]; exact hsp0.1) (by rw [← hs0]; exact hsp0.2) hs1 hs2
    hb_c0 hb_c1 hb_c2
  dsimp only at hcarry
  let res := carry3U128 x21 x22 s1_lo.1 s1_hi.1 s2_lo.1 s2_hi.1
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe3Limbs_spec hout res.1 res.2.1 res.2.2
  refine ⟨h', ?_, halloc', hfr, res.1, res.2.1, res.2.2, hat', hcarry.1, ?_⟩
  · unfold fe_carry_square
    simp only [ha0, ha1, ha2, u64Shr_44, u64Shr_43, u64Shl_20, u64Shl_21,
      bind_ok_eq, result_bind_pure]
    simpa only [writeFe3Limbs, res, carry3U128] using hw
  · rw [hcarry.2]
    unfold eval4344
    rw [poly1305_sq_rearrange a0.toNat a1.toNat a2.toNat]
    exact poly1305_mul_identity a0.toNat a1.toNat a2.toNat a0.toNat a1.toNat a2.toNat

/-! ## `fe_to_bytes`: canonical serialization mod `p1305` -/

private theorem poly1305_sub_p_telescoping (a0 a1 a2 x1 x3 x5 : Nat) (b2 b4 b6 : Nat)
    (he0 : (x1 : Int) - (b2 : Int) * (2 ^ 44 : Int) = (a0 : Int) - 0 - (17592186044411 : Int))
    (he1 : (x3 : Int) - (b4 : Int) * (2 ^ 43 : Int) = (a1 : Int) - (b2 : Int) - (8796093022207 : Int))
    (he2 : (x5 : Int) - (b6 : Int) * (2 ^ 43 : Int) = (a2 : Int) - (b4 : Int) - (8796093022207 : Int)) :
    (x1 : Int) + (x3 : Int) * (2 ^ 44 : Int) + (x5 : Int) * (2 ^ 87 : Int) - (b6 : Int) * (2 ^ 130 : Int) =
      (a0 : Int) + (a1 : Int) * (2 ^ 44 : Int) + (a2 : Int) * (2 ^ 87 : Int) - (p1305 : Int) := by
  unfold p1305
  have h1 : (2 ^ 43 : Int) * (2 ^ 44 : Int) = (2 ^ 87 : Int) := by decide
  have h2 : (2 ^ 43 : Int) * (2 ^ 87 : Int) = (2 ^ 130 : Int) := by decide
  have hp : (17592186044411 : Int) + (8796093022207 : Int) * (2 ^ 44 : Int) +
      (8796093022207 : Int) * (2 ^ 87 : Int) = (2 ^ 130 : Int) - 5 := by decide
  have e1 := congrArg (· * (2 ^ 44 : Int)) he1
  have e2 := congrArg (· * (2 ^ 87 : Int)) he2
  have h1' : ((x3 : Int) - (b4 : Int) * (2 ^ 43 : Int)) * (2 ^ 44 : Int) =
      (x3 : Int) * (2 ^ 44 : Int) - (b4 : Int) * (2 ^ 87 : Int) := by
    rw [Int.sub_mul, Int.mul_assoc, h1]
  have h2' : ((x5 : Int) - (b6 : Int) * (2 ^ 43 : Int)) * (2 ^ 87 : Int) =
      (x5 : Int) * (2 ^ 87 : Int) - (b6 : Int) * (2 ^ 130 : Int) := by
    rw [Int.sub_mul, Int.mul_assoc, h2]
  rw [h1'] at e1
  rw [h2'] at e2
  omega

private theorem poly1305_add_mask_telescoping (x1 x3 x5 x8 x10 x12 c9 c11 c13 : Nat)
    (m0 m1 : Nat)
    (ha0 : x8 + c9 * 2 ^ 44 = 0 + x1 + m0)
    (ha1 : x10 + c11 * 2 ^ 43 = c9 + x3 + m1)
    (ha2 : x12 + c13 * 2 ^ 43 = c11 + x5 + m1) :
    x8 + x10 * 2 ^ 44 + x12 * 2 ^ 87 + c13 * 2 ^ 130 =
      (x1 + x3 * 2 ^ 44 + x5 * 2 ^ 87) + (m0 + m1 * 2 ^ 44 + m1 * 2 ^ 87) := by
  have h1 : (2 ^ 43 : Nat) * 2 ^ 44 = 2 ^ 87 := by decide
  have h2 : (2 ^ 43 : Nat) * 2 ^ 87 = 2 ^ 130 := by decide
  have e1 := congrArg (· * 2 ^ 44) ha1
  have e2 := congrArg (· * 2 ^ 87) ha2
  simp only [Nat.add_mul, Nat.mul_assoc, h1, h2] at e1 e2
  omega

private theorem poly1305_red_mod_zero (val s : Nat) (hval : val < 2 * p1305)
    (hs : (s : Int) = (val : Int) - (p1305 : Int)) :
    s = val % p1305 ∧ s < p1305 := by
  have hp : 0 < p1305 := by unfold p1305; decide
  have hge : p1305 ≤ val := by omega
  have hlt : val - p1305 < p1305 := by omega
  have hseq : s = val - p1305 := by omega
  rw [hseq, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, hlt⟩

private theorem poly1305_red_mod_one (val s : Nat) (hs : s < 2 ^ 130)
    (heq : (s : Int) - (2 ^ 130 : Int) = (val : Int) - (p1305 : Int)) :
    val < p1305 ∧ s + p1305 = val + 2 ^ 130 := by
  omega

private theorem poly1305_red_case0 (val s r c : Nat)
    (hval : val < 2 * p1305) (hs_lt : s < 2 ^ 130)
    (htele : (s : Int) - 0 * (2 ^ 130 : Int) = (val : Int) - (p1305 : Int))
    (hadd : r + c * 2 ^ 130 = s + (0 + 0 * 2 ^ 44 + 0 * 2 ^ 87)) :
    r = val % p1305 := by
  have hcz : c = 0 := by omega
  have hrs : r = s := by omega
  have hs : (s : Int) = (val : Int) - (p1305 : Int) := by omega
  rw [hrs]
  exact (poly1305_red_mod_zero val s hval hs).1

private theorem poly1305_red_case1 (val s r c : Nat)
    (hs_lt : s < 2 ^ 130) (hr_lt : r < 2 ^ 130)
    (htele : (s : Int) - 1 * (2 ^ 130 : Int) = (val : Int) - (p1305 : Int))
    (hadd : r + c * 2 ^ 130 = s + p1305) :
    r = val % p1305 := by
  have hs : (s : Int) - (2 ^ 130 : Int) = (val : Int) - (p1305 : Int) := by omega
  have ⟨hltp, hsum⟩ := poly1305_red_mod_one val s hs_lt hs
  have hlt2 : val < 2 ^ 130 := by unfold p1305 at hltp; omega
  rw [Nat.mod_eq_of_lt hltp]
  omega

private theorem poly1305_lt_2p (a0 a1 a2 : Nat) (h0 : a0 < 2 ^ 44) (h1 : a1 < 2 ^ 43) (h2 : a2 ≤ 2 ^ 43) :
    a0 + a1 * 2 ^ 44 + a2 * 2 ^ 87 < 2 * p1305 := by
  unfold p1305; omega

private theorem poly1305_lt_2pow130 (x0 x1 x2 : Nat) (h0 : x0 < 2 ^ 44) (h1 : x1 < 2 ^ 43) (h2 : x2 < 2 ^ 43) :
    x0 + x1 * 2 ^ 44 + x2 * 2 ^ 87 < 2 ^ 130 := by
  omega

private theorem step_u64Shr_8 (x : U64) :
    ∃ y : U64, u64Shr x (8 : U64) = .ok y ∧ y.toNat = x.toNat / 256 :=
  ⟨x >>> (8 : U64), u64Shr_8 x, u64_shr8 x⟩

private theorem step_u64Shl_7 (x : U64) (hx : x.toNat < 2 ^ 43) :
    ∃ y : U64, u64Shl x (7 : U64) = .ok y ∧ y.toNat = x.toNat * 128 := by
  refine ⟨x <<< (7 : U64), u64Shl_lt (by decide), ?_⟩
  change (x <<< UInt64.ofNat 7).toNat = _
  rw [u64_shl_nat x 7 (by decide)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem step_u64Shl_4 (x : U64) (hx : x.toNat < 2 ^ 43) :
    ∃ y : U64, u64Shl x (4 : U64) = .ok y ∧ y.toNat = x.toNat * 16 := by
  refine ⟨x <<< (4 : U64), u64Shl_lt (by decide), ?_⟩
  change (x <<< UInt64.ofNat 4).toNat = _
  rw [u64_shl_nat x 4 (by decide)]
  exact Nat.mod_eq_of_lt (by omega)

private def Bytes17WriteInv (h0 h : SepHeap) (out1 : Ptr) (sz : Nat) (k : Nat) (bs : Fin 17 → U8) : Prop :=
  (∃ blk, h out1.alloc = some blk ∧ blk.size = sz) ∧
  (∀ a ≠ out1.alloc, h a = h0 a) ∧
  (∀ i : Fin 17, i.val < k → readArrByte h out1 32 (Int64.ofInt i.val) = .ok (bs i))

private theorem bytes17Write_step {h0 h : SepHeap} {out1 : Ptr} {sz k : Nat} {bs : Fin 17 → U8}
    (hp : out1.offset = 0) (hsz : 32 ≤ sz) (hk : k < 17) (idx : I64) (hidx : idx = Int64.ofInt (k : Int))
    (v : U8) (hv : v = bs ⟨k, hk⟩)
    (hinv : Bytes17WriteInv h0 h out1 sz k bs) :
    ∃ h', writeArrByte h out1 32 idx v = .ok h' ∧
      Bytes17WriteInv h0 h' out1 sz (k + 1) bs := by
  rcases hinv with ⟨⟨blk, hlk, hbsz⟩, hfr, hprev⟩
  obtain ⟨h', blk', hw, hlk', hbsz', hfr', hoth, hsame⟩ :=
    writeArrByte_step (k := k) (v := v) hp hlk (by omega) (by omega)
  refine ⟨h', by rw [hidx]; exact hw, ⟨blk', hlk', by omega⟩, ?_, ?_⟩
  · intro a ha; rw [hfr' a ha, hfr a ha]
  · intro i hi
    by_cases heq : i.val = k
    · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
      rw [hfin, ← hv]; exact hsame
    · rw [hoth i.val (by omega) heq]; exact hprev i (by omega)

private theorem poly1305_bytes17_sum
    (x8 x10 x12 x25 x36 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 : Nat)
    (hg0 : b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 + b4 * 2 ^ 32 + x25 * 2 ^ 40 = x8)
    (hg1 : b5 + b6 * 2 ^ 8 + b7 * 2 ^ 16 + b8 * 2 ^ 24 + b9 * 2 ^ 32 + x36 * 2 ^ 40 = x10 * 16 + x25)
    (hg2 : b10 + b11 * 2 ^ 8 + b12 * 2 ^ 16 + b13 * 2 ^ 24 + b14 * 2 ^ 32 + b15 * 2 ^ 40 + b16 * 2 ^ 48 = x12 * 128 + x36) :
    0 + b0 * 2 ^ (8 * 0) + b1 * 2 ^ (8 * 1) + b2 * 2 ^ (8 * 2) +
      b3 * 2 ^ (8 * 3) + b4 * 2 ^ (8 * 4) + b5 * 2 ^ (8 * 5) +
      b6 * 2 ^ (8 * 6) + b7 * 2 ^ (8 * 7) + b8 * 2 ^ (8 * 8) +
      b9 * 2 ^ (8 * 9) + b10 * 2 ^ (8 * 10) + b11 * 2 ^ (8 * 11) +
      b12 * 2 ^ (8 * 12) + b13 * 2 ^ (8 * 13) + b14 * 2 ^ (8 * 14) +
      b15 * 2 ^ (8 * 15) + b16 * 2 ^ (8 * 16) =
    x8 + x10 * 2 ^ 44 + x12 * 2 ^ 87 := by
  have h44 : (2 ^ 44 : Nat) = 16 * 2 ^ 40 := by decide
  have h87 : (2 ^ 87 : Nat) = 128 * 2 ^ 80 := by decide
  have h80 : (2 ^ 40 : Nat) * 2 ^ 40 = 2 ^ 80 := by decide
  have s0 : b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 + b4 * 2 ^ 32 = x8 - x25 * 2 ^ 40 := by omega
  have s1 : b5 + b6 * 2 ^ 8 + b7 * 2 ^ 16 + b8 * 2 ^ 24 + b9 * 2 ^ 32 = x10 * 16 + x25 - x36 * 2 ^ 40 := by omega
  have hle0 : x25 * 2 ^ 40 ≤ x8 := by omega
  have hle1 : x36 * 2 ^ 40 ≤ x10 * 16 + x25 := Nat.le_of_add_left_le (Nat.le_of_eq hg1)
  have hgrp :
      0 + b0 * 2 ^ (8 * 0) + b1 * 2 ^ (8 * 1) + b2 * 2 ^ (8 * 2) +
        b3 * 2 ^ (8 * 3) + b4 * 2 ^ (8 * 4) + b5 * 2 ^ (8 * 5) +
        b6 * 2 ^ (8 * 6) + b7 * 2 ^ (8 * 7) + b8 * 2 ^ (8 * 8) +
        b9 * 2 ^ (8 * 9) + b10 * 2 ^ (8 * 10) + b11 * 2 ^ (8 * 11) +
        b12 * 2 ^ (8 * 12) + b13 * 2 ^ (8 * 13) + b14 * 2 ^ (8 * 14) +
        b15 * 2 ^ (8 * 15) + b16 * 2 ^ (8 * 16) =
      (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 + b4 * 2 ^ 32) +
      (b5 + b6 * 2 ^ 8 + b7 * 2 ^ 16 + b8 * 2 ^ 24 + b9 * 2 ^ 32) * 2 ^ 40 +
      (b10 + b11 * 2 ^ 8 + b12 * 2 ^ 16 + b13 * 2 ^ 24 + b14 * 2 ^ 32 + b15 * 2 ^ 40 + b16 * 2 ^ 48) * 2 ^ 80 := by
    omega
  rw [hgrp, s0, s1, hg2, h44, h87, Nat.sub_mul, Nat.add_mul, Nat.add_mul,
    Nat.mul_assoc _ (2 ^ 40) (2 ^ 40), h80]
  have hmul1 : x36 * 2 ^ 80 ≤ (x10 * 16 + x25) * 2 ^ 40 := by
    rw [← h80, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hle1
  have hmul2 : (x10 * 16 + x25) * 2 ^ 40 = x10 * (16 * 2 ^ 40) + x25 * 2 ^ 40 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hmul3 : (x12 * 128 + x36) * 2 ^ 80 = x12 * (128 * 2 ^ 80) + x36 * 2 ^ 80 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  omega

private theorem unpack6_nat (w0 w1 w2 w3 w4 w5 : U64)
    (h1 : w1.toNat = w0.toNat / 256) (h2 : w2.toNat = w1.toNat / 256)
    (h3 : w3.toNat = w2.toNat / 256) (h4 : w4.toNat = w3.toNat / 256)
    (h5 : w5.toNat = w4.toNat / 256) (hlt : w0.toNat < 2 ^ 48) :
    (u64ToU8 w5).toNat = w5.toNat ∧
    (u64ToU8 w0 &&& (255 : U8)).toNat + (u64ToU8 w1 &&& (255 : U8)).toNat * 2 ^ 8 +
      (u64ToU8 w2 &&& (255 : U8)).toNat * 2 ^ 16 + (u64ToU8 w3 &&& (255 : U8)).toNat * 2 ^ 24 +
      (u64ToU8 w4 &&& (255 : U8)).toNat * 2 ^ 32 + (u64ToU8 w5).toNat * 2 ^ 40 = w0.toNat := by
  have hw5 : (u64ToU8 w5).toNat = w5.toNat := by
    rw [u64ToU8_toNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hw5, ?_⟩
  rw [u64ToU8_and_255, u64ToU8_and_255, u64ToU8_and_255, u64ToU8_and_255, u64ToU8_and_255, hw5]
  omega

private theorem unpack7_nat (w0 w1 w2 w3 w4 w5 w6 : U64)
    (h1 : w1.toNat = w0.toNat / 256) (h2 : w2.toNat = w1.toNat / 256)
    (h3 : w3.toNat = w2.toNat / 256) (h4 : w4.toNat = w3.toNat / 256)
    (h5 : w5.toNat = w4.toNat / 256) (h6 : w6.toNat = w5.toNat / 256)
    (hlt : w0.toNat < 2 ^ 56) :
    (u64ToU8 w6).toNat = w6.toNat ∧
    (u64ToU8 w0 &&& (255 : U8)).toNat + (u64ToU8 w1 &&& (255 : U8)).toNat * 2 ^ 8 +
      (u64ToU8 w2 &&& (255 : U8)).toNat * 2 ^ 16 + (u64ToU8 w3 &&& (255 : U8)).toNat * 2 ^ 24 +
      (u64ToU8 w4 &&& (255 : U8)).toNat * 2 ^ 32 + (u64ToU8 w5 &&& (255 : U8)).toNat * 2 ^ 40 +
      (u64ToU8 w6).toNat * 2 ^ 48 = w0.toNat := by
  have hw6 : (u64ToU8 w6).toNat = w6.toNat := by
    rw [u64ToU8_toNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hw6, ?_⟩
  rw [u64ToU8_and_255, u64ToU8_and_255, u64ToU8_and_255, u64ToU8_and_255,
    u64ToU8_and_255, u64ToU8_and_255, hw6]
  omega

private theorem u64_add_mul_lt {a b : U64} {c M K : Nat}
    (ha : a.toNat = c * M) (hc : c < 2 ^ 43) (hM : 0 < M) (hb : b.toNat < K)
    (hMK : 2 ^ 43 * M + K ≤ 2 ^ 64) :
    a.toNat + b.toNat < 2 ^ 64 := by
  have h1 : c * M < 2 ^ 43 * M := Nat.mul_lt_mul_of_pos_right hc hM
  omega

theorem fe_to_bytes_spec (h : SepHeap) (out1 arg1 : Ptr) (a0 a1 a2 : U64)
    (hout : bytes32Alloc h out1)
    (ha : fe3At h arg1 a0 a1 a2) (hba : TightOut4344 a0 a1 a2) :
    ∃ h', fe_to_bytes h out1 arg1 = .ok h' ∧
      bytes32Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ bs : Fin 17 → U8, bytes17At h' out1 bs ∧
        evalBytes17 bs = eval4344 a0 a1 a2 % p1305 := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hba with ⟨hba0, hba1, hba2⟩
  obtain ⟨x1, x2, hsb0, hx1_lt, hx2_le, hsb0_eq⟩ :=
    subborrowx_u44_spec 0 a0 (17592186044411 : U64) (by decide) hba0 (by decide)
  obtain ⟨x3, x4, hsb1, hx3_lt, hx4_le, hsb1_eq⟩ :=
    subborrowx_u43_spec x2 a1 (8796093022207 : U64) hx2_le (by omega) (by decide) (by omega)
  have hmask43_nat : (8796093022207 : U64).toNat = 8796093022207 := by decide
  obtain ⟨x5, x6, hsb2, hx5_lt, hx6_le, hsb2_eq⟩ :=
    subborrowx_u43_spec x4 a2 (8796093022207 : U64) hx4_le hba2 (by decide) (by omega)
  have hcm := fiat_cmovznz_u64_spec x6 (0 : U64) (18446744073709551615 : U64) hx6_le
  let x7 : U64 := if x6 = 0 then (0 : U64) else (18446744073709551615 : U64)
  have hx7_m0 : (x7 &&& (17592186044411 : U64)).toNat < 2 ^ 44 := by
    dsimp only [x7]; split <;> decide
  have hx7_m1 : (x7 &&& (8796093022207 : U64)).toNat < 2 ^ 43 := by
    dsimp only [x7]; split <;> decide
  obtain ⟨x8, x9, hac0, hx8_lt, hx9_le, hac0_eq⟩ :=
    addcarryx_u44_spec 0 x1 (x7 &&& (17592186044411 : U64)) (by decide) hx1_lt hx7_m0
  obtain ⟨x10, x11, hac1, hx10_lt, hx11_le, hac1_eq⟩ :=
    addcarryx_u43_spec x9 x3 (x7 &&& (8796093022207 : U64)) hx9_le hx3_lt hx7_m1
  obtain ⟨x12, x13, hac2, hx12_lt, hx13_le, hac2_eq⟩ :=
    addcarryx_u43_spec x11 x5 (x7 &&& (8796093022207 : U64)) hx11_le hx5_lt hx7_m1
  have hval_red : eval4344 x8 x10 x12 = eval4344 a0 a1 a2 % p1305 := by
    have htele := poly1305_sub_p_telescoping a0.toNat a1.toNat a2.toNat
      x1.toNat x3.toNat x5.toNat x2.toNat x4.toNat x6.toNat hsb0_eq hsb1_eq hsb2_eq
    have hadd := poly1305_add_mask_telescoping x1.toNat x3.toNat x5.toNat
      x8.toNat x10.toNat x12.toNat x9.toNat x11.toNat x13.toNat
      (x7 &&& (17592186044411 : U64)).toNat (x7 &&& (8796093022207 : U64)).toNat
      hac0_eq hac1_eq hac2_eq
    have hval_lt : eval4344 a0 a1 a2 < 2 * p1305 :=
      poly1305_lt_2p a0.toNat a1.toNat a2.toNat hba0 hba1 hba2
    have hx_sub_lt : x1.toNat + x3.toNat * 2 ^ 44 + x5.toNat * 2 ^ 87 < 2 ^ 130 :=
      poly1305_lt_2pow130 x1.toNat x3.toNat x5.toNat hx1_lt hx3_lt hx5_lt
    have hx_out_lt : eval4344 x8 x10 x12 < 2 ^ 130 :=
      poly1305_lt_2pow130 x8.toNat x10.toNat x12.toNat hx8_lt hx10_lt hx12_lt
    by_cases hb0 : x6 = 0
    · have hb6z : x6.toNat = 0 := by rw [hb0]; rfl
      have hm0 : (x7 &&& (17592186044411 : U64)).toNat = 0 := by dsimp only [x7]; rw [ite_eq_left hb0]; decide
      have hm1 : (x7 &&& (8796093022207 : U64)).toNat = 0 := by dsimp only [x7]; rw [ite_eq_left hb0]; decide
      rw [hm0, hm1] at hadd
      rw [hb6z] at htele
      have htele0 : ((x1.toNat + x3.toNat * 2 ^ 44 + x5.toNat * 2 ^ 87 : Nat) : Int) - 0 * (2 ^ 130 : Int) =
          (eval4344 a0 a1 a2 : Int) - (p1305 : Int) := by
        unfold eval4344
        simpa only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int, Int.natCast_zero] using htele
      exact poly1305_red_case0 (eval4344 a0 a1 a2) (x1.toNat + x3.toNat * 2 ^ 44 + x5.toNat * 2 ^ 87)
        (eval4344 x8 x10 x12) x13.toNat hval_lt hx_sub_lt htele0 hadd
    · have hb6o : x6.toNat = 1 :=
        Nat.le_antisymm hx6_le (Nat.pos_of_ne_zero (fun h => hb0 (UInt8.toNat_inj.mp h)))
      have hm0 : (x7 &&& (17592186044411 : U64)).toNat = 17592186044411 := by
        dsimp only [x7]; rw [ite_eq_right (fun h => absurd h hb0)]; decide
      have hm1 : (x7 &&& (8796093022207 : U64)).toNat = 8796093022207 := by
        dsimp only [x7]; rw [ite_eq_right (fun h => absurd h hb0)]; decide
      have hmp : 17592186044411 + 8796093022207 * 2 ^ 44 + 8796093022207 * 2 ^ 87 = p1305 := by
        unfold p1305; decide
      rw [hm0, hm1, hmp] at hadd
      rw [hb6o] at htele
      have htele1 : ((x1.toNat + x3.toNat * 2 ^ 44 + x5.toNat * 2 ^ 87 : Nat) : Int) - 1 * (2 ^ 130 : Int) =
          (eval4344 a0 a1 a2 : Int) - (p1305 : Int) := by
        unfold eval4344
        simpa only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int, Int.natCast_one] using htele
      exact poly1305_red_case1 (eval4344 a0 a1 a2) (x1.toNat + x3.toNat * 2 ^ 44 + x5.toNat * 2 ^ 87)
        (eval4344 x8 x10 x12) x13.toNat hx_sub_lt hx_out_lt htele1 hadd
  obtain ⟨x14, hx14_ok, hx14_val⟩ := step_u64Shl_7 x12 hx12_lt
  obtain ⟨x15, hx15_ok, hx15_val⟩ := step_u64Shl_4 x10 hx10_lt
  let x16 : U8 := u64ToU8 x8 &&& (255 : U8)
  obtain ⟨x17, hx17_ok, hx17_val⟩ := step_u64Shr_8 x8
  let x18 : U8 := u64ToU8 x17 &&& (255 : U8)
  obtain ⟨x19, hx19_ok, hx19_val⟩ := step_u64Shr_8 x17
  let x20 : U8 := u64ToU8 x19 &&& (255 : U8)
  obtain ⟨x21, hx21_ok, hx21_val⟩ := step_u64Shr_8 x19
  let x22 : U8 := u64ToU8 x21 &&& (255 : U8)
  obtain ⟨x23, hx23_ok, hx23_val⟩ := step_u64Shr_8 x21
  let x24 : U8 := u64ToU8 x23 &&& (255 : U8)
  obtain ⟨x25w, hx25w_ok, hx25w_val⟩ := step_u64Shr_8 x23
  let x25 : U8 := u64ToU8 x25w
  obtain ⟨x26, hx26_def⟩ : ∃ v : U64, v = x15 + u8ToU64 x25 := ⟨_, rfl⟩
  let x27 : U8 := u64ToU8 x26 &&& (255 : U8)
  obtain ⟨x28, hx28_ok, hx28_val⟩ := step_u64Shr_8 x26
  let x29 : U8 := u64ToU8 x28 &&& (255 : U8)
  obtain ⟨x30, hx30_ok, hx30_val⟩ := step_u64Shr_8 x28
  let x31 : U8 := u64ToU8 x30 &&& (255 : U8)
  obtain ⟨x32, hx32_ok, hx32_val⟩ := step_u64Shr_8 x30
  let x33 : U8 := u64ToU8 x32 &&& (255 : U8)
  obtain ⟨x34, hx34_ok, hx34_val⟩ := step_u64Shr_8 x32
  let x35 : U8 := u64ToU8 x34 &&& (255 : U8)
  obtain ⟨x36w, hx36w_ok, hx36w_val⟩ := step_u64Shr_8 x34
  let x36 : U8 := u64ToU8 x36w
  obtain ⟨x37, hx37_def⟩ : ∃ v : U64, v = x14 + u8ToU64 x36 := ⟨_, rfl⟩
  let x38 : U8 := u64ToU8 x37 &&& (255 : U8)
  obtain ⟨x39, hx39_ok, hx39_val⟩ := step_u64Shr_8 x37
  let x40 : U8 := u64ToU8 x39 &&& (255 : U8)
  obtain ⟨x41, hx41_ok, hx41_val⟩ := step_u64Shr_8 x39
  let x42 : U8 := u64ToU8 x41 &&& (255 : U8)
  obtain ⟨x43, hx43_ok, hx43_val⟩ := step_u64Shr_8 x41
  let x44 : U8 := u64ToU8 x43 &&& (255 : U8)
  obtain ⟨x45, hx45_ok, hx45_val⟩ := step_u64Shr_8 x43
  let x46 : U8 := u64ToU8 x45 &&& (255 : U8)
  obtain ⟨x47, hx47_ok, hx47_val⟩ := step_u64Shr_8 x45
  let x48 : U8 := u64ToU8 x47 &&& (255 : U8)
  obtain ⟨x49w, hx49w_ok, hx49w_val⟩ := step_u64Shr_8 x47
  let x49 : U8 := u64ToU8 x49w
  have hu0 := unpack6_nat x8 x17 x19 x21 x23 x25w hx17_val hx19_val hx21_val hx23_val hx25w_val
    (Nat.lt_trans hx8_lt (by decide))
  have hx26_lt64 : x15.toNat + (u8ToU64 x25).toNat < 2 ^ 64 :=
    u64_add_mul_lt (K := 256) hx15_val hx10_lt (by decide) (by rw [u8ToU64_toNat]; exact x25.toNat_lt) (by decide)
  have hx26_val : x26.toNat = x10.toNat * 16 + x25.toNat := by
    rw [hx26_def, u64_add_eq_nat hx26_lt64, hx15_val, u8ToU64_toNat]
  have hx26_lt48 : x26.toNat < 2 ^ 48 := by
    rw [hx26_val]
    have h1 : x10.toNat * 16 < 2 ^ 43 * 16 := Nat.mul_lt_mul_of_pos_right hx10_lt (by decide)
    have h2 : x25.toNat < 256 := x25.toNat_lt
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add h1 h2) (by decide)
  have hu1 := unpack6_nat x26 x28 x30 x32 x34 x36w hx28_val hx30_val hx32_val hx34_val hx36w_val hx26_lt48
  have hx37_lt64 : x14.toNat + (u8ToU64 x36).toNat < 2 ^ 64 :=
    u64_add_mul_lt (K := 256) hx14_val hx12_lt (by decide) (by rw [u8ToU64_toNat]; exact x36.toNat_lt) (by decide)
  have hx37_val : x37.toNat = x12.toNat * 128 + x36.toNat := by
    rw [hx37_def, u64_add_eq_nat hx37_lt64, hx14_val, u8ToU64_toNat]
  have hx37_lt56 : x37.toNat < 2 ^ 56 := by
    rw [hx37_val]
    have h1 : x12.toNat * 128 < 2 ^ 43 * 128 := Nat.mul_lt_mul_of_pos_right hx12_lt (by decide)
    have h2 : x36.toNat < 256 := x36.toNat_lt
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add h1 h2) (by decide)
  have hu2 := unpack7_nat x37 x39 x41 x43 x45 x47 x49w hx39_val hx41_val hx43_val hx45_val hx47_val hx49w_val hx37_lt56
  have hgrp0 : x16.toNat + x18.toNat * 2 ^ 8 + x20.toNat * 2 ^ 16 + x22.toNat * 2 ^ 24 +
      x24.toNat * 2 ^ 32 + x25.toNat * 2 ^ 40 = x8.toNat := hu0.2
  have hgrp1 : x27.toNat + x29.toNat * 2 ^ 8 + x31.toNat * 2 ^ 16 + x33.toNat * 2 ^ 24 +
      x35.toNat * 2 ^ 32 + x36.toNat * 2 ^ 40 = x10.toNat * 16 + x25.toNat := hu1.2.trans hx26_val
  have hgrp2 : x38.toNat + x40.toNat * 2 ^ 8 + x42.toNat * 2 ^ 16 + x44.toNat * 2 ^ 24 +
      x46.toNat * 2 ^ 32 + x48.toNat * 2 ^ 40 + x49.toNat * 2 ^ 48 = x12.toNat * 128 + x36.toNat := hu2.2.trans hx37_val
  let bs : Fin 17 → U8 := fun i =>
    match i.val with
    | 0 => x16 | 1 => x18 | 2 => x20 | 3 => x22 | 4 => x24
    | 5 => x27 | 6 => x29 | 7 => x31 | 8 => x33 | 9 => x35
    | 10 => x38 | 11 => x40 | 12 => x42 | 13 => x44 | 14 => x46
    | 15 => x48 | _ => x49
  rcases hout with ⟨hp, blk0, hlk0, hsz0⟩
  have hinv0 : Bytes17WriteInv h h out1 blk0.size 0 bs :=
    ⟨⟨blk0, hlk0, rfl⟩, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨h1,  hw0,  hinv1⟩  := bytes17Write_step hp hsz0 (k := 0)  (by decide) (0  : I64) rfl x16 rfl hinv0
  obtain ⟨h2,  hw1,  hinv2⟩  := bytes17Write_step hp hsz0 (k := 1)  (by decide) (1  : I64) rfl x18 rfl hinv1
  obtain ⟨h3,  hw2,  hinv3⟩  := bytes17Write_step hp hsz0 (k := 2)  (by decide) (2  : I64) rfl x20 rfl hinv2
  obtain ⟨h4,  hw3,  hinv4⟩  := bytes17Write_step hp hsz0 (k := 3)  (by decide) (3  : I64) rfl x22 rfl hinv3
  obtain ⟨h5,  hw4,  hinv5⟩  := bytes17Write_step hp hsz0 (k := 4)  (by decide) (4  : I64) rfl x24 rfl hinv4
  obtain ⟨h6,  hw5,  hinv6⟩  := bytes17Write_step hp hsz0 (k := 5)  (by decide) (5  : I64) rfl x27 rfl hinv5
  obtain ⟨h7,  hw6,  hinv7⟩  := bytes17Write_step hp hsz0 (k := 6)  (by decide) (6  : I64) rfl x29 rfl hinv6
  obtain ⟨h8,  hw7,  hinv8⟩  := bytes17Write_step hp hsz0 (k := 7)  (by decide) (7  : I64) rfl x31 rfl hinv7
  obtain ⟨h9,  hw8,  hinv9⟩  := bytes17Write_step hp hsz0 (k := 8)  (by decide) (8  : I64) rfl x33 rfl hinv8
  obtain ⟨h10, hw9,  hinv10⟩ := bytes17Write_step hp hsz0 (k := 9)  (by decide) (9  : I64) rfl x35 rfl hinv9
  obtain ⟨h11, hw10, hinv11⟩ := bytes17Write_step hp hsz0 (k := 10) (by decide) (10 : I64) rfl x38 rfl hinv10
  obtain ⟨h12, hw11, hinv12⟩ := bytes17Write_step hp hsz0 (k := 11) (by decide) (11 : I64) rfl x40 rfl hinv11
  obtain ⟨h13, hw12, hinv13⟩ := bytes17Write_step hp hsz0 (k := 12) (by decide) (12 : I64) rfl x42 rfl hinv12
  obtain ⟨h14, hw13, hinv14⟩ := bytes17Write_step hp hsz0 (k := 13) (by decide) (13 : I64) rfl x44 rfl hinv13
  obtain ⟨h15, hw14, hinv15⟩ := bytes17Write_step hp hsz0 (k := 14) (by decide) (14 : I64) rfl x46 rfl hinv14
  obtain ⟨h16, hw15, hinv16⟩ := bytes17Write_step hp hsz0 (k := 15) (by decide) (15 : I64) rfl x48 rfl hinv15
  obtain ⟨h17, hw16, hinv17⟩ := bytes17Write_step hp hsz0 (k := 16) (by decide) (16 : I64) rfl x49 rfl hinv16
  rcases hinv17 with ⟨⟨blk17, hlk17, hbsz17⟩, hfr17, hat17⟩
  refine ⟨h17, ?_, ⟨hp, blk17, hlk17, hbsz17.symm ▸ hsz0⟩, hfr17, bs, fun i => hat17 i i.isLt, ?_⟩
  · unfold fe_to_bytes
    dsimp only [x7] at hac0 hac1 hac2
    simp only [ha0, ha1, ha2, hsb0, hsb1, hsb2, hcm, hac0, hac1, hac2,
      hx14_ok, hx15_ok, bind_ok_eq]
    rw [hx17_ok, bind_ok_eq, hx19_ok, bind_ok_eq, hx21_ok, bind_ok_eq,
      hx23_ok, bind_ok_eq, hx25w_ok, bind_ok_eq, ← hx26_def,
      hx28_ok, bind_ok_eq, hx30_ok, bind_ok_eq, hx32_ok, bind_ok_eq,
      hx34_ok, bind_ok_eq, hx36w_ok, bind_ok_eq, ← hx37_def,
      hx39_ok, bind_ok_eq, hx41_ok, bind_ok_eq, hx43_ok, bind_ok_eq,
      hx45_ok, bind_ok_eq, hx47_ok, bind_ok_eq, hx49w_ok, bind_ok_eq,
      hw0, bind_ok_eq, hw1, bind_ok_eq, hw2, bind_ok_eq, hw3, bind_ok_eq,
      hw4, bind_ok_eq, hw5, bind_ok_eq, hw6, bind_ok_eq, hw7, bind_ok_eq,
      hw8, bind_ok_eq, hw9, bind_ok_eq, hw10, bind_ok_eq, hw11, bind_ok_eq,
      hw12, bind_ok_eq, hw13, bind_ok_eq, hw14, bind_ok_eq, hw15, bind_ok_eq,
      hw16, bind_ok_eq]
    rfl
  · rw [← hval_red]
    unfold evalBytes17 evalBytes17Aux eval4344
    dsimp only [bs]
    exact poly1305_bytes17_sum x8.toNat x10.toNat x12.toNat x25.toNat x36.toNat
      x16.toNat x18.toNat x20.toNat x22.toNat x24.toNat
      x27.toNat x29.toNat x31.toNat x33.toNat x35.toNat
      x38.toNat x40.toNat x42.toNat x44.toNat x46.toNat x48.toNat x49.toNat
      hgrp0 hgrp1 hgrp2

/-! ## `_fe_from_bytes` (fiat-crypto 17-byte deserialization) -/

private theorem step_u64Shl_u8 (b : U8) (s : Nat) (hs : s ≤ 48) (sU : U64) (hsU : sU = UInt64.ofNat s) :
    ∃ y : U64, u64Shl (u8ToU64 b) sU = .ok y ∧
      y.toNat = b.toNat * 2 ^ s := by
  subst hsU
  refine ⟨(u8ToU64 b) <<< UInt64.ofNat s, u64Shl_lt (by rw [UInt64.toNat_ofNat']; omega), ?_⟩
  rw [u64_shl_nat _ s (by omega), u8ToU64_toNat]
  have hb : b.toNat < 256 := b.toNat_lt
  have hpow : 2 ^ s ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) hs
  have hlt : b.toNat * 2 ^ s < 2 ^ 64 := by
    calc b.toNat * 2 ^ s < 256 * 2 ^ 48 := Nat.mul_lt_mul_of_lt_of_le' hb hpow (Nat.two_pow_pos s)
      _ < 2 ^ 64 := by decide
  exact Nat.mod_eq_of_lt hlt

private theorem poly_u64_add_u8 {x : U64} {y : U8} {bx by_ : Nat}
    (hx : x.toNat < bx) (hy : y.toNat < by_) (hsum : bx + by_ ≤ 2 ^ 64) :
    (x + u8ToU64 y).toNat = x.toNat + y.toNat ∧ (x + u8ToU64 y).toNat < bx + by_ := by
  have hlt : x.toNat + (u8ToU64 y).toNat < 2 ^ 64 := by
    rw [u8ToU64_toNat]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add hx hy) hsum
  have heq : (x + u8ToU64 y).toNat = x.toNat + y.toNat := by
    rw [u64_add_eq_nat hlt, u8ToU64_toNat]
  exact ⟨heq, heq ▸ Nat.add_lt_add hx hy⟩

private theorem poly_u64_add {x y : U64} {bx by_ : Nat}
    (hx : x.toNat < bx) (hy : y.toNat < by_) (hsum : bx + by_ ≤ 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat ∧ (x + y).toNat < bx + by_ := by
  have hlt : x.toNat + y.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add hx hy) hsum
  have heq := u64_add_eq_nat hlt
  exact ⟨heq, heq ▸ Nat.add_lt_add hx hy⟩

private theorem poly_byte_mul_lt {b k : Nat} (hb : b < 256) : b * 2 ^ k < 2 ^ (k + 8) := by
  have h := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos k)
  rw [show (256 : Nat) * 2 ^ k = 2 ^ (k + 8) by rw [Nat.pow_add, Nat.mul_comm]] at h
  exact h

private theorem poly_sum_pow_lt {a b k : Nat} (ha : a < 2 ^ (k + 8)) (hb : b < 2 ^ k) :
    a + b < 2 ^ (k + 9) := by
  have h1 : a + b < 2 ^ (k + 8) + 2 ^ (k + 8) :=
    Nat.add_lt_add ha (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
  have h2 : 2 ^ (k + 8) + 2 ^ (k + 8) = 2 ^ (k + 9) := by
    symm; rw [show k + 9 = (k + 8) + 1 from rfl, Nat.pow_succ, Nat.mul_two]
  exact h2 ▸ h1

private theorem poly_fb_limb0 (x12 x13 x14 x15 x16 : U64) (x17 : U8)
    (b0 b1 b2 b3 b4 b5 : Nat)
    (h12 : x12.toNat = b5 * 2 ^ 40) (h13 : x13.toNat = b4 * 2 ^ 32)
    (h14 : x14.toNat = b3 * 2 ^ 24) (h15 : x15.toNat = b2 * 2 ^ 16)
    (h16 : x16.toNat = b1 * 2 ^ 8) (h17 : x17.toNat = b0)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256)
    (hb3 : b3 < 256) (hb4 : b4 < 256) (hb5 : b5 < 256) :
    let x18 := x16 + u8ToU64 x17
    let x19 := x15 + x18
    let x20 := x14 + x19
    let x21 := x13 + x20
    let x22 := x12 + x21
    let x23 := x22 &&& (17592186044415 : U64)
    let x24 := u64ToU8 (x22 >>> (44 : U64))
    x22.toNat = b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 + b4 * 2 ^ 32 + b5 * 2 ^ 40 ∧
    x23.toNat = x22.toNat % 2 ^ 44 ∧ x23.toNat < 2 ^ 44 ∧
    x24.toNat = x22.toNat / 2 ^ 44 ∧ x24.toNat < 16 := by
  have b16 : x16.toNat < 2 ^ 16 := h16 ▸ poly_byte_mul_lt hb1
  have b17 : x17.toNat < 2 ^ 8 := h17 ▸ hb0
  have ⟨e18, lt18⟩ := poly_u64_add_u8 b16 b17 (by decide)
  have lt18' : (x16 + u8ToU64 x17).toNat < 2 ^ 17 := Nat.lt_trans lt18 (by decide)
  have b15 : x15.toNat < 2 ^ 24 := h15 ▸ poly_byte_mul_lt hb2
  have ⟨e19, lt19⟩ := poly_u64_add b15 lt18' (by decide)
  have lt19' : (x15 + (x16 + u8ToU64 x17)).toNat < 2 ^ 25 := Nat.lt_trans lt19 (by decide)
  have b14 : x14.toNat < 2 ^ 32 := h14 ▸ poly_byte_mul_lt hb3
  have ⟨e20, lt20⟩ := poly_u64_add b14 lt19' (by decide)
  have lt20' : (x14 + (x15 + (x16 + u8ToU64 x17))).toNat < 2 ^ 33 := Nat.lt_trans lt20 (by decide)
  have b13 : x13.toNat < 2 ^ 40 := h13 ▸ poly_byte_mul_lt hb4
  have ⟨e21, lt21⟩ := poly_u64_add b13 lt20' (by decide)
  have lt21' : (x13 + (x14 + (x15 + (x16 + u8ToU64 x17)))).toNat < 2 ^ 41 := Nat.lt_trans lt21 (by decide)
  have b12 : x12.toNat < 2 ^ 48 := h12 ▸ poly_byte_mul_lt hb5
  have ⟨e22, _⟩ := poly_u64_add b12 lt21' (by decide)
  have heq : (x12 + (x13 + (x14 + (x15 + (x16 + u8ToU64 x17))))).toNat =
      b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 + b4 * 2 ^ 32 + b5 * 2 ^ 40 := by
    rw [e22, e21, e20, e19, e18, h12, h13, h14, h15, h16, h17]
    have r (u0 u1 u2 u3 u4 u5 : Nat) :
        u5 + (u4 + (u3 + (u2 + (u1 + u0)))) = u0 + u1 + u2 + u3 + u4 + u5 := by omega
    exact r _ _ _ _ _ _
  have hlt48 : (x12 + (x13 + (x14 + (x15 + (x16 + u8ToU64 x17))))).toNat < 2 ^ 48 := by
    rw [heq]
    have s1 : b0 + b1 * 2 ^ 8 < 2 ^ 16 := by omega
    have s2 : b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 < 2 ^ 24 := by omega
    have s3 : b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 < 2 ^ 32 := by omega
    have s4 : b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 + b4 * 2 ^ 32 < 2 ^ 40 := by omega
    omega
  have hdiv : (x12 + (x13 + (x14 + (x15 + (x16 + u8ToU64 x17))))).toNat / 2 ^ 44 < 16 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt48 (by decide))
  have h23 := u64_and_mask44 (x12 + (x13 + (x14 + (x15 + (x16 + u8ToU64 x17)))))
  have h24 : (u64ToU8 ((x12 + (x13 + (x14 + (x15 + (x16 + u8ToU64 x17))))) >>> (44 : U64))).toNat =
      (x12 + (x13 + (x14 + (x15 + (x16 + u8ToU64 x17))))).toNat / 2 ^ 44 := by
    rw [u64ToU8_toNat, u64_shr44]; exact Nat.mod_eq_of_lt (Nat.lt_trans hdiv (by decide))
  exact ⟨heq, h23, h23 ▸ Nat.mod_lt _ (Nat.two_pow_pos 44), h24, h24 ▸ hdiv⟩

private theorem poly_fb_limb1 (x7 x8 x9 x10 x11 : U64) (x24 : U8)
    (b6 b7 b8 b9 b10 : Nat)
    (h7 : x7.toNat = b10 * 2 ^ 36) (h8 : x8.toNat = b9 * 2 ^ 28)
    (h9 : x9.toNat = b8 * 2 ^ 20) (h10 : x10.toNat = b7 * 2 ^ 12)
    (h11 : x11.toNat = b6 * 2 ^ 4) (hc : x24.toNat < 16)
    (hb6 : b6 < 256) (hb7 : b7 < 256) (hb8 : b8 < 256) (hb9 : b9 < 256) (hb10 : b10 < 256) :
    let x25 := x11 + u8ToU64 x24
    let x26 := x10 + x25
    let x27 := x9 + x26
    let x28 := x8 + x27
    let x29 := x7 + x28
    let x30 := x29 &&& (8796093022207 : U64)
    let x31 := u64ToU8 (x29 >>> (43 : U64))
    x29.toNat = x24.toNat + (b6 * 2 ^ 4 + b7 * 2 ^ 12 + b8 * 2 ^ 20 + b9 * 2 ^ 28 + b10 * 2 ^ 36) ∧
    x30.toNat = x29.toNat % 2 ^ 43 ∧ x30.toNat < 2 ^ 43 ∧
    x31.toNat = x29.toNat / 2 ^ 43 ∧ x31.toNat < 2 := by
  have b11 : x11.toNat < 2 ^ 12 := h11 ▸ poly_byte_mul_lt hb6
  have ⟨e25, lt25⟩ := poly_u64_add_u8 b11 hc (by decide)
  have lt25' : (x11 + u8ToU64 x24).toNat < 2 ^ 13 := Nat.lt_trans lt25 (by decide)
  have b10' : x10.toNat < 2 ^ 20 := h10 ▸ poly_byte_mul_lt hb7
  have ⟨e26, lt26⟩ := poly_u64_add b10' lt25' (by decide)
  have lt26' : (x10 + (x11 + u8ToU64 x24)).toNat < 2 ^ 21 := Nat.lt_trans lt26 (by decide)
  have b9' : x9.toNat < 2 ^ 28 := h9 ▸ poly_byte_mul_lt hb8
  have ⟨e27, lt27⟩ := poly_u64_add b9' lt26' (by decide)
  have lt27' : (x9 + (x10 + (x11 + u8ToU64 x24))).toNat < 2 ^ 29 := Nat.lt_trans lt27 (by decide)
  have b8' : x8.toNat < 2 ^ 36 := h8 ▸ poly_byte_mul_lt hb9
  have ⟨e28, lt28⟩ := poly_u64_add b8' lt27' (by decide)
  have lt28' : (x8 + (x9 + (x10 + (x11 + u8ToU64 x24)))).toNat < 2 ^ 37 := Nat.lt_trans lt28 (by decide)
  have b7' : x7.toNat < 2 ^ 44 := h7 ▸ poly_byte_mul_lt hb10
  have ⟨e29, _⟩ := poly_u64_add b7' lt28' (by decide)
  have heq : (x7 + (x8 + (x9 + (x10 + (x11 + u8ToU64 x24))))).toNat =
      x24.toNat + (b6 * 2 ^ 4 + b7 * 2 ^ 12 + b8 * 2 ^ 20 + b9 * 2 ^ 28 + b10 * 2 ^ 36) := by
    rw [e29, e28, e27, e26, e25, h7, h8, h9, h10, h11]
    have r (c u0 u1 u2 u3 u4 : Nat) :
        u4 + (u3 + (u2 + (u1 + (u0 + c)))) = c + (u0 + u1 + u2 + u3 + u4) := by omega
    exact r _ _ _ _ _ _
  have hlt44 : (x7 + (x8 + (x9 + (x10 + (x11 + u8ToU64 x24))))).toNat < 2 ^ 44 := by
    rw [heq]
    have hsum : x24.toNat + (b6 * 2 ^ 4 + b7 * 2 ^ 12 + b8 * 2 ^ 20 + b9 * 2 ^ 28 + b10 * 2 ^ 36) < 2 ^ 44 := by omega
    exact hsum
  have hdiv : (x7 + (x8 + (x9 + (x10 + (x11 + u8ToU64 x24))))).toNat / 2 ^ 43 < 2 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt44 (by decide))
  have h30 := u64_and_mask43 (x7 + (x8 + (x9 + (x10 + (x11 + u8ToU64 x24)))))
  have h31 : (u64ToU8 ((x7 + (x8 + (x9 + (x10 + (x11 + u8ToU64 x24))))) >>> (43 : U64))).toNat =
      (x7 + (x8 + (x9 + (x10 + (x11 + u8ToU64 x24))))).toNat / 2 ^ 43 := by
    rw [u64ToU8_toNat, u64_shr43]; exact Nat.mod_eq_of_lt (Nat.lt_trans hdiv (by decide))
  exact ⟨heq, h30, h30 ▸ Nat.mod_lt _ (Nat.two_pow_pos 43), h31, h31 ▸ hdiv⟩

private theorem poly_fb_limb2 (x1 x2 x3 x4 x5 x6 : U64) (x31 : U8)
    (b11 b12 b13 b14 b15 b16 : Nat)
    (h1 : x1.toNat = b16 * 2 ^ 41) (h2 : x2.toNat = b15 * 2 ^ 33)
    (h3 : x3.toNat = b14 * 2 ^ 25) (h4 : x4.toNat = b13 * 2 ^ 17)
    (h5 : x5.toNat = b12 * 2 ^ 9) (h6 : x6.toNat = b11 * 2) (hc : x31.toNat < 2)
    (hb11 : b11 < 256) (hb12 : b12 < 256) (hb13 : b13 < 256)
    (hb14 : b14 < 256) (hb15 : b15 < 256) (hb16 : b16 < 4) :
    let x32 := x6 + u8ToU64 x31
    let x33 := x5 + x32
    let x34 := x4 + x33
    let x35 := x3 + x34
    let x36 := x2 + x35
    let x37 := x1 + x36
    x37.toNat = x31.toNat + (b11 * 2 + b12 * 2 ^ 9 + b13 * 2 ^ 17 + b14 * 2 ^ 25 + b15 * 2 ^ 33 + b16 * 2 ^ 41) ∧
    x37.toNat < 2 ^ 43 := by
  have b6' : x6.toNat < 2 ^ 9 := h6 ▸ Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hb11 (by decide : 0 < 2)) (by decide)
  have ⟨e32, lt32⟩ := poly_u64_add_u8 b6' hc (by decide)
  have lt32' : (x6 + u8ToU64 x31).toNat < 2 ^ 10 := Nat.lt_trans lt32 (by decide)
  have b5' : x5.toNat < 2 ^ 17 := h5 ▸ poly_byte_mul_lt hb12
  have ⟨e33, lt33⟩ := poly_u64_add b5' lt32' (by decide)
  have lt33' : (x5 + (x6 + u8ToU64 x31)).toNat < 2 ^ 18 := Nat.lt_trans lt33 (by decide)
  have b4' : x4.toNat < 2 ^ 25 := h4 ▸ poly_byte_mul_lt hb13
  have ⟨e34, lt34⟩ := poly_u64_add b4' lt33' (by decide)
  have lt34' : (x4 + (x5 + (x6 + u8ToU64 x31))).toNat < 2 ^ 26 := Nat.lt_trans lt34 (by decide)
  have b3' : x3.toNat < 2 ^ 33 := h3 ▸ poly_byte_mul_lt hb14
  have ⟨e35, lt35⟩ := poly_u64_add b3' lt34' (by decide)
  have lt35' : (x3 + (x4 + (x5 + (x6 + u8ToU64 x31)))).toNat < 2 ^ 34 := Nat.lt_trans lt35 (by decide)
  have b2' : x2.toNat < 2 ^ 41 := h2 ▸ poly_byte_mul_lt hb15
  have ⟨e36, lt36⟩ := poly_u64_add b2' lt35' (by decide)
  have lt36' : (x2 + (x3 + (x4 + (x5 + (x6 + u8ToU64 x31))))).toNat < 2 ^ 42 := Nat.lt_trans lt36 (by decide)
  have b1' : x1.toNat < 2 ^ 43 := h1 ▸ Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hb16 (Nat.two_pow_pos 41)) (by decide)
  have ⟨e37, _⟩ := poly_u64_add b1' lt36' (by decide)
  have heq : (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + u8ToU64 x31)))))).toNat =
      x31.toNat + (b11 * 2 + b12 * 2 ^ 9 + b13 * 2 ^ 17 + b14 * 2 ^ 25 + b15 * 2 ^ 33 + b16 * 2 ^ 41) := by
    rw [e37, e36, e35, e34, e33, e32, h1, h2, h3, h4, h5, h6]
    have r (c u0 u1 u2 u3 u4 u5 : Nat) :
        u5 + (u4 + (u3 + (u2 + (u1 + (u0 + c))))) = c + (u0 + u1 + u2 + u3 + u4 + u5) := by omega
    exact r _ _ _ _ _ _ _
  have hlt43 : (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + u8ToU64 x31)))))).toNat < 2 ^ 43 := by
    rw [heq]; omega
  exact ⟨heq, hlt43⟩

private theorem poly_fb_recombine (L0 S1 S2 : Nat) :
    L0 % 2 ^ 44 + ((L0 / 2 ^ 44 + S1) % 2 ^ 43) * 2 ^ 44 +
      ((L0 / 2 ^ 44 + S1) / 2 ^ 43 + S2) * 2 ^ 87 =
    L0 + S1 * 2 ^ 44 + S2 * 2 ^ 87 := by
  have h0 := Nat.mod_add_div L0 (2 ^ 44)
  have h1 := Nat.mod_add_div (L0 / 2 ^ 44 + S1) (2 ^ 43)
  have h87 : (2 ^ 43 : Nat) * 2 ^ 44 = 2 ^ 87 := (Nat.pow_add 2 43 44).symm
  omega

theorem fe_from_bytes_fiat_spec (h : SepHeap) (out1 arg1 : Ptr) (bs : Fin 17 → U8)
    (hout : fe3Alloc h out1) (hbs : bytes17At h arg1 bs) (hb16 : (bs ⟨16, by decide⟩).toNat < 4) :
    ∃ h', _fe_from_bytes h out1 arg1 = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2, fe3At h' out1 r0 r1 r2 ∧
        TightOut4344 r0 r1 r2 ∧
        eval4344 r0 r1 r2 = evalBytes17 bs := by
  have hb : ∀ (k : Nat) (hk : k < 17) (idx : I64), idx = Int64.ofInt (k : Int) →
      readArrByte h arg1 32 idx = .ok (bs ⟨k, hk⟩) :=
    fun k hk idx hidx => hidx ▸ hbs ⟨k, hk⟩
  obtain ⟨x1,  hx1_ok,  hx1_v⟩  := step_u64Shl_u8 (bs ⟨16, by decide⟩) 41 (by decide) (41 : U64) rfl
  obtain ⟨x2,  hx2_ok,  hx2_v⟩  := step_u64Shl_u8 (bs ⟨15, by decide⟩) 33 (by decide) (33 : U64) rfl
  obtain ⟨x3,  hx3_ok,  hx3_v⟩  := step_u64Shl_u8 (bs ⟨14, by decide⟩) 25 (by decide) (25 : U64) rfl
  obtain ⟨x4,  hx4_ok,  hx4_v⟩  := step_u64Shl_u8 (bs ⟨13, by decide⟩) 17 (by decide) (17 : U64) rfl
  obtain ⟨x5,  hx5_ok,  hx5_v⟩  := step_u64Shl_u8 (bs ⟨12, by decide⟩) 9  (by decide) (9  : U64) rfl
  let x6 : U64 := u8ToU64 (bs ⟨11, by decide⟩) * (2 : U64)
  have hx6_v : x6.toNat = (bs ⟨11, by decide⟩).toNat * 2 := by
    dsimp only [x6]; rw [u64_mul_toNat, u8ToU64_toNat, show (2 : U64).toNat = 2 from rfl]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (bs ⟨11, by decide⟩).toNat_lt (by decide : 0 < 2)) (by decide))
  obtain ⟨x7,  hx7_ok,  hx7_v⟩  := step_u64Shl_u8 (bs ⟨10, by decide⟩) 36 (by decide) (36 : U64) rfl
  obtain ⟨x8,  hx8_ok,  hx8_v⟩  := step_u64Shl_u8 (bs ⟨9,  by decide⟩) 28 (by decide) (28 : U64) rfl
  obtain ⟨x9,  hx9_ok,  hx9_v⟩  := step_u64Shl_u8 (bs ⟨8,  by decide⟩) 20 (by decide) (20 : U64) rfl
  obtain ⟨x10, hx10_ok, hx10_v⟩ := step_u64Shl_u8 (bs ⟨7,  by decide⟩) 12 (by decide) (12 : U64) rfl
  obtain ⟨x11, hx11_ok, hx11_v⟩ := step_u64Shl_u8 (bs ⟨6,  by decide⟩) 4  (by decide) (4  : U64) rfl
  obtain ⟨x12, hx12_ok, hx12_v⟩ := step_u64Shl_u8 (bs ⟨5,  by decide⟩) 40 (by decide) (40 : U64) rfl
  obtain ⟨x13, hx13_ok, hx13_v⟩ := step_u64Shl_u8 (bs ⟨4,  by decide⟩) 32 (by decide) (32 : U64) rfl
  obtain ⟨x14, hx14_ok, hx14_v⟩ := step_u64Shl_u8 (bs ⟨3,  by decide⟩) 24 (by decide) (24 : U64) rfl
  obtain ⟨x15, hx15_ok, hx15_v⟩ := step_u64Shl_u8 (bs ⟨2,  by decide⟩) 16 (by decide) (16 : U64) rfl
  obtain ⟨x16, hx16_ok, hx16_v⟩ := step_u64Shl_u8 (bs ⟨1,  by decide⟩) 8  (by decide) (8  : U64) rfl
  let x17 : U8 := bs ⟨0, by decide⟩
  let x18 := x16 + u8ToU64 x17
  let x19 := x15 + x18
  let x20 := x14 + x19
  let x21 := x13 + x20
  let x22 := x12 + x21
  let x23 := x22 &&& (17592186044415 : U64)
  let x24 := u64ToU8 (x22 >>> (44 : U64))
  let x25 := x11 + u8ToU64 x24
  let x26 := x10 + x25
  let x27 := x9 + x26
  let x28 := x8 + x27
  let x29 := x7 + x28
  let x30 := x29 &&& (8796093022207 : U64)
  let x31 := u64ToU8 (x29 >>> (43 : U64))
  let x32 := x6 + u8ToU64 x31
  let x33 := x5 + x32
  let x34 := x4 + x33
  let x35 := x3 + x34
  let x36 := x2 + x35
  let x37 := x1 + x36
  have hlt : ∀ i : Fin 17, (bs i).toNat < 256 := fun i => (bs i).toNat_lt
  have hL0 := poly_fb_limb0 x12 x13 x14 x15 x16 x17 _ _ _ _ _ _
    hx12_v hx13_v hx14_v hx15_v hx16_v rfl
    (hlt ⟨0, by decide⟩) (hlt ⟨1, by decide⟩) (hlt ⟨2, by decide⟩)
    (hlt ⟨3, by decide⟩) (hlt ⟨4, by decide⟩) (hlt ⟨5, by decide⟩)
  dsimp only at hL0
  have hL1 := poly_fb_limb1 x7 x8 x9 x10 x11 x24 _ _ _ _ _
    hx7_v hx8_v hx9_v hx10_v hx11_v hL0.2.2.2.2
    (hlt ⟨6, by decide⟩) (hlt ⟨7, by decide⟩) (hlt ⟨8, by decide⟩)
    (hlt ⟨9, by decide⟩) (hlt ⟨10, by decide⟩)
  dsimp only at hL1
  have hL2 := poly_fb_limb2 x1 x2 x3 x4 x5 x6 x31 _ _ _ _ _ _
    hx1_v hx2_v hx3_v hx4_v hx5_v hx6_v hL1.2.2.2.2
    (hlt ⟨11, by decide⟩) (hlt ⟨12, by decide⟩) (hlt ⟨13, by decide⟩)
    (hlt ⟨14, by decide⟩) (hlt ⟨15, by decide⟩) hb16
  dsimp only at hL2
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe3Limbs_spec hout x23 x30 x37
  refine ⟨h', ?_, halloc', hfr, x23, x30, x37, hat',
    ⟨hL0.2.2.1, hL1.2.2.1, Nat.le_of_lt hL2.2⟩, ?_⟩
  · unfold _fe_from_bytes
    dsimp only
    have hr0  := hb 0  (by decide) (0  : I64) rfl
    have hr1  := hb 1  (by decide) (1  : I64) rfl
    have hr2  := hb 2  (by decide) (2  : I64) rfl
    have hr3  := hb 3  (by decide) (3  : I64) rfl
    have hr4  := hb 4  (by decide) (4  : I64) rfl
    have hr5  := hb 5  (by decide) (5  : I64) rfl
    have hr6  := hb 6  (by decide) (6  : I64) rfl
    have hr7  := hb 7  (by decide) (7  : I64) rfl
    have hr8  := hb 8  (by decide) (8  : I64) rfl
    have hr9  := hb 9  (by decide) (9  : I64) rfl
    have hr10 := hb 10 (by decide) (10 : I64) rfl
    have hr11 := hb 11 (by decide) (11 : I64) rfl
    have hr12 := hb 12 (by decide) (12 : I64) rfl
    have hr13 := hb 13 (by decide) (13 : I64) rfl
    have hr14 := hb 14 (by decide) (14 : I64) rfl
    have hr15 := hb 15 (by decide) (15 : I64) rfl
    have hr16 := hb 16 (by decide) (16 : I64) rfl
    rw [hr16, bind_ok_eq, hx1_ok, bind_ok_eq,
      hr15, bind_ok_eq, hx2_ok, bind_ok_eq,
      hr14, bind_ok_eq, hx3_ok, bind_ok_eq,
      hr13, bind_ok_eq, hx4_ok, bind_ok_eq,
      hr12, bind_ok_eq, hx5_ok, bind_ok_eq,
      hr11, bind_ok_eq,
      hr10, bind_ok_eq, hx7_ok, bind_ok_eq,
      hr9,  bind_ok_eq, hx8_ok, bind_ok_eq,
      hr8,  bind_ok_eq, hx9_ok, bind_ok_eq,
      hr7,  bind_ok_eq, hx10_ok, bind_ok_eq,
      hr6,  bind_ok_eq, hx11_ok, bind_ok_eq,
      hr5,  bind_ok_eq, hx12_ok, bind_ok_eq,
      hr4,  bind_ok_eq, hx13_ok, bind_ok_eq,
      hr3,  bind_ok_eq, hx14_ok, bind_ok_eq,
      hr2,  bind_ok_eq, hx15_ok, bind_ok_eq,
      hr1,  bind_ok_eq, hx16_ok, bind_ok_eq,
      hr0,  bind_ok_eq]
    simp only [u64Shr_44, u64Shr_43, bind_ok_eq, result_bind_pure]
    simpa only [writeFe3Limbs] using hw
  · have hev : evalBytes17 bs =
        0 + (bs ⟨0, by decide⟩).toNat * 2 ^ (8 * 0) + (bs ⟨1, by decide⟩).toNat * 2 ^ (8 * 1) +
        (bs ⟨2, by decide⟩).toNat * 2 ^ (8 * 2) + (bs ⟨3, by decide⟩).toNat * 2 ^ (8 * 3) +
        (bs ⟨4, by decide⟩).toNat * 2 ^ (8 * 4) + (bs ⟨5, by decide⟩).toNat * 2 ^ (8 * 5) +
        (bs ⟨6, by decide⟩).toNat * 2 ^ (8 * 6) + (bs ⟨7, by decide⟩).toNat * 2 ^ (8 * 7) +
        (bs ⟨8, by decide⟩).toNat * 2 ^ (8 * 8) + (bs ⟨9, by decide⟩).toNat * 2 ^ (8 * 9) +
        (bs ⟨10, by decide⟩).toNat * 2 ^ (8 * 10) + (bs ⟨11, by decide⟩).toNat * 2 ^ (8 * 11) +
        (bs ⟨12, by decide⟩).toNat * 2 ^ (8 * 12) + (bs ⟨13, by decide⟩).toNat * 2 ^ (8 * 13) +
        (bs ⟨14, by decide⟩).toNat * 2 ^ (8 * 14) + (bs ⟨15, by decide⟩).toNat * 2 ^ (8 * 15) +
        (bs ⟨16, by decide⟩).toNat * 2 ^ (8 * 16) := by
      simp [evalBytes17, evalBytes17Aux]
    rw [hev]
    unfold eval4344
    rw [hL0.2.1, hL1.2.1, hL2.1, hL1.2.2.2.1, hL1.1, hL0.2.2.2.1, hL0.1]
    rw [poly_fb_recombine]
    simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.reduceAdd, Nat.reduceMul,
      Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.add_assoc]
    have h2 : (2 : Nat) * 2 ^ 87 = 2 ^ 88 := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    simp only [h2, x17]

/-! ## Hand-optimized `fe_from_bytes` in `field_poly1305/field.odin` -/

private theorem sliceLen_16 {s : OdinSlice U8} (hsz : s.size = 16) :
    sliceLen s = .ok (16 : I64) := by
  unfold sliceLen
  have hn : ¬ ((s.size : Int) > i64MaxInt) := by unfold i64MaxInt; omega
  rw [ite_eq_right (fun h => False.elim (hn h)), hsz]; rfl

private theorem sliceSub_0_16 {s : OdinSlice U8} (hsz : s.size = 16) :
    sliceSub s (0 : I64) (16 : I64) = .ok s := by
  unfold sliceSub
  have h1 : ¬ ((0 : I64).toInt < 0) := by decide
  have h2 : ¬ ((0 : I64).toInt > (16 : I64).toInt) := by decide
  have h3 : ¬ ((16 : I64).toInt.toNat > s.size) := by
    have : (16 : I64).toInt.toNat = 16 := by decide
    omega
  simp only [h1, h2, h3, ↓reduceIte]
  have h0 : (0 : I64).toInt.toNat = 0 := by decide
  have h16 : (16 : I64).toInt.toNat = 16 := by decide
  rw [h0, h16, ← hsz, Array.extract_eq_self_of_le (Nat.le_refl _)]

private theorem sliceSub_8_16 {s : OdinSlice U8} (hsz : s.size = 16) :
    sliceSub s (8 : I64) (16 : I64) = .ok (s.extract 8 16) := by
  unfold sliceSub
  have h1 : ¬ ((8 : I64).toInt < 0) := by decide
  have h2 : ¬ ((8 : I64).toInt > (16 : I64).toInt) := by decide
  have h3 : ¬ ((16 : I64).toInt.toNat > s.size) := by
    have : (16 : I64).toInt.toNat = 16 := by decide
    omega
  simp only [h1, h2, h3, ↓reduceIte]
  have h8 : (8 : I64).toInt.toNat = 8 := by decide
  have h16 : (16 : I64).toInt.toNat = 16 := by decide
  rw [h8, h16]

private theorem sliceLoadU64LE_zero {s : OdinSlice U8} (hsz : 8 ≤ s.size) :
    ∃ v : U64, sliceLoadU64LE s (0 : I64) = .ok v ∧
      v.toNat = (s[0]'(by omega)).toNat +
        (s[1]'(by omega)).toNat * 2 ^ 8 +
        (s[2]'(by omega)).toNat * 2 ^ 16 +
        (s[3]'(by omega)).toNat * 2 ^ 24 +
        (s[4]'(by omega)).toNat * 2 ^ 32 +
        (s[5]'(by omega)).toNat * 2 ^ 40 +
        (s[6]'(by omega)).toNat * 2 ^ 48 +
        (s[7]'(by omega)).toNat * 2 ^ 56 := by
  unfold sliceLoadU64LE
  have hneg : ¬ ((0 : I64).toInt < 0) := by decide
  have h0 : (0 : I64).toInt.toNat = 0 := by decide
  simp only [hneg, ↓reduceIte, h0, Nat.zero_add, hsz, ↓reduceDIte]
  refine ⟨_, rfl, ?_⟩
  rw [UInt64.toNat_ofNat']
  have hb0 := (s[0]'(by omega)).toNat_lt
  have hb1 := (s[1]'(by omega)).toNat_lt
  have hb2 := (s[2]'(by omega)).toNat_lt
  have hb3 := (s[3]'(by omega)).toNat_lt
  have hb4 := (s[4]'(by omega)).toNat_lt
  have hb5 := (s[5]'(by omega)).toNat_lt
  have hb6 := (s[6]'(by omega)).toNat_lt
  have hb7 := (s[7]'(by omega)).toNat_lt
  exact Nat.mod_eq_of_lt (by omega)

private theorem fe_from_bytes_r1_lt (lo hi : Nat) (hlo : lo < 2 ^ 64) :
    lo / 2 ^ 44 + hi % 2 ^ 23 * 2 ^ 20 < 2 ^ 43 := by omega

private theorem fe_from_bytes_r2_le (hi a2 : Nat) (hhi : hi < 2 ^ 64) (ha2 : a2 ≤ 1) :
    hi / 2 ^ 23 + a2 * 2 ^ 41 ≤ 2 ^ 43 := by omega

private theorem fe_from_bytes_combine16
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Nat) :
    (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 + b4 * 2 ^ 32 + b5 * 2 ^ 40 + b6 * 2 ^ 48 + b7 * 2 ^ 56) +
    (b8 + b9 * 2 ^ 8 + b10 * 2 ^ 16 + b11 * 2 ^ 24 + b12 * 2 ^ 32 + b13 * 2 ^ 40 + b14 * 2 ^ 48 + b15 * 2 ^ 56) * 2 ^ 64 =
    0 + b0 * 2 ^ (8 * 0) + b1 * 2 ^ (8 * 1) + b2 * 2 ^ (8 * 2) + b3 * 2 ^ (8 * 3) +
      b4 * 2 ^ (8 * 4) + b5 * 2 ^ (8 * 5) + b6 * 2 ^ (8 * 6) + b7 * 2 ^ (8 * 7) +
      b8 * 2 ^ (8 * 8) + b9 * 2 ^ (8 * 9) + b10 * 2 ^ (8 * 10) + b11 * 2 ^ (8 * 11) +
      b12 * 2 ^ (8 * 12) + b13 * 2 ^ (8 * 13) + b14 * 2 ^ (8 * 14) + b15 * 2 ^ (8 * 15) := by
  simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.reduceAdd, Nat.reduceMul, Nat.pow_zero,
    Nat.mul_one, Nat.zero_add, Nat.add_assoc]

private theorem nat_div_44_lt20 (x : Nat) (hx : x < 2 ^ 64) : x / 2 ^ 44 < 2 ^ 20 := by omega
private theorem nat_div_23_lt41 (x : Nat) (hx : x < 2 ^ 64) : x / 2 ^ 23 < 2 ^ 41 := by omega
private theorem nat_div_23_lt43 (x : Nat) (hx : x < 2 ^ 64) : x / 2 ^ 23 < 2 ^ 43 := by omega
private theorem nat_bit_shl41_lt64 (x : Nat) (hx : x ≤ 1) : x * 2 ^ 41 < 2 ^ 64 := by omega

private theorem nat_r1_mod43 (lo hi : Nat) (hlo : lo < 2 ^ 64) :
    (lo / 2 ^ 44 + (hi % 2 ^ 44) * 2 ^ 20) % 2 ^ 43 =
      lo / 2 ^ 44 + (hi % 2 ^ 23) * 2 ^ 20 := by
  have h43 : (2 ^ 43 : Nat) = 2 ^ 23 * 2 ^ 20 := (Nat.pow_add 2 23 20).symm
  have hsplit : hi % 2 ^ 44 = (hi % 2 ^ 44 / 2 ^ 23) * 2 ^ 23 + hi % 2 ^ 23 := by
    have hdiv : hi % 2 ^ 44 % 2 ^ 23 = hi % 2 ^ 23 :=
      Nat.mod_mod_of_dvd hi (Nat.pow_dvd_pow 2 (by decide))
    have := Nat.div_add_mod (hi % 2 ^ 44) (2 ^ 23)
    rw [hdiv, Nat.mul_comm (2 ^ 23)] at this
    exact this.symm
  rw [hsplit, Nat.add_mul, Nat.mul_assoc, ← h43,
    Nat.add_comm (hi % 2 ^ 44 / 2 ^ 23 * 2 ^ 43) (hi % 2 ^ 23 * 2 ^ 20),
    ← Nat.add_assoc, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (fe_from_bytes_r1_lt lo hi hlo)

private theorem fb_r1_toNat (lo hi : U64) :
    (((lo >>> (44 : U64)) ||| (hi <<< (20 : U64))) &&& (8796093022207 : U64)).toNat =
      lo.toNat / 2 ^ 44 + (hi.toNat % 2 ^ 23) * 2 ^ 20 := by
  have hlo_shr : (lo >>> (44 : U64)).toNat = lo.toNat / 2 ^ 44 := u64_shr44 lo
  have hlo_shr_lt : (lo >>> (44 : U64)).toNat < 2 ^ 20 := by
    rw [hlo_shr]; exact nat_div_44_lt20 lo.toNat lo.toNat_lt
  have hhi_shl : (hi <<< (20 : U64)).toNat = (hi.toNat % 2 ^ 44) * 2 ^ 20 := by
    change (hi <<< UInt64.ofNat 20).toNat = _
    rw [u64_shl_nat hi 20 (by decide)]
    have hpow : (2 ^ 64 : Nat) = 2 ^ 44 * 2 ^ 20 := (Nat.pow_add 2 44 20).symm
    rw [hpow, Nat.mul_mod_mul_right]
  rw [u64_and_mask43, UInt64.toNat_or, hhi_shl, nat_lor_disjoint_pow _ _ 20 hlo_shr_lt, hlo_shr]
  exact nat_r1_mod43 lo.toNat hi.toNat lo.toNat_lt

private theorem fb_r2_toNat (hi : U64) (arg2 : U8) (hb2 : arg2.toNat ≤ 1) :
    (((hi >>> (23 : U64)) &&& (8796093022207 : U64)) ||| ((u8ToU64 arg2) <<< (41 : U64))).toNat =
      hi.toNat / 2 ^ 23 + arg2.toNat * 2 ^ 41 := by
  have hhibit : ((u8ToU64 arg2) <<< (41 : U64)).toNat = arg2.toNat * 2 ^ 41 := by
    change ((u8ToU64 arg2) <<< UInt64.ofNat 41).toNat = _
    rw [u64_shl_nat _ 41 (by decide), u8ToU64_toNat]
    exact Nat.mod_eq_of_lt (nat_bit_shl41_lt64 arg2.toNat hb2)
  have hhi_shr : ((hi >>> (23 : U64)) &&& (8796093022207 : U64)).toNat = hi.toNat / 2 ^ 23 := by
    rw [u64_and_mask43, u64_shr23]
    exact Nat.mod_eq_of_lt (nat_div_23_lt43 hi.toNat hi.toNat_lt)
  have hhi_shr_lt : ((hi >>> (23 : U64)) &&& (8796093022207 : U64)).toNat < 2 ^ 41 := by
    rw [hhi_shr]; exact nat_div_23_lt41 hi.toNat hi.toNat_lt
  rw [UInt64.toNat_or, hhibit, nat_lor_disjoint_pow _ _ 41 hhi_shr_lt, hhi_shr]

private theorem fb_eval_nat (lo hi a2 : Nat) :
    lo % 2 ^ 44 + (lo / 2 ^ 44 + hi % 2 ^ 23 * 2 ^ 20) * 2 ^ 44 +
        (hi / 2 ^ 23 + a2 * 2 ^ 41) * 2 ^ 87 =
      lo + hi * 2 ^ 64 + a2 * 2 ^ 128 := by
  have h64 : (2 ^ 20 : Nat) * 2 ^ 44 = 2 ^ 64 := (Nat.pow_add 2 20 44).symm
  have h87 : (2 ^ 23 : Nat) * 2 ^ 64 = 2 ^ 87 := (Nat.pow_add 2 23 64).symm
  have h128 : (2 ^ 41 : Nat) * 2 ^ 87 = 2 ^ 128 := (Nat.pow_add 2 41 87).symm
  have hlo_rec : lo % 2 ^ 44 + (lo / 2 ^ 44) * 2 ^ 44 = lo := by
    rw [Nat.add_comm, Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hhi_rec : hi % 2 ^ 23 + (hi / 2 ^ 23) * 2 ^ 23 = hi := by
    rw [Nat.add_comm, Nat.mul_comm]; exact Nat.div_add_mod _ _
  calc
    lo % 2 ^ 44 + (lo / 2 ^ 44 + hi % 2 ^ 23 * 2 ^ 20) * 2 ^ 44 +
        (hi / 2 ^ 23 + a2 * 2 ^ 41) * 2 ^ 87
      = (lo % 2 ^ 44 + lo / 2 ^ 44 * 2 ^ 44) +
        (hi % 2 ^ 23 * 2 ^ 64 + hi / 2 ^ 23 * 2 ^ 87) + a2 * 2 ^ 128 := by
        simp only [Nat.add_mul, Nat.mul_assoc, h64, h128, Nat.add_assoc]
    _ = lo + (hi % 2 ^ 23 + hi / 2 ^ 23 * 2 ^ 23) * 2 ^ 64 + a2 * 2 ^ 128 := by
        rw [hlo_rec, Nat.add_mul, Nat.mul_assoc, h87]
    _ = lo + hi * 2 ^ 64 + a2 * 2 ^ 128 := by rw [hhi_rec]

private theorem fb_combine_spec (lo hi r0 r1 r2 : U64) (arg2 : U8)
    (hb2 : arg2.toNat ≤ 1)
    (hr0 : r0.toNat = lo.toNat % 2 ^ 44)
    (hr1 : r1.toNat = lo.toNat / 2 ^ 44 + (hi.toNat % 2 ^ 23) * 2 ^ 20)
    (hr2 : r2.toNat = hi.toNat / 2 ^ 23 + arg2.toNat * 2 ^ 41) :
    TightOut4344 r0 r1 r2 ∧
    eval4344 r0 r1 r2 = lo.toNat + hi.toNat * 2 ^ 64 + arg2.toNat * 2 ^ 128 := by
  refine ⟨⟨by rw [hr0]; exact Nat.mod_lt _ (Nat.two_pow_pos 44),
    by rw [hr1]; exact fe_from_bytes_r1_lt lo.toNat hi.toNat lo.toNat_lt,
    by rw [hr2]; exact fe_from_bytes_r2_le hi.toNat arg2.toNat hi.toNat_lt hb2⟩, ?_⟩
  unfold eval4344
  rw [hr0, hr1, hr2]
  exact fb_eval_nat lo.toNat hi.toNat arg2.toNat

theorem fe_from_bytes_spec (h : SepHeap) (out1 : Ptr) (arg1 : OdinSlice U8) (arg2 : U8)
    (hout : fe3Alloc h out1) (hsz : arg1.size = 16) (hb2 : arg2.toNat ≤ 1) :
    ∃ h', fe_from_bytes h out1 arg1 arg2 = .ok h' ∧
      fe3Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2, fe3At h' out1 r0 r1 r2 ∧
        TightOut4344 r0 r1 r2 ∧
        eval4344 r0 r1 r2 = evalSlice16 arg1 + arg2.toNat * 2 ^ 128 := by
  have hslen := sliceLen_16 hsz
  have hsub0 := sliceSub_0_16 hsz
  have hsub8 := sliceSub_8_16 hsz
  obtain ⟨lo, hlo_ok, hlo_val⟩ := sliceLoadU64LE_zero (s := arg1) (by omega)
  have hex_sz : (arg1.extract 8 16).size = 8 := by simp [hsz]
  obtain ⟨hi, hhi_ok, hhi_val⟩ := sliceLoadU64LE_zero (s := arg1.extract 8 16) (by omega)
  simp only [Array.getElem_extract, Nat.reduceAdd] at hhi_val
  obtain ⟨r0, hr0_def⟩ : ∃ v, v = lo &&& (17592186044415 : U64) := ⟨_, rfl⟩
  obtain ⟨r1, hr1_def⟩ : ∃ v, v = ((lo >>> (44 : U64)) ||| (hi <<< (20 : U64))) &&& (8796093022207 : U64) := ⟨_, rfl⟩
  obtain ⟨r2, hr2_def⟩ : ∃ v, v = ((hi >>> (23 : U64)) &&& (8796093022207 : U64)) ||| ((u8ToU64 arg2) <<< (41 : U64)) := ⟨_, rfl⟩
  have hlimbs := fb_combine_spec lo hi r0 r1 r2 arg2 hb2
    (by rw [hr0_def]; exact u64_and_mask44 lo)
    (by rw [hr1_def]; exact fb_r1_toNat lo hi)
    (by rw [hr2_def]; exact fb_r2_toNat hi arg2 hb2)
  obtain ⟨h', hw, halloc', hat', hfr⟩ := writeFe3Limbs_spec hout r0 r1 r2
  refine ⟨h', ?_, halloc', hfr, r0, r1, r2, hat', hlimbs.1, ?_⟩
  · unfold fe_from_bytes
    simp only [hslen, hsub0, hsub8, hlo_ok, hhi_ok, u64Shl_41, u64Shr_44, u64Shl_20, u64Shr_23,
      bind_ok_eq, result_bind_pure, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← hr0_def, ← hr1_def, ← hr2_def]
    simpa only [writeFe3Limbs] using hw
  · have hev : evalSlice16 arg1 =
        0 + (arg1[0]'(by omega)).toNat * 2 ^ (8 * 0) + (arg1[1]'(by omega)).toNat * 2 ^ (8 * 1) +
        (arg1[2]'(by omega)).toNat * 2 ^ (8 * 2) + (arg1[3]'(by omega)).toNat * 2 ^ (8 * 3) +
        (arg1[4]'(by omega)).toNat * 2 ^ (8 * 4) + (arg1[5]'(by omega)).toNat * 2 ^ (8 * 5) +
        (arg1[6]'(by omega)).toNat * 2 ^ (8 * 6) + (arg1[7]'(by omega)).toNat * 2 ^ (8 * 7) +
        (arg1[8]'(by omega)).toNat * 2 ^ (8 * 8) + (arg1[9]'(by omega)).toNat * 2 ^ (8 * 9) +
        (arg1[10]'(by omega)).toNat * 2 ^ (8 * 10) + (arg1[11]'(by omega)).toNat * 2 ^ (8 * 11) +
        (arg1[12]'(by omega)).toNat * 2 ^ (8 * 12) + (arg1[13]'(by omega)).toNat * 2 ^ (8 * 13) +
        (arg1[14]'(by omega)).toNat * 2 ^ (8 * 14) + (arg1[15]'(by omega)).toNat * 2 ^ (8 * 15) := by
      simp [evalSlice16, evalSlice16Aux, hsz]
    rw [hev, hlimbs.2, hlo_val, hhi_val, fe_from_bytes_combine16]

/-! ## End-to-end Poly1305 block accumulation and RFC 8439 §2.5.2 MAC vector -/

theorem poly1305_block_step_spec (h : SepHeap) (accP rP nP : Ptr)
    (a0 a1 a2 r0 r1 r2 : U64) (blk : OdinSlice U8) (hibit : U8)
    (hsepAN : accP.alloc ≠ nP.alloc) (hsepAR : accP.alloc ≠ rP.alloc) (hsepNR : nP.alloc ≠ rP.alloc)
    (haAlloc : fe3Alloc h accP) (hrAlloc : fe3Alloc h rP) (hnAlloc : fe3Alloc h nP)
    (haAt : fe3At h accP a0 a1 a2) (hrAt : fe3At h rP r0 r1 r2)
    (haB : TightOut4344 a0 a1 a2) (hrB : TightOut4344 r0 r1 r2)
    (hsz : blk.size = 16) (hhb : hibit.toNat ≤ 1) :
    ∃ h', poly1305BlockStep h accP rP nP blk hibit = .ok h' ∧
      fe3Alloc h' accP ∧ fe3Alloc h' rP ∧ fe3Alloc h' nP ∧
      fe3At h' rP r0 r1 r2 ∧
      (∀ k, k ≠ accP.alloc → k ≠ nP.alloc → h' k = h k) ∧
      ∃ a0' a1' a2', fe3At h' accP a0' a1' a2' ∧
        TightOut4344 a0' a1' a2' ∧
        eval4344 a0' a1' a2' % p1305 =
          ((eval4344 a0 a1 a2 + (evalSlice16 blk + hibit.toNat * 2 ^ 128)) *
            eval4344 r0 r1 r2) % p1305 := by
  rcases haB with ⟨haB0, haB1, haB2⟩
  rcases hrB with ⟨hrB0, hrB1, hrB2⟩
  obtain ⟨h1, hfb, hnAlloc1, hfr1, n0, n1, n2, hnAt1, ⟨hnB0, hnB1, hnB2⟩, hnVal⟩ :=
    fe_from_bytes_spec h nP blk hibit hnAlloc hsz hhb
  have haAlloc1 := fe3Alloc_of_frame haAlloc (hfr1 accP.alloc hsepAN)
  have hrAlloc1 := fe3Alloc_of_frame hrAlloc (hfr1 rP.alloc hsepNR.symm)
  have haAt1 := fe3At_of_frame haAt (hfr1 accP.alloc hsepAN)
  have hrAt1 := fe3At_of_frame hrAt (hfr1 rP.alloc hsepNR.symm)
  have haTB : TightBound4344 a0 a1 a2 := ⟨by omega, by omega, by omega⟩
  have hnTB : TightBound4344 n0 n1 n2 := ⟨by omega, by omega, by omega⟩
  obtain ⟨h2, hadd, haAlloc2, hfr2, s0, s1, s2, hsAt2, hsB, hsVal⟩ :=
    fe_add_spec h1 accP accP nP a0 a1 a2 n0 n1 n2 haAlloc1 haAt1 hnAt1 haTB hnTB
  have hrAlloc2 := fe3Alloc_of_frame hrAlloc1 (hfr2 rP.alloc hsepAR.symm)
  have hnAlloc2 := fe3Alloc_of_frame hnAlloc1 (hfr2 nP.alloc hsepAN.symm)
  have hrAt2 := fe3At_of_frame hrAt1 (hfr2 rP.alloc hsepAR.symm)
  have hrLB : LooseBound4344 r0 r1 r2 := ⟨by omega, by omega, by omega⟩
  obtain ⟨h3, hmul, haAlloc3, hfr3, a0', a1', a2', haAt3, haB', haVal⟩ :=
    fe_carry_mul_spec h2 accP accP rP s0 s1 s2 r0 r1 r2 haAlloc2 hsAt2 hrAt2 hsB hrLB
  have hrAlloc3 := fe3Alloc_of_frame hrAlloc2 (hfr3 rP.alloc hsepAR.symm)
  have hnAlloc3 := fe3Alloc_of_frame hnAlloc2 (hfr3 nP.alloc hsepAN.symm)
  have hrAt3 := fe3At_of_frame hrAt2 (hfr3 rP.alloc hsepAR.symm)
  refine ⟨h3, ?_, haAlloc3, hrAlloc3, hnAlloc3, hrAt3, ?_, a0', a1', a2', haAt3, haB', ?_⟩
  · unfold poly1305BlockStep fe_relax_cast
    simp only [hfb, bind_ok_eq]
    change (Result.ok accP >>= fun aRelax =>
      fe_add h1 aRelax accP nP >>= fun h2 =>
      Result.ok accP >>= fun aRelax2 =>
      Result.ok rP >>= fun rRelax =>
      fe_carry_mul h2 accP aRelax2 rRelax) = .ok h3
    simp only [bind_ok_eq, hadd, hmul]
  · intro k hka hkn
    rw [hfr3 k hka, hfr2 k hka, hfr1 k hkn]
  · rw [haVal, hsVal, hnVal]

/-- Full RFC 8439 §2.5.2 Poly1305 test vector (`"Cryptographic Forum Research Group"` ->
    `a8:06:1d:c1:30:51:36:c6:c2:2b:8b:af:0c:01:27:a9`) executed end-to-end through the
    captured unmodified Odin `core:crypto/_fiat/field_poly1305` procedures. -/
theorem poly1305_rfc8439_vector_spec (h : SepHeap) (accP rP nP outP : Ptr)
    (hAN : accP.alloc ≠ nP.alloc) (hAR : accP.alloc ≠ rP.alloc) (hNR : nP.alloc ≠ rP.alloc)
    (hAO : accP.alloc ≠ outP.alloc) (hRO : rP.alloc ≠ outP.alloc) (hNO : nP.alloc ≠ outP.alloc)
    (haAlloc : fe3Alloc h accP) (hrAlloc : fe3Alloc h rP)
    (hnAlloc : fe3Alloc h nP) (hoAlloc : bytes32Alloc h outP) :
    ∃ h', (do
        let h1 ← fe_zero h accP
        let h2 ← fe_from_bytes h1 rP rfc8439RBytes (0 : U8)
        let h3 ← poly1305BlockStep h2 accP rP nP rfc8439Block0 (1 : U8)
        let h4 ← poly1305BlockStep h3 accP rP nP rfc8439Block1 (1 : U8)
        let h5 ← poly1305BlockStep h4 accP rP nP rfc8439Block2 (0 : U8)
        fe_to_bytes h5 outP accP) = .ok h' ∧
      ∃ bs : Fin 17 → U8, bytes17At h' outP bs ∧
        (evalBytes17 bs + rfc8439S) % 2 ^ 128 = rfc8439ExpectedTag := by
  obtain ⟨h1, hz, haAlloc1, hfr1, haAt1, haB1, haVal1⟩ := fe_zero_spec h accP haAlloc
  have hrAlloc1 := fe3Alloc_of_frame hrAlloc (hfr1 rP.alloc hAR.symm)
  have hnAlloc1 := fe3Alloc_of_frame hnAlloc (hfr1 nP.alloc hAN.symm)
  have hoAlloc1 := bytes32Alloc_of_frame hoAlloc (hfr1 outP.alloc hAO.symm)
  obtain ⟨h2, hrfb, hrAlloc2, hfr2, r0, r1, r2, hrAt2, hrB2, hrVal2⟩ :=
    fe_from_bytes_spec h1 rP rfc8439RBytes (0 : U8) hrAlloc1 (by decide) (by decide)
  have haAlloc2 := fe3Alloc_of_frame haAlloc1 (hfr2 accP.alloc hAR)
  have hnAlloc2 := fe3Alloc_of_frame hnAlloc1 (hfr2 nP.alloc hNR)
  have hoAlloc2 := bytes32Alloc_of_frame hoAlloc1 (hfr2 outP.alloc hRO.symm)
  have haAt2 := fe3At_of_frame haAt1 (hfr2 accP.alloc hAR)
  obtain ⟨h3, hs1, haAlloc3, hrAlloc3, hnAlloc3, hrAt3, hfr3, a0_1, a1_1, a2_1, haAt3, haB3, haVal3⟩ :=
    poly1305_block_step_spec h2 accP rP nP 0 0 0 r0 r1 r2 rfc8439Block0 (1 : U8)
      hAN hAR hNR haAlloc2 hrAlloc2 hnAlloc2 haAt2 hrAt2 haB1 hrB2 (by decide) (by decide)
  have hoAlloc3 := bytes32Alloc_of_frame hoAlloc2 (hfr3 outP.alloc hAO.symm hNO.symm)
  obtain ⟨h4, hs2, haAlloc4, hrAlloc4, hnAlloc4, hrAt4, hfr4, a0_2, a1_2, a2_2, haAt4, haB4, haVal4⟩ :=
    poly1305_block_step_spec h3 accP rP nP a0_1 a1_1 a2_1 r0 r1 r2 rfc8439Block1 (1 : U8)
      hAN hAR hNR haAlloc3 hrAlloc3 hnAlloc3 haAt3 hrAt3 haB3 hrB2 (by decide) (by decide)
  have hoAlloc4 := bytes32Alloc_of_frame hoAlloc3 (hfr4 outP.alloc hAO.symm hNO.symm)
  obtain ⟨h5, hs3, haAlloc5, hrAlloc5, hnAlloc5, hrAt5, hfr5, a0_3, a1_3, a2_3, haAt5, haB5, haVal5⟩ :=
    poly1305_block_step_spec h4 accP rP nP a0_2 a1_2 a2_2 r0 r1 r2 rfc8439Block2 (0 : U8)
      hAN hAR hNR haAlloc4 hrAlloc4 hnAlloc4 haAt4 hrAt4 haB4 hrB2 (by decide) (by decide)
  have hoAlloc5 := bytes32Alloc_of_frame hoAlloc4 (hfr5 outP.alloc hAO.symm hNO.symm)
  obtain ⟨h6, htb, _, _, bs, hbs, hbytes⟩ :=
    fe_to_bytes_spec h5 outP accP a0_3 a1_3 a2_3 hoAlloc5 haAt5 haB5
  refine ⟨h6, ?_, bs, hbs, ?_⟩
  · simp only [hz, hrfb, hs1, hs2, hs3, htb, bind_ok_eq]
  · have hmod_step : ∀ a n r : Nat, ((a + n) * r) % p1305 = ((a % p1305 + n) * r) % p1305 := by
      intro a n r
      rw [Nat.mul_mod (a + n) r, Nat.add_mod a n, Nat.mul_mod (a % p1305 + n) r, Nat.add_mod (a % p1305) n, Nat.mod_mod]
    have hchain : evalBytes17 bs =
        ((((((0 + (evalSlice16 rfc8439Block0 + 1 * 2 ^ 128)) * (evalSlice16 rfc8439RBytes + 0 * 2 ^ 128)) % p1305) +
          (evalSlice16 rfc8439Block1 + 1 * 2 ^ 128)) * (evalSlice16 rfc8439RBytes + 0 * 2 ^ 128)) % p1305 +
          (evalSlice16 rfc8439Block2 + 0 * 2 ^ 128)) * (evalSlice16 rfc8439RBytes + 0 * 2 ^ 128) % p1305 := by
      rw [hbytes, haVal5, hmod_step, haVal4, hmod_step (eval4344 a0_1 a1_1 a2_1), haVal3, haVal1, hrVal2]
      rfl
    rw [hchain]
    decide

end CryptoVerified.Poly1305Proof
