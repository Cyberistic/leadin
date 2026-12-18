import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28DeltaCaptured
import TinyQueryVerified.Stage28DeltaSpec

open LeadinTrusted
open TinyQueryVerified.Stage28DeltaCaptured
open TinyQueryVerified.Stage28DeltaSpec

namespace TinyQueryVerified.Stage28DeltaProof

/-! ## Helper Arithmetic & Array Lemmas -/

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem i64MaxInt_toNat : i64MaxInt.toNat = 2 ^ 63 - 1 := by decide

private theorem int64_toInt_ofInt_nat {n : Nat} (hn : n ≤ i64MaxInt.toNat) :
    (Int64.ofInt (Int.ofNat n)).toInt = (n : Int) := by
  have hn' : n < 2 ^ 63 := by rw [i64MaxInt_toNat] at hn; omega
  exact Int64.toInt_ofInt_of_le (by change -(2 ^ 63 : Int) ≤ (n : Int); omega) (by change (n : Int) < 2 ^ 63; omega)

private theorem int64_add_ofNat {a b : Nat} (hab : a + b ≤ i64MaxInt.toNat) :
    Int64.ofInt (Int.ofNat a) + Int64.ofInt (Int.ofNat b) = Int64.ofInt (Int.ofNat (a + b)) := by
  apply Int64.toInt_inj.mp
  have ha := int64_toInt_ofInt_nat (n := a) (by omega)
  have hb := int64_toInt_ofInt_nat (n := b) (by omega)
  have hab' := int64_toInt_ofInt_nat hab
  rw [Int64.toInt_add, ha, hb, hab']
  have hab'' : a + b < 2 ^ 63 := by rw [i64MaxInt_toNat] at hab; omega
  have hsum : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by omega
  rw [hsum]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem sliceLen_of_le {α : Type} (s : Array α) (hs : s.size ≤ i64MaxInt.toNat) :
    sliceLen s = .ok (Int64.ofInt (Int.ofNat s.size)) := by
  unfold sliceLen
  have h : ¬ ((s.size : Int) > i64MaxInt) := by
    have : i64MaxInt = ((2 ^ 63 - 1 : Nat) : Int) := by decide
    rw [i64MaxInt_toNat] at hs; omega
  simp [h]

private theorem i64Rem_pos {a b : Nat} (ha : a ≤ i64MaxInt.toNat) (hb0 : 0 < b) (hb : b ≤ i64MaxInt.toNat) :
    i64Rem (Int64.ofInt (Int.ofNat a)) (Int64.ofInt (Int.ofNat b)) = .ok (Int64.ofInt (Int.ofNat (a % b))) := by
  unfold i64Rem
  have ha' := int64_toInt_ofInt_nat ha
  have hb' := int64_toInt_ofInt_nat hb
  have hne : (Int64.ofInt (Int.ofNat b) == (0 : I64)) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    have := congrArg Int64.toInt heq
    rw [hb'] at this
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  have hnotmin : (Int64.ofInt (Int.ofNat a) == Int64.ofInt i64MinInt && Int64.ofInt (Int.ofNat b) == (-1 : I64)) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    right
    intro heq
    have := congrArg Int64.toInt heq
    rw [hb'] at this
    have hm1 : (-1 : I64).toInt = -1 := by decide
    omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, ha', hb']
  rfl

private theorem i64Div_pos {a b : Nat} (ha : a ≤ i64MaxInt.toNat) (hb0 : 0 < b) (hb : b ≤ i64MaxInt.toNat) :
    i64Div (Int64.ofInt (Int.ofNat a)) (Int64.ofInt (Int.ofNat b)) = .ok (Int64.ofInt (Int.ofNat (a / b))) := by
  unfold i64Div
  have ha' := int64_toInt_ofInt_nat ha
  have hb' := int64_toInt_ofInt_nat hb
  have hne : (Int64.ofInt (Int.ofNat b) == (0 : I64)) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    have := congrArg Int64.toInt heq
    rw [hb'] at this
    have h0 : (0 : I64).toInt = 0 := rfl
    omega
  have hnotmin : (Int64.ofInt (Int.ofNat a) == Int64.ofInt i64MinInt && Int64.ofInt (Int.ofNat b) == (-1 : I64)) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    right
    intro heq
    have := congrArg Int64.toInt heq
    rw [hb'] at this
    have hm1 : (-1 : I64).toInt = -1 := by decide
    omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, ha', hb']
  rfl

private theorem sliceGet_ofNat {α : Type} (s : Array α) {k : Nat} (hk : k < s.size) (hmax : k ≤ i64MaxInt.toNat) :
    sliceGet s (Int64.ofInt (Int.ofNat k)) = .ok (s[k]'hk) := by
  unfold sliceGet
  have hk' := int64_toInt_ofInt_nat hmax
  have hnn : ¬ ((k : Int) < 0) := by omega
  simp only [hk', hnn, Int.toNat_natCast, hk, ↓reduceDIte]

private theorem sliceSet_ofNat {α : Type} (s : Array α) {k : Nat} (v : α) (hk : k < s.size) (hmax : k ≤ i64MaxInt.toNat) :
    sliceSet s (Int64.ofInt (Int.ofNat k)) v = .ok (s.set k v hk) := by
  unfold sliceSet
  have hk' := int64_toInt_ofInt_nat hmax
  have hnn : ¬ ((k : Int) < 0) := by omega
  simp only [hk', hnn, ↓reduceIte, Int.toNat_natCast, hk, ↓reduceDIte]

private theorem sliceSub_ofNat {α : Type} (s : Array α) {lo hi : Nat}
    (hle : lo ≤ hi) (hhi : hi ≤ s.size) (hmax : hi ≤ i64MaxInt.toNat) :
    sliceSub s (Int64.ofInt (Int.ofNat lo)) (Int64.ofInt (Int.ofNat hi)) = .ok (s.extract lo hi) := by
  unfold sliceSub
  have hlo' := int64_toInt_ofInt_nat (n := lo) (by omega)
  have hhi' := int64_toInt_ofInt_nat hmax
  have h1 : ¬ ((lo : Int) < 0) := by omega
  have h2 : ¬ ((lo : Int) > (hi : Int)) := by omega
  have h3 : ¬ (hi > s.size) := by omega
  simp only [hlo', hhi', h1, h2, ↓reduceIte, Int.toNat_natCast, h3]

private theorem int64_mul_ofNat {a b : Nat} (hab : a * b ≤ i64MaxInt.toNat) :
    Int64.ofInt (Int.ofNat a) * Int64.ofInt (Int.ofNat b) = Int64.ofInt (Int.ofNat (a * b)) := by
  by_cases hb0 : b = 0
  · subst hb0; simp
  · by_cases ha0 : a = 0
    · subst ha0; simp
    · have ha : a ≤ i64MaxInt.toNat := Nat.le_trans (Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb0)) hab
      have hb : b ≤ i64MaxInt.toNat := Nat.le_trans (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha0)) hab
      apply Int64.toInt_inj.mp
      rw [Int64.toInt_mul, int64_toInt_ofInt_nat ha, int64_toInt_ofInt_nat hb, int64_toInt_ofInt_nat hab]
      have hab'' : a * b < 2 ^ 63 := by rw [i64MaxInt_toNat] at hab; omega
      have hmul : (a : Int) * (b : Int) = ((a * b : Nat) : Int) := by omega
      rw [hmul]
      exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int64_lt_iff_ofNat {a b : Nat} (ha : a ≤ i64MaxInt.toNat) (hb : b ≤ i64MaxInt.toNat) :
    (Int64.ofInt (Int.ofNat a) < Int64.ofInt (Int.ofNat b)) ↔ a < b := by
  rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat ha, int64_toInt_ofInt_nat hb]
  exact Int.ofNat_lt

/-! ## Pure Z85 Alphabet & Base-85 Bijection Lemmas -/

private theorem z85Alpha_size : z85Alpha.size = 85 := rfl

private def z85AlphaInverseOk : Nat → Bool
  | 0 => true
  | k + 1 =>
    (z85DigitOfByte (z85AlphaAt k) == some k) && z85AlphaInverseOk k

private theorem z85AlphaInverseOk_85 : z85AlphaInverseOk 85 = true := by rfl

private theorem z85AlphaInverseOk_sound : ∀ n d, z85AlphaInverseOk n = true → d < n →
    z85DigitOfByte (z85AlphaAt d) = some d
  | 0, _, _, hd => by omega
  | k + 1, d, h, hd => by
    simp only [z85AlphaInverseOk, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
    · exact z85AlphaInverseOk_sound k d h.2 hlt
    · exact h.1

private theorem z85_digit_alpha_inv {d : Nat} (hd : d < 85) :
    z85DigitOfByte (z85AlphaAt d) = some d :=
  z85AlphaInverseOk_sound 85 d z85AlphaInverseOk_85 hd

private theorem u32ToBE4_u32FromBE4 (b0 b1 b2 b3 : U8) :
    u32ToBE4List (u32FromBE4 b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  unfold u32ToBE4List u32FromBE4
  have hbit : ∀ (x : U8) (s : U32) (i : Nat), s.toNat < 32 → i < 32 →
      (x.toUInt32 <<< s).toBitVec.getLsbD i =
        (if s.toNat ≤ i ∧ i - s.toNat < 8 then x.toBitVec.getLsbD (i - s.toNat) else false) := by
    intro x s i hs hi
    rw [UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
    have hs' : (s.toBitVec % 32).toNat = s.toNat := by
      have h1 : s.toBitVec.toNat = s.toNat := rfl
      have h2 : (32 : BitVec 32).toNat = 32 := rfl
      rw [BitVec.toNat_umod, h1, h2, Nat.mod_eq_of_lt hs]
    rw [BitVec.shiftLeft_eq', hs', BitVec.getLsbD_shiftLeft]
    by_cases hsi : i < s.toNat
    · have hc : ¬ (s.toNat ≤ i ∧ i - s.toNat < 8) := by omega
      simp [hi, hsi, hc]
    · by_cases h8 : i - s.toNat < 8
      · have hc : s.toNat ≤ i ∧ i - s.toNat < 8 := by omega
        have hlt32 : i - s.toNat < 32 := by omega
        simp only [hi, hsi, ↓reduceIte, hc, BitVec.getLsbD_setWidth, hlt32, decide_true, decide_false,
          Bool.not_false, Bool.true_and, and_self]
      · have hc : ¬ (s.toNat ≤ i ∧ i - s.toNat < 8) := by omega
        have hge8 : 8 ≤ i - s.toNat := by omega
        simp only [hi, hsi, ↓reduceIte, hc, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ hge8,
          Bool.and_false]
  have hff8 : ∀ i : Nat, i < 8 → (0xFF : U32).toBitVec.getLsbD i = true := by
    intro i hi
    have hall : ∀ k : Fin 8, (0xFF : U32).toBitVec.getLsbD k.val = true := by decide
    exact hall ⟨i, hi⟩
  have h_extract : ∀ (k : U32) (hk : k.toNat < 32) (i : Nat) (hi : i < 8) (hik : i + k.toNat < 32),
      (((b0.toUInt32 <<< 24 ||| b1.toUInt32 <<< 16 ||| b2.toUInt32 <<< 8 ||| b3.toUInt32) >>> k) &&& 0xFF).toUInt8.toBitVec.getLsbD i =
      ((((b0.toUInt32 <<< (24 : U32)).toBitVec.getLsbD (i + k.toNat) ||
         (b1.toUInt32 <<< (16 : U32)).toBitVec.getLsbD (i + k.toNat)) ||
        (b2.toUInt32 <<< (8 : U32)).toBitVec.getLsbD (i + k.toNat)) ||
       (b3.toUInt32 <<< (0 : U32)).toBitVec.getLsbD (i + k.toNat)) := by
    intro k hk i hi hik
    have hk' : (k.toBitVec % 32).toNat = k.toNat := by
      have h1 : k.toBitVec.toNat = k.toNat := rfl
      have h2 : (32 : BitVec 32).toNat = 32 := rfl
      rw [BitVec.toNat_umod, h1, h2, Nat.mod_eq_of_lt hk]
    have hb3_0 : b3.toUInt32 <<< (0 : U32) = b3.toUInt32 := by
      apply UInt32.toBitVec_inj.mp; rw [UInt32.toBitVec_shiftLeft]
      have : ((0 : U32).toBitVec % 32) = 0 := by decide
      rw [this]; simp
    rw [hb3_0, UInt32.toBitVec_toUInt8, BitVec.getLsbD_setWidth,
        UInt32.toBitVec_and, BitVec.getLsbD_and,
        UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', hk',
        BitVec.getLsbD_ushiftRight, UInt32.toBitVec_or, BitVec.getLsbD_or,
        UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_or, BitVec.getLsbD_or,
        hff8 i hi]
    simp [hi, Bool.and_true, Nat.add_comm]
  have h24 : (24 : U32).toNat = 24 := rfl
  have h16 : (16 : U32).toNat = 16 := rfl
  have h8 : (8 : U32).toNat = 8 := rfl
  have h0n : (0 : U32).toNat = 0 := rfl
  have h0 : (((b0.toUInt32 <<< 24 ||| b1.toUInt32 <<< 16 ||| b2.toUInt32 <<< 8 ||| b3.toUInt32) >>> 24) &&& 0xFF).toUInt8 = b0 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [h_extract 24 (by omega) i hi (by omega), h24,
        hbit b0 24 (i + 24) (by omega) (by omega), hbit b1 16 (i + 24) (by omega) (by omega),
        hbit b2 8 (i + 24) (by omega) (by omega), hbit b3 0 (i + 24) (by omega) (by omega)]
    simp only [h24, h16, h8, h0n]
    have e1 : 24 ≤ i + 24 ∧ i + 24 - 24 < 8 := by omega
    have e2 : ¬ (16 ≤ i + 24 ∧ i + 24 - 16 < 8) := by omega
    have e3 : ¬ (8 ≤ i + 24 ∧ i + 24 - 8 < 8) := by omega
    have e4 : ¬ (0 ≤ i + 24 ∧ i + 24 - 0 < 8) := by omega
    simp only [e1, e2, e3, e4, ↓reduceIte, Bool.or_false, Nat.add_sub_cancel, hi, true_and]
  have h1 : (((b0.toUInt32 <<< 24 ||| b1.toUInt32 <<< 16 ||| b2.toUInt32 <<< 8 ||| b3.toUInt32) >>> 16) &&& 0xFF).toUInt8 = b1 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [h_extract 16 (by omega) i hi (by omega), h16,
        hbit b0 24 (i + 16) (by omega) (by omega), hbit b1 16 (i + 16) (by omega) (by omega),
        hbit b2 8 (i + 16) (by omega) (by omega), hbit b3 0 (i + 16) (by omega) (by omega)]
    simp only [h24, h16, h8, h0n]
    have e1 : ¬ (24 ≤ i + 16 ∧ i + 16 - 24 < 8) := by omega
    have e2 : 16 ≤ i + 16 ∧ i + 16 - 16 < 8 := by omega
    have e3 : ¬ (8 ≤ i + 16 ∧ i + 16 - 8 < 8) := by omega
    have e4 : ¬ (0 ≤ i + 16 ∧ i + 16 - 0 < 8) := by omega
    simp only [e1, e2, e3, e4, ↓reduceIte, Bool.false_or, Bool.or_false, Nat.add_sub_cancel, hi, true_and]
  have h2 : (((b0.toUInt32 <<< 24 ||| b1.toUInt32 <<< 16 ||| b2.toUInt32 <<< 8 ||| b3.toUInt32) >>> 8) &&& 0xFF).toUInt8 = b2 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [h_extract 8 (by omega) i hi (by omega), h8,
        hbit b0 24 (i + 8) (by omega) (by omega), hbit b1 16 (i + 8) (by omega) (by omega),
        hbit b2 8 (i + 8) (by omega) (by omega), hbit b3 0 (i + 8) (by omega) (by omega)]
    simp only [h24, h16, h8, h0n]
    have e1 : ¬ (24 ≤ i + 8 ∧ i + 8 - 24 < 8) := by omega
    have e2 : ¬ (16 ≤ i + 8 ∧ i + 8 - 16 < 8) := by omega
    have e3 : 8 ≤ i + 8 ∧ i + 8 - 8 < 8 := by omega
    have e4 : ¬ (0 ≤ i + 8 ∧ i + 8 - 0 < 8) := by omega
    simp only [e1, e2, e3, e4, ↓reduceIte, Bool.false_or, Bool.or_false, Nat.add_sub_cancel, hi, true_and]
  have h3 : ((b0.toUInt32 <<< 24 ||| b1.toUInt32 <<< 16 ||| b2.toUInt32 <<< 8 ||| b3.toUInt32) &&& 0xFF).toUInt8 = b3 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hshr0 : ∀ x : U32, x >>> (0 : U32) = x := by
      intro x; apply UInt32.toBitVec_inj.mp; rw [UInt32.toBitVec_shiftRight]
      have : ((0 : U32).toBitVec % 32) = 0 := by decide
      rw [this]; simp
    have hx := h_extract 0 (by omega) i hi (by omega)
    rw [hshr0, h0n] at hx
    rw [hx, hbit b0 24 (i + 0) (by omega) (by omega), hbit b1 16 (i + 0) (by omega) (by omega),
        hbit b2 8 (i + 0) (by omega) (by omega), hbit b3 0 (i + 0) (by omega) (by omega)]
    simp only [h24, h16, h8, h0n]
    have e1 : ¬ (24 ≤ i ∧ i - 24 < 8) := by omega
    have e2 : ¬ (16 ≤ i ∧ i - 16 < 8) := by omega
    have e3 : ¬ (8 ≤ i ∧ i - 8 < 8) := by omega
    have e4 : 0 ≤ i ∧ i - 0 < 8 := by omega
    simp only [Nat.add_zero, e1, e2, e3, e4, ↓reduceIte, Bool.false_or, Nat.sub_zero, hi, true_and]
  rw [h0, h1, h2, h3]

private theorem z85_base85_reconstruct (n : Nat) (hn : n < 2 ^ 32) :
    (((((n / 52200625) % 85) * 85 + (n / 614125) % 85) * 85 + (n / 7225) % 85) * 85 +
      (n / 85) % 85) * 85 + n % 85 = n := by
  have hlt_top : n < 85 * 52200625 := Nat.lt_of_lt_of_le hn (by decide)
  have hd4 : n / 52200625 < 85 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt_top)
  rw [Nat.mod_eq_of_lt hd4]
  have s1 : (n / 52200625) * 85 + (n / 614125) % 85 = n / 614125 := by
    have hdiv : n / 52200625 = (n / 614125) / 85 := by rw [Nat.div_div_eq_div_mul]
    rw [hdiv, Nat.mul_comm, Nat.div_add_mod]
  have s2 : (n / 614125) * 85 + (n / 7225) % 85 = n / 7225 := by
    have hdiv : n / 614125 = (n / 7225) / 85 := by rw [Nat.div_div_eq_div_mul]
    rw [hdiv, Nat.mul_comm, Nat.div_add_mod]
  have s3 : (n / 7225) * 85 + (n / 85) % 85 = n / 85 := by
    have hdiv : n / 7225 = (n / 85) / 85 := by rw [Nat.div_div_eq_div_mul]
    rw [hdiv, Nat.mul_comm, Nat.div_add_mod]
  have s4 : (n / 85) * 85 + n % 85 = n := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [s1, s2, s3, s4]

private theorem z85_word_roundtrip (v : U32) :
    let n := v.toNat
    z85DecodeChunk5
      (z85AlphaAt ((n / 52200625) % 85))
      (z85AlphaAt ((n / 614125) % 85))
      (z85AlphaAt ((n / 7225) % 85))
      (z85AlphaAt ((n / 85) % 85))
      (z85AlphaAt (n % 85)) = some (u32ToBE4List v) := by
  intro n
  unfold z85DecodeChunk5
  rw [z85_digit_alpha_inv (Nat.mod_lt _ (by decide)),
      z85_digit_alpha_inv (Nat.mod_lt _ (by decide)),
      z85_digit_alpha_inv (Nat.mod_lt _ (by decide)),
      z85_digit_alpha_inv (Nat.mod_lt _ (by decide)),
      z85_digit_alpha_inv (Nat.mod_lt _ (by decide))]
  have hn : n < 2 ^ 32 := v.toBitVec.isLt
  have hval := z85_base85_reconstruct n hn
  have hle : n ≤ 0xFFFFFFFF := Nat.le_of_lt_succ hn
  simp only [hval, hle, ↓reduceIte]
  have hv : UInt32.ofNat n = v := UInt32.ofNat_toNat
  rw [hv]

private theorem z85_chunk_roundtrip (b0 b1 b2 b3 : U8) :
    let v := u32FromBE4 b0 b1 b2 b3
    let n := v.toNat
    z85DecodeChunk5
      (z85AlphaAt ((n / 52200625) % 85))
      (z85AlphaAt ((n / 614125) % 85))
      (z85AlphaAt ((n / 7225) % 85))
      (z85AlphaAt ((n / 85) % 85))
      (z85AlphaAt (n % 85)) = some [b0, b1, b2, b3] := by
  dsimp only
  rw [z85_word_roundtrip (u32FromBE4 b0 b1 b2 b3), u32ToBE4_u32FromBE4]

private theorem z85_chunks_roundtrip : ∀ (bs : List U8), bs.length % 4 = 0 →
    z85DecodeChunksAux (z85EncodeChunksAux bs) = some bs
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | b0 :: b1 :: b2 :: b3 :: rest, h => by
    have hrest : rest.length % 4 = 0 := by simp at h; omega
    simp only [z85EncodeChunksAux, z85EncodeWordList, List.cons_append, List.nil_append, z85DecodeChunksAux]
    rw [z85_chunk_roundtrip b0 b1 b2 b3, z85_chunks_roundtrip rest hrest]
    rfl

private theorem z85_encode_chunks_len : ∀ (bs : List U8), bs.length % 4 = 0 →
    (z85EncodeChunksAux bs).length = (bs.length / 4) * 5
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | b0 :: b1 :: b2 :: b3 :: rest, h => by
    have hrest : rest.length % 4 = 0 := by simp at h; omega
    simp only [z85EncodeChunksAux, z85EncodeWordList, List.length_append, List.length_cons, List.length_nil]
    rw [z85_encode_chunks_len rest hrest]
    omega

private theorem z85EncodeWordList_length (v : U32) : (z85EncodeWordList v).length = 5 := rfl
private theorem z85EncodeWordList_get0 (v : U32) : (z85EncodeWordList v)[0]'(by rw [z85EncodeWordList_length]; omega) = z85AlphaAt ((v.toNat / 52200625) % 85) := rfl
private theorem z85EncodeWordList_get1 (v : U32) : (z85EncodeWordList v)[1]'(by rw [z85EncodeWordList_length]; omega) = z85AlphaAt ((v.toNat / 614125) % 85) := rfl
private theorem z85EncodeWordList_get2 (v : U32) : (z85EncodeWordList v)[2]'(by rw [z85EncodeWordList_length]; omega) = z85AlphaAt ((v.toNat / 7225) % 85) := rfl
private theorem z85EncodeWordList_get3 (v : U32) : (z85EncodeWordList v)[3]'(by rw [z85EncodeWordList_length]; omega) = z85AlphaAt ((v.toNat / 85) % 85) := rfl
private theorem z85EncodeWordList_get4 (v : U32) : (z85EncodeWordList v)[4]'(by rw [z85EncodeWordList_length]; omega) = z85AlphaAt (v.toNat % 85) := rfl

private theorem list_getElem_cons4 {α : Type} (a b c d : α) (rest : List α) {k : Nat} (hk : k + 4 < rest.length + 4) :
    (a :: b :: c :: d :: rest)[k + 4]'hk = rest[k]'(by omega) := rfl

private theorem z85_encode_chunks_getElem_aux : ∀ (c : Nat) (bs : List U8)
    (hmod : bs.length % 4 = 0) (hc : 4 * c + 3 < bs.length)
    (j : Nat) (hj : j < 5),
    (z85EncodeChunksAux bs)[5 * c + j]'(by have := z85_encode_chunks_len bs hmod; omega) =
      (z85EncodeWordList (u32FromBE4 (bs[4 * c]'(by omega)) (bs[4 * c + 1]'(by omega))
                                     (bs[4 * c + 2]'(by omega)) (bs[4 * c + 3]'(by omega))))[j]'(by rw [z85EncodeWordList_length]; exact hj) := by
  intro c
  induction c with
  | zero =>
    intro bs hmod hc j hj
    match bs with
    | [] => simp at hc
    | [_] => simp at hmod
    | [_, _] => simp at hmod
    | [_, _, _] => simp at hmod
    | b0 :: b1 :: b2 :: b3 :: rest =>
      simp only [z85EncodeChunksAux, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [List.getElem_append_left (by rw [z85EncodeWordList_length]; exact hj)]
  | succ c ih =>
    intro bs hmod hc j hj
    match bs with
    | [] => simp at hc
    | [_] => simp at hmod
    | [_, _] => simp at hmod
    | [_, _, _] => simp at hmod
    | b0 :: b1 :: b2 :: b3 :: rest =>
      have hrest : rest.length % 4 = 0 := by simp at hmod; omega
      have hc' : 4 * c + 3 < rest.length := by simp at hc; omega
      have hidx : 5 * (c + 1) + j = 5 + (5 * c + j) := by omega
      have hb0 : 4 * (c + 1) = (4 * c) + 4 := by omega
      have hb1 : 4 * (c + 1) + 1 = (4 * c + 1) + 4 := by omega
      have hb2 : 4 * (c + 1) + 2 = (4 * c + 2) + 4 := by omega
      have hb3 : 4 * (c + 1) + 3 = (4 * c + 3) + 4 := by omega
      simp only [z85EncodeChunksAux, hidx, hb0, hb1, hb2, hb3, list_getElem_cons4]
      rw [List.getElem_append_right (by rw [z85EncodeWordList_length]; omega)]
      simp only [z85EncodeWordList_length, Nat.add_sub_cancel_left]
      exact ih rest hrest hc' j hj

private theorem z85_encode_chunks_getElem (c : Nat) (bs : List U8)
    (hmod : bs.length % 4 = 0) (hc : 4 * c + 3 < bs.length) :
    let v := u32FromBE4 (bs[4 * c]'(by omega)) (bs[4 * c + 1]'(by omega))
                        (bs[4 * c + 2]'(by omega)) (bs[4 * c + 3]'(by omega))
    let enc := z85EncodeChunksAux bs
    let hlen : enc.length = (bs.length / 4) * 5 := z85_encode_chunks_len bs hmod
    enc[5 * c]'(by omega) = z85AlphaAt ((v.toNat / 52200625) % 85) ∧
    enc[5 * c + 1]'(by omega) = z85AlphaAt ((v.toNat / 614125) % 85) ∧
    enc[5 * c + 2]'(by omega) = z85AlphaAt ((v.toNat / 7225) % 85) ∧
    enc[5 * c + 3]'(by omega) = z85AlphaAt ((v.toNat / 85) % 85) ∧
    enc[5 * c + 4]'(by omega) = z85AlphaAt (v.toNat % 85) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := z85_encode_chunks_getElem_aux c bs hmod hc 0 (by omega)
    rw [z85EncodeWordList_get0] at h; simpa only [Nat.add_zero] using h
  · have h := z85_encode_chunks_getElem_aux c bs hmod hc 1 (by omega)
    rw [z85EncodeWordList_get1] at h; exact h
  · have h := z85_encode_chunks_getElem_aux c bs hmod hc 2 (by omega)
    rw [z85EncodeWordList_get2] at h; exact h
  · have h := z85_encode_chunks_getElem_aux c bs hmod hc 3 (by omega)
    rw [z85EncodeWordList_get3] at h; exact h
  · have h := z85_encode_chunks_getElem_aux c bs hmod hc 4 (by omega)
    rw [z85EncodeWordList_get4] at h; exact h

/-! ## `z85_encode` Exactness Proof -/

private theorem u32Rem_85 (v : U32) :
    u32Rem v (85 : U32) = .ok (UInt32.ofNat (v.toNat % 85)) := by
  unfold u32Rem
  have hne : ((85 : U32) == (0 : U32)) = false := by decide
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, UInt32.toNat_ofNat']
  have h85 : (85 : U32).toNat = 85 := rfl
  rw [h85, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by omega)) (by decide))]

private theorem u32Div_85 (v : U32) :
    u32Div v (85 : U32) = .ok (UInt32.ofNat (v.toNat / 85)) := by
  unfold u32Div
  have hne : ((85 : U32) == (0 : U32)) = false := by decide
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_div, UInt32.toNat_ofNat']
  have h85 : (85 : U32).toNat = 85 := rfl
  have hlt : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  rw [h85, Nat.mod_eq_of_lt (by omega)]

private theorem sliceGetU64_z85Alpha {d : Nat} (hd : d < 85) :
    sliceGetU64 z85Alpha (u32ToU64 (UInt32.ofNat d)) = .ok (z85AlphaAt d) := by
  unfold sliceGetU64 u32ToU64 z85AlphaAt
  have h1 : (UInt32.ofNat d).toUInt64.toNat = d := by
    have : d < 2 ^ 32 := by omega
    simp [UInt32.toUInt64, UInt32.toNat_ofNat, Nat.mod_eq_of_lt this]
  have hsz : z85Alpha.size = 85 := z85Alpha_size
  simp [h1, hsz, hd]

private theorem z85_encode_inner_step (f : Nat) (i oi : I64) (k : Nat) (hk : k ≤ 4)
    (out : OdinSlice U8) (v : U32)
    (hoi0 : 0 ≤ oi.toInt) (hoi : oi.toInt.toNat + k < out.size)
    (hoimax : oi.toInt.toNat + k ≤ i64MaxInt.toNat) :
    whileLoop (ρ := OdinString × OdinBool) (f + 1)
      (fun s : OdinString × I64 × I64 × I64 × OdinSlice U8 × U32 => do
        pure (s.2.2.1 >= (0 : I64)))
      (fun s : OdinString × I64 × I64 × I64 × OdinSlice U8 × U32 => do
        let d ← sliceGetU64 s.1 (u32ToU64 (← u32Rem s.2.2.2.2.2 (85 : U32)))
        let out' ← sliceSet s.2.2.2.2.1 (s.2.2.2.1 + s.2.2.1) d
        let v' ← u32Div s.2.2.2.2.2 (85 : U32)
        return LoopStep.cont (s.1, s.2.1, s.2.2.1 - (1 : I64), s.2.2.2.1, out', v'))
      (z85Alpha, i, Int64.ofInt (Int.ofNat k), oi, out, v)
    = whileLoop (ρ := OdinString × OdinBool) f
      (fun s : OdinString × I64 × I64 × I64 × OdinSlice U8 × U32 => do
        pure (s.2.2.1 >= (0 : I64)))
      (fun s : OdinString × I64 × I64 × I64 × OdinSlice U8 × U32 => do
        let d ← sliceGetU64 s.1 (u32ToU64 (← u32Rem s.2.2.2.2.2 (85 : U32)))
        let out' ← sliceSet s.2.2.2.2.1 (s.2.2.2.1 + s.2.2.1) d
        let v' ← u32Div s.2.2.2.2.2 (85 : U32)
        return LoopStep.cont (s.1, s.2.1, s.2.2.1 - (1 : I64), s.2.2.2.1, out', v'))
      (z85Alpha, i, Int64.ofInt (Int.ofNat k) - (1 : I64), oi,
       out.set (oi.toInt.toNat + k) (z85AlphaAt (v.toNat % 85)) hoi,
       UInt32.ofNat (v.toNat / 85)) := by
  have hge : decide (Int64.ofInt (Int.ofNat k) >= (0 : I64)) = true := by
    rw [decide_eq_true_iff]
    show (0 : I64) ≤ Int64.ofInt (Int.ofNat k)
    rw [Int64.le_iff_toInt_le, int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)]
    have : (0 : I64).toInt = 0 := rfl; omega
  have hoi_eq : oi = Int64.ofInt (Int.ofNat oi.toInt.toNat) := by
    apply Int64.toInt_inj.mp
    rw [int64_toInt_ofInt_nat (by omega)]
    omega
  have hadd : oi + Int64.ofInt (Int.ofNat k) = Int64.ofInt (Int.ofNat (oi.toInt.toNat + k)) := by
    conv => lhs; rw [hoi_eq]
    exact int64_add_ofNat hoimax
  rw [whileLoop]
  simp only [result_pure, result_bind_ok, hge, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [u32Rem_85, result_bind_ok, sliceGetU64_z85Alpha (Nat.mod_lt _ (by omega)), result_bind_ok,
      hadd, sliceSet_ofNat out _ hoi hoimax, result_bind_ok, u32Div_85, result_bind_ok]
  simp only [result_pure, result_bind_ok]

private theorem whileLoop_stop {σ ρ : Type} (f : Nat) (cond : σ → Result Bool)
    (body : σ → Result (LoopStep σ ρ)) (s : σ) (h : cond s = .ok false) :
    whileLoop (f + 1) cond body s = .ok (.done s) := by
  rw [whileLoop, h]; rfl

private theorem z85_encode_inner_loop :
    ∀ (rem : Nat) (hrem : rem ≤ 5) (fuel : Nat) (hfuel : rem + 1 ≤ fuel)
      (i oi : I64) (out : OdinSlice U8) (v : U32)
      (hoi0 : 0 ≤ oi.toInt) (hoi : oi.toInt.toNat + rem ≤ out.size)
      (hoimax : oi.toInt.toNat + 4 ≤ i64MaxInt.toNat),
      ∃ (out' : OdinSlice U8) (hsz' : out'.size = out.size) (v' : U32),
        whileLoop (ρ := OdinString × OdinBool) fuel
          (fun s : OdinString × I64 × I64 × I64 × OdinSlice U8 × U32 => do
            pure (s.2.2.1 >= (0 : I64)))
          (fun s : OdinString × I64 × I64 × I64 × OdinSlice U8 × U32 => do
            let d ← sliceGetU64 s.1 (u32ToU64 (← u32Rem s.2.2.2.2.2 (85 : U32)))
            let out' ← sliceSet s.2.2.2.2.1 (s.2.2.2.1 + s.2.2.1) d
            let v' ← u32Div s.2.2.2.2.2 (85 : U32)
            return LoopStep.cont (s.1, s.2.1, s.2.2.1 - (1 : I64), s.2.2.2.1, out', v'))
          (z85Alpha, i, Int64.ofInt ((rem : Int) - 1), oi, out, v)
        = .ok (.done (z85Alpha, i, (-1 : I64), oi, out', v')) ∧
        (∀ j (hj : j < oi.toInt.toNat), out'[j]'(by omega) = out[j]'(by omega)) ∧
        (∀ j (hj1 : oi.toInt.toNat + rem ≤ j) (hj2 : j < out.size), out'[j]'(by omega) = out[j]'hj2) ∧
        (∀ d (hd : d < rem),
          out'[oi.toInt.toNat + d]'(by omega) = z85AlphaAt ((v.toNat / 85 ^ (rem - 1 - d)) % 85)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ fuel hfuel i oi out v hoi0 hoi hoimax
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hm1_ti : (-1 : I64).toInt = -1 := by
      have h1 : (1 : I64).toInt = 1 := rfl
      rw [Int64.toInt_neg, h1]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hm1 : Int64.ofInt ((0 : Nat) - 1) = (-1 : I64) := by
      apply Int64.toInt_inj.mp
      rw [hm1_ti, Int64.toInt_ofInt_of_le (by omega) (by omega)]
      omega
    have hgem1 : decide ((-1 : I64) >= (0 : I64)) = false := by
      rw [decide_eq_false_iff_not]
      intro h
      have h' : (0 : I64) ≤ (-1 : I64) := h
      rw [Int64.le_iff_toInt_le, hm1_ti] at h'
      have h0 : (0 : I64).toInt = 0 := rfl
      omega
    refine ⟨out, rfl, v, ?_, fun _ _ => rfl, fun _ _ _ => rfl, fun d hd => by omega⟩
    rw [hm1]
    exact whileLoop_stop f _ _ _ (congrArg Result.ok hgem1)
  | succ r ih =>
    intro hrem fuel hfuel i oi out v hoi0 hoi hoimax
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hidx_eq : Int64.ofInt (((r + 1 : Nat) : Int) - 1) = Int64.ofInt (Int.ofNat r) := by
      congr 1; change ((r + 1 : Nat) : Int) - 1 = (r : Int); omega
    have hsub : Int64.ofInt (Int.ofNat r) - (1 : I64) = Int64.ofInt ((r : Int) - 1) := by
      apply Int64.toInt_inj.mp
      rw [Int64.toInt_sub, int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)]
      have h1 : (1 : I64).toInt = 1 := rfl
      have hr : (Int64.ofInt ((r : Int) - 1)).toInt = (r : Int) - 1 :=
        Int64.toInt_ofInt_of_le (by omega) (by omega)
      rw [h1, hr]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    let out1 := out.set (oi.toInt.toNat + r) (z85AlphaAt (v.toNat % 85)) (by omega)
    have hsz1 : out1.size = out.size := Array.size_set ..
    have hstep := z85_encode_inner_step f i oi r (by omega) out v hoi0 (by omega) (by omega)
    rw [hsub] at hstep
    obtain ⟨out', hsz', v', hloop', hprev', hafter', hdig'⟩ :=
      ih (by omega) f (by omega) i oi out1 (UInt32.ofNat (v.toNat / 85)) hoi0 (by omega) hoimax
    have hvdiv : (UInt32.ofNat (v.toNat / 85)).toNat = v.toNat / 85 := by
      have : v.toNat < 2 ^ 32 := v.toBitVec.isLt
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine ⟨out', by omega, v', ?_, ?_, ?_, ?_⟩
    · rw [hidx_eq]; exact hstep.trans hloop'
    · intro j hj
      rw [hprev' j hj]; dsimp only [out1]
      rw [Array.getElem_set_ne]; omega
    · intro j hj1 hj2
      rw [hafter' j (by omega) (by omega)]; dsimp only [out1]
      rw [Array.getElem_set_ne]; omega
    · intro d hd
      by_cases hdr : d = r
      · subst hdr
        rw [hafter' (oi.toInt.toNat + d) (by omega) (by omega)]
        have hpow0 : d + 1 - 1 - d = 0 := by omega
        rw [hpow0]; simp only [Nat.pow_zero, Nat.div_one]
        dsimp only [out1]; rw [Array.getElem_set_self]
      · rw [hdig' d (by omega), hvdiv]
        have hpow : v.toNat / 85 / 85 ^ (r - 1 - d) = v.toNat / 85 ^ (r + 1 - 1 - d) := by
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
          congr 2; omega
        rw [hpow]

private theorem z85_encode_inner_5 (fuel : Nat) (hfuel : 6 ≤ fuel)
    (i oi : I64) (out : OdinSlice U8) (v : U32)
    (hoi0 : 0 ≤ oi.toInt) (hoi : oi.toInt.toNat + 5 ≤ out.size)
    (hoimax : oi.toInt.toNat + 4 ≤ i64MaxInt.toNat) :
    ∃ (out' : OdinSlice U8) (hsz' : out'.size = out.size) (v' : U32),
      whileLoop (ρ := OdinString × OdinBool) fuel
        (fun s : OdinString × I64 × I64 × I64 × OdinSlice U8 × U32 => do
          pure (s.2.2.1 >= (0 : I64)))
        (fun s : OdinString × I64 × I64 × I64 × OdinSlice U8 × U32 => do
          let d ← sliceGetU64 s.1 (u32ToU64 (← u32Rem s.2.2.2.2.2 (85 : U32)))
          let out' ← sliceSet s.2.2.2.2.1 (s.2.2.2.1 + s.2.2.1) d
          let v' ← u32Div s.2.2.2.2.2 (85 : U32)
          return LoopStep.cont (s.1, s.2.1, s.2.2.1 - (1 : I64), s.2.2.2.1, out', v'))
        (z85Alpha, i, (4 : I64), oi, out, v)
      = .ok (.done (z85Alpha, i, (-1 : I64), oi, out', v')) ∧
      (∀ j (hj : j < oi.toInt.toNat), out'[j]'(by omega) = out[j]'(by omega)) ∧
      out'[oi.toInt.toNat]'(by omega) = z85AlphaAt ((v.toNat / 52200625) % 85) ∧
      out'[oi.toInt.toNat + 1]'(by omega) = z85AlphaAt ((v.toNat / 614125) % 85) ∧
      out'[oi.toInt.toNat + 2]'(by omega) = z85AlphaAt ((v.toNat / 7225) % 85) ∧
      out'[oi.toInt.toNat + 3]'(by omega) = z85AlphaAt ((v.toNat / 85) % 85) ∧
      out'[oi.toInt.toNat + 4]'(by omega) = z85AlphaAt (v.toNat % 85) := by
  obtain ⟨out', hsz', v', hloop, hprev, _, hdig⟩ :=
    z85_encode_inner_loop 5 (Nat.le_refl 5) fuel hfuel i oi out v hoi0 hoi hoimax
  refine ⟨out', hsz', v', ?_, hprev, ?_, ?_, ?_, ?_, ?_⟩
  · exact hloop
  · simpa using hdig 0 (by omega)
  · simpa using hdig 1 (by omega)
  · simpa using hdig 2 (by omega)
  · simpa using hdig 3 (by omega)
  · simpa using hdig 4 (by omega)

private theorem loadU32BE_extract (src : OdinSlice U8) {pos : Nat} (hpos : pos + 4 ≤ src.size) :
    loadU32BE (src.extract pos src.size) =
      .ok (u32FromBE4 (src[pos]'(by omega)) (src[pos + 1]'(by omega))
                      (src[pos + 2]'(by omega)) (src[pos + 3]'(by omega))) := by
  unfold loadU32BE u32FromBE4
  have hsz : (src.extract pos src.size).size = src.size - pos := by simp
  have h4 : 4 ≤ (src.extract pos src.size).size := by omega
  simp only [h4, ↓reduceDIte, Array.getElem_extract, Nat.add_zero]

private theorem z85_encode_outer_loop (src : OdinSlice U8) (hmod : src.size % 4 = 0)
    (hmax : (src.size / 4) * 5 ≤ i64MaxInt.toNat) (innerFuel : Nat) (hif : 6 ≤ innerFuel) :
    let expected := (z85EncodeChunksAux src.toList).toArray
    ∀ (rem c fuel : Nat) (out : OdinSlice U8)
      (hc : c + rem = src.size / 4)
      (hfuel : rem + 1 ≤ fuel)
      (hout_sz : out.size = (src.size / 4) * 5),
      (∀ j (hj : j < 5 * c), out[j]'(by omega) = expected[j]'(by
        have hlen := z85_encode_chunks_len src.toList (by simpa using hmod)
        have hsz : expected.size = (src.size / 4) * 5 := by simp [expected, hlen]
        omega)) →
      whileLoop (ρ := OdinString × OdinBool) fuel
        (fun s : OdinString × I64 × I64 × OdinSlice U8 => do
          pure (s.2.1 < (← sliceLen src)))
        (fun s : OdinString × I64 × I64 × OdinSlice U8 => do
          let v ← loadU32BE (← sliceSub src s.2.1 (← sliceLen src))
          match ← whileLoop (ρ := OdinString × OdinBool) innerFuel
            (fun t : OdinString × I64 × I64 × I64 × OdinSlice U8 × U32 => do
              pure (t.2.2.1 >= (0 : I64)))
            (fun t : OdinString × I64 × I64 × I64 × OdinSlice U8 × U32 => do
              let d ← sliceGetU64 t.1 (u32ToU64 (← u32Rem t.2.2.2.2.2 (85 : U32)))
              let out' ← sliceSet t.2.2.2.2.1 (t.2.2.2.1 + t.2.2.1) d
              let v' ← u32Div t.2.2.2.2.2 (85 : U32)
              return LoopStep.cont (t.1, t.2.1, t.2.2.1 - (1 : I64), t.2.2.2.1, out', v'))
            (s.1, s.2.1, (4 : I64), s.2.2.1, s.2.2.2, v) with
          | .ret r => return LoopStep.ret r
          | .done d => return LoopStep.cont (d.1, d.2.1 + (4 : I64), d.2.2.2.1 + (5 : I64), d.2.2.2.2.1))
        (z85Alpha, Int64.ofInt (Int.ofNat (4 * c)), Int64.ofInt (Int.ofNat (5 * c)), out)
      = .ok (.done (z85Alpha, Int64.ofInt (Int.ofNat src.size), Int64.ofInt (Int.ofNat ((src.size / 4) * 5)), expected)) := by
  intro expected rem
  induction rem with
  | zero =>
    intro c fuel out hc hfuel hout_sz hinv
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h4c : 4 * c = src.size := by omega
    have h5c : 5 * c = (src.size / 4) * 5 := by omega
    have hsrc_max : src.size ≤ i64MaxInt.toNat := by omega
    rw [whileLoop]; simp only [result_bind_ok, result_pure]
    conv => lhs; arg 1; rw [sliceLen_of_le src hsrc_max]
    simp only [result_bind_ok, result_pure]
    have hlt : decide (Int64.ofInt (Int.ofNat (4 * c)) < Int64.ofInt (Int.ofNat src.size)) = false := by
      rw [decide_eq_false_iff_not, int64_lt_iff_ofNat (by omega) hsrc_max]; omega
    rw [hlt]
    simp only [Bool.not_false, ↓reduceIte, h4c, h5c]
    have hexp_sz : expected.size = (src.size / 4) * 5 := by
      simp [expected, z85_encode_chunks_len src.toList (by simpa using hmod)]
    have hout_eq : out = expected := by
      apply Array.ext
      · omega
      · intro j hj1 hj2
        exact hinv j (by omega)
    rw [hout_eq]
  | succ rem' ih =>
    intro c fuel out hc hfuel hout_sz hinv
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hsrc_max : src.size ≤ i64MaxInt.toNat := by omega
    have h4c_lt : 4 * c + 4 ≤ src.size := by omega
    have h5c_le : 5 * c + 5 ≤ out.size := by omega
    have h5c_max : 5 * c + 5 ≤ i64MaxInt.toNat := by omega
    rw [whileLoop]; simp only [result_bind_ok, result_pure]
    conv => lhs; arg 1; rw [sliceLen_of_le src hsrc_max]
    simp only [result_bind_ok, result_pure]
    have hlt : decide (Int64.ofInt (Int.ofNat (4 * c)) < Int64.ofInt (Int.ofNat src.size)) = true := by
      rw [decide_eq_true_iff, int64_lt_iff_ofNat (by omega) hsrc_max]; omega
    rw [hlt]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    conv => lhs; arg 1; arg 1; rw [sliceLen_of_le src hsrc_max]
    simp only [result_bind_ok]
    rw [sliceSub_ofNat src (by omega) (by omega) hsrc_max, result_bind_ok,
        loadU32BE_extract src h4c_lt, result_bind_ok]
    have hoi_toInt : (Int64.ofInt (Int.ofNat (5 * c))).toInt = ((5 * c : Nat) : Int) :=
      int64_toInt_ofInt_nat (by omega)
    obtain ⟨out', hout'_sz0, _, hinner, hout'_prev, hout'0, hout'1, hout'2, hout'3, hout'4⟩ :=
      z85_encode_inner_5 innerFuel hif
        (Int64.ofInt (Int.ofNat (4 * c))) (Int64.ofInt (Int.ofNat (5 * c))) out
        (u32FromBE4 (src[4 * c]'(by omega)) (src[4 * c + 1]'(by omega))
                    (src[4 * c + 2]'(by omega)) (src[4 * c + 3]'(by omega)))
        (by rw [hoi_toInt]; omega)
        (by rw [hoi_toInt]; simp; omega)
        (by rw [hoi_toInt]; simp; omega)
    simp only [result_pure] at hinner
    rw [hinner]
    simp only [result_bind_ok]
    have hi_next : Int64.ofInt (Int.ofNat (4 * c)) + (4 : I64) = Int64.ofInt (Int.ofNat (4 * (c + 1))) := by
      have := int64_add_ofNat (a := 4 * c) (b := 4) (by omega)
      simpa [Nat.mul_add] using this
    have hoi_next : Int64.ofInt (Int.ofNat (5 * c)) + (5 : I64) = Int64.ofInt (Int.ofNat (5 * (c + 1))) := by
      have := int64_add_ofNat (a := 5 * c) (b := 5) (by omega)
      simpa [Nat.mul_add] using this
    rw [hi_next, hoi_next]
    have hout'_sz : out'.size = (src.size / 4) * 5 := by omega
    have hget := z85_encode_chunks_getElem c src.toList (by simpa using hmod) (by simp; omega)
    have hinv' : ∀ j (hj : j < 5 * (c + 1)), out'[j]'(by omega) = expected[j]'(by
        have hlen := z85_encode_chunks_len src.toList (by simpa using hmod)
        simp [expected, hlen]; omega) := by
      intro j hj
      by_cases hlt5c : j < 5 * c
      · have hlt_oi : j < (Int64.ofInt (Int.ofNat (5 * c))).toInt.toNat := by
          rw [hoi_toInt, Int.toNat_natCast]; omega
        rw [hout'_prev j hlt_oi]
        exact hinv j hlt5c
      · have hoi_nat : (Int64.ofInt (Int.ofNat (5 * c))).toInt.toNat = 5 * c := by
          rw [hoi_toInt, Int.toNat_natCast]
        have hcases : j = 5 * c ∨ j = 5 * c + 1 ∨ j = 5 * c + 2 ∨ j = 5 * c + 3 ∨ j = 5 * c + 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · simpa only [expected, hoi_nat, List.getElem_toArray] using hout'0.trans hget.1.symm
        · simpa only [expected, hoi_nat, List.getElem_toArray] using hout'1.trans hget.2.1.symm
        · simpa only [expected, hoi_nat, List.getElem_toArray] using hout'2.trans hget.2.2.1.symm
        · simpa only [expected, hoi_nat, List.getElem_toArray] using hout'3.trans hget.2.2.2.1.symm
        · simpa only [expected, hoi_nat, List.getElem_toArray] using hout'4.trans hget.2.2.2.2.symm
    exact ih (c + 1) f out' (by omega) (by omega) hout'_sz hinv'

theorem z85_encode_exact (fuel : Nat) (src : OdinSlice U8)
    (hmax : (src.size / 4) * 5 ≤ i64MaxInt.toNat)
    (hsrc_max : src.size ≤ i64MaxInt.toNat)
    (hfuel : src.size % 4 = 0 → max 6 (src.size / 4 + 1) ≤ fuel) :
    z85_encode fuel src = .ok (z85EncodeSpec src) := by
  unfold z85_encode z85EncodeSpec
  simp only [result_bind_ok, result_pure]
  rw [sliceLen_of_le src hsrc_max]
  simp only [result_bind_ok]
  have h4_le : 4 ≤ i64MaxInt.toNat := by rw [i64MaxInt_toNat]; omega
  have hrem_eval : i64Rem (Int64.ofInt (Int.ofNat src.size)) (4 : I64) = .ok (Int64.ofInt (Int.ofNat (src.size % 4))) :=
    i64Rem_pos (a := src.size) (b := 4) hsrc_max (by omega) h4_le
  rw [hrem_eval, result_bind_ok]
  by_cases hmod : src.size % 4 = 0
  · have hrem0 : Int64.ofInt (Int.ofNat (src.size % 4)) = (0 : I64) := by rw [hmod]; rfl
    rw [hrem0]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hmod]
    have hdiv_eval : i64Div (Int64.ofInt (Int.ofNat src.size)) (4 : I64) = .ok (Int64.ofInt (Int.ofNat (src.size / 4))) :=
      i64Div_pos (a := src.size) (b := 4) hsrc_max (by omega) h4_le
    rw [hdiv_eval, result_bind_ok]
    have hmul_eval : Int64.ofInt (Int.ofNat (src.size / 4)) * (5 : I64) = Int64.ofInt (Int.ofNat ((src.size / 4) * 5)) :=
      int64_mul_ofNat (a := src.size / 4) (b := 5) hmax
    rw [hmul_eval]
    unfold odinMakeSlice
    have hnonneg : ¬ (Int64.ofInt (Int.ofNat ((src.size / 4) * 5)) < (0 : I64)) := by
      rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax]
      have hz : (0 : I64).toInt = 0 := by decide
      omega
    simp only [hnonneg, ↓reduceIte, int64_toInt_ofInt_nat hmax, Int.toNat_natCast, result_bind_ok]
    have hf := hfuel hmod
    have hloop := z85_encode_outer_loop src hmod hmax fuel (by omega)
      (src.size / 4) 0 fuel (Array.replicate ((src.size / 4) * 5) (0 : U8))
      (by omega) (by omega) (by simp) (by intro j hj; omega)
    rw [sliceLen_of_le src hsrc_max] at hloop
    simp only [Nat.mul_zero, result_bind_ok, result_pure] at hloop
    rw [show (#[(48 : U8), (49 : U8), (50 : U8), (51 : U8), (52 : U8), (53 : U8), (54 : U8), (55 : U8), (56 : U8), (57 : U8), (97 : U8), (98 : U8), (99 : U8), (100 : U8), (101 : U8), (102 : U8), (103 : U8), (104 : U8), (105 : U8), (106 : U8), (107 : U8), (108 : U8), (109 : U8), (110 : U8), (111 : U8), (112 : U8), (113 : U8), (114 : U8), (115 : U8), (116 : U8), (117 : U8), (118 : U8), (119 : U8), (120 : U8), (121 : U8), (122 : U8), (65 : U8), (66 : U8), (67 : U8), (68 : U8), (69 : U8), (70 : U8), (71 : U8), (72 : U8), (73 : U8), (74 : U8), (75 : U8), (76 : U8), (77 : U8), (78 : U8), (79 : U8), (80 : U8), (81 : U8), (82 : U8), (83 : U8), (84 : U8), (85 : U8), (86 : U8), (87 : U8), (88 : U8), (89 : U8), (90 : U8), (46 : U8), (45 : U8), (58 : U8), (43 : U8), (61 : U8), (94 : U8), (33 : U8), (47 : U8), (42 : U8), (63 : U8), (38 : U8), (60 : U8), (62 : U8), (40 : U8), (41 : U8), (91 : U8), (93 : U8), (123 : U8), (125 : U8), (64 : U8), (37 : U8), (36 : U8), (35 : U8)] : OdinString) = z85Alpha from rfl]
    have h0eq : Int64.ofInt (Int.ofNat 0) = (0 : I64) := rfl
    rw [h0eq] at hloop
    exact (congrArg (fun r => r >>= fun x => match x with
      | LoopOut.ret r => Result.ok r
      | LoopOut.done d => Result.ok (d.2.2.2, true)) hloop).trans (by rfl)
  · have hrem_ne : (Int64.ofInt (Int.ofNat (src.size % 4)) != (0 : I64)) = true := by
      rw [bne_iff_ne]
      intro heq
      have := congrArg Int64.toInt heq
      rw [int64_toInt_ofInt_nat (by simp [i64MaxInt]; omega)] at this
      simp at this
      omega
    have hmod_bne : (src.size % 4 != 0) = true := bne_iff_ne.mpr hmod
    simp only [hrem_ne, ↓reduceIte, hmod_bne]

/-! ## `z85_decode` Exactness Proof -/

private def z85LutVec : Vector I8 128 :=
  Vector.ofFn (fun i : Fin 128 => z85LutVal i.val)

private theorem z85_lut_init_loop :
    ∀ (rem : Nat) (hrem : rem ≤ 128) (lut : Vector I8 128),
      (∀ j (hj : j < 128 - rem), lut[j]'(by omega) = (-1 : I8)) →
      rangeLoopNat (ρ := OdinSlice U8 × OdinBool) (Int.ofNat (128 - rem)) rem lut
        (fun idx (v : Vector I8 128) => do
          let _ ← fixedGetI64 v idx
          let v' ← fixedSetI64 v idx (-1 : I8)
          return LoopStep.cont v')
      = .ok (.done (Vector.replicate 128 (-1 : I8))) := by
  intro rem
  induction rem with
  | zero =>
    intro _ lut hinv
    simp only [rangeLoopNat, Nat.sub_zero]
    congr 2
    ext j hj
    simp [hinv j hj]
  | succ r ih =>
    intro hr lut hinv
    have hcur_lt : 128 - (r + 1) < 128 := by omega
    have hcur_max : 128 - (r + 1) ≤ i64MaxInt.toNat := by rw [i64MaxInt_toNat]; omega
    simp only [rangeLoopNat, result_bind_ok, result_pure]
    unfold fixedGetI64 fixedSetI64
    have hti := int64_toInt_ofInt_nat hcur_max
    have hnn : ¬ (((128 - (r + 1) : Nat) : Int) < 0) := by omega
    simp only [hti, hnn, ↓reduceIte, Int.toNat_natCast, hcur_lt, ↓reduceDIte, result_bind_ok]
    have hnext : Int.ofNat (128 - (r + 1)) + 1 = Int.ofNat (128 - r) := by
      change ((128 - (r + 1) : Nat) : Int) + 1 = ((128 - r : Nat) : Int); omega
    rw [hnext]
    exact ih (by omega) (lut.set (128 - (r + 1)) (-1 : I8) hcur_lt) (by
      intro j hj
      by_cases heq : j = 128 - (r + 1)
      · subst heq; simp
      · simp only [Vector.getElem_set, show 128 - (r + 1) ≠ j by omega, ↓reduceIte]
        exact hinv j (by omega))

private def z85AlphaLutPrefix (k : Nat) : Vector I8 128 :=
  Vector.ofFn (fun i : Fin 128 =>
    let v := z85LutVal i.val
    if v < (0 : I8) then (-1 : I8)
    else if v.toInt.toNat < k then v else (-1 : I8))

private def z85LutInvOk : Nat → Bool
  | 0 => true
  | c + 1 =>
    (let v := z85LutVal c
     if v < (0 : I8) then (v == (-1 : I8))
     else (v.toInt.toNat < 85 && ((z85AlphaAt v.toInt.toNat).toNat == c))) &&
    z85LutInvOk c

private theorem z85LutInvOk_128 : z85LutInvOk 128 = true := by rfl

private theorem z85LutInvOk_sound : ∀ n c, z85LutInvOk n = true → c < n →
    let v := z85LutVal c
    (v < (0 : I8) → v = (-1 : I8)) ∧
    (¬ (v < (0 : I8)) → v.toInt.toNat < 85 ∧ (z85AlphaAt v.toInt.toNat).toNat = c)
  | 0, _, _, hc => by omega
  | m + 1, c, h, hc => by
    simp only [z85LutInvOk, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
    · exact z85LutInvOk_sound m c h.2 hlt
    · have h1 := h.1
      by_cases hlt0 : z85LutVal c < (0 : I8)
      · simp only [hlt0, ↓reduceIte, beq_iff_eq] at h1
        exact ⟨fun _ => h1, fun hn => False.elim (hn hlt0)⟩
      · simp only [hlt0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
        exact ⟨fun hlt => False.elim (hlt0 hlt), fun _ => h1⟩

private def z85AlphaAllAscii : Nat → Bool
  | 0 => true
  | k + 1 => ((z85AlphaAt k).toNat < 128) && z85AlphaAllAscii k

private theorem z85AlphaAllAscii_85 : z85AlphaAllAscii 85 = true := by rfl

private theorem z85AlphaAllAscii_sound : ∀ n k, z85AlphaAllAscii n = true → k < n → (z85AlphaAt k).toNat < 128
  | 0, _, _, hk => by omega
  | m + 1, k, h, hk => by
    simp only [z85AlphaAllAscii, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact z85AlphaAllAscii_sound m k h.2 hlt
    · exact h.1

private theorem z85_lut_slice_loop :
    ∀ (rem : Nat) (hrem : rem ≤ 85),
      sliceLoopAux (ρ := OdinSlice U8 × OdinBool) z85Alpha (85 - rem) (z85AlphaLutPrefix (85 - rem))
        (fun ch idx (lut : Vector I8 128) => do
          let lut' ← fixedSet lut (u8ToU64 ch) (i64ToI8 idx)
          return LoopStep.cont lut')
      = .ok (.done (z85AlphaLutPrefix 85)) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    unfold sliceLoopAux
    have hge : ¬ (85 - 0 < z85Alpha.size) := by rw [z85Alpha_size]; omega
    simp [hge]
  | succ r ih =>
    intro hr
    have hk85 : 85 - (r + 1) < 85 := by omega
    have hk : 85 - (r + 1) < z85Alpha.size := by rw [z85Alpha_size]; exact hk85
    have hc_lt : (z85Alpha[85 - (r + 1)]'hk).toNat < 128 := by
      have h1 := z85AlphaAllAscii_sound 85 (85 - (r + 1)) z85AlphaAllAscii_85 hk85
      unfold z85AlphaAt at h1
      simp only [hk, ↓reduceDIte] at h1
      exact h1
    rw [sliceLoopAux]
    simp only [hk, ↓reduceDIte, result_bind_ok, result_pure]
    unfold fixedSet u8ToU64
    have hu : (z85Alpha[85 - (r + 1)]'hk).toUInt64.toNat = (z85Alpha[85 - (r + 1)]'hk).toNat := UInt8.toNat_toUInt64 _
    simp only [hu, hc_lt, ↓reduceDIte, result_bind_ok]
    have hstep : (z85AlphaLutPrefix (85 - (r + 1))).set (z85Alpha[85 - (r + 1)]'hk).toNat
        (i64ToI8 (Int64.ofInt ((85 - (r + 1) : Nat) : Int))) hc_lt
        = z85AlphaLutPrefix (85 - (r + 1) + 1) := by
      have hdig := z85_digit_alpha_inv hk85
      unfold z85AlphaAt z85DigitOfByte at hdig
      dsimp only at hdig
      simp only [hk, ↓reduceDIte, hc_lt, ↓reduceIte] at hdig
      have hkc_nonneg : ¬ (z85LutVal (z85Alpha[85 - (r + 1)]'hk).toNat < (0 : I8)) := by
        intro hlt; simp only [hlt, ↓reduceIte] at hdig; cases hdig
      simp only [hkc_nonneg, ↓reduceIte, Option.some.injEq] at hdig
      have hval_eq : i64ToI8 (Int64.ofInt ((85 - (r + 1) : Nat) : Int)) = z85LutVal (z85Alpha[85 - (r + 1)]'hk).toNat := by
        apply Int8.toInt_inj.mp
        have h1 : (i64ToI8 (Int64.ofInt ((85 - (r + 1) : Nat) : Int))).toInt = ((85 - (r + 1) : Nat) : Int) := by
          unfold i64ToI8
          have hti : (Int64.ofInt ((85 - (r + 1) : Nat) : Int)).toInt = ((85 - (r + 1) : Nat) : Int) :=
            int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)
          rw [Int64.toInt_toInt8, hti]
          exact Int.bmod_eq_of_le (by omega) (by omega)
        have h2 : 0 ≤ (z85LutVal (z85Alpha[85 - (r + 1)]'hk).toNat).toInt := by
          rw [Int8.lt_iff_toInt_lt] at hkc_nonneg
          have : (0 : I8).toInt = 0 := rfl; omega
        rw [h1]; omega
      apply Vector.ext
      intro j hj
      by_cases hjeq : j = (z85Alpha[85 - (r + 1)]'hk).toNat
      · subst hjeq
        rw [Vector.getElem_set_self]
        simp only [z85AlphaLutPrefix, Vector.getElem_ofFn, hkc_nonneg, ↓reduceIte, hdig, Nat.lt_succ_self, hval_eq]
      · rw [Vector.getElem_set_ne (h := by omega)]
        simp only [z85AlphaLutPrefix, Vector.getElem_ofFn]
        by_cases hlt0 : z85LutVal j < (0 : I8)
        · simp [hlt0]
        · simp only [hlt0, ↓reduceIte]
          have hinv := z85LutInvOk_sound 128 j z85LutInvOk_128 hj
          dsimp only at hinv
          have hinv2 := hinv.2 hlt0
          have hne_k : (z85LutVal j).toInt.toNat ≠ 85 - (r + 1) := by
            intro heq
            have h2 := hinv2.2
            rw [heq] at h2
            unfold z85AlphaAt at h2
            simp only [hk, ↓reduceDIte] at h2
            exact hjeq h2.symm
          have hiff : ((z85LutVal j).toInt.toNat < 85 - (r + 1)) ↔ ((z85LutVal j).toInt.toNat < 85 - (r + 1) + 1) := by omega
          by_cases hlk : (z85LutVal j).toInt.toNat < 85 - (r + 1)
          · simp only [hlk, ↓reduceIte, hiff.mp hlk]
          · simp only [hlk, ↓reduceIte, show ¬ ((z85LutVal j).toInt.toNat < 85 - (r + 1) + 1) from fun h => hlk (hiff.mpr h)]
    have hidx : 85 - (r + 1) + 1 = 85 - r := by omega
    rw [hstep, hidx]
    exact ih (by omega)

private theorem z85AlphaLutPrefix_0_eq : z85AlphaLutPrefix 0 = Vector.replicate 128 (-1 : I8) := by
  apply Vector.ext
  intro j hj
  simp [z85AlphaLutPrefix]

private theorem z85AlphaLutPrefix_85_eq : z85AlphaLutPrefix 85 = z85LutVec := by
  apply Vector.ext
  intro j hj
  simp only [z85AlphaLutPrefix, z85LutVec, Vector.getElem_ofFn]
  have hinv := z85LutInvOk_sound 128 j z85LutInvOk_128 hj
  dsimp only at hinv
  by_cases hlt0 : z85LutVal j < (0 : I8)
  · simp only [hlt0, ↓reduceIte, hinv.1 hlt0]
    rfl
  · have h85 := (hinv.2 hlt0).1
    simp only [hlt0, ↓reduceIte, h85]

private theorem fixedGet_z85LutVec {c : U8} (hc : c.toNat < 128) :
    fixedGet z85LutVec (u8ToU64 c) = .ok (z85LutVal c.toNat) := by
  unfold fixedGet u8ToU64 z85LutVec
  simp [hc]

private theorem z85LutVal_bounds {c : Nat} (hc : c < 128) :
    (z85LutVal c < (0 : I8) ∧ z85DigitOfByte (UInt8.ofNat c) = none) ∨
    (¬ (z85LutVal c < (0 : I8)) ∧
      (z85LutVal c).toInt.toNat < 85 ∧
      (i8ToU64 (z85LutVal c)).toNat = (z85LutVal c).toInt.toNat ∧
      z85DigitOfByte (UInt8.ofNat c) = some (z85LutVal c).toInt.toNat) := by
  unfold z85DigitOfByte
  have hc' : (UInt8.ofNat c).toNat = c := by
    simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (show c < 256 by omega)]
  rw [hc']
  simp only [hc, ↓reduceIte]
  by_cases hlt : z85LutVal c < (0 : I8)
  · left; exact ⟨hlt, by simp [hlt]⟩
  · right
    have hlt85 : (z85LutVal c).toInt.toNat < 85 := by
      have hall : ∀ i : Fin 128, ¬ (z85LutVal i.val < (0 : I8)) → (z85LutVal i.val).toInt.toNat < 85 := by decide
      exact hall ⟨c, hc⟩ hlt
    have hnn : 0 ≤ (z85LutVal c).toInt := by
      have : ¬ ((z85LutVal c).toInt < 0) := by
        intro hn; exact hlt (Int8.lt_iff_toInt_lt.mpr (by simpa using hn))
      omega
    have hu64 : (i8ToU64 (z85LutVal c)).toNat = (z85LutVal c).toInt.toNat := by
      unfold i8ToU64 i64ToU64 i8ToI64
      have h1 : (z85LutVal c).toInt64.toInt = (z85LutVal c).toInt := Int8.toInt_toInt64 (z85LutVal c)
      have h2 : (z85LutVal c).toInt64.toUInt64.toNat = (z85LutVal c).toInt.toNat := by
        rw [Int64.toUInt64, UInt64.toNat]
        have hbv : (z85LutVal c).toInt64.toBitVec.toInt = (z85LutVal c).toInt := h1
        have hlt2 : (z85LutVal c).toInt < 2 ^ 63 := by omega
        have hbv_nat : (z85LutVal c).toInt64.toBitVec.toNat = (z85LutVal c).toInt.toNat := by
          have := BitVec.toInt_eq_toNat_cond (z85LutVal c).toInt64.toBitVec
          split at this <;> omega
        exact hbv_nat
      exact h2
    exact ⟨hlt, hlt85, hu64, by simp [hlt]⟩

private theorem z85_decode_chunk_step (s : OdinString) (i oi : I64) (out : OdinSlice U8)
    {p : Nat} (hp : p + 5 ≤ s.size) (hsmax : s.size ≤ i64MaxInt.toNat)
    (hi : i = Int64.ofInt (Int.ofNat p)) :
    let c0 := s[p]'(by omega)
    let c1 := s[p + 1]'(by omega)
    let c2 := s[p + 2]'(by omega)
    let c3 := s[p + 3]'(by omega)
    let c4 := s[p + 4]'(by omega)
    match z85DigitOfByte c0, z85DigitOfByte c1, z85DigitOfByte c2, z85DigitOfByte c3, z85DigitOfByte c4 with
    | some d0, some d1, some d2, some d3, some d4 =>
      rangeLoop (0 : I64) (5 : I64) (i, z85LutVec, oi, out, (0 : U64))
        (fun k st => do
          let c ← sliceGet s (st.1 + k)
          if (← if c >= (128 : U8) then pure true else do pure ((← fixedGet st.2.1 (u8ToU64 c)) < (0 : I8))) then
            return LoopStep.ret ((#[] : OdinSlice U8), false)
          let v' := st.2.2.2.2 * (85 : U64) + i8ToU64 (← fixedGet st.2.1 (u8ToU64 c))
          return LoopStep.cont (st.1, st.2.1, st.2.2.1, st.2.2.2.1, v'))
      = .ok (.done (i, z85LutVec, oi, out,
          UInt64.ofNat (((((d0 * 85 + d1) * 85 + d2) * 85 + d3) * 85) + d4)))
    | _, _, _, _, _ =>
      rangeLoop (0 : I64) (5 : I64) (i, z85LutVec, oi, out, (0 : U64))
        (fun k st => do
          let c ← sliceGet s (st.1 + k)
          if (← if c >= (128 : U8) then pure true else do pure ((← fixedGet st.2.1 (u8ToU64 c)) < (0 : I8))) then
            return LoopStep.ret ((#[] : OdinSlice U8), false)
          let v' := st.2.2.2.2 * (85 : U64) + i8ToU64 (← fixedGet st.2.1 (u8ToU64 c))
          return LoopStep.cont (st.1, st.2.1, st.2.2.1, st.2.2.2.1, v'))
      = .ok (.ret ((#[] : OdinSlice U8), false)) := by
  subst hi
  have hadd : ∀ k ≤ 4, Int64.ofInt (Int.ofNat p) + Int64.ofInt (Int.ofNat k) =
      Int64.ofInt (Int.ofNat (p + k)) := fun k hk => int64_add_ofNat (by omega)
  have hstep1 : ∀ (c : U8) (acc : Nat), acc < 85 ^ 4 →
      (if h128 : c.toNat < 128 then
        match z85DigitOfByte c with
        | some d =>
          d < 85 ∧
          (if c >= (128 : U8) then pure true else do pure ((← fixedGet z85LutVec (u8ToU64 c)) < (0 : I8))) = .ok false ∧
          ((UInt64.ofNat acc) * (85 : U64) + i8ToU64 (z85LutVal c.toNat)) = UInt64.ofNat (acc * 85 + d)
        | none =>
          (if c >= (128 : U8) then pure true else do pure ((← fixedGet z85LutVec (u8ToU64 c)) < (0 : I8))) = .ok true
       else
        z85DigitOfByte c = none ∧
        (if c >= (128 : U8) then pure true else do pure ((← fixedGet z85LutVec (u8ToU64 c)) < (0 : I8))) = .ok true) := by
    intro c acc hacc
    by_cases h128 : c.toNat < 128
    · simp only [h128, ↓reduceDIte]
      have hge : ¬ (c >= (128 : U8)) := by
        intro h; have : 128 ≤ c.toNat := h; omega
      have hrb := z85LutVal_bounds h128
      have hc_eq : UInt8.ofNat c.toNat = c := UInt8.ofNat_toNat
      rw [hc_eq] at hrb
      rcases hrb with ⟨hlt, hnone⟩ | ⟨hnlt, hd85, hu64, hsome⟩
      · rw [hnone]; simp [hge, fixedGet_z85LutVec h128, hlt, result_pure, result_bind_ok]
      · rw [hsome]
        refine ⟨hd85, ?_, ?_⟩
        · simp [hge, fixedGet_z85LutVec h128, hnlt, result_pure, result_bind_ok]
        · apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, UInt64.toNat_mul, hu64, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
          have h85 : (85 : U64).toNat = 85 := rfl
          rw [h85]
          have h1 : acc < 2 ^ 64 := by omega
          have h2 : acc * 85 < 2 ^ 64 := by omega
          have h3 : acc * 85 + (z85LutVal c.toNat).toInt.toNat < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
    · simp only [h128, ↓reduceDIte]
      have hge : c >= (128 : U8) := by
        show (128 : U8) ≤ c
        rw [UInt8.le_iff_toNat_le]
        have : (128 : U8).toNat = 128 := rfl
        omega
      refine ⟨?_, ?_⟩
      · unfold z85DigitOfByte; simp [h128]
      · simp [hge, result_pure]
  -- Unfold rangeLoop 0 5 into 5 steps of rangeLoopNat
  have hrl : @rangeLoop (I64 × Vector I8 128 × I64 × OdinSlice U8 × U64) (OdinSlice U8 × OdinBool) (0 : I64) (5 : I64) =
      rangeLoopNat 0 5 := by
    funext init body
    unfold rangeLoop
    simp
  rw [hrl]
  -- Helper to step one character in rangeLoopNat
  have one_char : ∀ (k : Nat) (hk : k ≤ 4) (acc : Nat) (hacc : acc < 85 ^ 4) (rem : Nat),
      let c := s[p + k]'(by omega)
      rangeLoopNat (Int.ofNat k) (rem + 1) (Int64.ofInt (Int.ofNat p), z85LutVec, oi, out, UInt64.ofNat acc)
        (fun k' st => do
          let c' ← sliceGet s (st.1 + k')
          if (← if c' >= (128 : U8) then pure true else do pure ((← fixedGet st.2.1 (u8ToU64 c')) < (0 : I8))) then
            return LoopStep.ret ((#[] : OdinSlice U8), false)
          let v' := st.2.2.2.2 * (85 : U64) + i8ToU64 (← fixedGet st.2.1 (u8ToU64 c'))
          return LoopStep.cont (st.1, st.2.1, st.2.2.1, st.2.2.2.1, v'))
      = match z85DigitOfByte c with
        | none => .ok (.ret ((#[] : OdinSlice U8), false))
        | some d =>
          rangeLoopNat (Int.ofNat (k + 1)) rem
            (Int64.ofInt (Int.ofNat p), z85LutVec, oi, out, UInt64.ofNat (acc * 85 + d))
            (fun k' st => do
              let c' ← sliceGet s (st.1 + k')
              if (← if c' >= (128 : U8) then pure true else do pure ((← fixedGet st.2.1 (u8ToU64 c')) < (0 : I8))) then
                return LoopStep.ret ((#[] : OdinSlice U8), false)
              let v' := st.2.2.2.2 * (85 : U64) + i8ToU64 (← fixedGet st.2.1 (u8ToU64 c'))
              return LoopStep.cont (st.1, st.2.1, st.2.2.1, st.2.2.2.1, v')) := by
    intro k hk acc hacc rem
    rw [rangeLoopNat]
    dsimp only
    rw [hadd k hk, sliceGet_ofNat s (by omega) (by omega), result_bind_ok]
    have hs1 := hstep1 (s[p + k]'(by omega)) acc hacc
    by_cases h128 : (s[p + k]'(by omega)).toNat < 128
    · have hnge : ¬ (s[p + k]'(by omega) ≥ (128 : U8)) := by
        intro h; have : 128 ≤ (s[p + k]'(by omega)).toNat := h; omega
      simp only [h128, ↓reduceDIte] at hs1
      simp only [hnge, ↓reduceIte, fixedGet_z85LutVec h128, result_bind_ok, result_pure]
      have hrb := z85LutVal_bounds h128
      have hc_eq : UInt8.ofNat (s[p + k]'(by omega)).toNat = s[p + k]'(by omega) := UInt8.ofNat_toNat
      rw [hc_eq] at hrb
      rcases hrb with ⟨hlt, hnone⟩ | ⟨hnlt, _, _, hsome⟩
      · rw [hnone]; simp [decide_eq_true hlt, result_bind_ok, result_pure]
      · rw [hsome] at hs1 ⊢
        rcases hs1 with ⟨_, _, hval⟩
        simp only [hnlt, decide_false, Bool.false_eq_true, ↓reduceIte, hval]
        rfl
    · have hge : s[p + k]'(by omega) ≥ (128 : U8) := by
        show (128 : U8) ≤ s[p + k]'(by omega)
        rw [UInt8.le_iff_toNat_le]; have : (128 : U8).toNat = 128 := rfl; omega
      simp only [h128, ↓reduceDIte] at hs1
      rw [hs1.1]
      simp [hge, result_bind_ok, result_pure]
  -- Apply one_char 5 times (k = 0, 1, 2, 3, 4)
  have h0 : (0 : U64) = UInt64.ofNat 0 := rfl
  rw [h0]
  have hd_lt : ∀ {b d}, z85DigitOfByte b = some d → d < 85 := by
    intro b d hdb
    unfold z85DigitOfByte at hdb
    split at hdb
    · rename_i h128
      have := z85LutVal_bounds h128
      have hc_eq : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
      rw [hc_eq] at this
      rcases this with ⟨hlt, _⟩ | ⟨hnlt, hlt85, _, _⟩
      · simp [hlt] at hdb
      · simp only [hnlt, ↓reduceIte, Option.some.injEq] at hdb; omega
    · simp at hdb
  have s0 := one_char 0 (by omega) 0 (by omega) 4
  have h0i : (Int.ofNat 0) = (0 : Int) := rfl
  rw [h0i] at s0
  simp only [Nat.add_zero] at s0
  dsimp only at s0 ⊢
  cases hd0 : z85DigitOfByte (s[p]'(by omega)) with
  | none =>
    rw [hd0] at s0
    exact s0
  | some d0 =>
    rw [hd0] at s0
    have hd0_lt := hd_lt hd0
    have s1 := one_char 1 (by omega) d0 (by omega) 3
    dsimp only at s1
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at s0 s1
    cases hd1 : z85DigitOfByte (s[p + 1]'(by omega)) with
    | none =>
      rw [hd1] at s1
      exact s0.trans s1
    | some d1 =>
      rw [hd1] at s1
      have hd1_lt := hd_lt hd1
      have s2 := one_char 2 (by omega) (d0 * 85 + d1) (by omega) 2
      dsimp only at s2
      cases hd2 : z85DigitOfByte (s[p + 2]'(by omega)) with
      | none =>
        rw [hd2] at s2
        exact s0.trans (s1.trans s2)
      | some d2 =>
        rw [hd2] at s2
        have hd2_lt := hd_lt hd2
        have s3 := one_char 3 (by omega) ((d0 * 85 + d1) * 85 + d2) (by omega) 1
        dsimp only at s3
        cases hd3 : z85DigitOfByte (s[p + 3]'(by omega)) with
        | none =>
          rw [hd3] at s3
          exact s0.trans (s1.trans (s2.trans s3))
        | some d3 =>
          rw [hd3] at s3
          have hd3_lt := hd_lt hd3
          have s4 := one_char 4 (by omega) (((d0 * 85 + d1) * 85 + d2) * 85 + d3) (by omega) 0
          dsimp only at s4
          cases hd4 : z85DigitOfByte (s[p + 4]'(by omega)) with
          | none =>
            rw [hd4] at s4
            exact s0.trans (s1.trans (s2.trans (s3.trans s4)))
          | some d4 =>
            rw [hd4] at s4
            exact (s0.trans (s1.trans (s2.trans (s3.trans s4)))).trans (by rfl)

private theorem z85_decode_chunks_drop (s : OdinString) {c : Nat}
    (hmod : s.size % 5 = 0) (hc : 5 * c + 5 ≤ s.size) :
    z85DecodeChunksAux (s.toList.drop (5 * c)) =
      match z85DecodeChunk5 (s[5 * c]'(by omega)) (s[5 * c + 1]'(by omega))
          (s[5 * c + 2]'(by omega)) (s[5 * c + 3]'(by omega)) (s[5 * c + 4]'(by omega)) with
      | none => none
      | some bs =>
        match z85DecodeChunksAux (s.toList.drop (5 * (c + 1))) with
        | none => none
        | some tail => some (bs ++ tail) := by
  have hdrop : s.toList.drop (5 * c) =
      (s[5 * c]'(by omega)) :: (s[5 * c + 1]'(by omega)) :: (s[5 * c + 2]'(by omega)) ::
      (s[5 * c + 3]'(by omega)) :: (s[5 * c + 4]'(by omega)) :: s.toList.drop (5 * (c + 1)) := by
    have h0 := List.drop_eq_getElem_cons (l := s.toList) (i := 5 * c) (by simp; omega)
    have h1 := List.drop_eq_getElem_cons (l := s.toList) (i := 5 * c + 1) (by simp; omega)
    have h2 := List.drop_eq_getElem_cons (l := s.toList) (i := 5 * c + 2) (by simp; omega)
    have h3 := List.drop_eq_getElem_cons (l := s.toList) (i := 5 * c + 3) (by simp; omega)
    have h4 := List.drop_eq_getElem_cons (l := s.toList) (i := 5 * c + 4) (by simp; omega)
    have h5 : 5 * c + 4 + 1 = 5 * (c + 1) := by omega
    rw [h0, h1, h2, h3, h4, h5]
    rfl
  rw [hdrop]
  rfl

private theorem z85_decode_chunks_len : ∀ (cs : List U8) (bs : List U8),
    z85DecodeChunksAux cs = some bs → bs.length = (cs.length / 5) * 4
  | [], bs, h => by simp [z85DecodeChunksAux] at h; subst h; rfl
  | [_], _, h => by simp [z85DecodeChunksAux] at h
  | [_, _], _, h => by simp [z85DecodeChunksAux] at h
  | [_, _, _], _, h => by simp [z85DecodeChunksAux] at h
  | [_, _, _, _], _, h => by simp [z85DecodeChunksAux] at h
  | c0 :: c1 :: c2 :: c3 :: c4 :: rest, bs, h => by
    simp only [z85DecodeChunksAux] at h
    cases hc5 : z85DecodeChunk5 c0 c1 c2 c3 c4 with
    | none => rw [hc5] at h; cases h
    | some b4 =>
      rw [hc5] at h
      cases hrest : z85DecodeChunksAux rest with
      | none => rw [hrest] at h; cases h
      | some tail =>
        rw [hrest] at h
        injection h with hbs
        subst hbs
        have hb4_len : b4.length = 4 := by
          unfold z85DecodeChunk5 at hc5
          repeat (split at hc5 <;> try cases hc5)
          dsimp only at hc5
          split at hc5
          · simp only [Option.some.injEq] at hc5; rw [← hc5]; rfl
          · cases hc5
        have ih := z85_decode_chunks_len rest tail hrest
        simp [hb4_len, ih]; omega

private theorem z85_decode_outer_loop (s : OdinString) (hmod : s.size % 5 = 0)
    (hsmax : s.size ≤ i64MaxInt.toNat) :
    ∀ (rem c fuel : Nat) (out : OdinSlice U8),
      c + rem = s.size / 5 →
      rem + 1 ≤ fuel →
      out.size = (s.size / 5) * 4 →
      whileLoop fuel
        (fun st : I64 × Vector I8 128 × I64 × OdinSlice U8 => do
          pure (st.1 < (← sliceLen s)))
        (fun st : I64 × Vector I8 128 × I64 × OdinSlice U8 => do
          match ← rangeLoop (0 : I64) (5 : I64) (st.1, st.2.1, st.2.2.1, st.2.2.2, (0 : U64))
            (fun k t => do
              let c ← sliceGet s (t.1 + k)
              if (← if c >= (128 : U8) then pure true else do pure ((← fixedGet t.2.1 (u8ToU64 c)) < (0 : I8))) then
                return LoopStep.ret ((#[] : OdinSlice U8), false)
              let v' := t.2.2.2.2 * (85 : U64) + i8ToU64 (← fixedGet t.2.1 (u8ToU64 c))
              return LoopStep.cont (t.1, t.2.1, t.2.2.1, t.2.2.2.1, v')) with
          | .ret r => return LoopStep.ret r
          | .done d =>
            if d.2.2.2.2 > (4294967295 : U64) then
              return LoopStep.ret ((#[] : OdinSlice U8), false)
            let out' ← sliceStoreU32BE d.2.2.2.1 d.2.2.1 (u64ToU32 d.2.2.2.2)
            return LoopStep.cont (d.1 + (5 : I64), d.2.1, d.2.2.1 + (4 : I64), out'))
        (Int64.ofInt (Int.ofNat (5 * c)), z85LutVec, Int64.ofInt (Int.ofNat (4 * c)), out)
      = match z85DecodeChunksAux (s.toList.drop (5 * c)) with
        | none => .ok (.ret ((#[] : OdinSlice U8), false))
        | some tail =>
          .ok (.done (Int64.ofInt (Int.ofNat s.size), z85LutVec, Int64.ofInt (Int.ofNat ((s.size / 5) * 4)),
            (out.extract 0 (4 * c)) ++ tail.toArray)) := by
  intro rem
  induction rem with
  | zero =>
    intro c fuel out hc hfuel hout_sz
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h5c : 5 * c = s.size := by omega
    have h4c : 4 * c = (s.size / 5) * 4 := by omega
    rw [whileLoop]; simp only [result_bind_ok, result_pure]
    conv => lhs; arg 1; rw [sliceLen_of_le s hsmax]
    simp only [result_bind_ok, result_pure]
    have hlt : decide (Int64.ofInt (Int.ofNat (5 * c)) < Int64.ofInt (Int.ofNat s.size)) = false := by
      rw [decide_eq_false_iff_not, int64_lt_iff_ofNat (by omega) hsmax]; omega
    rw [hlt]
    simp only [Bool.not_false, ↓reduceIte, h5c, h4c]
    have hdrop : s.toList.drop s.size = [] := by simp
    rw [hdrop]
    simp only [z85DecodeChunksAux, show ([] : List U8).toArray = (#[] : OdinSlice U8) from rfl, Array.append_empty]
    have hext : out.extract 0 ((s.size / 5) * 4) = out := by
      rw [← hout_sz]; exact Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
    rw [hext]
  | succ rem' ih =>
    intro c fuel out hc hfuel hout_sz
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h5c_lt : 5 * c + 5 ≤ s.size := by omega
    have h4c_lt : 4 * c + 4 ≤ out.size := by omega
    rw [whileLoop]; simp only [result_bind_ok, result_pure]
    conv => lhs; arg 1; rw [sliceLen_of_le s hsmax]
    simp only [result_bind_ok, result_pure]
    have hlt : decide (Int64.ofInt (Int.ofNat (5 * c)) < Int64.ofInt (Int.ofNat s.size)) = true := by
      rw [decide_eq_true_iff, int64_lt_iff_ofNat (by omega) hsmax]; omega
    rw [hlt]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hchunk := z85_decode_chunk_step s (Int64.ofInt (Int.ofNat (5 * c)))
      (Int64.ofInt (Int.ofNat (4 * c))) out h5c_lt hsmax rfl
    dsimp only at hchunk
    simp only [result_bind_ok, result_pure, ↓reduceIte] at hchunk ⊢
    rw [z85_decode_chunks_drop s hmod h5c_lt]
    unfold z85DecodeChunk5
    cases hd0 : z85DigitOfByte (s[5 * c]'(by omega)) with
    | none => rw [hd0] at hchunk; rw [hchunk]; rfl
    | some d0 =>
      rw [hd0] at hchunk
      cases hd1 : z85DigitOfByte (s[5 * c + 1]'(by omega)) with
      | none => rw [hd1] at hchunk; rw [hchunk]; rfl
      | some d1 =>
        rw [hd1] at hchunk
        cases hd2 : z85DigitOfByte (s[5 * c + 2]'(by omega)) with
        | none => rw [hd2] at hchunk; rw [hchunk]; rfl
        | some d2 =>
          rw [hd2] at hchunk
          cases hd3 : z85DigitOfByte (s[5 * c + 3]'(by omega)) with
          | none => rw [hd3] at hchunk; rw [hchunk]; rfl
          | some d3 =>
            rw [hd3] at hchunk
            cases hd4 : z85DigitOfByte (s[5 * c + 4]'(by omega)) with
            | none => rw [hd4] at hchunk; rw [hchunk]; rfl
            | some d4 =>
              rw [hd4] at hchunk
              rw [hchunk]
              simp only [result_bind_ok]
              have hd_lt : ∀ {b d}, z85DigitOfByte b = some d → d < 85 := by
                intro b d hdb
                unfold z85DigitOfByte at hdb
                split at hdb
                · rename_i h128
                  have := z85LutVal_bounds h128
                  have hc_eq : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
                  rw [hc_eq] at this
                  rcases this with ⟨h, _⟩ | ⟨hn, hlt85, _, _⟩
                  · simp [h] at hdb
                  · simp only [hn, ↓reduceIte, Option.some.injEq] at hdb; omega
                · simp at hdb
              have h0 := hd_lt hd0; have h1 := hd_lt hd1; have h2 := hd_lt hd2
              have h3 := hd_lt hd3; have h4 := hd_lt hd4
              let vnat := (((d0 * 85 + d1) * 85 + d2) * 85 + d3) * 85 + d4
              have hvnat_lt64 : vnat < 2 ^ 64 := by omega
              have hgt_iff : (UInt64.ofNat vnat > (4294967295 : U64)) ↔ ¬ (vnat ≤ 0xFFFFFFFF) := by
                change (4294967295 : U64) < UInt64.ofNat vnat ↔ ¬ (vnat ≤ 0xFFFFFFFF)
                rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hvnat_lt64]
                have : (4294967295 : U64).toNat = 0xFFFFFFFF := rfl
                omega
              by_cases hvle : vnat ≤ 0xFFFFFFFF
              · have hnotgt : ¬ (UInt64.ofNat vnat > (4294967295 : U64)) := by
                  rw [hgt_iff]; exact fun hn => hn hvle
                dsimp only [vnat] at hnotgt hvle
                simp only [hnotgt, ↓reduceIte, hvle]
                -- sliceStoreU32BE
                have hu32 : u64ToU32 (UInt64.ofNat vnat) = UInt32.ofNat vnat := by
                  unfold u64ToU32
                  apply UInt32.toNat_inj.mp
                  rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat', UInt32.toNat_ofNat',
                      Nat.mod_eq_of_lt hvnat_lt64, Nat.mod_eq_of_lt (show vnat < 2 ^ 32 by omega)]
                dsimp only [vnat] at hu32
                rw [hu32]
                let v32 := UInt32.ofNat vnat
                let out' :=
                  (((out.set (4 * c) ((v32 >>> 24) &&& 0xFF).toUInt8 (by omega))
                    |>.set (4 * c + 1) ((v32 >>> 16) &&& 0xFF).toUInt8 (by simp; omega))
                    |>.set (4 * c + 2) ((v32 >>> 8) &&& 0xFF).toUInt8 (by simp; omega))
                    |>.set (4 * c + 3) (v32 &&& 0xFF).toUInt8 (by simp; omega)
                have hstore : sliceStoreU32BE out (Int64.ofInt (Int.ofNat (4 * c))) v32 = .ok out' := by
                  unfold sliceStoreU32BE
                  have h4c_ti := int64_toInt_ofInt_nat (by omega : 4 * c ≤ i64MaxInt.toNat)
                  have h4c_nn : ¬ (((4 * c : Nat) : Int) < 0) := by omega
                  simp only [h4c_ti, h4c_nn, ↓reduceIte, Int.toNat_natCast, h4c_lt, ↓reduceDIte, out']
                dsimp only [v32, vnat] at hstore
                rw [hstore, result_bind_ok]
                have hi_next : Int64.ofInt (Int.ofNat (5 * c)) + (5 : I64) = Int64.ofInt (Int.ofNat (5 * (c + 1))) := by
                  have := int64_add_ofNat (a := 5 * c) (b := 5) (by omega)
                  simpa [Nat.mul_add] using this
                have hoi_next : Int64.ofInt (Int.ofNat (4 * c)) + (4 : I64) = Int64.ofInt (Int.ofNat (4 * (c + 1))) := by
                  have := int64_add_ofNat (a := 4 * c) (b := 4) (by omega)
                  simpa [Nat.mul_add] using this
                rw [hi_next, hoi_next, result_bind_ok]
                dsimp only
                have hout'_sz : out'.size = (s.size / 5) * 4 := by simp [out', hout_sz]
                have hih := ih (c + 1) f out' (by omega) (by omega) hout'_sz
                simp only [result_bind_ok, result_pure, ↓reduceIte] at hih
                rw [hih]
                cases htail : z85DecodeChunksAux (s.toList.drop (5 * (c + 1))) with
                | none => rfl
                | some tail =>
                  simp only [Result.ok.injEq, LoopOut.done.injEq, Prod.mk.injEq, true_and]
                  have hext' : out'.extract 0 (4 * (c + 1)) = out.extract 0 (4 * c) ++ (u32ToBE4List v32).toArray := by
                    apply Array.ext
                    · simp [out', u32ToBE4List, hout_sz]; omega
                    · intro j hj1 hj2
                      simp only [Array.getElem_extract, Nat.zero_add]
                      by_cases hjlt : j < 4 * c
                      · rw [Array.getElem_append_left (by simp [hout_sz]; omega)]
                        simp only [Array.getElem_extract, Nat.zero_add]
                        dsimp only [out']
                        rw [Array.getElem_set_ne (pj := by simp [hout_sz]; omega) (h := by omega),
                            Array.getElem_set_ne (pj := by simp [hout_sz]; omega) (h := by omega),
                            Array.getElem_set_ne (pj := by simp [hout_sz]; omega) (h := by omega),
                            Array.getElem_set_ne (pj := by simp [hout_sz]; omega) (h := by omega)]
                      · rw [Array.getElem_append_right (by simp [hout_sz]; omega)]
                        have hex_sz : (out.extract 0 (4 * c)).size = 4 * c := by simp [hout_sz]; omega
                        simp only [hex_sz]
                        have h4cases : j = 4 * c ∨ j = 4 * c + 1 ∨ j = 4 * c + 2 ∨ j = 4 * c + 3 := by
                          simp [out', hout_sz] at hj1; omega
                        rcases h4cases with rfl | rfl | rfl | rfl
                        · dsimp only [out']
                          rw [Array.getElem_set_ne (pj := by simp [hout_sz]; omega) (h := by omega),
                              Array.getElem_set_ne (pj := by simp [hout_sz]; omega) (h := by omega),
                              Array.getElem_set_ne (pj := by simp [hout_sz]; omega) (h := by omega),
                              Array.getElem_set_self]
                          simp [u32ToBE4List]
                        · dsimp only [out']
                          rw [Array.getElem_set_ne (pj := by simp [hout_sz]; omega) (h := by omega),
                              Array.getElem_set_ne (pj := by simp [hout_sz]; omega) (h := by omega),
                              Array.getElem_set_self]
                          simp [u32ToBE4List]
                        · dsimp only [out']
                          rw [Array.getElem_set_ne (pj := by simp [hout_sz]; omega) (h := by omega),
                              Array.getElem_set_self]
                          simp [u32ToBE4List]
                        · simp [out', u32ToBE4List]
                  have htoArr : (u32ToBE4List v32).toArray ++ tail.toArray = (u32ToBE4List v32 ++ tail).toArray := by
                    apply Array.toList_inj.mp; simp
                  rw [hext', Array.append_assoc, htoArr]
              · have hgt : UInt64.ofNat vnat > (4294967295 : U64) := by
                  rw [hgt_iff]; exact hvle
                dsimp only [vnat] at hgt hvle
                simp only [hgt, ↓reduceIte, hvle, result_pure, result_bind_ok]

theorem z85_decode_exact (fuel : Nat) (s : OdinString)
    (hsmax : s.size ≤ i64MaxInt.toNat)
    (hfuel : (s.size > 0 ∧ s.size % 5 = 0) → s.size / 5 + 1 ≤ fuel) :
    z85_decode fuel s = .ok (z85DecodeSpec s) := by
  unfold z85_decode z85DecodeSpec
  simp only [result_pure]
  rw [sliceLen_of_le s hsmax]
  simp only [result_bind_ok]
  have h5_le : 5 ≤ i64MaxInt.toNat := by rw [i64MaxInt_toNat]; omega
  have hrem_eval : i64Rem (Int64.ofInt (Int.ofNat s.size)) (5 : I64) = .ok (Int64.ofInt (Int.ofNat (s.size % 5))) :=
    i64Rem_pos (a := s.size) (b := 5) hsmax (by omega) h5_le
  rw [hrem_eval, result_bind_ok]
  by_cases hmod : s.size % 5 = 0
  · have hrem0 : Int64.ofInt (Int.ofNat (s.size % 5)) = (0 : I64) := by rw [hmod]; rfl
    rw [hrem0]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hmod, result_bind_ok]
    by_cases h0 : s.size = 0
    · have heq0 : Int64.ofInt (Int.ofNat s.size) = (0 : I64) := by rw [h0]; rfl
      simp [heq0, h0, result_pure]
    · have hne0 : (Int64.ofInt (Int.ofNat s.size) == (0 : I64)) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        have := congrArg Int64.toInt heq
        rw [int64_toInt_ofInt_nat hsmax] at this
        have hz : (0 : I64).toInt = 0 := rfl
        omega
      have h0b : (s.size == 0) = false := beq_false_of_ne h0
      simp only [hne0, h0b, Bool.false_eq_true, ↓reduceIte]
      -- Step 1: lut init loop (128 elements -> -1)
      have hrl1 : ∀ {σ ρ : Type}, rangeLoop (σ := σ) (ρ := ρ) (0 : I64) (128 : I64) = rangeLoopNat 0 128 := by
        intro σ ρ; funext init body; unfold rangeLoop; simp
      rw [hrl1]
      have hinit := z85_lut_init_loop 128 (Nat.le_refl 128) (Vector.replicate 128 (0 : I8)) (by intro j hj; omega)
      simp only [Nat.sub_self, result_pure] at hinit
      rw [show (Int.ofNat 0) = (0 : Int) from rfl] at hinit
      rw [hinit, result_bind_ok]
      dsimp only
      -- Step 2: sliceLoop over z85Alpha -> z85LutVec
      have hsl : ∀ {σ ρ : Type}, sliceLoop (σ := σ) (ρ := ρ) z85Alpha = sliceLoopAux z85Alpha 0 := by
        intro σ ρ; funext init body; unfold sliceLoop
        have h : ¬ ((z85Alpha.size : Int) > i64MaxInt) := by
          rw [z85Alpha_size]
          have : i64MaxInt = ((2 ^ 63 - 1 : Nat) : Int) := by decide
          omega
        simp [h]
      rw [show (#[(48 : U8), (49 : U8), (50 : U8), (51 : U8), (52 : U8), (53 : U8), (54 : U8), (55 : U8), (56 : U8), (57 : U8), (97 : U8), (98 : U8), (99 : U8), (100 : U8), (101 : U8), (102 : U8), (103 : U8), (104 : U8), (105 : U8), (106 : U8), (107 : U8), (108 : U8), (109 : U8), (110 : U8), (111 : U8), (112 : U8), (113 : U8), (114 : U8), (115 : U8), (116 : U8), (117 : U8), (118 : U8), (119 : U8), (120 : U8), (121 : U8), (122 : U8), (65 : U8), (66 : U8), (67 : U8), (68 : U8), (69 : U8), (70 : U8), (71 : U8), (72 : U8), (73 : U8), (74 : U8), (75 : U8), (76 : U8), (77 : U8), (78 : U8), (79 : U8), (80 : U8), (81 : U8), (82 : U8), (83 : U8), (84 : U8), (85 : U8), (86 : U8), (87 : U8), (88 : U8), (89 : U8), (90 : U8), (46 : U8), (45 : U8), (58 : U8), (43 : U8), (61 : U8), (94 : U8), (33 : U8), (47 : U8), (42 : U8), (63 : U8), (38 : U8), (60 : U8), (62 : U8), (40 : U8), (41 : U8), (91 : U8), (93 : U8), (123 : U8), (125 : U8), (64 : U8), (37 : U8), (36 : U8), (35 : U8)] : OdinString) = z85Alpha from rfl]
      rw [hsl]
      have hlut := z85_lut_slice_loop 85 (Nat.le_refl 85)
      simp only [Nat.sub_self, z85AlphaLutPrefix_0_eq, z85AlphaLutPrefix_85_eq, result_pure] at hlut
      rw [hlut, result_bind_ok]
      dsimp only
      -- Step 3: make([]u8, (len(s)/5)*4)
      have hdiv_eval : i64Div (Int64.ofInt (Int.ofNat s.size)) (5 : I64) = .ok (Int64.ofInt (Int.ofNat (s.size / 5))) :=
        i64Div_pos (a := s.size) (b := 5) hsmax (by omega) h5_le
      rw [hdiv_eval, result_bind_ok]
      have hout_max : (s.size / 5) * 4 ≤ i64MaxInt.toNat := by omega
      have hmul_eval : Int64.ofInt (Int.ofNat (s.size / 5)) * (4 : I64) = Int64.ofInt (Int.ofNat ((s.size / 5) * 4)) :=
        int64_mul_ofNat (a := s.size / 5) (b := 4) hout_max
      rw [hmul_eval]
      unfold odinMakeSlice
      have hnonneg : ¬ (Int64.ofInt (Int.ofNat ((s.size / 5) * 4)) < (0 : I64)) := by
        rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hout_max]
        have hz : (0 : I64).toInt = 0 := by decide
        omega
      simp only [hnonneg, ↓reduceIte, int64_toInt_ofInt_nat hout_max, Int.toNat_natCast, result_bind_ok]
      -- Step 4: outer whileLoop
      have hf := hfuel ⟨by omega, hmod⟩
      have houter := z85_decode_outer_loop s hmod hsmax (s.size / 5) 0 fuel
        (Array.replicate ((s.size / 5) * 4) (0 : U8)) (by omega) hf (by simp)
      rw [sliceLen_of_le s hsmax] at houter
      have hex0 : (Array.replicate ((s.size / 5) * 4) (0 : U8)).extract 0 0 = #[] := by
        rw [Array.extract_eq_empty_iff]; exact Nat.min_le_left 0 _
      simp only [Nat.mul_zero, List.drop_zero, hex0, Array.empty_append, result_bind_ok, result_pure] at houter
      have h0eq : Int64.ofInt (Int.ofNat 0) = (0 : I64) := rfl
      rw [h0eq] at houter
      have hinner_eq :
          (fun k (t : I64 × Vector I8 128 × I64 × OdinSlice U8 × U64) =>
            sliceGet s (t.1 + k) >>= fun c =>
            (if c ≥ (128 : U8) then Result.ok true else
              fixedGet t.2.1 (u8ToU64 c) >>= fun x => Result.ok (decide (x < (0 : I8)))) >>= fun b =>
            if b = true then Result.ok (LoopStep.ret ((#[] : OdinSlice U8), false))
            else
              fixedGet t.2.1 (u8ToU64 c) >>= fun x =>
              Result.ok (LoopStep.cont (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2 * (85 : U64) + i8ToU64 x)))
          =
          (fun k (t : I64 × Vector I8 128 × I64 × OdinSlice U8 × U64) => do
            let c ← sliceGet s (t.1 + k)
            if c ≥ (128 : U8) then
              if True then Result.ok (LoopStep.ret ((#[] : OdinSlice U8), false))
              else do
                let x ← fixedGet t.2.1 (u8ToU64 c)
                Result.ok (LoopStep.cont (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2 * (85 : U64) + i8ToU64 x))
            else do
              let x ← fixedGet t.2.1 (u8ToU64 c)
              if decide (x < (0 : I8)) = true then Result.ok (LoopStep.ret ((#[] : OdinSlice U8), false))
              else do
                let x ← fixedGet t.2.1 (u8ToU64 c)
                Result.ok (LoopStep.cont (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2 * (85 : U64) + i8ToU64 x))) := by
        funext k t
        cases sliceGet s (t.1 + k) with
        | ub m => rfl
        | ok c =>
          simp only [result_bind_ok]
          by_cases hc : c ≥ (128 : U8)
          · simp [hc, result_bind_ok]
          · simp only [hc, ↓reduceIte]
            cases fixedGet t.2.1 (u8ToU64 c) with
            | ub m => rfl
            | ok x => simp [result_bind_ok]
      have houter' :
          whileLoop fuel
            (fun st : I64 × Vector I8 128 × I64 × OdinSlice U8 => Result.ok (decide (st.1 < Int64.ofInt (Int.ofNat s.size))))
            (fun st : I64 × Vector I8 128 × I64 × OdinSlice U8 => do
              match ← rangeLoop (0 : I64) (5 : I64) (st.1, st.2.1, st.2.2.1, st.2.2.2, (0 : U64))
                (fun k t =>
                  sliceGet s (t.1 + k) >>= fun c =>
                  (if c ≥ (128 : U8) then Result.ok true else
                    fixedGet t.2.1 (u8ToU64 c) >>= fun x => Result.ok (decide (x < (0 : I8)))) >>= fun b =>
                  if b = true then Result.ok (LoopStep.ret ((#[] : OdinSlice U8), false))
                  else
                    fixedGet t.2.1 (u8ToU64 c) >>= fun x =>
                    Result.ok (LoopStep.cont (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2 * (85 : U64) + i8ToU64 x))) with
              | .ret r => Result.ok (LoopStep.ret r)
              | .done d =>
                if d.2.2.2.2 > (4294967295 : U64) then Result.ok (LoopStep.ret ((#[] : OdinSlice U8), false))
                else do
                  let out' ← sliceStoreU32BE d.2.2.2.1 d.2.2.1 (u64ToU32 d.2.2.2.2)
                  Result.ok (LoopStep.cont (d.1 + (5 : I64), d.2.1, d.2.2.1 + (4 : I64), out')))
            ((0 : I64), z85LutVec, (0 : I64), Array.replicate ((s.size / 5) * 4) (0 : U8))
          = match z85DecodeChunksAux s.toList with
            | none => Result.ok (LoopOut.ret ((#[] : OdinSlice U8), false))
            | some tail => Result.ok (LoopOut.done (Int64.ofInt (Int.ofNat s.size), z85LutVec, Int64.ofInt (Int.ofNat ((s.size / 5) * 4)), tail.toArray)) := by
        rw [hinner_eq]; exact houter
      refine (congrArg (fun r => r >>= fun x => match x with
        | LoopOut.ret r => Result.ok r
        | LoopOut.done d => Result.ok (d.2.2.2, true)) houter').trans ?_
      cases hres : z85DecodeChunksAux s.toList <;> simp [result_bind_ok, result_pure]
  · have hrem_ne : (Int64.ofInt (Int.ofNat (s.size % 5)) != (0 : I64)) = true := by
      rw [bne_iff_ne]
      intro heq
      have := congrArg Int64.toInt heq
      rw [int64_toInt_ofInt_nat (by simp [i64MaxInt]; omega)] at this
      simp at this; omega
    have hmod_bne : (s.size % 5 != 0) = true := bne_iff_ne.mpr hmod
    simp only [hrem_ne, ↓reduceIte, hmod_bne, result_bind_ok, result_pure]

/-! ## Crown-Jewel Z85 Universal Round-Trip (Including Empty Slice) -/

/-- Full Odin-to-Odin Z85 round-trip for ALL 4-byte-aligned binary payloads (including empty `#[]`). -/
theorem z85_roundtrip (f1 f2 : Nat) (src : OdinSlice U8)
    (hmod : src.size % 4 = 0)
    (hmax : (src.size / 4) * 5 ≤ i64MaxInt.toNat)
    (hf1 : max 6 (src.size / 4 + 1) ≤ f1)
    (hf2 : src.size / 4 + 1 ≤ f2) :
    ∃ enc : OdinString,
      z85_encode f1 src = .ok (enc, true) ∧
      enc.size = (src.size / 4) * 5 ∧
      z85_decode f2 enc = .ok (src, true) := by
  have hsrc_max : src.size ≤ i64MaxInt.toNat := by omega
  have henc := z85_encode_exact f1 src hmax hsrc_max (fun _ => hf1)
  unfold z85EncodeSpec at henc
  simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at henc
  let enc := (z85EncodeChunksAux src.toList).toArray
  have henc_sz : enc.size = (src.size / 4) * 5 := by
    simp [enc, z85_encode_chunks_len src.toList (by simpa using hmod)]
  have hdec := z85_decode_exact f2 enc (by omega) (fun _ => by rw [henc_sz]; omega)
  unfold z85DecodeSpec at hdec
  have hmod_enc : enc.size % 5 = 0 := by omega
  simp only [hmod_enc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases h0 : src.size = 0
  · have hsrc_empty : src = #[] := Array.eq_empty_of_size_eq_zero h0
    subst hsrc_empty
    have henc_empty : enc = #[] := by simp [enc, z85EncodeChunksAux]
    simp only [henc_empty] at henc hdec ⊢
    exact ⟨#[], henc, rfl, by simpa using hdec⟩
  · have hne_enc : enc.size ≠ 0 := by omega
    simp only [beq_false_of_ne hne_enc, Bool.false_eq_true, ↓reduceIte] at hdec
    have hrt := z85_chunks_roundtrip src.toList (by simpa using hmod)
    have hlist : enc.toList = z85EncodeChunksAux src.toList := by simp [enc]
    rw [hlist, hrt] at hdec
    simp only [Array.toArray_toList] at hdec
    exact ⟨enc, henc, henc_sz, hdec⟩

/-- Post-fix symmetry: `z85_encode` and `z85_decode` both succeed on empty slices,
    restoring the universal empty-input round-trip (`z85_decode "" == (#[], true)`). -/
theorem z85_encode_decode_empty_roundtrip (f1 f2 : Nat) (hf1 : 6 ≤ f1) :
    z85_encode f1 #[] = .ok (#[], true) ∧
    z85_decode f2 #[] = .ok (#[], true) := by
  refine ⟨?_, ?_⟩
  · have h := z85_encode_exact f1 #[] (by simp [i64MaxInt]) (by simp [i64MaxInt]) (by intro _; simp; omega)
    simpa [z85EncodeSpec, z85EncodeChunksAux] using h
  · have h := z85_decode_exact f2 #[] (by simp [i64MaxInt]) (by intro ⟨h, _⟩; simp at h)
    simpa [z85DecodeSpec] using h

/-- Exact Z85 validation: length rejection, ZeroMQ RFC 32 test vector (`HelloWorld`),
    exact `u32` overflow boundary (`"%nSc0"` accepted = `0xFFFFFFFF`, `"%nSc1"` / `"#####"` / `"{{{{{"` rejected),
    and invalid ASCII / non-ASCII rejection. -/
theorem z85_vectors_and_overflow_boundary :
    -- ZeroMQ RFC 32 golden vector: 0x864FD26FB559F75B <-> "HelloWorld"
    z85_encode 10 #[0x86, 0x4F, 0xD2, 0x6F, 0xB5, 0x59, 0xF7, 0x5B] =
      .ok (#[72, 101, 108, 108, 111, 87, 111, 114, 108, 100], true) ∧
    z85_decode 10 #[72, 101, 108, 108, 111, 87, 111, 114, 108, 100] =
      .ok (#[0x86, 0x4F, 0xD2, 0x6F, 0xB5, 0x59, 0xF7, 0x5B], true) ∧
    -- Exact u32 max boundary: "%nSc0" == 0xFFFFFFFF accepted
    z85_decode 10 #[37, 110, 83, 99, 48] = .ok (#[0xFF, 0xFF, 0xFF, 0xFF], true) ∧
    -- 0x1_0000_0000 ("%nSc1"), 85^5 - 1 ("#####"), and "$$$$$" rejected
    z85_decode 10 #[37, 110, 83, 99, 49] = .ok (#[], false) ∧
    z85_decode 10 #[35, 35, 35, 35, 35] = .ok (#[], false) ∧
    z85_decode 10 #[36, 36, 36, 36, 36] = .ok (#[], false) ∧
    -- Invalid ASCII (' ', '~') and non-ASCII (0x80) rejected
    z85_decode 10 #[32, 48, 48, 48, 48] = .ok (#[], false) ∧
    z85_decode 10 #[126, 48, 48, 48, 48] = .ok (#[], false) ∧
    z85_decode 10 #[0x80, 48, 48, 48, 48] = .ok (#[], false) ∧
    -- Non-multiple-of-4 / non-multiple-of-5 rejected
    z85_encode 10 #[1, 2, 3] = .ok (#[], false) ∧
    z85_decode 10 #[48, 48, 48, 48] = .ok (#[], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [z85_encode_exact 10 _ (by simp [i64MaxInt]) (by simp [i64MaxInt]) (by intro _; simp)]; decide
  · rw [z85_decode_exact 10 _ (by simp [i64MaxInt]) (by intro _; simp)]; decide
  · rw [z85_decode_exact 10 _ (by simp [i64MaxInt]) (by intro _; simp)]; decide
  · rw [z85_decode_exact 10 _ (by simp [i64MaxInt]) (by intro _; simp)]; decide
  · rw [z85_decode_exact 10 _ (by simp [i64MaxInt]) (by intro _; simp)]; decide
  · rw [z85_decode_exact 10 _ (by simp [i64MaxInt]) (by intro _; simp)]; decide
  · rw [z85_decode_exact 10 _ (by simp [i64MaxInt]) (by intro _; simp)]; decide
  · rw [z85_decode_exact 10 _ (by simp [i64MaxInt]) (by intro _; simp)]; decide
  · rw [z85_decode_exact 10 _ (by simp [i64MaxInt]) (by intro _; simp)]; decide
  · rw [z85_encode_exact 10 _ (by simp [i64MaxInt]) (by simp [i64MaxInt]) (by intro h; simp at h)]; decide
  · rw [z85_decode_exact 10 _ (by simp [i64MaxInt]) (by intro ⟨_, h⟩; simp at h)]; decide

/-! ## `parse_delta_commit_version` Exactness Proof -/

private theorem strings_has_suffix_exact (s suffix : OdinString)
    (hs : s.size ≤ i64MaxInt.toNat) (hsuf : suffix.size ≤ i64MaxInt.toNat) :
    strings_has_suffix s suffix =
      .ok (decide (suffix.size ≤ s.size) && (s.extract (s.size - suffix.size) s.size == suffix)) := by
  unfold strings_has_suffix
  rw [sliceLen_of_le s hs, result_bind_ok, sliceLen_of_le suffix hsuf, result_bind_ok]
  by_cases hle : suffix.size ≤ s.size
  · have hge : Int64.ofInt (Int.ofNat s.size) >= Int64.ofInt (Int.ofNat suffix.size) := by
      show Int64.ofInt (Int.ofNat suffix.size) ≤ Int64.ofInt (Int.ofNat s.size)
      rw [Int64.le_iff_toInt_le, int64_toInt_ofInt_nat hsuf, int64_toInt_ofInt_nat hs]; omega
    simp only [hge, ↓reduceIte, decide_true, Bool.true_and, result_bind_ok]
    have hsub : Int64.ofInt (Int.ofNat s.size) - Int64.ofInt (Int.ofNat suffix.size) =
        Int64.ofInt (Int.ofNat (s.size - suffix.size)) := by
      apply Int64.toInt_inj.mp
      rw [Int64.toInt_sub, int64_toInt_ofInt_nat hs, int64_toInt_ofInt_nat hsuf,
          int64_toInt_ofInt_nat (by omega)]
      have hdiff : (s.size : Int) - (suffix.size : Int) = ((s.size - suffix.size : Nat) : Int) := by omega
      have hs' : s.size < 2 ^ 63 := by rw [i64MaxInt_toNat] at hs; omega
      rw [hdiff]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hsub, sliceSub_ofNat s (by omega) (Nat.le_refl _) hs, result_bind_ok, result_pure]
    simp [hle]
  · have hnge : ¬ (Int64.ofInt (Int.ofNat s.size) >= Int64.ofInt (Int.ofNat suffix.size)) := by
      intro h
      have h' : Int64.ofInt (Int.ofNat suffix.size) ≤ Int64.ofInt (Int.ofNat s.size) := h
      rw [Int64.le_iff_toInt_le, int64_toInt_ofInt_nat hsuf, int64_toInt_ofInt_nat hs] at h'
      omega
    simp only [hnge, ↓reduceIte, result_pure, result_bind_ok, decide_eq_false hle, Bool.false_and]

private theorem digits_sliceLoop_exact (stem : OdinString) :
    ∀ (rem : Nat) (hrem : rem ≤ stem.size),
      sliceLoopAux (ρ := I64 × OdinBool) stem (stem.size - rem) stem
        (fun ch _ st => do
          if (ch < (48 : U8)) || (ch > (57 : U8)) then
            return LoopStep.ret ((0 : I64), false)
          return LoopStep.cont st)
      = if (stem.toList.drop (stem.size - rem)).all isAsciiDigit then
          .ok (.done stem)
        else
          .ok (.ret ((0 : I64), false)) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    rw [sliceLoopAux]
    have hge : ¬ (stem.size - 0 < stem.size) := by omega
    simp [hge, ← Array.length_toList]
  | succ r ih =>
    intro hr
    have hk : stem.size - (r + 1) < stem.size := by omega
    rw [sliceLoopAux]
    simp only [hk, ↓reduceDIte, result_bind_ok, result_pure]
    have hdrop : stem.toList.drop (stem.size - (r + 1)) = (stem[stem.size - (r + 1)]'hk) :: stem.toList.drop (stem.size - r) := by
      have h1 := List.drop_eq_getElem_cons (l := stem.toList) (i := stem.size - (r + 1)) (by simp; omega)
      have h2 : stem.size - (r + 1) + 1 = stem.size - r := by omega
      rw [h1, h2]; rfl
    rw [hdrop, List.all_cons]
    by_cases hdig : isAsciiDigit (stem[stem.size - (r + 1)]'hk) = true
    · have hbad : ((stem[stem.size - (r + 1)]'hk < (48 : U8)) || (stem[stem.size - (r + 1)]'hk > (57 : U8))) = false := by
        unfold isAsciiDigit at hdig
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdig
        rcases hdig with ⟨h1, h2⟩
        have h1' : ¬ (stem[stem.size - (r + 1)]'hk < (48 : U8)) := by
          rw [UInt8.lt_iff_toNat_lt]; have h1n : 48 ≤ (stem[stem.size - (r + 1)]'hk).toNat := h1; have : (48 : U8).toNat = 48 := rfl; omega
        have h2' : ¬ (stem[stem.size - (r + 1)]'hk > (57 : U8)) := by
          show ¬ ((57 : U8) < stem[stem.size - (r + 1)]'hk)
          rw [UInt8.lt_iff_toNat_lt]; have h2n : (stem[stem.size - (r + 1)]'hk).toNat ≤ 57 := h2; have : (57 : U8).toNat = 57 := rfl; omega
        simp only [h1', h2', decide_false, Bool.or_self]
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, hdig, Bool.true_and, result_bind_ok]
      have hidx : stem.size - (r + 1) + 1 = stem.size - r := by omega
      rw [hidx]
      exact ih (by omega)
    · have hbad : ((stem[stem.size - (r + 1)]'hk < (48 : U8)) || (stem[stem.size - (r + 1)]'hk > (57 : U8))) = true := by
        unfold isAsciiDigit at hdig
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hdig
        by_cases h1 : (48 : U8) ≤ stem[stem.size - (r + 1)]'hk
        · have h2 : ¬ (stem[stem.size - (r + 1)]'hk ≤ (57 : U8)) := hdig h1
          have hgt : stem[stem.size - (r + 1)]'hk > (57 : U8) := by
            show (57 : U8) < stem[stem.size - (r + 1)]'hk
            rw [UInt8.lt_iff_toNat_lt]
            rw [UInt8.le_iff_toNat_le] at h2
            have : (57 : U8).toNat = 57 := rfl; omega
          simp [hgt]
        · have hlt : stem[stem.size - (r + 1)]'hk < (48 : U8) := by
            rw [UInt8.lt_iff_toNat_lt]
            rw [UInt8.le_iff_toNat_le] at h1
            have : (48 : U8).toNat = 48 := rfl; omega
          simp [hlt]
      simp only [hbad, ↓reduceIte, hdig, Bool.false_and, result_bind_ok, result_pure]
      rfl

private theorem odinParseIntLoop_digits (stem : OdinString)
    (hall : stem.toList.all isAsciiDigit = true) :
    ∀ (rem : Nat) (hrem : rem ≤ stem.size) (acc : Nat) (digs : Nat),
      acc ≤ i64MaxInt.toNat →
      (digs > 0 ∨ rem > 0) →
      let finalNat := (stem.toList.drop (stem.size - rem)).foldl (fun a b => a * 10 + (b.toNat - 48)) acc
      let res := odinParseIntLoop stem 10 false (stem.size - rem) (Int.ofNat acc) digs rem
      (res.2 = true ↔ finalNat ≤ i64MaxInt.toNat) ∧
      (res.2 = true → res.1 = Int64.ofInt (Int.ofNat finalNat)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ acc digs hacc hdig
    have hd : digs > 0 := by omega
    simp only [odinParseIntLoop, Nat.sub_zero, ← Array.length_toList, List.drop_length, List.foldl_nil,
      beq_self_eq_true, decide_eq_true hd, Bool.and_true, true_iff, forall_const]
    exact ⟨hacc, trivial⟩
  | succ r ih =>
    intro hr acc digs hacc _
    have hk : stem.size - (r + 1) < stem.size := by omega
    have hdig_k : isAsciiDigit (stem[stem.size - (r + 1)]'hk) = true := by
      have hmem : stem[stem.size - (r + 1)]'hk ∈ stem.toList := by
        have := Array.getElem_mem hk
        exact Array.mem_toList_iff.mpr this
      exact List.all_eq_true.mp hall (stem[stem.size - (r + 1)]'hk) hmem
    unfold isAsciiDigit at hdig_k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdig_k
    rcases hdig_k with ⟨hb_lo, hb_hi⟩
    have hb_lo' : 48 ≤ (stem[stem.size - (r + 1)]'hk).toNat := hb_lo
    have hb_hi' : (stem[stem.size - (r + 1)]'hk).toNat ≤ 57 := hb_hi
    have hne95 : (stem[stem.size - (r + 1)]'hk == (95 : U8)) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq; have := congrArg UInt8.toNat heq; simp at this; omega
    have hdv : odinDigitVal (stem[stem.size - (r + 1)]'hk) = (stem[stem.size - (r + 1)]'hk).toNat - 48 := by
      unfold odinDigitVal
      have hge : decide (stem[stem.size - (r + 1)]'hk >= (48 : U8)) = true := decide_eq_true hb_lo
      have hle : decide (stem[stem.size - (r + 1)]'hk <= (57 : U8)) = true := decide_eq_true hb_hi
      simp only [hge, hle, Bool.and_self, ↓reduceIte]
      rw [UInt8.toNat_sub_of_le (stem[stem.size - (r + 1)]'hk) (48 : U8) hb_lo]; rfl
    have hdrop : stem.toList.drop (stem.size - (r + 1)) = (stem[stem.size - (r + 1)]'hk) :: stem.toList.drop (stem.size - r) := by
      have h1 := List.drop_eq_getElem_cons (l := stem.toList) (i := stem.size - (r + 1)) (by simp; omega)
      have h2 : stem.size - (r + 1) + 1 = stem.size - r := by omega
      rw [h1, h2]; rfl
    simp only [odinParseIntLoop, hk, ↓reduceDIte, hne95, Bool.false_eq_true, ↓reduceIte, hdv]
    have hnotge : ¬ (((((stem[stem.size - (r + 1)]'hk).toNat - 48 : Nat) : Int)) ≥ (10 : Int)) := by omega
    simp only [hnotge, ↓reduceIte]
    let nextNat := acc * 10 + ((stem[stem.size - (r + 1)]'hk).toNat - 48)
    have hnext_eq : Int.ofNat acc * 10 + (((stem[stem.size - (r + 1)]'hk).toNat - 48 : Nat) : Int) = Int.ofNat nextNat := by
      change (acc : Int) * 10 + (((stem[stem.size - (r + 1)]'hk).toNat - 48 : Nat) : Int) = (nextNat : Int)
      simp only [nextNat]; omega
    rw [hnext_eq, hdrop, List.foldl_cons]
    have hfold_mono : ∀ (l : List U8) (a : Nat),
        a ≤ l.foldl (fun x b => x * 10 + (b.toNat - 48)) a := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons b bs ihl =>
        intro a; simp only [List.foldl_cons]
        exact Nat.le_trans (by omega) (ihl _)
    by_cases hnext_le : nextNat ≤ i64MaxInt.toNat
    · have hnotov : (Int.ofNat nextNat < i64MinInt || Int.ofNat nextNat > i64MaxInt) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        rw [i64MaxInt_toNat] at hnext_le
        have hmin : i64MinInt = -(2 ^ 63 : Int) := by decide
        have hmax : i64MaxInt = ((2 ^ 63 - 1 : Nat) : Int) := by decide
        rw [hmin, hmax]
        change ¬ ((nextNat : Int) < -(2 ^ 63 : Int)) ∧ ¬ ((nextNat : Int) > ((2 ^ 63 - 1 : Nat) : Int))
        omega
      simp only [hnotov, Bool.false_eq_true, ↓reduceIte]
      have hidx : stem.size - (r + 1) + 1 = stem.size - r := by omega
      rw [hidx]
      simpa only [nextNat] using ih (by omega) nextNat (digs + 1) hnext_le (Or.inl (by omega))
    · have hov : (Int.ofNat nextNat < i64MinInt || Int.ofNat nextNat > i64MaxInt) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        right
        rw [i64MaxInt_toNat] at hnext_le
        have hmax : i64MaxInt = ((2 ^ 63 - 1 : Nat) : Int) := by decide
        rw [hmax]
        change (nextNat : Int) > ((2 ^ 63 - 1 : Nat) : Int)
        omega
      simp only [hov, ↓reduceIte, Bool.false_eq_true, false_iff]
      refine ⟨?_, fun h => False.elim h⟩
      have hmono : nextNat ≤ (stem.toList.drop (stem.size - r)).foldl (fun a b => a * 10 + (b.toNat - 48)) nextNat :=
        hfold_mono (stem.toList.drop (stem.size - r)) nextNat
      dsimp only [nextNat] at hmono hnext_le ⊢
      rw [i64MaxInt_toNat] at *; omega

theorem parse_delta_commit_version_exact (filename : OdinString)
    (hmax : filename.size ≤ i64MaxInt.toNat) :
    ∃ r : I64 × OdinBool,
      parse_delta_commit_version filename = .ok r ∧
      (r.2 = true ↔ (parseDeltaCommitVersionSpec filename).isSome) ∧
      (r.2 = true → parseDeltaCommitVersionSpec filename = some r.1) := by
  unfold parse_delta_commit_version parseDeltaCommitVersionSpec
  simp only [result_pure]
  rw [show (#[(46 : U8), (106 : U8), (115 : U8), (111 : U8), (110 : U8)] : OdinString) = jsonSuffix from rfl]
  rw [strings_has_suffix_exact filename jsonSuffix hmax (by simp [jsonSuffix, i64MaxInt])]
  simp only [result_bind_ok]
  have hsuf_sz : jsonSuffix.size = 5 := rfl
  by_cases hsuf : 5 ≤ filename.size ∧ (filename.extract (filename.size - 5) filename.size == jsonSuffix) = true
  · rcases hsuf with ⟨hge5, hmatch⟩
    have hcond : (decide (jsonSuffix.size ≤ filename.size) && (filename.extract (filename.size - jsonSuffix.size) filename.size == jsonSuffix)) = true := by
      simp [hsuf_sz, hge5, hmatch]
    simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [sliceLen_of_le filename hmax]
    simp only [result_bind_ok]
    have hsub5 : Int64.ofInt (Int.ofNat filename.size) - (5 : I64) = Int64.ofInt (Int.ofNat (filename.size - 5)) := by
      apply Int64.toInt_inj.mp
      rw [Int64.toInt_sub, int64_toInt_ofInt_nat hmax, int64_toInt_ofInt_nat (by omega)]
      have h5 : (5 : I64).toInt = 5 := rfl
      rw [h5]
      have : (filename.size : Int) - 5 = ((filename.size - 5 : Nat) : Int) := by omega
      rw [this]
      exact Int.bmod_eq_of_le (by omega) (by rw [i64MaxInt_toNat] at hmax; omega)
    rw [hsub5, show (0 : I64) = Int64.ofInt (Int.ofNat 0) from rfl,
        sliceSub_ofNat filename (by omega) (by omega) (by omega)]
    simp only [result_bind_ok]
    let stem := filename.extract 0 (filename.size - 5)
    have hstem_sz : stem.size = filename.size - 5 := by simp [stem]
    rw [sliceLen_of_le stem (by omega)]
    simp only [result_bind_ok]
    by_cases hlen25 : filename.size = 25
    · have hstem20 : stem.size = 20 := by omega
      have hne20 : (Int64.ofInt (Int.ofNat stem.size) != (20 : I64)) = false := by
        rw [hstem20]; rfl
      simp only [hne20, Bool.false_eq_true, ↓reduceIte]
      have hsl : ∀ {σ ρ : Type}, sliceLoop (σ := σ) (ρ := ρ) stem = sliceLoopAux stem 0 := by
        intro σ ρ; funext init body; unfold sliceLoop
        have : ¬ ((stem.size : Int) > i64MaxInt) := by
          have : i64MaxInt = ((2 ^ 63 - 1 : Nat) : Int) := by decide
          omega
        simp [this]
      rw [hsl]
      have hdigs := digits_sliceLoop_exact stem stem.size (Nat.le_refl _)
      simp only [Nat.sub_self, List.drop_zero, result_pure] at hdigs
      have hdigs' : (sliceLoopAux stem 0 (filename.extract 0 (filename.size - 5)) fun ch _ st =>
          if (decide (ch < 48) || decide (ch > 57)) = true then Result.ok (LoopStep.ret (Int64.ofInt (Int.ofNat 0), false))
          else Result.ok (LoopStep.cont st)) =
          if stem.toList.all isAsciiDigit = true then Result.ok (LoopOut.done stem) else Result.ok (LoopOut.ret (0, false)) := hdigs
      rw [hdigs']
      by_cases hall : stem.toList.all isAsciiDigit = true
      · simp only [hall, ↓reduceIte, result_bind_ok]
        unfold odinStrconvParseInt
        have h10 : (10 : I64).toInt = 10 := rfl
        have hsz0 : (stem.size == 0) = false := beq_false_of_ne (by omega)
        have h1lt : 1 < stem.size := by omega
        have h0_dig : isAsciiDigit (stem[0]' (by omega)) = true := by
          exact List.all_eq_true.mp hall _ (Array.mem_toList_iff.mpr (Array.getElem_mem (by omega)))
        have hne45 : stem[0]'(by omega) ≠ (45 : U8) := by
          unfold isAsciiDigit at h0_dig; simp only [Bool.and_eq_true, decide_eq_true_eq] at h0_dig
          have h48 : 48 ≤ (stem[0]'(by omega)).toNat := UInt8.le_iff_toNat_le.mp h0_dig.1
          intro heq; have h1 := congrArg UInt8.toNat heq; have h2 : (45 : U8).toNat = 45 := rfl; omega
        have hne43 : stem[0]'(by omega) ≠ (43 : U8) := by
          unfold isAsciiDigit at h0_dig; simp only [Bool.and_eq_true, decide_eq_true_eq] at h0_dig
          have h48 : 48 ≤ (stem[0]'(by omega)).toNat := UInt8.le_iff_toNat_le.mp h0_dig.1
          intro heq; have h1 := congrArg UInt8.toNat heq; have h2 : (43 : U8).toNat = 43 := rfl; omega
        simp only [h10, show ((10 : Int) < 1 || (10 : Int) > 16) = false by decide, Bool.false_eq_true, ↓reduceIte,
          hsz0, h1lt, ↓reduceDIte, hne45, hne43, beq_iff_eq, Nat.sub_zero]
        have hparse := odinParseIntLoop_digits stem hall stem.size (Nat.le_refl _) 0 0 (by simp [i64MaxInt]) (Or.inr (by omega))
        simp only [Nat.sub_self, List.drop_zero] at hparse
        rw [show (Int.ofNat 0) = (0 : Int) from rfl] at hparse
        refine ⟨odinParseIntLoop stem 10 false 0 0 0 stem.size, rfl, ?_, ?_⟩
        · have hstem_eq : filename.extract 0 20 = stem := by simp [stem, hlen25]
          have hmatch' : (filename.extract 20 25 == jsonSuffix) = true := by simpa [hlen25] using hmatch
          simp only [hlen25, beq_self_eq_true, hmatch', hstem_eq, hall, Bool.and_self, ↓reduceIte, decimalNatOfBytes]
          rw [hparse.1]
          split <;> simp_all
        · intro hok
          have hstem_eq : filename.extract 0 20 = stem := by simp [stem, hlen25]
          have hmatch' : (filename.extract 20 25 == jsonSuffix) = true := by simpa [hlen25] using hmatch
          have hle := hparse.1.mp hok
          have hval := hparse.2 hok
          simp only [hlen25, beq_self_eq_true, hmatch', hstem_eq, hall, Bool.and_self, ↓reduceIte, decimalNatOfBytes, hle]
          rw [hval]
      · simp only [hall, Bool.false_eq_true, ↓reduceIte, result_bind_ok]
        refine ⟨(0, false), rfl, ?_, by intro h; cases h⟩
        have hstem_eq : filename.extract 0 20 = stem := by simp [stem, hlen25]
        simp [hlen25, hstem_eq, hall]
    · have hne20 : (Int64.ofInt (Int.ofNat stem.size) != (20 : I64)) = true := by
        simp only [bne_iff_ne]
        intro heq
        have := congrArg Int64.toInt heq
        rw [int64_toInt_ofInt_nat (by omega)] at this
        have h20 : (20 : I64).toInt = 20 := rfl
        rw [h20] at this; omega
      simp only [hne20, ↓reduceIte]
      exact ⟨(0, false), rfl, by simp [hlen25], by intro h; cases h⟩
  · have hcond : (decide (jsonSuffix.size ≤ filename.size) && (filename.extract (filename.size - jsonSuffix.size) filename.size == jsonSuffix)) = false := by
      simp only [hsuf_sz, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h5 : 5 ≤ filename.size
      · right; cases he : (filename.extract (filename.size - 5) filename.size == jsonSuffix)
        · rfl
        · exact absurd ⟨h5, he⟩ hsuf
      · left; exact h5
    simp only [hcond, Bool.not_false, ↓reduceIte]
    refine ⟨(0, false), rfl, ?_, by intro h; cases h⟩
    by_cases h25 : filename.size = 25
    · have hnm : (filename.extract 20 25 == jsonSuffix) = false := by
        cases he : (filename.extract 20 25 == jsonSuffix)
        · rfl
        · exact absurd ⟨by omega, by simpa [h25] using he⟩ hsuf
      simp [h25, hnm]
    · simp [h25]

theorem parse_delta_commit_version_vectors :
    parse_delta_commit_version
      #[48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 46, 106, 115, 111, 110]
      = .ok (0, true) ∧
    parse_delta_commit_version
      #[48, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 55, 46, 106, 115, 111, 110]
      = .ok (Int64.ofInt i64MaxInt, true) ∧
    (∃ v, parse_delta_commit_version
      #[48, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56, 46, 106, 115, 111, 110]
      = .ok (v, false)) ∧
    (∃ v, parse_delta_commit_version
      #[48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 46, 106, 115, 111, 110]
      = .ok (v, false)) ∧
    (∃ v, parse_delta_commit_version
      #[45, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 49, 46, 106, 115, 111, 110]
      = .ok (v, false)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨v, b⟩, heq, hiff, hval⟩ := parse_delta_commit_version_exact
      #[48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 46, 106, 115, 111, 110]
      (by rw [i64MaxInt_toNat]; decide)
    have hsp : parseDeltaCommitVersionSpec #[48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 46, 106, 115, 111, 110] = some (0 : I64) := by decide
    have hb : b = true := hiff.mpr (by rw [hsp]; rfl)
    have hv : v = (0 : I64) := Option.some.inj (by rw [← hval hb, hsp])
    rw [heq, hb, hv]
  · obtain ⟨⟨v, b⟩, heq, hiff, hval⟩ := parse_delta_commit_version_exact
      #[48, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 55, 46, 106, 115, 111, 110]
      (by rw [i64MaxInt_toNat]; decide)
    have hsp : parseDeltaCommitVersionSpec #[48, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 55, 46, 106, 115, 111, 110] = some (Int64.ofInt i64MaxInt) := by decide
    have hb : b = true := hiff.mpr (by rw [hsp]; rfl)
    have hv : v = Int64.ofInt i64MaxInt := Option.some.inj (by rw [← hval hb, hsp])
    rw [heq, hb, hv]
  · obtain ⟨⟨v, b⟩, heq, hiff, _⟩ := parse_delta_commit_version_exact
      #[48, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56, 46, 106, 115, 111, 110]
      (by rw [i64MaxInt_toNat]; decide)
    have hsp : parseDeltaCommitVersionSpec #[48, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56, 46, 106, 115, 111, 110] = none := by decide
    have hb : b = false := by cases b with | false => rfl | true => exact absurd (hiff.mp rfl) (by rw [hsp]; decide)
    exact ⟨v, by rw [heq, hb]⟩
  · obtain ⟨⟨v, b⟩, heq, hiff, _⟩ := parse_delta_commit_version_exact
      #[48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 46, 106, 115, 111, 110]
      (by rw [i64MaxInt_toNat]; decide)
    have hsp : parseDeltaCommitVersionSpec #[48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 46, 106, 115, 111, 110] = none := by decide
    have hb : b = false := by cases b with | false => rfl | true => exact absurd (hiff.mp rfl) (by rw [hsp]; decide)
    exact ⟨v, by rw [heq, hb]⟩
  · obtain ⟨⟨v, b⟩, heq, hiff, _⟩ := parse_delta_commit_version_exact
      #[45, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 49, 46, 106, 115, 111, 110]
      (by rw [i64MaxInt_toNat]; decide)
    have hsp : parseDeltaCommitVersionSpec #[45, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 49, 46, 106, 115, 111, 110] = none := by decide
    have hb : b = false := by cases b with | false => rfl | true => exact absurd (hiff.mp rfl) (by rw [hsp]; decide)
    exact ⟨v, by rw [heq, hb]⟩

/-! ## `eval_cell_less` Exactness & Non-Float Order Properties -/

theorem eval_cell_less_exact (a b : eval_Cell) :
    eval_cell_less a b = .ok (evalCellLessSpec a b) := by
  unfold eval_cell_less evalCellLessSpec
  cases ha : a.kind <;> cases hb : b.kind <;> simp [result_pure, result_bind_ok]

theorem eval_cell_less_nonfloat_irrefl_and_cross_kind (a b : eval_Cell) :
    (a.kind ≠ b.kind → eval_cell_less a b = .ok false) ∧
    (a.kind ≠ .FLOAT → eval_cell_less a a = .ok false) := by
  refine ⟨?_, ?_⟩
  · intro hne
    rw [eval_cell_less_exact]
    unfold evalCellLessSpec
    simp [hne]
  · intro hnf
    rw [eval_cell_less_exact]
    unfold evalCellLessSpec
    cases hk : a.kind with
    | NULL => simp
    | INT => simp [Int64.lt_irrefl]
    | FLOAT => exact absurd hk hnf
    | BOOL => cases a.b <;> simp
    | STRING =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      have hcmp : odinStringCompare a.s a.s = (0 : I64) := by
        unfold odinStringCompare
        have haux : ∀ (rem : Nat), rem ≤ a.s.size →
            odinStringCompareAux a.s a.s (a.s.size - rem) = (0 : I64) := by
          intro rem
          induction rem with
          | zero =>
            intro _
            rw [odinStringCompareAux]
            simp
          | succ r ih =>
            intro hr
            rw [odinStringCompareAux]
            have hlt : a.s.size - (r + 1) < a.s.size := by omega
            have hnext : a.s.size - (r + 1) + 1 = a.s.size - r := by omega
            simp only [hlt, and_self, ↓reduceDIte, UInt8.lt_irrefl, ↓reduceIte, hnext]
            exact ih (by omega)
        simpa using haux a.s.size (Nat.le_refl _)
      rw [hcmp]
      decide

end TinyQueryVerified.Stage28DeltaProof
