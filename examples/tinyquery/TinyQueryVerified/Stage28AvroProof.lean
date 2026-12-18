import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28AvroCaptured
import TinyQueryVerified.Stage28AvroSpec

open LeadinTrusted
open TinyQueryVerified.Stage28AvroCaptured
open TinyQueryVerified.Stage28AvroSpec

namespace TinyQueryVerified.Stage28AvroProof

/-! ## Basic Helper Lemmas -/

private theorem result_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

private theorem result_bind_ub {α β : Type} (m : String) (f : α → Result β) :
    ((Result.ub m : Result α) >>= f) = Result.ub m := rfl

private theorem result_pure {α : Type} (x : α) :
    (pure x : Result α) = Result.ok x := rfl

private theorem i64MaxInt_toNat : i64MaxInt.toNat = 2 ^ 63 - 1 := by decide

private theorem int64_toInt_ofInt_nat {n : Nat} (hn : n ≤ i64MaxInt.toNat) :
    (Int64.ofInt (Int.ofNat n)).toInt = (n : Int) := by
  have hn' : n < 2 ^ 63 := by rw [i64MaxInt_toNat] at hn; omega
  exact Int64.toInt_ofInt_of_le (by change -(2 ^ 63 : Int) ≤ (n : Int); omega) (by change (n : Int) < 2 ^ 63; omega)

private theorem int64_add_ofNat {a b : Nat} (hab : a + b ≤ i64MaxInt.toNat) :
    Int64.ofInt (Int.ofNat a) + Int64.ofInt (Int.ofNat b) = Int64.ofInt (Int.ofNat (a + b)) := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_add, int64_toInt_ofInt_nat (by omega), int64_toInt_ofInt_nat (by omega),
      int64_toInt_ofInt_nat hab]
  have hlt : a + b < 2 ^ 63 := by rw [i64MaxInt_toNat] at hab; omega
  have hsum : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by omega
  rw [hsum]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int64_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a ≤ i64MaxInt.toNat) :
    Int64.ofInt (Int.ofNat a) - Int64.ofInt (Int.ofNat b) = Int64.ofInt (Int.ofNat (a - b)) := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_sub, int64_toInt_ofInt_nat ha, int64_toInt_ofInt_nat (by omega),
      int64_toInt_ofInt_nat (by omega)]
  have hlt : a < 2 ^ 63 := by rw [i64MaxInt_toNat] at ha; omega
  have hdiff : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
  rw [hdiff]
  exact Int.bmod_eq_of_le (by omega) (by omega)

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
      have hlt : a * b < 2 ^ 63 := by rw [i64MaxInt_toNat] at hab; omega
      have hmul : (a : Int) * (b : Int) = ((a * b : Nat) : Int) := by omega
      rw [hmul]
      exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem sliceLen_of_le {α : Type} (s : Array α) (h : s.size ≤ i64MaxInt.toNat) :
    sliceLen s = .ok (Int64.ofInt (Int.ofNat s.size)) := by
  unfold sliceLen
  have hle : ¬ ((s.size : Int) > i64MaxInt) := by
    rw [i64MaxInt_toNat] at h
    have : i64MaxInt = ((2 ^ 63 - 1 : Nat) : Int) := by decide
    omega
  simp [hle]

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

private theorem sliceSet_ofNat {α : Type} (s : Array α) {k : Nat} (v : α)
    (hk : k < s.size) (hmax : k ≤ i64MaxInt.toNat) :
    sliceSet s (Int64.ofInt (Int.ofNat k)) v = .ok (s.set k v hk) := by
  unfold sliceSet
  have hk' := int64_toInt_ofInt_nat hmax
  have hnn : ¬ ((k : Int) < 0) := by omega
  simp only [hk', hnn, ↓reduceIte, Int.toNat_natCast, hk, ↓reduceDIte]

/-! ## ZigZag 64-bit Bijection -/

private theorem int64_toBitVec_sign (v : I64) :
    v.toBitVec.getLsbD 63 = decide (v.toInt < 0) := by
  have hmsb : v.toBitVec.msb = v.toBitVec.getLsbD 63 := by
    simp [BitVec.msb_eq_getLsbD_last]
  have hdec : v.toBitVec.msb = decide (2 ^ 63 ≤ v.toBitVec.toNat) := BitVec.msb_eq_decide v.toBitVec
  have hcond := BitVec.toInt_eq_toNat_cond v.toBitVec
  have hti : v.toInt = v.toBitVec.toInt := rfl
  rw [← hmsb, hdec, hti]
  by_cases h : 2 * v.toBitVec.toNat < 2 ^ 64
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)] at hcond
    have h1 : ¬ (2 ^ 63 ≤ v.toBitVec.toNat) := by omega
    have h2 : ¬ (v.toBitVec.toInt < 0) := by omega
    simp only [h1, h2, decide_false]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)] at hcond
    have hlt := v.toBitVec.isLt
    have h1 : 2 ^ 63 ≤ v.toBitVec.toNat := by omega
    have h2 : v.toBitVec.toInt < 0 := by omega
    simp only [h1, h2, decide_true]

private theorem zigzagEncode_bit (v : I64) (i : Nat) (hi : i < 64) :
    (zigzagEncode v).toBitVec.getLsbD i =
      if i = 0 then v.toBitVec.getLsbD 63
      else v.toBitVec.getLsbD (i - 1) ^^ v.toBitVec.getLsbD 63 := by
  unfold zigzagEncode
  rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor, UInt64.toBitVec_shiftLeft,
      Int64.toBitVec_toUInt64, Int64.toBitVec_toUInt64]
  have h1 : ((1 : U64).toBitVec % 64).toNat = 1 := by decide
  rw [BitVec.shiftLeft_eq']
  change ((v.toBitVec <<< ((1 : U64).toBitVec % 64).toNat).getLsbD i ^^
    (Int64.ofInt (if v.toInt < 0 then -1 else 0)).toBitVec.getLsbD i) = _
  rw [h1, BitVec.getLsbD_shiftLeft]
  have hmask : (Int64.ofInt (if v.toInt < 0 then -1 else 0)).toBitVec.getLsbD i =
      v.toBitVec.getLsbD 63 := by
    rw [int64_toBitVec_sign]
    by_cases hneg : v.toInt < 0
    · simp only [hneg, ↓reduceIte, decide_true]
      have hall : (Int64.ofInt (-1)).toBitVec = BitVec.allOnes 64 := by decide
      rw [hall, BitVec.getLsbD_allOnes, decide_eq_true hi]
    · simp only [hneg, ↓reduceIte, decide_false]
      have hz : (Int64.ofInt 0).toBitVec = 0#64 := by decide
      rw [hz, BitVec.getLsbD_zero]
  rw [hmask]
  by_cases hi0 : i = 0
  · subst hi0; simp
  · have hge1 : ¬ (i < 1) := by omega
    simp [hi, hi0, hge1]

private theorem zigzagDecode_bit (u : U64) (i : Nat) (hi : i < 64) :
    (zigzagDecode u).toBitVec.getLsbD i =
      if i = 63 then u.toBitVec.getLsbD 0
      else u.toBitVec.getLsbD (i + 1) ^^ u.toBitVec.getLsbD 0 := by
  unfold zigzagDecode
  rw [Int64.toBitVec_xor, BitVec.getLsbD_xor, UInt64.toBitVec_toInt64,
      UInt64.toBitVec_shiftRight]
  have h1 : ((1 : U64).toBitVec % 64).toNat = 1 := by decide
  rw [BitVec.ushiftRight_eq']
  change ((u.toBitVec >>> ((1 : U64).toBitVec % 64).toNat).getLsbD i ^^ _) = _
  rw [h1, BitVec.getLsbD_ushiftRight]
  have hmask : (-((u &&& (1 : U64)).toInt64)).toBitVec.getLsbD i = u.toBitVec.getLsbD 0 := by
    have hbit0 : (u &&& (1 : U64)) = if u.toBitVec.getLsbD 0 then (1 : U64) else (0 : U64) := by
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
      by_cases hk0 : k = 0
      · subst hk0
        have h10 : (1 : U64).toBitVec.getLsbD 0 = true := by decide
        have h00 : (0 : U64).toBitVec.getLsbD 0 = false := by decide
        cases hb : u.toBitVec.getLsbD 0
        · simp only [Bool.false_eq_true, ↓reduceIte, h00, Bool.false_and]
        · simp only [↓reduceIte, h10, Bool.and_true]
      · have h1k : (1 : U64).toBitVec.getLsbD k = false := by
          have : (1 : U64).toBitVec = BitVec.ofNat 64 1 := rfl
          rw [this, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ≤ 2 ^ k := by
            have := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by omega : 1 ≤ k); omega
          have hdiv : 1 / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
          simp [hdiv]
        have h0k : (0 : U64).toBitVec.getLsbD k = false := by
          have : (0 : U64).toBitVec = 0#64 := rfl
          rw [this, BitVec.getLsbD_zero]
        cases hb : u.toBitVec.getLsbD 0
        · simp only [Bool.false_eq_true, ↓reduceIte, h1k, h0k, Bool.and_false]
        · simp only [↓reduceIte, h1k, Bool.and_false]
    rw [hbit0]
    cases hb : u.toBitVec.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hz : (-((0 : U64).toInt64)).toBitVec = 0#64 := by decide
      rw [hz, BitVec.getLsbD_zero]
    · simp only [↓reduceIte]
      have hall : (-((1 : U64).toInt64)).toBitVec = BitVec.allOnes 64 := by decide
      rw [hall, BitVec.getLsbD_allOnes, decide_eq_true hi]
  rw [hmask]
  by_cases hi63 : i = 63
  · subst hi63
    have hge : 64 ≤ 1 + 63 := by omega
    rw [BitVec.getLsbD_of_ge _ _ hge]
    simp
  · simp [hi63, Nat.add_comm]

theorem zigzag_bijection :
    (∀ v : I64, zigzagDecode (zigzagEncode v) = v) ∧
    (∀ u : U64, zigzagEncode (zigzagDecode u) = u) := by
  constructor
  · intro v
    apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [zigzagDecode_bit _ i hi]
    by_cases hi63 : i = 63
    · subst hi63
      simp only [↓reduceIte, zigzagEncode_bit v 0 (by omega)]
    · have hne0 : i + 1 ≠ 0 := by omega
      simp only [hi63, ↓reduceIte, zigzagEncode_bit v (i + 1) (by omega),
        zigzagEncode_bit v 0 (by omega), hne0, Nat.add_sub_cancel]
      cases v.toBitVec.getLsbD i <;> cases v.toBitVec.getLsbD 63 <;> rfl
  · intro u
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [zigzagEncode_bit _ i hi]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, zigzagDecode_bit u 63 (by omega)]
    · have hne : i - 1 ≠ 63 := by omega
      have hsub1 : i - 1 + 1 = i := by omega
      simp only [hi0, ↓reduceIte, zigzagDecode_bit u (i - 1) (by omega),
        zigzagDecode_bit u 63 (by omega), hne, hsub1]
      cases u.toBitVec.getLsbD i <;> cases u.toBitVec.getLsbD 0 <;> rfl

/-! ## `ar_byte` Universal UB-Freedom, Exact Spec, & Sticky Error Safety -/

theorem ar_byte_exact_universal_safety :
    (∀ (r : Avro_Reader),
      r.data.size ≤ i64MaxInt.toNat →
      ar_byte (some r) = .ok (let p := arByteSpec r; (p.1, some p.2))) ∧
    (∀ (r : Avro_Reader),
      r.err ≠ #[] →
      ar_byte (some r) = .ok ((0 : U8), some r)) ∧
    (∀ (data : OdinSlice U8) (pos : I64),
      pos.toInt < 0 →
      data.size ≤ i64MaxInt.toNat →
      ar_byte (some { data := data, pos := pos, err := #[] }) =
        .ok ((0 : U8), some { data := data, pos := pos, err := errUnexpectedEof })) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hmax
    unfold ar_byte arByteSpec
    simp only [derefMut, result_bind_ok, result_pure]
    by_cases herr : (r.err != (#[] : OdinString)) = true
    · simp only [herr, ↓reduceIte, result_pure]
    · simp only [herr, Bool.false_eq_true, ↓reduceIte]
      by_cases hneg : r.pos.toInt < 0
      · have hlt0 : r.pos < (0 : I64) := Int64.lt_iff_toInt_lt.mpr (by simpa using hneg)
        have hnot : ¬ (0 ≤ r.pos.toInt ∧ r.pos.toInt.toNat < r.data.size) := by omega
        simp only [hlt0, ↓reduceIte, hnot, ↓reduceDIte, result_pure, result_bind_ok]
        rfl
      · have hnlt0 : ¬ (r.pos < (0 : I64)) := by
          intro h; exact hneg (by simpa using Int64.lt_iff_toInt_lt.mp h)
        simp only [hnlt0, ↓reduceIte, result_bind_ok, result_pure]
        rw [sliceLen_of_le r.data hmax, result_bind_ok]
        have hti_len := int64_toInt_ofInt_nat hmax
        by_cases hlt : r.pos.toInt.toNat < r.data.size
        · have hnge : ¬ (r.pos >= Int64.ofInt (Int.ofNat r.data.size)) := by
            intro h
            have h' : Int64.ofInt (Int.ofNat r.data.size) ≤ r.pos := h
            rw [Int64.le_iff_toInt_le, hti_len] at h'
            omega
          have hcond : 0 ≤ r.pos.toInt ∧ r.pos.toInt.toNat < r.data.size := ⟨by omega, hlt⟩
          simp only [hnge, decide_false, Bool.false_eq_true, ↓reduceIte, hcond, and_self, ↓reduceDIte, result_pure, result_bind_ok]
          unfold sliceGet
          simp only [hneg, ↓reduceDIte, hlt, result_bind_ok, result_pure]
        · have hge : r.pos >= Int64.ofInt (Int.ofNat r.data.size) := by
            show Int64.ofInt (Int.ofNat r.data.size) ≤ r.pos
            rw [Int64.le_iff_toInt_le, hti_len]
            omega
          have hnot : ¬ (0 ≤ r.pos.toInt ∧ r.pos.toInt.toNat < r.data.size) := by omega
          simp only [hge, decide_true, ↓reduceIte, hnot, ↓reduceDIte, result_pure, result_bind_ok]
          rfl
  · intro r herr
    unfold ar_byte
    simp only [derefMut, result_bind_ok, result_pure, bne_iff_ne.mpr herr, ↓reduceIte]
  · intro data pos hneg hmax
    unfold ar_byte
    simp only [derefMut, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
    have hlt0 : pos < (0 : I64) := Int64.lt_iff_toInt_lt.mpr (by simpa using hneg)
    simp only [hlt0, ↓reduceIte, result_pure, result_bind_ok]
    rfl

/-! ## `ar_bytes` Universal UB-Freedom, Exact Spec, & Signed-Overflow Safety -/

theorem ar_bytes_exact_universal_safety :
    (∀ (r : Avro_Reader) (n : I64),
      r.data.size ≤ i64MaxInt.toNat →
      ar_bytes (some r) n = .ok (let p := arBytesSpec r n; (p.1, some p.2))) ∧
    (∀ (r : Avro_Reader) (n : I64),
      r.err ≠ #[] →
      ar_bytes (some r) n = .ok (#[], some r)) ∧
    (∀ (data : OdinSlice U8) (pos : I64),
      1 ≤ pos.toInt →
      data.size ≤ i64MaxInt.toNat →
      ar_bytes (some { data := data, pos := pos, err := #[] }) (Int64.ofInt i64MaxInt) =
        .ok (#[], some { data := data, pos := pos, err := errTruncatedBytes })) ∧
    (∀ (data : OdinSlice U8) (pos n : I64),
      pos.toInt < 0 →
      data.size ≤ i64MaxInt.toNat →
      ar_bytes (some { data := data, pos := pos, err := #[] }) n =
        .ok (#[], some { data := data, pos := pos, err := errTruncatedBytes })) := by
  have hExact : ∀ (r : Avro_Reader) (n : I64),
      r.data.size ≤ i64MaxInt.toNat →
      ar_bytes (some r) n = .ok (let p := arBytesSpec r n; (p.1, some p.2)) := by
    intro r n hmax
    unfold ar_bytes arBytesSpec
    simp only [derefMut, result_bind_ok, result_pure]
    by_cases herr : (r.err != (#[] : OdinString)) = true
    · simp only [herr, ↓reduceIte, result_pure]
    · simp only [herr, Bool.false_eq_true, ↓reduceIte]
      by_cases hnlt : n.toInt < 0
      · have hlt : n < (0 : I64) := Int64.lt_iff_toInt_lt.mpr (by simpa using hnlt)
        simp only [hlt, ↓reduceIte, hnlt, decide_true, Bool.true_or, result_pure, result_bind_ok]
        rfl
      · have hnlt' : ¬ (n < (0 : I64)) := by
          intro h; exact hnlt (by simpa using Int64.lt_iff_toInt_lt.mp h)
        simp only [hnlt', ↓reduceIte, hnlt, decide_false, Bool.false_or, result_pure, result_bind_ok]
        by_cases hposlt : r.pos.toInt < 0
        · have hplt : r.pos < (0 : I64) := Int64.lt_iff_toInt_lt.mpr (by simpa using hposlt)
          simp only [hplt, ↓reduceIte, hposlt, decide_true, Bool.true_or, result_pure, result_bind_ok]
          rfl
        · have hplt' : ¬ (r.pos < (0 : I64)) := by
            intro h; exact hposlt (by simpa using Int64.lt_iff_toInt_lt.mp h)
          simp only [hplt', ↓reduceIte, hposlt, decide_false, Bool.false_or, result_pure, result_bind_ok]
          rw [sliceLen_of_le r.data hmax, result_bind_ok]
          have hti_len := int64_toInt_ofInt_nat hmax
          have hpos_le : r.pos.toInt ≤ 2 ^ 63 - 1 := by
            have := r.pos.toBitVec.toInt_lt; change r.pos.toInt < 2 ^ 63 at this; omega
          have hlen_lt : (r.data.size : Int) ≤ 2 ^ 63 - 1 := by
            rw [i64MaxInt_toNat] at hmax; omega
          have hsub_ti : (Int64.ofInt (Int.ofNat r.data.size) - r.pos).toInt = (r.data.size : Int) - r.pos.toInt := by
            rw [Int64.toInt_sub, hti_len]
            exact Int.bmod_eq_of_le (by omega) (by omega)
          by_cases hov : n.toInt > (r.data.size : Int) - r.pos.toInt
          · have hgt : decide (n > Int64.ofInt (Int.ofNat r.data.size) - r.pos) = true := by
              rw [decide_eq_true_iff]
              show Int64.ofInt (Int.ofNat r.data.size) - r.pos < n
              rw [Int64.lt_iff_toInt_lt, hsub_ti]; omega
            simp only [hgt, ↓reduceIte, hov, decide_true, result_pure, result_bind_ok]
            rfl
          · have hngt : decide (n > Int64.ofInt (Int.ofNat r.data.size) - r.pos) = false := by
              rw [decide_eq_false_iff_not]
              intro h
              have h' : Int64.ofInt (Int.ofNat r.data.size) - r.pos < n := h
              rw [Int64.lt_iff_toInt_lt, hsub_ti] at h'; omega
            have hadd_ti : (r.pos + n).toInt = r.pos.toInt + n.toInt := by
              rw [Int64.toInt_add]
              exact Int.bmod_eq_of_le (by omega) (by omega)
            simp only [hngt, Bool.false_eq_true, ↓reduceIte, hov, decide_false, result_pure, result_bind_ok]
            unfold sliceSub
            have h1 : ¬ (r.pos.toInt < 0) := by omega
            have h2 : ¬ (r.pos.toInt > (r.pos + n).toInt) := by rw [hadd_ti]; omega
            have htoNat : (r.pos + n).toInt.toNat = r.pos.toInt.toNat + n.toInt.toNat := by
              rw [hadd_ti]; omega
            have h3 : ¬ (r.pos.toInt.toNat + n.toInt.toNat > r.data.size) := by omega
            simp only [h1, h2, htoNat, h3, ↓reduceIte, result_bind_ok, result_pure]
  refine ⟨hExact, ?_, ?_, ?_⟩
  · intro r n herr
    unfold ar_bytes
    simp only [derefMut, result_bind_ok, result_pure, bne_iff_ne.mpr herr, ↓reduceIte]
  · intro data pos hpos1 hmax
    rw [hExact _ _ hmax]
    unfold arBytesSpec
    have hmax_ti : (Int64.ofInt i64MaxInt).toInt = 2 ^ 63 - 1 := by decide
    have hlen_le : (data.size : Int) ≤ 2 ^ 63 - 1 := by rw [i64MaxInt_toNat] at hmax; omega
    have hov : (Int64.ofInt i64MaxInt).toInt > (data.size : Int) - pos.toInt := by rw [hmax_ti]; omega
    have hcond : (decide ((Int64.ofInt i64MaxInt).toInt < 0) || decide (pos.toInt < 0) ||
        decide ((Int64.ofInt i64MaxInt).toInt > (data.size : Int) - pos.toInt)) = true := by
      simp only [hov, decide_true, Bool.or_true]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hcond]
    rfl
  · intro data pos n hneg hmax
    rw [hExact _ _ hmax]
    unfold arBytesSpec
    simp [hneg]

/-! ## Official `core:encoding/varint` ULEB128 Encoder & Decoder Round-Trip -/

private theorem u128_toNat_ofNat {n : Nat} (hn : n < 2 ^ 128) :
    (U128.ofNat n).toNat = n := by
  simp [U128.toNat, U128.ofNat, Nat.mod_eq_of_lt hn]

private theorem u128_eq_of_toNat {a b : U128} (h : a.toNat = b.toNat) : a = b := by
  cases a with | mk av =>
  cases b with | mk bv =>
  congr 1
  exact BitVec.eq_of_toNat_eq h

private theorem u128_and_127 {n : Nat} (hn : n < 2 ^ 128) :
    (U128.ofNat n &&& (127 : U128)) = U128.ofNat (n % 128) := by
  apply u128_eq_of_toNat
  change (BitVec.ofNat 128 n &&& BitVec.ofNat 128 127).toNat = (BitVec.ofNat 128 (n % 128)).toNat
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : 127 < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : n % 128 < 2 ^ 128)]
  have h127 : 127 = 2 ^ 7 - 1 := rfl
  rw [h127, Nat.and_two_pow_sub_one_eq_mod]

private theorem u128_or_128 {d : Nat} (hd : d < 128) :
    (U128.ofNat d ||| (128 : U128)) = U128.ofNat (d + 128) := by
  apply u128_eq_of_toNat; apply congrArg BitVec.toNat
  show (BitVec.ofNat 128 d ||| BitVec.ofNat 128 128) = BitVec.ofNat 128 (d + 128)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  have hdiv : ∀ k, (d + 128) / 2 ^ k % 2 = (if k < 7 then d / 2 ^ k % 2 else if k = 7 then 1 else 0) := by
    intro k
    by_cases hk7 : k < 7
    · have hpow : 128 = 2 ^ k * 2 ^ (7 - k) := by
        have : 128 = 2 ^ 7 := rfl
        rw [this, ← Nat.pow_add]; congr 1; omega
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      have heven : 2 ^ (7 - k) % 2 = 0 := by
        obtain ⟨m, hm⟩ : ∃ m, 7 - k = m + 1 := ⟨7 - k - 1, by omega⟩
        rw [hm, Nat.pow_succ]; omega
      rw [hpow, Nat.add_mul_div_left _ _ hpos]; simp [hk7]; omega
    · by_cases hk7e : k = 7
      · subst hk7e; simp [Nat.div_eq_of_lt hd]
      · have hge8 : 8 ≤ k := by omega
        have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge8
        have hpow' : 256 ≤ 2 ^ k := by exact hpow
        have hlt : d + 128 < 2 ^ k := by omega
        simp [hk7, hk7e, Nat.div_eq_of_lt hlt]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, hdiv i]
  by_cases hi7 : i < 7
  · have hpow : 128 = 2 ^ i * 2 ^ (7 - i) := by
      have : 128 = 2 ^ 7 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
    have h128 : 128 / 2 ^ i % 2 = 0 := by
      obtain ⟨m, hm⟩ : ∃ m, 7 - i = m + 1 := ⟨7 - i - 1, by omega⟩
      rw [hpow, Nat.mul_div_cancel_left _ hpos, hm, Nat.pow_succ]; omega
    simp [hi7, h128]
  · by_cases hi7e : i = 7
    · subst hi7e
      have hd0 : d / 2 ^ 7 = 0 := Nat.div_eq_of_lt hd
      simp [hd0]
    · have hge8 : 8 ≤ i := by omega
      have hpow : 256 ≤ 2 ^ i := by
        have h8 : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge8
        exact h8
      have hd0 : d / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h1280 : 128 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [hi7, hi7e, hd0, h1280]

private theorem u128_shr_7 {n : Nat} (hn : n < 2 ^ 128) :
    u128Shr (U128.ofNat n) (7 : U128) = .ok (U128.ofNat (n / 128)) := by
  unfold u128Shr
  have h7 : (7 : U128).toNat = 7 := rfl
  have hlt : ¬ (7 >= 128) := by omega
  simp only [h7, hlt, ↓reduceIte, Result.ok.injEq]
  apply u128_eq_of_toNat
  change (BitVec.ofNat 128 n >>> 7).toNat = (BitVec.ofNat 128 (n / 128)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n / 128 < 2 ^ 128),
      Nat.shiftRight_eq_div_pow]

private theorem u128_or_shl_disjoint {acc d k : Nat} (hk : k ≤ 120)
    (hacc : acc < 2 ^ k) (hd : d < 128) :
    (U128.ofNat acc ||| ⟨(BitVec.ofNat 128 d) <<< k⟩) = U128.ofNat (acc + d * 2 ^ k) := by
  apply u128_eq_of_toNat; apply congrArg BitVec.toNat
  show (BitVec.ofNat 128 acc ||| (BitVec.ofNat 128 d) <<< k) = BitVec.ofNat 128 (acc + d * 2 ^ k)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
  by_cases hik : i < k
  · have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
    have hmul : d * 2 ^ k = 2 ^ i * (d * 2 ^ (k - i)) := by rw [hpow, ← Nat.mul_assoc, Nat.mul_comm d (2 ^ i), Nat.mul_assoc]
    have heven : (d * 2 ^ (k - i)) % 2 = 0 := by
      obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
      rw [hm, Nat.pow_succ, ← Nat.mul_assoc]; omega
    rw [hmul, Nat.add_mul_div_left _ _ hpos]
    simp [hik]; omega
  · have hle : k ≤ i := by omega
    have hacc0 : acc / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) hle))
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hdiv : (acc + d * 2 ^ k) / 2 ^ i = d / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hpos,
          Nat.div_eq_of_lt hacc, Nat.zero_add]
    have hlt128 : i - k < 128 := by omega
    simp [hik, hacc0, hdiv, hlt128]

private theorem uleb128EncodeAux_len_pos {rem n : Nat} (hrem : 1 ≤ rem) (hn : n < 128 ^ rem) :
    1 ≤ (uleb128EncodeAux rem n).length ∧ (uleb128EncodeAux rem n).length ≤ rem := by
  induction rem generalizing n with
  | zero => omega
  | succ r ih =>
    unfold uleb128EncodeAux
    by_cases h0 : n / 128 = 0
    · simp [h0]
    · have hr : 1 ≤ r := by
        cases r with
        | zero => simp at hn; omega
        | succ _ => omega
      have hdiv_lt : n / 128 < 128 ^ r := by
        rw [Nat.pow_succ] at hn; omega
      have hih := ih hr hdiv_lt
      simp only [beq_iff_eq, h0, ↓reduceIte, List.length_cons]
      omega

private theorem varint_encode_loop_exact :
    ∀ (rem : Nat) (hrem : 1 ≤ rem) (hrem10 : rem ≤ 10)
      (off : Nat) (hoff : off + rem ≤ 19)
      (fuel : Nat) (hfuel : rem ≤ fuel)
      (buf : OdinSlice U8) (hbuf : buf.size = 19)
      (n : Nat) (hn : n < 128 ^ rem),
      ∃ buf' : OdinSlice U8,
        let enc := uleb128EncodeAux rem n
        whileLoop (ρ := (I64 × varint_Error) × OdinSlice U8) fuel
          (fun _ => pure true)
          (fun s : OdinSlice U8 × varint_Error × I64 × U128 => do
            let sz' := s.2.2.1 + (1 : I64)
            if sz' > (← sliceLen s.1) then
              return LoopStep.ret (((0 : I64), varint_Error.Buffer_Too_Small), s.1)
            let v' ← u128Shr s.2.2.2 (7 : U128)
            if v' > (0 : U128) then do
              let b' ← sliceSet s.1 (sz' - (1 : I64)) (u128ToU8 ((s.2.2.2 &&& (127 : U128)) ||| (128 : U128)))
              if v' == (0 : U128) then
                return LoopStep.brk (b', s.2.1, sz', v')
              return LoopStep.cont (b', s.2.1, sz', v')
            else do
              let b' ← sliceSet s.1 (sz' - (1 : I64)) (u128ToU8 (s.2.2.2 &&& (127 : U128)))
              if v' == (0 : U128) then
                return LoopStep.brk (b', s.2.1, sz', v')
              return LoopStep.cont (b', s.2.1, sz', v'))
          (buf, varint_Error.None, Int64.ofInt (Int.ofNat off), U128.ofNat n)
        = .ok (.done (buf', varint_Error.None, Int64.ofInt (Int.ofNat (off + enc.length)), (0 : U128))) ∧
        buf'.size = 19 ∧
        buf'.extract 0 off = buf.extract 0 off ∧
        buf'.extract off (off + enc.length) = enc.toArray := by
  intro rem
  induction rem with
  | zero => intro h; omega
  | succ r ih =>
    intro _ hrem10 off hoff fuel hfuel buf hbuf n hn
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hn128 : n < 2 ^ 128 := by
      have : 128 ^ (r + 1) ≤ 128 ^ 10 := Nat.pow_le_pow_right (by omega) hrem10
      have : 128 ^ 10 < 2 ^ 128 := by decide
      omega
    have hbuf_max : buf.size ≤ i64MaxInt.toNat := by rw [hbuf, i64MaxInt_toNat]; omega
    have hoff1_max : off + 1 ≤ i64MaxInt.toNat := by rw [i64MaxInt_toNat]; omega
    have hsz1 : Int64.ofInt (Int.ofNat off) + (1 : I64) = Int64.ofInt (Int.ofNat (off + 1)) :=
      int64_add_ofNat hoff1_max
    have hsub1 : Int64.ofInt (Int.ofNat (off + 1)) - (1 : I64) = Int64.ofInt (Int.ofNat off) := by
      have := int64_sub_ofNat (a := off + 1) (b := 1) (by omega) hoff1_max
      simpa using this
    have hngt : ¬ (Int64.ofInt (Int.ofNat (off + 1)) > Int64.ofInt (Int.ofNat buf.size)) := by
      intro h
      have h' : Int64.ofInt (Int.ofNat buf.size) < Int64.ofInt (Int.ofNat (off + 1)) := h
      rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hbuf_max, int64_toInt_ofInt_nat hoff1_max] at h'
      omega
    have hlow_lt : n % 128 < 128 := Nat.mod_lt _ (by omega)
    by_cases hdiv0 : n / 128 = 0
    · refine ⟨buf.set off (UInt8.ofNat (n % 128)) (by omega), ?_, by simp [hbuf], ?_, ?_⟩
      · rw [whileLoop]
        simp only [result_pure, result_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hsz1, sliceLen_of_le buf hbuf_max]
        simp only [result_bind_ok, hngt, ↓reduceIte]
        rw [u128_and_127 hn128, u128_shr_7 hn128, result_bind_ok, hdiv0]
        have hgt0 : ¬ ((U128.ofNat 0) > (0 : U128)) := by decide
        have heq0 : ((U128.ofNat 0) == (0 : U128)) = true := by decide
        have hu8 : u128ToU8 (U128.ofNat (n % 128)) = UInt8.ofNat (n % 128) := by
          unfold u128ToU8
          rw [u128_toNat_ofNat (by omega)]
        simp only [hgt0, ↓reduceIte, hu8, hsub1]
        rw [sliceSet_ofNat buf _ (by omega) (by omega), result_bind_ok]
        simp only [heq0, ↓reduceIte, result_pure, result_bind_ok]
        unfold uleb128EncodeAux
        simp only [beq_iff_eq, hdiv0, ↓reduceIte, List.length_singleton]
        rfl
      · apply Array.ext
        · simp [hbuf]
        · intro j hj1 hj2
          simp only [Array.getElem_extract, Nat.zero_add]
          have hj_lt : j < off := by simp [hbuf] at hj2; omega
          rw [Array.getElem_set_ne]; omega
      · unfold uleb128EncodeAux
        simp only [beq_iff_eq, hdiv0, ↓reduceIte, List.length_singleton]
        apply Array.ext
        · simp [hbuf]; omega
        · intro j hj1 hj2
          have hj0 : j = 0 := by simp at hj2; omega
          subst hj0
          simp [Array.getElem_extract, Array.getElem_set_self]
    · have hr1 : 1 ≤ r := by
        cases r with
        | zero => simp at hn; omega
        | succ _ => omega
      have hdiv_lt : n / 128 < 128 ^ r := by rw [Nat.pow_succ] at hn; omega
      have hdiv_lt128 : n / 128 < 2 ^ 128 := by omega
      let b0 := UInt8.ofNat (n % 128 + 128)
      let buf1 := buf.set off b0 (by omega)
      have hbuf1_sz : buf1.size = 19 := by simp [buf1, hbuf]
      obtain ⟨buf', hloop', hbuf'_sz, hpref', henc'⟩ :=
        ih hr1 (by omega) (off + 1) (by omega) f (by omega) buf1 hbuf1_sz (n / 128) hdiv_lt
      refine ⟨buf', ?_, hbuf'_sz, ?_, ?_⟩
      · rw [whileLoop]
        simp only [result_pure, result_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hsz1, sliceLen_of_le buf hbuf_max]
        simp only [result_bind_ok, hngt, ↓reduceIte]
        rw [u128_and_127 hn128, u128_shr_7 hn128, result_bind_ok]
        have hgt0 : U128.ofNat (n / 128) > (0 : U128) := by
          show (0 : U128).toBitVec.ult (U128.ofNat (n / 128)).toBitVec = true
          rw [BitVec.ult_iff_toNat_lt]
          have h0 : (0 : U128).toBitVec.toNat = 0 := rfl
          have h1 : (U128.ofNat (n / 128)).toBitVec.toNat = n / 128 := u128_toNat_ofNat hdiv_lt128
          omega
        have hne0 : (U128.ofNat (n / 128) == (0 : U128)) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have := congrArg U128.toNat heq
          rw [u128_toNat_ofNat hdiv_lt128] at this
          have h0 : (0 : U128).toNat = 0 := rfl
          omega
        have hu8 : u128ToU8 (U128.ofNat (n % 128) ||| (128 : U128)) = b0 := by
          rw [u128_or_128 hlow_lt]
          unfold u128ToU8
          rw [u128_toNat_ofNat (by omega)]
        simp only [hgt0, ↓reduceIte, hu8, hsub1]
        rw [sliceSet_ofNat buf b0 (by omega) (by omega), result_bind_ok]
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
        simp only [result_pure] at hloop'
        rw [hloop']
        have hcons : uleb128EncodeAux (r + 1) n = b0 :: uleb128EncodeAux r (n / 128) := by
          simp [uleb128EncodeAux, hdiv0, b0]
        rw [hcons, List.length_cons]
        have hadd : off + 1 + (uleb128EncodeAux r (n / 128)).length =
            off + ((uleb128EncodeAux r (n / 128)).length + 1) := by omega
        rw [hadd]
      · -- Prefix `0 .. off` unchanged
        apply Array.ext
        · simp [hbuf'_sz, hbuf]
        · intro j hj1 hj2
          have hj_lt : j < off := by simp [hbuf] at hj2; omega
          have hj_lt1 : j < (buf'.extract 0 (off + 1)).size := by simp [hbuf'_sz]; omega
          have hget := congrArg (fun a => a[j]?) hpref'
          simp only [Array.getElem?_eq_getElem hj_lt1, Array.getElem?_eq_getElem (show j < (buf1.extract 0 (off + 1)).size by simp [hbuf1_sz]; omega),
            Option.some.injEq, Array.getElem_extract, Nat.zero_add] at hget
          simp only [Array.getElem_extract, Nat.zero_add, hget]
          dsimp only [buf1]
          rw [Array.getElem_set_ne]; omega
      · -- Encoded bytes `off .. off + enc.length`
        have hcons : uleb128EncodeAux (r + 1) n = b0 :: uleb128EncodeAux r (n / 128) := by
          simp [uleb128EncodeAux, hdiv0, b0]
        rw [hcons, List.length_cons]
        have hlen_bounds := uleb128EncodeAux_len_pos hr1 hdiv_lt
        apply Array.ext
        · simp [hbuf'_sz]; omega
        · intro j hj1 hj2
          simp only [Array.getElem_extract]
          by_cases hj0 : j = 0
          · subst hj0
            have hoff_lt : off < (buf'.extract 0 (off + 1)).size := by simp [hbuf'_sz]; omega
            have hget := congrArg (fun a => a[off]?) hpref'
            simp only [Array.getElem?_eq_getElem hoff_lt,
              Array.getElem?_eq_getElem (show off < (buf1.extract 0 (off + 1)).size by simp [hbuf1_sz]; omega),
              Option.some.injEq, Array.getElem_extract, Nat.zero_add] at hget
            simp [hget, buf1, Array.getElem_set_self]
          · have hj1_lt : j - 1 < (buf'.extract (off + 1) (off + 1 + (uleb128EncodeAux r (n / 128)).length)).size := by
              simp [hbuf'_sz]; simp at hj2; omega
            have hget := congrArg (fun a => a[j - 1]?) henc'
            simp only [Array.getElem?_eq_getElem hj1_lt,
              Array.getElem?_eq_getElem (show j - 1 < (uleb128EncodeAux r (n / 128)).toArray.size by simp at hj2 ⊢; omega),
              Option.some.injEq, Array.getElem_extract] at hget
            have hidx : off + j = off + 1 + (j - 1) := by omega
            simp only [hidx, hget]
            obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
            simp

private theorem varint_decode_byte_step {input : U8} {off acc : Nat}
    (hoff : off < 10) (hacc : acc < 2 ^ (7 * off)) :
    let low := input.toNat % 128
    varint_decode_uleb128_byte input (Int64.ofInt (Int.ofNat off)) (U128.ofNat acc) =
      .ok (U128.ofNat (acc + low * 2 ^ (7 * off)),
           Int64.ofInt (Int.ofNat (off + 1)),
           if input.toNat < 128 then varint_Error.None else varint_Error.Buffer_Too_Small) := by
  unfold varint_decode_uleb128_byte
  have h1_eq : (1 : I64) = Int64.ofInt (Int.ofNat 1) := rfl
  have h7_eq : (7 : I64) = Int64.ofInt (Int.ofNat 7) := rfl
  have hsz1 : Int64.ofInt (Int.ofNat off) + (1 : I64) = Int64.ofInt (Int.ofNat (off + 1)) := by
    rw [h1_eq]; exact int64_add_ofNat (by rw [i64MaxInt_toNat]; omega)
  have hnot19 : (decide (Int64.ofInt (Int.ofNat (off + 1)) > (19 : I64)) ||
      (Int64.ofInt (Int.ofNat (off + 1)) == (19 : I64)) && decide (input > (3 : U8))) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    refine ⟨?_, Or.inl ?_⟩
    · intro h
      have h' : (19 : I64) < Int64.ofInt (Int.ofNat (off + 1)) := h
      rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)] at h'
      have : (19 : I64).toInt = 19 := rfl; omega
    · intro heq
      have := congrArg Int64.toInt heq
      rw [int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)] at this
      have : (19 : I64).toInt = 19 := rfl; omega
  have hmul7 : Int64.ofInt (Int.ofNat off) * (7 : I64) = Int64.ofInt (Int.ofNat (off * 7)) := by
    rw [h7_eq]; exact int64_mul_ofNat (by rw [i64MaxInt_toNat]; omega)
  have hsh_nat : (u64ToU128 (i64ToU64 (Int64.ofInt (Int.ofNat (off * 7))))).toNat = 7 * off := by
    unfold u64ToU128 i64ToU64
    have hti := int64_toInt_ofInt_nat (n := off * 7) (by rw [i64MaxInt_toNat]; omega)
    have hu64 : (Int64.ofInt (Int.ofNat (off * 7))).toUInt64.toNat = off * 7 := by
      have hlt2 : off * 7 < 2 ^ 63 := by omega
      have hbv := BitVec.toInt_eq_toNat_cond (Int64.ofInt (Int.ofNat (off * 7))).toBitVec
      have h1 : (Int64.ofInt (Int.ofNat (off * 7))).toBitVec.toInt = ↑(off * 7) := hti
      change (Int64.ofInt (Int.ofNat (off * 7))).toBitVec.toNat = off * 7
      split at hbv <;> omega
    rw [u128_toNat_ofNat (by omega), hu64]; omega
  have hand127 : (input &&& (127 : U8)).toNat = input.toNat % 128 := by
    rw [UInt8.toNat_and]
    have h127 : (127 : U8).toNat = 2 ^ 7 - 1 := rfl
    rw [h127, Nat.and_two_pow_sub_one_eq_mod]
  simp only [hsz1, hnot19, Bool.false_eq_true, ↓reduceIte, hmul7]
  unfold u128Shl
  rw [hsh_nat]
  have hsh_lt : ¬ (7 * off >= 128) := by omega
  simp only [hsh_lt, ↓reduceIte, result_bind_ok, result_pure]
  have hu8 : u8ToU128 (input &&& (127 : U8)) = U128.ofNat (input.toNat % 128) := by
    unfold u8ToU128; rw [hand127]
  rw [hu8]
  have hor := u128_or_shl_disjoint (d := input.toNat % 128) (k := 7 * off) (by omega) hacc (Nat.mod_lt _ (by omega))
  have hdef : (Inhabited.default : varint_Error) = varint_Error.None := rfl
  rw [hdef]
  have hor' : (U128.ofNat acc ||| { toBitVec := (U128.ofNat (input.toNat % 128)).toBitVec <<< (7 * off) }) =
      U128.ofNat (acc + input.toNat % 128 * 2 ^ (7 * off)) := hor
  by_cases h : input.toNat < 128
  · have h1 : input < (128 : U8) := UInt8.lt_iff_toNat_lt.mpr h
    simp only [h, h1, ↓reduceIte, hor']
  · have h1 : ¬ (input < (128 : U8)) := by rw [UInt8.lt_iff_toNat_lt]; exact h
    simp only [h, h1, ↓reduceIte, hor']

private theorem varint_decode_loop_exact :
    ∀ (rem : Nat) (hrem : 1 ≤ rem) (off : Nat) (hoff : off + rem ≤ 10)
      (n : Nat) (hn : n < 128 ^ rem)
      (acc : Nat) (hacc : acc < 2 ^ (7 * off))
      (buf : OdinSlice U8)
      (hbuf : ∀ j (hj : j < (uleb128EncodeAux rem n).length),
        ∃ (hb : off + j < buf.size), buf[off + j]'hb = (uleb128EncodeAux rem n)[j]'hj)
      (err0 : varint_Error),
      sliceLoopAux (ρ := U128 × I64 × varint_Error) buf off
        (err0, Int64.ofInt (Int.ofNat off), U128.ofNat acc)
        (fun v _ st => do
          let t ← varint_decode_uleb128_byte v st.2.1 st.2.2
          if t.2.2 != varint_Error.Buffer_Too_Small then
            return LoopStep.ret t
          return LoopStep.cont (t.2.2, t.2.1, t.1))
      = .ok (.ret (U128.ofNat (acc + n * 2 ^ (7 * off)),
                   Int64.ofInt (Int.ofNat (off + (uleb128EncodeAux rem n).length)),
                   varint_Error.None)) := by
  intro rem
  induction rem with
  | zero => intro h; omega
  | succ r ih =>
    intro _ off hoff n hn acc hacc buf hbuf err0
    have hlen_pos := uleb128EncodeAux_len_pos (rem := r + 1) (by omega) hn
    obtain ⟨h0_lt, h0_eq⟩ := hbuf 0 (by omega)
    have hoff_lt : off < buf.size := by omega
    rw [sliceLoopAux]
    simp only [hoff_lt, ↓reduceDIte, result_bind_ok, result_pure]
    have hstep := varint_decode_byte_step (input := buf[off]'hoff_lt) (by omega) hacc
    dsimp only at hstep
    rw [hstep, result_bind_ok]
    have hbyte0 : buf[off]'hoff_lt = (uleb128EncodeAux (r + 1) n)[0]'(by omega) := by
      simpa only [Nat.add_zero] using h0_eq
    have hmod_lt128 : n % 128 < 128 := Nat.mod_lt _ (by omega)
    by_cases hdiv0 : n / 128 = 0
    · have hbase : uleb128EncodeAux (r + 1) n = [UInt8.ofNat (n % 128)] := by
        simp [uleb128EncodeAux, hdiv0]
      have hb0_eq : (uleb128EncodeAux (r + 1) n)[0]'(by omega) = UInt8.ofNat (n % 128) := by
        simp [hbase]
      have hlow : (buf[off]'hoff_lt).toNat = n % 128 := by
        rw [hbyte0, hb0_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hn_eq : n = n % 128 := by omega
      have hlt128 : (buf[off]'hoff_lt).toNat < 128 := by rw [hlow]; omega
      simp only [hlt128, ↓reduceIte]
      simp only [hlow, Nat.mod_eq_of_lt hmod_lt128, ← hn_eq]
      have hne : (varint_Error.None != varint_Error.Buffer_Too_Small) = true := rfl
      simp only [hne, ↓reduceIte, result_bind_ok, result_pure, hbase, List.length_singleton]
    · have hr1 : 1 ≤ r := by
        cases r with
        | zero => simp at hn; omega
        | succ _ => omega
      have hdiv_lt : n / 128 < 128 ^ r :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hn)
      have hcons_all : uleb128EncodeAux (r + 1) n = UInt8.ofNat (n % 128 + 128) :: uleb128EncodeAux r (n / 128) := by
        simp [uleb128EncodeAux, hdiv0]
      have hb0_eq : (uleb128EncodeAux (r + 1) n)[0]'(by omega) = UInt8.ofNat (n % 128 + 128) := by
        simp [hcons_all]
      have hb0_nat : (buf[off]'hoff_lt).toNat = n % 128 + 128 := by
        rw [hbyte0, hb0_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hnotlt128 : ¬ ((buf[off]'hoff_lt).toNat < 128) := by rw [hb0_nat]; omega
      have hmod128 : (buf[off]'hoff_lt).toNat % 128 = n % 128 := by rw [hb0_nat]; omega
      simp only [hnotlt128, ↓reduceIte, result_bind_ok, hmod128]
      have heq : (varint_Error.Buffer_Too_Small != varint_Error.Buffer_Too_Small) = false := rfl
      simp only [heq, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
      have hacc' : acc + (n % 128) * 2 ^ (7 * off) < 2 ^ (7 * (off + 1)) := by
        have hpow : 2 ^ (7 * (off + 1)) = 128 * 2 ^ (7 * off) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
        have hle : 2 ^ (7 * off) + (n % 128) * 2 ^ (7 * off) ≤ 128 * 2 ^ (7 * off) := by
          have h1 : (1 + n % 128) * 2 ^ (7 * off) ≤ 128 * 2 ^ (7 * off) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          exact h1
        rw [hpow]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hacc _) hle
      have hbuf' : ∀ j (hj : j < (uleb128EncodeAux r (n / 128)).length),
          ∃ (hb : off + 1 + j < buf.size), buf[off + 1 + j]'hb = (uleb128EncodeAux r (n / 128))[j]'hj := by
        intro j hj
        have hlen_eq : (uleb128EncodeAux (r + 1) n).length = (uleb128EncodeAux r (n / 128)).length + 1 := by
          rw [hcons_all, List.length_cons]
        have hj1 : j + 1 < (uleb128EncodeAux (r + 1) n).length := by
          rw [hlen_eq]; exact Nat.add_lt_add_right hj 1
        obtain ⟨hprev_lt, hprev_eq⟩ := hbuf (j + 1) hj1
        have hidx : off + (j + 1) = off + 1 + j := by rw [Nat.add_comm j 1, ← Nat.add_assoc]
        refine ⟨hidx ▸ hprev_lt, ?_⟩
        have hcons : (uleb128EncodeAux (r + 1) n)[j + 1]'hj1 = (uleb128EncodeAux r (n / 128))[j]'hj := by
          simp only [hcons_all, List.getElem_cons_succ]
        simpa only [hidx, hcons] using hprev_eq
      have hoff' : off + 1 + r ≤ 10 := by
        have hcomm : off + 1 + r = off + (r + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 r]
        rw [hcomm]; exact hoff
      have hih := ih hr1 (off + 1) hoff' (n / 128) hdiv_lt
        (acc + (n % 128) * 2 ^ (7 * off)) hacc' buf hbuf' varint_Error.Buffer_Too_Small
      simp only [result_pure] at hih
      rw [hih]
      have hval : acc + (n % 128) * 2 ^ (7 * off) + (n / 128) * 2 ^ (7 * (off + 1)) = acc + n * 2 ^ (7 * off) := by
        have hpow : 2 ^ (7 * (off + 1)) = 128 * 2 ^ (7 * off) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
        have hdivmod : n % 128 + 128 * (n / 128) = n := Nat.mod_add_div n 128
        calc acc + (n % 128) * 2 ^ (7 * off) + (n / 128) * 2 ^ (7 * (off + 1))
            = acc + (n % 128 + 128 * (n / 128)) * 2 ^ (7 * off) := by
              rw [hpow, Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm (n / 128) 128, Nat.mul_assoc, Nat.add_assoc]
          _ = acc + n * 2 ^ (7 * off) := by rw [hdivmod]
      have hlen_eq : off + 1 + (uleb128EncodeAux r (n / 128)).length = off + (uleb128EncodeAux (r + 1) n).length := by
        rw [hcons_all, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
      rw [hval, hlen_eq]

theorem varint_uleb128_roundtrip_u64 (fuel : Nat) (hfuel : 10 ≤ fuel)
    (u : U64) (buf : OdinSlice U8) (hbuf : buf.size = 19)
    (sfx : OdinSlice U8) (hsfx : 10 + sfx.size ≤ i64MaxInt.toNat) :
    let enc := uleb128EncodeU64 u
    1 ≤ enc.length ∧ enc.length ≤ 10 ∧
    (∃ buf' : OdinSlice U8,
      varint_encode_uleb128 fuel buf (u64ToU128 u) =
        .ok ((Int64.ofInt (Int.ofNat enc.length), varint_Error.None), buf') ∧
      buf'.size = 19 ∧
      buf'.extract 0 enc.length = enc.toArray) ∧
    varint_decode_uleb128_buffer (enc.toArray ++ sfx) =
      .ok (u64ToU128 u, Int64.ofInt (Int.ofNat enc.length), varint_Error.None) := by
  have hu_lt : u.toNat < 128 ^ 10 := by
    have : u.toNat < 2 ^ 64 := u.toBitVec.isLt
    have : 2 ^ 64 < 128 ^ 10 := by decide
    omega
  have hlen := uleb128EncodeAux_len_pos (rem := 10) (n := u.toNat) (by omega) hu_lt
  refine ⟨hlen.1, hlen.2, ?_, ?_⟩
  · obtain ⟨buf', hloop, hsz, _, hext⟩ :=
      varint_encode_loop_exact 10 (by omega) (Nat.le_refl 10) 0 (by omega) fuel hfuel buf hbuf u.toNat hu_lt
    refine ⟨buf', ?_, hsz, by simpa [uleb128EncodeU64] using hext⟩
    unfold varint_encode_uleb128 u64ToU128 uleb128EncodeU64
    dsimp only
    have hdef : (Inhabited.default : varint_Error) = varint_Error.None := rfl
    rw [hdef]
    simp only [result_pure] at hloop ⊢
    rw [show Int64.ofInt (Int.ofNat 0) = (0 : I64) from rfl] at hloop
    rw [hloop]
    simp [result_bind_ok]
  · unfold varint_decode_uleb128_buffer uleb128EncodeU64 u64ToU128
    let arr := (uleb128EncodeAux 10 u.toNat).toArray ++ sfx
    have harr_max : arr.size ≤ i64MaxInt.toNat := by simp [arr]; omega
    rw [sliceLen_of_le arr harr_max, result_bind_ok]
    have hne0 : (Int64.ofInt (Int.ofNat arr.size) == (0 : I64)) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have := congrArg Int64.toInt heq
      rw [int64_toInt_ofInt_nat harr_max] at this
      have h0 : (0 : I64).toInt = 0 := rfl
      have hpos : 0 < arr.size := by simp [arr]; omega
      omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    have hsl : ∀ {σ ρ : Type}, sliceLoop (σ := σ) (ρ := ρ) arr = sliceLoopAux arr 0 := by
      intro σ ρ; funext init body; unfold sliceLoop
      have : ¬ ((arr.size : Int) > i64MaxInt) := by
        rw [i64MaxInt_toNat] at harr_max
        have : i64MaxInt = ((2 ^ 63 - 1 : Nat) : Int) := by decide
        omega
      simp [this]
    rw [hsl]
    have hbuf_match : ∀ j (hj : j < (uleb128EncodeAux 10 u.toNat).length),
        ∃ (hb : 0 + j < arr.size), arr[0 + j]'hb = (uleb128EncodeAux 10 u.toNat)[j]'hj := by
      intro j hj
      refine ⟨by simp [arr]; omega, ?_⟩
      simp only [Nat.zero_add, arr]
      rw [Array.getElem_append_left (by simp; omega)]
      rfl
    have hdec := varint_decode_loop_exact 10 (by omega) 0 (by omega) u.toNat hu_lt 0 (by omega)
      arr hbuf_match Inhabited.default
    change (do let __do_lift ← sliceLoopAux arr 0 (Inhabited.default, Int64.ofInt (Int.ofNat 0), U128.ofNat 0) _; _) = _
    rw [hdec]
    simp [result_bind_ok, result_pure]

/-! ## Full Odin-to-Odin Avro Wire Round-Trips (`aw_zigzag`/`ar_zigzag` and `aw_string`/`ar_string`) -/

private theorem zigzag_odin_encode_eq (v : I64) :
    (do
      let a ← u64Shl (i64ToU64 v) (1 : U64)
      let b ← i64Shr v (63 : I64)
      pure (a ^^^ i64ToU64 b)) = .ok (zigzagEncode v) := by
  unfold u64Shl i64Shr i64ToU64 zigzagEncode
  have h1 : ¬ ((1 : U64).toNat >= 64) := by decide
  have h63 : ((63 : I64).toInt < 0 || (63 : I64).toInt >= 64) = false := by decide
  simp only [h1, h63, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure, Result.ok.injEq]
  congr 1
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [Int64.toBitVec_toUInt64, Int64.toBitVec_toUInt64, Int64.toBitVec_shiftRight]
  have h63' : (Int64.ofInt (63 : I64).toInt).toBitVec = 63#64 := by decide
  rw [h63', BitVec.sshiftRight_eq']
  have h63n : ((63#64 : BitVec 64).smod 64).toNat = 63 := by decide
  rw [h63n, BitVec.getLsbD_sshiftRight]
  have hmsb : v.toBitVec.msb = decide (v.toInt < 0) := by
    rw [← int64_toBitVec_sign]; simp [BitVec.msb_eq_getLsbD_last]
  have hsign : (Int64.ofInt (if v.toInt < 0 then -1 else 0)).toBitVec.getLsbD i = decide (v.toInt < 0) := by
    by_cases hneg : v.toInt < 0
    · simp only [hneg, ↓reduceIte, decide_true]
      have hall : (Int64.ofInt (-1)).toBitVec = BitVec.allOnes 64 := by decide
      rw [hall, BitVec.getLsbD_allOnes, decide_eq_true hi]
    · simp only [hneg, ↓reduceIte, decide_false]
      have hz : (Int64.ofInt 0).toBitVec = 0#64 := by decide
      rw [hz, BitVec.getLsbD_zero]
  rw [hsign]
  by_cases hi0 : i = 0
  · subst hi0
    simp [int64_toBitVec_sign]
    exact int64_toBitVec_sign v
  · have hlt : ¬ (i < 64 - 63) := by omega
    have h64 : ¬ (64 ≤ i) := by omega
    simp [h64, hlt, hmsb]
    intro h; omega

theorem ar_zigzag_aw_zigzag_roundtrip (fuel : Nat) (hfuel : 10 ≤ fuel)
    (v : I64) (pfx sfx : OdinSlice U8)
    (hmax : pfx.size + 10 + sfx.size ≤ i64MaxInt.toNat) :
    let enc := uleb128EncodeU64 (zigzagEncode v)
    ∃ out : OdinSlice U8,
      aw_zigzag fuel (some pfx) v = .ok (some out) ∧
      out = pfx ++ enc.toArray ∧
      ar_zigzag (some { data := out ++ sfx, pos := Int64.ofInt (Int.ofNat pfx.size), err := (#[] : OdinString) }) =
        .ok (v, some { data := out ++ sfx, pos := Int64.ofInt (Int.ofNat out.size), err := (#[] : OdinString) }) := by
  have hrt := varint_uleb128_roundtrip_u64 fuel hfuel (zigzagEncode v)
    (Array.replicate 19 (0 : U8)) (by simp) sfx (by omega)
  rcases hrt with ⟨hlen1, hlen10, ⟨buf', henc_ok, hbuf'_sz, hbuf'_ext⟩, hdec_ok⟩
  refine ⟨pfx ++ (uleb128EncodeU64 (zigzagEncode v)).toArray, ?_, rfl, ?_⟩
  · unfold aw_zigzag
    dsimp only
    have hsub19 : sliceSub (Vector.replicate 19 (0 : U8)).toArray (0 : I64) (19 : I64) =
        .ok (Array.replicate 19 (0 : U8)) := by
      have := sliceSub_ofNat (Vector.replicate 19 (0 : U8)).toArray (lo := 0) (hi := 19)
        (by omega) (by simp) (by rw [i64MaxInt_toNat]; omega)
      simpa using this
    rw [hsub19, result_bind_ok]
    have hzz := zigzag_odin_encode_eq v
    have h1 : u64Shl (i64ToU64 v) (1 : U64) = .ok (i64ToU64 v <<< (1 : U64)) := by
      unfold u64Shl; simp
    have h2 : i64Shr v (63 : I64) = .ok (v >>> Int64.ofInt (63 : I64).toInt) := by
      unfold i64Shr; simp
    rw [h1, result_bind_ok, h2, result_bind_ok]
    have hzz' : (i64ToU64 v <<< (1 : U64)) ^^^ i64ToU64 (v >>> Int64.ofInt (63 : I64).toInt) = zigzagEncode v := by
      rw [h1, result_bind_ok, h2, result_bind_ok, result_pure, Result.ok.injEq] at hzz
      exact hzz
    rw [hzz', henc_ok, result_bind_ok]
    unfold arrayToFixed
    simp only [hbuf'_sz, ↓reduceDIte, result_bind_ok]
    rw [show (0 : I64) = Int64.ofInt (Int.ofNat 0) from rfl,
        sliceSub_ofNat buf' (lo := 0) (hi := (uleb128EncodeU64 (zigzagEncode v)).length)
          (by omega) (by omega) (by rw [i64MaxInt_toNat]; omega),
        hbuf'_ext, result_bind_ok]
    simp [derefMut, result_bind_ok, result_pure]
  · unfold ar_zigzag
    simp only [derefMut, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
    let full := pfx ++ (uleb128EncodeU64 (zigzagEncode v)).toArray ++ sfx
    have hfull_max : full.size ≤ i64MaxInt.toNat := by simp [full]; omega
    have hpos_nn : ¬ (Int64.ofInt (Int.ofNat pfx.size) < (0 : I64)) := by
      intro h; have h' := Int64.lt_iff_toInt_lt.mp h
      rw [int64_toInt_ofInt_nat (by omega)] at h'
      have : (0 : I64).toInt = 0 := rfl; omega
    have hpos_nge : ¬ (Int64.ofInt (Int.ofNat pfx.size) >= Int64.ofInt (Int.ofNat full.size)) := by
      intro h; have h' : Int64.ofInt (Int.ofNat full.size) ≤ Int64.ofInt (Int.ofNat pfx.size) := h
      rw [Int64.le_iff_toInt_le, int64_toInt_ofInt_nat hfull_max, int64_toInt_ofInt_nat (by omega)] at h'
      have hsz_gt : pfx.size < full.size := by simp [full]; omega
      omega
    rw [sliceLen_of_le full hfull_max]
    simp only [hpos_nn, hpos_nge, decide_false, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
    rw [sliceSub_ofNat full (by simp [full]) (Nat.le_refl _) hfull_max, result_bind_ok]
    have hext : full.extract pfx.size full.size = (uleb128EncodeU64 (zigzagEncode v)).toArray ++ sfx := by
      apply Array.ext
      · simp [full]
      · intro j hj1 hj2
        simp only [Array.getElem_extract]
        have hfull_eq : full = pfx ++ ((uleb128EncodeU64 (zigzagEncode v)).toArray ++ sfx) := by
          simp [full, Array.append_assoc]
        simp only [hfull_eq]
        rw [Array.getElem_append_right (by omega)]
        simp
    rw [hext, hdec_ok, result_bind_ok]
    have hpow64_128 : 2 ^ 64 < 2 ^ 128 := by decide
    have hok_cond : (((varint_Error.None != varint_Error.None) ||
        decide (Int64.ofInt (Int.ofNat (uleb128EncodeU64 (zigzagEncode v)).length) > (10 : I64))) ||
        decide (u64ToU128 (zigzagEncode v) > u64ToU128 (18446744073709551615 : U64))) = false := by
      simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor
      · intro h
        have h' : (10 : I64) < Int64.ofInt (Int.ofNat (uleb128EncodeU64 (zigzagEncode v)).length) := h
        rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)] at h'
        have : (10 : I64).toInt = 10 := rfl; omega
      · intro h
        have h' : (u64ToU128 (18446744073709551615 : U64)).toBitVec.ult (u64ToU128 (zigzagEncode v)).toBitVec = true := h
        rw [BitVec.ult_iff_toNat_lt] at h'
        have h1 : (u64ToU128 (18446744073709551615 : U64)).toBitVec.toNat = 2 ^ 64 - 1 := by decide
        have h3 : (zigzagEncode v).toNat < 2 ^ 64 := (zigzagEncode v).toBitVec.isLt
        have h2 : (u64ToU128 (zigzagEncode v)).toBitVec.toNat = (zigzagEncode v).toNat :=
          u128_toNat_ofNat (by omega)
        omega
    simp only [hok_cond, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
    have hpos_add : Int64.ofInt (Int.ofNat pfx.size) +
        Int64.ofInt (Int.ofNat (uleb128EncodeU64 (zigzagEncode v)).length) =
        Int64.ofInt (Int.ofNat (pfx ++ (uleb128EncodeU64 (zigzagEncode v)).toArray).size) := by
      rw [int64_add_ofNat (by omega)]; simp
    have hu128_back : u128ToU64 (u64ToU128 (zigzagEncode v)) = zigzagEncode v := by
      unfold u128ToU64 u64ToU128
      have h3 : (zigzagEncode v).toNat < 2 ^ 64 := (zigzagEncode v).toBitVec.isLt
      rw [u128_toNat_ofNat (by omega)]
      exact UInt64.ofNat_toNat
    have hshr1 : u64Shr (zigzagEncode v) (1 : U64) = .ok (zigzagEncode v >>> (1 : U64)) := by
      unfold u64Shr; simp
    rw [hpos_add, hu128_back, hshr1, result_bind_ok]
    have hdec_eq : (u64ToI64 (zigzagEncode v >>> (1 : U64)) ^^^ -u64ToI64 (zigzagEncode v &&& (1 : U64))) = v := by
      exact zigzag_bijection.1 v
    rw [hdec_eq]

theorem ar_string_aw_string_roundtrip (fuel : Nat) (hfuel : 10 ≤ fuel)
    (s : OdinString) (pfx sfx : OdinSlice U8)
    (hmax : pfx.size + 10 + s.size + sfx.size ≤ i64MaxInt.toNat) :
    ∃ out : OdinSlice U8,
      aw_string fuel (some pfx) s = .ok (some out) ∧
      ar_string (some { data := out ++ sfx, pos := Int64.ofInt (Int.ofNat pfx.size), err := (#[] : OdinString) }) =
        .ok (s, some { data := out ++ sfx, pos := Int64.ofInt (Int.ofNat out.size), err := (#[] : OdinString) }) := by
  have hs_max : s.size ≤ i64MaxInt.toNat := by omega
  obtain ⟨mid, haw_zz, hmid_eq, har_zz⟩ :=
    ar_zigzag_aw_zigzag_roundtrip fuel hfuel (Int64.ofInt (Int.ofNat s.size)) pfx (s ++ sfx)
      (by simp; omega)
  have hmid_sz : mid.size = pfx.size + (uleb128EncodeU64 (zigzagEncode (Int64.ofInt (Int.ofNat s.size)))).length := by
    simp [hmid_eq]
  have hlen10 : (uleb128EncodeU64 (zigzagEncode (Int64.ofInt (Int.ofNat s.size)))).length ≤ 10 :=
    (uleb128EncodeAux_len_pos (rem := 10) (by omega)
      (by have hlt64 : (zigzagEncode (Int64.ofInt (Int.ofNat s.size))).toNat < 2 ^ 64 :=
            (zigzagEncode (Int64.ofInt (Int.ofNat s.size))).toBitVec.isLt
          have h64_128 : 2 ^ 64 < 128 ^ 10 := by decide
          omega)).2
  refine ⟨mid ++ s, ?_, ?_⟩
  · unfold aw_string aw_bytes
    dsimp only
    rw [sliceLen_of_le s hs_max, result_bind_ok, haw_zz, result_bind_ok]
    simp [derefMut, result_bind_ok, result_pure]
  · unfold ar_string
    dsimp only
    have hassoc : (mid ++ s) ++ sfx = mid ++ (s ++ sfx) := Array.append_assoc
    rw [hassoc, har_zz, result_bind_ok]
    simp only [derefMut, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, result_bind_ok]
    have har_b := ar_bytes_exact_universal_safety.1
      { data := mid ++ (s ++ sfx), pos := Int64.ofInt (Int.ofNat mid.size), err := #[] }
      (Int64.ofInt (Int.ofNat s.size))
      (by simp; omega)
    rw [har_b, result_bind_ok]
    have hmid_ti := int64_toInt_ofInt_nat (n := mid.size) (by omega)
    have hs_ti := int64_toInt_ofInt_nat hs_max
    have hspec : arBytesSpec { data := mid ++ (s ++ sfx), pos := Int64.ofInt (Int.ofNat mid.size), err := #[] }
        (Int64.ofInt (Int.ofNat s.size)) =
        ((mid ++ (s ++ sfx)).extract mid.size (mid.size + s.size),
         { data := mid ++ (s ++ sfx), pos := Int64.ofInt (Int.ofNat mid.size) + Int64.ofInt (Int.ofNat s.size), err := #[] }) := by
      unfold arBytesSpec
      have hcond : (decide ((Int64.ofInt (Int.ofNat s.size)).toInt < 0) ||
          decide ((Int64.ofInt (Int.ofNat mid.size)).toInt < 0) ||
          decide ((Int64.ofInt (Int.ofNat s.size)).toInt >
            ↑(mid ++ (s ++ sfx)).size - (Int64.ofInt (Int.ofNat mid.size)).toInt)) = false := by
        rw [hmid_ti, hs_ti]; simp; omega
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, hmid_ti, hs_ti, Int.toNat_natCast]
    rw [hspec]
    have hext : (mid ++ (s ++ sfx)).extract mid.size (mid.size + s.size) = s := by
      apply Array.ext
      · simp
      · intro j hj1 hj2
        simp only [Array.getElem_extract]
        rw [Array.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [Array.getElem_append_left (by omega)]
    have hpos_end : Int64.ofInt (Int.ofNat mid.size) + Int64.ofInt (Int.ofNat s.size) =
        Int64.ofInt (Int.ofNat (mid ++ s).size) := by
      rw [int64_add_ofNat (by omega)]; simp
    dsimp only
    rw [hext, hpos_end, sliceLen_of_le s hs_max, result_bind_ok]
    by_cases hs0 : s.size = 0
    · have hs_empty : s = #[] := Array.eq_empty_of_size_eq_zero hs0
      subst hs_empty
      simp [hassoc, result_pure]
    · have hgt : Int64.ofInt (Int.ofNat s.size) > (0 : I64) := by
        show (0 : I64) < Int64.ofInt (Int.ofNat s.size)
        rw [Int64.lt_iff_toInt_lt, hs_ti]
        have : (0 : I64).toInt = 0 := rfl; omega
      simp only [hgt, ↓reduceIte, hassoc, result_pure]

/-! ## Avro Wire Error Paths & Critical `ar_string` 10-Byte Untrusted Wire Crash Bug -/

private theorem varint_decode_buf_eval (buf : OdinSlice U8) (hne : 0 < buf.size) (hmax : buf.size ≤ i64MaxInt.toNat) :
    varint_decode_uleb128_buffer buf =
      (match sliceLoopAux (ρ := U128 × I64 × varint_Error) buf 0
          (varint_Error.None, (0 : I64), (0 : U128))
          (fun v _ st => do
            let t ← varint_decode_uleb128_byte v st.2.1 st.2.2
            if t.2.2 != varint_Error.Buffer_Too_Small then
              return LoopStep.ret t
            return LoopStep.cont (t.2.2, t.2.1, t.1)) with
       | .ub m => .ub m
       | .ok (.ret r) => .ok r
       | .ok (.done (err, sz, val)) =>
         if err == varint_Error.Buffer_Too_Small then .ok ((0 : U128), (0 : I64), err)
         else .ok (val, sz, err)) := by
  unfold varint_decode_uleb128_buffer
  rw [sliceLen_of_le buf hmax, result_bind_ok]
  have hne0 : (Int64.ofInt (Int.ofNat buf.size) == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq; have := congrArg Int64.toInt heq
    rw [int64_toInt_ofInt_nat hmax] at this
    have : (0 : I64).toInt = 0 := rfl; omega
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  have hsl : ∀ {σ ρ : Type}, sliceLoop (σ := σ) (ρ := ρ) buf = sliceLoopAux buf 0 := by
    intro σ ρ; funext init body; unfold sliceLoop
    have : ¬ ((buf.size : Int) > i64MaxInt) := by
      rw [i64MaxInt_toNat] at hmax
      have : i64MaxInt = ((2 ^ 63 - 1 : Nat) : Int) := by decide
      omega
    simp [this]
  rw [hsl]
  have hdef : (Inhabited.default : varint_Error) = varint_Error.None := rfl
  rw [hdef]
  cases sliceLoopAux (ρ := U128 × I64 × varint_Error) buf 0 (varint_Error.None, (0 : I64), (0 : U128)) _ with
  | ub m => rfl
  | ok lo =>
    cases lo with
    | ret r => rfl
    | done st => rfl

private theorem ar_zigzag_eval_concrete (buf : OdinSlice U8)
    (hne : 0 < buf.size) (hmax : buf.size ≤ i64MaxInt.toNat) (res : U128 × I64 × varint_Error)
    (hdec : varint_decode_uleb128_buffer buf = .ok res) :
    ar_zigzag (some (Avro_Reader.mk buf 0 #[])) =
      (if (((res.2.2 != varint_Error.None) || (res.2.1 > (10 : I64))) || (res.1 > u64ToU128 (18446744073709551615 : U64))) then
         .ok (0, some (Avro_Reader.mk buf 0
           (if res.2.2 == varint_Error.Buffer_Too_Small then errUnexpectedEof else errVarintOverflow)))
       else do
         let v := u128ToU64 res.1
         let shr ← u64Shr v (1 : U64)
         .ok (u64ToI64 shr ^^^ -u64ToI64 (v &&& (1 : U64)), some (Avro_Reader.mk buf ((0 : I64) + res.2.1) #[]))) := by
  unfold ar_zigzag
  simp only [derefMut, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
  have h0lt : ¬ ((0 : I64) < (0 : I64)) := by decide
  have h0ge : ¬ ((0 : I64) >= Int64.ofInt (Int.ofNat buf.size)) := by
    intro h; have h' : Int64.ofInt (Int.ofNat buf.size) ≤ (0 : I64) := h
    rw [Int64.le_iff_toInt_le, int64_toInt_ofInt_nat hmax] at h'
    have : (0 : I64).toInt = 0 := rfl; omega
  have hsub0 : sliceSub buf (0 : I64) (Int64.ofInt (Int.ofNat buf.size)) = .ok buf := by
    have := sliceSub_ofNat buf (lo := 0) (hi := buf.size) (by omega) (Nat.le_refl _) hmax
    rw [Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)] at this
    exact this
  rw [sliceLen_of_le buf hmax]
  simp only [h0lt, h0ge, decide_false, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
  rw [hsub0, result_bind_ok, hdec, result_bind_ok]
  by_cases hfail : (((res.2.2 != varint_Error.None) || (res.2.1 > (10 : I64))) || (res.1 > u64ToU128 (18446744073709551615 : U64))) = true
  · simp only [hfail, ↓reduceIte, result_bind_ok, result_pure]
    cases res.2.2 <;> rfl
  · simp only [hfail, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]

theorem ar_zigzag_and_ar_string_safety_vectors :
    -- 1. Truncation on empty buffer sets `avro: unexpected EOF`
    ar_zigzag (some { data := #[], pos := 0, err := #[] }) =
      .ok (0, some { data := #[], pos := 0, err := errUnexpectedEof }) ∧
    -- 2. Truncated continuation byte sets `avro: unexpected EOF`
    ar_zigzag (some { data := #[0x80], pos := 0, err := #[] }) =
      .ok (0, some { data := #[0x80], pos := 0, err := errUnexpectedEof }) ∧
    -- 3. 10th-byte overflow (`0x02` at byte 10 -> 2^64) sets `avro: varint overflow`
    ar_zigzag (some { data := #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02], pos := 0, err := #[] }) =
      .ok (0, some { data := #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02], pos := 0, err := errVarintOverflow }) ∧
    -- 4. 11-byte overlong varint sets `avro: varint overflow`
    ar_zigzag (some { data := #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00], pos := 0, err := #[] }) =
      .ok (0, some { data := #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00], pos := 0, err := errVarintOverflow }) ∧
    -- 5. Negative zigzag length (`0x01` -> -1) in `ar_string` sets `avro: truncated bytes`
    ar_string (some { data := #[0x01], pos := 0, err := #[] }) =
      .ok (#[], some { data := #[0x01], pos := 1, err := errTruncatedBytes }) ∧
    -- 6. Universal sticky error: pre-existing error stops cursor advance without modifying `r`
    (∀ (r : Avro_Reader), r.err ≠ #[] → ar_zigzag (some r) = .ok (0, some r)) ∧
    -- 7. Universal negative/OOB `pos` safety for `ar_zigzag` (no slice panic)
    (∀ (data : OdinSlice U8) (pos : I64),
      data.size ≤ i64MaxInt.toNat →
      (pos.toInt < 0 ∨ pos.toInt ≥ (data.size : Int)) →
      ar_zigzag (some { data := data, pos := pos, err := #[] }) =
        .ok (0, some { data := data, pos := pos, err := errUnexpectedEof })) ∧
    -- 8. Post-fix safety: 10-byte untrusted Avro payload encoding `n = i64Max` cleanly sets `errTruncatedBytes` (no UB!)
    ar_string (some { data := #[0xFE, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01], pos := 0, err := #[] }) =
      .ok (#[], some { data := #[0xFE, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01], pos := 10, err := errTruncatedBytes }) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- #2: #[0x80]
    have hdec : varint_decode_uleb128_buffer #[0x80] = .ok ((0 : U128), (0 : I64), varint_Error.Buffer_Too_Small) := by
      rw [varint_decode_buf_eval _ (by decide) (by decide)]
      rw [sliceLoopAux]; simp only [show 0 < (#[(0x80 : U8)]).size by decide, ↓reduceDIte]
      have h0 : varint_decode_uleb128_byte ((#[(0x80 : U8)])[0]'(by decide)) 0 0 = .ok (0, 1, varint_Error.Buffer_Too_Small) := by decide
      rw [h0]; simp only [result_bind_ok, result_pure, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [sliceLoopAux]; simp [show ¬ (1 < (#[(0x80 : U8)]).size) by decide]
    rw [ar_zigzag_eval_concrete _ (by decide) (by decide) _ hdec]; decide
  · -- #3: 10th-byte overflow (0x02 at byte 10 -> 2^64)
    let b : OdinSlice U8 := #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02]
    have hstep : ∀ (k : Nat) (hk : k < 9),
        sliceLoopAux (ρ := U128 × I64 × varint_Error) b k
          (if k == 0 then varint_Error.None else varint_Error.Buffer_Too_Small, Int64.ofInt (Int.ofNat k), (0 : U128))
          (fun v _ st => do
            let t ← varint_decode_uleb128_byte v st.2.1 st.2.2
            if t.2.2 != varint_Error.Buffer_Too_Small then return LoopStep.ret t
            return LoopStep.cont (t.2.2, t.2.1, t.1)) =
        sliceLoopAux (ρ := U128 × I64 × varint_Error) b (k + 1)
          (varint_Error.Buffer_Too_Small, Int64.ofInt (Int.ofNat (k + 1)), (0 : U128))
          (fun v _ st => do
            let t ← varint_decode_uleb128_byte v st.2.1 st.2.2
            if t.2.2 != varint_Error.Buffer_Too_Small then return LoopStep.ret t
            return LoopStep.cont (t.2.2, t.2.1, t.1)) := by
      intro k hk
      have hlt : k < b.size := by simp [b]; omega
      rw [sliceLoopAux]; simp only [hlt, ↓reduceDIte]
      have hb : b[k]'hlt = 0x80 := by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [hb]
      have hd := varint_decode_byte_step (input := (0x80 : U8)) (off := k) (acc := 0) (by omega) (Nat.pow_pos (by omega))
      dsimp only at hd
      simp only [show ¬ ((0x80 : U8).toNat < 128) by decide, ↓reduceIte, show (0x80 : U8).toNat % 128 = 0 by decide,
        Nat.zero_mul, Nat.add_zero] at hd
      rw [show (0 : U128) = U128.ofNat 0 from rfl, hd, result_bind_ok]
      simp [result_bind_ok, result_pure]
    have hdec : varint_decode_uleb128_buffer b = .ok (U128.ofNat (2 ^ 64), (10 : I64), varint_Error.None) := by
      rw [varint_decode_buf_eval b (by decide) (by decide)]
      have s0 := hstep 0 (by omega); simp only [beq_self_eq_true, ↓reduceIte] at s0
      rw [show (0 : I64) = Int64.ofInt (Int.ofNat 0) from rfl, s0]
      have s1 := hstep 1 (by omega); simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s1
      have s2 := hstep 2 (by omega); simp only [show (2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s2
      have s3 := hstep 3 (by omega); simp only [show (3 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s3
      have s4 := hstep 4 (by omega); simp only [show (4 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s4
      have s5 := hstep 5 (by omega); simp only [show (5 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s5
      have s6 := hstep 6 (by omega); simp only [show (6 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s6
      have s7 := hstep 7 (by omega); simp only [show (7 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s7
      have s8 := hstep 8 (by omega); simp only [show (8 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s8
      rw [s1, s2, s3, s4, s5, s6, s7, s8]
      rw [sliceLoopAux]; simp only [show 9 < b.size by decide, ↓reduceDIte]
      have hlast : varint_decode_uleb128_byte (b[9]'(by decide)) (Int64.ofInt (Int.ofNat 9)) 0 = .ok (U128.ofNat (2 ^ 64), 10, varint_Error.None) := by decide
      rw [hlast]; simp [result_bind_ok, result_pure]
    rw [ar_zigzag_eval_concrete b (by decide) (by decide) _ hdec]; decide
  · -- #4: 11-byte overlong varint
    let b : OdinSlice U8 := #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]
    have hstep : ∀ (k : Nat) (hk : k < 10),
        sliceLoopAux (ρ := U128 × I64 × varint_Error) b k
          (if k == 0 then varint_Error.None else varint_Error.Buffer_Too_Small, Int64.ofInt (Int.ofNat k), (0 : U128))
          (fun v _ st => do
            let t ← varint_decode_uleb128_byte v st.2.1 st.2.2
            if t.2.2 != varint_Error.Buffer_Too_Small then return LoopStep.ret t
            return LoopStep.cont (t.2.2, t.2.1, t.1)) =
        sliceLoopAux (ρ := U128 × I64 × varint_Error) b (k + 1)
          (varint_Error.Buffer_Too_Small, Int64.ofInt (Int.ofNat (k + 1)), (0 : U128))
          (fun v _ st => do
            let t ← varint_decode_uleb128_byte v st.2.1 st.2.2
            if t.2.2 != varint_Error.Buffer_Too_Small then return LoopStep.ret t
            return LoopStep.cont (t.2.2, t.2.1, t.1)) := by
      intro k hk
      have hlt : k < b.size := by simp [b]; omega
      rw [sliceLoopAux]; simp only [hlt, ↓reduceDIte]
      have hb : b[k]'hlt = 0x80 := by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [hb]
      have hd := varint_decode_byte_step (input := (0x80 : U8)) (off := k) (acc := 0) (by omega) (Nat.pow_pos (by omega))
      dsimp only at hd
      simp only [show ¬ ((0x80 : U8).toNat < 128) by decide, ↓reduceIte, show (0x80 : U8).toNat % 128 = 0 by decide,
        Nat.zero_mul, Nat.add_zero] at hd
      rw [show (0 : U128) = U128.ofNat 0 from rfl, hd, result_bind_ok]
      simp [result_bind_ok, result_pure]
    have hdec : varint_decode_uleb128_buffer b = .ok ((0 : U128), (11 : I64), varint_Error.None) := by
      rw [varint_decode_buf_eval b (by decide) (by decide)]
      have s0 := hstep 0 (by omega); simp only [beq_self_eq_true, ↓reduceIte] at s0
      rw [show (0 : I64) = Int64.ofInt (Int.ofNat 0) from rfl, s0]
      have s1 := hstep 1 (by omega); simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s1
      have s2 := hstep 2 (by omega); simp only [show (2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s2
      have s3 := hstep 3 (by omega); simp only [show (3 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s3
      have s4 := hstep 4 (by omega); simp only [show (4 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s4
      have s5 := hstep 5 (by omega); simp only [show (5 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s5
      have s6 := hstep 6 (by omega); simp only [show (6 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s6
      have s7 := hstep 7 (by omega); simp only [show (7 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s7
      have s8 := hstep 8 (by omega); simp only [show (8 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s8
      have s9 := hstep 9 (by omega); simp only [show (9 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at s9
      rw [s1, s2, s3, s4, s5, s6, s7, s8, s9]
      rw [sliceLoopAux]; simp only [show 10 < b.size by decide, ↓reduceDIte]
      have hlast : varint_decode_uleb128_byte (b[10]'(by decide)) (Int64.ofInt (Int.ofNat 10)) 0 = .ok (0, 11, varint_Error.None) := by decide
      rw [hlast]; simp [result_bind_ok, result_pure]
    rw [ar_zigzag_eval_concrete b (by decide) (by decide) _ hdec]; decide
  · -- #5: negative length #[0x01] -> -1 -> errTruncatedBytes
    have hrt := ar_zigzag_aw_zigzag_roundtrip 10 (Nat.le_refl 10) (-1 : I64) #[] #[] (by decide)
    rcases hrt with ⟨out, _, hout_eq, hzz⟩
    have hout : out = #[0x01] := by rw [hout_eq]; decide
    rw [hout] at hzz
    have hzz' : ar_zigzag (some { data := #[0x01], pos := 0, err := #[] }) =
        .ok (-1, some { data := #[0x01], pos := 1, err := #[] }) := by
      simpa using hzz
    unfold ar_string
    dsimp only
    rw [hzz']; decide
  · -- #6: universal sticky error preservation
    intro r herr
    unfold ar_zigzag
    simp only [derefMut, bne_iff_ne.mpr herr, ↓reduceIte, result_bind_ok, result_pure]
  · -- #7: universal negative / OOB pos safety
    intro data pos hmax hbad
    unfold ar_zigzag
    simp only [derefMut, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure]
    rcases hbad with hneg | hge
    · have hlt0 : pos < (0 : I64) := Int64.lt_iff_toInt_lt.mpr (by simpa using hneg)
      simp only [hlt0, ↓reduceIte, result_pure, result_bind_ok]; rfl
    · by_cases hneg : pos.toInt < 0
      · have hlt0 : pos < (0 : I64) := Int64.lt_iff_toInt_lt.mpr (by simpa using hneg)
        simp only [hlt0, ↓reduceIte, result_pure, result_bind_ok]; rfl
      · have hnlt0 : ¬ (pos < (0 : I64)) := by
          intro h; exact hneg (by simpa using Int64.lt_iff_toInt_lt.mp h)
        rw [sliceLen_of_le data hmax]
        have hge' : pos >= Int64.ofInt (Int.ofNat data.size) := by
          show Int64.ofInt (Int.ofNat data.size) ≤ pos
          rw [Int64.le_iff_toInt_le, int64_toInt_ofInt_nat hmax]; omega
        simp only [hnlt0, hge', ↓reduceIte, result_pure, result_bind_ok]; rfl
  · -- #8: Post-fix safety — 10-byte payload encoding i64Max cleanly sets `errTruncatedBytes`!
    have hrt := ar_zigzag_aw_zigzag_roundtrip 10 (Nat.le_refl 10) (Int64.ofInt i64MaxInt) #[] #[] (by decide)
    rcases hrt with ⟨out, _, hout_eq, hzz⟩
    have hout : out = #[0xFE, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01] := by
      rw [hout_eq]; decide
    rw [hout] at hzz
    have hzz' : ar_zigzag (some { data := #[0xFE, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01], pos := 0, err := #[] }) =
        .ok (Int64.ofInt i64MaxInt, some { data := #[0xFE, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01], pos := 10, err := #[] }) := by
      simpa using hzz
    unfold ar_string
    dsimp only
    rw [hzz', result_bind_ok]
    simp only [derefMut, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, result_bind_ok]
    rw [ar_bytes_exact_universal_safety.2.2.1 _ (10 : I64) (by decide) (by decide), result_bind_ok]
    decide

/-! ## `zstd_frame_content_size` Universal UB-Freedom, Exact Spec, & Signed Wraparound -/

private theorem u8_shr6_and3 (b : U8) :
    ((b >>> (6 : U8)) &&& (3 : U8)).toNat = b.toNat / 64 := by
  rw [UInt8.toNat_and, UInt8.toNat_shiftRight]
  have h6 : (6 : U8).toNat % 8 = 6 := rfl
  have h3 : (3 : U8).toNat = 2 ^ 2 - 1 := rfl
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  rw [h6, h3, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  omega

private theorem u8_shr5_and1 (b : U8) :
    ((b >>> (5 : U8)) &&& (1 : U8)).toNat = (b.toNat / 32) % 2 := by
  rw [UInt8.toNat_and, UInt8.toNat_shiftRight]
  have h5 : (5 : U8).toNat % 8 = 5 := rfl
  have h1 : (1 : U8).toNat = 2 ^ 1 - 1 := rfl
  rw [h5, h1, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

private theorem u8_and3 (b : U8) :
    (b &&& (3 : U8)).toNat = b.toNat % 4 := by
  rw [UInt8.toNat_and]
  have h3 : (3 : U8).toNat = 2 ^ 2 - 1 := rfl
  rw [h3, Nat.and_two_pow_sub_one_eq_mod]

private theorem sliceLoadU32LE_extract0 (src : OdinSlice U8) {pos : Nat} (hpos : pos + 4 ≤ src.size) :
    sliceLoadU32LE (src.extract pos src.size) (0 : I64) = .ok (UInt32.ofNat (u32LEAt src pos)) := by
  unfold sliceLoadU32LE u32LEAt
  have h0 : ¬ ((0 : I64).toInt < 0) := by decide
  have h0n : (0 : I64).toInt.toNat = 0 := rfl
  have hsz : 0 + 4 ≤ (src.extract pos src.size).size := by simp; omega
  simp only [h0, ↓reduceIte, h0n, hsz, ↓reduceDIte, hpos, Array.getElem_extract, Nat.add_zero]

private theorem sliceLoadU16LE_extract0 (src : OdinSlice U8) {pos : Nat} (hpos : pos + 2 ≤ src.size) :
    sliceLoadU16LE (src.extract pos src.size) (0 : I64) = .ok (UInt16.ofNat (u16LEAt src pos)) := by
  unfold sliceLoadU16LE u16LEAt
  have h0 : ¬ ((0 : I64).toInt < 0) := by decide
  have h0n : (0 : I64).toInt.toNat = 0 := rfl
  have hsz : 0 + 2 ≤ (src.extract pos src.size).size := by simp; omega
  simp only [h0, ↓reduceIte, h0n, hsz, ↓reduceDIte, hpos, Array.getElem_extract, Nat.add_zero]

private theorem sliceLoadU64LE_extract0 (src : OdinSlice U8) {pos : Nat} (hpos : pos + 8 ≤ src.size) :
    sliceLoadU64LE (src.extract pos src.size) (0 : I64) = .ok (UInt64.ofNat (u64LEAt src pos)) := by
  unfold sliceLoadU64LE u64LEAt
  have h0 : ¬ ((0 : I64).toInt < 0) := by decide
  have h0n : (0 : I64).toInt.toNat = 0 := rfl
  have hsz : 0 + 8 ≤ (src.extract pos src.size).size := by simp; omega
  simp only [h0, ↓reduceIte, h0n, hsz, ↓reduceDIte, hpos, Array.getElem_extract, Nat.add_zero]

private theorem u8_and8_ne0 (b : U8) :
    ((b &&& (8 : U8)) != (0 : U8)) = ((b.toNat / 8) % 2 != 0) := by
  have h8 : ∀ i : Nat, i < 8 → (8 : U8).toBitVec.getLsbD i = decide (i = 3) := by
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hb3 : b.toBitVec.getLsbD 3 = decide ((b.toNat / 8) % 2 = 1) := by
    have htb : b.toBitVec.getLsbD 3 = b.toNat.testBit 3 := by rfl
    rw [htb, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hz : (b.toNat / 8) % 2 = 0
  · have h0 : (b &&& (8 : U8)) = (0 : U8) := by
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, h8 i hi]
      have hz0 : (0 : U8).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
      rw [hz0]
      by_cases hi3 : i = 3
      · subst hi3; rw [hb3]; simp [hz]
      · simp [hi3]
    simp [h0, hz]
  · have h1 : (b.toNat / 8) % 2 = 1 := by omega
    have hne : (b &&& (8 : U8)) ≠ (0 : U8) := by
      intro heq
      have hg := congrArg (fun x : U8 => x.toBitVec.getLsbD 3) heq
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, h8 3 (by omega), hb3] at hg
      have hz0 : (0 : U8).toBitVec.getLsbD 3 = false := BitVec.getLsbD_zero
      rw [hz0] at hg
      simp [h1] at hg
    rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hz]

private theorem u64LEAt_lt (src : OdinSlice U8) (pos : Nat) :
    u64LEAt src pos < 2 ^ 64 := by
  unfold u64LEAt
  by_cases h : pos + 8 ≤ src.size
  · simp only [h, ↓reduceDIte]
    have h0 : (src[pos]'(by omega)).toNat < 256 := (src[pos]'(by omega)).toBitVec.isLt
    have h1 : (src[pos + 1]'(by omega)).toNat < 256 := (src[pos + 1]'(by omega)).toBitVec.isLt
    have h2 : (src[pos + 2]'(by omega)).toNat < 256 := (src[pos + 2]'(by omega)).toBitVec.isLt
    have h3 : (src[pos + 3]'(by omega)).toNat < 256 := (src[pos + 3]'(by omega)).toBitVec.isLt
    have h4 : (src[pos + 4]'(by omega)).toNat < 256 := (src[pos + 4]'(by omega)).toBitVec.isLt
    have h5 : (src[pos + 5]'(by omega)).toNat < 256 := (src[pos + 5]'(by omega)).toBitVec.isLt
    have h6 : (src[pos + 6]'(by omega)).toNat < 256 := (src[pos + 6]'(by omega)).toBitVec.isLt
    have h7 : (src[pos + 7]'(by omega)).toNat < 256 := (src[pos + 7]'(by omega)).toBitVec.isLt
    omega
  · simp [h]

private theorem zstdFcsSpec_nonneg (src : OdinSlice U8) (fcs : I64)
    (h : zstdFcsSpec src = (fcs, true)) : 0 ≤ fcs.toInt := by
  unfold zstdFcsSpec at h
  by_cases h6 : src.size < 6
  · simp [h6] at h
  · simp only [h6, ↓reduceDIte] at h
    by_cases hmag : (u32LEAt src 0 != 0xFD2FB528) = true
    · simp [hmag] at h
    · simp only [hmag, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hres : (((src[4]'(by omega)).toNat / 8) % 2 != 0) = true
      · simp [hres] at h
      · simp only [hres, Bool.false_eq_true, ↓reduceIte] at h
        let singleSeg := ((src[4]'(by omega)).toNat / 32 % 2 != 0)
        let pos := 5 + (if singleSeg = true then 0 else 1) + zstdDictFieldSize ((src[4]'(by omega)).toNat % 4)
        have hfcs_cases : (src[4]'(by omega)).toNat / 64 = 0 ∨ (src[4]'(by omega)).toNat / 64 = 1 ∨
            (src[4]'(by omega)).toNat / 64 = 2 ∨ (src[4]'(by omega)).toNat / 64 = 3 := by
          have : (src[4]'(by omega)).toNat < 256 := (src[4]'(by omega)).toBitVec.isLt; omega
        rcases hfcs_cases with hf | hf | hf | hf
        · simp only [hf] at h
          change (if h' : singleSeg = true ∧ pos + 1 ≤ src.size then
            (Int64.ofInt (Int.ofNat (src[pos]'(by omega)).toNat), true) else ((0 : I64), false)) = (fcs, true) at h
          by_cases hcond : singleSeg = true ∧ pos + 1 ≤ src.size
          · simp only [hcond, and_self, ↓reduceDIte, Prod.mk.injEq] at h
            rw [← h.1]
            have hb : (src[pos]'(by omega)).toNat < 256 := (src[pos]'(by omega)).toBitVec.isLt
            rw [int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)]; omega
          · simp [hcond] at h
        · simp only [hf] at h
          change (if pos + 2 ≤ src.size then
            (Int64.ofInt (Int.ofNat (u16LEAt src pos + 256)), true) else ((0 : I64), false)) = (fcs, true) at h
          by_cases hfit : pos + 2 ≤ src.size
          · simp only [hfit, ↓reduceIte, Prod.mk.injEq] at h
            rw [← h.1]
            have h16 : u16LEAt src pos < 2 ^ 16 := by
              unfold u16LEAt; simp only [hfit, ↓reduceDIte]
              have h0 : (src[pos]'(by omega)).toNat < 256 := (src[pos]'(by omega)).toBitVec.isLt
              have h1 : (src[pos + 1]'(by omega)).toNat < 256 := (src[pos + 1]'(by omega)).toBitVec.isLt
              omega
            rw [int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)]; omega
          · simp [hfit] at h
        · simp only [hf] at h
          change (if pos + 4 ≤ src.size then
            (Int64.ofInt (Int.ofNat (u32LEAt src pos)), true) else ((0 : I64), false)) = (fcs, true) at h
          by_cases hfit : pos + 4 ≤ src.size
          · simp only [hfit, ↓reduceIte, Prod.mk.injEq] at h
            rw [← h.1]
            have h32 : u32LEAt src pos < 2 ^ 32 := by
              unfold u32LEAt; simp only [hfit, ↓reduceDIte]
              have h0 : (src[pos]'(by omega)).toNat < 256 := (src[pos]'(by omega)).toBitVec.isLt
              have h1 : (src[pos + 1]'(by omega)).toNat < 256 := (src[pos + 1]'(by omega)).toBitVec.isLt
              have h2 : (src[pos + 2]'(by omega)).toNat < 256 := (src[pos + 2]'(by omega)).toBitVec.isLt
              have h3 : (src[pos + 3]'(by omega)).toNat < 256 := (src[pos + 3]'(by omega)).toBitVec.isLt
              omega
            rw [int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)]; omega
          · simp [hfit] at h
        · simp only [hf] at h
          change (if pos + 8 ≤ src.size then
            if u64LEAt src pos > i64MaxInt.toNat then ((0 : I64), false)
            else (Int64.ofInt (Int.ofNat (u64LEAt src pos)), true)
            else ((0 : I64), false)) = (fcs, true) at h
          by_cases hfit : pos + 8 ≤ src.size
          · simp only [hfit, ↓reduceIte] at h
            by_cases hov : u64LEAt src pos > i64MaxInt.toNat
            · simp [hov] at h
            · simp only [hov, ↓reduceIte, Prod.mk.injEq] at h
              rw [← h.1, int64_toInt_ofInt_nat (by omega)]; omega
          · simp [hfit] at h

theorem zstd_frame_content_size_exact_and_nonneg_safety :
    (∀ (src : OdinSlice U8),
      src.size ≤ i64MaxInt.toNat →
      zstd_frame_content_size src = .ok (zstdFcsSpec src)) ∧
    -- Universal non-negativity invariant: any accepted frame content size is non-negative (`0 ≤ fcs`)
    (∀ (src : OdinSlice U8) (fcs : I64),
      src.size ≤ i64MaxInt.toNat →
      zstd_frame_content_size src = .ok (fcs, true) →
      0 ≤ fcs.toInt) ∧
    -- Concrete vectors for all 4 fcs_flag modes + error cases + bit-63 rejected + reserved bit 3 rejected
    zstd_frame_content_size #[0x28, 0xB5, 0x2F, 0xFD, 0x20, 0x2A] = .ok ((42 : I64), true) ∧
    zstd_frame_content_size #[0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x00, 0x2A] = .ok ((0 : I64), false) ∧
    zstd_frame_content_size #[0x28, 0xB5, 0x2F, 0xFD, 0x60, 0x01, 0x00] = .ok ((257 : I64), true) ∧
    zstd_frame_content_size #[0x28, 0xB5, 0x2F, 0xFD, 0xA0, 0x78, 0x56, 0x34, 0x12] = .ok ((0x12345678 : I64), true) ∧
    zstd_frame_content_size #[0x28, 0xB5, 0x2F, 0xFD, 0xE0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80] =
      .ok ((0 : I64), false) ∧
    zstd_frame_content_size #[0x28, 0xB5, 0x2F, 0xFD, 0x28, 0x2A] = .ok ((0 : I64), false) := by
  have hExact : ∀ (src : OdinSlice U8),
      src.size ≤ i64MaxInt.toNat →
      zstd_frame_content_size src = .ok (zstdFcsSpec src) := by
    intro src hmax
    unfold zstd_frame_content_size zstdFcsSpec
    rw [sliceLen_of_le src hmax, result_bind_ok]
    by_cases h6 : src.size < 6
    · have hlt : Int64.ofInt (Int.ofNat src.size) < (6 : I64) := by
        rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax]
        have : (6 : I64).toInt = 6 := rfl; omega
      simp only [hlt, ↓reduceIte, h6, ↓reduceDIte, result_pure]
    · have hnlt : ¬ (Int64.ofInt (Int.ofNat src.size) < (6 : I64)) := by
        rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax]
        have : (6 : I64).toInt = 6 := rfl; omega
      simp only [hnlt, ↓reduceIte, h6, ↓reduceDIte, result_bind_ok]
      have hsub0 : sliceSub src (0 : I64) (Int64.ofInt (Int.ofNat src.size)) = .ok (src.extract 0 src.size) :=
        sliceSub_ofNat src (lo := 0) (hi := src.size) (by omega) (Nat.le_refl _) hmax
      rw [hsub0, result_bind_ok, sliceLoadU32LE_extract0 src (by omega), result_bind_ok]
      have hmagic_lt : u32LEAt src 0 < 2 ^ 32 := by
        unfold u32LEAt; simp only [show 0 + 4 ≤ src.size by omega, ↓reduceDIte, Nat.zero_add]
        have h0 : (src[0]'(by omega)).toNat < 256 := (src[0]'(by omega)).toBitVec.isLt
        have h1 : (src[1]'(by omega)).toNat < 256 := (src[1]'(by omega)).toBitVec.isLt
        have h2 : (src[2]'(by omega)).toNat < 256 := (src[2]'(by omega)).toBitVec.isLt
        have h3 : (src[3]'(by omega)).toNat < 256 := (src[3]'(by omega)).toBitVec.isLt
        omega
      have hmagic_iff : (UInt32.ofNat (u32LEAt src 0) != (4247762216 : U32)) =
          (u32LEAt src 0 != 0xFD2FB528) := by
        by_cases hm : u32LEAt src 0 = 0xFD2FB528
        · rw [hm]; decide
        · have hne : UInt32.ofNat (u32LEAt src 0) ≠ (4247762216 : U32) := by
            intro heq
            have := congrArg UInt32.toNat heq
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hmagic_lt] at this
            have : (4247762216 : U32).toNat = 0xFD2FB528 := rfl
            omega
          rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hm]
      rw [hmagic_iff]
      by_cases hmag : (u32LEAt src 0 != 0xFD2FB528) = true
      · simp [hmag, result_pure]
      · simp only [hmag, Bool.false_eq_true, ↓reduceIte]
        -- sliceGet src 4
        unfold sliceGet
        have h4_nn : ¬ ((4 : I64).toInt < 0) := by decide
        have h4_n : (4 : I64).toInt.toNat = 4 := rfl
        have h4_lt : 4 < src.size := by omega
        simp only [h4_nn, ↓reduceDIte, h4_n, h4_lt, result_bind_ok]
        let fhd := src[4]'(by omega)
        have hfhd_lt : fhd.toNat < 256 := fhd.toBitVec.isLt
        rw [u8_and8_ne0]
        by_cases hres : ((src[4]'(by omega)).toNat / 8 % 2 != 0) = true
        · simp [hres, result_pure]
        · simp only [hres, Bool.false_eq_true, ↓reduceIte]
          unfold u8Shr
          have h6_ok : ¬ ((6 : U8).toNat >= 8) := by decide
          have h5_ok : ¬ ((5 : U8).toNat >= 8) := by decide
          simp only [h6_ok, h5_ok, ↓reduceIte, result_bind_ok]
          have hss_eq : (((fhd >>> (5 : U8)) &&& (1 : U8)) != (0 : U8)) = ((fhd.toNat / 32) % 2 != 0) := by
            have h1 := u8_shr5_and1 fhd
            by_cases hz : (fhd.toNat / 32) % 2 = 0
            · have : ((fhd >>> (5 : U8)) &&& (1 : U8)) = (0 : U8) := by
                apply UInt8.toNat_inj.mp; rw [h1, hz]; rfl
              simp [this, hz]
            · have hne : ((fhd >>> (5 : U8)) &&& (1 : U8)) ≠ (0 : U8) := by
                intro heq; have := congrArg UInt8.toNat heq; rw [h1] at this
                have : (0 : U8).toNat = 0 := rfl; omega
              rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hz]
          dsimp only [fhd] at hss_eq
          rw [hss_eq]
          -- dict_sizes lookup
          unfold fixedGet u8ToU64
          have hdict_nat : (fhd &&& (3 : U8)).toUInt64.toNat = fhd.toNat % 4 := by
            rw [UInt8.toNat_toUInt64, u8_and3]
          have hdict_lt : (fhd &&& (3 : U8)).toUInt64.toNat < 4 := by rw [hdict_nat]; omega
          dsimp only [fhd] at hdict_nat hdict_lt
          simp only [hdict_lt, ↓reduceDIte, result_bind_ok]
          have hdict_val : (#v[(0 : I64), (1 : I64), (2 : I64), (4 : I64)])[(src[4]'(by omega) &&& (3 : U8)).toUInt64.toNat]'hdict_lt =
              Int64.ofInt (Int.ofNat (zstdDictFieldSize ((src[4]'(by omega)).toNat % 4))) := by
            have hcases : (src[4]'(by omega)).toNat % 4 = 0 ∨ (src[4]'(by omega)).toNat % 4 = 1 ∨
                (src[4]'(by omega)).toNat % 4 = 2 ∨ (src[4]'(by omega)).toNat % 4 = 3 := by omega
            rcases hcases with h | h | h | h
            · simp only [hdict_nat, h, zstdDictFieldSize]; rfl
            · simp only [hdict_nat, h, zstdDictFieldSize]; rfl
            · simp only [hdict_nat, h, zstdDictFieldSize]; rfl
            · simp only [hdict_nat, h, zstdDictFieldSize]; rfl
          rw [hdict_val]
          let singleSeg := ((fhd.toNat / 32) % 2 != 0)
          let posNat := 5 + (if singleSeg then 0 else 1) + zstdDictFieldSize (fhd.toNat % 4)
          have hpos_le10 : posNat ≤ 10 := by
            have hds : zstdDictFieldSize (fhd.toNat % 4) ≤ 4 := by
              unfold zstdDictFieldSize; split <;> omega
            have hss : (if singleSeg then 0 else 1) ≤ 1 := by split <;> omega
            omega
          have hpos_eq : ((5 : I64) + (if singleSeg then (0 : I64) else (1 : I64))) +
              Int64.ofInt (Int.ofNat (zstdDictFieldSize (fhd.toNat % 4))) =
              Int64.ofInt (Int.ofNat posNat) := by
            have hss_i64 : (if singleSeg then (0 : I64) else (1 : I64)) =
                Int64.ofInt (Int.ofNat (if singleSeg then 0 else 1)) := by
              cases singleSeg <;> rfl
            rw [hss_i64, show (5 : I64) = Int64.ofInt (Int.ofNat 5) from rfl,
                int64_add_ofNat (by rw [i64MaxInt_toNat]; omega),
                int64_add_ofNat (by rw [i64MaxInt_toNat]; omega)]
          dsimp only [fhd, singleSeg, posNat] at hpos_eq
          rw [hpos_eq]
          have hfcs_nat : ((fhd >>> (6 : U8)) &&& (3 : U8)).toNat = fhd.toNat / 64 := u8_shr6_and3 fhd
          have hfcs_cases : fhd.toNat / 64 = 0 ∨ fhd.toNat / 64 = 1 ∨ fhd.toNat / 64 = 2 ∨ fhd.toNat / 64 = 3 := by omega
          rcases hfcs_cases with hf0 | hf1 | hf2 | hf3
          · -- fcs_flag = 0
            have heq0 : ((fhd >>> (6 : U8)) &&& (3 : U8)) = (0 : U8) := by
              apply UInt8.toNat_inj.mp; rw [hfcs_nat, hf0]; rfl
            dsimp only [fhd] at heq0 hf0
            simp only [heq0, beq_self_eq_true, ↓reduceIte, hf0]
            by_cases hss : singleSeg = true
            · have hadd1 : Int64.ofInt (Int.ofNat posNat) + (1 : I64) = Int64.ofInt (Int.ofNat (posNat + 1)) :=
                int64_add_ofNat (a := posNat) (b := 1) (by rw [i64MaxInt_toNat]; omega)
              dsimp only [posNat, singleSeg, fhd] at hadd1
              rw [hadd1]
              have hss' : ((src[4]'(by omega)).toNat / 32 % 2 != 0) = true := hss
              by_cases hfit : posNat + 1 ≤ src.size
              · have hngt : ¬ (Int64.ofInt (Int.ofNat (posNat + 1)) > Int64.ofInt (Int.ofNat src.size)) := by
                  intro h
                  have h' : Int64.ofInt (Int.ofNat src.size) < Int64.ofInt (Int.ofNat (posNat + 1)) := h
                  rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax,
                      int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)] at h'; omega
                have hcond : singleSeg = true ∧ posNat + 1 ≤ src.size := ⟨hss, hfit⟩
                have hti := int64_toInt_ofInt_nat (n := posNat) (by rw [i64MaxInt_toNat]; omega)
                have hlt : posNat < src.size := by omega
                dsimp only [posNat, singleSeg, fhd] at hngt hcond hti hlt
                simp only [hss', Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure] at hngt hcond hti hlt ⊢
                have hnn : ¬ (((5 + 0 + zstdDictFieldSize ((src[4]'(by omega)).toNat % 4) : Nat) : Int) < 0) := by omega
                simp only [hngt, decide_false, Bool.false_eq_true, ↓reduceIte, hcond, ↓reduceDIte,
                  hti, hnn, Int.toNat_natCast, hlt, result_bind_ok, result_pure]
                rfl
              · have hgt : Int64.ofInt (Int.ofNat (posNat + 1)) > Int64.ofInt (Int.ofNat src.size) := by
                  show Int64.ofInt (Int.ofNat src.size) < Int64.ofInt (Int.ofNat (posNat + 1))
                  rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax,
                      int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)]; omega
                have hcond : ¬ (singleSeg = true ∧ posNat + 1 ≤ src.size) := by omega
                dsimp only [posNat, singleSeg, fhd] at hgt hcond
                simp only [hss', Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure] at hgt hcond ⊢
                simp only [hgt, decide_true, ↓reduceIte, hcond, ↓reduceDIte, result_bind_ok, result_pure]
            · have hcond : ¬ (singleSeg = true ∧ posNat + 1 ≤ src.size) := fun h => hss h.1
              have hss_f : singleSeg = false := Bool.eq_false_iff.mpr hss
              dsimp only [posNat, singleSeg, fhd] at hss_f hcond
              simp [hss_f, hcond, result_pure, result_bind_ok]
          · -- fcs_flag = 1
            have heq1 : ((fhd >>> (6 : U8)) &&& (3 : U8)) = (1 : U8) := by
              apply UInt8.toNat_inj.mp; rw [hfcs_nat, hf1]; rfl
            dsimp only [fhd] at heq1 hf1
            simp only [heq1, beq_self_eq_true, ↓reduceIte, hf1]
            have hne10 : ((1 : U8) == (0 : U8)) = false := rfl
            simp only [hne10, Bool.false_eq_true, ↓reduceIte]
            have hadd2 : Int64.ofInt (Int.ofNat posNat) + (2 : I64) = Int64.ofInt (Int.ofNat (posNat + 2)) :=
              int64_add_ofNat (a := posNat) (b := 2) (by rw [i64MaxInt_toNat]; omega)
            dsimp only [posNat, singleSeg, fhd] at hadd2
            rw [hadd2]
            by_cases hfit : posNat + 2 ≤ src.size
            · have hngt : ¬ (Int64.ofInt (Int.ofNat (posNat + 2)) > Int64.ofInt (Int.ofNat src.size)) := by
                intro h
                have h' : Int64.ofInt (Int.ofNat src.size) < Int64.ofInt (Int.ofNat (posNat + 2)) := h
                rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax,
                    int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)] at h'; omega
              have hsub := sliceSub_ofNat src (lo := posNat) (hi := src.size) (by omega) (Nat.le_refl _) hmax
              have hld := sliceLoadU16LE_extract0 src hfit
              have h16_lt : u16LEAt src posNat < 2 ^ 16 := by
                unfold u16LEAt; simp only [hfit, ↓reduceDIte]
                have h0 : (src[posNat]'(by omega)).toNat < 256 := (src[posNat]'(by omega)).toBitVec.isLt
                have h1 : (src[posNat + 1]'(by omega)).toNat < 256 := (src[posNat + 1]'(by omega)).toBitVec.isLt
                omega
              have hu16 : (UInt16.ofNat (u16LEAt src posNat)).toNat = u16LEAt src posNat := by
                rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h16_lt]
              have hadd256 : Int64.ofInt (Int.ofNat (u16LEAt src posNat)) + (256 : I64) =
                  Int64.ofInt (Int.ofNat (u16LEAt src posNat + 256)) :=
                int64_add_ofNat (a := u16LEAt src posNat) (b := 256) (by rw [i64MaxInt_toNat]; omega)
              dsimp only [posNat, singleSeg, fhd] at hngt hfit hsub hld hu16 hadd256
              simp only [result_bind_ok, hngt, ↓reduceIte, hfit]
              rw [hsub, result_bind_ok, hld, result_bind_ok, result_pure, Result.ok.injEq, Prod.mk.injEq]
              refine ⟨?_, rfl⟩
              unfold u16ToI64
              rw [hu16]
              exact hadd256
            · have hgt : Int64.ofInt (Int.ofNat (posNat + 2)) > Int64.ofInt (Int.ofNat src.size) := by
                show Int64.ofInt (Int.ofNat src.size) < Int64.ofInt (Int.ofNat (posNat + 2))
                rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax,
                    int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)]; omega
              dsimp only [posNat, singleSeg, fhd] at hgt hfit
              simp only [result_bind_ok, hgt, ↓reduceIte, hfit, result_pure]
          · -- fcs_flag = 2
            have heq2 : ((fhd >>> (6 : U8)) &&& (3 : U8)) = (2 : U8) := by
              apply UInt8.toNat_inj.mp; rw [hfcs_nat, hf2]; rfl
            dsimp only [fhd] at heq2 hf2
            simp only [heq2, beq_self_eq_true, ↓reduceIte, hf2]
            have hne20 : ((2 : U8) == (0 : U8)) = false := rfl
            have hne21 : ((2 : U8) == (1 : U8)) = false := rfl
            simp only [hne20, hne21, Bool.false_eq_true, ↓reduceIte]
            have hadd4 : Int64.ofInt (Int.ofNat posNat) + (4 : I64) = Int64.ofInt (Int.ofNat (posNat + 4)) :=
              int64_add_ofNat (a := posNat) (b := 4) (by rw [i64MaxInt_toNat]; omega)
            dsimp only [posNat, singleSeg, fhd] at hadd4
            rw [hadd4]
            by_cases hfit : posNat + 4 ≤ src.size
            · have hngt : ¬ (Int64.ofInt (Int.ofNat (posNat + 4)) > Int64.ofInt (Int.ofNat src.size)) := by
                intro h
                have h' : Int64.ofInt (Int.ofNat src.size) < Int64.ofInt (Int.ofNat (posNat + 4)) := h
                rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax,
                    int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)] at h'; omega
              have hsub := sliceSub_ofNat src (lo := posNat) (hi := src.size) (by omega) (Nat.le_refl _) hmax
              have hld := sliceLoadU32LE_extract0 src hfit
              have h32_lt : u32LEAt src posNat < 2 ^ 32 := by
                unfold u32LEAt; simp only [hfit, ↓reduceDIte]
                have h0 : (src[posNat]'(by omega)).toNat < 256 := (src[posNat]'(by omega)).toBitVec.isLt
                have h1 : (src[posNat + 1]'(by omega)).toNat < 256 := (src[posNat + 1]'(by omega)).toBitVec.isLt
                have h2 : (src[posNat + 2]'(by omega)).toNat < 256 := (src[posNat + 2]'(by omega)).toBitVec.isLt
                have h3 : (src[posNat + 3]'(by omega)).toNat < 256 := (src[posNat + 3]'(by omega)).toBitVec.isLt
                omega
              have hu32 : (UInt32.ofNat (u32LEAt src posNat)).toNat = u32LEAt src posNat := by
                rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h32_lt]
              dsimp only [posNat, singleSeg, fhd] at hngt hfit hsub hld hu32
              simp only [result_bind_ok, hngt, ↓reduceIte, hfit]
              rw [hsub, result_bind_ok, hld, result_bind_ok, result_pure, Result.ok.injEq, Prod.mk.injEq]
              refine ⟨?_, rfl⟩
              unfold u32ToI64
              rw [hu32]
              rfl
            · have hgt : Int64.ofInt (Int.ofNat (posNat + 4)) > Int64.ofInt (Int.ofNat src.size) := by
                show Int64.ofInt (Int.ofNat src.size) < Int64.ofInt (Int.ofNat (posNat + 4))
                rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax,
                    int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)]; omega
              dsimp only [posNat, singleSeg, fhd] at hgt hfit
              simp only [result_bind_ok, hgt, ↓reduceIte, hfit, result_pure]
          · -- fcs_flag = 3
            have heq3 : ((fhd >>> (6 : U8)) &&& (3 : U8)) = (3 : U8) := by
              apply UInt8.toNat_inj.mp; rw [hfcs_nat, hf3]; rfl
            dsimp only [fhd] at heq3 hf3
            simp only [heq3, beq_self_eq_true, ↓reduceIte, hf3]
            have hne30 : ((3 : U8) == (0 : U8)) = false := rfl
            have hne31 : ((3 : U8) == (1 : U8)) = false := rfl
            have hne32 : ((3 : U8) == (2 : U8)) = false := rfl
            simp only [hne30, hne31, hne32, Bool.false_eq_true, ↓reduceIte]
            have hadd8 : Int64.ofInt (Int.ofNat posNat) + (8 : I64) = Int64.ofInt (Int.ofNat (posNat + 8)) :=
              int64_add_ofNat (a := posNat) (b := 8) (by rw [i64MaxInt_toNat]; omega)
            dsimp only [posNat, singleSeg, fhd] at hadd8
            rw [hadd8]
            by_cases hfit : posNat + 8 ≤ src.size
            · have hngt : ¬ (Int64.ofInt (Int.ofNat (posNat + 8)) > Int64.ofInt (Int.ofNat src.size)) := by
                intro h
                have h' : Int64.ofInt (Int.ofNat src.size) < Int64.ofInt (Int.ofNat (posNat + 8)) := h
                rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax,
                    int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)] at h'; omega
              have hsub := sliceSub_ofNat src (lo := posNat) (hi := src.size) (by omega) (Nat.le_refl _) hmax
              have hld := sliceLoadU64LE_extract0 src hfit
              have h64_lt := u64LEAt_lt src posNat
              have hu64 : (UInt64.ofNat (u64LEAt src posNat)).toNat = u64LEAt src posNat := by
                rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64_lt]
              have hmax64 : (i64ToU64 (Int64.ofInt i64MaxInt)).toNat = i64MaxInt.toNat := by decide
              dsimp only [posNat, singleSeg, fhd] at hngt hfit hsub hld hu64
              simp only [result_bind_ok, hngt, ↓reduceIte, hfit]
              rw [hsub, result_bind_ok, hld, result_bind_ok]
              by_cases hov63 : u64LEAt src (5 + (if ((src[4]'(by omega)).toNat / 32 % 2 != 0) = true then 0 else 1) +
                  zstdDictFieldSize ((src[4]'(by omega)).toNat % 4)) > i64MaxInt.toNat
              · have hgt63 : UInt64.ofNat (u64LEAt src (5 + (if ((src[4]'(by omega)).toNat / 32 % 2 != 0) = true then 0 else 1) +
                    zstdDictFieldSize ((src[4]'(by omega)).toNat % 4))) > i64ToU64 (Int64.ofInt i64MaxInt) := by
                  show i64ToU64 (Int64.ofInt i64MaxInt) < _
                  rw [UInt64.lt_iff_toNat_lt, hmax64, hu64]; exact hov63
                simp only [hgt63, hov63, ↓reduceIte, result_pure]
              · have hngt63 : ¬ (UInt64.ofNat (u64LEAt src (5 + (if ((src[4]'(by omega)).toNat / 32 % 2 != 0) = true then 0 else 1) +
                    zstdDictFieldSize ((src[4]'(by omega)).toNat % 4))) > i64ToU64 (Int64.ofInt i64MaxInt)) := by
                  intro h; have h' : i64ToU64 (Int64.ofInt i64MaxInt) < _ := h
                  rw [UInt64.lt_iff_toNat_lt, hmax64, hu64] at h'; exact hov63 h'
                simp only [hngt63, hov63, ↓reduceIte, result_pure, Result.ok.injEq, Prod.mk.injEq, and_true]
                apply Int64.toInt_inj.mp
                unfold u64ToI64
                have hle63 : u64LEAt src (5 + (if ((src[4]'(by omega)).toNat / 32 % 2 != 0) = true then 0 else 1) +
                    zstdDictFieldSize ((src[4]'(by omega)).toNat % 4)) ≤ i64MaxInt.toNat := by omega
                rw [int64_toInt_ofInt_nat hle63]
                have hlt263 : (UInt64.ofNat (u64LEAt src (5 + (if ((src[4]'(by omega)).toNat / 32 % 2 != 0) = true then 0 else 1) +
                    zstdDictFieldSize ((src[4]'(by omega)).toNat % 4)))).toBitVec.toNat < 2 ^ 63 := by
                  change (UInt64.ofNat _).toNat < 2 ^ 63
                  rw [hu64]; rw [i64MaxInt_toNat] at hle63; omega
                have hbv := BitVec.toInt_eq_toNat_cond (UInt64.ofNat (u64LEAt src (5 + (if ((src[4]'(by omega)).toNat / 32 % 2 != 0) = true then 0 else 1) +
                    zstdDictFieldSize ((src[4]'(by omega)).toNat % 4)))).toBitVec
                have h2lt : 2 * (UInt64.ofNat (u64LEAt src (5 + (if ((src[4]'(by omega)).toNat / 32 % 2 != 0) = true then 0 else 1) +
                    zstdDictFieldSize ((src[4]'(by omega)).toNat % 4)))).toBitVec.toNat < 2 ^ 64 := by omega
                rw [ite_eq_left_iff.mpr (fun hn => absurd h2lt hn)] at hbv
                change (UInt64.ofNat _).toBitVec.toInt = _
                rw [hbv]; change ((UInt64.ofNat _).toNat : Int) = _; rw [hu64]
            · have hgt : Int64.ofInt (Int.ofNat (posNat + 8)) > Int64.ofInt (Int.ofNat src.size) := by
                show Int64.ofInt (Int.ofNat src.size) < Int64.ofInt (Int.ofNat (posNat + 8))
                rw [Int64.lt_iff_toInt_lt, int64_toInt_ofInt_nat hmax,
                    int64_toInt_ofInt_nat (by rw [i64MaxInt_toNat]; omega)]; omega
              dsimp only [posNat, singleSeg, fhd] at hgt hfit
              simp only [result_bind_ok, hgt, ↓reduceIte, hfit, result_pure]
  refine ⟨hExact, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro src fcs hmax hok
  rw [hExact src hmax, Result.ok.injEq] at hok
  exact zstdFcsSpec_nonneg src fcs hok

end TinyQueryVerified.Stage28AvroProof
