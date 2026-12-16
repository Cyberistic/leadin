import LeadinTrusted.Semantics
import TinyQueryVerified.Stage5.ThriftCaptured
import TinyQueryVerified.Stage5.ThriftSpec

namespace TinyQueryVerified.Stage5.ThriftProof

open LeadinTrusted
open TinyQueryVerified.Stage5.ThriftCaptured
open TinyQueryVerified.Stage5.ThriftSpec

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_bind_ub {α β : Type} (m : String) (f : α → Result β) :
    ((Result.ub m : Result α) >>= f) = Result.ub m := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem derefMut_some {α : Type} (a : α) :
    derefMut (some a) = Result.ok a := rfl

private theorem i64_toInt_lt (x : I64) : x.toInt < 2 ^ 63 := Int64.toInt_lt x

private theorem i64_add_toInt_of_range {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hadd : a + b = Int64.ofInt (a.toInt + b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_add, Int64.toInt_ofInt_of_le hlo hhi]
    apply Int.bmod_eq_of_le <;> omega
  rw [hadd, Int64.toInt_ofInt_of_le hlo hhi]

private theorem i64_sub_toInt_of_range {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt - b.toInt)
    (hhi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  have hsub : a - b = Int64.ofInt (a.toInt - b.toInt) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_sub, Int64.toInt_ofInt_of_le hlo hhi]
    apply Int.bmod_eq_of_le <;> omega
  rw [hsub, Int64.toInt_ofInt_of_le hlo hhi]

private theorem i64ToU64_toNat_of_nonneg {x : I64} (hx0 : 0 ≤ x.toInt)
    (hx1 : x.toInt < 2 ^ 63) :
    (i64ToU64 x).toNat = x.toInt.toNat := by
  have hbv : x.toUInt64.toBitVec = x.toBitVec := rfl
  have h1 : x.toUInt64.toNat = x.toBitVec.toNat := by
    rw [← UInt64.toNat_toBitVec, hbv]
  have h2 : x.toInt = x.toBitVec.toInt := rfl
  show x.toUInt64.toNat = x.toInt.toNat
  rw [h1, h2, BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * x.toBitVec.toNat < 2 ^ 64 := by
    by_cases h : 2 * x.toBitVec.toNat < 2 ^ 64
    · exact h
    · exfalso
      have hge : x.toBitVec.toInt < 0 := by
        rw [BitVec.toInt_eq_toNat_cond]
        simp only [h, ↓reduceIte]
        have := x.toBitVec.isLt
        omega
      rw [← h2] at hge
      omega
  simp [hlt]

private theorem u64Shl_ok {a b : U64} (h : b.toNat < 64) :
    u64Shl a b = Result.ok (a <<< b) := by
  unfold u64Shl
  simp only [show ¬ (b.toNat ≥ 64) by omega, ↓reduceIte]

private theorem u64Shr_ok {a b : U64} (h : b.toNat < 64) :
    u64Shr a b = Result.ok (a >>> b) := by
  unfold u64Shr
  simp only [show ¬ (b.toNat ≥ 64) by omega, ↓reduceIte]

private theorem sliceLen_eq {α : Type} {s : Array α}
    (hsize : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  simp only [show ¬ ((s.size : Int) > i64MaxInt) by omega, ↓reduceIte]

private theorem sliceGet_eq {α : Type} {s : Array α} {idx : I64}
    (h0 : 0 ≤ idx.toInt) (h : idx.toInt.toNat < s.size) :
    sliceGet s idx = Result.ok (s[idx.toInt.toNat]'h) := by
  unfold sliceGet
  rw [dif_neg (by omega : ¬ (idx.toInt < 0)), dif_pos h]

private theorem sliceSub_eq {α : Type} {s : Array α} {lo hi : I64}
    (hlo : 0 ≤ lo.toInt) (hleh : lo.toInt ≤ hi.toInt)
    (hhi : hi.toInt.toNat ≤ s.size) :
    sliceSub s lo hi =
      Result.ok (s.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold sliceSub
  have h1 : ¬ lo.toInt < 0 := by omega
  have h2 : ¬ lo.toInt > hi.toInt := by omega
  have h3 : ¬ hi.toInt.toNat > s.size := by omega
  rw [if_neg h1, if_neg h2, if_neg h3]

private theorem fixedSetI64_eq {α : Type} {n : Nat} {a : Vector α n}
    {idx : I64} {val : α} (h0 : 0 ≤ idx.toInt)
    (h : idx.toInt.toNat < n) :
    fixedSetI64 a idx val = Result.ok (a.set idx.toInt.toNat val h) := by
  unfold fixedSetI64
  simp only [show ¬ (idx.toInt < 0) by omega, ↓reduceIte, h, dif_pos]

/-- `cfail` on a live reader, in equation form. -/
private theorem cfail_some_eq (r : CReader) (err : Error) (msg : OdinString) :
    cfail (some r) err msg =
      Result.ok (some (if r.err = Error.None then { r with err := err, msg := msg } else r)) := by
  unfold cfail
  by_cases herr : r.err = Error.None
  · have hbeq : (r.err == Error.None) = true := beq_iff_eq.mpr herr
    simp only [derefMut_some, result_bind_ok, hbeq, ↓reduceIte, herr, if_pos herr,
      result_pure, show ((Error.None == Error.None) : Bool) = true from rfl]
  · simp only [derefMut_some, result_bind_ok, herr, if_neg, result_pure]
    simp [beq_iff_eq, herr]

private theorem cfail_some_exists (r : CReader) (err : Error) (msg : OdinString) :
    ∃ r', cfail (some r) err msg = Result.ok (some r') ∧
      r'.pos = r.pos ∧ r'.data = r.data ∧ r'.depth = r.depth ∧ r'.last = r.last ∧
      (r.err = Error.None → r'.err = err ∧ r'.msg = msg) ∧
      (r.err ≠ Error.None → r' = r) := by
  refine ⟨if r.err = Error.None then { r with err := err, msg := msg } else r,
    cfail_some_eq r err msg, ?_, ?_, ?_, ?_, fun h => ⟨by simp [h], by simp [h]⟩,
    fun h => by simp [h]⟩
  · by_cases h : r.err = Error.None <;> simp [h]
  · by_cases h : r.err = Error.None <;> simp [h]
  · by_cases h : r.err = Error.None <;> simp [h]
  · by_cases h : r.err = Error.None <;> simp [h]

theorem creader_valid :
    ∀ data, (data.size : Int) ≤ i64MaxInt →
      ∃ r, creader data = Result.ok r ∧ validReader r ∧ r.err = Error.None ∧
        r.pos = 0 ∧ r.depth = 0 := by
  intro data hsize
  refine ⟨{ data := data }, rfl, ⟨hsize, by simp, by simp, by simp, by simp⟩, rfl, rfl, rfl⟩

theorem cfail_error_sticky :
    ∀ r err msg, (r.err ≠ Error.None → cfail (some r) err msg = Result.ok (some r)) ∧
      (r.err = Error.None → ∃ r', cfail (some r) err msg = Result.ok (some r') ∧
        r'.err = err ∧ r'.pos = r.pos ∧ r'.depth = r.depth ∧ r'.data = r.data) := by
  intro r err msg
  constructor
  · intro hne
    rw [cfail_some_eq]
    simp only [hne, ↓reduceIte]
  · intro he
    refine ⟨{ r with err := err, msg := msg }, ?_, rfl, rfl, rfl, rfl⟩
    rw [cfail_some_eq]
    simp only [he, ↓reduceIte]

theorem read_byte_nil_ub :
    read_byte none = Result.ub "nil pointer dereference" := rfl

private theorem validReader_congr {r r' : CReader} (hv : validReader r)
    (hd : r'.data = r.data) (hp : r'.pos = r.pos) (hdep : r'.depth = r.depth) :
    validReader r' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  exact ⟨by rw [hd]; exact h1, by rw [hp]; exact h2, by rw [hp, hd]; exact h3,
    by rw [hdep]; exact h4, by rw [hdep]; exact h5⟩

private theorem read_byte_some_eof {r : CReader}
    (hsize : (r.data.size : Int) ≤ i64MaxInt)
    (hpos : r.pos.toInt = (r.data.size : Int)) :
    ∃ r', read_byte (some r) = Result.ok ((0 : U8), some r') ∧
      r'.pos = r.pos ∧ r'.data = r.data ∧ r'.depth = r.depth ∧
      (r.err = Error.None → r'.err = Error.Corrupt_Metadata) ∧
      (r.err ≠ Error.None → r' = r) := by
  have hsize2 : (r.data.size : Int) < 2 ^ 63 := by
    have h := hsize
    unfold i64MaxInt at h
    omega
  have hlen : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
    Int64.toInt_ofInt_of_le (by omega) hsize2
  have hge : r.pos ≥ Int64.ofInt (r.data.size : Int) := by
    rw [ge_iff_le, Int64.le_iff_toInt_le, hlen]
    omega
  unfold read_byte
  simp only [derefMut_some, result_bind_ok, sliceLen_eq hsize]
  rw [if_pos hge]
  by_cases herr : r.err = Error.None
  · rw [cfail_some_eq]
    simp only [herr, if_pos herr, result_bind_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => (h rfl).elim⟩
  · rw [cfail_some_eq]
    simp only [herr, if_neg herr, result_bind_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, fun h => False.elim h, fun _ => rfl⟩

private theorem read_byte_some_lt {r : CReader}
    (hsize : (r.data.size : Int) ≤ i64MaxInt) (hpos0 : 0 ≤ r.pos.toInt)
    (hposlt : r.pos.toInt < (r.data.size : Int))
    (hidx : r.pos.toInt.toNat < r.data.size) :
    read_byte (some r) =
      Result.ok (r.data[r.pos.toInt.toNat]'hidx, some { r with pos := r.pos + (1 : I64) }) := by
  have hsize2 : (r.data.size : Int) < 2 ^ 63 := by
    have h := hsize
    unfold i64MaxInt at h
    omega
  have hlen : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
    Int64.toInt_ofInt_of_le (by omega) hsize2
  have hnge : ¬ (r.pos ≥ Int64.ofInt (r.data.size : Int)) := by
    rw [ge_iff_le, Int64.le_iff_toInt_le, hlen]
    omega
  unfold read_byte
  simp only [derefMut_some, result_bind_ok, sliceLen_eq hsize]
  rw [if_neg hnge, sliceGet_eq hpos0 hidx]
  simp only [result_bind_ok, result_pure]

theorem read_byte_safe_and_monotone :
    ∀ r, validReader r →
      ∃ b r', read_byte (some r) = Result.ok (b, some r') ∧ validReader r' ∧
        r'.data = r.data ∧
        (r.pos.toInt = (r.data.size : Int) → b = 0 ∧ r'.pos = r.pos ∧
          (r.err = Error.None → r'.err = Error.Corrupt_Metadata)) ∧
        (r.pos.toInt < (r.data.size : Int) →
          r'.pos.toInt = r.pos.toInt + 1 ∧ r'.err = r.err) := by
  intro r hv
  obtain ⟨hsize, hpos0, hposle, hdepth0, hdepthle⟩ := hv
  have hsize2 : (r.data.size : Int) < 2 ^ 63 := by
    have h := hsize
    unfold i64MaxInt at h
    omega
  by_cases heof : r.pos.toInt = (r.data.size : Int)
  · obtain ⟨r', hr', hpos, hdata, hdep, herrE, -⟩ := read_byte_some_eof hsize heof
    exact ⟨0, r', hr',
      validReader_congr ⟨hsize, hpos0, hposle, hdepth0, hdepthle⟩ hdata hpos hdep,
      hdata, fun _ => ⟨rfl, hpos, herrE⟩, fun hlt => absurd heof (by omega)⟩
  · have hlt : r.pos.toInt < (r.data.size : Int) := by omega
    have hidx : r.pos.toInt.toNat < r.data.size := by
      have hcast : ((r.pos.toInt.toNat : Int)) = r.pos.toInt :=
        Int.toNat_of_nonneg hpos0
      omega
    have h1 : ((1 : I64).toInt : Int) = 1 := rfl
    have hadd : (r.pos + (1 : I64)).toInt = r.pos.toInt + 1 := by
      have h := i64_add_toInt_of_range (a := r.pos) (b := (1 : I64)) (by omega) (by omega)
      simpa using h
    refine ⟨r.data[r.pos.toInt.toNat]'hidx, { r with pos := r.pos + (1 : I64) },
      read_byte_some_lt hsize hpos0 hlt hidx, ?_, rfl,
      fun he => absurd he heof, fun _ => ⟨?_, rfl⟩⟩
    · exact ⟨hsize, by show 0 ≤ (r.pos + (1 : I64)).toInt; rw [hadd]; omega,
        by show (r.pos + (1 : I64)).toInt ≤ (r.data.size : Int); rw [hadd]; omega,
        hdepth0, hdepthle⟩
    · show (r.pos + (1 : I64)).toInt = r.pos.toInt + 1
      exact hadd

private theorem read_bytes_some_fail {r : CReader} {n : I64}
    (hsize : (r.data.size : Int) ≤ i64MaxInt)
    (hbound : n.toInt ≤ i64MaxInt - r.pos.toInt)
    (hfail : n.toInt < 0 ∨ r.pos.toInt + n.toInt > (r.data.size : Int)) :
    ∃ r', read_bytes (some r) n = Result.ok ((#[] : OdinSlice U8), some r') ∧
      r'.pos = r.pos ∧ r'.data = r.data ∧ r'.depth = r.depth ∧
      (r.err = Error.None → r'.err = Error.Corrupt_Metadata) ∧
      (r.err ≠ Error.None → r' = r) := by
  have hsize2 : (r.data.size : Int) < 2 ^ 63 := by
    have h := hsize
    unfold i64MaxInt at h
    omega
  have hlen : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
    Int64.toInt_ofInt_of_le (by omega) hsize2
  unfold read_bytes
  simp only [derefMut_some, result_bind_ok, sliceLen_eq hsize, result_pure]
  by_cases hn : n.toInt < 0
  · have hnI : n < (0 : I64) := by
      rw [Int64.lt_iff_toInt_lt]
      exact hn
    simp only [hnI, if_pos hnI, result_bind_ok, result_pure, ↓reduceIte]
    rw [cfail_some_eq]
    by_cases herr : r.err = Error.None
    · simp only [herr, if_pos herr, result_bind_ok]
      exact ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => (h rfl).elim⟩
    · simp only [herr, if_neg herr, result_bind_ok]
      exact ⟨_, rfl, rfl, rfl, rfl, fun h => False.elim h, fun _ => rfl⟩
  · have hnI : ¬ (n < (0 : I64)) := by
      rw [Int64.lt_iff_toInt_lt]
      exact hn
    have hn0 : 0 ≤ n.toInt := by omega
    have hgt : r.pos.toInt + n.toInt > (r.data.size : Int) := by
      rcases hfail with h | h
      · omega
      · exact h
    by_cases hposlt : r.pos < (0 : I64)
    · simp only [hnI, hposlt, decide_true, result_bind_ok, result_pure, ↓reduceIte]
      rw [cfail_some_eq]
      by_cases herr : r.err = Error.None
      · simp only [herr, result_bind_ok, ↓reduceIte]
        exact ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => (h rfl).elim⟩
      · simp only [herr, result_bind_ok, ↓reduceIte]
        exact ⟨_, rfl, rfl, rfl, rfl, fun h => False.elim h, fun _ => rfl⟩
    · have hpos0 : 0 ≤ r.pos.toInt := by
        have h0 : ((0 : I64).toInt : Int) = 0 := rfl
        rw [Int64.lt_iff_toInt_lt, h0] at hposlt
        omega
      by_cases hposgt : r.pos > Int64.ofInt (r.data.size : Int)
      · simp only [hnI, hposlt, hposgt, decide_false, decide_true, Bool.false_eq_true,
          result_bind_ok, result_pure, ↓reduceIte]
        rw [cfail_some_eq]
        by_cases herr : r.err = Error.None
        · simp only [herr, result_bind_ok, ↓reduceIte]
          exact ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => (h rfl).elim⟩
        · simp only [herr, result_bind_ok, ↓reduceIte]
          exact ⟨_, rfl, rfl, rfl, rfl, fun h => False.elim h, fun _ => rfl⟩
      · have hposle : r.pos.toInt ≤ (r.data.size : Int) := by
          rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hlen] at hposgt
          omega
        have hsub : (Int64.ofInt (r.data.size : Int) - r.pos).toInt =
            (r.data.size : Int) - r.pos.toInt := by
          have h := Int64.toInt_sub (Int64.ofInt (r.data.size : Int)) r.pos
          rw [hlen] at h
          rw [h, Int.bmod_eq_of_le (by omega) (by omega)]
        have hngt : n > Int64.ofInt (r.data.size : Int) - r.pos := by
          rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hsub]
          omega
        simp only [hnI, hposlt, hposgt, hngt, decide_false, decide_true, Bool.false_eq_true,
          result_bind_ok, result_pure, ↓reduceIte]
        rw [cfail_some_eq]
        by_cases herr : r.err = Error.None
        · simp only [herr, result_bind_ok, ↓reduceIte]
          exact ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => (h rfl).elim⟩
        · simp only [herr, result_bind_ok, ↓reduceIte]
          exact ⟨_, rfl, rfl, rfl, rfl, fun h => False.elim h, fun _ => rfl⟩

private theorem read_bytes_some_ok {r : CReader} {n : I64}
    (hsize : (r.data.size : Int) ≤ i64MaxInt) (hpos0 : 0 ≤ r.pos.toInt)
    (hn0 : 0 ≤ n.toInt) (hle : r.pos.toInt + n.toInt ≤ (r.data.size : Int)) :
    read_bytes (some r) n =
      Result.ok (r.data.extract r.pos.toInt.toNat (r.pos + n).toInt.toNat,
        some { r with pos := r.pos + n }) := by
  have hsize2 : (r.data.size : Int) < 2 ^ 63 := by
    have h := hsize
    unfold i64MaxInt at h
    omega
  have hlen : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
    Int64.toInt_ofInt_of_le (by omega) hsize2
  have hsum : (r.pos + n).toInt = r.pos.toInt + n.toInt :=
    i64_add_toInt_of_range (by omega) (by omega)
  have hsub : (Int64.ofInt (r.data.size : Int) - r.pos).toInt =
      (r.data.size : Int) - r.pos.toInt := by
    have h := Int64.toInt_sub (Int64.ofInt (r.data.size : Int)) r.pos
    rw [hlen] at h
    rw [h, Int.bmod_eq_of_le (by omega) (by omega)]
  have hnI : ¬ (n < (0 : I64)) := by
    have h0int : ((0 : I64).toInt : Int) = 0 := rfl
    rw [Int64.lt_iff_toInt_lt]
    omega
  have hposNotNeg : ¬ (r.pos < (0 : I64)) := by
    have h0int : ((0 : I64).toInt : Int) = 0 := rfl
    rw [Int64.lt_iff_toInt_lt]
    omega
  have hposNotGt : ¬ (r.pos > Int64.ofInt (r.data.size : Int)) := by
    rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hlen]
    omega
  have hnotgt : ¬ (n > Int64.ofInt (r.data.size : Int) - r.pos) := by
    rw [gt_iff_lt, Int64.lt_iff_toInt_lt, hsub]
    omega
  have hcastsum : (((r.pos + n).toInt.toNat : Int)) = r.pos.toInt + n.toInt := by
    rw [hsum]
    exact Int.toNat_of_nonneg (by omega)
  have hhi : (r.pos + n).toInt.toNat ≤ r.data.size := by omega
  unfold read_bytes
  simp only [derefMut_some, result_bind_ok, sliceLen_eq hsize, result_pure,
    hnI, hposNotNeg, hposNotGt, hnotgt, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [sliceSub_eq hpos0 (by rw [hsum]; omega) hhi]
  simp only [result_bind_ok, result_pure]

theorem read_bytes_safe_and_bounds :
    ∀ r, validReader r → ∀ n : I64, n.toInt ≤ i64MaxInt - r.pos.toInt →
      ∃ bs r', read_bytes (some r) n = Result.ok (bs, some r') ∧ validReader r' ∧
        r'.data = r.data ∧
        ((n.toInt < 0 ∨ r.pos.toInt + n.toInt > (r.data.size : Int)) →
          bs = #[] ∧ r'.pos = r.pos ∧
            (r.err = Error.None → r'.err = Error.Corrupt_Metadata)) ∧
        ((0 ≤ n.toInt ∧ r.pos.toInt + n.toInt ≤ (r.data.size : Int)) →
          (bs.size : Int) = n.toInt ∧ r'.pos.toInt = r.pos.toInt + n.toInt ∧
            r'.err = r.err) := by
  intro r hv n hbound
  obtain ⟨hsize, hpos0, hposle, hdepth0, hdepthle⟩ := hv
  by_cases hfail : n.toInt < 0 ∨ r.pos.toInt + n.toInt > (r.data.size : Int)
  · obtain ⟨r', hr', hpos, hdata, hdep, herrE, -⟩ :=
      read_bytes_some_fail hsize hbound hfail
    refine ⟨#[], r', hr',
      validReader_congr ⟨hsize, hpos0, hposle, hdepth0, hdepthle⟩ hdata hpos hdep,
      hdata, fun _ => ⟨rfl, hpos, herrE⟩, ?_⟩
    intro hsucc
    rcases hfail with h | h <;> omega
  · have hn0 : 0 ≤ n.toInt := by omega
    have hle : r.pos.toInt + n.toInt ≤ (r.data.size : Int) := by omega
    have hsize2 : (r.data.size : Int) < 2 ^ 63 := by
      have h := hsize
      unfold i64MaxInt at h
      omega
    have hsum : (r.pos + n).toInt = r.pos.toInt + n.toInt :=
      i64_add_toInt_of_range (by omega) (by omega)
    refine ⟨r.data.extract r.pos.toInt.toNat (r.pos + n).toInt.toNat,
      { r with pos := r.pos + n }, read_bytes_some_ok hsize hpos0 hn0 hle, ?_, rfl,
      fun h => by rcases h with h | h <;> omega, ?_⟩
    · exact ⟨hsize, by show 0 ≤ (r.pos + n).toInt; rw [hsum]; omega,
        by show (r.pos + n).toInt ≤ (r.data.size : Int); rw [hsum]; omega,
        hdepth0, hdepthle⟩
    · intro _
      refine ⟨?_, ?_, rfl⟩
      · have hcastpos : ((r.pos.toInt.toNat : Int)) = r.pos.toInt :=
          Int.toNat_of_nonneg hpos0
        have hcastsum : (((r.pos + n).toInt.toNat : Int)) =
            r.pos.toInt + n.toInt := by
          rw [hsum]
          exact Int.toNat_of_nonneg (by omega)
        have hleNat : r.pos.toInt.toNat ≤ (r.pos + n).toInt.toNat := by omega
        have hleSize : (r.pos + n).toInt.toNat ≤ r.data.size := by omega
        rw [Array.size_extract, Nat.min_eq_left hleSize]
        omega
      · show (r.pos + n).toInt = r.pos.toInt + n.toInt
        exact hsum

private theorem struct_begin_some_ge {r : CReader}
    (hdepth : r.depth.toInt = 32) :
    ∃ r', struct_begin (some r) = Result.ok (some r') ∧
      r'.pos = r.pos ∧ r'.data = r.data ∧ r'.depth = r.depth ∧
      (r.err = Error.None → r'.err = Error.Corrupt_Metadata) ∧
      (r.err ≠ Error.None → r' = r) := by
  have hge : r.depth ≥ (32 : I64) := by
    have h32int : ((32 : I64).toInt : Int) = 32 := rfl
    rw [ge_iff_le, Int64.le_iff_toInt_le]
    show ((32 : I64).toInt) ≤ r.depth.toInt
    omega
  unfold struct_begin
  simp only [derefMut_some, result_bind_ok]
  rw [if_pos hge, cfail_some_eq]
  by_cases herr : r.err = Error.None
  · simp only [herr, if_pos herr, result_bind_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => (h rfl).elim⟩
  · simp only [herr, if_neg herr, result_bind_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, fun h => False.elim h, fun _ => rfl⟩

private theorem struct_begin_some_lt {r : CReader}
    (hdepth0 : 0 ≤ r.depth.toInt) (hdepthlt : r.depth.toInt < 32)
    (hidx : r.depth.toInt.toNat < 32) :
    struct_begin (some r) =
      Result.ok (some { r with last := r.last.set r.depth.toInt.toNat 0 hidx, depth := r.depth + (1 : I64) }) := by
  have hnge : ¬ (r.depth ≥ (32 : I64)) := by
    have h32int : ((32 : I64).toInt : Int) = 32 := rfl
    rw [ge_iff_le, Int64.le_iff_toInt_le]
    show ¬ (((32 : I64).toInt) ≤ r.depth.toInt)
    omega
  unfold struct_begin
  simp only [derefMut_some, result_bind_ok]
  rw [if_neg hnge, fixedSetI64_eq hdepth0 hidx]
  simp only [result_bind_ok, result_pure]

private theorem struct_end_some_eq (r : CReader) :
    struct_end (some r) =
      Result.ok (some (if r.depth > (0 : I64) then
        { r with depth := r.depth - (1 : I64) } else r)) := by
  unfold struct_end
  by_cases h : r.depth > (0 : I64)
  · simp only [derefMut_some, result_bind_ok, if_pos h, result_pure]
  · simp only [derefMut_some, result_bind_ok, if_neg h, result_pure]

theorem struct_begin_end_depth_safe :
    ∀ r, validReader r →
      (∃ r1, struct_begin (some r) = Result.ok (some r1) ∧ validReader r1 ∧
        (r.depth.toInt = 32 → r1.depth = r.depth ∧
          (r.err = Error.None → r1.err = Error.Corrupt_Metadata)) ∧
        (r.depth.toInt < 32 → r1.depth.toInt = r.depth.toInt + 1)) ∧
      (∃ r2, struct_end (some r) = Result.ok (some r2) ∧ validReader r2 ∧
        (r.depth.toInt = 0 → r2.depth = 0) ∧
        (r.depth.toInt > 0 → r2.depth.toInt = r.depth.toInt - 1)) := by
  intro r hv
  obtain ⟨hsize, hpos0, hposle, hdepth0, hdepthle⟩ := hv
  constructor
  · by_cases h32 : r.depth.toInt = 32
    · obtain ⟨r1, hr1, hpos, hdata, hdep, herrE, -⟩ := struct_begin_some_ge h32
      exact ⟨r1, hr1,
        validReader_congr ⟨hsize, hpos0, hposle, hdepth0, hdepthle⟩ hdata hpos hdep,
        fun _ => ⟨hdep, herrE⟩, fun hlt => absurd h32 (by omega)⟩
    · have hlt32 : r.depth.toInt < 32 := by omega
      have hidx : r.depth.toInt.toNat < 32 := by
        have hcast : ((r.depth.toInt.toNat : Int)) = r.depth.toInt :=
          Int.toNat_of_nonneg hdepth0
        omega
      have h1 : ((1 : I64).toInt : Int) = 1 := rfl
      have hadd : (r.depth + (1 : I64)).toInt = r.depth.toInt + 1 := by
        have h := i64_add_toInt_of_range (a := r.depth) (b := (1 : I64))
          (by omega) (by omega)
        simpa using h
      refine ⟨{ r with last := r.last.set r.depth.toInt.toNat 0 hidx, depth := r.depth + (1 : I64) },
        struct_begin_some_lt hdepth0 hlt32 hidx, ?_,
        fun h => absurd h h32, fun _ => ?_⟩
      · exact ⟨hsize, hpos0, hposle,
          by show 0 ≤ (r.depth + (1 : I64)).toInt; rw [hadd]; omega,
          by show (r.depth + (1 : I64)).toInt ≤ 32; rw [hadd]; omega⟩
      · show (r.depth + (1 : I64)).toInt = r.depth.toInt + 1
        exact hadd
  · by_cases hgt : 0 < r.depth.toInt
    · have hgtI : r.depth > (0 : I64) := by
        rw [gt_iff_lt, Int64.lt_iff_toInt_lt]
        exact hgt
      have h1 : ((1 : I64).toInt : Int) = 1 := rfl
      have hsub : (r.depth - (1 : I64)).toInt = r.depth.toInt - 1 := by
        have h := i64_sub_toInt_of_range (a := r.depth) (b := (1 : I64))
          (by omega) (by omega)
        simpa using h
      have heq : struct_end (some r) =
          Result.ok (some { r with depth := r.depth - (1 : I64) }) := by
        rw [struct_end_some_eq]
        simp only [if_pos hgtI]
      refine ⟨{ r with depth := r.depth - (1 : I64) }, heq, ?_,
        fun h0 => absurd h0 (by omega), fun _ => ?_⟩
      · exact ⟨hsize, hpos0, hposle,
          by show 0 ≤ (r.depth - (1 : I64)).toInt; rw [hsub]; omega,
          by show (r.depth - (1 : I64)).toInt ≤ 32; rw [hsub]; omega⟩
      · show (r.depth - (1 : I64)).toInt = r.depth.toInt - 1
        exact hsub
    · have h0 : r.depth.toInt = 0 := by omega
      have hngtI : ¬ (r.depth > (0 : I64)) := by
        have h0int : ((0 : I64).toInt : Int) = 0 := rfl
        rw [gt_iff_lt, Int64.lt_iff_toInt_lt]
        omega
      have heq : struct_end (some r) = Result.ok (some r) := by
        rw [struct_end_some_eq]
        simp only [if_neg hngtI]
      refine ⟨r, heq, ⟨hsize, hpos0, hposle, hdepth0, hdepthle⟩, fun _ => ?_,
        fun h => absurd h (by omega)⟩
      apply Int64.toInt_inj.mp
      show r.depth.toInt = ((0 : I64).toInt)
      exact h0

private def varintCond : (U64 × Option CReader × I64) → Result Bool :=
  fun (__cst_18 : (U64 × Option CReader × I64)) => do
    let (__cst_18_out, __cst_18_r, __cst_18_shift) := __cst_18
    pure (true)

private def varintBody : (U64 × Option CReader × I64) →
    Result (LoopStep (U64 × Option CReader × I64) (U64 × Option CReader)) :=
  fun (__bst_19 : (U64 × Option CReader × I64)) => do
    let (__bst_19_out, __bst_19_r, __bst_19_shift) := __bst_19
    let mut out : U64 := __bst_19_out
    let mut r : (Option CReader) := __bst_19_r
    let mut shift : I64 := __bst_19_shift
    let __mcall_20 := (← read_byte (r))
    r := __mcall_20.2
    let mut b : U8 := __mcall_20.1
    if (((← derefMut (r))).err != Error.None) then do
      return LoopStep.ret (((0 : U64), r))
    if ((shift == (63 : I64)) && (b > (1 : U8))) then do
      let __mupd_22 := (← cfail (r) (Error.Corrupt_Metadata)
        ((#[(116 : U8), (104 : U8), (114 : U8), (105 : U8), (102 : U8), (116 : U8),
          (32 : U8), (118 : U8), (97 : U8), (114 : U8), (105 : U8), (110 : U8),
          (116 : U8), (32 : U8), (111 : U8), (118 : U8), (101 : U8), (114 : U8),
          (102 : U8), (108 : U8), (111 : U8), (119 : U8)] : OdinString)))
      r := __mupd_22
      return LoopStep.ret (((0 : U64), r))
    let __asgn_23 : U64 :=
      (← u64Shl ((u8ToU64 ((b &&& (127 : U8))))) ((i64ToU64 (shift))))
    let __upd_24 : U64 := (out ||| __asgn_23)
    out := __upd_24
    if (b < (128 : U8)) then do
      return LoopStep.ret ((out, r))
    if ((shift + (7 : I64)) > (63 : I64)) then do
      let __mupd_25 := (← cfail (r) (Error.Corrupt_Metadata)
        ((#[(116 : U8), (104 : U8), (114 : U8), (105 : U8), (102 : U8), (116 : U8),
          (32 : U8), (118 : U8), (97 : U8), (114 : U8), (105 : U8), (110 : U8),
          (116 : U8), (32 : U8), (111 : U8), (118 : U8), (101 : U8), (114 : U8),
          (102 : U8), (108 : U8), (111 : U8), (119 : U8)] : OdinString)))
      r := __mupd_25
      return LoopStep.ret (((0 : U64), r))
    let __asgn_26 : I64 := (7 : I64)
    let __upd_27 : I64 := (shift + __asgn_26)
    shift := __upd_27
    return LoopStep.cont (out, r, shift)

private theorem read_varint_eq_while (fuel : Nat) (r : CReader) :
    read_varint fuel (some r) = (do
      match ← whileLoop fuel varintCond varintBody ((0 : U64), some r, (0 : I64)) with
      | .ret __lret_28 => return __lret_28
      | .done _ => Result.ub "unreachable end of procedure") := rfl

private theorem while_varint_safe :
    ∀ (fuel : Nat) (out : U64) (cur : CReader) (shift : I64) (k : Nat),
      shift.toInt = 7 * (k : Int) → k ≤ 9 → 10 - k ≤ fuel → validReader cur →
      ∃ v r', whileLoop fuel varintCond varintBody (out, some cur, shift) =
          Result.ok (LoopOut.ret (v, some r')) ∧ validReader r' ∧
        r'.data = cur.data ∧ cur.pos.toInt ≤ r'.pos.toInt ∧
        r'.pos.toInt ≤ cur.pos.toInt + ((10 - k : Nat) : Int) ∧
        (r'.err ≠ Error.None → v = 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro out cur shift k _ hk hfuel _
    exfalso
    omega
  | succ fuel ih =>
    intro out cur shift k hshift hk hfuel hv
    obtain ⟨hsize, hpos0, hposle, hdepth0, hdepthle⟩ := hv
    obtain ⟨b, cur1, hrb, hv1, hdata1, himpl1, himpl2⟩ :=
      read_byte_safe_and_monotone cur ⟨hsize, hpos0, hposle, hdepth0, hdepthle⟩
    have hmono : cur.pos.toInt ≤ cur1.pos.toInt ∧
        cur1.pos.toInt ≤ cur.pos.toInt + 1 := by
      by_cases heof : cur.pos.toInt = (cur.data.size : Int)
      · obtain ⟨_, hposEq, _⟩ := himpl1 heof
        have hposEqInt : cur1.pos.toInt = cur.pos.toInt := congrArg Int64.toInt hposEq
        omega
      · have hlt : cur.pos.toInt < (cur.data.size : Int) := by omega
        obtain ⟨hposEq, _⟩ := himpl2 hlt
        omega
    have hv1' := hv1
    obtain ⟨hsize1, hpos10, hposle1, hdepth01, hdepthle1⟩ := hv1'
    have hshiftNat : (i64ToU64 shift).toNat = 7 * k := by
      have hcast : ((shift.toInt.toNat : Int)) = shift.toInt :=
        Int.toNat_of_nonneg (by omega)
      rw [i64ToU64_toNat_of_nonneg (by omega) (by omega)]
      omega
    have hshl : u64Shl (u8ToU64 (b &&& (127 : U8))) (i64ToU64 shift) =
        Result.ok (u8ToU64 (b &&& (127 : U8)) <<< i64ToU64 shift) :=
      u64Shl_ok (by rw [hshiftNat]; omega)
    by_cases herr1 : cur1.err ≠ Error.None
    · -- Sticky error after the byte: return (0, cur1).
      have hbeq : (cur1.err != Error.None) = true := bne_iff_ne.mpr herr1
      have hbody : varintBody (out, some cur, shift) =
          Result.ok (LoopStep.ret ((0 : U64), some cur1)) := by
        unfold varintBody
        simp only [hrb, result_bind_ok, derefMut_some, hbeq, ↓reduceIte,
          result_pure]
      refine ⟨0, cur1, ?_, hv1, hdata1, hmono.1, by omega, fun _ => rfl⟩
      simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hbody]
    · have herr1eq : cur1.err = Error.None := by
        by_cases heq : cur1.err = Error.None
        · exact heq
        · exact absurd heq herr1
      have hbeq : (cur1.err != Error.None) = false := by simp [herr1eq]
      by_cases h10 : ((shift == (63 : I64)) && (b > (1 : U8))) = true
      · -- 10th byte overflow (`shift == 63 && b > 1`): cfail and return 0.
        have hbody : ∃ r2, varintBody (out, some cur, shift) =
            Result.ok (LoopStep.ret ((0 : U64), some r2)) ∧
            r2.pos = cur1.pos ∧ r2.data = cur1.data ∧ r2.depth = cur1.depth ∧
            (cur1.err = Error.None → r2.err = Error.Corrupt_Metadata) := by
          unfold varintBody
          simp only [hrb, result_bind_ok, derefMut_some, hbeq, Bool.false_eq_true,
            h10, ↓reduceIte]
          rw [cfail_some_eq]
          simp only [herr1eq, ↓reduceIte, result_bind_ok, result_pure]
          exact ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        obtain ⟨r2, hbody2, hpos2, hdata2, hdep2, _⟩ := hbody
        have hpos2Int : r2.pos.toInt = cur1.pos.toInt := congrArg Int64.toInt hpos2
        refine ⟨0, r2, ?_,
          validReader_congr hv1 hdata2 hpos2 hdep2, hdata2.trans hdata1,
          by omega, by omega, fun _ => rfl⟩
        simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hbody2]
      · have h10f : ((shift == (63 : I64)) && (b > (1 : U8))) = false :=
          Bool.eq_false_iff.mpr h10
        by_cases hb : b < (128 : U8)
        · -- Final byte: return the accumulated value.
          have hbody : varintBody (out, some cur, shift) =
              Result.ok (LoopStep.ret
                ((out ||| (u8ToU64 (b &&& (127 : U8)) <<< i64ToU64 shift)),
                  some cur1)) := by
            unfold varintBody
            simp only [hrb, result_bind_ok, derefMut_some, hbeq, h10f, Bool.false_eq_true,
              ↓reduceIte, hshl, hb, result_pure]
          refine ⟨out ||| (u8ToU64 (b &&& (127 : U8)) <<< i64ToU64 shift), cur1, ?_,
            hv1, hdata1, hmono.1, by omega, fun hne => absurd herr1eq hne⟩
          simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, hbody]
        · by_cases hk9 : k = 9
          · -- Shift would overflow: cfail and return 0.
            have h7int : ((7 : I64).toInt : Int) = 7 := rfl
            have h63int : ((63 : I64).toInt : Int) = 63 := rfl
            have hadd7 : (shift + (7 : I64)).toInt = shift.toInt + 7 := by
              have h := i64_add_toInt_of_range (a := shift) (b := (7 : I64))
                (by omega) (by omega)
              simpa using h
            have hgtI : shift + (7 : I64) > (63 : I64) := by
              rw [gt_iff_lt, Int64.lt_iff_toInt_lt, h63int, hadd7]
              omega
            have hbody : ∃ r2, varintBody (out, some cur, shift) =
                Result.ok (LoopStep.ret ((0 : U64), some r2)) ∧
                r2.pos = cur1.pos ∧ r2.data = cur1.data ∧ r2.depth = cur1.depth ∧
                (cur1.err = Error.None → r2.err = Error.Corrupt_Metadata) := by
              unfold varintBody
              simp only [hrb, result_bind_ok, derefMut_some, hbeq, h10f, Bool.false_eq_true,
                ↓reduceIte, hshl, hb, hgtI]
              rw [cfail_some_eq]
              simp only [herr1eq, ↓reduceIte, result_bind_ok, result_pure]
              exact ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl⟩
            obtain ⟨r2, hbody2, hpos2, hdata2, hdep2, herr2⟩ := hbody
            have hpos2Int : r2.pos.toInt = cur1.pos.toInt := congrArg Int64.toInt hpos2
            refine ⟨0, r2, ?_,
              validReader_congr hv1 hdata2 hpos2 hdep2, hdata2.trans hdata1,
              by omega, by omega, fun _ => rfl⟩
            simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hbody2]
          · -- Continue: shift increases by 7, recurse with one less fuel.
            have hk8 : k ≤ 8 := by omega
            have h7int : ((7 : I64).toInt : Int) = 7 := rfl
            have h63int : ((63 : I64).toInt : Int) = 63 := rfl
            have hadd7 : (shift + (7 : I64)).toInt = shift.toInt + 7 := by
              have h := i64_add_toInt_of_range (a := shift) (b := (7 : I64))
                (by omega) (by omega)
              simpa using h
            have hleI : ¬ (shift + (7 : I64) > (63 : I64)) := by
              rw [gt_iff_lt, Int64.lt_iff_toInt_lt, h63int, hadd7]
              omega
            have hbody : varintBody (out, some cur, shift) =
                Result.ok (LoopStep.cont
                  ((out ||| (u8ToU64 (b &&& (127 : U8)) <<< i64ToU64 shift)),
                    some cur1, shift + (7 : I64))) := by
              unfold varintBody
              simp only [hrb, result_bind_ok, derefMut_some, hbeq, h10f, Bool.false_eq_true,
                ↓reduceIte, hshl, hb, hleI, result_pure]
            obtain ⟨v, r', hwhile, hvalid, hdata, hmono1, hbound1, herrv⟩ :=
              ih (out ||| (u8ToU64 (b &&& (127 : U8)) <<< i64ToU64 shift)) cur1
                (shift + (7 : I64)) (k + 1) (by omega) (by omega) (by omega) hv1
            refine ⟨v, r', ?_, hvalid, hdata.trans hdata1, by omega, by omega, herrv⟩
            simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hbody, hwhile]

theorem read_varint_no_ub_and_safe :
    ∀ r, validReader r → ∀ fuel, 11 ≤ fuel →
      ∃ v r', read_varint fuel (some r) = Result.ok (v, some r') ∧
        validReader r' ∧ r'.data = r.data ∧ r.pos.toInt ≤ r'.pos.toInt ∧
        r'.pos.toInt ≤ r.pos.toInt + 10 ∧ (r'.err ≠ Error.None → v = 0) := by
  intro r hv fuel hfuel
  obtain ⟨v, r', hwhile, hvalid, hdata, hmono, hbound, herrv⟩ :=
    while_varint_safe fuel (0 : U64) r (0 : I64) 0 rfl (by omega) (by omega) hv
  refine ⟨v, r', ?_, hvalid, hdata, hmono, by omega, herrv⟩
  rw [read_varint_eq_while]
  simp only [hwhile, result_bind_ok, result_pure]

private theorem u64ToI64_toInt_of_lt {x : U64} (hx : x.toNat < 2 ^ 63) :
    (u64ToI64 x).toInt = ((x.toNat : Nat) : Int) := by
  have hbv : (u64ToI64 x).toBitVec = x.toBitVec := rfl
  have hint : (u64ToI64 x).toInt = (u64ToI64 x).toBitVec.toInt := rfl
  rw [hint, hbv, BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec]
  have hlt : 2 * x.toNat < 2 ^ 64 := by
    have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
    omega
  simp only [hlt, ↓reduceIte]

private theorem zigzag_toInt (u : U64) :
    ((u64ToI64 (u >>> (1 : U64))) ^^^ (-(u64ToI64 (u &&& (1 : U64))))).toInt =
      thriftZigzagInt u := by
  have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
  have hu : u.toNat < 2 ^ 64 := UInt64.toNat_lt u
  have hshr : (u >>> (1 : U64)).toNat = u.toNat / 2 := by
    rw [UInt64.toNat_shiftRight,
      show ((1 : U64).toNat) = 1 from rfl, Nat.shiftRight_eq_div_pow]
  have hq63 : u.toNat / 2 < 2 ^ 63 := by omega
  have hx : (u64ToI64 (u >>> (1 : U64))).toInt = ((u.toNat / 2 : Nat) : Int) := by
    rw [u64ToI64_toInt_of_lt (x := u >>> (1 : U64)) (by rw [hshr]; exact hq63), hshr]
  have hand : (u &&& (1 : U64)).toNat = u.toNat % 2 := by
    rw [UInt64.toNat_and, show ((1 : U64).toNat) = 1 from rfl, Nat.and_one_is_mod]
  unfold thriftZigzagInt
  by_cases heven : u.toNat % 2 = 0
  · have hand0 : u &&& (1 : U64) = 0 := UInt64.toNat_inj.mp (by
      rw [hand, heven]
      rfl)
    have hm0 : u64ToI64 (0 : U64) = (0 : I64) := by decide
    rw [hand0, hm0]
    simp [heven, hx]
  · have hodd : u.toNat % 2 = 1 := by
      have h2 := Nat.mod_lt u.toNat (show 0 < 2 by omega)
      omega
    have hand1 : u &&& (1 : U64) = 1 := UInt64.toNat_inj.mp (by
      rw [hand, hodd]
      rfl)
    have hm1 : u64ToI64 (1 : U64) = (1 : I64) := by decide
    rw [hand1, hm1]
    have hz : ((u64ToI64 (u >>> (1 : U64))) ^^^ (-(1 : I64))).toInt =
        -(((u.toNat / 2 : Nat) : Int)) - 1 := by
      have hbx : (u64ToI64 (u >>> (1 : U64))).toBitVec.toNat = u.toNat / 2 := by
        have heq : (u64ToI64 (u >>> (1 : U64))).toBitVec = (u >>> (1 : U64)).toBitVec := rfl
        rw [heq, UInt64.toNat_toBitVec, hshr]
      have hneg1 : ((-(1 : I64)).toBitVec) = BitVec.allOnes 64 := by
        simp [Int64.toBitVec_neg]
      have hzbv : (((u64ToI64 (u >>> (1 : U64))) ^^^ (-(1 : I64)))).toBitVec =
          ~~~((u64ToI64 (u >>> (1 : U64))).toBitVec) := by
        rw [Int64.toBitVec_xor, hneg1, BitVec.xor_allOnes]
      have hint : (((u64ToI64 (u >>> (1 : U64))) ^^^ (-(1 : I64)))).toInt =
          ((((u64ToI64 (u >>> (1 : U64))) ^^^ (-(1 : I64)))).toBitVec).toInt := rfl
      rw [hint, hzbv, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not, hbx]
      have hcond : ¬ 2 * (2 ^ 64 - 1 - u.toNat / 2) < 2 ^ 64 := by omega
      simp only [hcond, ↓reduceIte]
      omega
    rw [hz]
    simp only [heven, ↓reduceIte]
    omega

theorem read_zigzag_matches_math :
    ∀ fuel r u r', read_varint fuel (some r) = Result.ok (u, some r') →
      ∃ z, read_zigzag fuel (some r) = Result.ok (z, some r') ∧
        z.toInt = thriftZigzagInt u := by
  intro fuel r u r' h
  have hshr : u64Shr u (1 : U64) = Result.ok (u >>> (1 : U64)) :=
    u64Shr_ok (by decide)
  refine ⟨(u64ToI64 (u >>> (1 : U64))) ^^^ (-(u64ToI64 (u &&& (1 : U64)))), ?_,
    zigzag_toInt u⟩
  unfold read_zigzag
  simp only [h, result_bind_ok, hshr, result_pure]

end TinyQueryVerified.Stage5.ThriftProof
