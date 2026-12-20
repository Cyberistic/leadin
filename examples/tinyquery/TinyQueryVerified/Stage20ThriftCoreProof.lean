import LeadinTrusted.Semantics
import TinyQueryVerified.Stage20ThriftCoreCaptured
import TinyQueryVerified.Stage20ThriftCoreSpec

open LeadinTrusted
open TinyQueryVerified.Stage20ThriftCoreCaptured
open TinyQueryVerified.Stage20ThriftCoreSpec

namespace TinyQueryVerified.Stage20ThriftCoreProof

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_bind_ub {α β : Type} (m : String) (f : α → Result β) :
    ((Result.ub m : Result α) >>= f) = Result.ub m := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem derefMut_some {α : Type} (a : α) :
    derefMut (some a) = Result.ok a := rfl

private theorem i64_add_toInt_of_range {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64_sub_toInt_of_range {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt - b.toInt)
    (hhi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64_ofInt_toInt_of_range {x : Int}
    (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (Int64.ofInt x).toInt = x :=
  Int64.toInt_ofInt_of_le hlo hhi

private theorem u64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hn

private theorem i64ToU64_toNat_of_nonneg {x : I64} (hx0 : 0 ≤ x.toInt) :
    (i64ToU64 x).toNat = x.toInt.toNat := by
  have h1 : x.toUInt64.toNat = x.toBitVec.toNat := by
    rw [← UInt64.toNat_toBitVec]; rfl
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

private theorem u64ToI64_toInt_of_lt {x : U64} (hx : x.toNat < 2 ^ 63) :
    (u64ToI64 x).toInt = (x.toNat : Int) := by
  have hbv : (u64ToI64 x).toBitVec = x.toBitVec := rfl
  have hint : (u64ToI64 x).toInt = (u64ToI64 x).toBitVec.toInt := rfl
  rw [hint, hbv, BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec]
  have hlt : 2 * x.toNat < 2 ^ 64 := by
    have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
    omega
  simp only [hlt, ↓reduceIte]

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
  simp only [show ¬ (idx.toInt < 0) by omega, ↓reduceDIte, h]

private theorem sliceSub_eq {α : Type} {s : Array α} {lo hi : I64}
    (hlo : 0 ≤ lo.toInt) (hleh : lo.toInt ≤ hi.toInt)
    (hhi : hi.toInt.toNat ≤ s.size) :
    sliceSub s lo hi = Result.ok (s.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold sliceSub
  simp only [show ¬ (lo.toInt < 0) by omega, show ¬ (lo.toInt > hi.toInt) by omega,
    show ¬ (hi.toInt.toNat > s.size) by omega, ↓reduceIte]

private theorem fixedSetI64_eq {α : Type} {n : Nat} {a : Vector α n}
    {idx : I64} {val : α} (h0 : 0 ≤ idx.toInt)
    (h : idx.toInt.toNat < n) :
    fixedSetI64 a idx val = Result.ok (a.set idx.toInt.toNat val h) := by
  unfold fixedSetI64
  simp only [show ¬ (idx.toInt < 0) by omega, ↓reduceIte, h, ↓reduceDIte]

private theorem cfail_some_eq (r : CReader) (err : Error) (msg : OdinString) :
    cfail (some r) err msg =
      Result.ok (some (if r.err = Error.None then { r with err := err, msg := msg } else r)) := by
  unfold cfail
  by_cases herr : r.err = Error.None
  · have hnn : (Error.None == Error.None) = true := rfl
    simp only [derefMut_some, result_bind_ok, herr, hnn, ↓reduceIte, result_pure]
  · have hbeq : (r.err == Error.None) = false := beq_false_of_ne herr
    simp only [derefMut_some, result_bind_ok, hbeq, Bool.false_eq_true, ↓reduceIte, herr, result_pure]

/-- Theorem 1: `creader` initializes a valid clean `CReader` at cursor 0, depth 0, no error. -/
theorem creader_init_exact (data : OdinSlice U8)
    (hsize : (data.size : Int) ≤ i64MaxInt) :
    ∃ r : CReader,
      creader data = Result.ok r ∧
      validReader r ∧
      r.data = data ∧
      r.pos = (0 : I64) ∧
      r.depth = (0 : I64) ∧
      r.err = Error.None ∧
      r.msg = #[] ∧
      r.last = Vector.replicate 32 (0 : I16) := by
  refine ⟨{ data := data }, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h0 : (0 : I64).toInt = 0 := by decide
  refine ⟨hsize, by show 0 ≤ (0 : I64).toInt; rw [h0]; omega,
    by show (0 : I64).toInt ≤ (data.size : Int); rw [h0]; omega,
    by show 0 ≤ (0 : I64).toInt; rw [h0]; omega,
    by show (0 : I64).toInt ≤ 32; rw [h0]; omega⟩

/-- Theorem 2: `cfail` is sticky (first error and message win), preserves `data`/`pos`/`depth`/`last`,
    and traps with nil-pointer UB on `none`. -/
theorem cfail_sticky_and_first_error (r : CReader) (err : Error) (msg : OdinString) :
    cfail none err msg = Result.ub "nil pointer dereference" ∧
    (r.err ≠ Error.None → cfail (some r) err msg = Result.ok (some r)) ∧
    (r.err = Error.None →
      cfail (some r) err msg = Result.ok (some { r with err := err, msg := msg })) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hne
    rw [cfail_some_eq]; simp [hne]
  · intro heq
    rw [cfail_some_eq]; simp [heq]

private theorem read_byte_some_lt {r : CReader} (hv : validReader r)
    (hlt : r.pos.toInt < (r.data.size : Int)) :
    read_byte (some r) =
      Result.ok (r.data[r.pos.toInt.toNat]'(by obtain ⟨_, h0, _, _, _⟩ := hv; omega),
        some { r with pos := r.pos + (1 : I64) }) := by
  obtain ⟨hsize, hpos0, _, _, _⟩ := hv
  unfold read_byte
  have hlenInt : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
  have hnotge : ¬ (r.pos ≥ Int64.ofInt (r.data.size : Int)) := by
    intro hc
    have := Int64.le_iff_toInt_le.mp hc
    rw [hlenInt] at this
    omega
  have hsg := sliceGet_eq (s := r.data) (idx := r.pos) hpos0 (by omega)
  simp only [derefMut_some, result_bind_ok, sliceLen_eq hsize, hnotge, ↓reduceIte, hsg, result_pure]

private theorem read_byte_some_eof {r : CReader} (hv : validReader r)
    (heof : r.pos.toInt = (r.data.size : Int)) :
    read_byte (some r) =
      Result.ok ((0 : U8),
        some (if r.err = Error.None then
          { r with
            err := Error.Corrupt_Metadata,
            msg := #[117, 110, 101, 120, 112, 101, 99, 116, 101, 100, 32, 101, 110, 100, 32,
                     111, 102, 32, 116, 104, 114, 105, 102, 116, 32, 100, 97, 116, 97] }
        else r)) := by
  obtain ⟨hsize, hpos0, _, _, _⟩ := hv
  unfold read_byte
  have hlenInt : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
  have hge : r.pos ≥ Int64.ofInt (r.data.size : Int) :=
    Int64.le_iff_toInt_le.mpr (by rw [hlenInt]; omega)
  simp only [derefMut_some, result_bind_ok, sliceLen_eq hsize, hge, ↓reduceIte,
    cfail_some_eq, result_pure]

/-- Theorem 3: `read_byte` exact semantics, cursor monotonicity, valid-reader preservation,
    sticky-error monotonicity, and EOF rejection. -/
theorem read_byte_exact (r : CReader) (hv : validReader r) :
    ∃ b : U8, ∃ r' : CReader,
      read_byte (some r) = Result.ok (b, some r') ∧
      validReader r' ∧
      r'.data = r.data ∧
      r'.depth = r.depth ∧
      r'.last = r.last ∧
      r.pos.toInt ≤ r'.pos.toInt ∧
      (r.err ≠ Error.None → r'.err = r.err) ∧
      (r.pos.toInt < (r.data.size : Int) →
        (∃ hidx : r.pos.toInt.toNat < r.data.size, b = r.data[r.pos.toInt.toNat]'hidx) ∧
        r'.pos.toInt = r.pos.toInt + 1 ∧
        r'.err = r.err) ∧
      (r.pos.toInt = (r.data.size : Int) →
        b = 0 ∧ r'.pos = r.pos ∧
        (r.err = Error.None → r'.err = Error.Corrupt_Metadata)) := by
  have hv' := hv
  obtain ⟨hsize, hpos0, hposle, hdep0, hdeple⟩ := hv'
  by_cases hlt : r.pos.toInt < (r.data.size : Int)
  · have h1 : (1 : I64).toInt = 1 := by decide
    have hpos1 : (r.pos + (1 : I64)).toInt = r.pos.toInt + 1 := by
      have h := i64_add_toInt_of_range (a := r.pos) (b := (1 : I64))
        (by rw [h1]; omega) (by rw [h1]; unfold i64MaxInt at hsize; omega)
      rw [h, h1]
    refine ⟨r.data[r.pos.toInt.toNat]'(by omega), { r with pos := r.pos + (1 : I64) },
      read_byte_some_lt hv hlt,
      ⟨hsize, by show 0 ≤ (r.pos + (1 : I64)).toInt; rw [hpos1]; omega,
       by show (r.pos + (1 : I64)).toInt ≤ (r.data.size : Int); rw [hpos1]; omega, hdep0, hdeple⟩,
      rfl, rfl, rfl, by show r.pos.toInt ≤ (r.pos + (1 : I64)).toInt; rw [hpos1]; omega,
      fun _ => rfl,
      fun _ => ⟨⟨by omega, rfl⟩, hpos1, rfl⟩,
      fun heof => by omega⟩
  · have heof : r.pos.toInt = (r.data.size : Int) := by omega
    refine ⟨(0 : U8),
      if r.err = Error.None then
        { r with
          err := Error.Corrupt_Metadata,
          msg := #[117, 110, 101, 120, 112, 101, 99, 116, 101, 100, 32, 101, 110, 100, 32,
                   111, 102, 32, 116, 104, 114, 105, 102, 116, 32, 100, 97, 116, 97] }
      else r,
      read_byte_some_eof hv heof, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases he : r.err = Error.None <;> simp [he, validReader, hsize, hpos0, hposle, hdep0, hdeple]
    · by_cases he : r.err = Error.None <;> simp [he]
    · by_cases he : r.err = Error.None <;> simp [he]
    · by_cases he : r.err = Error.None <;> simp [he]
    · by_cases he : r.err = Error.None <;> simp [he]
    · intro hne; simp [hne]
    · intro hlt'; omega
    · intro _
      by_cases he : r.err = Error.None
      · simp [he]
      · simp [he]

/-- Theorem 4 (UNIVERSAL FIX): `read_bytes` exact subslice, cursor advancement, sticky error,
    and truncation/negative/overflow rejection for ALL `n : I64` (zero UB, NO `r.pos + n ≤ i64MaxInt`
    precondition!). -/
theorem read_bytes_no_ub (r : CReader) (hv : validReader r) (n : I64) :
    ∃ bs : OdinSlice U8, ∃ r' : CReader,
      read_bytes (some r) n = Result.ok (bs, some r') ∧
      validReader r' ∧
      r'.data = r.data ∧
      r'.depth = r.depth ∧
      r'.last = r.last ∧
      r.pos.toInt ≤ r'.pos.toInt ∧
      (r.err ≠ Error.None → r'.err = r.err) ∧
      ((n.toInt < 0 ∨ r.pos.toInt + n.toInt > (r.data.size : Int)) →
        bs = #[] ∧ r'.pos = r.pos ∧
        (r.err = Error.None → r'.err = Error.Corrupt_Metadata)) ∧
      ((0 ≤ n.toInt ∧ r.pos.toInt + n.toInt ≤ (r.data.size : Int)) →
        bs = r.data.extract r.pos.toInt.toNat (r.pos.toInt + n.toInt).toNat ∧
        bs.size = n.toInt.toNat ∧
        r'.pos.toInt = r.pos.toInt + n.toInt ∧
        r'.err = r.err ∧
        r'.msg = r.msg) := by
  obtain ⟨hsize, hpos0, hposle, hdep0, hdeple⟩ := hv
  unfold read_bytes
  by_cases hneg : n.toInt < 0
  · have hnlt : n < (0 : I64) := Int64.lt_iff_toInt_lt.mpr (by simpa using hneg)
    simp only [hnlt, ↓reduceIte, result_pure, result_bind_ok, cfail_some_eq]
    refine ⟨#[], _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases he : r.err = Error.None <;> simp [he, validReader, hsize, hpos0, hposle, hdep0, hdeple]
    · by_cases he : r.err = Error.None <;> simp [he]
    · by_cases he : r.err = Error.None <;> simp [he]
    · by_cases he : r.err = Error.None <;> simp [he]
    · by_cases he : r.err = Error.None <;> simp [he]
    · intro hne; simp [hne]
    · intro _; by_cases he : r.err = Error.None <;> simp [he]
    · intro hok; omega
  · have hnnotlt : ¬ (n < (0 : I64)) := by
      intro hc; have := Int64.lt_iff_toInt_lt.mp hc; simp at this; omega
    have hpos_notlt : ¬ (r.pos < (0 : I64)) := by
      intro hc; have := Int64.lt_iff_toInt_lt.mp hc; simp at this; omega
    have hlenInt : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
    have hpos_notgt : ¬ (r.pos > Int64.ofInt (r.data.size : Int)) := by
      intro hc; have := Int64.lt_iff_toInt_lt.mp hc; rw [hlenInt] at this; omega
    have hrem : (Int64.ofInt (r.data.size : Int) - r.pos).toInt = (r.data.size : Int) - r.pos.toInt := by
      have h := i64_sub_toInt_of_range (a := Int64.ofInt (r.data.size : Int)) (b := r.pos)
        (by rw [hlenInt]; omega) (by rw [hlenInt]; unfold i64MaxInt at hsize; omega)
      rw [h, hlenInt]
    have hdec_pos0 : decide (r.pos < (0 : I64)) = false := decide_eq_false hpos_notlt
    have hdec_posgt : decide (r.pos > Int64.ofInt (r.data.size : Int)) = false := decide_eq_false hpos_notgt
    simp only [hnnotlt, ↓reduceIte, derefMut_some, result_bind_ok, sliceLen_eq hsize, result_pure,
      hdec_pos0, hdec_posgt, Bool.false_eq_true]
    by_cases htrunc : r.pos.toInt + n.toInt > (r.data.size : Int)
    · have hgt : n > Int64.ofInt (r.data.size : Int) - r.pos :=
        Int64.lt_iff_toInt_lt.mpr (by rw [hrem]; omega)
      have hdec : decide (n > Int64.ofInt (r.data.size : Int) - r.pos) = true := decide_eq_true hgt
      simp only [hdec, ↓reduceIte, cfail_some_eq, result_bind_ok]
      refine ⟨#[], _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases he : r.err = Error.None <;> simp [he, validReader, hsize, hpos0, hposle, hdep0, hdeple]
      · by_cases he : r.err = Error.None <;> simp [he]
      · by_cases he : r.err = Error.None <;> simp [he]
      · by_cases he : r.err = Error.None <;> simp [he]
      · by_cases he : r.err = Error.None <;> simp [he]
      · intro hne; simp [hne]
      · intro _; by_cases he : r.err = Error.None <;> simp [he]
      · intro hok; omega
    · have hnotgt : ¬ (n > Int64.ofInt (r.data.size : Int) - r.pos) := by
        intro hc; have := Int64.lt_iff_toInt_lt.mp hc; rw [hrem] at this; omega
      have hdec : decide (n > Int64.ofInt (r.data.size : Int) - r.pos) = false := decide_eq_false hnotgt
      have hadd : (r.pos + n).toInt = r.pos.toInt + n.toInt :=
        i64_add_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
      have hsub := sliceSub_eq (s := r.data) (lo := r.pos) (hi := r.pos + n) hpos0
        (by rw [hadd]; omega) (by rw [hadd]; omega)
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hsub, result_bind_ok]
      refine ⟨r.data.extract r.pos.toInt.toNat (r.pos + n).toInt.toNat,
        { r with pos := r.pos + n }, rfl,
        ⟨hsize, by show 0 ≤ (r.pos + n).toInt; rw [hadd]; omega,
         by show (r.pos + n).toInt ≤ (r.data.size : Int); rw [hadd]; omega, hdep0, hdeple⟩,
        rfl, rfl, rfl, by show r.pos.toInt ≤ (r.pos + n).toInt; rw [hadd]; omega,
        fun _ => rfl, fun hbad => by omega, ?_⟩
      intro _
      refine ⟨by rw [hadd], ?_, hadd, rfl, rfl⟩
      rw [Array.size_extract, hadd]
      omega

/-- Theorem 5 (FIX-CORRECTNESS for former Stage 20 signed overflow UB bug in `thrift.odin:37-38`):
    Whenever `validReader r`, `r.pos > 0`, `n ≥ 0`, and `r.pos + n > i64MaxInt` (previously crashing with
    `Result.ub "slice low > high"`), `read_bytes` now cleanly rejects with `Result.ok (#[], some r')`
    and `r'.err = Error.Corrupt_Metadata` (when `r.err = .None`). -/
theorem read_bytes_signed_overflow_rejected_fix (r : CReader) (hv : validReader r) (n : I64)
    (_hpos : 0 < r.pos.toInt) (_hn : 0 ≤ n.toInt)
    (hovf : i64MaxInt < r.pos.toInt + n.toInt) :
    ∃ r' : CReader,
      read_bytes (some r) n = Result.ok (#[], some r') ∧
      validReader r' ∧
      r'.pos = r.pos ∧
      (r.err = Error.None → r'.err = Error.Corrupt_Metadata) := by
  obtain ⟨bs, r', hres, hv', _, _, _, _, _, hbad, _⟩ := read_bytes_no_ub r hv n
  have htrunc : n.toInt < 0 ∨ r.pos.toInt + n.toInt > (r.data.size : Int) := by
    have hsize := hv.1
    omega
  obtain ⟨hbs, hpos', herr'⟩ := hbad htrunc
  rw [hbs] at hres
  exact ⟨r', hres, hv', hpos', herr'⟩

-- ---- Varint loop decomposition & exact round-trip ----------------------

private def varintCond : (U64 × Option CReader × I64) → Result Bool :=
  fun _ => pure true

private def varintBody :
    (U64 × Option CReader × I64) →
      Result (LoopStep (U64 × Option CReader × I64) (U64 × Option CReader)) :=
  fun (__bst_19 : (U64 × (Option CReader) × I64)) => do
    let (__bst_19_out, __bst_19_r, __bst_19_shift) := __bst_19
    let mut out : U64 := __bst_19_out
    let mut r : (Option CReader) := __bst_19_r
    let mut shift : I64 := __bst_19_shift
    let __mcall_20 := (← read_byte (r))
    r := __mcall_20.2
    let __init_21 : U8 := __mcall_20.1
    let mut b : U8 := __init_21
    if (((← derefMut (r))).err != Error.None) then do
      return LoopStep.ret (((0 : U64), r))
    if ((shift == (63 : I64)) && (b > (1 : U8))) then do
      let __mupd_22 := (← cfail (r) (Error.Corrupt_Metadata) ((#[(116 : U8), (104 : U8), (114 : U8), (105 : U8), (102 : U8), (116 : U8), (32 : U8), (118 : U8), (97 : U8), (114 : U8), (105 : U8), (110 : U8), (116 : U8), (32 : U8), (111 : U8), (118 : U8), (101 : U8), (114 : U8), (102 : U8), (108 : U8), (111 : U8), (119 : U8)] : OdinString)))
      r := __mupd_22
      return LoopStep.ret (((0 : U64), r))
    let __asgn_23 : U64 := (← u64Shl ((u8ToU64 ((b &&& (127 : U8))))) ((i64ToU64 (shift))))
    let __upd_24 : U64 := (out ||| __asgn_23)
    out := __upd_24
    if (b < (128 : U8)) then do
      return LoopStep.ret ((out, r))
    if ((shift + (7 : I64)) > (63 : I64)) then do
      let __mupd_25 := (← cfail (r) (Error.Corrupt_Metadata) ((#[(116 : U8), (104 : U8), (114 : U8), (105 : U8), (102 : U8), (116 : U8), (32 : U8), (118 : U8), (97 : U8), (114 : U8), (105 : U8), (110 : U8), (116 : U8), (32 : U8), (111 : U8), (118 : U8), (101 : U8), (114 : U8), (102 : U8), (108 : U8), (111 : U8), (119 : U8)] : OdinString)))
      r := __mupd_25
      return LoopStep.ret (((0 : U64), r))
    let __asgn_26 : I64 := (7 : I64)
    let __upd_27 : I64 := (shift + __asgn_26)
    shift := __upd_27
    return LoopStep.cont (out, r, shift)

private theorem read_varint_eq_while (fuel : Nat) (r : Option CReader) :
    read_varint fuel r =
      (do
        match ← whileLoop fuel varintCond varintBody ((0 : U64), r, (0 : I64)) with
        | .ret res => return res
        | .done _ => Result.ub "unreachable end of procedure") := rfl

private theorem u64_bit_decomp (u : U64) (s : Nat) (hs : s + 7 < 64) :
    ((u &&& (127 : U64)) <<< UInt64.ofNat s) |||
      ((u >>> (7 : U64)) <<< UInt64.ofNat (s + 7)) =
      u <<< UInt64.ofNat s := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hs1 : (UInt64.ofNat s).toNat % 64 = s := by
    rw [u64_ofNat_toNat (by omega)]; omega
  have hs2 : (UInt64.ofNat (s + 7)).toNat % 64 = s + 7 := by
    rw [u64_ofNat_toNat (by omega)]; omega
  have h7 : (7 : U64).toNat % 64 = 7 := by decide
  have h127 : (127 : U64).toNat = 2 ^ 7 - 1 := by decide
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft,
      UInt64.toNat_and, UInt64.toNat_shiftRight, hs1, hs2, h7, h127]
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hi64 : i < 64
  · simp only [hi64, decide_true, Bool.true_and]
    by_cases his : i < s
    · have h1 : ¬ (s ≤ i) := by omega
      have h2 : ¬ (s + 7 ≤ i) := by omega
      simp [h1, h2]
    · have hge1 : s ≤ i := by omega
      by_cases hilt7 : i - s < 7
      · have hnot2 : ¬ (s + 7 ≤ i) := by omega
        have htb127 : (2 ^ 7 - 1).testBit (i - s) = true := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hilt7
        simp [hge1, hnot2, htb127]
      · have hge2 : s + 7 ≤ i := by omega
        have htb127 : (2 ^ 7 - 1).testBit (i - s) = false := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hilt7
        have hidx : 7 + (i - (s + 7)) = i - s := by omega
        simp [hge1, hge2, htb127, hidx]
  · simp [hi64]

private theorem u64_lo_byte_and_127 (u : U64) :
    u8ToU64 ((u &&& (127 : U64)).toUInt8 &&& (127 : U8)) = (u &&& (127 : U64)) := by
  apply UInt64.toNat_inj.mp
  have hu : (u &&& (127 : U64)).toNat < 128 := by
    rw [UInt64.toNat_and]
    have h127 : (127 : U64).toNat = 127 := rfl
    rw [h127]
    have hle : u.toNat &&& 127 ≤ 127 := Nat.and_le_right
    omega
  have hto8 : (u &&& (127 : U64)).toUInt8.toNat = (u &&& (127 : U64)).toNat := by
    rw [UInt64.toNat_toUInt8]
    exact Nat.mod_eq_of_lt (by omega)
  have hand8 : ((u &&& (127 : U64)).toUInt8 &&& (127 : U8)).toNat = (u &&& (127 : U64)).toNat := by
    rw [UInt8.toNat_and, hto8]
    have h127 : (127 : U8).toNat = 127 := rfl
    rw [h127]
    have hpow : (127 : Nat) = 2 ^ 7 - 1 := by decide
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  show ((u &&& (127 : U64)).toUInt8 &&& (127 : U8)).toUInt64.toNat = (u &&& (127 : U64)).toNat
  rw [UInt8.toNat_toUInt64, hand8]

private theorem u64_hi_byte_and_127 (u : U64) :
    u8ToU64 ((((u &&& (127 : U64)).toUInt8 ||| (128 : U8)) &&& (127 : U8))) = (u &&& (127 : U64)) := by
  have h1 : (((u &&& (127 : U64)).toUInt8 ||| (128 : U8)) &&& (127 : U8)) =
      ((u &&& (127 : U64)).toUInt8 &&& (127 : U8)) := by
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    rw [UInt8.toNat_and, UInt8.toNat_or, UInt8.toNat_and]
    simp only [Nat.testBit_and, Nat.testBit_or]
    have h127 : (127 : U8).toNat = 2 ^ 7 - 1 := by decide
    have h128 : (128 : U8).toNat = 2 ^ 7 := by decide
    rw [h127, h128, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
    by_cases hi : i < 7
    · simp only [hi, decide_true, Bool.and_true]
      have hne : decide (7 = i) = false := decide_eq_false (by omega)
      simp [hne]
    · simp [hi]
  rw [h1, u64_lo_byte_and_127]

private theorem encodeVarintAux_len_bounds : ∀ (k : Nat) (u : U64),
    (k ≥ 1 → 1 ≤ (encodeVarintAux k u).length) ∧ (encodeVarintAux k u).length ≤ k := by
  intro k
  induction k with
  | zero => intro u; exact ⟨fun h => by omega, Nat.le_refl 0⟩
  | succ k ih =>
    intro u
    unfold encodeVarintAux
    by_cases hr : (u >>> (7 : U64)) == (0 : U64)
    · simp [hr]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have h2 := (ih (u >>> (7 : U64))).2
      omega

private theorem while_varint_encode_aux :
    ∀ (k : Nat) (fuel : Nat) (u acc : U64) (r : CReader) (shift : I64),
      1 ≤ k → k ≤ 10 → k < fuel →
      shift.toInt = ((10 - k) * 7 : Nat) →
      u.toNat < 2 ^ (64 - (10 - k) * 7) →
      validReader r →
      r.err = Error.None →
      (hfit : r.pos.toInt.toNat + (encodeVarintAux k u).length ≤ r.data.size) →
      (∀ i (hi : i < (encodeVarintAux k u).length),
        r.data[r.pos.toInt.toNat + i]'(by omega) = (encodeVarintAux k u)[i]'hi) →
      whileLoop fuel varintCond varintBody (acc, some r, shift) =
        Result.ok (LoopOut.ret
          (acc ||| (u <<< UInt64.ofNat ((10 - k) * 7)),
           some { r with pos := Int64.ofInt (r.pos.toInt + ((encodeVarintAux k u).length : Int)) })) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hk; omega
  | succ k ih =>
    intro fuel u acc r shift _ hkle hfuel hshift hu hv herr hfit hbytes
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hv' := hv
      obtain ⟨hsize, hpos0, hposle, hdep0, hdeple⟩ := hv'
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      have hlen1 : 1 ≤ (encodeVarintAux (k + 1) u).length :=
        (encodeVarintAux_len_bounds (k + 1) u).1 (by omega)
      have hpos_lt : r.pos.toInt < (r.data.size : Int) := by omega
      have hbyte0 : r.data[r.pos.toInt.toNat]'(by omega) =
          (encodeVarintAux (k + 1) u)[0]'(by omega) := by
        simpa using hbytes 0 (by omega)
      have hrb := read_byte_some_lt hv hpos_lt
      rw [hbyte0] at hrb
      have h1 : (1 : I64).toInt = 1 := by decide
      have hpos1_toInt : (r.pos + (1 : I64)).toInt = r.pos.toInt + 1 := by
        have h := i64_add_toInt_of_range (a := r.pos) (b := (1 : I64))
          (by rw [h1]; omega) (by rw [h1]; unfold i64MaxInt at hsize; omega)
        rw [h, h1]
      have hs_eq : i64ToU64 shift = UInt64.ofNat ((10 - (k + 1)) * 7) := by
        apply UInt64.toNat_inj.mp
        rw [i64ToU64_toNat_of_nonneg (by omega), u64_ofNat_toNat (by omega)]
        omega
      have hs_lt64 : (i64ToU64 shift).toNat < 64 := by
        rw [hs_eq, u64_ofNat_toNat (by omega)]
        omega
      have hs_lt64' : (UInt64.ofNat ((10 - (k + 1)) * 7)).toNat < 64 := by
        rw [← hs_eq]; exact hs_lt64
      have herr_bne : (Error.None != Error.None) = false := rfl
      by_cases hrest : (u >>> (7 : U64)) == (0 : U64)
      · -- Final byte
        have henc : encodeVarintAux (k + 1) u = [(u &&& (127 : U64)).toUInt8] := by
          unfold encodeVarintAux; simp [hrest]
        have hrest0 : u >>> (7 : U64) = 0 := beq_iff_eq.mp hrest
        have hu_lt128 : u.toNat < 128 := by
          have hdiv : u.toNat / 128 = 0 := by
            have := congrArg UInt64.toNat hrest0
            rw [UInt64.toNat_shiftRight, show (7 : U64).toNat = 7 from rfl,
                Nat.shiftRight_eq_div_pow] at this
            simpa using this
          rcases Nat.div_eq_zero_iff.mp hdiv with h0 | hlt
          · omega
          · exact hlt
        have hu_and : u &&& (127 : U64) = u := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_and, show (127 : U64).toNat = 2 ^ 7 - 1 from by decide,
              Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_eq_of_lt hu_lt128
        have hlo_lt128 : (u &&& (127 : U64)).toUInt8 < (128 : U8) := by
          rw [UInt8.lt_iff_toNat_lt, UInt64.toNat_toUInt8, hu_and]
          rw [Nat.mod_eq_of_lt (by omega)]
          exact hu_lt128
        have hpos_eq : r.pos + (1 : I64) =
            Int64.ofInt (r.pos.toInt + ((encodeVarintAux (k + 1) u).length : Int)) := by
          apply Int64.toInt_inj.mp
          rw [hpos1_toInt, henc]
          simp only [List.length_singleton]
          rw [i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)]
          omega
        have hb_eq : (encodeVarintAux (k + 1) u)[0]'(by omega) = (u &&& (127 : U64)).toUInt8 := by
          simp [henc]
        rw [hb_eq] at hrb
        have hno10ovf : ((shift == (63 : I64)) && decide ((u &&& (127 : U64)).toUInt8 > (1 : U8))) = false := by
          cases k with
          | zero =>
            have hu_le1 : u.toNat ≤ 1 := by simp at hu; omega
            have hnotgt1 : ¬ ((u &&& (127 : U64)).toUInt8 > (1 : U8)) := by
              intro hc
              rw [gt_iff_lt, UInt8.lt_iff_toNat_lt, UInt64.toNat_toUInt8, hu_and,
                  Nat.mod_eq_of_lt (by omega)] at hc
              have h1u : (1 : U8).toNat = 1 := rfl
              omega
            have hdec : decide ((u &&& (127 : U64)).toUInt8 > (1 : U8)) = false := decide_eq_false hnotgt1
            rw [hdec, Bool.and_false]
          | succ k' =>
            have hne63 : (shift == (63 : I64)) = false := by
              apply beq_eq_false_iff_ne.mpr
              intro h
              have h63i : (63 : I64).toInt = 63 := by decide
              have := congrArg Int64.toInt h
              rw [h63i, hshift] at this
              omega
            simp [hne63]
        have hbody : varintBody (acc, some r, shift) =
            Result.ok (LoopStep.ret
              (acc ||| (u <<< UInt64.ofNat ((10 - (k + 1)) * 7)),
               some { r with pos := Int64.ofInt (r.pos.toInt + ((encodeVarintAux (k + 1) u).length : Int)) })) := by
          unfold varintBody
          simp only [hrb, result_bind_ok, derefMut_some, herr, herr_bne, Bool.false_eq_true,
            ↓reduceIte, hno10ovf, hs_eq, u64_lo_byte_and_127]
          rw [hu_and, u64Shl_ok hs_lt64', result_bind_ok]
          simp only [show (u.toUInt8 < (128 : U8)) by simpa [hu_and] using hlo_lt128,
            ↓reduceIte, hpos_eq, result_pure]
        simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hbody]
      · -- Continuation byte (`u >>> 7 ≠ 0`): must have `k ≥ 1`, so `shift + 7 ≤ 63`
        have hrest_ne : u >>> (7 : U64) ≠ 0 := fun hc => hrest (beq_iff_eq.mpr hc)
        have hu_ge128 : u.toNat ≥ 128 := by
          cases Nat.lt_or_ge u.toNat 128 with
          | inr hge => exact hge
          | inl hlt =>
            exfalso
            have hdiv : u.toNat / 128 = 0 := Nat.div_eq_of_lt hlt
            have h0 : u >>> (7 : U64) = 0 := UInt64.toNat_inj.mp (by
              rw [UInt64.toNat_shiftRight, show (7 : U64).toNat = 7 from rfl,
                  Nat.shiftRight_eq_div_pow]
              exact hdiv)
            exact hrest_ne h0
        have hk_ge1 : 1 ≤ k := by
          cases k with
          | zero => simp at hu; omega
          | succ _ => omega
        have henc : encodeVarintAux (k + 1) u =
            ((u &&& (127 : U64)).toUInt8 ||| (128 : U8)) :: encodeVarintAux k (u >>> (7 : U64)) := by
          show (if (u >>> (7 : U64)) == (0 : U64) then [(u &&& (127 : U64)).toUInt8]
                else ((u &&& (127 : U64)).toUInt8 ||| (128 : U8)) :: encodeVarintAux k (u >>> (7 : U64))) = _
          simp [hrest]
        have hb_ge128 : ¬ (((u &&& (127 : U64)).toUInt8 ||| (128 : U8)) < (128 : U8)) := by
          intro hlt
          rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_or] at hlt
          have h128 : (128 : U8).toNat = 128 := rfl
          rw [h128] at hlt
          have hge : 128 ≤ (u &&& (127 : U64)).toUInt8.toNat ||| 128 := Nat.right_le_or
          omega
        have h7i : (7 : I64).toInt = 7 := by decide
        have h63i : (63 : I64).toInt = 63 := by decide
        have hshift7 : (shift + (7 : I64)).toInt = shift.toInt + 7 := by
          have h := i64_add_toInt_of_range (a := shift) (b := (7 : I64))
            (by rw [h7i]; omega) (by rw [h7i]; omega)
          rw [h, h7i]
        have hnot_ovf : ¬ ((shift + (7 : I64)) > (63 : I64)) := by
          intro hc
          have := Int64.lt_iff_toInt_lt.mp hc
          rw [h63i, hshift7] at this
          omega
        let r1 : CReader := { r with pos := r.pos + (1 : I64) }
        have hv1 : validReader r1 :=
          ⟨hsize, by show 0 ≤ (r.pos + (1 : I64)).toInt; rw [hpos1_toInt]; omega,
           by show (r.pos + (1 : I64)).toInt ≤ (r.data.size : Int); rw [hpos1_toInt]; omega,
           hdep0, hdeple⟩
        have hb_eq : (encodeVarintAux (k + 1) u)[0]'(by omega) =
            ((u &&& (127 : U64)).toUInt8 ||| (128 : U8)) := by
          simp [henc]
        rw [hb_eq] at hrb
        have hne63 : (shift == (63 : I64)) = false := by
          apply beq_eq_false_iff_ne.mpr
          intro h
          have := congrArg Int64.toInt h
          rw [h63i, hshift] at this
          omega
        have hbody : varintBody (acc, some r, shift) =
            Result.ok (LoopStep.cont
              (acc ||| ((u &&& (127 : U64)) <<< UInt64.ofNat ((10 - (k + 1)) * 7)),
               some r1, shift + (7 : I64))) := by
          unfold varintBody
          simp only [hrb, result_bind_ok, derefMut_some, herr, herr_bne, Bool.false_eq_true,
            ↓reduceIte, hne63, Bool.false_and, hs_eq, u64_hi_byte_and_127]
          rw [u64Shl_ok hs_lt64', result_bind_ok]
          simp only [hb_ge128, hnot_ovf, ↓reduceIte, result_pure, r1, herr]
        have hrest_lt : (u >>> (7 : U64)).toNat < 2 ^ (64 - (10 - k) * 7) := by
          rw [UInt64.toNat_shiftRight, show (7 : U64).toNat = 7 from rfl, Nat.shiftRight_eq_div_pow]
          have hexp : 64 - (10 - (k + 1)) * 7 = (64 - (10 - k) * 7) + 7 := by omega
          rw [hexp, Nat.pow_add] at hu
          exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hu
        have hfit1 : r1.pos.toInt.toNat + (encodeVarintAux k (u >>> (7 : U64))).length ≤ r1.data.size := by
          have hlen_succ : (encodeVarintAux (k + 1) u).length =
              (encodeVarintAux k (u >>> (7 : U64))).length + 1 := by
            rw [henc, List.length_cons]
          show (r.pos + (1 : I64)).toInt.toNat + (encodeVarintAux k (u >>> (7 : U64))).length ≤ r.data.size
          rw [hpos1_toInt]
          omega
        have hbytes1 : ∀ i (hi : i < (encodeVarintAux k (u >>> (7 : U64))).length),
            r1.data[r1.pos.toInt.toNat + i]'(by omega) = (encodeVarintAux k (u >>> (7 : U64)))[i]'hi := by
          intro i hi
          have hidx_eq : r1.pos.toInt.toNat + i = r.pos.toInt.toNat + (i + 1) := by
            show (r.pos + (1 : I64)).toInt.toNat + i = r.pos.toInt.toNat + (i + 1)
            rw [hpos1_toInt]
            omega
          have hlen_succ : (encodeVarintAux (k + 1) u).length =
              (encodeVarintAux k (u >>> (7 : U64))).length + 1 := by
            rw [henc, List.length_cons]
          have hb_next := hbytes (i + 1) (by omega)
          have hcons_el : (encodeVarintAux (k + 1) u)[i + 1]'(by omega) =
              (encodeVarintAux k (u >>> (7 : U64)))[i]'hi := by
            simp [henc]
          calc
            r1.data[r1.pos.toInt.toNat + i]'(by omega)
                = r.data[r.pos.toInt.toNat + (i + 1)]'(by omega) := by simp only [r1, hidx_eq]
            _ = (encodeVarintAux (k + 1) u)[i + 1]'(by omega) := hb_next
            _ = (encodeVarintAux k (u >>> (7 : U64)))[i]'hi := hcons_el
        have hrec := ih fuel' (u >>> (7 : U64))
          (acc ||| ((u &&& (127 : U64)) <<< UInt64.ofNat ((10 - (k + 1)) * 7)))
          r1 (shift + (7 : I64)) hk_ge1 (by omega) (by omega)
          (by rw [hshift7, hshift]; omega) hrest_lt hv1 herr hfit1 hbytes1
        simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hbody, hrec]
        have hval_eq :
            (acc ||| ((u &&& (127 : U64)) <<< UInt64.ofNat ((10 - (k + 1)) * 7))) |||
              ((u >>> (7 : U64)) <<< UInt64.ofNat ((10 - k) * 7)) =
            acc ||| (u <<< UInt64.ofNat ((10 - (k + 1)) * 7)) := by
          have hs_eq2 : (10 - k) * 7 = (10 - (k + 1)) * 7 + 7 := by omega
          rw [hs_eq2, UInt64.or_assoc, u64_bit_decomp u ((10 - (k + 1)) * 7) (by omega)]
        have hpos_final :
            r1.pos.toInt + ((encodeVarintAux k (u >>> (7 : U64))).length : Int) =
            r.pos.toInt + ((encodeVarintAux (k + 1) u).length : Int) := by
          have hlen_succ : (encodeVarintAux (k + 1) u).length =
              (encodeVarintAux k (u >>> (7 : U64))).length + 1 := by
            rw [henc, List.length_cons]
          show (r.pos + (1 : I64)).toInt + _ = _
          rw [hpos1_toInt, hlen_succ]
          omega
        simp only [hval_eq, hpos_final, r1]

/-- Theorem 6: Full LEB128 varint round-trip for ALL `u : U64` with arbitrary prefix & suffix bytes! -/
theorem read_varint_encode_roundtrip (u : U64) (prefixBytes rest : Array U8)
    (r : CReader) (fuel : Nat)
    (hfuel : 11 ≤ fuel)
    (hdata : r.data = prefixBytes ++ encodeVarint u ++ rest)
    (hsize : (r.data.size : Int) ≤ i64MaxInt)
    (hpos : r.pos.toInt = (prefixBytes.size : Int))
    (hdep0 : 0 ≤ r.depth.toInt) (hdeple : r.depth.toInt ≤ 32)
    (herr : r.err = Error.None) :
    read_varint fuel (some r) =
      Result.ok (u, some { r with pos := Int64.ofInt ((prefixBytes.size + (encodeVarint u).size : Nat) : Int) }) := by
  have hv : validReader r := by
    refine ⟨hsize, by omega, ?_, hdep0, hdeple⟩
    rw [hdata, Array.size_append, Array.size_append]
    omega
  have hsz : (encodeVarint u).size = (encodeVarintAux 10 u).length := by
    unfold encodeVarint; simp
  have hfit : r.pos.toInt.toNat + (encodeVarintAux 10 u).length ≤ r.data.size := by
    rw [hdata, Array.size_append, Array.size_append, hpos, ← hsz]
    omega
  have hbytes : ∀ i (hi : i < (encodeVarintAux 10 u).length),
      r.data[r.pos.toInt.toNat + i]'(by omega) = (encodeVarintAux 10 u)[i]'hi := by
    intro i hi
    have hidx : r.pos.toInt.toNat + i = prefixBytes.size + i := by omega
    have h1 : r.data[r.pos.toInt.toNat + i]'(by omega) =
        (prefixBytes ++ encodeVarint u ++ rest)[prefixBytes.size + i]'(by
          rw [Array.size_append, Array.size_append]; omega) := by
      have hget : ∀ (a b : Array U8) (p q : Nat) (hp : p < a.size) (hq : q < b.size),
          a = b → p = q → a[p]'hp = b[q]'hq := by
        intro a b p q hp hq hab hpq; subst hab; subst hpq; rfl
      exact hget _ _ _ _ _ _ hdata hidx
    rw [h1, Array.getElem_append_left (by rw [Array.size_append]; omega),
        Array.getElem_append_right (by omega)]
    have hsub : prefixBytes.size + i - prefixBytes.size = i := by omega
    simp [encodeVarint, hsub]
  have hwhile := while_varint_encode_aux 10 fuel u (0 : U64) r (0 : I64)
    (by omega) (by omega) (by omega) (by decide) (by simpa using UInt64.toNat_lt u)
    hv herr hfit hbytes
  simp only [read_varint_eq_while, hwhile, result_bind_ok, result_pure]
  have h0u : ((0 : U64) ||| (u <<< UInt64.ofNat 0)) = u := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_or, show (0 : U64).toNat = 0 from rfl, Nat.zero_or,
        UInt64.toNat_shiftLeft, u64_ofNat_toNat (by decide)]
    simp
  have hpos_eq : r.pos.toInt + ((encodeVarintAux 10 u).length : Int) =
      ((prefixBytes.size + (encodeVarint u).size : Nat) : Int) := by
    rw [hpos, hsz]; omega
  simp only [Nat.sub_self, Nat.zero_mul, h0u, hpos_eq]

private theorem while_varint_all_msb_reject :
    ∀ (k : Nat) (fuel : Nat) (out : U64) (r : CReader) (shift : I64),
      k ≤ 9 → 10 - k < fuel →
      shift.toInt = (k * 7 : Nat) →
      validReader r →
      r.err = Error.None →
      (∀ i (hi : i < r.data.size), r.pos.toInt.toNat ≤ i → ¬ (r.data[i]'hi < (128 : U8))) →
      ∃ r' : CReader,
        whileLoop fuel varintCond varintBody (out, some r, shift) =
          Result.ok (LoopOut.ret ((0 : U64), some r')) ∧
        validReader r' ∧
        r'.data = r.data ∧
        r.pos.toInt ≤ r'.pos.toInt ∧
        r'.err = Error.Corrupt_Metadata := by
  intro k fuel
  induction fuel generalizing k with
  | zero => intro _ _ _ _ hfuel; omega
  | succ fuel' ih =>
    intro out r shift hk hfuel hshift hv herr hmsb
    have hv' := hv
    obtain ⟨hsize, hpos0, hposle, hdep0, hdeple⟩ := hv'
    by_cases heof : r.pos.toInt = (r.data.size : Int)
    · have hrb := read_byte_some_eof hv heof
      let r1 : CReader :=
        { r with
          err := Error.Corrupt_Metadata,
          msg := #[117, 110, 101, 120, 112, 101, 99, 116, 101, 100, 32, 101, 110, 100, 32,
                   111, 102, 32, 116, 104, 114, 105, 102, 116, 32, 100, 97, 116, 97] }
      have hrb1 : read_byte (some r) = Result.ok ((0 : U8), some r1) := by
        simpa [herr, r1] using hrb
      have hbody : varintBody (out, some r, shift) =
          Result.ok (LoopStep.ret ((0 : U64), some r1)) := by
        unfold varintBody
        simp only [hrb1, result_bind_ok, derefMut_some]
        have hne : (Error.Corrupt_Metadata != Error.None) = true := rfl
        simp only [r1, hne, ↓reduceIte, result_pure]
      refine ⟨r1, ?_, ⟨hsize, hpos0, hposle, hdep0, hdeple⟩, rfl, Int.le_refl _, rfl⟩
      simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hbody]
    · have hlt : r.pos.toInt < (r.data.size : Int) := by omega
      have hrb := read_byte_some_lt hv hlt
      have hb_ge128 : ¬ (r.data[r.pos.toInt.toNat]'(by omega) < (128 : U8)) :=
        hmsb r.pos.toInt.toNat (by omega) (Nat.le_refl _)
      have h1 : (1 : I64).toInt = 1 := by decide
      have hpos1 : (r.pos + (1 : I64)).toInt = r.pos.toInt + 1 := by
        have h := i64_add_toInt_of_range (a := r.pos) (b := (1 : I64))
          (by rw [h1]; omega) (by rw [h1]; unfold i64MaxInt at hsize; omega)
        rw [h, h1]
      let r1 : CReader := { r with pos := r.pos + (1 : I64) }
      have hv1 : validReader r1 :=
        ⟨hsize, by show 0 ≤ (r.pos + (1 : I64)).toInt; rw [hpos1]; omega,
         by show (r.pos + (1 : I64)).toInt ≤ (r.data.size : Int); rw [hpos1]; omega,
         hdep0, hdeple⟩
      have hs_lt64 : (i64ToU64 shift).toNat < 64 := by
        rw [i64ToU64_toNat_of_nonneg (by omega)]
        omega
      have herr_bne : (Error.None != Error.None) = false := rfl
      have h7i : (7 : I64).toInt = 7 := by decide
      have h63i : (63 : I64).toInt = 63 := by decide
      have hshift7 : (shift + (7 : I64)).toInt = shift.toInt + 7 := by
        have h := i64_add_toInt_of_range (a := shift) (b := (7 : I64))
          (by rw [h7i]; omega) (by rw [h7i]; omega)
        rw [h, h7i]
      by_cases hk9 : k = 9
      · have heq63 : (shift == (63 : I64)) = true := by
          apply beq_iff_eq.mpr
          apply Int64.toInt_inj.mp
          rw [h63i, hshift, hk9]; decide
        have hb_gt1 : r.data[r.pos.toInt.toNat]'(by omega) > (1 : U8) := by
          rw [gt_iff_lt, UInt8.lt_iff_toNat_lt]
          have h128 : ¬ (r.data[r.pos.toInt.toNat]'(by omega)).toNat < 128 := by
            intro hlt; exact hb_ge128 (UInt8.lt_iff_toNat_lt.mpr hlt)
          have h1u : (1 : U8).toNat = 1 := rfl
          omega
        let r2 : CReader :=
          { r1 with
            err := Error.Corrupt_Metadata,
            msg := #[116, 104, 114, 105, 102, 116, 32, 118, 97, 114, 105, 110, 116, 32,
                     111, 118, 101, 114, 102, 108, 111, 119] }
        have hbody : varintBody (out, some r, shift) =
            Result.ok (LoopStep.ret ((0 : U64), some r2)) := by
          unfold varintBody
          simp only [hrb, result_bind_ok, derefMut_some, herr, herr_bne, Bool.false_eq_true,
            ↓reduceIte, heq63, decide_eq_true hb_gt1, Bool.and_self, cfail_some_eq, result_pure]
          simp [r2, r1]
        refine ⟨r2, ?_, ⟨hsize, by show 0 ≤ (r.pos + (1 : I64)).toInt; rw [hpos1]; omega,
          by show (r.pos + (1 : I64)).toInt ≤ (r.data.size : Int); rw [hpos1]; omega,
          hdep0, hdeple⟩, rfl, by show r.pos.toInt ≤ (r.pos + (1 : I64)).toInt; rw [hpos1]; omega, rfl⟩
        simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hbody]
      · have hne63 : (shift == (63 : I64)) = false := by
          apply beq_eq_false_iff_ne.mpr
          intro h; have := congrArg Int64.toInt h; rw [h63i, hshift] at this; omega
        have hnotgt63 : ¬ (shift + (7 : I64) > (63 : I64)) := by
          intro hc
          have := Int64.lt_iff_toInt_lt.mp hc
          rw [h63i, hshift7] at this
          omega
        let out1 : U64 := out ||| (u8ToU64 ((r.data[r.pos.toInt.toNat]'(by omega)) &&& (127 : U8)) <<< i64ToU64 shift)
        have hbody : varintBody (out, some r, shift) =
            Result.ok (LoopStep.cont (out1, some r1, shift + (7 : I64))) := by
          unfold varintBody
          simp only [hrb, result_bind_ok, derefMut_some, herr, herr_bne, Bool.false_eq_true,
            ↓reduceIte, hne63, Bool.false_and, u64Shl_ok hs_lt64, hb_ge128, hnotgt63, result_pure]
          simp [out1, r1, herr]
        have hmsb1 : ∀ i (hi : i < r1.data.size), r1.pos.toInt.toNat ≤ i → ¬ (r1.data[i]'hi < (128 : U8)) := by
          intro i hi hge
          have hge0 : r.pos.toInt.toNat ≤ i := by
            have : r1.pos.toInt = r.pos.toInt + 1 := hpos1
            omega
          exact hmsb i hi hge0
        obtain ⟨r', hrec, hv', hdata', hmono', herr'⟩ :=
          ih (k + 1) out1 r1 (shift + (7 : I64)) (by omega) (by omega)
            (by rw [hshift7, hshift]; omega) hv1 herr hmsb1
        refine ⟨r', ?_, hv', hdata', by
          have : r1.pos.toInt = r.pos.toInt + 1 := hpos1
          omega, herr'⟩
        simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hbody, hrec]

/-- Theorem 7: Any truncated varint (including empty remaining buffer) or 10-byte all-continuation
    overflowing varint is cleanly rejected with `(0, Corrupt_Metadata)`. -/
theorem read_varint_truncation_and_overflow_rejected (r : CReader) (fuel : Nat)
    (hv : validReader r) (hfuel : 11 ≤ fuel) (herr : r.err = Error.None)
    (hmsb : ∀ i (hi : i < r.data.size), r.pos.toInt.toNat ≤ i → ¬ (r.data[i]'hi < (128 : U8))) :
    ∃ r' : CReader,
      read_varint fuel (some r) = Result.ok ((0 : U64), some r') ∧
      validReader r' ∧
      r'.data = r.data ∧
      r.pos.toInt ≤ r'.pos.toInt ∧
      r'.err = Error.Corrupt_Metadata := by
  obtain ⟨r', hwhile, hv', hdata', hmono', herr'⟩ :=
    while_varint_all_msb_reject 0 fuel (0 : U64) r (0 : I64)
      (by omega) (by omega) (by decide) hv herr hmsb
  refine ⟨r', ?_, hv', hdata', hmono', herr'⟩
  simp only [read_varint_eq_while, hwhile, result_bind_ok, result_pure]

private theorem while_varint_10th_byte_overflow_aux :
    ∀ (k : Nat) (fuel : Nat) (out : U64) (r : CReader) (shift : I64),
      (hk : k ≤ 9) → 10 - k < fuel →
      shift.toInt = (k * 7 : Nat) →
      validReader r →
      r.err = Error.None →
      (hfit : r.pos.toInt.toNat + (10 - k) ≤ r.data.size) →
      (∀ i (hi : i < 9 - k), ¬ (r.data[r.pos.toInt.toNat + i]'(by omega) < (128 : U8))) →
      r.data[r.pos.toInt.toNat + (9 - k)]'(by omega) > (1 : U8) →
      ∃ r' : CReader,
        whileLoop fuel varintCond varintBody (out, some r, shift) =
          Result.ok (LoopOut.ret ((0 : U64), some r')) ∧
        validReader r' ∧
        r'.data = r.data ∧
        r'.pos.toInt = r.pos.toInt + (10 - k : Nat) ∧
        r'.err = Error.Corrupt_Metadata := by
  intro k fuel
  induction fuel generalizing k with
  | zero => intro _ _ _ _ hfuel; omega
  | succ fuel' ih =>
    intro out r shift hk hfuel hshift hv herr hfit hcont h10
    have hv' := hv
    obtain ⟨hsize, hpos0, hposle, hdep0, hdeple⟩ := hv'
    have hpos_nat_eq : (r.pos.toInt.toNat : Int) = r.pos.toInt := Int.toNat_of_nonneg hpos0
    have hfit_int : ((r.pos.toInt.toNat + (10 - k) : Nat) : Int) ≤ (r.data.size : Int) := Int.ofNat_le.mpr hfit
    have hlt : r.pos.toInt < (r.data.size : Int) := by omega
    have hrb := read_byte_some_lt hv hlt
    have h1 : (1 : I64).toInt = 1 := by decide
    have hpos1 : (r.pos + (1 : I64)).toInt = r.pos.toInt + 1 := by
      have h := i64_add_toInt_of_range (a := r.pos) (b := (1 : I64))
        (by rw [h1]; omega) (by rw [h1]; unfold i64MaxInt at hsize; omega)
      rw [h, h1]
    let r1 : CReader := { r with pos := r.pos + (1 : I64) }
    have hv1 : validReader r1 :=
      ⟨hsize, by show 0 ≤ (r.pos + (1 : I64)).toInt; rw [hpos1]; omega,
       by show (r.pos + (1 : I64)).toInt ≤ (r.data.size : Int); rw [hpos1]; omega,
       hdep0, hdeple⟩
    have herr_bne : (Error.None != Error.None) = false := rfl
    have h63i : (63 : I64).toInt = 63 := by decide
    have h7i : (7 : I64).toInt = 7 := by decide
    by_cases hk9 : k = 9
    · have heq63 : (shift == (63 : I64)) = true := by
        apply beq_iff_eq.mpr; apply Int64.toInt_inj.mp; rw [h63i, hshift, hk9]; decide
      have hb_gt1 : r.data[r.pos.toInt.toNat]'(by omega) > (1 : U8) := by
        simpa [hk9] using h10
      let r2 : CReader :=
        { r1 with
          err := Error.Corrupt_Metadata,
          msg := #[116, 104, 114, 105, 102, 116, 32, 118, 97, 114, 105, 110, 116, 32,
                   111, 118, 101, 114, 102, 108, 111, 119] }
      have hbody : varintBody (out, some r, shift) = Result.ok (LoopStep.ret ((0 : U64), some r2)) := by
        unfold varintBody
        simp only [hrb, result_bind_ok, derefMut_some, herr, herr_bne, Bool.false_eq_true,
          ↓reduceIte, heq63, decide_eq_true hb_gt1, Bool.and_self, cfail_some_eq, result_pure]
        simp [r2, r1]
      refine ⟨r2, ?_, ⟨hsize, by show 0 ≤ (r.pos + (1 : I64)).toInt; rw [hpos1]; omega,
        by show (r.pos + (1 : I64)).toInt ≤ (r.data.size : Int); rw [hpos1]; omega,
        hdep0, hdeple⟩, rfl, by show (r.pos + (1 : I64)).toInt = _; rw [hpos1, hk9]; omega, rfl⟩
      simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hbody]
    · have hne63 : (shift == (63 : I64)) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro h; have := congrArg Int64.toInt h; rw [h63i, hshift] at this; omega
      have hb_ge128 : ¬ (r.data[r.pos.toInt.toNat]'(by omega) < (128 : U8)) := by
        simpa using hcont 0 (by omega)
      have hs_lt64 : (i64ToU64 shift).toNat < 64 := by
        rw [i64ToU64_toNat_of_nonneg (by omega)]; omega
      have hshift7 : (shift + (7 : I64)).toInt = shift.toInt + 7 := by
        have h := i64_add_toInt_of_range (a := shift) (b := (7 : I64))
          (by rw [h7i]; omega) (by rw [h7i]; omega)
        rw [h, h7i]
      have hnotgt63 : ¬ (shift + (7 : I64) > (63 : I64)) := by
        intro hc; have := Int64.lt_iff_toInt_lt.mp hc; rw [h63i, hshift7] at this; omega
      let out1 : U64 := out ||| (u8ToU64 ((r.data[r.pos.toInt.toNat]'(by omega)) &&& (127 : U8)) <<< i64ToU64 shift)
      have hbody : varintBody (out, some r, shift) =
          Result.ok (LoopStep.cont (out1, some r1, shift + (7 : I64))) := by
        unfold varintBody
        simp only [hrb, result_bind_ok, derefMut_some, herr, herr_bne, Bool.false_eq_true,
          ↓reduceIte, hne63, Bool.false_and, u64Shl_ok hs_lt64, hb_ge128, hnotgt63, result_pure]
        simp [out1, r1, herr]
      have hpos1_nat : r1.pos.toInt.toNat = r.pos.toInt.toNat + 1 := by
        show (r.pos + (1 : I64)).toInt.toNat = _; rw [hpos1]; omega
      obtain ⟨r', hrec, hv', hdata', hpos', herr'⟩ :=
        ih (k + 1) out1 r1 (shift + (7 : I64)) (by omega) (by omega)
          (by rw [hshift7, hshift]; omega) hv1 herr
          (by show r1.pos.toInt.toNat + (10 - (k + 1)) ≤ r.data.size; rw [hpos1_nat]; omega)
          (fun i hi => by
            have hidx : r1.pos.toInt.toNat + i = r.pos.toInt.toNat + (i + 1) := by omega
            have hget : r1.data[r1.pos.toInt.toNat + i]'(by show _ < r.data.size; omega) =
                r.data[r.pos.toInt.toNat + (i + 1)]'(by omega) := by
              show r.data[r1.pos.toInt.toNat + i]'(by omega) = _
              congr 1
            rw [hget]
            exact hcont (i + 1) (by omega))
          (by
            have hidx : r1.pos.toInt.toNat + (9 - (k + 1)) = r.pos.toInt.toNat + (9 - k) := by omega
            have hget : r1.data[r1.pos.toInt.toNat + (9 - (k + 1))]'(by show _ < r.data.size; omega) =
                r.data[r.pos.toInt.toNat + (9 - k)]'(by omega) := by
              show r.data[r1.pos.toInt.toNat + (9 - (k + 1))]'(by omega) = _
              congr 1
            rw [hget]
            exact h10)
      refine ⟨r', ?_, hv', hdata', by show _ = _; rw [hpos']; show (r.pos + (1 : I64)).toInt + _ = _; rw [hpos1]; omega, herr'⟩
      simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hbody, hrec]

/-- Theorem 8 (UNIVERSAL FIX-CORRECTNESS for former Stage 20 10th-byte overflow bug in `thrift.odin:48-50`):
    For ANY reader positioned at 9 continuation bytes followed by ANY 10th byte `b > 1` (including `0x02..0x7f`
    and `0x80..0xff`), `read_varint` now rejects with `(0, Corrupt_Metadata)` and advances `pos` by 10!
    Instantiated concretely on both former counterexamples `varint10thByteWrapZero` (`b = 0x02`) and
    `varint10thByteHighBits` (`b = 0x7f`). -/
theorem read_varint_rejects_overflow_10th_byte :
    (∀ (r : CReader) (fuel : Nat),
      validReader r → 11 ≤ fuel → r.err = Error.None →
      r.pos.toInt.toNat + 10 ≤ r.data.size →
      (∀ i (hi : r.pos.toInt.toNat + i < r.data.size), i < 9 → ¬ (r.data[r.pos.toInt.toNat + i]'hi < (128 : U8))) →
      (∀ (h9 : r.pos.toInt.toNat + 9 < r.data.size), r.data[r.pos.toInt.toNat + 9]'h9 > (1 : U8)) →
      ∃ r' : CReader,
        read_varint fuel (some r) = Result.ok ((0 : U64), some r') ∧
        validReader r' ∧ r'.pos.toInt = r.pos.toInt + 10 ∧ r'.err = Error.Corrupt_Metadata) ∧
    (∃ r1 : CReader,
      read_varint 11 (some { data := varint10thByteWrapZero }) = Result.ok ((0 : U64), some r1) ∧
      r1.err = Error.Corrupt_Metadata ∧ r1.pos = (10 : I64)) ∧
    (∃ r2 : CReader,
      read_varint 11 (some { data := varint10thByteHighBits }) = Result.ok ((0 : U64), some r2) ∧
      r2.err = Error.Corrupt_Metadata ∧ r2.pos = (10 : I64)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r fuel hv hfuel herr hfit hcont h10
    obtain ⟨r', hwhile, hv', _, hpos', herr'⟩ :=
      while_varint_10th_byte_overflow_aux 0 fuel (0 : U64) r (0 : I64)
        (by omega) (by omega) (by decide) hv herr hfit
        (fun i hi => hcont i (by omega) (by omega))
        (h10 (by omega))
    refine ⟨r', ?_, hv', hpos', herr'⟩
    simp only [read_varint_eq_while, hwhile, result_bind_ok, result_pure]
  · refine ⟨{ data := varint10thByteWrapZero, pos := (10 : I64),
              err := Error.Corrupt_Metadata,
              msg := #[116, 104, 114, 105, 102, 116, 32, 118, 97, 114, 105, 110, 116, 32,
                       111, 118, 101, 114, 102, 108, 111, 119] }, ?_, rfl, rfl⟩
    decide
  · refine ⟨{ data := varint10thByteHighBits, pos := (10 : I64),
              err := Error.Corrupt_Metadata,
              msg := #[116, 104, 114, 105, 102, 116, 32, 118, 97, 114, 105, 110, 116, 32,
                       111, 118, 101, 114, 102, 108, 111, 119] }, ?_, rfl, rfl⟩
    decide

/-- Theorem 9: `read_varint` preserves any pre-existing sticky error and returns `0`. -/
theorem read_varint_sticky_error (r : CReader) (fuel : Nat)
    (hv : validReader r) (hfuel : 1 ≤ fuel) (herr : r.err ≠ Error.None) :
    ∃ r' : CReader,
      read_varint fuel (some r) = Result.ok ((0 : U64), some r') ∧
      validReader r' ∧
      r'.data = r.data ∧
      r.pos.toInt ≤ r'.pos.toInt ∧
      r'.err = r.err := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
    obtain ⟨b, r1, hrb, hv1, hdata1, _, _, hmono1, hsticky1, _, _⟩ := read_byte_exact r hv
    have herr1 : r1.err = r.err := hsticky1 herr
    have hne1 : (r1.err != Error.None) = true := bne_iff_ne.mpr (by rw [herr1]; exact herr)
    have hbody : varintBody ((0 : U64), some r, (0 : I64)) =
        Result.ok (LoopStep.ret ((0 : U64), some r1)) := by
      unfold varintBody
      simp only [hrb, result_bind_ok, derefMut_some, hne1, ↓reduceIte, result_pure]
    refine ⟨r1, ?_, hv1, hdata1, hmono1, herr1⟩
    rw [read_varint_eq_while]
    simp only [whileLoop, varintCond, result_bind_ok, result_pure, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hbody]

-- ---- ZigZag bijection, `read_zigzag`, `read_i32` -----------------------

private theorem zigzag_word_toInt (u : U64) :
    ((u64ToI64 (u >>> (1 : U64))) ^^^ (-(u64ToI64 (u &&& (1 : U64))))).toInt =
      thriftZigzagInt u := by
  have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
  have hu : u.toNat < 2 ^ 64 := UInt64.toNat_lt u
  have hshr : (u >>> (1 : U64)).toNat = u.toNat / 2 := by
    rw [UInt64.toNat_shiftRight, show (1 : U64).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow]
  have hx : (u64ToI64 (u >>> (1 : U64))).toInt = ((u.toNat / 2 : Nat) : Int) := by
    rw [u64ToI64_toInt_of_lt (x := u >>> (1 : U64)) (by rw [hshr]; omega), hshr]
  have hand : (u &&& (1 : U64)).toNat = u.toNat % 2 := by
    rw [UInt64.toNat_and, show (1 : U64).toNat = 1 from rfl, Nat.and_one_is_mod]
  unfold thriftZigzagInt
  by_cases heven : u.toNat % 2 = 0
  · have hand0 : u &&& (1 : U64) = 0 := UInt64.toNat_inj.mp (by rw [hand, heven]; rfl)
    have hm0 : u64ToI64 (0 : U64) = (0 : I64) := by decide
    rw [hand0, hm0]
    simp [heven, hx]
  · have hodd : u.toNat % 2 = 1 := by
      have h2 := Nat.mod_lt u.toNat (show 0 < 2 by omega)
      omega
    have hand1 : u &&& (1 : U64) = 1 := UInt64.toNat_inj.mp (by rw [hand, hodd]; rfl)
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
      have hcond : ¬ (2 * (2 ^ 64 - 1 - u.toNat / 2) < 2 ^ 64) := by omega
      simp only [hcond, ↓reduceIte]
      omega
    rw [hz]
    simp only [heven, ↓reduceIte]
    omega

/-- Theorem 10: Mathematical ZigZag encoding and decoding form a bijection between `I64` and `U64`. -/
theorem zigzag_encode_decode_bijection :
    (∀ x : I64, thriftZigzagDecode (zigzagEncode x) = x) ∧
    (∀ u : U64, zigzagEncode (thriftZigzagDecode u) = u) := by
  have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
  constructor
  · intro x
    have hlo : -(2 ^ 63 : Int) ≤ x.toInt := Int64.le_toInt x
    have hhi : x.toInt < 2 ^ 63 := Int64.toInt_lt x
    apply Int64.toInt_inj.mp
    unfold thriftZigzagDecode thriftZigzagInt zigzagEncode
    by_cases hge : x.toInt ≥ 0
    · simp only [hge, ↓reduceIte]
      have hnat : (UInt64.ofNat (2 * x.toInt.toNat)).toNat = 2 * x.toInt.toNat :=
        u64_ofNat_toNat (by omega)
      rw [hnat]
      have heven : (2 * x.toInt.toNat) % 2 = 0 := by omega
      have hdiv : (2 * x.toInt.toNat) / 2 = x.toInt.toNat := by omega
      simp only [heven, ↓reduceIte, hdiv]
      rw [i64_ofInt_toInt_of_range (by omega) (by omega)]
      omega
    · simp only [hge, ↓reduceIte]
      have hnat : (UInt64.ofNat (2 * (-x.toInt - 1).toNat + 1)).toNat =
          2 * (-x.toInt - 1).toNat + 1 :=
        u64_ofNat_toNat (by omega)
      rw [hnat]
      have hodd : ¬ ((2 * (-x.toInt - 1).toNat + 1) % 2 = 0) := by omega
      have hdiv : (2 * (-x.toInt - 1).toNat + 1) / 2 = (-x.toInt - 1).toNat := by omega
      simp only [hodd, ↓reduceIte, hdiv]
      rw [i64_ofInt_toInt_of_range (by omega) (by omega)]
      omega
  · intro u
    have hu : u.toNat < 2 ^ 64 := UInt64.toNat_lt u
    apply UInt64.toNat_inj.mp
    unfold zigzagEncode thriftZigzagDecode thriftZigzagInt
    by_cases heven : u.toNat % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hti : (Int64.ofInt ((u.toNat / 2 : Nat) : Int)).toInt = ((u.toNat / 2 : Nat) : Int) :=
        i64_ofInt_toInt_of_range (by omega) (by omega)
      rw [hti]
      have hge : ((u.toNat / 2 : Nat) : Int) ≥ 0 := by omega
      simp only [hge, ↓reduceIte]
      rw [u64_ofNat_toNat (by omega)]
      omega
    · simp only [heven, ↓reduceIte]
      have hti : (Int64.ofInt (-(((u.toNat / 2 : Nat) : Int) + 1))).toInt =
          -(((u.toNat / 2 : Nat) : Int) + 1) :=
        i64_ofInt_toInt_of_range (by omega) (by omega)
      rw [hti]
      have hnge : ¬ (-(((u.toNat / 2 : Nat) : Int) + 1) ≥ 0) := by omega
      simp only [hnge, ↓reduceIte]
      rw [u64_ofNat_toNat (by omega)]
      omega

/-- Theorem 11: End-to-end `read_zigzag` round-trip for ALL `x : I64` (including `Int64.minValue`
    and `Int64.maxValue`). -/
theorem read_zigzag_encode_roundtrip (x : I64) (prefixBytes rest : Array U8)
    (r : CReader) (fuel : Nat)
    (hfuel : 11 ≤ fuel)
    (hdata : r.data = prefixBytes ++ encodeVarint (zigzagEncode x) ++ rest)
    (hsize : (r.data.size : Int) ≤ i64MaxInt)
    (hpos : r.pos.toInt = (prefixBytes.size : Int))
    (hdep0 : 0 ≤ r.depth.toInt) (hdeple : r.depth.toInt ≤ 32)
    (herr : r.err = Error.None) :
    read_zigzag fuel (some r) =
      Result.ok (x,
        some { r with pos := Int64.ofInt ((prefixBytes.size + (encodeVarint (zigzagEncode x)).size : Nat) : Int) }) := by
  have hvar := read_varint_encode_roundtrip (zigzagEncode x) prefixBytes rest r fuel
    hfuel hdata hsize hpos hdep0 hdeple herr
  have hshr : u64Shr (zigzagEncode x) (1 : U64) = Result.ok (zigzagEncode x >>> (1 : U64)) :=
    u64Shr_ok (by decide)
  unfold read_zigzag
  simp only [hvar, result_bind_ok, hshr, result_pure]
  have hz_eq : ((u64ToI64 (zigzagEncode x >>> (1 : U64))) ^^^
      (-(u64ToI64 (zigzagEncode x &&& (1 : U64))))) = x := by
    apply Int64.toInt_inj.mp
    rw [zigzag_word_toInt]
    have hbij := zigzag_encode_decode_bijection.1 x
    have hti := congrArg Int64.toInt hbij
    unfold thriftZigzagDecode at hti
    have hlo : -(2 ^ 63 : Int) ≤ thriftZigzagInt (zigzagEncode x) := by
      unfold thriftZigzagInt
      have hu := UInt64.toNat_lt (zigzagEncode x)
      have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
      split <;> omega
    have hhi : thriftZigzagInt (zigzagEncode x) < 2 ^ 63 := by
      unfold thriftZigzagInt
      have hu := UInt64.toNat_lt (zigzagEncode x)
      have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
      split <;> omega
    rw [i64_ofInt_toInt_of_range hlo hhi] at hti
    exact hti
  rw [hz_eq]

/-- Theorem 12: End-to-end `read_i32` round-trip for ALL `x : I32`, plus sticky-error safety
    (returns `0` on pre-existing error). -/
theorem read_i32_exact_and_roundtrip :
    (∀ (x : I32) (prefixBytes rest : Array U8) (r : CReader) (fuel : Nat),
      11 ≤ fuel →
      r.data = prefixBytes ++ encodeVarint (zigzagEncode (Int64.ofInt x.toInt)) ++ rest →
      (r.data.size : Int) ≤ i64MaxInt →
      r.pos.toInt = (prefixBytes.size : Int) →
      0 ≤ r.depth.toInt → r.depth.toInt ≤ 32 →
      r.err = Error.None →
      read_i32 fuel (some r) =
        Result.ok (x,
          some { r with pos := Int64.ofInt ((prefixBytes.size + (encodeVarint (zigzagEncode (Int64.ofInt x.toInt))).size : Nat) : Int) })) ∧
    (∀ (r : CReader) (fuel : Nat),
      validReader r → 1 ≤ fuel → r.err ≠ Error.None →
      ∃ r' : CReader,
        read_i32 fuel (some r) = Result.ok ((0 : I32), some r') ∧
        validReader r' ∧ r'.err = r.err) := by
  constructor
  · intro x prefixBytes rest r fuel hfuel hdata hsize hpos hdep0 hdeple herr
    have hzz := read_zigzag_encode_roundtrip (Int64.ofInt x.toInt) prefixBytes rest r fuel
      hfuel hdata hsize hpos hdep0 hdeple herr
    unfold read_i32
    simp only [hzz, result_bind_ok, result_pure]
    have hcast : i64ToI32 (Int64.ofInt x.toInt) = x := by
      apply Int32.toInt_inj.mp
      unfold i64ToI32
      have hxlo : -(2 ^ 31 : Int) ≤ x.toInt := Int32.le_toInt x
      have hxhi : x.toInt < 2 ^ 31 := Int32.toInt_lt x
      have h64 : (Int64.ofInt x.toInt).toInt = x.toInt :=
        i64_ofInt_toInt_of_range (by omega) (by omega)
      rw [Int64.toInt_toInt32, h64]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hcast]
  · intro r fuel hv hfuel herr
    obtain ⟨r', hvar, hv', _, _, herr'⟩ := read_varint_sticky_error r fuel hv hfuel herr
    unfold read_i32 read_zigzag
    have hshr0 : u64Shr (0 : U64) (1 : U64) = Result.ok (0 : U64) := by decide
    have hz0 : i64ToI32 ((u64ToI64 (0 : U64)) ^^^ (-(u64ToI64 ((0 : U64) &&& (1 : U64))))) = (0 : I32) := by
      decide
    simp only [hvar, result_bind_ok, hshr0, result_pure, hz0]
    exact ⟨r', rfl, hv', herr'⟩

-- ---- `read_binary` round-trip, truncation, and overflow UB bug ---------

/-- Theorem 13: End-to-end `read_binary` round-trip for ALL byte payloads fitting in `i64MaxInt`. -/
theorem read_binary_roundtrip (payload prefixBytes rest : Array U8)
    (r : CReader) (fuel : Nat)
    (hfuel : 11 ≤ fuel)
    (hdata : r.data = prefixBytes ++ encodeBinary payload ++ rest)
    (hsize : (r.data.size : Int) ≤ i64MaxInt)
    (hpos : r.pos.toInt = (prefixBytes.size : Int))
    (hdep0 : 0 ≤ r.depth.toInt) (hdeple : r.depth.toInt ≤ 32)
    (herr : r.err = Error.None) :
    read_binary fuel (some r) =
      Result.ok (payload,
        some { r with pos := Int64.ofInt ((prefixBytes.size + (encodeBinary payload).size : Nat) : Int) }) := by
  have hdata_assoc : r.data = prefixBytes ++ encodeVarint (UInt64.ofNat payload.size) ++ (payload ++ rest) := by
    rw [hdata]; unfold encodeBinary; simp [Array.append_assoc]
  have hvar := read_varint_encode_roundtrip (UInt64.ofNat payload.size) prefixBytes (payload ++ rest)
    r fuel hfuel hdata_assoc hsize hpos hdep0 hdeple herr
  let r1 : CReader :=
    { r with pos := Int64.ofInt ((prefixBytes.size + (encodeVarint (UInt64.ofNat payload.size)).size : Nat) : Int) }
  have hpay_le : (payload.size : Int) ≤ i64MaxInt := by
    rw [hdata, Array.size_append, Array.size_append] at hsize
    unfold encodeBinary at hsize
    rw [Array.size_append] at hsize
    omega
  have hr1_pos : r1.pos.toInt = ((prefixBytes.size + (encodeVarint (UInt64.ofNat payload.size)).size : Nat) : Int) := by
    show (Int64.ofInt _).toInt = _
    apply i64_ofInt_toInt_of_range
    · omega
    · rw [hdata, Array.size_append, Array.size_append] at hsize
      unfold encodeBinary at hsize
      rw [Array.size_append] at hsize
      unfold i64MaxInt at hsize
      omega
  have hv1 : validReader r1 := by
    refine ⟨hsize, by omega, ?_, hdep0, hdeple⟩
    rw [hr1_pos, hdata, Array.size_append, Array.size_append]
    unfold encodeBinary
    rw [Array.size_append]
    omega
  have hn_toInt : (u64ToI64 (UInt64.ofNat payload.size)).toInt = (payload.size : Int) := by
    have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
    have hnat : (UInt64.ofNat payload.size).toNat = payload.size :=
      u64_ofNat_toNat (by unfold i64MaxInt at hpay_le; omega)
    rw [u64ToI64_toInt_of_lt (by rw [hnat]; unfold i64MaxInt at hpay_le; omega), hnat]
  have hno_ovf : r1.pos.toInt + (u64ToI64 (UInt64.ofNat payload.size)).toInt ≤ i64MaxInt := by
    rw [hr1_pos, hn_toInt]
    rw [hdata, Array.size_append, Array.size_append] at hsize
    unfold encodeBinary at hsize
    rw [Array.size_append] at hsize
    omega
  obtain ⟨bs, r2, hrb, _, hdata2, hdep2, hlast2, _, _, _, hok2⟩ :=
    read_bytes_no_ub r1 hv1 (u64ToI64 (UInt64.ofNat payload.size))
  have hok_cond : 0 ≤ (u64ToI64 (UInt64.ofNat payload.size)).toInt ∧
      r1.pos.toInt + (u64ToI64 (UInt64.ofNat payload.size)).toInt ≤ (r1.data.size : Int) := by
    rw [hr1_pos, hn_toInt]
    show 0 ≤ (payload.size : Int) ∧ _ ≤ (r.data.size : Int)
    rw [hdata, Array.size_append, Array.size_append]
    unfold encodeBinary
    rw [Array.size_append]
    omega
  obtain ⟨hbs_eq, _, hr2_pos, hr2_err, hr2_msg⟩ := hok2 hok_cond
  have hbs_payload : bs = payload := by
    rw [hbs_eq]
    apply Array.ext
    · rw [Array.size_extract, hr1_pos, hn_toInt]
      have hsz : r1.data.size = prefixBytes.size + (encodeVarint (UInt64.ofNat payload.size)).size + payload.size + rest.size := by
        show r.data.size = _
        rw [hdata, Array.size_append, Array.size_append]
        unfold encodeBinary
        rw [Array.size_append]
        omega
      rw [hsz]
      omega
    · intro j hj1 hj2
      rw [Array.getElem_extract]
      have hlo : r1.pos.toInt.toNat = prefixBytes.size + (encodeVarint (UInt64.ofNat payload.size)).size := by
        rw [hr1_pos]; omega
      have h1 : r1.data[r1.pos.toInt.toNat + j]'(by omega) =
          (prefixBytes ++ encodeVarint (UInt64.ofNat payload.size) ++ payload ++ rest)[
            prefixBytes.size + (encodeVarint (UInt64.ofNat payload.size)).size + j]'(by
            rw [Array.size_append, Array.size_append, Array.size_append]; omega) := by
        show r.data[_] = _
        simp [hdata, encodeBinary, Array.append_assoc, hlo]
      rw [h1, Array.getElem_append_left (by rw [Array.size_append, Array.size_append]; omega),
          Array.getElem_append_right (by rw [Array.size_append]; omega)]
      have hsub : prefixBytes.size + (encodeVarint (UInt64.ofNat payload.size)).size + j -
          (prefixBytes ++ encodeVarint (UInt64.ofNat payload.size)).size = j := by
        rw [Array.size_append]; omega
      simp only [hsub]
  have hskip_steps2 : r2.skip_depth = r1.skip_depth ∧ r2.steps = r1.steps := by
    have hrb' := hrb
    unfold read_bytes at hrb'
    by_cases hneg : (u64ToI64 (UInt64.ofNat payload.size)) < (0 : I64)
    · simp only [hneg, ↓reduceIte, result_pure, result_bind_ok, cfail_some_eq] at hrb'
      cases hrb'; by_cases he : r1.err = Error.None <;> simp [he]
    · simp only [hneg, ↓reduceIte, result_pure, result_bind_ok] at hrb'
      have hlen1 : sliceLen r1.data = Result.ok (Int64.ofInt (r1.data.size : Int)) :=
        sliceLen_eq hv1.1
      simp only [derefMut_some, hlen1, result_bind_ok] at hrb'
      split at hrb' <;> (try simp only [result_bind_ok] at hrb')
      · simp only [cfail_some_eq] at hrb'
        cases hrb'; by_cases he : r1.err = Error.None <;> simp [he]
      · split at hrb' <;> (try simp only [result_bind_ok] at hrb')
        · simp only [cfail_some_eq] at hrb'
          cases hrb'; by_cases he : r1.err = Error.None <;> simp [he]
        · split at hrb' <;> (try simp only [result_bind_ok] at hrb')
          · simp only [cfail_some_eq] at hrb'
            cases hrb'; by_cases he : r1.err = Error.None <;> simp [he]
          · cases hsub : sliceSub r1.data r1.pos (r1.pos + u64ToI64 (UInt64.ofNat payload.size)) with
            | ub m => rw [hsub, result_bind_ub] at hrb'; cases hrb'
            | ok sl =>
              simp only [hsub, result_bind_ok] at hrb'
              cases hrb'; exact ⟨rfl, rfl⟩
  have hr2_eq : r2 = { r with pos := Int64.ofInt ((prefixBytes.size + (encodeBinary payload).size : Nat) : Int) } := by
    cases r2
    cases r
    have hsk : _ := hskip_steps2.1
    have hst : _ := hskip_steps2.2
    simp only [CReader.mk.injEq] at hdata2 hdep2 hlast2 hr2_err hr2_msg hsk hst ⊢
    refine ⟨hdata2, ?_, hlast2, hdep2, hsk, hst, hr2_err, hr2_msg⟩
    apply Int64.toInt_inj.mp
    rw [hr2_pos, hr1_pos, hn_toInt]
    unfold encodeBinary
    rw [Array.size_append]
    rw [i64_ofInt_toInt_of_range (by omega) (by
      rw [hdata, Array.size_append, Array.size_append] at hsize
      unfold encodeBinary at hsize
      rw [Array.size_append] at hsize
      unfold i64MaxInt at hsize
      omega)]
    omega
  have hrl : read_len fuel (some r) = Result.ok (u64ToI64 (UInt64.ofNat payload.size), some r1) := by
    unfold read_len
    have hnot_gt : ¬ (UInt64.ofNat payload.size > i64ToU64 (Int64.ofInt i64MaxInt)) := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
      have hmax_nat : (i64ToU64 (Int64.ofInt i64MaxInt)).toNat = 2 ^ 63 - 1 := by decide
      have hpay_nat : (UInt64.ofNat payload.size).toNat = payload.size :=
        u64_ofNat_toNat (by unfold i64MaxInt at hpay_le; omega)
      rw [hmax_nat, hpay_nat]
      unfold i64MaxInt at hpay_le
      omega
    simp only [hvar, result_bind_ok, derefMut_some, herr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnot_gt, result_pure]
    simp only [r1, herr]
  unfold read_binary
  simp only [hrl, result_bind_ok, hrb, result_pure, hbs_payload, hr2_eq]

/-- Theorem 14 (FIX-CORRECTNESS for former Stage 20 `read_binary` 9-byte overflow UB bug):
    `read_binary` cleanly rejects BOTH ordinary truncated payloads AND the 9-byte attacker-controlled
    payload `overflowBinaryPayload` (`len = 2^63 - 1`, previously crashing with `Result.ub "slice low > high"`)
    with `Result.ok (#[], some r')` and `r'.err = Error.Corrupt_Metadata`! -/
theorem read_binary_truncated_and_overflow_rejected_fix :
    (∃ r1 : CReader,
      read_binary 11 (some { data := #[0x05, 0x61, 0x62] }) = Result.ok (#[], some r1) ∧
      r1.err = Error.Corrupt_Metadata ∧ r1.pos = (1 : I64)) ∧
    (∃ r2 : CReader,
      read_binary 11 (some { data := overflowBinaryPayload }) = Result.ok (#[], some r2) ∧
      r2.err = Error.Corrupt_Metadata ∧ r2.pos = (9 : I64)) := by
  constructor
  · refine ⟨{ data := #[0x05, 0x61, 0x62], pos := (1 : I64),
              err := Error.Corrupt_Metadata,
              msg := #[116, 114, 117, 110, 99, 97, 116, 101, 100, 32, 116, 104, 114, 105,
                       102, 116, 32, 118, 97, 108, 117, 101] }, ?_, rfl, rfl⟩
    decide
  · refine ⟨{ data := overflowBinaryPayload, pos := (9 : I64),
              err := Error.Corrupt_Metadata,
              msg := #[116, 114, 117, 110, 99, 97, 116, 101, 100, 32, 116, 104, 114, 105,
                       102, 116, 32, 118, 97, 108, 117, 101] }, ?_, rfl, rfl⟩
    decide

-- ---- `struct_begin` / `struct_end` stack & depth-32 fail-closed guard ---

/-- Theorem 15: `struct_begin` / `struct_end` depth-32 fail-closed guard, `last[depth]` reset,
    saturation at depth 0, sticky-error preservation, and begin-then-end round-trip. -/
theorem struct_begin_end_stack_and_depth_guard (r : CReader) (hv : validReader r) :
    (r.depth.toInt < 32 →
      ∃ r1 : CReader,
        struct_begin (some r) = Result.ok (some r1) ∧
        validReader r1 ∧
        r1.depth.toInt = r.depth.toInt + 1 ∧
        (∃ hidx : r.depth.toInt.toNat < 32, r1.last[r.depth.toInt.toNat]'hidx = (0 : I16)) ∧
        (∀ j (hj : j < 32), j ≠ r.depth.toInt.toNat → r1.last[j]'hj = r.last[j]'hj) ∧
        r1.data = r.data ∧ r1.pos = r.pos ∧ r1.err = r.err ∧ r1.msg = r.msg ∧
        struct_end (some r1) = Result.ok (some { r1 with depth := r.depth })) ∧
    (r.depth.toInt = 32 →
      ∃ r1 : CReader,
        struct_begin (some r) = Result.ok (some r1) ∧
        validReader r1 ∧
        r1.depth = r.depth ∧
        r1.last = r.last ∧
        r1.data = r.data ∧ r1.pos = r.pos ∧
        (r.err = Error.None → r1.err = Error.Corrupt_Metadata) ∧
        (r.err ≠ Error.None → r1 = r)) ∧
    (∃ r2 : CReader,
      struct_end (some r) = Result.ok (some r2) ∧
      validReader r2 ∧
      r2.data = r.data ∧ r2.pos = r.pos ∧ r2.last = r.last ∧ r2.err = r.err ∧ r2.msg = r.msg ∧
      (r.depth.toInt = 0 → r2.depth = (0 : I64)) ∧
      (r.depth.toInt > 0 → r2.depth.toInt = r.depth.toInt - 1)) := by
  obtain ⟨hsize, hpos0, hposle, hdep0, hdeple⟩ := hv
  have h1i : (1 : I64).toInt = 1 := by decide
  have h0i : (0 : I64).toInt = 0 := by decide
  have h32i : (32 : I64).toInt = 32 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hnotge : ¬ (r.depth ≥ (32 : I64)) := by
      intro hc; have := Int64.le_iff_toInt_le.mp hc; rw [h32i] at this; omega
    have hdep1 : (r.depth + (1 : I64)).toInt = r.depth.toInt + 1 := by
      have h := i64_add_toInt_of_range (a := r.depth) (b := (1 : I64))
        (by rw [h1i]; omega) (by rw [h1i]; omega)
      rw [h, h1i]
    let r1 : CReader :=
      { r with
        last := r.last.set r.depth.toInt.toNat (0 : I16) (by omega),
        depth := r.depth + (1 : I64) }
    have hsb : struct_begin (some r) = Result.ok (some r1) := by
      unfold struct_begin
      have hfs := fixedSetI64_eq (a := r.last) (idx := r.depth) (val := (0 : I16)) hdep0 (by omega)
      simp only [derefMut_some, result_bind_ok, hnotge, ↓reduceIte, hfs, result_pure]
      rfl
    have hse : struct_end (some r1) = Result.ok (some { r1 with depth := r.depth }) := by
      unfold struct_end
      have hgt0 : r1.depth > (0 : I64) :=
        Int64.lt_iff_toInt_lt.mpr (by show (0 : I64).toInt < (r.depth + (1 : I64)).toInt; rw [h0i, hdep1]; omega)
      simp only [derefMut_some, result_bind_ok, hgt0, ↓reduceIte, result_pure]
      have hsub : r1.depth - (1 : I64) = r.depth := by
        apply Int64.toInt_inj.mp
        show ((r.depth + (1 : I64)) - (1 : I64)).toInt = r.depth.toInt
        have h := i64_sub_toInt_of_range (a := r.depth + (1 : I64)) (b := (1 : I64))
          (by rw [hdep1, h1i]; omega) (by rw [hdep1, h1i]; omega)
        rw [h, hdep1, h1i]
        omega
      rw [hsub]
    refine ⟨r1, hsb, ⟨hsize, hpos0, hposle, by show 0 ≤ (r.depth + (1 : I64)).toInt; rw [hdep1]; omega,
      by show (r.depth + (1 : I64)).toInt ≤ 32; rw [hdep1]; omega⟩,
      hdep1, ?_, ?_, rfl, rfl, rfl, rfl, hse⟩
    · exact ⟨by omega, by simp [r1]⟩
    · intro j hj hne
      show (r.last.set r.depth.toInt.toNat (0 : I16) (by omega))[j]'hj = r.last[j]'hj
      rw [Vector.getElem_set_ne (by omega) hj hne.symm]
  · intro heq32
    have hge : r.depth ≥ (32 : I64) :=
      Int64.le_iff_toInt_le.mpr (by rw [h32i]; omega)
    let r1 : CReader :=
      if r.err = Error.None then
        { r with
          err := Error.Corrupt_Metadata,
          msg := #[116, 104, 114, 105, 102, 116, 32, 110, 101, 115, 116, 105, 110, 103, 32,
                   116, 111, 111, 32, 100, 101, 101, 112] }
      else r
    have hsb : struct_begin (some r) = Result.ok (some r1) := by
      unfold struct_begin
      simp only [derefMut_some, result_bind_ok, hge, ↓reduceIte, cfail_some_eq, result_pure]
      rfl
    refine ⟨r1, hsb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases he : r.err = Error.None <;> simp [r1, he, validReader, hsize, hpos0, hposle, hdep0, hdeple]
    · by_cases he : r.err = Error.None <;> simp [r1, he]
    · by_cases he : r.err = Error.None <;> simp [r1, he]
    · by_cases he : r.err = Error.None <;> simp [r1, he]
    · by_cases he : r.err = Error.None <;> simp [r1, he]
    · intro he; simp [r1, he]
    · intro hne; simp [r1, hne]
  · by_cases hgt : r.depth.toInt > 0
    · have hgt0 : r.depth > (0 : I64) :=
        Int64.lt_iff_toInt_lt.mpr (by rw [h0i]; omega)
      have hsub1 : (r.depth - (1 : I64)).toInt = r.depth.toInt - 1 := by
        have h := i64_sub_toInt_of_range (a := r.depth) (b := (1 : I64))
          (by rw [h1i]; omega) (by rw [h1i]; omega)
        rw [h, h1i]
      refine ⟨{ r with depth := r.depth - (1 : I64) }, ?_,
        ⟨hsize, hpos0, hposle, by show 0 ≤ (r.depth - (1 : I64)).toInt; rw [hsub1]; omega,
         by show (r.depth - (1 : I64)).toInt ≤ 32; rw [hsub1]; omega⟩,
        rfl, rfl, rfl, rfl, rfl, fun h0 => by omega, fun _ => hsub1⟩
      unfold struct_end
      simp only [derefMut_some, result_bind_ok, hgt0, ↓reduceIte, result_pure]
    · have hnotgt : ¬ (r.depth > (0 : I64)) := by
        intro hc; have := Int64.lt_iff_toInt_lt.mp hc; rw [h0i] at this; omega
      have hdep_eq0 : r.depth = (0 : I64) := Int64.toInt_inj.mp (by rw [h0i]; omega)
      refine ⟨r, ?_, ⟨hsize, hpos0, hposle, hdep0, hdeple⟩, rfl, rfl, rfl, rfl, rfl,
        fun _ => hdep_eq0, fun hgt' => by omega⟩
      unfold struct_end
      simp only [derefMut_some, result_bind_ok, hnotgt, ↓reduceIte, result_pure]

end TinyQueryVerified.Stage20ThriftCoreProof
