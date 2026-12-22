import LeadinTrusted.Semantics
import TinyQueryVerified.Stage32WasmShakeLebCaptured
import TinyQueryVerified.Stage32WasmShakeLebSpec

open LeadinTrusted
open TinyQueryVerified.Stage32WasmShakeLebCaptured
open TinyQueryVerified.Stage32WasmShakeLebSpec

namespace TinyQueryVerified.Stage32WasmShakeLebProof

/-! ### Low-level `Result`, integer, and array helper lemmas -/

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_bind_ub {α β : Type} (m : String) (f : α → Result β) :
    ((Result.ub m : Result α) >>= f) = Result.ub m := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem derefMut_some {α : Type} (a : α) :
    derefMut (some a) = Result.ok a := rfl

private theorem i64_ofInt_toInt_of_range {x : Int}
    (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (Int64.ofInt x).toInt = x :=
  Int64.toInt_ofInt_of_le hlo hhi

private theorem i64_ofNat_toInt_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  have h : Int64.ofNat n = Int64.ofInt (n : Int) := rfl
  rw [h]
  exact i64_ofInt_toInt_of_range (by omega) (by omega)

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

private theorem u32Shl_ok {a b : U32} (h : b.toNat < 32) :
    u32Shl a b = Result.ok (a <<< b) := by
  unfold u32Shl
  simp only [show ¬ (b.toNat ≥ 32) by omega, ↓reduceIte]

private theorem u32Shr_ok {a b : U32} (h : b.toNat < 32) :
    u32Shr a b = Result.ok (a >>> b) := by
  unfold u32Shr
  simp only [show ¬ (b.toNat ≥ 32) by omega, ↓reduceIte]

private theorem u64Shl_ok {a b : U64} (h : b.toNat < 64) :
    u64Shl a b = Result.ok (a <<< b) := by
  unfold u64Shl
  simp only [show ¬ (b.toNat ≥ 64) by omega, ↓reduceIte]

private theorem u64Shr_ok {a b : U64} (h : b.toNat < 64) :
    u64Shr a b = Result.ok (a >>> b) := by
  unfold u64Shr
  simp only [show ¬ (b.toNat ≥ 64) by omega, ↓reduceIte]

private theorem i64Shl_ok {a b : I64} (h0 : 0 ≤ b.toInt) (h : b.toInt < 64) :
    i64Shl a b = Result.ok (a <<< Int64.ofInt b.toInt) := by
  unfold i64Shl
  have hc : (decide (b.toInt < 0) || decide (b.toInt ≥ 64)) = false := by
    simp [show ¬ (b.toInt < 0) by omega, show ¬ (b.toInt ≥ 64) by omega]
  simp [hc]

private theorem i64Shr_ok {a b : I64} (h0 : 0 ≤ b.toInt) (h : b.toInt < 64) :
    i64Shr a b = Result.ok (a >>> Int64.ofInt b.toInt) := by
  unfold i64Shr
  have hc : (decide (b.toInt < 0) || decide (b.toInt ≥ 64)) = false := by
    simp [show ¬ (b.toInt < 0) by omega, show ¬ (b.toInt ≥ 64) by omega]
  simp [hc]

private theorem u32_shr7_toNat (v : U32) : (v >>> (7 : U32)).toNat = v.toNat / 128 := by
  rw [UInt32.toNat_shiftRight]
  have h7 : (7 : U32).toNat % 32 = 7 := by decide
  rw [h7, Nat.shiftRight_eq_div_pow]

private theorem u64_shr7_toNat (v : U64) : (v >>> (7 : U64)).toNat = v.toNat / 128 := by
  rw [UInt64.toNat_shiftRight]
  have h7 : (7 : U64).toNat % 64 = 7 := by decide
  rw [h7, Nat.shiftRight_eq_div_pow]

private theorem pow7_succ (k : Nat) : 2 ^ (7 * (k + 1)) = 128 * 2 ^ (7 * k) := by
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]

private theorem array_push_append_toArray {α : Type} (buf : Array α) (x : α) (xs : List α) :
    buf.push x ++ xs.toArray = buf ++ (x :: xs).toArray := by
  apply Array.toList_inj.mp
  simp [List.append_assoc]

private theorem array_append_singleton_toArray {α : Type} (buf : Array α) (x : α) :
    buf.push x = buf ++ ([x] : List α).toArray := by
  apply Array.toList_inj.mp
  simp

private theorem array_getElem_middle {α : Type} (pre mid suf : Array α)
    (k : Nat) (hk : k < mid.size) :
    (pre ++ mid ++ suf)[pre.size + k]'(by simp; omega) = mid[k]'hk := by
  have h1 : pre.size + k < (pre ++ mid).size := by simp; omega
  rw [Array.getElem_append_left h1]
  rw [Array.getElem_append_right (by omega)]
  simp

private theorem array_extract_middle {α : Type} (pre mid suf : Array α) :
    (pre ++ mid ++ suf).extract pre.size (pre.size + mid.size) = mid := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    rw [Array.getElem_extract]
    exact array_getElem_middle pre mid suf i hi2

/-! ### Bit-level helpers (zero `bv_decide`, instant in both kernels) -/

private theorem u8_or_128_and_127 (b : U8) (h : b.toNat < 128) :
    ((b ||| (128 : U8)) &&& (127 : U8)) = b := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or]
  by_cases hi : i < 7
  · have h127 : (127 : U8).toNat.testBit i = true := by
      have : (127 : U8).toNat = 2 ^ 7 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
    have h128 : (128 : U8).toNat.testBit i = false := by
      have : (128 : U8).toNat = 2 ^ 7 := rfl
      rw [this, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    rw [h128, h127, Bool.or_false, Bool.and_true]
  · have h127 : (127 : U8).toNat.testBit i = false := by
      have : (127 : U8).toNat = 2 ^ 7 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hi
    have hb : b.toNat.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [h127, hb, Bool.and_false]

private theorem u8_or_128_and_128_ne_zero (b : U8) :
    ((b ||| (128 : U8)) &&& (128 : U8)) ≠ (0 : U8) := by
  intro hc
  have h7 := congrArg (fun x : U8 => x.toNat.testBit 7) hc
  have h128 : (128 : U8).toNat.testBit 7 = true := by decide
  have h0 : (0 : U8).toNat.testBit 7 = false := by decide
  rw [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or, h128, h0] at h7
  simp at h7

private theorem u8_and_128_eq_zero_of_lt (b : U8) (h : b.toNat < 128) :
    (b &&& (128 : U8)) = (0 : U8) := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt8.toNat_and, Nat.testBit_and]
  have h0 : (0 : U8).toNat.testBit i = false := by simp
  rw [h0]
  by_cases hi : i = 7
  · subst hi
    have hb : b.toNat.testBit 7 = false := Nat.testBit_lt_two_pow (by omega)
    rw [hb, Bool.false_and]
  · have h128 : (128 : U8).toNat.testBit i = false := by
      have : (128 : U8).toNat = 2 ^ 7 := rfl
      rw [this, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    rw [h128, Bool.and_false]

/-! ### Part 1: Reader & byte/slice primitives (Theorems 1–6) -/

/-- Theorem 1: `reader_init` constructs a valid `Reader` at position `0`. -/
theorem reader_init_exact (data : OdinSlice U8)
    (hsize : (data.size : Int) ≤ i64MaxInt) :
    ∃ r : Reader,
      reader_init data = Result.ok r ∧
      validReader r ∧
      r.data = data ∧
      r.pos = (0 : I64) := by
  refine ⟨{ data := data, pos := (0 : I64) }, rfl, ?_, rfl, rfl⟩
  have h0 : (0 : I64).toInt = 0 := by decide
  exact ⟨hsize, by rw [h0]; omega, by rw [h0]; omega⟩

/-- Theorem 2: `reader_remaining` returns exact `data.size - pos` on any valid reader
    and traps with nil-pointer UB on `none`. -/
theorem reader_remaining_exact (r : Reader) (hv : validReader r) :
    reader_remaining none = Result.ub "nil pointer dereference" ∧
    ∃ rem : I64,
      reader_remaining (some r) = Result.ok (rem, some r) ∧
      rem.toInt = (r.data.size : Int) - r.pos.toInt := by
  refine ⟨rfl, ?_⟩
  have ⟨hsize, hpos0, hposle⟩ := hv
  unfold reader_remaining
  have hlenInt : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
  refine ⟨Int64.ofInt (r.data.size : Int) - r.pos, ?_, ?_⟩
  · simp only [derefMut_some, result_bind_ok, sliceLen_eq hsize, result_pure]
  · rw [i64_sub_toInt_of_range (by rw [hlenInt]; omega)
      (by rw [hlenInt]; unfold i64MaxInt at hsize; omega), hlenInt]

private theorem read_byte_some_lt {r : Reader} (hv : validReader r)
    (hlt : r.pos.toInt < (r.data.size : Int)) :
    read_byte (some r) =
      Result.ok ((r.data[r.pos.toInt.toNat]'(by have ⟨_, h0, _⟩ := hv; omega), Error.None),
        some { r with pos := r.pos + (1 : I64) }) := by
  have ⟨hsize, hpos0, _⟩ := hv
  unfold read_byte
  have h0 : (0 : I64).toInt = 0 := by decide
  have hnotneg : ¬ (r.pos < (0 : I64)) := by
    intro hc; have := Int64.lt_iff_toInt_lt.mp hc; omega
  have hlenInt : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
  have hnotge : decide (r.pos ≥ Int64.ofInt (r.data.size : Int)) = false := by
    apply decide_eq_false
    intro hc
    have := Int64.le_iff_toInt_le.mp hc
    rw [hlenInt] at this
    omega
  have hsg := sliceGet_eq (s := r.data) (idx := r.pos) hpos0 (by omega)
  simp only [derefMut_some, result_bind_ok, hnotneg, ↓reduceIte, sliceLen_eq hsize, hnotge,
    Bool.false_eq_true, hsg, result_pure]

private theorem read_byte_at {d : OdinSlice U8} {n : Nat} {p : I64} {b : U8}
    (hsz : d.size = n) (hmax : (n : Int) ≤ i64MaxInt) (hp0 : 0 ≤ p.toInt) (hlt : p.toInt < (n : Int))
    (hb : d[p.toInt.toNat]'(by omega) = b) :
    read_byte (some { data := d, pos := p }) =
      Result.ok ((b, Error.None), some { data := d, pos := p + (1 : I64) }) := by
  have hv : validReader { data := d, pos := p } :=
    ⟨by show (d.size : Int) ≤ i64MaxInt; rw [hsz]; exact hmax,
     hp0,
     by show p.toInt ≤ (d.size : Int); rw [hsz]; omega⟩
  have hlt' : p.toInt < (d.size : Int) := by rw [hsz]; exact hlt
  have h := read_byte_some_lt hv hlt'
  rw [hb] at h
  exact h

private theorem read_byte_some_eof {r : Reader} (hv : validReader r)
    (heof : r.pos.toInt = (r.data.size : Int)) :
    read_byte (some r) = Result.ok (((0 : U8), Error.Unexpected_EOF), some r) := by
  have ⟨hsize, hpos0, _⟩ := hv
  unfold read_byte
  have h0 : (0 : I64).toInt = 0 := by decide
  have hnotneg : ¬ (r.pos < (0 : I64)) := by
    intro hc; have := Int64.lt_iff_toInt_lt.mp hc; omega
  have hlenInt : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
  have hge : decide (r.pos ≥ Int64.ofInt (r.data.size : Int)) = true :=
    decide_eq_true (Int64.le_iff_toInt_le.mpr (by rw [hlenInt]; omega))
  simp only [derefMut_some, result_bind_ok, hnotneg, ↓reduceIte, sliceLen_eq hsize, hge, result_pure]

/-- Theorem 3: `read_byte` is UB-free on all valid readers, preserves `validReader`,
    reads exact bytes with cursor advance, and fails closed with `Unexpected_EOF` at EOF. -/
theorem read_byte_exact_and_eof (r : Reader) (hv : validReader r) :
    read_byte none = Result.ub "nil pointer dereference" ∧
    (∀ hlt : r.pos.toInt < (r.data.size : Int),
      ∃ b : U8, ∃ r' : Reader,
        read_byte (some r) = Result.ok ((b, Error.None), some r') ∧
        validReader r' ∧
        r'.data = r.data ∧
        r'.pos.toInt = r.pos.toInt + 1 ∧
        r.data[r.pos.toInt.toNat]? = some b) ∧
    (r.pos.toInt = (r.data.size : Int) →
      read_byte (some r) = Result.ok (((0 : U8), Error.Unexpected_EOF), some r)) := by
  refine ⟨rfl, ?_, fun heof => read_byte_some_eof hv heof⟩
  intro hlt
  have ⟨hsize, hpos0, hposle⟩ := hv
  have h1 : (1 : I64).toInt = 1 := by decide
  have hadd : (r.pos + (1 : I64)).toInt = r.pos.toInt + 1 :=
    i64_add_toInt_of_range (by rw [h1]; omega) (by rw [h1]; unfold i64MaxInt at hsize; omega)
  refine ⟨r.data[r.pos.toInt.toNat]'(by omega), { r with pos := r.pos + (1 : I64) },
    read_byte_some_lt hv hlt,
    ⟨hsize, by show 0 ≤ (r.pos + (1 : I64)).toInt; rw [hadd]; omega,
            by show (r.pos + (1 : I64)).toInt ≤ (r.data.size : Int); rw [hadd]; omega⟩,
    rfl, hadd, by simp [show r.pos.toInt.toNat < r.data.size by omega]⟩

/-- Theorem 4: `read_bytes` returns the exact sub-slice and advances `pos` by `n` when
    `0 ≤ n` and `pos + n ≤ data.size`; fails closed with `Unexpected_EOF` unconditionally
    whenever `n < 0` or `pos + n > data.size` (with zero signed-overflow wraparound). -/
theorem read_bytes_exact_and_bounds (r : Reader) (hv : validReader r) (n : I64) :
    read_bytes none (0 : I64) = Result.ub "nil pointer dereference" ∧
    (n.toInt < 0 →
      read_bytes (some r) n = Result.ok ((#[], Error.Unexpected_EOF), some r)) ∧
    (0 ≤ n.toInt → r.pos.toInt + n.toInt ≤ (r.data.size : Int) →
      ∃ s : OdinSlice U8, ∃ r' : Reader,
        read_bytes (some r) n = Result.ok ((s, Error.None), some r') ∧
        validReader r' ∧
        r'.data = r.data ∧
        r'.pos.toInt = r.pos.toInt + n.toInt ∧
        s = r.data.extract r.pos.toInt.toNat (r.pos.toInt + n.toInt).toNat) ∧
    (0 ≤ n.toInt → (r.data.size : Int) < r.pos.toInt + n.toInt →
      read_bytes (some r) n = Result.ok ((#[], Error.Unexpected_EOF), some r)) := by
  have ⟨hsize, hpos0, hposle⟩ := hv
  have h0 : (0 : I64).toInt = 0 := by decide
  have hlenInt : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
  have hpos_notneg : decide (r.pos < (0 : I64)) = false := by
    apply decide_eq_false; intro hc; have := Int64.lt_iff_toInt_lt.mp hc; omega
  have hpos_notgt : decide (r.pos > Int64.ofInt (r.data.size : Int)) = false := by
    apply decide_eq_false; intro hc
    have : (Int64.ofInt (r.data.size : Int)).toInt < r.pos.toInt := Int64.lt_iff_toInt_lt.mp hc
    omega
  have hremInt : (Int64.ofInt (r.data.size : Int) - r.pos).toInt = (r.data.size : Int) - r.pos.toInt := by
    rw [i64_sub_toInt_of_range (by rw [hlenInt]; omega)
      (by rw [hlenInt]; unfold i64MaxInt at hsize; omega), hlenInt]
  refine ⟨by unfold read_bytes; rfl, ?_, ?_, ?_⟩
  · intro hneg
    unfold read_bytes
    have hlt : decide (n < (0 : I64)) = true :=
      decide_eq_true (Int64.lt_iff_toInt_lt.mpr (by omega))
    simp only [derefMut_some, result_bind_ok, hpos_notneg, hlt, Bool.false_or, ↓reduceIte, result_pure]
  · intro hn0 hle
    unfold read_bytes
    have hnotlt : decide (n < (0 : I64)) = false := by
      apply decide_eq_false; intro hc; have := Int64.lt_iff_toInt_lt.mp hc; omega
    have hadd : (r.pos + n).toInt = r.pos.toInt + n.toInt :=
      i64_add_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
    have hnotgt : decide (n > Int64.ofInt (r.data.size : Int) - r.pos) = false := by
      apply decide_eq_false; intro hc
      have : (Int64.ofInt (r.data.size : Int) - r.pos).toInt < n.toInt := Int64.lt_iff_toInt_lt.mp hc
      omega
    have hsub := sliceSub_eq (s := r.data) (lo := r.pos) (hi := r.pos + n)
      hpos0 (by omega) (by omega)
    refine ⟨r.data.extract r.pos.toInt.toNat (r.pos + n).toInt.toNat,
      { r with pos := r.pos + n }, ?_,
      ⟨hsize, by show 0 ≤ (r.pos + n).toInt; omega,
              by show (r.pos + n).toInt ≤ (r.data.size : Int); omega⟩,
      rfl, hadd, by rw [hadd]⟩
    simp only [derefMut_some, result_bind_ok, hpos_notneg, hnotlt, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, sliceLen_eq hsize, hpos_notgt, hnotgt, result_pure, hsub]
  · intro hn0 hgt
    unfold read_bytes
    have hnotlt : decide (n < (0 : I64)) = false := by
      apply decide_eq_false; intro hc; have := Int64.lt_iff_toInt_lt.mp hc; omega
    have hgt' : decide (n > Int64.ofInt (r.data.size : Int) - r.pos) = true :=
      decide_eq_true (Int64.lt_iff_toInt_lt.mpr (by omega))
    simp only [derefMut_some, result_bind_ok, hpos_notneg, hnotlt, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, sliceLen_eq hsize, hpos_notgt, hgt', result_pure]

/-- Theorem 5 (FIXED in patched `wasmshake/src/wasm/leb.odin:46-61`):
    Universal UB-freedom and fail-closed `.Unexpected_EOF` for both `read_byte` and
    `read_bytes` over ALL `r : Reader` (arbitrary `r.pos : I64`, including negative `pos`
    and `pos > len`) and ALL `n : I64` (including negative `n` and wrapping `r.pos + n`
    overflow), plus concrete confirmation on the 3 formerly-UB inputs. -/
theorem leb_read_byte_and_read_bytes_universal_safety_fixed :
    (∀ r : Reader, (r.data.size : Int) ≤ i64MaxInt →
      (r.pos.toInt < 0 ∨ (r.data.size : Int) ≤ r.pos.toInt) →
      read_byte (some r) = Result.ok (((0 : U8), Error.Unexpected_EOF), some r)) ∧
    (∀ r : Reader, (r.data.size : Int) ≤ i64MaxInt →
      ∃ b : U8, ∃ err : Error, ∃ r' : Reader,
        read_byte (some r) = Result.ok ((b, err), some r')) ∧
    (∀ (r : Reader) (n : I64), (r.data.size : Int) ≤ i64MaxInt →
      (r.pos.toInt < 0 ∨ n.toInt < 0 ∨ (r.data.size : Int) < r.pos.toInt ∨
       (r.data.size : Int) < r.pos.toInt + n.toInt) →
      read_bytes (some r) n = Result.ok ((#[], Error.Unexpected_EOF), some r)) ∧
    (∀ (r : Reader) (n : I64), (r.data.size : Int) ≤ i64MaxInt →
      ∃ s : OdinSlice U8, ∃ err : Error, ∃ r' : Reader,
        read_bytes (some r) n = Result.ok ((s, err), some r')) ∧
    (read_byte (some { data := #[(42 : U8)], pos := (-((1 : I64))) }) =
      Result.ok (((0 : U8), Error.Unexpected_EOF), some { data := #[(42 : U8)], pos := (-((1 : I64))) }) ∧
     read_bytes (some { data := #[(42 : U8)], pos := (1 : I64) }) (Int64.ofInt i64MaxInt) =
      Result.ok ((#[], Error.Unexpected_EOF), some { data := #[(42 : U8)], pos := (1 : I64) }) ∧
     read_bytes (some { data := #[(42 : U8)], pos := (-((1 : I64))) }) (1 : I64) =
      Result.ok ((#[], Error.Unexpected_EOF), some { data := #[(42 : U8)], pos := (-((1 : I64))) })) := by
  have h0 : (0 : I64).toInt = 0 := by decide
  have hrb_eof : ∀ r : Reader, (r.data.size : Int) ≤ i64MaxInt →
      (r.pos.toInt < 0 ∨ (r.data.size : Int) ≤ r.pos.toInt) →
      read_byte (some r) = Result.ok (((0 : U8), Error.Unexpected_EOF), some r) := by
    intro r hsize hbad
    unfold read_byte
    by_cases hneg : r.pos.toInt < 0
    · have hlt : r.pos < (0 : I64) := Int64.lt_iff_toInt_lt.mpr (by omega)
      simp only [derefMut_some, result_bind_ok, hlt, ↓reduceIte, result_pure]
    · have hge_int : (r.data.size : Int) ≤ r.pos.toInt := by rcases hbad with h | h <;> omega
      have hnotlt : ¬ (r.pos < (0 : I64)) := by
        intro hc; have := Int64.lt_iff_toInt_lt.mp hc; omega
      have hlenInt : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
        i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
      have hge : decide (r.pos ≥ Int64.ofInt (r.data.size : Int)) = true :=
        decide_eq_true (Int64.le_iff_toInt_le.mpr (by rw [hlenInt]; omega))
      simp only [derefMut_some, result_bind_ok, hnotlt, ↓reduceIte, sliceLen_eq hsize, hge, result_pure]
  have hrbs_eof : ∀ (r : Reader) (n : I64), (r.data.size : Int) ≤ i64MaxInt →
      (r.pos.toInt < 0 ∨ n.toInt < 0 ∨ (r.data.size : Int) < r.pos.toInt ∨
       (r.data.size : Int) < r.pos.toInt + n.toInt) →
      read_bytes (some r) n = Result.ok ((#[], Error.Unexpected_EOF), some r) := by
    intro r n hsize hbad
    unfold read_bytes
    by_cases hneg : r.pos.toInt < 0 ∨ n.toInt < 0
    · have hcond : (decide (r.pos < (0 : I64)) || decide (n < (0 : I64))) = true := by
        rcases hneg with hp | hn
        · simp [Int64.lt_iff_toInt_lt.mpr (by omega : r.pos.toInt < (0 : I64).toInt)]
        · simp [Int64.lt_iff_toInt_lt.mpr (by omega : n.toInt < (0 : I64).toInt)]
      simp only [derefMut_some, result_bind_ok, hcond, ↓reduceIte, result_pure]
    · have hp0 : 0 ≤ r.pos.toInt := by omega
      have hn0 : 0 ≤ n.toInt := by omega
      have hcond : (decide (r.pos < (0 : I64)) || decide (n < (0 : I64))) = false := by
        have h1 : decide (r.pos < (0 : I64)) = false := by
          apply decide_eq_false; intro hc; have := Int64.lt_iff_toInt_lt.mp hc; omega
        have h2 : decide (n < (0 : I64)) = false := by
          apply decide_eq_false; intro hc; have := Int64.lt_iff_toInt_lt.mp hc; omega
        simp [h1, h2]
      have hlenInt : (Int64.ofInt (r.data.size : Int)).toInt = (r.data.size : Int) :=
        i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
      by_cases hpgt : (r.data.size : Int) < r.pos.toInt
      · have hgt : decide (r.pos > Int64.ofInt (r.data.size : Int)) = true :=
          decide_eq_true (Int64.lt_iff_toInt_lt.mpr (by rw [hlenInt]; omega))
        simp only [derefMut_some, result_bind_ok, hcond, Bool.false_eq_true, ↓reduceIte,
          sliceLen_eq hsize, hgt, result_pure]
      · have hple : r.pos.toInt ≤ (r.data.size : Int) := by omega
        have hsumgt : (r.data.size : Int) < r.pos.toInt + n.toInt := by
          rcases hbad with h | h | h | h <;> omega
        have hnotpgt : decide (r.pos > Int64.ofInt (r.data.size : Int)) = false := by
          apply decide_eq_false; intro hc
          have : (Int64.ofInt (r.data.size : Int)).toInt < r.pos.toInt := Int64.lt_iff_toInt_lt.mp hc
          omega
        have hremInt : (Int64.ofInt (r.data.size : Int) - r.pos).toInt =
            (r.data.size : Int) - r.pos.toInt := by
          rw [i64_sub_toInt_of_range (by rw [hlenInt]; omega)
            (by rw [hlenInt]; unfold i64MaxInt at hsize; omega), hlenInt]
        have hngt : decide (n > Int64.ofInt (r.data.size : Int) - r.pos) = true :=
          decide_eq_true (Int64.lt_iff_toInt_lt.mpr (by omega))
        simp only [derefMut_some, result_bind_ok, hcond, Bool.false_eq_true, ↓reduceIte,
          sliceLen_eq hsize, hnotpgt, hngt, result_pure]
  refine ⟨hrb_eof, ?_, hrbs_eof, ?_, ⟨by decide, by decide, by decide⟩⟩
  · intro r hsize
    by_cases hok : 0 ≤ r.pos.toInt ∧ r.pos.toInt < (r.data.size : Int)
    · have hv : validReader r := ⟨hsize, hok.1, by omega⟩
      exact ⟨_, Error.None, { r with pos := r.pos + (1 : I64) }, read_byte_some_lt hv hok.2⟩
    · exact ⟨0, Error.Unexpected_EOF, r, hrb_eof r hsize (by omega)⟩
  · intro r n hsize
    by_cases hok : 0 ≤ r.pos.toInt ∧ 0 ≤ n.toInt ∧ r.pos.toInt + n.toInt ≤ (r.data.size : Int)
    · have hv : validReader r := ⟨hsize, hok.1, by omega⟩
      obtain ⟨s, r', h, _⟩ := (read_bytes_exact_and_bounds r hv n).2.2.1 hok.2.1 hok.2.2
      exact ⟨s, Error.None, r', h⟩
    · exact ⟨#[], Error.Unexpected_EOF, r, hrbs_eof r n hsize (by omega)⟩

/-- Theorem 6: `write_byte` and `write_bytes` append exact bytes and trap on `none`. -/
theorem write_byte_and_bytes_exact (buf data : OdinSlice U8) (b : U8) :
    write_byte none b = Result.ub "nil pointer dereference" ∧
    write_byte (some buf) b = Result.ok (some (buf.push b)) ∧
    write_bytes none data = Result.ub "nil pointer dereference" ∧
    write_bytes (some buf) data = Result.ok (some (buf ++ data)) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ### Part 2: Unsigned 32-bit LEB128 (`write_uleb32` ↔ `read_uleb32`) -/

private theorem u32_shr7_5_zero (v : U32) :
    (((((v >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) = (0 : U32) := by
  apply UInt32.toNat_inj.mp
  have hlt : v.toNat < 2 ^ 32 := UInt32.toNat_lt v
  rw [u32_shr7_toNat, u32_shr7_toNat, u32_shr7_toNat, u32_shr7_toNat, u32_shr7_toNat]
  change ((((v.toNat / 128) / 128) / 128) / 128) / 128 = 0
  omega

private abbrev writeUleb32Cond : ((Option (OdinSlice U8)) × U32) → Result Bool :=
  fun (__cst_88 : (Option (OdinSlice U8)) × U32) => do
    let (__cst_88_buf, __cst_88_v) := __cst_88
    let _buf : Option (OdinSlice U8) := __cst_88_buf
    let _v : U32 := __cst_88_v
    pure true

private abbrev writeUleb32Body :
    ((Option (OdinSlice U8)) × U32) → Result (LoopStep ((Option (OdinSlice U8)) × U32) (Option (OdinSlice U8))) :=
  fun (__bst_89 : (Option (OdinSlice U8)) × U32) => do
    let (__bst_89_buf, __bst_89_v) := __bst_89
    let mut buf : Option (OdinSlice U8) := __bst_89_buf
    let mut v : U32 := __bst_89_v
    let __init_90 : U8 := u32ToU8 (v &&& (127 : U32))
    let mut b : U8 := __init_90
    let __asgn_91 : U32 := (7 : U32)
    let __upd_92 : U32 := (← u32Shr v __asgn_91)
    v := __upd_92
    if v != (0 : U32) then do
      let __asgn_93 : U8 := (128 : U8)
      let __upd_94 : U8 := b ||| __asgn_93
      b := __upd_94
    let __appv_95 : U8 := b
    let __appd_96 : OdinSlice U8 := (← derefMut buf)
    buf := some (__appd_96.push __appv_95)
    if v == (0 : U32) then do
      return LoopStep.brk (buf, v)
    return LoopStep.cont (buf, v)

private theorem write_uleb32_loop :
    ∀ (k fuel : Nat) (buf : OdinSlice U8) (v : U32),
      k ≤ fuel →
      v.toNat < 2 ^ (7 * k) →
      1 ≤ k →
      whileLoop fuel writeUleb32Cond writeUleb32Body (some buf, v) =
      Result.ok (LoopOut.done (some (buf ++ (encodeUleb32Aux k v).toArray), (0 : U32)))
  | 0, _, _, _, _, _, hk => by omega
  | k + 1, fuel, buf, v, hkf, hv, _ => by
    cases fuel with
    | zero => omega
    | succ f =>
      unfold whileLoop
      dsimp only [writeUleb32Cond, writeUleb32Body]
      have hshr7 : u32Shr v (7 : U32) = Result.ok (v >>> (7 : U32)) := u32Shr_ok (by decide)
      simp only [result_pure, result_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hshr7, derefMut_some]
      unfold encodeUleb32Aux
      by_cases h0 : (v >>> (7 : U32)) == (0 : U32)
      · have hne : ((v >>> (7 : U32)) != (0 : U32)) = false := by simp [bne, h0]
        have heq0 : (v >>> (7 : U32)) = (0 : U32) := beq_iff_eq.mp h0
        simp only [h0, hne, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
        rw [heq0, array_append_singleton_toArray]
      · have hne : ((v >>> (7 : U32)) != (0 : U32)) = true := by simp [bne, h0]
        have hpos : (v >>> (7 : U32)).toNat < 2 ^ (7 * k) := by
          rw [u32_shr7_toNat]
          have hpow := pow7_succ k
          omega
        have hk1 : 1 ≤ k := by
          by_cases hk0 : k = 0
          · subst hk0
            have h1 : (v >>> (7 : U32)).toNat = 0 := by omega
            have hzero : (v >>> (7 : U32)) = (0 : U32) := UInt32.toNat_inj.mp h1
            exact absurd (beq_iff_eq.mpr hzero) h0
          · omega
        simp only [h0, hne, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
        rw [write_uleb32_loop k f (buf.push (u32ToU8 (v &&& (127 : U32)) ||| (128 : U8)))
          (v >>> (7 : U32)) (by omega) hpos hk1]
        rw [array_push_append_toArray]

private theorem encodeUleb32Aux_len_and_framing :
    ∀ (k : Nat) (v : U32),
      1 ≤ k → v.toNat < 2 ^ (7 * k) →
      1 ≤ (encodeUleb32Aux k v).length ∧
      (encodeUleb32Aux k v).length ≤ k ∧
      hasLebFraming (encodeUleb32Aux k v).toArray
  | 0, _, hk, _ => by omega
  | k + 1, v, _, hv => by
    unfold encodeUleb32Aux
    by_cases h0 : (v >>> (7 : U32)) == (0 : U32)
    · simp only [h0, ↓reduceIte]
      have hblt : (u32ToU8 (v &&& (127 : U32))).toNat < 128 := by
        rw [u32ToU8, UInt32.toNat_toUInt8, UInt32.toNat_and]
        have h127 : (127 : U32).toNat = 127 := rfl
        rw [h127]; have : v.toNat &&& 127 ≤ 127 := Nat.and_le_right; omega
      refine ⟨by simp, by simp, by simp, ?_⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.size_toArray, List.length_singleton, Nat.lt_irrefl, ↓reduceIte,
        List.getElem_toArray, List.getElem_cons_zero]
      exact u8_and_128_eq_zero_of_lt _ hblt
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hpos : (v >>> (7 : U32)).toNat < 2 ^ (7 * k) := by
        rw [u32_shr7_toNat]; have hpow := pow7_succ k; omega
      have hk1 : 1 ≤ k := by
        by_cases hk0 : k = 0
        · subst hk0
          have h1 : (v >>> (7 : U32)).toNat = 0 := by omega
          have : (v >>> (7 : U32)) = (0 : U32) := UInt32.toNat_inj.mp h1
          exact absurd (beq_iff_eq.mpr this) h0
        · omega
      obtain ⟨hge, hle, hsz, hfr⟩ := encodeUleb32Aux_len_and_framing k (v >>> (7 : U32)) hk1 hpos
      refine ⟨by simp, by simp; omega, by simp, ?_⟩
      intro i hi
      cases i with
      | zero =>
        simp only [List.size_toArray, List.length_cons] at hi ⊢
        simp only [show 0 + 1 < (encodeUleb32Aux k (v >>> (7 : U32))).length + 1 by omega, ↓reduceIte,
          List.getElem_toArray, List.getElem_cons_zero]
        exact u8_or_128_and_128_ne_zero _
      | succ j =>
        simp only [List.size_toArray, List.length_cons] at hi ⊢
        have hj : j < (encodeUleb32Aux k (v >>> (7 : U32))).toArray.size := by simp; omega
        have hsub := hfr j hj
        simp only [List.size_toArray, List.getElem_toArray, List.getElem_cons_succ] at hsub ⊢
        simpa [Nat.add_lt_add_iff_right] using hsub

private theorem encodeUleb32_size_eq_spec (v : U32) :
    (encodeUleb32 v).size = uleb32LenSpec v := by
  unfold encodeUleb32 uleb32LenSpec
  have hbeq : ∀ (x : U32), ((x >>> (7 : U32)) == (0 : U32)) = true ↔ x.toNat < 128 := fun x => by
    rw [beq_iff_eq]
    constructor
    · intro h; have := congrArg UInt32.toNat h; rw [u32_shr7_toNat] at this; change x.toNat / 128 = 0 at this; omega
    · intro h; apply UInt32.toNat_inj.mp; rw [u32_shr7_toNat]; change x.toNat / 128 = 0; omega
  have hstep : ∀ k (x : U32), (encodeUleb32Aux (k + 1) x).length =
      if (x >>> (7 : U32)) == (0 : U32) then 1 else 1 + (encodeUleb32Aux k (x >>> (7 : U32))).length := by
    intro k x; rw [encodeUleb32Aux]; by_cases h : (x >>> (7 : U32)) == (0 : U32) <;> simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_singleton, List.length_cons, List.length_nil, Nat.add_comm]
  rw [List.size_toArray, hstep 4 v]
  by_cases h1 : v.toNat < 2 ^ 7
  · have c1 : ((v >>> (7 : U32)) == (0 : U32)) = true := (hbeq v).mpr (by omega)
    simp [h1, c1]
  · have c1 : ((v >>> (7 : U32)) == (0 : U32)) = false := Bool.eq_false_iff.mpr (fun hc => h1 ((hbeq v).mp hc))
    simp only [h1, c1, Bool.false_eq_true, ↓reduceIte]
    rw [hstep 3 (v >>> (7 : U32))]
    by_cases h2 : v.toNat < 2 ^ 14
    · have c2 : (((v >>> (7 : U32)) >>> (7 : U32)) == (0 : U32)) = true :=
        (hbeq _).mpr (by rw [u32_shr7_toNat]; omega)
      simp [h2, c2]
    · have c2 : (((v >>> (7 : U32)) >>> (7 : U32)) == (0 : U32)) = false :=
        Bool.eq_false_iff.mpr (fun hc => by have := (hbeq _).mp hc; rw [u32_shr7_toNat] at this; omega)
      simp only [h2, c2, Bool.false_eq_true, ↓reduceIte]
      rw [hstep 2 ((v >>> (7 : U32)) >>> (7 : U32))]
      by_cases h3 : v.toNat < 2 ^ 21
      · have c3 : ((((v >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) == (0 : U32)) = true :=
          (hbeq _).mpr (by rw [u32_shr7_toNat, u32_shr7_toNat]; omega)
        simp [h3, c3]
      · have c3 : ((((v >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) == (0 : U32)) = false :=
          Bool.eq_false_iff.mpr (fun hc => by have := (hbeq _).mp hc; rw [u32_shr7_toNat, u32_shr7_toNat] at this; omega)
        simp only [h3, c3, Bool.false_eq_true, ↓reduceIte]
        rw [hstep 1 (((v >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32))]
        by_cases h4 : v.toNat < 2 ^ 28
        · have c4 : (((((v >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) == (0 : U32)) = true :=
            (hbeq _).mpr (by rw [u32_shr7_toNat, u32_shr7_toNat, u32_shr7_toNat]; omega)
          simp [h4, c4]
        · have c4 : (((((v >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) == (0 : U32)) = false :=
            Bool.eq_false_iff.mpr (fun hc => by have := (hbeq _).mp hc; rw [u32_shr7_toNat, u32_shr7_toNat, u32_shr7_toNat] at this; omega)
          simp only [h4, c4, Bool.false_eq_true, ↓reduceIte]
          rw [hstep 0 ((((v >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32))]
          have c5 : ((((((v >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) >>> (7 : U32)) == (0 : U32)) = true :=
            beq_iff_eq.mpr (u32_shr7_5_zero v)
          simp [c5]

/-- Theorem 7: `write_uleb32` emits the exact canonical `encodeUleb32 v` for all `v : U32`
    with `fuel ≥ 5`, length in `[1, 5]` matching `uleb32LenSpec v`, and valid LEB128 framing. -/
theorem write_uleb32_exact_and_len (fuel : Nat) (hfuel : 5 ≤ fuel) (buf : OdinSlice U8) (v : U32) :
    write_uleb32 fuel (some buf) v = Result.ok (some (buf ++ encodeUleb32 v)) ∧
    1 ≤ (encodeUleb32 v).size ∧
    (encodeUleb32 v).size ≤ 5 ∧
    (encodeUleb32 v).size = uleb32LenSpec v ∧
    hasLebFraming (encodeUleb32 v) := by
  have hv : v.toNat < 2 ^ (7 * 5) := by
    have := UInt32.toNat_lt v
    have : 2 ^ 32 < 2 ^ 35 := by decide
    omega
  obtain ⟨hge, hle, hfr⟩ := encodeUleb32Aux_len_and_framing 5 v (by omega) hv
  refine ⟨?_, by simp [encodeUleb32]; omega, by simp [encodeUleb32]; omega,
    encodeUleb32_size_eq_spec v, hfr⟩
  unfold write_uleb32 encodeUleb32
  have hlp := write_uleb32_loop 5 fuel buf v hfuel hv (by omega)
  dsimp only
  rw [show whileLoop fuel _ _ (some buf, v) = Result.ok (LoopOut.done (some (buf ++ (encodeUleb32Aux 5 v).toArray), (0 : U32))) from hlp]
  rfl

private theorem u32_or_chunk_testBit (acc v : U32) (i : Nat) (hi : i < 5)
    (hacc : ∀ j < 32, acc.toNat.testBit j = (decide (j < 7 * i) && v.toNat.testBit j))
    (j : Nat) (hj : j < 32) :
    (acc ||| (u8ToU32 (u32ToU8 ((v >>> UInt32.ofNat (7 * i)) &&& (127 : U32))) <<< UInt32.ofNat (7 * i))).toNat.testBit j =
      (decide (j < 7 * (i + 1)) && v.toNat.testBit j) := by
  have hsh : (UInt32.ofNat (7 * i)).toNat = 7 * i := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hsh32 : (7 * i) % 32 = 7 * i := Nat.mod_eq_of_lt (by omega)
  have hchunk : (u8ToU32 (u32ToU8 ((v >>> UInt32.ofNat (7 * i)) &&& (127 : U32)))).toNat =
      (v.toNat >>> (7 * i)) % 2 ^ 7 := by
    change (((v.toNat >>> ((UInt32.ofNat (7 * i)).toNat % 32)) &&& 127) % 256) = _
    rw [hsh, hsh32]
    have h127 : (v.toNat >>> (7 * i)) &&& 127 = (v.toNat >>> (7 * i)) % 2 ^ 7 := by
      have : (127 : Nat) = 2 ^ 7 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
    rw [h127]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  rw [UInt32.toNat_or, Nat.testBit_or, hacc j hj, UInt32.toNat_shiftLeft, hsh, hsh32, hchunk,
      Nat.testBit_mod_two_pow, show decide (j < 32) = true from decide_eq_true hj, Bool.true_and,
      Nat.testBit_shiftLeft]
  by_cases hlt1 : j < 7 * i
  · simp [hlt1, show ¬ (7 * i ≤ j) by omega, show j < 7 * (i + 1) by omega]
  · have hge : 7 * i ≤ j := by omega
    simp only [hlt1, decide_false, Bool.false_and, Bool.false_or, hge, decide_true, Bool.true_and,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have hadd : 7 * i + (j - 7 * i) = j := by omega
    rw [hadd]
    by_cases hlt2 : j < 7 * (i + 1)
    · simp [hlt2, show j - 7 * i < 7 by omega]
    · simp [hlt2, show ¬ (j - 7 * i < 7) by omega]

private theorem u32_shr_add (v : U32) (a b : Nat) (ha : a + b < 32) :
    (v >>> UInt32.ofNat a) >>> UInt32.ofNat b = v >>> UInt32.ofNat (a + b) := by
  apply UInt32.toNat_inj.mp
  have ha1 : (UInt32.ofNat a).toNat = a := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hb1 : (UInt32.ofNat b).toNat = b := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hab1 : (UInt32.ofNat (a + b)).toNat = a + b := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  simp only [UInt32.toNat_shiftRight, ha1, hb1, hab1, Nat.mod_eq_of_lt (by omega : a < 32),
    Nat.mod_eq_of_lt (by omega : b < 32), Nat.mod_eq_of_lt (by omega : a + b < 32)]
  rw [Nat.shiftRight_add]

private abbrev readUleb32Body :
    I64 → (Option Reader × U32 × U32) → Result (LoopStep (Option Reader × U32 × U32) ((U32 × Error) × Option Reader)) :=
  fun (i : I64) (__bst_14 : Option Reader × U32 × U32) => do
    let (__bst_14_r, __bst_14_result, __bst_14_shift) := __bst_14
    let mut r : Option Reader := __bst_14_r
    let mut result : U32 := __bst_14_result
    let mut shift : U32 := __bst_14_shift
    let __mcall_15 := (← read_byte r)
    r := __mcall_15.2
    let __tup_16 := __mcall_15.1
    let mut b : U8 := __tup_16.1
    let mut err : Error := __tup_16.2
    if err != Error.None then do
      return LoopStep.ret (((0 : U32), err), r)
    if (i == (4 : I64)) && ((b &&& (240 : U8)) != (0 : U8)) then do
      return LoopStep.ret (((0 : U32), Error.LEB_Overflow), r)
    let __asgn_17 : U32 := (← u32Shl (u8ToU32 (b &&& (127 : U8))) shift)
    let __upd_18 : U32 := result ||| __asgn_17
    result := __upd_18
    if (b &&& (128 : U8)) == (0 : U8) then do
      return LoopStep.ret ((result, Error.None), r)
    let __asgn_19 : U32 := (7 : U32)
    let __upd_20 : U32 := shift + __asgn_19
    shift := __upd_20
    return LoopStep.cont (r, result, shift)

private theorem read_uleb32_roundtrip_aux :
    ∀ (rem i : Nat) (pre suf : OdinSlice U8) (v acc : U32),
      i + rem = 5 →
      1 ≤ rem →
      let tail := (encodeUleb32Aux rem (v >>> UInt32.ofNat (7 * i))).toArray
      let data := pre ++ tail ++ suf
      (data.size : Int) ≤ i64MaxInt →
      (∀ j < 32, acc.toNat.testBit j = (decide (j < 7 * i) && v.toNat.testBit j)) →
      rangeLoopNat (i : Int) rem
        (some { data := data, pos := Int64.ofInt (pre.size : Int) }, acc, UInt32.ofNat (7 * i))
        readUleb32Body =
      Result.ok (LoopOut.ret ((v, Error.None),
        some { data := data, pos := Int64.ofInt ((pre.size + tail.size : Nat) : Int) }))
  | 0, _, _, _, _, _, _, hrem, _, _ => by omega
  | rem + 1, i, pre, suf, v, acc, hsum, _, hsize, hacc => by
    let tail := (encodeUleb32Aux (rem + 1) (v >>> UInt32.ofNat (7 * i))).toArray
    let data := pre ++ tail ++ suf
    change rangeLoopNat (i : Int) (rem + 1) (some (Reader.mk data (Int64.ofInt (pre.size : Int))), acc, UInt32.ofNat (7 * i)) readUleb32Body = Result.ok (LoopOut.ret ((v, Error.None), some (Reader.mk data (Int64.ofInt ((pre.size + tail.size : Nat) : Int)))))
    unfold rangeLoopNat readUleb32Body
    let vr : U32 := v >>> UInt32.ofNat (7 * i)
    have hvr_lt : vr.toNat < 2 ^ (7 * (rem + 1)) := by
      have hsh : (UInt32.ofNat (7 * i)).toNat = 7 * i := by
        rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hvlt : v.toNat < 2 ^ 32 := UInt32.toNat_lt v
      have : vr.toNat = v.toNat / 2 ^ (7 * i) := by
        change (v >>> UInt32.ofNat (7 * i)).toNat = _
        rw [UInt32.toNat_shiftRight, hsh, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
      rw [this, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      have hpow : 2 ^ (7 * (rem + 1)) * 2 ^ (7 * i) = 2 ^ 35 := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow]
      have : 2 ^ 32 < 2 ^ 35 := by decide
      omega
    have htail_pos : 1 ≤ tail.size := by
      have := (encodeUleb32Aux_len_and_framing (rem + 1) vr (by omega) hvr_lt).1
      simpa [tail, vr] using this
    have hsize_d : (data.size : Int) ≤ i64MaxInt := hsize
    have hposInt : (Int64.ofInt (pre.size : Int)).toInt = (pre.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by
        have : pre.size ≤ data.size := by simp [data]
        unfold i64MaxInt at hsize_d; omega)
    have hv_r : validReader { data := data, pos := Int64.ofInt (pre.size : Int) } :=
      ⟨hsize_d, by show 0 ≤ (Int64.ofInt (pre.size : Int)).toInt; rw [hposInt]; omega,
        by show (Int64.ofInt (pre.size : Int)).toInt ≤ (data.size : Int)
           rw [hposInt]; have : pre.size ≤ data.size := by simp [data]
           omega⟩
    have hlt_r : (Int64.ofInt (pre.size : Int)).toInt < (data.size : Int) := by
      rw [hposInt]; simp only [data, Array.size_append]; omega
    have hrb := read_byte_some_lt hv_r hlt_r
    have hidx0 : (Int64.ofInt (pre.size : Int)).toInt.toNat = pre.size := by rw [hposInt]; omega
    have hbyte_eq : data[(Int64.ofInt (pre.size : Int)).toInt.toNat]'(by omega) =
        tail[0]'(by omega) := by
      simp only [hidx0]; exact array_getElem_middle pre tail suf 0 (by omega)
    rw [hbyte_eq] at hrb
    have hshl : ∀ (x : U8), u32Shl (u8ToU32 x) (UInt32.ofNat (7 * i)) =
        Result.ok (u8ToU32 x <<< UInt32.ofNat (7 * i)) := fun x =>
      u32Shl_ok (by rw [UInt32.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hpos1 : Int64.ofInt (pre.size : Int) + (1 : I64) = Int64.ofInt ((pre.size + 1 : Nat) : Int) := by
      apply Int64.toInt_inj.mp
      have h1 : (1 : I64).toInt = 1 := by decide
      have hdsz : data.size = pre.size + tail.size + suf.size := by simp only [data, Array.size_append]
      have hlt_max : (pre.size : Int) + 1 < 2 ^ 63 := by unfold i64MaxInt at hsize_d; omega
      rw [i64_add_toInt_of_range (by rw [hposInt, h1]; omega) (by rw [hposInt, h1]; omega),
          hposInt, h1, i64_ofInt_toInt_of_range (by omega) (by omega)]
      omega
    have hb0_lt : (u32ToU8 (vr &&& (127 : U32))).toNat < 128 := by
      rw [u32ToU8, UInt32.toNat_toUInt8, UInt32.toNat_and]
      have h127 : (127 : U32).toNat = 127 := rfl
      rw [h127]; have := Nat.and_le_right (n := vr.toNat) (m := 127); omega
    by_cases h0 : (vr >>> (7 : U32)) == (0 : U32)
    · have htail_eq : tail = #[u32ToU8 (vr &&& (127 : U32))] := by
        change (encodeUleb32Aux (rem + 1) vr).toArray = _; rw [encodeUleb32Aux]; simp only [h0, ↓reduceIte]
      have ht0 : tail[0]'(by omega) = u32ToU8 (vr &&& (127 : U32)) := by simp [htail_eq]
      have htail_sz : tail.size = 1 := by simp [htail_eq]
      have hnotov : ((Int64.ofInt (i : Int) == (4 : I64)) &&
          ((tail[0]'(by omega) &&& (240 : U8)) != (0 : U8))) = false := by
        by_cases hi4 : i = 4
        · subst hi4
          rw [ht0]
          have hvr16 : vr.toNat < 16 := by
            have hsh : (UInt32.ofNat (7 * 4)).toNat = 28 := rfl
            have : vr.toNat = v.toNat / 2 ^ 28 := by
              change (v >>> UInt32.ofNat (7 * 4)).toNat = _
              rw [UInt32.toNat_shiftRight, hsh, Nat.mod_eq_of_lt (by decide), Nat.shiftRight_eq_div_pow]
            have hvlt : v.toNat < 2 ^ 32 := UInt32.toNat_lt v
            omega
          have hband : (u32ToU8 (vr &&& (127 : U32)) &&& (240 : U8)) = (0 : U8) := by
            apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro bit
            rw [UInt8.toNat_and, Nat.testBit_and]
            have h0bit : (0 : U8).toNat.testBit bit = false := by simp
            rw [h0bit]
            by_cases hbit : bit < 4
            · have : (240 : U8).toNat.testBit bit = false := by
                rcases bit with _ | _ | _ | _ | k <;> first | rfl | omega
              rw [this, Bool.and_false]
            · have hlt16 : (u32ToU8 (vr &&& (127 : U32))).toNat < 16 := by
                rw [u32ToU8, UInt32.toNat_toUInt8, UInt32.toNat_and]
                have : vr.toNat &&& (127 : U32).toNat ≤ vr.toNat := Nat.and_le_left
                omega
              have : (u32ToU8 (vr &&& (127 : U32))).toNat.testBit bit = false := by
                apply Nat.testBit_lt_two_pow
                have : 2 ^ 4 ≤ 2 ^ bit := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              rw [this, Bool.false_and]
          simp [hband]
        · have : (Int64.ofInt (i : Int) == (4 : I64)) = false := by
            apply beq_false_of_ne; intro hc
            have := congrArg Int64.toInt hc
            rw [i64_ofInt_toInt_of_range (by omega) (by omega)] at this
            have h4 : (4 : I64).toInt = 4 := by decide
            omega
          simp [this]
      have hterm : ((tail[0]'(by omega) &&& (128 : U8)) == (0 : U8)) = true := by
        rw [ht0]; exact beq_iff_eq.mpr (u8_and_128_eq_zero_of_lt _ hb0_lt)
      have hmask : (tail[0]'(by omega) &&& (127 : U8)) = u32ToU8 (vr &&& (127 : U32)) := by
        rw [ht0]; apply UInt8.toNat_inj.mp; rw [UInt8.toNat_and]
        have : (127 : U8).toNat = 2 ^ 7 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hb0_lt
      have hres_eq : (acc ||| (u8ToU32 (tail[0]'(by omega) &&& (127 : U8)) <<< UInt32.ofNat (7 * i))) = v := by
        rw [hmask]; apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro j
        by_cases hj : j < 32
        · rw [u32_or_chunk_testBit acc v i (by omega) hacc j hj]
          by_cases hjlt : j < 7 * (i + 1)
          · simp [hjlt]
          · simp only [hjlt, decide_false, Bool.false_and]
            have hvr0 : vr.toNat < 128 := by
              have := congrArg UInt32.toNat (beq_iff_eq.mp h0)
              rw [u32_shr7_toNat] at this; change vr.toNat / 128 = 0 at this; omega
            have hsh : (UInt32.ofNat (7 * i)).toNat = 7 * i := by
              rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            have hvlt : v.toNat < 2 ^ (7 * (i + 1)) := by
              have hvr_div : vr.toNat = v.toNat / 2 ^ (7 * i) := by
                change (v >>> UInt32.ofNat (7 * i)).toNat = _
                rw [UInt32.toNat_shiftRight, hsh, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
              rw [hvr_div, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)] at hvr0
              rw [pow7_succ i]; exact hvr0
            symm; apply Nat.testBit_lt_two_pow
            have : 2 ^ (7 * (i + 1)) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        · have h1 : (acc ||| (u8ToU32 (u32ToU8 (vr &&& (127 : U32))) <<< UInt32.ofNat (7 * i))).toNat < 2 ^ 32 :=
            UInt32.toNat_lt _
          have h2 : v.toNat < 2 ^ 32 := UInt32.toNat_lt v
          have hp : 2 ^ 32 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hnotov, hshl, hterm, result_pure, hres_eq, hpos1, htail_sz]
    · have hi_lt4 : i < 4 := by
        by_cases hlt4 : i < 4
        · exact hlt4
        · exfalso
          have hi4 : i = 4 := by omega
          subst hi4
          have hvr16 : vr.toNat < 16 := by
            have hsh : (UInt32.ofNat (7 * 4)).toNat = 28 := rfl
            have : vr.toNat = v.toNat / 2 ^ 28 := by
              change (v >>> UInt32.ofNat (7 * 4)).toNat = _
              rw [UInt32.toNat_shiftRight, hsh, Nat.mod_eq_of_lt (by decide), Nat.shiftRight_eq_div_pow]
            have hvlt : v.toNat < 2 ^ 32 := UInt32.toNat_lt v
            omega
          have hzero : vr >>> (7 : U32) = (0 : U32) := by
            apply UInt32.toNat_inj.mp; rw [u32_shr7_toNat]; change vr.toNat / 128 = 0; omega
          exact absurd (beq_iff_eq.mpr hzero) h0
      have hrem1 : 1 ≤ rem := by omega
      let b0 : U8 := u32ToU8 (vr &&& (127 : U32))
      let rest := (encodeUleb32Aux rem (vr >>> (7 : U32))).toArray
      have htail_eq : tail = #[b0 ||| (128 : U8)] ++ rest := by
        change (encodeUleb32Aux (rem + 1) vr).toArray = _; rw [encodeUleb32Aux]; simp only [h0, Bool.false_eq_true, ↓reduceIte]
        apply Array.toList_inj.mp; simp [rest, b0]
      have ht0 : tail[0]'(by omega) = b0 ||| (128 : U8) := by
        simp [htail_eq]
      have hnot4 : (Int64.ofInt (i : Int) == (4 : I64)) = false := by
        apply beq_false_of_ne; intro hc
        have := congrArg Int64.toInt hc
        rw [i64_ofInt_toInt_of_range (by omega) (by omega)] at this
        have h4 : (4 : I64).toInt = 4 := by decide
        omega
      have hcont : ((tail[0]'(by omega) &&& (128 : U8)) == (0 : U8)) = false := by
        rw [ht0]; exact beq_false_of_ne (u8_or_128_and_128_ne_zero b0)
      have hmask : (tail[0]'(by omega) &&& (127 : U8)) = b0 := by
        rw [ht0]; exact u8_or_128_and_127 b0 hb0_lt
      have hsh7 : UInt32.ofNat (7 * i) + (7 : U32) = UInt32.ofNat (7 * (i + 1)) := by
        apply UInt32.toNat_inj.mp
        simp [UInt32.toNat_add, UInt32.toNat_ofNat']; omega
      have hvr_next : vr >>> (7 : U32) = v >>> UInt32.ofNat (7 * (i + 1)) := by
        change (v >>> UInt32.ofNat (7 * i)) >>> (7 : U32) = _
        have h7 : (7 : U32) = UInt32.ofNat 7 := rfl
        rw [h7, u32_shr_add v (7 * i) 7 (by omega)]; congr 1
      have hdata_eq : pre ++ tail ++ suf = (pre.push (b0 ||| (128 : U8))) ++
          (encodeUleb32Aux rem (v >>> UInt32.ofNat (7 * (i + 1)))).toArray ++ suf := by
        rw [htail_eq, ← hvr_next]; apply Array.toList_inj.mp; simp [Array.toList_push, List.append_assoc, rest]
      have hpre_sz : (pre.push (b0 ||| (128 : U8))).size = pre.size + 1 := by simp
      have htail_sz : tail.size = 1 + (encodeUleb32Aux rem (v >>> UInt32.ofNat (7 * (i + 1)))).toArray.size := by
        rw [htail_eq, ← hvr_next]; simp only [Array.size_append, List.size_toArray, List.length_singleton, rest]
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hnot4, Bool.false_and, hshl, hcont, hmask, hsh7, hpos1,
        result_pure]
      have hih := read_uleb32_roundtrip_aux rem (i + 1) (pre.push (b0 ||| (128 : U8))) suf v
        (acc ||| (u8ToU32 b0 <<< UInt32.ofNat (7 * i))) (by omega) hrem1
        (by rw [← hdata_eq]; exact hsize)
        (fun j hj => u32_or_chunk_testBit acc v i (by omega) hacc j hj)
      rw [show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega]
      rw [hpre_sz] at hih
      change rangeLoopNat _ _ (some (Reader.mk (pre ++ tail ++ suf) _), _, _) _ = Result.ok (LoopOut.ret (_, some (Reader.mk (pre ++ tail ++ suf) _)))
      rw [hdata_eq, htail_sz, ← Nat.add_assoc]
      exact hih

/-- Theorem 8 (Exact Universal Round-Trip Bijection for `u32` LEB128):
    For ALL `v : U32` and arbitrary surrounding bytes `pre`, `suf`,
    `write_uleb32` followed by `read_uleb32` recovers `v` with `.None`
    and advances cursor to exact `pre.size + (encodeUleb32 v).size`. -/
theorem read_uleb32_write_uleb32_roundtrip (fuel : Nat) (hfuel : 5 ≤ fuel)
    (pre suf : OdinSlice U8) (v : U32)
    (hsize : ((pre ++ encodeUleb32 v ++ suf).size : Int) ≤ i64MaxInt) :
    ∃ buf : OdinSlice U8,
      write_uleb32 fuel (some pre) v = Result.ok (some buf) ∧
      buf = pre ++ encodeUleb32 v ∧
      read_uleb32 (some { data := buf ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
        Result.ok ((v, Error.None),
          some { data := buf ++ suf, pos := Int64.ofInt ((pre.size + (encodeUleb32 v).size : Nat) : Int) }) := by
  have hw := (write_uleb32_exact_and_len fuel hfuel pre v).1
  refine ⟨pre ++ encodeUleb32 v, hw, rfl, ?_⟩
  unfold read_uleb32 rangeLoop
  have h05 : (0 : I64).toInt < (5 : I64).toInt := by decide
  have hdiff : ((5 : I64).toInt - (0 : I64).toInt).toNat = 5 := by decide
  have h0i : (0 : I64).toInt = (0 : Int) := by decide
  simp only [h05, ↓reduceIte, hdiff]
  rw [h0i]
  have hshr0 : v >>> UInt32.ofNat (7 * 0) = v := by
    apply UInt32.toNat_inj.mp; simp [UInt32.toNat_shiftRight]
  have hacc0 : ∀ j < 32, (0 : U32).toNat.testBit j = (decide (j < 7 * 0) && v.toNat.testBit j) := by
    intro j _; simp
  have haux := read_uleb32_roundtrip_aux 5 0 pre suf v (0 : U32) rfl (by omega)
    (by simpa [encodeUleb32, hshr0] using hsize) hacc0
  have haux' : rangeLoopNat (0 : Int) 5
      (some { data := pre ++ encodeUleb32 v ++ suf, pos := Int64.ofInt (pre.size : Int) }, (0 : U32), (0 : U32))
      readUleb32Body =
      Result.ok (LoopOut.ret ((v, Error.None),
        some { data := pre ++ encodeUleb32 v ++ suf,
               pos := Int64.ofInt ((pre.size + (encodeUleb32 v).size : Nat) : Int) })) := by
    simpa [encodeUleb32, hshr0] using haux
  rw [haux']; rfl

private theorem read_uleb32_loop_ub_free :
    ∀ (rem i : Nat) (r : Reader) (acc : U32),
      i + rem = 5 →
      validReader r →
      ∃ out : LoopOut (Option Reader × U32 × U32) ((U32 × Error) × Option Reader),
        rangeLoopNat (i : Int) rem (some r, acc, UInt32.ofNat (7 * i)) readUleb32Body = Result.ok out ∧
        (match out with
         | .ret ((_, _), ro) => ∃ r', ro = some r' ∧ validReader r'
         | .done (ro, _, _) => ∃ r', ro = some r' ∧ validReader r')
  | 0, _, r, acc, _, hv => ⟨LoopOut.done (some r, acc, _), rfl, r, rfl, hv⟩
  | rem + 1, i, r, acc, hsum, hv => by
    unfold rangeLoopNat readUleb32Body
    by_cases hlt : r.pos.toInt < (r.data.size : Int)
    · obtain ⟨b, r', hrb, hv', _, _, _⟩ := (read_byte_exact_and_eof r hv).2.1 hlt
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hov : ((Int64.ofInt (i : Int) == (4 : I64)) && ((b &&& (240 : U8)) != (0 : U8))) = true
      · simp only [hov, ↓reduceIte, result_pure]; exact ⟨_, rfl, r', rfl, hv'⟩
      · simp only [hov, Bool.false_eq_true, ↓reduceIte]
        have hshl : u32Shl (u8ToU32 (b &&& (127 : U8))) (UInt32.ofNat (7 * i)) =
            Result.ok (u8ToU32 (b &&& (127 : U8)) <<< UInt32.ofNat (7 * i)) :=
          u32Shl_ok (by rw [UInt32.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        simp only [hshl, result_bind_ok]
        by_cases hterm : ((b &&& (128 : U8)) == (0 : U8)) = true
        · simp only [hterm, ↓reduceIte, result_pure]; exact ⟨_, rfl, r', rfl, hv'⟩
        · simp only [hterm, Bool.false_eq_true, ↓reduceIte, result_pure]
          have hsh7 : UInt32.ofNat (7 * i) + (7 : U32) = UInt32.ofNat (7 * (i + 1)) := by
            apply UInt32.toNat_inj.mp
            simp [UInt32.toNat_add, UInt32.toNat_ofNat']; omega
          rw [hsh7, show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega]
          exact read_uleb32_loop_ub_free rem (i + 1) r' _ (by omega) hv'
    · have heof : r.pos.toInt = (r.data.size : Int) := by have ⟨_, _, hle⟩ := hv; omega
      dsimp only
      rw [read_byte_some_eof hv heof]
      simp only [result_bind_ok, show (Error.Unexpected_EOF != Error.None) = true from rfl,
        ↓reduceIte, result_pure]
      exact ⟨_, rfl, r, rfl, hv⟩

/-- Theorem 9: `read_uleb32` is universally UB-free on all valid readers, preserves `validReader`,
    and fails closed on EOF/truncated streams, overlong >5-byte streams, and 5th-byte overflow bits. -/
theorem read_uleb32_ub_free_and_fail_closed (r : Reader) (hv : validReader r) :
    (∃ v : U32, ∃ err : Error, ∃ r' : Reader,
      read_uleb32 (some r) = Result.ok ((v, err), some r') ∧ validReader r') ∧
    (read_uleb32 (some { data := #[], pos := (0 : I64) }) =
      Result.ok (((0 : U32), Error.Unexpected_EOF), some { data := #[], pos := (0 : I64) })) ∧
    (read_uleb32 (some { data := #[(128 : U8), (128 : U8)], pos := (0 : I64) }) =
      Result.ok (((0 : U32), Error.Unexpected_EOF), some { data := #[(128 : U8), (128 : U8)], pos := (2 : I64) })) ∧
    (∀ b0 b1 b2 b3 b4 : U8,
      (b0 &&& (128 : U8)) ≠ (0 : U8) →
      (b1 &&& (128 : U8)) ≠ (0 : U8) →
      (b2 &&& (128 : U8)) ≠ (0 : U8) →
      (b3 &&& (128 : U8)) ≠ (0 : U8) →
      (b4 &&& (240 : U8)) ≠ (0 : U8) →
      read_uleb32 (some { data := #[b0, b1, b2, b3, b4], pos := (0 : I64) }) =
        Result.ok (((0 : U32), Error.LEB_Overflow),
          some { data := #[b0, b1, b2, b3, b4], pos := (5 : I64) })) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · unfold read_uleb32 rangeLoop
    have h05 : (0 : I64).toInt < (5 : I64).toInt := by decide
    have hdiff : ((5 : I64).toInt - (0 : I64).toInt).toNat = 5 := by decide
    have h0i : (0 : I64).toInt = (0 : Int) := by decide
    simp only [h05, ↓reduceIte, hdiff]
    rw [h0i]
    obtain ⟨out, hout, hval⟩ := read_uleb32_loop_ub_free 5 0 r (0 : U32) rfl hv
    have hout' : rangeLoopNat (0 : Int) 5 (some r, (0 : U32), (0 : U32)) readUleb32Body = Result.ok out := hout
    rw [hout']
    cases out with
    | ret p =>
      obtain ⟨⟨v, err⟩, ro⟩ := p; obtain ⟨r', rfl, hv'⟩ := hval
      exact ⟨v, err, r', rfl, hv'⟩
    | done s =>
      obtain ⟨ro, _, _⟩ := s; obtain ⟨r', rfl, hv'⟩ := hval
      exact ⟨(0 : U32), Error.LEB_Overflow, r', rfl, hv'⟩
  · intro b0 b1 b2 b3 b4 h0 h1 h2 h3 h4
    let d : OdinSlice U8 := #[b0, b1, b2, b3, b4]
    have r0 : read_byte (some { data := d, pos := (0 : I64) }) = Result.ok ((b0, Error.None), some { data := d, pos := (1 : I64) }) :=
      read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have r1 : read_byte (some { data := d, pos := (1 : I64) }) = Result.ok ((b1, Error.None), some { data := d, pos := (2 : I64) }) :=
      read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have r2 : read_byte (some { data := d, pos := (2 : I64) }) = Result.ok ((b2, Error.None), some { data := d, pos := (3 : I64) }) :=
      read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have r3 : read_byte (some { data := d, pos := (3 : I64) }) = Result.ok ((b3, Error.None), some { data := d, pos := (4 : I64) }) :=
      read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have r4 : read_byte (some { data := d, pos := (4 : I64) }) = Result.ok ((b4, Error.None), some { data := d, pos := (5 : I64) }) :=
      read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have c0 : ((b0 &&& (128 : U8)) == (0 : U8)) = false := beq_false_of_ne h0
    have c1 : ((b1 &&& (128 : U8)) == (0 : U8)) = false := beq_false_of_ne h1
    have c2 : ((b2 &&& (128 : U8)) == (0 : U8)) = false := beq_false_of_ne h2
    have c3 : ((b3 &&& (128 : U8)) == (0 : U8)) = false := beq_false_of_ne h3
    have c4 : ((b4 &&& (240 : U8)) != (0 : U8)) = true := by simp [bne, beq_false_of_ne h4]
    have sh0 : u32Shl (u8ToU32 (b0 &&& (127 : U8))) (0 : U32) = Result.ok (u8ToU32 (b0 &&& (127 : U8)) <<< (0 : U32)) := u32Shl_ok (by decide)
    have sh1 : u32Shl (u8ToU32 (b1 &&& (127 : U8))) (7 : U32) = Result.ok (u8ToU32 (b1 &&& (127 : U8)) <<< (7 : U32)) := u32Shl_ok (by decide)
    have sh2 : u32Shl (u8ToU32 (b2 &&& (127 : U8))) (14 : U32) = Result.ok (u8ToU32 (b2 &&& (127 : U8)) <<< (14 : U32)) := u32Shl_ok (by decide)
    have sh3 : u32Shl (u8ToU32 (b3 &&& (127 : U8))) (21 : U32) = Result.ok (u8ToU32 (b3 &&& (127 : U8)) <<< (21 : U32)) := u32Shl_ok (by decide)
    change read_uleb32 (some { data := d, pos := (0 : I64) }) = Result.ok (((0 : U32), Error.LEB_Overflow), some { data := d, pos := (5 : I64) })
    unfold read_uleb32 rangeLoop
    simp only [show (0 : I64).toInt < (5 : I64).toInt by decide, ↓reduceIte,
      show ((5 : I64).toInt - (0 : I64).toInt).toNat = 5 by decide]
    rw [show (0 : I64).toInt = (0 : Int) by decide]
    simp only [rangeLoopNat, r0, r1, r2, r3, r4, result_bind_ok, result_pure,
      show (Error.None != Error.None) = false from rfl,
      show (Int64.ofInt 0 == (4 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1) == (4 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1 + 1) == (4 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1 + 1 + 1) == (4 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1 + 1 + 1 + 1) == (4 : I64)) = true by decide,
      show ((0 : U32) + (7 : U32)) = (7 : U32) by decide,
      show ((7 : U32) + (7 : U32)) = (14 : U32) by decide,
      show ((14 : U32) + (7 : U32)) = (21 : U32) by decide,
      sh0, sh1, sh2, sh3, c0, c1, c2, c3, c4, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte]

/-! ### Part 3: Unsigned 64-bit LEB128 (`write_uleb64` ↔ `read_uleb64`) -/

private abbrev writeUleb64Cond : ((Option (OdinSlice U8)) × U64) → Result Bool :=
  fun (__cst_100 : (Option (OdinSlice U8)) × U64) => do
    let (__cst_100_buf, __cst_100_v) := __cst_100
    let _buf : Option (OdinSlice U8) := __cst_100_buf
    let _v : U64 := __cst_100_v
    pure true

private abbrev writeUleb64Body :
    ((Option (OdinSlice U8)) × U64) → Result (LoopStep ((Option (OdinSlice U8)) × U64) (Option (OdinSlice U8))) :=
  fun (__bst_101 : (Option (OdinSlice U8)) × U64) => do
    let (__bst_101_buf, __bst_101_v) := __bst_101
    let mut buf : Option (OdinSlice U8) := __bst_101_buf
    let mut v : U64 := __bst_101_v
    let __init_102 : U8 := u64ToU8 (v &&& (127 : U64))
    let mut b : U8 := __init_102
    let __asgn_103 : U64 := (7 : U64)
    let __upd_104 : U64 := (← u64Shr v __asgn_103)
    v := __upd_104
    if v != (0 : U64) then do
      let __asgn_105 : U8 := (128 : U8)
      let __upd_106 : U8 := b ||| __asgn_105
      b := __upd_106
    let __appv_107 : U8 := b
    let __appd_108 : OdinSlice U8 := (← derefMut buf)
    buf := some (__appd_108.push __appv_107)
    if v == (0 : U64) then do
      return LoopStep.brk (buf, v)
    return LoopStep.cont (buf, v)

private theorem write_uleb64_loop :
    ∀ (k fuel : Nat) (buf : OdinSlice U8) (v : U64),
      k ≤ fuel →
      v.toNat < 2 ^ (7 * k) →
      1 ≤ k →
      whileLoop fuel writeUleb64Cond writeUleb64Body (some buf, v) =
      Result.ok (LoopOut.done (some (buf ++ (encodeUleb64Aux k v).toArray), (0 : U64)))
  | 0, _, _, _, _, _, hk => by omega
  | k + 1, fuel, buf, v, hkf, hv, _ => by
    cases fuel with
    | zero => omega
    | succ f =>
      unfold whileLoop
      dsimp only [writeUleb64Cond, writeUleb64Body]
      have hshr7 : u64Shr v (7 : U64) = Result.ok (v >>> (7 : U64)) := u64Shr_ok (by decide)
      simp only [result_pure, result_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hshr7, derefMut_some]
      unfold encodeUleb64Aux
      by_cases h0 : (v >>> (7 : U64)) == (0 : U64)
      · have hne : ((v >>> (7 : U64)) != (0 : U64)) = false := by simp [bne, h0]
        have heq0 : (v >>> (7 : U64)) = (0 : U64) := beq_iff_eq.mp h0
        simp only [h0, hne, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
        rw [heq0, array_append_singleton_toArray]
      · have hne : ((v >>> (7 : U64)) != (0 : U64)) = true := by simp [bne, h0]
        have hpos : (v >>> (7 : U64)).toNat < 2 ^ (7 * k) := by
          rw [u64_shr7_toNat]; have hpow := pow7_succ k; omega
        have hk1 : 1 ≤ k := by
          by_cases hk0 : k = 0
          · subst hk0
            have h1 : (v >>> (7 : U64)).toNat = 0 := by omega
            have hzero : (v >>> (7 : U64)) = (0 : U64) := UInt64.toNat_inj.mp h1
            exact absurd (beq_iff_eq.mpr hzero) h0
          · omega
        simp only [h0, hne, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
        rw [write_uleb64_loop k f (buf.push (u64ToU8 (v &&& (127 : U64)) ||| (128 : U8)))
          (v >>> (7 : U64)) (by omega) hpos hk1]
        rw [array_push_append_toArray]

private theorem encodeUleb64Aux_len_and_framing :
    ∀ (k : Nat) (v : U64),
      1 ≤ k → v.toNat < 2 ^ (7 * k) →
      1 ≤ (encodeUleb64Aux k v).length ∧
      (encodeUleb64Aux k v).length ≤ k ∧
      hasLebFraming (encodeUleb64Aux k v).toArray
  | 0, _, hk, _ => by omega
  | k + 1, v, _, hv => by
    unfold encodeUleb64Aux
    by_cases h0 : (v >>> (7 : U64)) == (0 : U64)
    · simp only [h0, ↓reduceIte]
      have hblt : (u64ToU8 (v &&& (127 : U64))).toNat < 128 := by
        rw [u64ToU8, UInt64.toNat_toUInt8, UInt64.toNat_and]
        have h127 : (127 : U64).toNat = 127 := rfl
        rw [h127]; have := Nat.and_le_right (n := v.toNat) (m := 127); omega
      refine ⟨by simp, by simp, by simp, ?_⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.size_toArray, List.length_singleton, Nat.lt_irrefl, ↓reduceIte,
        List.getElem_toArray, List.getElem_cons_zero]
      exact u8_and_128_eq_zero_of_lt _ hblt
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hpos : (v >>> (7 : U64)).toNat < 2 ^ (7 * k) := by
        rw [u64_shr7_toNat]; have hpow := pow7_succ k; omega
      have hk1 : 1 ≤ k := by
        by_cases hk0 : k = 0
        · subst hk0
          have h1 : (v >>> (7 : U64)).toNat = 0 := by omega
          have : (v >>> (7 : U64)) = (0 : U64) := UInt64.toNat_inj.mp h1
          exact absurd (beq_iff_eq.mpr this) h0
        · omega
      obtain ⟨hge, hle, hsz, hfr⟩ := encodeUleb64Aux_len_and_framing k (v >>> (7 : U64)) hk1 hpos
      refine ⟨by simp, by simp; omega, by simp, ?_⟩
      intro i hi
      cases i with
      | zero =>
        simp only [List.size_toArray, List.length_cons] at hi ⊢
        simp only [show 0 + 1 < (encodeUleb64Aux k (v >>> (7 : U64))).length + 1 by omega, ↓reduceIte,
          List.getElem_toArray, List.getElem_cons_zero]
        exact u8_or_128_and_128_ne_zero _
      | succ j =>
        simp only [List.size_toArray, List.length_cons] at hi ⊢
        have hj : j < (encodeUleb64Aux k (v >>> (7 : U64))).toArray.size := by simp; omega
        have hsub := hfr j hj
        simp only [List.size_toArray, List.getElem_toArray, List.getElem_cons_succ] at hsub ⊢
        simpa [Nat.add_lt_add_iff_right] using hsub

/-- Theorem 10: `write_uleb64` emits the exact canonical `encodeUleb64 v` for all `v : U64`
    with `fuel ≥ 10`, length in `[1, 10]`, and valid LEB128 framing. -/
theorem write_uleb64_exact_and_len (fuel : Nat) (hfuel : 10 ≤ fuel) (buf : OdinSlice U8) (v : U64) :
    write_uleb64 fuel (some buf) v = Result.ok (some (buf ++ encodeUleb64 v)) ∧
    1 ≤ (encodeUleb64 v).size ∧
    (encodeUleb64 v).size ≤ 10 ∧
    hasLebFraming (encodeUleb64 v) := by
  have hv : v.toNat < 2 ^ (7 * 10) := by
    have := UInt64.toNat_lt v
    have : 2 ^ 64 < 2 ^ 70 := by decide
    omega
  obtain ⟨hge, hle, hfr⟩ := encodeUleb64Aux_len_and_framing 10 v (by omega) hv
  refine ⟨?_, by simp [encodeUleb64]; omega, by simp [encodeUleb64]; omega, hfr⟩
  unfold write_uleb64 encodeUleb64
  have hlp := write_uleb64_loop 10 fuel buf v hfuel hv (by omega)
  dsimp only
  rw [show whileLoop fuel _ _ (some buf, v) = Result.ok (LoopOut.done (some (buf ++ (encodeUleb64Aux 10 v).toArray), (0 : U64))) from hlp]
  rfl

private theorem u64_or_chunk_testBit (acc v : U64) (i : Nat) (hi : i < 10)
    (hacc : ∀ j < 64, acc.toNat.testBit j = (decide (j < 7 * i) && v.toNat.testBit j))
    (j : Nat) (hj : j < 64) :
    (acc ||| (u8ToU64 (u64ToU8 ((v >>> UInt64.ofNat (7 * i)) &&& (127 : U64))) <<< UInt64.ofNat (7 * i))).toNat.testBit j =
      (decide (j < 7 * (i + 1)) && v.toNat.testBit j) := by
  have hsh : (UInt64.ofNat (7 * i)).toNat = 7 * i := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hsh64 : (7 * i) % 64 = 7 * i := Nat.mod_eq_of_lt (by omega)
  have hchunk : (u8ToU64 (u64ToU8 ((v >>> UInt64.ofNat (7 * i)) &&& (127 : U64)))).toNat =
      (v.toNat >>> (7 * i)) % 2 ^ 7 := by
    change (((v.toNat >>> ((UInt64.ofNat (7 * i)).toNat % 64)) &&& 127) % 256) = _
    rw [hsh, hsh64]
    have h127 : (v.toNat >>> (7 * i)) &&& 127 = (v.toNat >>> (7 * i)) % 2 ^ 7 := by
      have : (127 : Nat) = 2 ^ 7 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
    rw [h127]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  rw [UInt64.toNat_or, Nat.testBit_or, hacc j hj, UInt64.toNat_shiftLeft, hsh, hsh64, hchunk,
      Nat.testBit_mod_two_pow, show decide (j < 64) = true from decide_eq_true hj, Bool.true_and,
      Nat.testBit_shiftLeft]
  by_cases hlt1 : j < 7 * i
  · simp [hlt1, show ¬ (7 * i ≤ j) by omega, show j < 7 * (i + 1) by omega]
  · have hge : 7 * i ≤ j := by omega
    simp only [hlt1, decide_false, Bool.false_and, Bool.false_or, hge, decide_true, Bool.true_and,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have hadd : 7 * i + (j - 7 * i) = j := by omega
    rw [hadd]
    by_cases hlt2 : j < 7 * (i + 1)
    · simp [hlt2, show j - 7 * i < 7 by omega]
    · simp [hlt2, show ¬ (j - 7 * i < 7) by omega]

private theorem u64_shr_add (v : U64) (a b : Nat) (ha : a + b < 64) :
    (v >>> UInt64.ofNat a) >>> UInt64.ofNat b = v >>> UInt64.ofNat (a + b) := by
  apply UInt64.toNat_inj.mp
  have ha1 : (UInt64.ofNat a).toNat = a := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hb1 : (UInt64.ofNat b).toNat = b := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hab1 : (UInt64.ofNat (a + b)).toNat = a + b := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  simp only [UInt64.toNat_shiftRight, ha1, hb1, hab1, Nat.mod_eq_of_lt (by omega : a < 64),
    Nat.mod_eq_of_lt (by omega : b < 64), Nat.mod_eq_of_lt (by omega : a + b < 64)]
  rw [Nat.shiftRight_add]

private abbrev readUleb64Body :
    I64 → (Option Reader × U64 × U64) → Result (LoopStep (Option Reader × U64 × U64) ((U64 × Error) × Option Reader)) :=
  fun (i : I64) (__bst_26 : Option Reader × U64 × U64) => do
    let (__bst_26_r, __bst_26_result, __bst_26_shift) := __bst_26
    let mut r : Option Reader := __bst_26_r
    let mut result : U64 := __bst_26_result
    let mut shift : U64 := __bst_26_shift
    let __mcall_27 := (← read_byte r)
    r := __mcall_27.2
    let __tup_28 := __mcall_27.1
    let mut b : U8 := __tup_28.1
    let mut err : Error := __tup_28.2
    if err != Error.None then do
      return LoopStep.ret (((0 : U64), err), r)
    if (i == (9 : I64)) && ((b &&& (254 : U8)) != (0 : U8)) then do
      return LoopStep.ret (((0 : U64), Error.LEB_Overflow), r)
    let __asgn_29 : U64 := (← u64Shl (u8ToU64 (b &&& (127 : U8))) shift)
    let __upd_30 : U64 := result ||| __asgn_29
    result := __upd_30
    if (b &&& (128 : U8)) == (0 : U8) then do
      return LoopStep.ret ((result, Error.None), r)
    let __asgn_31 : U64 := (7 : U64)
    let __upd_32 : U64 := shift + __asgn_31
    shift := __upd_32
    return LoopStep.cont (r, result, shift)

private theorem read_uleb64_roundtrip_aux :
    ∀ (rem i : Nat) (pre suf : OdinSlice U8) (v acc : U64),
      i + rem = 10 →
      1 ≤ rem →
      let tail := (encodeUleb64Aux rem (v >>> UInt64.ofNat (7 * i))).toArray
      let data := pre ++ tail ++ suf
      (data.size : Int) ≤ i64MaxInt →
      (∀ j < 64, acc.toNat.testBit j = (decide (j < 7 * i) && v.toNat.testBit j)) →
      rangeLoopNat (i : Int) rem
        (some { data := data, pos := Int64.ofInt (pre.size : Int) }, acc, UInt64.ofNat (7 * i))
        readUleb64Body =
      Result.ok (LoopOut.ret ((v, Error.None),
        some { data := data, pos := Int64.ofInt ((pre.size + tail.size : Nat) : Int) }))
  | 0, _, _, _, _, _, _, hrem, _, _ => by omega
  | rem + 1, i, pre, suf, v, acc, hsum, _, hsize, hacc => by
    let tail := (encodeUleb64Aux (rem + 1) (v >>> UInt64.ofNat (7 * i))).toArray
    let data := pre ++ tail ++ suf
    change rangeLoopNat (i : Int) (rem + 1) (some (Reader.mk data (Int64.ofInt (pre.size : Int))), acc, UInt64.ofNat (7 * i)) readUleb64Body = Result.ok (LoopOut.ret ((v, Error.None), some (Reader.mk data (Int64.ofInt ((pre.size + tail.size : Nat) : Int)))))
    unfold rangeLoopNat readUleb64Body
    let vr : U64 := v >>> UInt64.ofNat (7 * i)
    have hvr_lt : vr.toNat < 2 ^ (7 * (rem + 1)) := by
      have hsh : (UInt64.ofNat (7 * i)).toNat = 7 * i := by
        rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hvlt : v.toNat < 2 ^ 64 := UInt64.toNat_lt v
      have : vr.toNat = v.toNat / 2 ^ (7 * i) := by
        change (v >>> UInt64.ofNat (7 * i)).toNat = _
        rw [UInt64.toNat_shiftRight, hsh, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
      rw [this, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      have hpow : 2 ^ (7 * (rem + 1)) * 2 ^ (7 * i) = 2 ^ 70 := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow]
      have : 2 ^ 64 < 2 ^ 70 := by decide
      omega
    have htail_pos : 1 ≤ tail.size := by
      have := (encodeUleb64Aux_len_and_framing (rem + 1) vr (by omega) hvr_lt).1
      simpa [tail, vr] using this
    have hsize_d : (data.size : Int) ≤ i64MaxInt := hsize
    have hposInt : (Int64.ofInt (pre.size : Int)).toInt = (pre.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by
        have : pre.size ≤ data.size := by simp [data]
        unfold i64MaxInt at hsize_d; omega)
    have hv_r : validReader { data := data, pos := Int64.ofInt (pre.size : Int) } :=
      ⟨hsize_d, by show 0 ≤ (Int64.ofInt (pre.size : Int)).toInt; rw [hposInt]; omega,
        by show (Int64.ofInt (pre.size : Int)).toInt ≤ (data.size : Int)
           rw [hposInt]; have : pre.size ≤ data.size := by simp [data]
           omega⟩
    have hlt_r : (Int64.ofInt (pre.size : Int)).toInt < (data.size : Int) := by
      rw [hposInt]; simp only [data, Array.size_append]; omega
    have hrb := read_byte_some_lt hv_r hlt_r
    have hidx0 : (Int64.ofInt (pre.size : Int)).toInt.toNat = pre.size := by rw [hposInt]; omega
    have hbyte_eq : data[(Int64.ofInt (pre.size : Int)).toInt.toNat]'(by omega) =
        tail[0]'(by omega) := by
      simp only [hidx0]; exact array_getElem_middle pre tail suf 0 (by omega)
    rw [hbyte_eq] at hrb
    have hshl : ∀ (x : U8), u64Shl (u8ToU64 x) (UInt64.ofNat (7 * i)) =
        Result.ok (u8ToU64 x <<< UInt64.ofNat (7 * i)) := fun x =>
      u64Shl_ok (by rw [UInt64.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hpos1 : Int64.ofInt (pre.size : Int) + (1 : I64) = Int64.ofInt ((pre.size + 1 : Nat) : Int) := by
      apply Int64.toInt_inj.mp
      have h1 : (1 : I64).toInt = 1 := by decide
      have hdsz : data.size = pre.size + tail.size + suf.size := by simp only [data, Array.size_append]
      have hlt_max : (pre.size : Int) + 1 < 2 ^ 63 := by unfold i64MaxInt at hsize_d; omega
      rw [i64_add_toInt_of_range (by rw [hposInt, h1]; omega) (by rw [hposInt, h1]; omega),
          hposInt, h1, i64_ofInt_toInt_of_range (by omega) (by omega)]
      omega
    have hb0_lt : (u64ToU8 (vr &&& (127 : U64))).toNat < 128 := by
      rw [u64ToU8, UInt64.toNat_toUInt8, UInt64.toNat_and]
      have h127 : (127 : U64).toNat = 127 := rfl
      rw [h127]; have := Nat.and_le_right (n := vr.toNat) (m := 127); omega
    by_cases h0 : (vr >>> (7 : U64)) == (0 : U64)
    · have htail_eq : tail = #[u64ToU8 (vr &&& (127 : U64))] := by
        change (encodeUleb64Aux (rem + 1) vr).toArray = _; rw [encodeUleb64Aux]; simp only [h0, ↓reduceIte]
      have ht0 : tail[0]'(by omega) = u64ToU8 (vr &&& (127 : U64)) := by simp [htail_eq]
      have htail_sz : tail.size = 1 := by simp [htail_eq]
      have hnotov : ((Int64.ofInt (i : Int) == (9 : I64)) &&
          ((tail[0]'(by omega) &&& (254 : U8)) != (0 : U8))) = false := by
        by_cases hi9 : i = 9
        · subst hi9
          rw [ht0]
          have hvr2 : vr.toNat < 2 := by
            have hsh : (UInt64.ofNat (7 * 9)).toNat = 63 := rfl
            have : vr.toNat = v.toNat / 2 ^ 63 := by
              change (v >>> UInt64.ofNat (7 * 9)).toNat = _
              rw [UInt64.toNat_shiftRight, hsh, Nat.mod_eq_of_lt (by decide), Nat.shiftRight_eq_div_pow]
            have hvlt : v.toNat < 2 ^ 64 := UInt64.toNat_lt v
            omega
          have hband : (u64ToU8 (vr &&& (127 : U64)) &&& (254 : U8)) = (0 : U8) := by
            apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro bit
            rw [UInt8.toNat_and, Nat.testBit_and]
            have h0bit : (0 : U8).toNat.testBit bit = false := by simp
            rw [h0bit]
            cases bit with
            | zero => rw [show (254 : U8).toNat.testBit 0 = false by decide, Bool.and_false]
            | succ b' =>
              have hlt2 : (u64ToU8 (vr &&& (127 : U64))).toNat < 2 := by
                rw [u64ToU8, UInt64.toNat_toUInt8, UInt64.toNat_and]
                have : vr.toNat &&& (127 : U64).toNat ≤ vr.toNat := Nat.and_le_left
                omega
              have : (u64ToU8 (vr &&& (127 : U64))).toNat.testBit (b' + 1) = false := by
                apply Nat.testBit_lt_two_pow
                have : 2 ^ 1 ≤ 2 ^ (b' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              rw [this, Bool.false_and]
          simp [hband]
        · have : (Int64.ofInt (i : Int) == (9 : I64)) = false := by
            apply beq_false_of_ne; intro hc
            have := congrArg Int64.toInt hc
            rw [i64_ofInt_toInt_of_range (by omega) (by omega)] at this
            have h9 : (9 : I64).toInt = 9 := by decide
            omega
          simp [this]
      have hterm : ((tail[0]'(by omega) &&& (128 : U8)) == (0 : U8)) = true := by
        rw [ht0]; exact beq_iff_eq.mpr (u8_and_128_eq_zero_of_lt _ hb0_lt)
      have hmask : (tail[0]'(by omega) &&& (127 : U8)) = u64ToU8 (vr &&& (127 : U64)) := by
        rw [ht0]; apply UInt8.toNat_inj.mp; rw [UInt8.toNat_and]
        have : (127 : U8).toNat = 2 ^ 7 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hb0_lt
      have hres_eq : (acc ||| (u8ToU64 (tail[0]'(by omega) &&& (127 : U8)) <<< UInt64.ofNat (7 * i))) = v := by
        rw [hmask]; apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro j
        by_cases hj : j < 64
        · rw [u64_or_chunk_testBit acc v i (by omega) hacc j hj]
          by_cases hjlt : j < 7 * (i + 1)
          · simp [hjlt]
          · simp only [hjlt, decide_false, Bool.false_and]
            have hvr0 : vr.toNat < 128 := by
              have := congrArg UInt64.toNat (beq_iff_eq.mp h0)
              rw [u64_shr7_toNat] at this; change vr.toNat / 128 = 0 at this; omega
            have hsh : (UInt64.ofNat (7 * i)).toNat = 7 * i := by
              rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            have hvlt : v.toNat < 2 ^ (7 * (i + 1)) := by
              have hvr_div : vr.toNat = v.toNat / 2 ^ (7 * i) := by
                change (v >>> UInt64.ofNat (7 * i)).toNat = _
                rw [UInt64.toNat_shiftRight, hsh, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
              rw [hvr_div, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)] at hvr0
              rw [pow7_succ i]; exact hvr0
            symm; apply Nat.testBit_lt_two_pow
            have : 2 ^ (7 * (i + 1)) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        · have h1 : (acc ||| (u8ToU64 (u64ToU8 (vr &&& (127 : U64))) <<< UInt64.ofNat (7 * i))).toNat < 2 ^ 64 :=
            UInt64.toNat_lt _
          have h2 : v.toNat < 2 ^ 64 := UInt64.toNat_lt v
          have hp : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hnotov, hshl, hterm, result_pure, hres_eq, hpos1, htail_sz]
    · have hi_lt9 : i < 9 := by
        by_cases hlt9 : i < 9
        · exact hlt9
        · exfalso
          have hi9 : i = 9 := by omega
          subst hi9
          have hvr2 : vr.toNat < 2 := by
            have hsh : (UInt64.ofNat (7 * 9)).toNat = 63 := rfl
            have : vr.toNat = v.toNat / 2 ^ 63 := by
              change (v >>> UInt64.ofNat (7 * 9)).toNat = _
              rw [UInt64.toNat_shiftRight, hsh, Nat.mod_eq_of_lt (by decide), Nat.shiftRight_eq_div_pow]
            have hvlt : v.toNat < 2 ^ 64 := UInt64.toNat_lt v
            omega
          have hzero : vr >>> (7 : U64) = (0 : U64) := by
            apply UInt64.toNat_inj.mp; rw [u64_shr7_toNat]; change vr.toNat / 128 = 0; omega
          exact absurd (beq_iff_eq.mpr hzero) h0
      have hrem1 : 1 ≤ rem := by omega
      let b0 : U8 := u64ToU8 (vr &&& (127 : U64))
      let rest := (encodeUleb64Aux rem (vr >>> (7 : U64))).toArray
      have htail_eq : tail = #[b0 ||| (128 : U8)] ++ rest := by
        change (encodeUleb64Aux (rem + 1) vr).toArray = _; rw [encodeUleb64Aux]; simp only [h0, Bool.false_eq_true, ↓reduceIte]
        apply Array.toList_inj.mp; simp [rest, b0]
      have ht0 : tail[0]'(by omega) = b0 ||| (128 : U8) := by
        simp [htail_eq]
      have hnot9 : (Int64.ofInt (i : Int) == (9 : I64)) = false := by
        apply beq_false_of_ne; intro hc
        have := congrArg Int64.toInt hc
        rw [i64_ofInt_toInt_of_range (by omega) (by omega)] at this
        have h9 : (9 : I64).toInt = 9 := by decide
        omega
      have hcont : ((tail[0]'(by omega) &&& (128 : U8)) == (0 : U8)) = false := by
        rw [ht0]; exact beq_false_of_ne (u8_or_128_and_128_ne_zero b0)
      have hmask : (tail[0]'(by omega) &&& (127 : U8)) = b0 := by
        rw [ht0]; exact u8_or_128_and_127 b0 hb0_lt
      have hsh7 : UInt64.ofNat (7 * i) + (7 : U64) = UInt64.ofNat (7 * (i + 1)) := by
        apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
      have hvr_next : vr >>> (7 : U64) = v >>> UInt64.ofNat (7 * (i + 1)) := by
        change (v >>> UInt64.ofNat (7 * i)) >>> (7 : U64) = _
        have h7 : (7 : U64) = UInt64.ofNat 7 := rfl
        rw [h7, u64_shr_add v (7 * i) 7 (by omega)]; congr 1
      have hdata_eq : pre ++ tail ++ suf = (pre.push (b0 ||| (128 : U8))) ++
          (encodeUleb64Aux rem (v >>> UInt64.ofNat (7 * (i + 1)))).toArray ++ suf := by
        rw [htail_eq, ← hvr_next]; apply Array.toList_inj.mp; simp [Array.toList_push, List.append_assoc, rest]
      have hpre_sz : (pre.push (b0 ||| (128 : U8))).size = pre.size + 1 := by simp
      have htail_sz : tail.size = 1 + (encodeUleb64Aux rem (v >>> UInt64.ofNat (7 * (i + 1)))).toArray.size := by
        rw [htail_eq, ← hvr_next]; simp only [Array.size_append, List.size_toArray, List.length_singleton, rest]
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hnot9, Bool.false_and, hshl, hcont, hmask, hsh7, hpos1,
        result_pure]
      have hih := read_uleb64_roundtrip_aux rem (i + 1) (pre.push (b0 ||| (128 : U8))) suf v
        (acc ||| (u8ToU64 b0 <<< UInt64.ofNat (7 * i))) (by omega) hrem1
        (by rw [← hdata_eq]; exact hsize)
        (fun j hj => u64_or_chunk_testBit acc v i (by omega) hacc j hj)
      rw [show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega]
      rw [hpre_sz] at hih
      change rangeLoopNat _ _ (some (Reader.mk (pre ++ tail ++ suf) _), _, _) _ = Result.ok (LoopOut.ret (_, some (Reader.mk (pre ++ tail ++ suf) _)))
      rw [hdata_eq, htail_sz, ← Nat.add_assoc]
      exact hih

/-- Theorem 11 (Exact Universal Round-Trip Bijection for `u64` LEB128):
    For ALL `v : U64` and arbitrary `pre`, `suf`, `write_uleb64` followed by `read_uleb64`
    recovers `v` with `.None` and exact cursor advancement. -/
theorem read_uleb64_write_uleb64_roundtrip (fuel : Nat) (hfuel : 10 ≤ fuel)
    (pre suf : OdinSlice U8) (v : U64)
    (hsize : ((pre ++ encodeUleb64 v ++ suf).size : Int) ≤ i64MaxInt) :
    ∃ buf : OdinSlice U8,
      write_uleb64 fuel (some pre) v = Result.ok (some buf) ∧
      buf = pre ++ encodeUleb64 v ∧
      read_uleb64 (some { data := buf ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
        Result.ok ((v, Error.None),
          some { data := buf ++ suf, pos := Int64.ofInt ((pre.size + (encodeUleb64 v).size : Nat) : Int) }) := by
  have hw := (write_uleb64_exact_and_len fuel hfuel pre v).1
  refine ⟨pre ++ encodeUleb64 v, hw, rfl, ?_⟩
  unfold read_uleb64 rangeLoop
  have h010 : (0 : I64).toInt < (10 : I64).toInt := by decide
  have hdiff : ((10 : I64).toInt - (0 : I64).toInt).toNat = 10 := by decide
  have h0i : (0 : I64).toInt = (0 : Int) := by decide
  simp only [h010, ↓reduceIte, hdiff]
  rw [h0i]
  have hshr0 : v >>> UInt64.ofNat (7 * 0) = v := by
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_shiftRight]
  have hacc0 : ∀ j < 64, (0 : U64).toNat.testBit j = (decide (j < 7 * 0) && v.toNat.testBit j) := by
    intro j _; simp
  have haux := read_uleb64_roundtrip_aux 10 0 pre suf v (0 : U64) rfl (by omega)
    (by simpa [encodeUleb64, hshr0] using hsize) hacc0
  have haux' : rangeLoopNat (0 : Int) 10
      (some { data := pre ++ encodeUleb64 v ++ suf, pos := Int64.ofInt (pre.size : Int) }, (0 : U64), (0 : U64))
      readUleb64Body =
      Result.ok (LoopOut.ret ((v, Error.None),
        some { data := pre ++ encodeUleb64 v ++ suf,
               pos := Int64.ofInt ((pre.size + (encodeUleb64 v).size : Nat) : Int) })) := by
    simpa [encodeUleb64, hshr0] using haux
  rw [haux']; rfl

private theorem read_uleb64_loop_ub_free :
    ∀ (rem i : Nat) (r : Reader) (acc : U64),
      i + rem = 10 →
      validReader r →
      ∃ out : LoopOut (Option Reader × U64 × U64) ((U64 × Error) × Option Reader),
        rangeLoopNat (i : Int) rem (some r, acc, UInt64.ofNat (7 * i)) readUleb64Body = Result.ok out ∧
        (match out with
         | .ret ((_, _), ro) => ∃ r', ro = some r' ∧ validReader r'
         | .done (ro, _, _) => ∃ r', ro = some r' ∧ validReader r')
  | 0, _, r, acc, _, hv => ⟨LoopOut.done (some r, acc, _), rfl, r, rfl, hv⟩
  | rem + 1, i, r, acc, hsum, hv => by
    unfold rangeLoopNat readUleb64Body
    by_cases hlt : r.pos.toInt < (r.data.size : Int)
    · obtain ⟨b, r', hrb, hv', _, _, _⟩ := (read_byte_exact_and_eof r hv).2.1 hlt
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hov : ((Int64.ofInt (i : Int) == (9 : I64)) && ((b &&& (254 : U8)) != (0 : U8))) = true
      · simp only [hov, ↓reduceIte, result_pure]; exact ⟨_, rfl, r', rfl, hv'⟩
      · simp only [hov, Bool.false_eq_true, ↓reduceIte]
        have hshl : u64Shl (u8ToU64 (b &&& (127 : U8))) (UInt64.ofNat (7 * i)) =
            Result.ok (u8ToU64 (b &&& (127 : U8)) <<< UInt64.ofNat (7 * i)) :=
          u64Shl_ok (by rw [UInt64.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        simp only [hshl, result_bind_ok]
        by_cases hterm : ((b &&& (128 : U8)) == (0 : U8)) = true
        · simp only [hterm, ↓reduceIte, result_pure]; exact ⟨_, rfl, r', rfl, hv'⟩
        · simp only [hterm, Bool.false_eq_true, ↓reduceIte, result_pure]
          have hsh7 : UInt64.ofNat (7 * i) + (7 : U64) = UInt64.ofNat (7 * (i + 1)) := by
            apply UInt64.toNat_inj.mp
            simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
          rw [hsh7, show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega]
          exact read_uleb64_loop_ub_free rem (i + 1) r' _ (by omega) hv'
    · have heof : r.pos.toInt = (r.data.size : Int) := by have ⟨_, _, hle⟩ := hv; omega
      dsimp only
      rw [read_byte_some_eof hv heof]
      simp only [result_bind_ok, show (Error.Unexpected_EOF != Error.None) = true from rfl,
        ↓reduceIte, result_pure]
      exact ⟨_, rfl, r, rfl, hv⟩

/-- Theorem 12: `read_uleb64` is universally UB-free on all valid readers, preserves `validReader`,
    and fails closed on truncated, overlong >10-byte, and non-canonical 10th-byte (`b9 ≥ 2`) inputs. -/
theorem read_uleb64_ub_free_and_fail_closed (r : Reader) (hv : validReader r) :
    (∃ v : U64, ∃ err : Error, ∃ r' : Reader,
      read_uleb64 (some r) = Result.ok ((v, err), some r') ∧ validReader r') ∧
    (read_uleb64 (some { data := #[], pos := (0 : I64) }) =
      Result.ok (((0 : U64), Error.Unexpected_EOF), some { data := #[], pos := (0 : I64) })) ∧
    (∀ b9 : U8, (b9 &&& (254 : U8)) ≠ (0 : U8) →
      read_uleb64 (some { data := #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), (128 : U8),
                                    (128 : U8), (128 : U8), (128 : U8), (128 : U8), b9], pos := (0 : I64) }) =
        Result.ok (((0 : U64), Error.LEB_Overflow),
          some { data := #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), (128 : U8),
                           (128 : U8), (128 : U8), (128 : U8), (128 : U8), b9], pos := (10 : I64) })) := by
  refine ⟨?_, by decide, ?_⟩
  · unfold read_uleb64 rangeLoop
    have h010 : (0 : I64).toInt < (10 : I64).toInt := by decide
    have hdiff : ((10 : I64).toInt - (0 : I64).toInt).toNat = 10 := by decide
    have h0i : (0 : I64).toInt = (0 : Int) := by decide
    simp only [h010, ↓reduceIte, hdiff]
    rw [h0i]
    obtain ⟨out, hout, hval⟩ := read_uleb64_loop_ub_free 10 0 r (0 : U64) rfl hv
    have hout' : rangeLoopNat (0 : Int) 10 (some r, (0 : U64), (0 : U64)) readUleb64Body = Result.ok out := hout
    rw [hout']
    cases out with
    | ret p =>
      obtain ⟨⟨v, err⟩, ro⟩ := p; obtain ⟨r', rfl, hv'⟩ := hval
      exact ⟨v, err, r', rfl, hv'⟩
    | done s =>
      obtain ⟨ro, _, _⟩ := s; obtain ⟨r', rfl, hv'⟩ := hval
      exact ⟨(0 : U64), Error.LEB_Overflow, r', rfl, hv'⟩
  · intro b9 hb9
    let d : OdinSlice U8 := #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), (128 : U8),
                              (128 : U8), (128 : U8), (128 : U8), (128 : U8), b9]
    have r0 : read_byte (some { data := d, pos := (0 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (1 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r1 : read_byte (some { data := d, pos := (1 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (2 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r2 : read_byte (some { data := d, pos := (2 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (3 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r3 : read_byte (some { data := d, pos := (3 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (4 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r4 : read_byte (some { data := d, pos := (4 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (5 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r5 : read_byte (some { data := d, pos := (5 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (6 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r6 : read_byte (some { data := d, pos := (6 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (7 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r7 : read_byte (some { data := d, pos := (7 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (8 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r8 : read_byte (some { data := d, pos := (8 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (9 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r9 : read_byte (some { data := d, pos := (9 : I64) }) = Result.ok ((b9, Error.None), some { data := d, pos := (10 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have c9 : ((b9 &&& (254 : U8)) != (0 : U8)) = true := by simp [bne, beq_false_of_ne hb9]
    change read_uleb64 (some { data := d, pos := (0 : I64) }) = Result.ok (((0 : U64), Error.LEB_Overflow), some { data := d, pos := (10 : I64) })
    unfold read_uleb64 rangeLoop
    simp only [show (0 : I64).toInt < (10 : I64).toInt by decide, ↓reduceIte,
      show ((10 : I64).toInt - (0 : I64).toInt).toNat = 10 by decide]
    rw [show (0 : I64).toInt = (0 : Int) by decide]
    simp only [rangeLoopNat, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, result_bind_ok, result_pure, c9,
      show (Error.None != Error.None) = false from rfl,
      show (((128 : U8) &&& (128 : U8)) == (0 : U8)) = false by decide,
      show (((128 : U8) &&& (127 : U8))) = (0 : U8) by decide,
      show (Int64.ofInt 0 == (9 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1) == (9 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1 + 1) == (9 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1 + 1 + 1) == (9 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1 + 1 + 1 + 1) == (9 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1 + 1 + 1 + 1 + 1) == (9 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1 + 1 + 1 + 1 + 1 + 1) == (9 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) == (9 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) == (9 : I64)) = false by decide,
      show (Int64.ofInt (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) == (9 : I64)) = true by decide,
      show u64Shl (u8ToU64 (0 : U8)) (0 : U64) = Result.ok (0 : U64) by decide,
      show u64Shl (u8ToU64 (0 : U8)) (7 : U64) = Result.ok (0 : U64) by decide,
      show u64Shl (u8ToU64 (0 : U8)) (14 : U64) = Result.ok (0 : U64) by decide,
      show u64Shl (u8ToU64 (0 : U8)) (21 : U64) = Result.ok (0 : U64) by decide,
      show u64Shl (u8ToU64 (0 : U8)) (28 : U64) = Result.ok (0 : U64) by decide,
      show u64Shl (u8ToU64 (0 : U8)) (35 : U64) = Result.ok (0 : U64) by decide,
      show u64Shl (u8ToU64 (0 : U8)) (42 : U64) = Result.ok (0 : U64) by decide,
      show u64Shl (u8ToU64 (0 : U8)) (49 : U64) = Result.ok (0 : U64) by decide,
      show u64Shl (u8ToU64 (0 : U8)) (56 : U64) = Result.ok (0 : U64) by decide,
      show ((0 : U64) ||| (0 : U64)) = (0 : U64) by decide,
      show ((0 : U64) + (7 : U64)) = (7 : U64) by decide,
      show ((7 : U64) + (7 : U64)) = (14 : U64) by decide,
      show ((14 : U64) + (7 : U64)) = (21 : U64) by decide,
      show ((21 : U64) + (7 : U64)) = (28 : U64) by decide,
      show ((28 : U64) + (7 : U64)) = (35 : U64) by decide,
      show ((35 : U64) + (7 : U64)) = (42 : U64) by decide,
      show ((42 : U64) + (7 : U64)) = (49 : U64) by decide,
      show ((49 : U64) + (7 : U64)) = (56 : U64) by decide,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]

/-! ### Part 4: Signed LEB128 (`write_sleb64`/`32`/`33` ↔ `read_sleb64`/`32`/`33`) -/

private theorem i64_smod64_ofNat (s : Nat) (hs : s < 64) :
    ((Int64.ofInt (s : Int)).toBitVec.smod (64 : BitVec 64)).toNat = s := by
  rw [Int64.toBitVec_ofInt]
  have hbv : BitVec.ofInt 64 (s : Int) = BitVec.ofNat 64 s := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  rw [hbv, BitVec.smod]
  have hmsb1 : (BitVec.ofNat 64 s).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  have hmsb2 : (64 : BitVec 64).msb = false := by decide
  rw [hmsb1, hmsb2]
  have h64 : (64 : BitVec 64).toNat = 64 := by decide
  change (BitVec.ofNat 64 s % (64 : BitVec 64)).toNat = s
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, h64, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem i64_shr_getLsbD (v : I64) (s : Nat) (hs : s < 64) (j : Nat) (hj : j < 64) :
    (v >>> Int64.ofInt (s : Int)).toBitVec.getLsbD j =
      v.toBitVec.getLsbD (if s + j < 64 then s + j else 63) := by
  rw [Int64.toBitVec_shiftRight]
  change (v.toBitVec.sshiftRight ((Int64.ofInt (s : Int)).toBitVec.smod (64 : BitVec 64)).toNat).getLsbD j = _
  rw [i64_smod64_ofNat s hs, BitVec.getLsbD_sshiftRight]
  by_cases hlt : s + j < 64
  · simp [hj, hlt]
  · simp [hj, hlt, BitVec.msb_eq_getLsbD_last]

private theorem i64_shr_add (v : I64) (a b : Nat) (hab : a + b < 64) :
    (v >>> Int64.ofInt (a : Int)) >>> Int64.ofInt (b : Int) = v >>> Int64.ofInt ((a + b : Nat) : Int) := by
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [i64_shr_getLsbD _ b (by omega) j hj,
      i64_shr_getLsbD v (a + b) hab j hj]
  by_cases h1 : b + j < 64
  · simp only [h1, ↓reduceIte]
    rw [i64_shr_getLsbD v a (by omega) (b + j) h1]
    by_cases h2 : a + b + j < 64
    · simp [show a + (b + j) < 64 by omega, h2, Nat.add_assoc]
    · simp [show ¬ (a + (b + j) < 64) by omega, h2]
  · simp only [h1, ↓reduceIte, show ¬ (a + b + j < 64) by omega]
    rw [i64_shr_getLsbD v a (by omega) 63 (by omega)]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · simp [show ¬ (a + 63 < 64) by omega]

private theorem i64_eq_zero_iff_bits (x : I64) :
    x = (0 : I64) ↔ ∀ j < 64, x.toBitVec.getLsbD j = false := by
  constructor
  · intro h j _; subst h; simp
  · intro h
    apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simpa using h j hj

private theorem i64_eq_neg1_iff_bits (x : I64) :
    x = (-((1 : I64))) ↔ ∀ j < 64, x.toBitVec.getLsbD j = true := by
  constructor
  · intro h j hj
    subst h
    have hbv : (-((1 : I64))).toBitVec = BitVec.allOnes 64 := by decide
    rw [hbv, BitVec.getLsbD_allOnes]; exact decide_eq_true hj
  · intro h
    apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hbv : (-((1 : I64))).toBitVec = BitVec.allOnes 64 := by decide
    rw [hbv, BitVec.getLsbD_allOnes, decide_eq_true hj]
    exact h j hj

private theorem i64_low7_bit (x : I64) (j : Nat) :
    (i64ToU8 (x &&& (127 : I64))).toNat.testBit j = (decide (j < 7) && x.toBitVec.getLsbD j) := by
  have hbv : (i64ToU8 (x &&& (127 : I64))).toBitVec = (x.toBitVec &&& (127#64)).setWidth 8 := rfl
  have htb : (i64ToU8 (x &&& (127 : I64))).toNat.testBit j =
      (i64ToU8 (x &&& (127 : I64))).toBitVec.getLsbD j := by
    rw [BitVec.getLsbD, UInt8.toNat_toBitVec]
  rw [htb, hbv, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  by_cases hj : j < 7
  · have h8 : j < 8 := by omega
    have h127 : (127#64).getLsbD j = true := by
      have : (127#64).toNat = 2 ^ 7 - 1 := rfl
      rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
    simp [hj, h8, h127]
  · have h127 : (127#64).getLsbD j = false := by
      have : (127#64).toNat = 2 ^ 7 - 1 := rfl
      rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hj
    simp [hj, h127]

private theorem i64_low7_lt (x : I64) : (i64ToU8 (x &&& (127 : I64))).toNat < 128 := by
  have : (i64ToU8 (x &&& (127 : I64))).toBitVec.toNat < 128 := by
    change (((x.toBitVec.toNat &&& 127) % 256)) < 128
    have : x.toBitVec.toNat &&& 127 ≤ 127 := Nat.and_le_right
    omega
  exact this

private theorem i64_bit6_eq (x : I64) :
    ((i64ToU8 (x &&& (127 : I64)) &&& (64 : U8)) == (0 : U8)) = !x.toBitVec.getLsbD 6 := by
  cases h6 : x.toBitVec.getLsbD 6
  · apply beq_iff_eq.mpr; apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro j
    rw [UInt8.toNat_and, Nat.testBit_and]
    have h0 : (0 : U8).toNat.testBit j = false := by simp
    rw [h0]
    by_cases hj6 : j = 6
    · subst hj6; rw [i64_low7_bit, h6]; simp
    · have h64 : (64 : U8).toNat.testBit j = false := by
        have : (64 : U8).toNat = 2 ^ 6 := rfl
        rw [this, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      rw [h64, Bool.and_false]
  · apply beq_false_of_ne; intro hc
    have := congrArg (fun u : U8 => u.toNat.testBit 6) hc
    have h64 : (64 : U8).toNat.testBit 6 = true := by decide
    have h0 : (0 : U8).toNat.testBit 6 = false := by decide
    rw [UInt8.toNat_and, Nat.testBit_and, i64_low7_bit, h6, h64, h0] at this
    simp at this

private theorem i64_fits_bits_iff_shr_done (v : I64) (n : Nat) (hn1 : 1 ≤ n) (hn : n < 64) :
    (∀ j, n - 1 ≤ j → j < 64 → v.toBitVec.getLsbD j = v.toBitVec.getLsbD 63) →
    (v >>> Int64.ofInt (n : Int) = (0 : I64) ∧ v.toBitVec.getLsbD (n - 1) = false) ∨
    (v >>> Int64.ofInt (n : Int) = (-((1 : I64))) ∧ v.toBitVec.getLsbD (n - 1) = true) := by
  intro hall
  cases hs : v.toBitVec.getLsbD 63
  · left
    refine ⟨(i64_eq_zero_iff_bits _).mpr ?_, by rw [hall (n - 1) (by omega) (by omega), hs]⟩
    intro j hj
    rw [i64_shr_getLsbD v n hn j hj]
    split
    · rename_i hlt; rw [hall (n + j) (by omega) hlt, hs]
    · exact hs
  · right
    refine ⟨(i64_eq_neg1_iff_bits _).mpr ?_, by rw [hall (n - 1) (by omega) (by omega), hs]⟩
    intro j hj
    rw [i64_shr_getLsbD v n hn j hj]
    split
    · rename_i hlt; rw [hall (n + j) (by omega) hlt, hs]
    · exact hs

private theorem sleb_done_iff (v : I64) :
    let b := i64ToU8 (v &&& (127 : I64))
    let v' := v >>> (7 : I64)
    (((v' == (0 : I64)) && ((b &&& (64 : U8)) == (0 : U8))) ||
     ((v' == (-((1 : I64)))) && ((b &&& (64 : U8)) != (0 : U8)))) = true ↔
    ((v' = (0 : I64) ∧ v.toBitVec.getLsbD 6 = false) ∨
     (v' = (-((1 : I64))) ∧ v.toBitVec.getLsbD 6 = true)) := by
  intro b v'
  have hb6 := i64_bit6_eq v
  simp only [b, v'] at hb6 ⊢
  have h6eq : ((i64ToU8 (v &&& (127 : I64)) &&& (64 : U8)) = (0 : U8)) ↔ v.toBitVec.getLsbD 6 = false := by
    rw [← beq_iff_eq, hb6]; cases v.toBitVec.getLsbD 6 <;> simp
  have h6ne : ((i64ToU8 (v &&& (127 : I64)) &&& (64 : U8)) ≠ (0 : U8)) ↔ v.toBitVec.getLsbD 6 = true := by
    rw [ne_eq, h6eq]; cases v.toBitVec.getLsbD 6 <;> simp
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
      beq_iff_eq, bne_iff_ne, h6eq, h6ne]

private def slebFits (k : Nat) (v : I64) : Prop :=
  1 ≤ k ∧ ∀ j, 7 * k - 1 ≤ j → j < 64 → v.toBitVec.getLsbD j = v.toBitVec.getLsbD 63

private theorem slebFits_10 (v : I64) : slebFits 10 v :=
  ⟨by omega, fun j hj1 hj2 => by omega⟩

private theorem slebFits_step (k : Nat) (v : I64) (hfit : slebFits (k + 1) v)
    (hnotdone : ¬ ((v >>> (7 : I64) = (0 : I64) ∧ v.toBitVec.getLsbD 6 = false) ∨
                   (v >>> (7 : I64) = (-((1 : I64))) ∧ v.toBitVec.getLsbD 6 = true))) :
    slebFits k (v >>> (7 : I64)) := by
  have hk1 : 1 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0
      have h7 : (7 : I64) = Int64.ofInt ((7 : Nat) : Int) := rfl
      rw [h7] at hnotdone
      exact absurd (i64_fits_bits_iff_shr_done v 7 (by omega) (by omega) hfit.2) hnotdone
    · omega
  refine ⟨hk1, ?_⟩
  intro j hj1 hj2
  have h7 : (7 : I64) = Int64.ofInt ((7 : Nat) : Int) := rfl
  rw [h7, i64_shr_getLsbD v 7 (by omega) j hj2, i64_shr_getLsbD v 7 (by omega) 63 (by omega)]
  simp only [show ¬ (7 + 63 < 64) by omega, ↓reduceIte]
  split
  · rename_i hlt; exact hfit.2 (7 + j) (by omega) hlt
  · rfl

private abbrev writeSleb64Cond : ((Option (OdinSlice U8)) × I64) → Result Bool :=
  fun (__cst_112 : (Option (OdinSlice U8)) × I64) => do
    let (__cst_112_buf, __cst_112_v) := __cst_112
    let _buf : Option (OdinSlice U8) := __cst_112_buf
    let _v : I64 := __cst_112_v
    pure true

private abbrev writeSleb64Body :
    ((Option (OdinSlice U8)) × I64) → Result (LoopStep ((Option (OdinSlice U8)) × I64) (Option (OdinSlice U8))) :=
  fun (__bst_113 : (Option (OdinSlice U8)) × I64) => do
    let (__bst_113_buf, __bst_113_v) := __bst_113
    let mut buf : Option (OdinSlice U8) := __bst_113_buf
    let mut v : I64 := __bst_113_v
    let __init_114 : U8 := i64ToU8 (v &&& (127 : I64))
    let mut b : U8 := __init_114
    let __asgn_115 : I64 := (7 : I64)
    let __upd_116 : I64 := (← i64Shr v __asgn_115)
    v := __upd_116
    let __init_117 : OdinBool :=
      (((v == (0 : I64)) && ((b &&& (64 : U8)) == (0 : U8))) ||
       ((v == (-((1 : I64)))) && ((b &&& (64 : U8)) != (0 : U8))))
    let mut done : OdinBool := __init_117
    if !done then do
      let __asgn_118 : U8 := (128 : U8)
      let __upd_119 : U8 := b ||| __asgn_118
      b := __upd_119
    let __appv_120 : U8 := b
    let __appd_121 : OdinSlice U8 := (← derefMut buf)
    buf := some (__appd_121.push __appv_120)
    if done then do
      return LoopStep.brk (buf, v)
    return LoopStep.cont (buf, v)

private theorem write_sleb64_loop :
    ∀ (k fuel : Nat) (buf : OdinSlice U8) (v : I64),
      k ≤ fuel →
      slebFits k v →
      whileLoop fuel writeSleb64Cond writeSleb64Body (some buf, v) =
      Result.ok (LoopOut.done (some (buf ++ (encodeSleb64Aux k v).toArray),
        if v.toBitVec.getLsbD 63 then (-((1 : I64))) else (0 : I64)))
  | 0, _, _, _, _, hfit => by have := hfit.1; omega
  | k + 1, fuel, buf, v, hkf, hfit => by
    cases fuel with
    | zero => omega
    | succ f =>
      unfold whileLoop
      dsimp only [writeSleb64Cond, writeSleb64Body]
      have hshr7 : i64Shr v (7 : I64) = Result.ok (v >>> (7 : I64)) := i64Shr_ok (by decide) (by decide)
      simp only [result_pure, result_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hshr7, derefMut_some]
      unfold encodeSleb64Aux
      let b0 : U8 := i64ToU8 (v &&& (127 : I64))
      let v' : I64 := v >>> (7 : I64)
      let done : Bool :=
        ((v' == (0 : I64)) && ((b0 &&& (64 : U8)) == (0 : U8))) ||
        ((v' == (-((1 : I64)))) && ((b0 &&& (64 : U8)) != (0 : U8)))
      cases hdone : done
      · simp only [b0, v', done] at hdone
        simp only [hdone, Bool.not_false, ↓reduceIte, Bool.false_eq_true, result_pure, result_bind_ok]
        have hnotdone : ¬ ((v' = (0 : I64) ∧ v.toBitVec.getLsbD 6 = false) ∨
                           (v' = (-((1 : I64))) ∧ v.toBitVec.getLsbD 6 = true)) := by
          intro h; have := (sleb_done_iff v).mpr h; rw [hdone] at this; exact Bool.false_ne_true this
        have hfit' := slebFits_step k v hfit hnotdone
        have hsgn : v'.toBitVec.getLsbD 63 = v.toBitVec.getLsbD 63 := by
          rw [show v' = v >>> Int64.ofInt ((7 : Nat) : Int) from rfl,
              i64_shr_getLsbD v 7 (by omega) 63 (by omega)]; simp
        rw [write_sleb64_loop k f (buf.push (b0 ||| (128 : U8))) v' (by omega) hfit',
            hsgn, array_push_append_toArray]
      · simp only [b0, v', done] at hdone
        simp only [hdone, Bool.not_true, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
        have hd := (sleb_done_iff v).mp hdone
        have hsgn : v' = (if v.toBitVec.getLsbD 63 then (-((1 : I64))) else (0 : I64)) := by
          have hs63 : v'.toBitVec.getLsbD 63 = v.toBitVec.getLsbD 63 := by
            rw [show v' = v >>> Int64.ofInt ((7 : Nat) : Int) from rfl,
                i64_shr_getLsbD v 7 (by omega) 63 (by omega)]; simp
          rcases hd with ⟨hv0, _⟩ | ⟨hvm1, _⟩
          · change (v >>> (7 : I64)).toBitVec.getLsbD 63 = _ at hs63
            rw [hv0] at hs63
            change v >>> (7 : I64) = _
            rw [hv0]
            have : ((0 : I64).toBitVec).getLsbD 63 = false := by decide
            rw [← hs63, this]; rfl
          · change (v >>> (7 : I64)).toBitVec.getLsbD 63 = _ at hs63
            rw [hvm1] at hs63
            change v >>> (7 : I64) = _
            rw [hvm1]
            have : ((-((1 : I64))).toBitVec).getLsbD 63 = true := by decide
            rw [← hs63, this]; rfl
        rw [show v >>> (7 : I64) = v' from rfl, hsgn, array_append_singleton_toArray]

private theorem encodeSleb64Aux_len_and_framing :
    ∀ (k : Nat) (v : I64),
      slebFits k v →
      1 ≤ (encodeSleb64Aux k v).length ∧
      (encodeSleb64Aux k v).length ≤ k ∧
      hasLebFraming (encodeSleb64Aux k v).toArray
  | 0, _, hfit => by have := hfit.1; omega
  | k + 1, v, hfit => by
    unfold encodeSleb64Aux
    let b0 : U8 := i64ToU8 (v &&& (127 : I64))
    let v' : I64 := v >>> (7 : I64)
    let done : Bool :=
      ((v' == (0 : I64)) && ((b0 &&& (64 : U8)) == (0 : U8))) ||
      ((v' == (-((1 : I64)))) && ((b0 &&& (64 : U8)) != (0 : U8)))
    cases hdone : done
    · simp only [b0, v', done] at hdone
      simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hnotdone : ¬ ((v' = (0 : I64) ∧ v.toBitVec.getLsbD 6 = false) ∨
                         (v' = (-((1 : I64))) ∧ v.toBitVec.getLsbD 6 = true)) := by
        intro h; have := (sleb_done_iff v).mpr h; rw [hdone] at this; exact Bool.false_ne_true this
      obtain ⟨hge, hle, hsz, hfr⟩ := encodeSleb64Aux_len_and_framing k v' (slebFits_step k v hfit hnotdone)
      refine ⟨by simp, by simp; omega, by simp, ?_⟩
      intro i hi
      cases i with
      | zero =>
        simp only [List.size_toArray, List.length_cons] at hi ⊢
        have hlt1 : 0 + 1 < (encodeSleb64Aux k (v >>> (7 : I64))).length + 1 := by
          change 0 + 1 < (encodeSleb64Aux k v').length + 1; omega
        simp only [hlt1, ↓reduceIte, List.getElem_toArray, List.getElem_cons_zero]
        exact u8_or_128_and_128_ne_zero _
      | succ j =>
        simp only [List.size_toArray, List.length_cons] at hi ⊢
        have hj : j < (encodeSleb64Aux k v').toArray.size := by rw [List.size_toArray]; exact Nat.lt_of_succ_lt_succ hi
        have hsub := hfr j hj
        simp only [List.size_toArray, List.getElem_toArray, List.getElem_cons_succ] at hsub ⊢
        simpa [Nat.add_lt_add_iff_right] using hsub
    · simp only [b0, v', done] at hdone
      simp only [hdone, ↓reduceIte]
      refine ⟨by simp, by simp, by simp, ?_⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.size_toArray, List.length_singleton, Nat.lt_irrefl, ↓reduceIte,
        List.getElem_toArray, List.getElem_cons_zero]
      exact u8_and_128_eq_zero_of_lt _ (i64_low7_lt v)

private theorem encodeSleb64Aux_eq_of_fits :
    ∀ (k m : Nat) (v : I64),
      k ≤ m → slebFits k v → encodeSleb64Aux m v = encodeSleb64Aux k v
  | 0, _, _, _, hfit => by have := hfit.1; omega
  | k + 1, m, v, hkm, hfit => by
    cases m with
    | zero => omega
    | succ m' =>
      unfold encodeSleb64Aux
      let b0 : U8 := i64ToU8 (v &&& (127 : I64))
      let v' : I64 := v >>> (7 : I64)
      let done : Bool :=
        ((v' == (0 : I64)) && ((b0 &&& (64 : U8)) == (0 : U8))) ||
        ((v' == (-((1 : I64)))) && ((b0 &&& (64 : U8)) != (0 : U8)))
      cases hdone : done
      · simp only [b0, v', done] at hdone
        simp only [hdone, Bool.false_eq_true, ↓reduceIte]
        have hnotdone : ¬ ((v' = (0 : I64) ∧ v.toBitVec.getLsbD 6 = false) ∨
                           (v' = (-((1 : I64))) ∧ v.toBitVec.getLsbD 6 = true)) := by
          intro h; have := (sleb_done_iff v).mpr h; rw [hdone] at this; exact Bool.false_ne_true this
        rw [encodeSleb64Aux_eq_of_fits k m' v' (by omega) (slebFits_step k v hfit hnotdone)]
      · simp only [b0, v', done] at hdone
        simp [hdone]

/-- Theorem 13: `write_sleb64` emits the exact canonical `encodeSleb64 v` for ALL `v : I64`
    with `fuel ≥ 10`, length in `[1, 10]`, and valid LEB128 framing. -/
theorem write_sleb64_exact_and_len (fuel : Nat) (hfuel : 10 ≤ fuel) (buf : OdinSlice U8) (v : I64) :
    write_sleb64 fuel (some buf) v = Result.ok (some (buf ++ encodeSleb64 v)) ∧
    1 ≤ (encodeSleb64 v).size ∧
    (encodeSleb64 v).size ≤ 10 ∧
    hasLebFraming (encodeSleb64 v) := by
  obtain ⟨hge, hle, hfr⟩ := encodeSleb64Aux_len_and_framing 10 v (slebFits_10 v)
  refine ⟨?_, by simp [encodeSleb64]; omega, by simp [encodeSleb64]; omega, hfr⟩
  unfold write_sleb64 encodeSleb64
  have hlp := write_sleb64_loop 10 fuel buf v hfuel (slebFits_10 v)
  dsimp only
  rw [show whileLoop fuel _ _ (some buf, v) = Result.ok (LoopOut.done (some (buf ++ (encodeSleb64Aux 10 v).toArray), if v.toBitVec.getLsbD 63 then (-((1 : I64))) else (0 : I64))) from hlp]
  rfl

private theorem u64_or_sleb_chunk_bit (acc : U64) (v : I64) (i : Nat) (hi : i < 10)
    (hacc : ∀ j < 64, acc.toBitVec.getLsbD j = (decide (j < 7 * i) && v.toBitVec.getLsbD j))
    (j : Nat) (hj : j < 64) :
    (acc ||| (u8ToU64 (i64ToU8 ((v >>> Int64.ofInt ((7 * i : Nat) : Int)) &&& (127 : I64))) <<<
      u32ToU64 (UInt32.ofNat (7 * i)))).toBitVec.getLsbD j =
      (decide (j < 7 * (i + 1)) && v.toBitVec.getLsbD j) := by
  have hsh : (u32ToU64 (UInt32.ofNat (7 * i))).toNat = 7 * i := by
    rw [u32ToU64, UInt32.toNat_toUInt64, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hsh64 : (7 * i) % 64 = 7 * i := Nat.mod_eq_of_lt (by omega)
  have htb : ∀ (u : U64) (k : Nat), u.toBitVec.getLsbD k = u.toNat.testBit k := fun u k => by
    rw [BitVec.getLsbD, UInt64.toNat_toBitVec]
  rw [htb, UInt64.toNat_or, Nat.testBit_or, ← htb, hacc j hj,
      UInt64.toNat_shiftLeft, hsh, hsh64, Nat.testBit_mod_two_pow,
      show decide (j < 64) = true from decide_eq_true hj, Bool.true_and, Nat.testBit_shiftLeft]
  by_cases hlt1 : j < 7 * i
  · simp [hlt1, show ¬ (7 * i ≤ j) by omega, show j < 7 * (i + 1) by omega]
  · have hge : 7 * i ≤ j := by omega
    simp only [hlt1, decide_false, Bool.false_and, Bool.false_or, hge, decide_true, Bool.true_and]
    rw [u8ToU64, UInt8.toNat_toUInt64, i64_low7_bit]
    by_cases hlt2 : j < 7 * (i + 1)
    · have hj7 : j - 7 * i < 7 := by omega
      simp only [hlt2, hj7, decide_true, Bool.true_and]
      rw [i64_shr_getLsbD v (7 * i) (by omega) (j - 7 * i) (by omega)]
      simp [show 7 * i + (j - 7 * i) = j by omega, hj]
    · simp [hlt2, show ¬ (j - 7 * i < 7) by omega]

private theorem u64_signext_bit (acc : U64) (v : I64) (sh : Nat) (hsh : sh < 64)
    (hacc : ∀ j < 64, acc.toBitVec.getLsbD j = (decide (j < sh) && v.toBitVec.getLsbD j))
    (hsgn : ∀ j, sh ≤ j → j < 64 → v.toBitVec.getLsbD j = true) :
    u64ToI64 (acc ||| ((~~~(0 : U64)) <<< u32ToU64 (UInt32.ofNat sh))) = v := by
  apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hshn : (u32ToU64 (UInt32.ofNat sh)).toNat = sh := by
    rw [u32ToU64, UInt32.toNat_toUInt64, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hsh64 : sh % 64 = sh := Nat.mod_eq_of_lt hsh
  have hones : (~~~(0 : U64)).toBitVec = BitVec.allOnes 64 := by decide
  have htb : ∀ (u : U64) (k : Nat), u.toBitVec.getLsbD k = u.toNat.testBit k := fun u k => by
    rw [BitVec.getLsbD, UInt64.toNat_toBitVec]
  change (acc ||| ((~~~(0 : U64)) <<< u32ToU64 (UInt32.ofNat sh))).toBitVec.getLsbD j = _
  rw [htb, UInt64.toNat_or, Nat.testBit_or, ← htb, hacc j hj,
      UInt64.toNat_shiftLeft, hshn, hsh64, Nat.testBit_mod_two_pow,
      show decide (j < 64) = true from decide_eq_true hj, Bool.true_and, Nat.testBit_shiftLeft]
  by_cases hjlt : j < sh
  · simp [hjlt, show ¬ (sh ≤ j) by omega]
  · simp only [hjlt, decide_false, Bool.false_and, Bool.false_or,
      show sh ≤ j by omega, decide_true, Bool.true_and]
    have hbit : (~~~(0 : U64)).toNat.testBit (j - sh) = true := by
      rw [← htb, hones, BitVec.getLsbD_allOnes]; exact decide_eq_true (by omega)
    rw [hbit, hsgn j (by omega) hj]

private abbrev readSleb64Body :
    I64 → (Option Reader × U64 × U32) → Result (LoopStep (Option Reader × U64 × U32) ((I64 × Error) × Option Reader)) :=
  fun (i : I64) (__bst_68 : Option Reader × U64 × U32) => do
    let (__bst_68_r, __bst_68_result, __bst_68_shift) := __bst_68
    let mut r : Option Reader := __bst_68_r
    let mut result : U64 := __bst_68_result
    let mut shift : U32 := __bst_68_shift
    let __mcall_69 := (← read_byte r)
    r := __mcall_69.2
    let __tup_70 := __mcall_69.1
    let mut b : U8 := __tup_70.1
    let mut err : Error := __tup_70.2
    if err != Error.None then do
      return LoopStep.ret (((0 : I64), err), r)
    let __asgn_71 : U64 := (← u64Shl (u8ToU64 (b &&& (127 : U8))) (u32ToU64 shift))
    let __upd_72 : U64 := result ||| __asgn_71
    result := __upd_72
    let __asgn_73 : U32 := (7 : U32)
    let __upd_74 : U32 := shift + __asgn_73
    shift := __upd_74
    if (b &&& (128 : U8)) == (0 : U8) then do
      if i == (9 : I64) then do
        if (b != (0 : U8)) && (b != (127 : U8)) then do
          return LoopStep.ret (((0 : I64), Error.LEB_Overflow), r)
      if (shift < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8)) then do
        let __asgn_75 : U64 := (← u64Shl (~~~(0 : U64)) (u32ToU64 shift))
        let __upd_76 : U64 := result ||| __asgn_75
        result := __upd_76
      return LoopStep.ret ((u64ToI64 result, Error.None), r)
    return LoopStep.cont (r, result, shift)

private theorem read_sleb64_roundtrip_aux :
    ∀ (rem i : Nat) (pre suf : OdinSlice U8) (v : I64) (acc : U64),
      i + rem = 10 →
      1 ≤ rem →
      slebFits rem (v >>> Int64.ofInt ((7 * i : Nat) : Int)) →
      let tail := (encodeSleb64Aux rem (v >>> Int64.ofInt ((7 * i : Nat) : Int))).toArray
      let data := pre ++ tail ++ suf
      (data.size : Int) ≤ i64MaxInt →
      (∀ j < 64, acc.toBitVec.getLsbD j = (decide (j < 7 * i) && v.toBitVec.getLsbD j)) →
      rangeLoopNat (i : Int) rem
        (some { data := data, pos := Int64.ofInt (pre.size : Int) }, acc, UInt32.ofNat (7 * i))
        readSleb64Body =
      Result.ok (LoopOut.ret ((v, Error.None),
        some { data := data, pos := Int64.ofInt ((pre.size + tail.size : Nat) : Int) }))
  | 0, _, _, _, _, _, _, hrem, _, _, _ => by omega
  | rem + 1, i, pre, suf, v, acc, hsum, _, hfit, hsize, hacc => by
    let tail := (encodeSleb64Aux (rem + 1) (v >>> Int64.ofInt ((7 * i : Nat) : Int))).toArray
    let data := pre ++ tail ++ suf
    change rangeLoopNat (i : Int) (rem + 1) (some (Reader.mk data (Int64.ofInt (pre.size : Int))), acc, UInt32.ofNat (7 * i)) readSleb64Body = Result.ok (LoopOut.ret ((v, Error.None), some (Reader.mk data (Int64.ofInt ((pre.size + tail.size : Nat) : Int)))))
    unfold rangeLoopNat readSleb64Body
    let vr : I64 := v >>> Int64.ofInt ((7 * i : Nat) : Int)
    have htail_pos : 1 ≤ tail.size := by
      have := (encodeSleb64Aux_len_and_framing (rem + 1) vr hfit).1
      simpa [tail, vr] using this
    have hsize_d : (data.size : Int) ≤ i64MaxInt := hsize
    have hposInt : (Int64.ofInt (pre.size : Int)).toInt = (pre.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by
        have : pre.size ≤ data.size := by simp [data]
        unfold i64MaxInt at hsize_d; omega)
    have hv_r : validReader { data := data, pos := Int64.ofInt (pre.size : Int) } :=
      ⟨hsize_d, by show 0 ≤ (Int64.ofInt (pre.size : Int)).toInt; rw [hposInt]; omega,
        by show (Int64.ofInt (pre.size : Int)).toInt ≤ (data.size : Int)
           rw [hposInt]; have : pre.size ≤ data.size := by simp [data]
           omega⟩
    have hlt_r : (Int64.ofInt (pre.size : Int)).toInt < (data.size : Int) := by
      rw [hposInt]; simp only [data, Array.size_append]; omega
    have hrb := read_byte_some_lt hv_r hlt_r
    have hidx0 : (Int64.ofInt (pre.size : Int)).toInt.toNat = pre.size := by rw [hposInt]; omega
    have hbyte_eq : data[(Int64.ofInt (pre.size : Int)).toInt.toNat]'(by omega) =
        tail[0]'(by omega) := by
      simp only [hidx0]; exact array_getElem_middle pre tail suf 0 (by omega)
    rw [hbyte_eq] at hrb
    have hshl : ∀ (x : U8), u64Shl (u8ToU64 x) (u32ToU64 (UInt32.ofNat (7 * i))) =
        Result.ok (u8ToU64 x <<< u32ToU64 (UInt32.ofNat (7 * i))) := fun x =>
      u64Shl_ok (by rw [u32ToU64, UInt32.toNat_toUInt64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
    have hsh7 : UInt32.ofNat (7 * i) + (7 : U32) = UInt32.ofNat (7 * (i + 1)) := by
      apply UInt32.toNat_inj.mp
      simp [UInt32.toNat_add, UInt32.toNat_ofNat']; omega
    have hpos1 : Int64.ofInt (pre.size : Int) + (1 : I64) = Int64.ofInt ((pre.size + 1 : Nat) : Int) := by
      apply Int64.toInt_inj.mp
      have h1 : (1 : I64).toInt = 1 := by decide
      have hdsz : data.size = pre.size + tail.size + suf.size := by simp only [data, Array.size_append]
      have hlt_max : (pre.size : Int) + 1 < 2 ^ 63 := by unfold i64MaxInt at hsize_d; omega
      rw [i64_add_toInt_of_range (by rw [hposInt, h1]; omega) (by rw [hposInt, h1]; omega),
          hposInt, h1, i64_ofInt_toInt_of_range (by omega) (by omega)]
      omega
    let b0 : U8 := i64ToU8 (vr &&& (127 : I64))
    let vr' : I64 := vr >>> (7 : I64)
    let done : Bool :=
      ((vr' == (0 : I64)) && ((b0 &&& (64 : U8)) == (0 : U8))) ||
      ((vr' == (-((1 : I64)))) && ((b0 &&& (64 : U8)) != (0 : U8)))
    cases hdone : done
    · simp only [b0, vr', done] at hdone
      have hnotdone : ¬ ((vr' = (0 : I64) ∧ vr.toBitVec.getLsbD 6 = false) ∨
                         (vr' = (-((1 : I64))) ∧ vr.toBitVec.getLsbD 6 = true)) := by
        intro h; have := (sleb_done_iff vr).mpr h; rw [hdone] at this; exact Bool.false_ne_true this
      have hfit' := slebFits_step rem vr hfit hnotdone
      have hrem1 : 1 ≤ rem := hfit'.1
      have hvr_next : vr' = v >>> Int64.ofInt ((7 * (i + 1) : Nat) : Int) := by
        change (v >>> Int64.ofInt ((7 * i : Nat) : Int)) >>> Int64.ofInt ((7 : Nat) : Int) = _
        rw [i64_shr_add v (7 * i) 7 (by omega)]; congr 2
      let rest := (encodeSleb64Aux rem vr').toArray
      have htail_eq : tail = #[b0 ||| (128 : U8)] ++ rest := by
        simp only [tail, vr, encodeSleb64Aux, hdone, Bool.false_eq_true, ↓reduceIte, rest, b0, vr']
        apply Array.toList_inj.mp; simp
      have ht0 : tail[0]'(by omega) = b0 ||| (128 : U8) := by
        simp [htail_eq]
      have hcont : ((tail[0]'(by omega) &&& (128 : U8)) == (0 : U8)) = false := by
        rw [ht0]; exact beq_false_of_ne (u8_or_128_and_128_ne_zero b0)
      have hmask : (tail[0]'(by omega) &&& (127 : U8)) = b0 := by
        rw [ht0]; exact u8_or_128_and_127 b0 (i64_low7_lt vr)
      have hdata_eq : pre ++ tail ++ suf = (pre.push (b0 ||| (128 : U8))) ++
          (encodeSleb64Aux rem (v >>> Int64.ofInt ((7 * (i + 1) : Nat) : Int))).toArray ++ suf := by
        rw [htail_eq, ← hvr_next]; apply Array.toList_inj.mp; simp [Array.toList_push, List.append_assoc, rest]
      have hpre_sz : (pre.push (b0 ||| (128 : U8))).size = pre.size + 1 := by simp
      have htail_sz : tail.size = 1 + (encodeSleb64Aux rem (v >>> Int64.ofInt ((7 * (i + 1) : Nat) : Int))).toArray.size := by
        rw [htail_eq, ← hvr_next]; simp only [Array.size_append, List.size_toArray, List.length_singleton, rest]
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hshl, hsh7, hcont, hmask, hpos1, result_pure]
      have hih := read_sleb64_roundtrip_aux rem (i + 1) (pre.push (b0 ||| (128 : U8))) suf v
        (acc ||| (u8ToU64 b0 <<< u32ToU64 (UInt32.ofNat (7 * i)))) (by omega) hrem1
        (by rw [← hvr_next]; exact hfit')
        (by rw [← hdata_eq]; exact hsize)
        (fun j hj => u64_or_sleb_chunk_bit acc v i (by omega) hacc j hj)
      rw [show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega]
      rw [hpre_sz] at hih
      change rangeLoopNat _ _ (some (Reader.mk (pre ++ tail ++ suf) _), _, _) _ = Result.ok (LoopOut.ret (_, some (Reader.mk (pre ++ tail ++ suf) _)))
      rw [hdata_eq, htail_sz, ← Nat.add_assoc]
      exact hih
    · simp only [b0, vr', done] at hdone
      have hd := (sleb_done_iff vr).mp hdone
      have htail_eq : tail = #[b0] := by
        simp only [tail, vr, encodeSleb64Aux, hdone, ↓reduceIte, b0, vr']
      have ht0 : tail[0]'(by omega) = b0 := by simp [htail_eq]
      have htail_sz : tail.size = 1 := by simp [htail_eq]
      have hterm : ((b0 &&& (128 : U8)) == (0 : U8)) = true :=
        beq_iff_eq.mpr (u8_and_128_eq_zero_of_lt b0 (i64_low7_lt vr))
      have hmask : (b0 &&& (127 : U8)) = b0 := by
        apply UInt8.toNat_inj.mp; rw [UInt8.toNat_and]
        have : (127 : U8).toNat = 2 ^ 7 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt (i64_low7_lt vr)
      let acc' : U64 := acc ||| (u8ToU64 b0 <<< u32ToU64 (UInt32.ofNat (7 * i)))
      have hacc' : ∀ j < 64, acc'.toBitVec.getLsbD j = (decide (j < 7 * (i + 1)) && v.toBitVec.getLsbD j) :=
        fun j hj => u64_or_sleb_chunk_bit acc v i (by omega) hacc j hj
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, ht0, hshl, hsh7, hterm, hmask, hpos1]
      by_cases hi9 : i = 9
      · subst hi9
        have h9eq : (Int64.ofInt ((9 : Nat) : Int) == (9 : I64)) = true := rfl
        have hb0_ok : b0 = (0 : U8) ∨ b0 = (127 : U8) := by
          cases hsgn : v.toBitVec.getLsbD 63
          · left
            apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
            change (i64ToU8 ((v >>> Int64.ofInt ((7 * 9 : Nat) : Int)) &&& (127 : I64))).toNat.testBit k = _
            rw [i64_low7_bit]
            have h0k : (0 : U8).toNat.testBit k = false := by simp
            rw [h0k]
            by_cases hk : k < 7
            · rw [i64_shr_getLsbD v 63 (by omega) k (by omega)]
              cases k with
              | zero => simp only [Nat.add_zero, show (63 : Nat) < 64 by omega, ↓reduceIte, hsgn, decide_true, Bool.true_and, show (0 : Nat) < 7 by omega]
              | succ k' => simp only [show ¬ (63 + (k' + 1) < 64) by omega, ↓reduceIte, hsgn, hk, decide_true, Bool.true_and]
            · simp [hk]
          · right
            apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
            change (i64ToU8 ((v >>> Int64.ofInt ((7 * 9 : Nat) : Int)) &&& (127 : I64))).toNat.testBit k = _
            rw [i64_low7_bit]
            have h127k : (127 : U8).toNat.testBit k = decide (k < 7) := by
              have : (127 : U8).toNat = 2 ^ 7 - 1 := rfl
              rw [this, Nat.testBit_two_pow_sub_one]
            rw [h127k]
            by_cases hk : k < 7
            · rw [i64_shr_getLsbD v 63 (by omega) k (by omega)]
              cases k with
              | zero => simp only [Nat.add_zero, show (63 : Nat) < 64 by omega, ↓reduceIte, hsgn, decide_true, Bool.true_and, show (0 : Nat) < 7 by omega]
              | succ k' => simp only [show ¬ (63 + (k' + 1) < 64) by omega, ↓reduceIte, hsgn, hk, decide_true, Bool.true_and]
            · simp [hk]
        have hnotov : ((b0 != (0 : U8)) && (b0 != (127 : U8))) = false := by
          rcases hb0_ok with h | h <;> simp [h]
        have hnotlt64 : decide (UInt32.ofNat (7 * (9 + 1)) < (64 : U32)) = false := by decide
        have hacc'_eq : u64ToI64 acc' = v := by
          apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
          change acc'.toBitVec.getLsbD j = v.toBitVec.getLsbD j
          rw [hacc' j hj]; simp [show j < 7 * (9 + 1) by omega]
        dsimp only [acc'] at hacc'_eq
        simp only [h9eq, ↓reduceIte, hnotov, Bool.false_eq_true, hnotlt64, Bool.false_and,
          result_pure, result_bind_ok, hacc'_eq, htail_sz]
      · have hnot9 : (Int64.ofInt (i : Int) == (9 : I64)) = false := by
          apply beq_false_of_ne; intro hc
          have := congrArg Int64.toInt hc
          rw [i64_ofInt_toInt_of_range (by omega) (by omega)] at this
          have h9 : (9 : I64).toInt = 9 := by decide
          omega
        have hlt64 : decide (UInt32.ofNat (7 * (i + 1)) < (64 : U32)) = true := by
          apply decide_eq_true
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have h64 : (64 : U32).toNat = 64 := rfl
          omega
        have hvr_next : vr' = v >>> Int64.ofInt ((7 * (i + 1) : Nat) : Int) := by
          change (v >>> Int64.ofInt ((7 * i : Nat) : Int)) >>> Int64.ofInt ((7 : Nat) : Int) = _
          rw [i64_shr_add v (7 * i) 7 (by omega)]; congr 2
        simp only [hnot9, Bool.false_eq_true, ↓reduceIte, hlt64, Bool.true_and]
        rcases hd with ⟨hv0, hbit6⟩ | ⟨hvm1, hbit6⟩
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = false := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = true at h; simp [bne, h]
          have hacc'_eq : u64ToI64 acc' = v := by
            apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
            change acc'.toBitVec.getLsbD j = v.toBitVec.getLsbD j
            rw [hacc' j hj]
            by_cases hjlt : j < 7 * (i + 1)
            · simp [hjlt]
            · simp only [hjlt, decide_false, Bool.false_and]
              have hbits := (i64_eq_zero_iff_bits _).mp (hvr_next.symm.trans hv0)
              have hjb := hbits (j - 7 * (i + 1)) (by omega)
              rw [i64_shr_getLsbD v (7 * (i + 1)) (by omega) (j - 7 * (i + 1)) (by omega)] at hjb
              simp only [show 7 * (i + 1) + (j - 7 * (i + 1)) = j by omega, hj, ↓reduceIte] at hjb
              exact hjb.symm
          dsimp only [acc'] at hacc'_eq
          simp only [hb64, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok, hacc'_eq, htail_sz]
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = true := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = false at h; simp [bne, h]
          have hshl2 : u64Shl (~~~(0 : U64)) (u32ToU64 (UInt32.ofNat (7 * (i + 1)))) =
              Result.ok ((~~~(0 : U64)) <<< u32ToU64 (UInt32.ofNat (7 * (i + 1)))) :=
            u64Shl_ok (by rw [u32ToU64, UInt32.toNat_toUInt64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
          have hres := u64_signext_bit acc' v (7 * (i + 1)) (by omega) hacc' (fun j hj1 hj2 => by
            have hbits := (i64_eq_neg1_iff_bits _).mp (hvr_next.symm.trans hvm1)
            have hjb := hbits (j - 7 * (i + 1)) (by omega)
            rw [i64_shr_getLsbD v (7 * (i + 1)) (by omega) (j - 7 * (i + 1)) (by omega)] at hjb
            simp only [show 7 * (i + 1) + (j - 7 * (i + 1)) = j by omega, hj2, ↓reduceIte] at hjb
            exact hjb)
          dsimp only [acc'] at hres
          simp only [hb64, ↓reduceIte, hshl2, result_bind_ok, result_pure, hres, htail_sz]

/-- Theorem 14 (Exact Universal Round-Trip Bijection for `i64` SLEB128):
    For ALL `v : I64` and arbitrary `pre`, `suf`, `write_sleb64` followed by `read_sleb64`
    recovers `v` with `.None` and exact cursor advancement. -/
theorem read_sleb64_write_sleb64_roundtrip (fuel : Nat) (hfuel : 10 ≤ fuel)
    (pre suf : OdinSlice U8) (v : I64)
    (hsize : ((pre ++ encodeSleb64 v ++ suf).size : Int) ≤ i64MaxInt) :
    ∃ buf : OdinSlice U8,
      write_sleb64 fuel (some pre) v = Result.ok (some buf) ∧
      buf = pre ++ encodeSleb64 v ∧
      read_sleb64 (some { data := buf ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
        Result.ok ((v, Error.None),
          some { data := buf ++ suf, pos := Int64.ofInt ((pre.size + (encodeSleb64 v).size : Nat) : Int) }) := by
  have hw := (write_sleb64_exact_and_len fuel hfuel pre v).1
  refine ⟨pre ++ encodeSleb64 v, hw, rfl, ?_⟩
  unfold read_sleb64 rangeLoop
  have h010 : (0 : I64).toInt < (10 : I64).toInt := by decide
  have hdiff : ((10 : I64).toInt - (0 : I64).toInt).toNat = 10 := by decide
  have h0i : (0 : I64).toInt = (0 : Int) := by decide
  simp only [h010, ↓reduceIte, hdiff]
  rw [h0i]
  have hshr0 : v >>> Int64.ofInt ((7 * 0 : Nat) : Int) = v := by
    apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [i64_shr_getLsbD v 0 (by omega) j hj]; simp [hj]
  have hacc0 : ∀ j < 64, (0 : U64).toBitVec.getLsbD j = (decide (j < 7 * 0) && v.toBitVec.getLsbD j) := by
    intro j _; simp
  have haux := read_sleb64_roundtrip_aux 10 0 pre suf v (0 : U64) rfl (by omega)
    (by rw [hshr0]; exact slebFits_10 v)
    (by simpa [encodeSleb64, hshr0] using hsize) hacc0
  have haux' : rangeLoopNat (0 : Int) 10
      (some { data := pre ++ encodeSleb64 v ++ suf, pos := Int64.ofInt (pre.size : Int) }, (0 : U64), (0 : U32))
      readSleb64Body =
      Result.ok (LoopOut.ret ((v, Error.None),
        some { data := pre ++ encodeSleb64 v ++ suf,
               pos := Int64.ofInt ((pre.size + (encodeSleb64 v).size : Nat) : Int) })) := by
    simpa [encodeSleb64, hshr0] using haux
  rw [haux']; rfl

private theorem read_sleb64_loop_ub_free :
    ∀ (rem i : Nat) (r : Reader) (acc : U64),
      i + rem = 10 →
      validReader r →
      ∃ out : LoopOut (Option Reader × U64 × U32) ((I64 × Error) × Option Reader),
        rangeLoopNat (i : Int) rem (some r, acc, UInt32.ofNat (7 * i)) readSleb64Body = Result.ok out ∧
        (match out with
         | .ret ((_, _), ro) => ∃ r', ro = some r' ∧ validReader r'
         | .done (ro, _, _) => ∃ r', ro = some r' ∧ validReader r')
  | 0, _, r, acc, _, hv => ⟨LoopOut.done (some r, acc, _), rfl, r, rfl, hv⟩
  | rem + 1, i, r, acc, hsum, hv => by
    unfold rangeLoopNat readSleb64Body
    by_cases hlt : r.pos.toInt < (r.data.size : Int)
    · obtain ⟨b, r', hrb, hv', _, _, _⟩ := (read_byte_exact_and_eof r hv).2.1 hlt
      have hshl : u64Shl (u8ToU64 (b &&& (127 : U8))) (u32ToU64 (UInt32.ofNat (7 * i))) =
          Result.ok (u8ToU64 (b &&& (127 : U8)) <<< u32ToU64 (UInt32.ofNat (7 * i))) :=
        u64Shl_ok (by rw [u32ToU64, UInt32.toNat_toUInt64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
      have hsh7 : UInt32.ofNat (7 * i) + (7 : U32) = UInt32.ofNat (7 * (i + 1)) := by
        apply UInt32.toNat_inj.mp
        simp [UInt32.toNat_add, UInt32.toNat_ofNat']; omega
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hshl, hsh7]
      by_cases hterm : ((b &&& (128 : U8)) == (0 : U8)) = true
      · simp only [hterm, ↓reduceIte]
        by_cases hi9 : (Int64.ofInt (i : Int) == (9 : I64)) = true
        · have hi9' : i = 9 := by
            have := congrArg Int64.toInt (beq_iff_eq.mp hi9)
            rw [i64_ofInt_toInt_of_range (by omega) (by omega)] at this
            have h9 : (9 : I64).toInt = 9 := by decide
            omega
          subst hi9'
          simp only [hi9, ↓reduceIte]
          by_cases hnb : ((b != (0 : U8)) && (b != (127 : U8))) = true
          · simp only [hnb, ↓reduceIte, result_pure]; exact ⟨_, rfl, r', rfl, hv'⟩
          · have hnotlt : decide (UInt32.ofNat (7 * (9 + 1)) < (64 : U32)) = false := by decide
            simp only [hnb, hnotlt, Bool.false_eq_true, Bool.false_and, ↓reduceIte,
              result_pure, result_bind_ok]
            exact ⟨_, rfl, r', rfl, hv'⟩
        · have hnot9 : (Int64.ofInt (i : Int) == (9 : I64)) = false := Bool.eq_false_iff.mpr hi9
          have hi_lt9 : i < 9 := by
            by_cases hlt9 : i < 9
            · exact hlt9
            · exfalso
              have hi9e : i = 9 := by omega
              subst hi9e
              exact hi9 rfl
          simp only [hnot9, Bool.false_eq_true, ↓reduceIte]
          by_cases hse : (decide (UInt32.ofNat (7 * (i + 1)) < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8))) = true
          · have hshl2 : u64Shl (~~~(0 : U64)) (u32ToU64 (UInt32.ofNat (7 * (i + 1)))) =
                Result.ok ((~~~(0 : U64)) <<< u32ToU64 (UInt32.ofNat (7 * (i + 1)))) :=
              u64Shl_ok (by rw [u32ToU64, UInt32.toNat_toUInt64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
            simp only [hse, ↓reduceIte, hshl2, result_bind_ok, result_pure]; exact ⟨_, rfl, r', rfl, hv'⟩
          · simp only [hse, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]; exact ⟨_, rfl, r', rfl, hv'⟩
      · simp only [hterm, Bool.false_eq_true, ↓reduceIte, result_pure]
        rw [show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega]
        exact read_sleb64_loop_ub_free rem (i + 1) r' _ (by omega) hv'
    · have heof : r.pos.toInt = (r.data.size : Int) := by have ⟨_, _, hle⟩ := hv; omega
      dsimp only
      rw [read_byte_some_eof hv heof]
      simp only [result_bind_ok, show (Error.Unexpected_EOF != Error.None) = true from rfl,
        ↓reduceIte, result_pure]
      exact ⟨_, rfl, r, rfl, hv⟩

/-- Theorem 15: `read_sleb64` is universally UB-free on all valid readers and fails closed on
    truncated, overlong >10-byte, and non-canonical 10th-byte (`b9 ∉ {0x00, 0x7F}`) inputs. -/
theorem read_sleb64_ub_free_and_fail_closed (r : Reader) (hv : validReader r) :
    (∃ v : I64, ∃ err : Error, ∃ r' : Reader,
      read_sleb64 (some r) = Result.ok ((v, err), some r') ∧ validReader r') ∧
    (read_sleb64 (some { data := #[], pos := (0 : I64) }) =
      Result.ok (((0 : I64), Error.Unexpected_EOF), some { data := #[], pos := (0 : I64) })) ∧
    (∀ b9 : U8, b9 ≠ (0 : U8) → b9 ≠ (127 : U8) →
      read_sleb64 (some { data := #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), (128 : U8),
                                    (128 : U8), (128 : U8), (128 : U8), (128 : U8), b9], pos := (0 : I64) }) =
        Result.ok (((0 : I64), Error.LEB_Overflow),
          some { data := #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), (128 : U8),
                           (128 : U8), (128 : U8), (128 : U8), (128 : U8), b9], pos := (10 : I64) })) := by
  refine ⟨?_, by decide, ?_⟩
  · unfold read_sleb64 rangeLoop
    have h010 : (0 : I64).toInt < (10 : I64).toInt := by decide
    have hdiff : ((10 : I64).toInt - (0 : I64).toInt).toNat = 10 := by decide
    have h0i : (0 : I64).toInt = (0 : Int) := by decide
    simp only [h010, ↓reduceIte, hdiff]
    rw [h0i]
    obtain ⟨out, hout, hval⟩ := read_sleb64_loop_ub_free 10 0 r (0 : U64) rfl hv
    have hout' : rangeLoopNat (0 : Int) 10 (some r, (0 : U64), (0 : U32)) readSleb64Body = Result.ok out := hout
    rw [hout']
    cases out with
    | ret p =>
      obtain ⟨⟨v, err⟩, ro⟩ := p; obtain ⟨r', rfl, hv'⟩ := hval
      exact ⟨v, err, r', rfl, hv'⟩
    | done s =>
      obtain ⟨ro, _, _⟩ := s; obtain ⟨r', rfl, hv'⟩ := hval
      exact ⟨(0 : I64), Error.LEB_Overflow, r', rfl, hv'⟩
  · intro b9 hne0 hne127
    let d : OdinSlice U8 := #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), (128 : U8),
                              (128 : U8), (128 : U8), (128 : U8), (128 : U8), b9]
    have r0 : read_byte (some { data := d, pos := (0 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (1 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r1 : read_byte (some { data := d, pos := (1 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (2 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r2 : read_byte (some { data := d, pos := (2 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (3 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r3 : read_byte (some { data := d, pos := (3 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (4 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r4 : read_byte (some { data := d, pos := (4 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (5 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r5 : read_byte (some { data := d, pos := (5 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (6 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r6 : read_byte (some { data := d, pos := (6 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (7 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r7 : read_byte (some { data := d, pos := (7 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (8 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r8 : read_byte (some { data := d, pos := (8 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (9 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have r9 : read_byte (some { data := d, pos := (9 : I64) }) = Result.ok ((b9, Error.None), some { data := d, pos := (10 : I64) }) := read_byte_at (n := 10) rfl (by decide) (by decide) (by decide) rfl
    have hne0' : (b9 != (0 : U8)) = true := by simp [bne, beq_false_of_ne hne0]
    have hne127' : (b9 != (127 : U8)) = true := by simp [bne, beq_false_of_ne hne127]
    have hsh63 : u64Shl (u8ToU64 (b9 &&& (127 : U8))) (u32ToU64 (63 : U32)) =
        Result.ok (u8ToU64 (b9 &&& (127 : U8)) <<< u32ToU64 (63 : U32)) := u64Shl_ok (by decide)
    change read_sleb64 (some { data := d, pos := (0 : I64) }) = Result.ok (((0 : I64), Error.LEB_Overflow), some { data := d, pos := (10 : I64) })
    unfold read_sleb64 rangeLoop
    simp only [show (0 : I64).toInt < (10 : I64).toInt by decide, ↓reduceIte,
      show ((10 : I64).toInt - (0 : I64).toInt).toNat = 10 by decide]
    rw [show (0 : I64).toInt = (0 : Int) by decide]
    by_cases hmsb : ((b9 &&& (128 : U8)) == (0 : U8)) = true
    · simp only [rangeLoopNat, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, result_bind_ok, result_pure, hsh63, hmsb, hne0', hne127',
        show (Error.None != Error.None) = false from rfl,
        show (((128 : U8) &&& (128 : U8)) == (0 : U8)) = false by decide,
        show (((128 : U8) &&& (127 : U8))) = (0 : U8) by decide,
        show (Int64.ofInt (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) == (9 : I64)) = true by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (0 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (7 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (14 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (21 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (28 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (35 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (42 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (49 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (56 : U32)) = Result.ok (0 : U64) by decide,
        show ((0 : U64) ||| (0 : U64)) = (0 : U64) by decide,
        show ((0 : U32) + (7 : U32)) = (7 : U32) by decide,
        show ((7 : U32) + (7 : U32)) = (14 : U32) by decide,
        show ((14 : U32) + (7 : U32)) = (21 : U32) by decide,
        show ((21 : U32) + (7 : U32)) = (28 : U32) by decide,
        show ((28 : U32) + (7 : U32)) = (35 : U32) by decide,
        show ((35 : U32) + (7 : U32)) = (42 : U32) by decide,
        show ((42 : U32) + (7 : U32)) = (49 : U32) by decide,
        show ((49 : U32) + (7 : U32)) = (56 : U32) by decide,
        show ((56 : U32) + (7 : U32)) = (63 : U32) by decide,
        Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    · have hmsb' : ((b9 &&& (128 : U8)) == (0 : U8)) = false := Bool.eq_false_iff.mpr hmsb
      simp only [rangeLoopNat, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, result_bind_ok, result_pure, hsh63, hmsb',
        show (Error.None != Error.None) = false from rfl,
        show (((128 : U8) &&& (128 : U8)) == (0 : U8)) = false by decide,
        show (((128 : U8) &&& (127 : U8))) = (0 : U8) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (0 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (7 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (14 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (21 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (28 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (35 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (42 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (49 : U32)) = Result.ok (0 : U64) by decide,
        show u64Shl (u8ToU64 (0 : U8)) (u32ToU64 (56 : U32)) = Result.ok (0 : U64) by decide,
        show ((0 : U64) ||| (0 : U64)) = (0 : U64) by decide,
        show ((0 : U32) + (7 : U32)) = (7 : U32) by decide,
        show ((7 : U32) + (7 : U32)) = (14 : U32) by decide,
        show ((14 : U32) + (7 : U32)) = (21 : U32) by decide,
        show ((21 : U32) + (7 : U32)) = (28 : U32) by decide,
        show ((28 : U32) + (7 : U32)) = (35 : U32) by decide,
        show ((35 : U32) + (7 : U32)) = (42 : U32) by decide,
        show ((42 : U32) + (7 : U32)) = (49 : U32) by decide,
        show ((49 : U32) + (7 : U32)) = (56 : U32) by decide,
        show ((56 : U32) + (7 : U32)) = (63 : U32) by decide,
        Bool.false_eq_true, ↓reduceIte]

/-! ### Shared 5-byte signed LEB128 (`sleb32` & `sleb33`) bit lemmas & round-trips -/

private theorem i64_or_sleb_chunk_bit (acc v : I64) (i : Nat) (hi : i < 5)
    (hacc : ∀ j < 64, acc.toBitVec.getLsbD j = (decide (j < 7 * i) && v.toBitVec.getLsbD j))
    (j : Nat) (hj : j < 64) :
    (acc ||| (u8ToI64 (i64ToU8 ((v >>> Int64.ofInt ((7 * i : Nat) : Int)) &&& (127 : I64))) <<<
      Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * i))).toInt)).toBitVec.getLsbD j =
      (decide (j < 7 * (i + 1)) && v.toBitVec.getLsbD j) := by
  have hsh_i : (u32ToI64 (UInt32.ofNat (7 * i))).toInt = (7 * i : Int) := by
    rw [u32ToI64]
    have h1 : (UInt32.ofNat (7 * i)).toNat = 7 * i := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    rw [h1]; exact i64_ofNat_toInt_of_lt (by omega)
  rw [hsh_i]
  let vr : I64 := v >>> Int64.ofInt ((7 * i : Nat) : Int)
  have hbv_shl : (u8ToI64 (i64ToU8 (vr &&& (127 : I64))) <<< Int64.ofInt (7 * i : Int)).toBitVec =
      (u8ToI64 (i64ToU8 (vr &&& (127 : I64)))).toBitVec <<< (7 * i) := by
    rw [Int64.toBitVec_shiftLeft, BitVec.shiftLeft_eq']
    have h7i : (7 * i : Int) = ((7 * i : Nat) : Int) := by omega
    rw [h7i, i64_smod64_ofNat (7 * i) (by omega)]
  have hbv_or : (acc ||| (u8ToI64 (i64ToU8 (vr &&& (127 : I64))) <<< Int64.ofInt (7 * i : Int))).toBitVec =
      acc.toBitVec ||| (u8ToI64 (i64ToU8 (vr &&& (127 : I64))) <<< Int64.ofInt (7 * i : Int)).toBitVec := rfl
  rw [hbv_or, hbv_shl, BitVec.getLsbD_or, hacc j hj, BitVec.getLsbD_shiftLeft]
  by_cases hlt1 : j < 7 * i
  · simp [hlt1, show ¬ (7 * i ≤ j) by omega, show j < 7 * (i + 1) by omega]
  · have hge : 7 * i ≤ j := by omega
    simp only [hlt1, decide_false, Bool.false_and, Bool.false_or, hge, decide_true, Bool.true_and, hj]
    have hu8 : (u8ToI64 (i64ToU8 (vr &&& (127 : I64)))).toBitVec.getLsbD (j - 7 * i) =
        (i64ToU8 (vr &&& (127 : I64))).toNat.testBit (j - 7 * i) := by
      rw [u8ToI64, BitVec.getLsbD]
      have hnat : (Int64.ofNat (i64ToU8 (vr &&& (127 : I64))).toNat).toBitVec.toNat =
          (i64ToU8 (vr &&& (127 : I64))).toNat := by
        have hlt256 : (i64ToU8 (vr &&& (127 : I64))).toNat < 256 := UInt8.toNat_lt _
        change (i64ToU8 (vr &&& (127 : I64))).toNat % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      rw [hnat]
    rw [hu8, i64_low7_bit]
    by_cases hlt2 : j < 7 * (i + 1)
    · have hj7 : j - 7 * i < 7 := by omega
      simp only [hlt2, hj7, decide_true, Bool.true_and]
      rw [i64_shr_getLsbD v (7 * i) (by omega) (j - 7 * i) (by omega)]
      simp [show 7 * i + (j - 7 * i) = j by omega, hj]
    · simp [hlt2, show ¬ (j - 7 * i < 7) by omega]

private theorem i64_signext_bit (acc v : I64) (sh : Nat) (hsh : sh < 64)
    (hacc : ∀ j < 64, acc.toBitVec.getLsbD j = (decide (j < sh) && v.toBitVec.getLsbD j))
    (hsgn : ∀ j, sh ≤ j → j < 64 → v.toBitVec.getLsbD j = true) :
    acc ||| ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat sh)).toInt) = v := by
  have hsh_i : (u32ToI64 (UInt32.ofNat sh)).toInt = (sh : Int) := by
    rw [u32ToI64]
    have h1 : (UInt32.ofNat sh).toNat = sh := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    rw [h1]; exact i64_ofNat_toInt_of_lt (by omega)
  rw [hsh_i]
  apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hbv_shl : ((~~~(0 : I64)) <<< Int64.ofInt (sh : Int)).toBitVec = (~~~(0 : I64)).toBitVec <<< sh := by
    rw [Int64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', i64_smod64_ofNat sh hsh]
  have hones : (~~~(0 : I64)).toBitVec = BitVec.allOnes 64 := by decide
  change (acc.toBitVec ||| ((~~~(0 : I64)) <<< Int64.ofInt (sh : Int)).toBitVec).getLsbD j = _
  rw [hbv_shl, BitVec.getLsbD_or, hacc j hj, BitVec.getLsbD_shiftLeft, hones]
  by_cases hjlt : j < sh
  · simp [hjlt, show ¬ (sh ≤ j) by omega]
  · simp only [hjlt, decide_false, Bool.false_and, Bool.false_or, show sh ≤ j by omega, decide_true, Bool.true_and, hj, BitVec.getLsbD_allOnes, show j - sh < 64 by omega]
    exact (hsgn j (by omega) hj).symm

private theorem isValidS33_bits (v : I64) (hv : isValidS33 v) :
    ∀ j, 32 ≤ j → j < 64 → v.toBitVec.getLsbD j = v.toBitVec.getLsbD 63 := by
  obtain ⟨hlo, hhi⟩ := hv
  have hint : v.toInt = v.toBitVec.toInt := rfl
  rw [hint, BitVec.toInt_eq_toNat_cond] at hlo hhi
  intro j hj1 hj2
  by_cases hneg : 2 * v.toBitVec.toNat < 2 ^ 64
  · simp only [hneg, ↓reduceIte] at hlo hhi
    have hvlt : v.toBitVec.toNat < 2 ^ 32 := by omega
    have h63 : v.toBitVec.getLsbD 63 = false := by
      rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_trans hvlt (by decide))
    have hjf : v.toBitVec.getLsbD j = false := by
      rw [BitVec.getLsbD]; apply Nat.testBit_lt_two_pow
      have : 2 ^ 32 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1; omega
    rw [hjf, h63]
  · simp only [hneg, ↓reduceIte] at hlo hhi
    have hvlt : v.toBitVec.toNat < 2 ^ 64 := v.toBitVec.isLt
    have hge : 2 ^ 64 - 2 ^ 32 ≤ v.toBitVec.toNat := by omega
    have hbit : ∀ k, 32 ≤ k → k < 64 → v.toBitVec.getLsbD k = true := by
      intro k hk1 hk2
      rw [BitVec.getLsbD]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow_le : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
      have hpow_mul : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by
        rw [← Nat.pow_add]; congr 1; omega
      have hrem_pos : 2 ≤ 2 ^ (64 - k) := by
        have : 2 ^ 1 ≤ 2 ^ (64 - k) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      have hdiv_eq : v.toBitVec.toNat / 2 ^ k = 2 ^ (64 - k) - 1 := by
        have hlo2 : (2 ^ (64 - k) - 1) * 2 ^ k ≤ v.toBitVec.toNat := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, hpow_mul]; omega
        have hhi2 : v.toBitVec.toNat < (2 ^ (64 - k) - 1 + 1) * 2 ^ k := by
          rw [Nat.sub_add_cancel (by omega), Nat.mul_comm, hpow_mul]; exact hvlt
        exact Nat.div_eq_of_lt_le hlo2 hhi2
      rw [hdiv_eq]
      have heven : 2 ∣ 2 ^ (64 - k) := by
        obtain ⟨m, hm⟩ : ∃ m, 64 - k = m + 1 := ⟨64 - k - 1, by omega⟩
        rw [hm, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      obtain ⟨q, hq⟩ := heven
      have hodd : (2 ^ (64 - k) - 1) &&& 1 = 1 := by
        rw [Nat.and_one_is_mod]; omega
      rw [Nat.and_comm, hodd]; decide
    rw [hbit j hj1 hj2, hbit 63 (by omega) (by omega)]

private theorem i32ToI64_bits (x : I32) :
    ∀ j, 31 ≤ j → j < 64 → (i32ToI64 x).toBitVec.getLsbD j = (i32ToI64 x).toBitVec.getLsbD 63 := by
  have hbv : (i32ToI64 x).toBitVec = x.toBitVec.signExtend 64 := rfl
  intro j hj1 hj2
  rw [hbv, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
  simp only [hj2, show (63 : Nat) < 64 by omega, decide_true, Bool.true_and,
    show ¬ (63 < 32) by omega, ↓reduceIte]
  by_cases hj31 : j = 31
  · subst hj31; simp [BitVec.msb_eq_getLsbD_last]
  · simp [show ¬ (j < 32) by omega]

private theorem slebFits5_of_s33 (v : I64) (hv : isValidS33 v) : slebFits 5 v :=
  ⟨by omega, fun j hj1 hj2 => isValidS33_bits v hv j (by omega) hj2⟩

private theorem slebFits5_of_i32 (x : I32) : slebFits 5 (i32ToI64 x) :=
  ⟨by omega, fun j hj1 hj2 => i32ToI64_bits x j (by omega) hj2⟩

private abbrev readSleb33Body :
    I64 → (Option Reader × I64 × U32) → Result (LoopStep (Option Reader × I64 × U32) ((I64 × Error) × Option Reader)) :=
  fun (i : I64) (__bst_53 : Option Reader × I64 × U32) => do
    let (__bst_53_r, __bst_53_result, __bst_53_shift) := __bst_53
    let mut r : Option Reader := __bst_53_r
    let mut result : I64 := __bst_53_result
    let mut shift : U32 := __bst_53_shift
    let __mcall_54 := (← read_byte r)
    r := __mcall_54.2
    let __tup_55 := __mcall_54.1
    let mut b : U8 := __tup_55.1
    let mut err : Error := __tup_55.2
    if err != Error.None then do
      return LoopStep.ret (((0 : I64), err), r)
    let __asgn_56 : I64 := (← i64Shl (u8ToI64 (b &&& (127 : U8))) (u32ToI64 shift))
    let __upd_57 : I64 := result ||| __asgn_56
    result := __upd_57
    let __asgn_58 : U32 := (7 : U32)
    let __upd_59 : U32 := shift + __asgn_58
    shift := __upd_59
    if (b &&& (128 : U8)) == (0 : U8) then do
      if i == (4 : I64) then do
        let __init_60 : U8 := b &&& (112 : U8)
        let mut sign_bits : U8 := __init_60
        if (sign_bits != (0 : U8)) && (sign_bits != (112 : U8)) then do
          return LoopStep.ret (((0 : I64), Error.LEB_Overflow), r)
      if (shift < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8)) then do
        let __asgn_61 : I64 := (← i64Shl (~~~(0 : I64)) (u32ToI64 shift))
        let __upd_62 : I64 := result ||| __asgn_61
        result := __upd_62
      return LoopStep.ret ((result, Error.None), r)
    return LoopStep.cont (r, result, shift)

private abbrev readSleb32Body :
    I64 → (Option Reader × I64 × U32) → Result (LoopStep (Option Reader × I64 × U32) ((I32 × Error) × Option Reader)) :=
  fun (i : I64) (__bst_38 : Option Reader × I64 × U32) => do
    let (__bst_38_r, __bst_38_result, __bst_38_shift) := __bst_38
    let mut r : Option Reader := __bst_38_r
    let mut result : I64 := __bst_38_result
    let mut shift : U32 := __bst_38_shift
    let __mcall_39 := (← read_byte r)
    r := __mcall_39.2
    let __tup_40 := __mcall_39.1
    let mut b : U8 := __tup_40.1
    let mut err : Error := __tup_40.2
    if err != Error.None then do
      return LoopStep.ret (((0 : I32), err), r)
    let __asgn_41 : I64 := (← i64Shl (u8ToI64 (b &&& (127 : U8))) (u32ToI64 shift))
    let __upd_42 : I64 := result ||| __asgn_41
    result := __upd_42
    let __asgn_43 : U32 := (7 : U32)
    let __upd_44 : U32 := shift + __asgn_43
    shift := __upd_44
    if (b &&& (128 : U8)) == (0 : U8) then do
      if i == (4 : I64) then do
        let __init_45 : U8 := b &&& (120 : U8)
        let mut sign_bits : U8 := __init_45
        if (sign_bits != (0 : U8)) && (sign_bits != (120 : U8)) then do
          return LoopStep.ret (((0 : I32), Error.LEB_Overflow), r)
      if (shift < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8)) then do
        let __asgn_46 : I64 := (← i64Shl (~~~(0 : I64)) (u32ToI64 shift))
        let __upd_47 : I64 := result ||| __asgn_46
        result := __upd_47
      return LoopStep.ret ((i64ToI32 result, Error.None), r)
    return LoopStep.cont (r, result, shift)

private theorem read_sleb33_roundtrip_aux :
    ∀ (rem i : Nat) (pre suf : OdinSlice U8) (v acc : I64),
      i + rem = 5 →
      1 ≤ rem →
      isValidS33 v →
      slebFits rem (v >>> Int64.ofInt ((7 * i : Nat) : Int)) →
      let tail := (encodeSleb64Aux rem (v >>> Int64.ofInt ((7 * i : Nat) : Int))).toArray
      let data := pre ++ tail ++ suf
      (data.size : Int) ≤ i64MaxInt →
      (∀ j < 64, acc.toBitVec.getLsbD j = (decide (j < 7 * i) && v.toBitVec.getLsbD j)) →
      rangeLoopNat (i : Int) rem
        (some { data := data, pos := Int64.ofInt (pre.size : Int) }, acc, UInt32.ofNat (7 * i))
        readSleb33Body =
      Result.ok (LoopOut.ret ((v, Error.None),
        some { data := data, pos := Int64.ofInt ((pre.size + tail.size : Nat) : Int) }))
  | 0, _, _, _, _, _, _, hrem, _, _, _, _ => by omega
  | rem + 1, i, pre, suf, v, acc, hsum, _, hs33, hfit, hsize, hacc => by
    let tail := (encodeSleb64Aux (rem + 1) (v >>> Int64.ofInt ((7 * i : Nat) : Int))).toArray
    let data := pre ++ tail ++ suf
    change rangeLoopNat (i : Int) (rem + 1) (some (Reader.mk data (Int64.ofInt (pre.size : Int))), acc, UInt32.ofNat (7 * i)) readSleb33Body = Result.ok (LoopOut.ret ((v, Error.None), some (Reader.mk data (Int64.ofInt ((pre.size + tail.size : Nat) : Int)))))
    unfold rangeLoopNat readSleb33Body
    let vr : I64 := v >>> Int64.ofInt ((7 * i : Nat) : Int)
    have htail_pos : 1 ≤ tail.size := by
      have := (encodeSleb64Aux_len_and_framing (rem + 1) vr hfit).1
      simpa [tail, vr] using this
    have hsize_d : (data.size : Int) ≤ i64MaxInt := hsize
    have hposInt : (Int64.ofInt (pre.size : Int)).toInt = (pre.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by
        have : pre.size ≤ data.size := by simp [data]
        unfold i64MaxInt at hsize_d; omega)
    have hv_r : validReader { data := data, pos := Int64.ofInt (pre.size : Int) } :=
      ⟨hsize_d, by show 0 ≤ (Int64.ofInt (pre.size : Int)).toInt; rw [hposInt]; omega,
        by show (Int64.ofInt (pre.size : Int)).toInt ≤ (data.size : Int)
           rw [hposInt]; have : pre.size ≤ data.size := by simp [data]
           omega⟩
    have hlt_r : (Int64.ofInt (pre.size : Int)).toInt < (data.size : Int) := by
      rw [hposInt]; simp only [data, Array.size_append]; omega
    have hrb := read_byte_some_lt hv_r hlt_r
    have hidx0 : (Int64.ofInt (pre.size : Int)).toInt.toNat = pre.size := by rw [hposInt]; omega
    have hbyte_eq : data[(Int64.ofInt (pre.size : Int)).toInt.toNat]'(by omega) =
        tail[0]'(by omega) := by
      simp only [hidx0]; exact array_getElem_middle pre tail suf 0 (by omega)
    rw [hbyte_eq] at hrb
    have hsh_i : (u32ToI64 (UInt32.ofNat (7 * i))).toInt = (7 * i : Int) := by
      rw [u32ToI64]
      have : (UInt32.ofNat (7 * i)).toNat = 7 * i := by
        rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      rw [this]; exact i64_ofNat_toInt_of_lt (by omega)
    have hshl : ∀ (x : U8), i64Shl (u8ToI64 x) (u32ToI64 (UInt32.ofNat (7 * i))) =
        Result.ok (u8ToI64 x <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * i))).toInt) := fun x =>
      i64Shl_ok (by rw [hsh_i]; omega) (by rw [hsh_i]; omega)
    have hsh7 : UInt32.ofNat (7 * i) + (7 : U32) = UInt32.ofNat (7 * (i + 1)) := by
      apply UInt32.toNat_inj.mp
      simp [UInt32.toNat_add, UInt32.toNat_ofNat']; omega
    have hpos1 : Int64.ofInt (pre.size : Int) + (1 : I64) = Int64.ofInt ((pre.size + 1 : Nat) : Int) := by
      apply Int64.toInt_inj.mp
      have h1 : (1 : I64).toInt = 1 := by decide
      have hdsz : data.size = pre.size + tail.size + suf.size := by simp only [data, Array.size_append]
      have hlt_max : (pre.size : Int) + 1 < 2 ^ 63 := by unfold i64MaxInt at hsize_d; omega
      rw [i64_add_toInt_of_range (by rw [hposInt, h1]; omega) (by rw [hposInt, h1]; omega),
          hposInt, h1, i64_ofInt_toInt_of_range (by omega) (by omega)]
      omega
    let b0 : U8 := i64ToU8 (vr &&& (127 : I64))
    let vr' : I64 := vr >>> (7 : I64)
    let done : Bool :=
      ((vr' == (0 : I64)) && ((b0 &&& (64 : U8)) == (0 : U8))) ||
      ((vr' == (-((1 : I64)))) && ((b0 &&& (64 : U8)) != (0 : U8)))
    cases hdone : done
    · simp only [b0, vr', done] at hdone
      have hnotdone : ¬ ((vr' = (0 : I64) ∧ vr.toBitVec.getLsbD 6 = false) ∨
                         (vr' = (-((1 : I64))) ∧ vr.toBitVec.getLsbD 6 = true)) := by
        intro h; have := (sleb_done_iff vr).mpr h; rw [hdone] at this; exact Bool.false_ne_true this
      have hfit' := slebFits_step rem vr hfit hnotdone
      have hrem1 : 1 ≤ rem := hfit'.1
      have hvr_next : vr' = v >>> Int64.ofInt ((7 * (i + 1) : Nat) : Int) := by
        change (v >>> Int64.ofInt ((7 * i : Nat) : Int)) >>> Int64.ofInt ((7 : Nat) : Int) = _
        rw [i64_shr_add v (7 * i) 7 (by omega)]; congr 2
      let rest := (encodeSleb64Aux rem vr').toArray
      have htail_eq : tail = #[b0 ||| (128 : U8)] ++ rest := by
        simp only [tail, vr, encodeSleb64Aux, hdone, Bool.false_eq_true, ↓reduceIte, rest, b0, vr']
        apply Array.toList_inj.mp; simp
      have ht0 : tail[0]'(by omega) = b0 ||| (128 : U8) := by
        simp [htail_eq]
      have hcont : ((tail[0]'(by omega) &&& (128 : U8)) == (0 : U8)) = false := by
        rw [ht0]; exact beq_false_of_ne (u8_or_128_and_128_ne_zero b0)
      have hmask : (tail[0]'(by omega) &&& (127 : U8)) = b0 := by
        rw [ht0]; exact u8_or_128_and_127 b0 (i64_low7_lt vr)
      have hdata_eq : pre ++ tail ++ suf = (pre.push (b0 ||| (128 : U8))) ++
          (encodeSleb64Aux rem (v >>> Int64.ofInt ((7 * (i + 1) : Nat) : Int))).toArray ++ suf := by
        rw [htail_eq, ← hvr_next]; apply Array.toList_inj.mp; simp [Array.toList_push, List.append_assoc, rest]
      have hpre_sz : (pre.push (b0 ||| (128 : U8))).size = pre.size + 1 := by simp
      have htail_sz : tail.size = 1 + (encodeSleb64Aux rem (v >>> Int64.ofInt ((7 * (i + 1) : Nat) : Int))).toArray.size := by
        rw [htail_eq, ← hvr_next]; simp only [Array.size_append, List.size_toArray, List.length_singleton, rest]
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hshl, hsh7, hcont, hmask, hpos1, result_pure]
      have hih := read_sleb33_roundtrip_aux rem (i + 1) (pre.push (b0 ||| (128 : U8))) suf v
        (acc ||| (u8ToI64 b0 <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * i))).toInt))
        (by omega) hrem1 hs33 (by rw [← hvr_next]; exact hfit')
        (by rw [← hdata_eq]; exact hsize)
        (fun j hj => i64_or_sleb_chunk_bit acc v i (by omega) hacc j hj)
      rw [show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega]
      rw [hpre_sz] at hih
      change rangeLoopNat _ _ (some (Reader.mk (pre ++ tail ++ suf) _), _, _) _ = Result.ok (LoopOut.ret (_, some (Reader.mk (pre ++ tail ++ suf) _)))
      rw [hdata_eq, htail_sz, ← Nat.add_assoc]
      exact hih
    · simp only [b0, vr', done] at hdone
      have hd := (sleb_done_iff vr).mp hdone
      have htail_eq : tail = #[b0] := by
        simp only [tail, vr, encodeSleb64Aux, hdone, ↓reduceIte, b0, vr']
      have ht0 : tail[0]'(by omega) = b0 := by simp [htail_eq]
      have htail_sz : tail.size = 1 := by simp [htail_eq]
      have hterm : ((b0 &&& (128 : U8)) == (0 : U8)) = true :=
        beq_iff_eq.mpr (u8_and_128_eq_zero_of_lt b0 (i64_low7_lt vr))
      have hmask : (b0 &&& (127 : U8)) = b0 := by
        apply UInt8.toNat_inj.mp; rw [UInt8.toNat_and]
        have : (127 : U8).toNat = 2 ^ 7 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt (i64_low7_lt vr)
      let acc' : I64 := acc ||| (u8ToI64 b0 <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * i))).toInt)
      have hacc' : ∀ j < 64, acc'.toBitVec.getLsbD j = (decide (j < 7 * (i + 1)) && v.toBitVec.getLsbD j) :=
        fun j hj => i64_or_sleb_chunk_bit acc v i (by omega) hacc j hj
      have hlt64 : decide (UInt32.ofNat (7 * (i + 1)) < (64 : U32)) = true := by
        apply decide_eq_true
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have h64 : (64 : U32).toNat = 64 := rfl
        omega
      have hvr_next : vr' = v >>> Int64.ofInt ((7 * (i + 1) : Nat) : Int) := by
        change (v >>> Int64.ofInt ((7 * i : Nat) : Int)) >>> Int64.ofInt ((7 : Nat) : Int) = _
        rw [i64_shr_add v (7 * i) 7 (by omega)]; congr 2
      have hstep_se : (if ((b0 &&& (64 : U8)) != (0 : U8)) = true then do
            let __asgn_61 : I64 ← i64Shl (~~~(0 : I64)) (u32ToI64 (UInt32.ofNat (7 * (i + 1))))
            pure (acc' ||| __asgn_61)
          else pure acc') = Result.ok v := by
        rcases hd with ⟨hv0, hbit6⟩ | ⟨hvm1, hbit6⟩
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = false := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = true at h; simp [bne, h]
          have hacc'_eq : acc' = v := by
            apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
            rw [hacc' j hj]
            by_cases hjlt : j < 7 * (i + 1)
            · simp [hjlt]
            · simp only [hjlt, decide_false, Bool.false_and]
              have hbits := (i64_eq_zero_iff_bits _).mp (hvr_next.symm.trans hv0)
              have hjb := hbits (j - 7 * (i + 1)) (by omega)
              rw [i64_shr_getLsbD v (7 * (i + 1)) (by omega) (j - 7 * (i + 1)) (by omega)] at hjb
              simp only [show 7 * (i + 1) + (j - 7 * (i + 1)) = j by omega, hj, ↓reduceIte] at hjb
              exact hjb.symm
          simp only [hb64, Bool.false_eq_true, ↓reduceIte, result_pure, hacc'_eq]
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = true := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = false at h; simp [bne, h]
          have hsh_i2 : (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt = (7 * (i + 1) : Int) := by
            rw [u32ToI64]
            have : (UInt32.ofNat (7 * (i + 1))).toNat = 7 * (i + 1) := by
              rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            rw [this]; exact i64_ofNat_toInt_of_lt (by omega)
          have hshl2 : i64Shl (~~~(0 : I64)) (u32ToI64 (UInt32.ofNat (7 * (i + 1)))) =
              Result.ok ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt) :=
            i64Shl_ok (by rw [hsh_i2]; omega) (by rw [hsh_i2]; omega)
          have hres := i64_signext_bit acc' v (7 * (i + 1)) (by omega) hacc' (fun j hj1 hj2 => by
            have hbits := (i64_eq_neg1_iff_bits _).mp (hvr_next.symm.trans hvm1)
            have hjb := hbits (j - 7 * (i + 1)) (by omega)
            rw [i64_shr_getLsbD v (7 * (i + 1)) (by omega) (j - 7 * (i + 1)) (by omega)] at hjb
            simp only [show 7 * (i + 1) + (j - 7 * (i + 1)) = j by omega, hj2, ↓reduceIte] at hjb
            exact hjb)
          simp only [hb64, ↓reduceIte, hshl2, result_bind_ok, result_pure, hres]
      have hguard_off : (if Int64.ofInt (i : Int) == (4 : I64) then
            (((b0 &&& (112 : U8)) != (0 : U8)) && ((b0 &&& (112 : U8)) != (112 : U8)))
          else false) = false := by
        by_cases hi4 : i = 4
        · subst hi4
          have h4eq : (Int64.ofInt ((4 : Nat) : Int) == (4 : I64)) = true := rfl
          simp only [h4eq, ↓reduceIte]
          have hsb : b0 &&& (112 : U8) = (0 : U8) ∨ b0 &&& (112 : U8) = (112 : U8) := by
            cases hsgn : v.toBitVec.getLsbD 63
            · left
              apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
              change ((i64ToU8 ((v >>> Int64.ofInt ((7 * 4 : Nat) : Int)) &&& (127 : I64))) &&& (112 : U8)).toNat.testBit k = _
              rw [UInt8.toNat_and, Nat.testBit_and, i64_low7_bit]
              have h0k : (0 : U8).toNat.testBit k = false := by simp
              rw [h0k]
              by_cases hk : 4 ≤ k ∧ k < 7
              · rw [i64_shr_getLsbD v 28 (by omega) k (by omega)]
                simp only [show k < 7 by omega, decide_true, Bool.true_and,
                  show 28 + k < 64 by omega, ↓reduceIte]
                rw [isValidS33_bits v hs33 (28 + k) (by omega) (by omega), hsgn]; simp
              · have h112 : (112 : U8).toNat.testBit k = false := by
                  rcases k with _ | _ | _ | _ | _ | _ | _ | k'
                  · rfl
                  · rfl
                  · rfl
                  · rfl
                  · omega
                  · omega
                  · omega
                  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 112 < 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega)))
                rw [h112, Bool.and_false]
            · right
              apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
              change ((i64ToU8 ((v >>> Int64.ofInt ((7 * 4 : Nat) : Int)) &&& (127 : I64))) &&& (112 : U8)).toNat.testBit k = _
              rw [UInt8.toNat_and, Nat.testBit_and, i64_low7_bit]
              by_cases hk : 4 ≤ k ∧ k < 7
              · rw [i64_shr_getLsbD v 28 (by omega) k (by omega)]
                simp only [show k < 7 by omega, decide_true, Bool.true_and,
                  show 28 + k < 64 by omega, ↓reduceIte]
                rw [isValidS33_bits v hs33 (28 + k) (by omega) (by omega), hsgn]; simp
              · have h112 : (112 : U8).toNat.testBit k = false := by
                  rcases k with _ | _ | _ | _ | _ | _ | _ | k'
                  · rfl
                  · rfl
                  · rfl
                  · rfl
                  · omega
                  · omega
                  · omega
                  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 112 < 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega)))
                rw [h112, Bool.and_false]
          rcases hsb with h | h <;> (rw [h]; decide)
        · have hnot4 : (Int64.ofInt (i : Int) == (4 : I64)) = false := by
            apply beq_false_of_ne; intro hc
            have := congrArg Int64.toInt hc
            rw [i64_ofInt_toInt_of_range (by omega) (by omega)] at this
            have h4 : (4 : I64).toInt = 4 := by decide
            omega
          rw [hnot4]; rfl
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, ht0, hshl, hsh7, hterm, hmask, hpos1, hlt64, Bool.true_and, htail_sz]
      by_cases hi4 : (Int64.ofInt (i : Int) == (4 : I64)) = true
      · simp only [hi4, ↓reduceIte] at hguard_off ⊢
        simp only [hguard_off, Bool.false_eq_true, ↓reduceIte]
        rcases hd with ⟨hv0, hbit6⟩ | ⟨hvm1, hbit6⟩
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = false := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = true at h; simp [bne, h]
          simp only [hb64, Bool.false_eq_true, ↓reduceIte, result_pure] at hstep_se ⊢
          have hveq : acc' = v := Result.ok.inj hstep_se
          dsimp only [acc'] at hveq; rw [hveq]; rfl
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = true := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = false at h; simp [bne, h]
          have hsh_i2 : (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt = (7 * (i + 1) : Int) := by
            rw [u32ToI64]; have : (UInt32.ofNat (7 * (i + 1))).toNat = 7 * (i + 1) := by
              rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            rw [this]; exact i64_ofNat_toInt_of_lt (by omega)
          have hshl2 : i64Shl (~~~(0 : I64)) (u32ToI64 (UInt32.ofNat (7 * (i + 1)))) =
              Result.ok ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt) :=
            i64Shl_ok (by rw [hsh_i2]; omega) (by rw [hsh_i2]; omega)
          simp only [hb64, ↓reduceIte, hshl2, result_bind_ok, result_pure] at hstep_se ⊢
          have hveq : acc' ||| ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt) = v := Result.ok.inj hstep_se
          dsimp only [acc'] at hveq; rw [hveq]
      · simp only [hi4, Bool.false_eq_true, ↓reduceIte]
        rcases hd with ⟨hv0, hbit6⟩ | ⟨hvm1, hbit6⟩
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = false := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = true at h; simp [bne, h]
          simp only [hb64, Bool.false_eq_true, ↓reduceIte, result_pure] at hstep_se ⊢
          have hveq : acc' = v := Result.ok.inj hstep_se
          dsimp only [acc'] at hveq; rw [hveq]; rfl
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = true := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = false at h; simp [bne, h]
          have hsh_i2 : (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt = (7 * (i + 1) : Int) := by
            rw [u32ToI64]; have : (UInt32.ofNat (7 * (i + 1))).toNat = 7 * (i + 1) := by
              rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            rw [this]; exact i64_ofNat_toInt_of_lt (by omega)
          have hshl2 : i64Shl (~~~(0 : I64)) (u32ToI64 (UInt32.ofNat (7 * (i + 1)))) =
              Result.ok ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt) :=
            i64Shl_ok (by rw [hsh_i2]; omega) (by rw [hsh_i2]; omega)
          simp only [hb64, ↓reduceIte, hshl2, result_bind_ok, result_pure] at hstep_se ⊢
          have hveq : acc' ||| ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt) = v := Result.ok.inj hstep_se
          dsimp only [acc'] at hveq; rw [hveq]

private theorem read_sleb32_roundtrip_aux :
    ∀ (rem i : Nat) (pre suf : OdinSlice U8) (x : I32) (acc : I64),
      i + rem = 5 →
      1 ≤ rem →
      slebFits rem ((i32ToI64 x) >>> Int64.ofInt ((7 * i : Nat) : Int)) →
      let tail := (encodeSleb64Aux rem ((i32ToI64 x) >>> Int64.ofInt ((7 * i : Nat) : Int))).toArray
      let data := pre ++ tail ++ suf
      (data.size : Int) ≤ i64MaxInt →
      (∀ j < 64, acc.toBitVec.getLsbD j = (decide (j < 7 * i) && (i32ToI64 x).toBitVec.getLsbD j)) →
      rangeLoopNat (i : Int) rem
        (some { data := data, pos := Int64.ofInt (pre.size : Int) }, acc, UInt32.ofNat (7 * i))
        readSleb32Body =
      Result.ok (LoopOut.ret ((x, Error.None),
        some { data := data, pos := Int64.ofInt ((pre.size + tail.size : Nat) : Int) }))
  | 0, _, _, _, _, _, _, hrem, _, _, _ => by omega
  | rem + 1, i, pre, suf, x, acc, hsum, _, hfit, hsize, hacc => by
    let tail := (encodeSleb64Aux (rem + 1) ((i32ToI64 x) >>> Int64.ofInt ((7 * i : Nat) : Int))).toArray
    let data := pre ++ tail ++ suf
    change rangeLoopNat (i : Int) (rem + 1) (some (Reader.mk data (Int64.ofInt (pre.size : Int))), acc, UInt32.ofNat (7 * i)) readSleb32Body = Result.ok (LoopOut.ret ((x, Error.None), some (Reader.mk data (Int64.ofInt ((pre.size + tail.size : Nat) : Int)))))
    unfold rangeLoopNat readSleb32Body
    let v : I64 := i32ToI64 x
    let vr : I64 := v >>> Int64.ofInt ((7 * i : Nat) : Int)
    have htail_pos : 1 ≤ tail.size := by
      have := (encodeSleb64Aux_len_and_framing (rem + 1) vr hfit).1
      simpa [tail, vr, v] using this
    have hsize_d : (data.size : Int) ≤ i64MaxInt := hsize
    have hposInt : (Int64.ofInt (pre.size : Int)).toInt = (pre.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by
        have : pre.size ≤ data.size := by simp [data]
        unfold i64MaxInt at hsize_d; omega)
    have hv_r : validReader { data := data, pos := Int64.ofInt (pre.size : Int) } :=
      ⟨hsize_d, by show 0 ≤ (Int64.ofInt (pre.size : Int)).toInt; rw [hposInt]; omega,
        by show (Int64.ofInt (pre.size : Int)).toInt ≤ (data.size : Int)
           rw [hposInt]; have : pre.size ≤ data.size := by simp [data]
           omega⟩
    have hlt_r : (Int64.ofInt (pre.size : Int)).toInt < (data.size : Int) := by
      rw [hposInt]; simp only [data, Array.size_append]; omega
    have hrb := read_byte_some_lt hv_r hlt_r
    have hidx0 : (Int64.ofInt (pre.size : Int)).toInt.toNat = pre.size := by rw [hposInt]; omega
    have hbyte_eq : data[(Int64.ofInt (pre.size : Int)).toInt.toNat]'(by omega) =
        tail[0]'(by omega) := by
      simp only [hidx0]; exact array_getElem_middle pre tail suf 0 (by omega)
    rw [hbyte_eq] at hrb
    have hsh_i : (u32ToI64 (UInt32.ofNat (7 * i))).toInt = (7 * i : Int) := by
      rw [u32ToI64]
      have : (UInt32.ofNat (7 * i)).toNat = 7 * i := by
        rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      rw [this]; exact i64_ofNat_toInt_of_lt (by omega)
    have hshl : ∀ (x : U8), i64Shl (u8ToI64 x) (u32ToI64 (UInt32.ofNat (7 * i))) =
        Result.ok (u8ToI64 x <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * i))).toInt) := fun x =>
      i64Shl_ok (by rw [hsh_i]; omega) (by rw [hsh_i]; omega)
    have hsh7 : UInt32.ofNat (7 * i) + (7 : U32) = UInt32.ofNat (7 * (i + 1)) := by
      apply UInt32.toNat_inj.mp
      simp [UInt32.toNat_add, UInt32.toNat_ofNat']; omega
    have hpos1 : Int64.ofInt (pre.size : Int) + (1 : I64) = Int64.ofInt ((pre.size + 1 : Nat) : Int) := by
      apply Int64.toInt_inj.mp
      have h1 : (1 : I64).toInt = 1 := by decide
      have hdsz : data.size = pre.size + tail.size + suf.size := by simp only [data, Array.size_append]
      have hlt_max : (pre.size : Int) + 1 < 2 ^ 63 := by unfold i64MaxInt at hsize_d; omega
      rw [i64_add_toInt_of_range (by rw [hposInt, h1]; omega) (by rw [hposInt, h1]; omega),
          hposInt, h1, i64_ofInt_toInt_of_range (by omega) (by omega)]
      omega
    let b0 : U8 := i64ToU8 (vr &&& (127 : I64))
    let vr' : I64 := vr >>> (7 : I64)
    let done : Bool :=
      ((vr' == (0 : I64)) && ((b0 &&& (64 : U8)) == (0 : U8))) ||
      ((vr' == (-((1 : I64)))) && ((b0 &&& (64 : U8)) != (0 : U8)))
    cases hdone : done
    · simp only [b0, vr', done] at hdone
      have hnotdone : ¬ ((vr' = (0 : I64) ∧ vr.toBitVec.getLsbD 6 = false) ∨
                         (vr' = (-((1 : I64))) ∧ vr.toBitVec.getLsbD 6 = true)) := by
        intro h; have := (sleb_done_iff vr).mpr h; rw [hdone] at this; exact Bool.false_ne_true this
      have hfit' := slebFits_step rem vr hfit hnotdone
      have hrem1 : 1 ≤ rem := hfit'.1
      have hvr_next : vr' = v >>> Int64.ofInt ((7 * (i + 1) : Nat) : Int) := by
        change (v >>> Int64.ofInt ((7 * i : Nat) : Int)) >>> Int64.ofInt ((7 : Nat) : Int) = _
        rw [i64_shr_add v (7 * i) 7 (by omega)]; congr 2
      let rest := (encodeSleb64Aux rem vr').toArray
      have htail_eq : tail = #[b0 ||| (128 : U8)] ++ rest := by
        simp only [tail, vr, v, encodeSleb64Aux, hdone, Bool.false_eq_true, ↓reduceIte, rest, b0, vr']
        apply Array.toList_inj.mp; simp
      have ht0 : tail[0]'(by omega) = b0 ||| (128 : U8) := by
        simp [htail_eq]
      have hcont : ((tail[0]'(by omega) &&& (128 : U8)) == (0 : U8)) = false := by
        rw [ht0]; exact beq_false_of_ne (u8_or_128_and_128_ne_zero b0)
      have hmask : (tail[0]'(by omega) &&& (127 : U8)) = b0 := by
        rw [ht0]; exact u8_or_128_and_127 b0 (i64_low7_lt vr)
      have hdata_eq : pre ++ tail ++ suf = (pre.push (b0 ||| (128 : U8))) ++
          (encodeSleb64Aux rem (v >>> Int64.ofInt ((7 * (i + 1) : Nat) : Int))).toArray ++ suf := by
        rw [htail_eq, ← hvr_next]; apply Array.toList_inj.mp; simp [Array.toList_push, List.append_assoc, rest]
      have hpre_sz : (pre.push (b0 ||| (128 : U8))).size = pre.size + 1 := by simp
      have htail_sz : tail.size = 1 + (encodeSleb64Aux rem (v >>> Int64.ofInt ((7 * (i + 1) : Nat) : Int))).toArray.size := by
        rw [htail_eq, ← hvr_next]; simp only [Array.size_append, List.size_toArray, List.length_singleton, rest]
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hshl, hsh7, hcont, hmask, hpos1, result_pure]
      have hih := read_sleb32_roundtrip_aux rem (i + 1) (pre.push (b0 ||| (128 : U8))) suf x
        (acc ||| (u8ToI64 b0 <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * i))).toInt))
        (by omega) hrem1 (by rw [← hvr_next]; exact hfit')
        (by rw [← hdata_eq]; exact hsize)
        (fun j hj => i64_or_sleb_chunk_bit acc v i (by omega) hacc j hj)
      rw [show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega]
      rw [hpre_sz] at hih
      change rangeLoopNat _ _ (some (Reader.mk (pre ++ tail ++ suf) _), _, _) _ = Result.ok (LoopOut.ret (_, some (Reader.mk (pre ++ tail ++ suf) _)))
      rw [hdata_eq, htail_sz, ← Nat.add_assoc]
      exact hih
    · simp only [b0, vr', done] at hdone
      have hd := (sleb_done_iff vr).mp hdone
      have htail_eq : tail = #[b0] := by
        simp only [tail, vr, v, encodeSleb64Aux, hdone, ↓reduceIte, b0, vr']
      have ht0 : tail[0]'(by omega) = b0 := by simp [htail_eq]
      have htail_sz : tail.size = 1 := by simp [htail_eq]
      have hterm : ((b0 &&& (128 : U8)) == (0 : U8)) = true :=
        beq_iff_eq.mpr (u8_and_128_eq_zero_of_lt b0 (i64_low7_lt vr))
      have hmask : (b0 &&& (127 : U8)) = b0 := by
        apply UInt8.toNat_inj.mp; rw [UInt8.toNat_and]
        have : (127 : U8).toNat = 2 ^ 7 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt (i64_low7_lt vr)
      let acc' : I64 := acc ||| (u8ToI64 b0 <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * i))).toInt)
      have hacc' : ∀ j < 64, acc'.toBitVec.getLsbD j = (decide (j < 7 * (i + 1)) && v.toBitVec.getLsbD j) :=
        fun j hj => i64_or_sleb_chunk_bit acc v i (by omega) hacc j hj
      have hlt64 : decide (UInt32.ofNat (7 * (i + 1)) < (64 : U32)) = true := by
        apply decide_eq_true
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have h64 : (64 : U32).toNat = 64 := rfl
        omega
      have hvr_next : vr' = v >>> Int64.ofInt ((7 * (i + 1) : Nat) : Int) := by
        change (v >>> Int64.ofInt ((7 * i : Nat) : Int)) >>> Int64.ofInt ((7 : Nat) : Int) = _
        rw [i64_shr_add v (7 * i) 7 (by omega)]; congr 2
      have htrunc : i64ToI32 v = x := by
        apply Int32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
        unfold i64ToI32
        rw [Int64.toBitVec_toInt32, BitVec.getLsbD_signExtend]
        change (decide (j < 32) && if j < 64 then (x.toBitVec.signExtend 64).getLsbD j else _) = _
        rw [BitVec.getLsbD_signExtend]
        simp [hj, show j < 64 by omega]
      have hstep_se : (if ((b0 &&& (64 : U8)) != (0 : U8)) = true then do
            let __asgn_46 : I64 ← i64Shl (~~~(0 : I64)) (u32ToI64 (UInt32.ofNat (7 * (i + 1))))
            pure (acc' ||| __asgn_46)
          else pure acc') = Result.ok v := by
        rcases hd with ⟨hv0, hbit6⟩ | ⟨hvm1, hbit6⟩
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = false := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = true at h; simp [bne, h]
          have hacc'_eq : acc' = v := by
            apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
            rw [hacc' j hj]
            by_cases hjlt : j < 7 * (i + 1)
            · simp [hjlt]
            · simp only [hjlt, decide_false, Bool.false_and]
              have hbits := (i64_eq_zero_iff_bits _).mp (hvr_next.symm.trans hv0)
              have hjb := hbits (j - 7 * (i + 1)) (by omega)
              rw [i64_shr_getLsbD v (7 * (i + 1)) (by omega) (j - 7 * (i + 1)) (by omega)] at hjb
              simp only [show 7 * (i + 1) + (j - 7 * (i + 1)) = j by omega, hj, ↓reduceIte] at hjb
              exact hjb.symm
          simp only [hb64, Bool.false_eq_true, ↓reduceIte, result_pure, hacc'_eq]
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = true := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = false at h; simp [bne, h]
          have hsh_i2 : (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt = (7 * (i + 1) : Int) := by
            rw [u32ToI64]
            have : (UInt32.ofNat (7 * (i + 1))).toNat = 7 * (i + 1) := by
              rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            rw [this]; exact i64_ofNat_toInt_of_lt (by omega)
          have hshl2 : i64Shl (~~~(0 : I64)) (u32ToI64 (UInt32.ofNat (7 * (i + 1)))) =
              Result.ok ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt) :=
            i64Shl_ok (by rw [hsh_i2]; omega) (by rw [hsh_i2]; omega)
          have hres := i64_signext_bit acc' v (7 * (i + 1)) (by omega) hacc' (fun j hj1 hj2 => by
            have hbits := (i64_eq_neg1_iff_bits _).mp (hvr_next.symm.trans hvm1)
            have hjb := hbits (j - 7 * (i + 1)) (by omega)
            rw [i64_shr_getLsbD v (7 * (i + 1)) (by omega) (j - 7 * (i + 1)) (by omega)] at hjb
            simp only [show 7 * (i + 1) + (j - 7 * (i + 1)) = j by omega, hj2, ↓reduceIte] at hjb
            exact hjb)
          simp only [hb64, ↓reduceIte, hshl2, result_bind_ok, result_pure, hres]
      have hguard_off : (if Int64.ofInt (i : Int) == (4 : I64) then
            (((b0 &&& (120 : U8)) != (0 : U8)) && ((b0 &&& (120 : U8)) != (120 : U8)))
          else false) = false := by
        by_cases hi4 : i = 4
        · subst hi4
          have h4eq : (Int64.ofInt ((4 : Nat) : Int) == (4 : I64)) = true := rfl
          simp only [h4eq, ↓reduceIte]
          have hsb : b0 &&& (120 : U8) = (0 : U8) ∨ b0 &&& (120 : U8) = (120 : U8) := by
            cases hsgn : v.toBitVec.getLsbD 63
            · left
              apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
              change ((i64ToU8 ((v >>> Int64.ofInt ((7 * 4 : Nat) : Int)) &&& (127 : I64))) &&& (120 : U8)).toNat.testBit k = _
              rw [UInt8.toNat_and, Nat.testBit_and, i64_low7_bit]
              have h0k : (0 : U8).toNat.testBit k = false := by simp
              rw [h0k]
              by_cases hk : 3 ≤ k ∧ k < 7
              · rw [i64_shr_getLsbD v 28 (by omega) k (by omega)]
                simp only [show k < 7 by omega, decide_true, Bool.true_and,
                  show 28 + k < 64 by omega, ↓reduceIte]
                rw [i32ToI64_bits x (28 + k) (by omega) (by omega), hsgn]; simp
              · have h120 : (120 : U8).toNat.testBit k = false := by
                  rcases k with _ | _ | _ | _ | _ | _ | _ | k'
                  · rfl
                  · rfl
                  · rfl
                  · omega
                  · omega
                  · omega
                  · omega
                  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 120 < 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega)))
                rw [h120, Bool.and_false]
            · right
              apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
              change ((i64ToU8 ((v >>> Int64.ofInt ((7 * 4 : Nat) : Int)) &&& (127 : I64))) &&& (120 : U8)).toNat.testBit k = _
              rw [UInt8.toNat_and, Nat.testBit_and, i64_low7_bit]
              by_cases hk : 3 ≤ k ∧ k < 7
              · rw [i64_shr_getLsbD v 28 (by omega) k (by omega)]
                simp only [show k < 7 by omega, decide_true, Bool.true_and,
                  show 28 + k < 64 by omega, ↓reduceIte]
                rw [i32ToI64_bits x (28 + k) (by omega) (by omega), hsgn]; simp
              · have h120 : (120 : U8).toNat.testBit k = false := by
                  rcases k with _ | _ | _ | _ | _ | _ | _ | k'
                  · rfl
                  · rfl
                  · rfl
                  · omega
                  · omega
                  · omega
                  · omega
                  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 120 < 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega)))
                rw [h120, Bool.and_false]
          rcases hsb with h | h <;> (rw [h]; decide)
        · have hnot4 : (Int64.ofInt (i : Int) == (4 : I64)) = false := by
            apply beq_false_of_ne; intro hc
            have := congrArg Int64.toInt hc
            rw [i64_ofInt_toInt_of_range (by omega) (by omega)] at this
            have h4 : (4 : I64).toInt = 4 := by decide
            omega
          rw [hnot4]; rfl
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, ht0, hshl, hsh7, hterm, hmask, hpos1, hlt64, Bool.true_and, htail_sz]
      by_cases hi4 : (Int64.ofInt (i : Int) == (4 : I64)) = true
      · simp only [hi4, ↓reduceIte] at hguard_off ⊢
        simp only [hguard_off, Bool.false_eq_true, ↓reduceIte]
        rcases hd with ⟨hv0, hbit6⟩ | ⟨hvm1, hbit6⟩
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = false := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = true at h; simp [bne, h]
          simp only [hb64, Bool.false_eq_true, ↓reduceIte, result_pure] at hstep_se ⊢
          have hveq : acc' = v := Result.ok.inj hstep_se
          dsimp only [acc'] at hveq; rw [hveq, htrunc]; rfl
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = true := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = false at h; simp [bne, h]
          have hsh_i2 : (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt = (7 * (i + 1) : Int) := by
            rw [u32ToI64]; have : (UInt32.ofNat (7 * (i + 1))).toNat = 7 * (i + 1) := by
              rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            rw [this]; exact i64_ofNat_toInt_of_lt (by omega)
          have hshl2 : i64Shl (~~~(0 : I64)) (u32ToI64 (UInt32.ofNat (7 * (i + 1)))) =
              Result.ok ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt) :=
            i64Shl_ok (by rw [hsh_i2]; omega) (by rw [hsh_i2]; omega)
          simp only [hb64, ↓reduceIte, hshl2, result_bind_ok, result_pure] at hstep_se ⊢
          have hveq : acc' ||| ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt) = v := Result.ok.inj hstep_se
          dsimp only [acc'] at hveq; rw [hveq, htrunc]
      · simp only [hi4, Bool.false_eq_true, ↓reduceIte]
        rcases hd with ⟨hv0, hbit6⟩ | ⟨hvm1, hbit6⟩
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = false := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = true at h; simp [bne, h]
          simp only [hb64, Bool.false_eq_true, ↓reduceIte, result_pure] at hstep_se ⊢
          have hveq : acc' = v := Result.ok.inj hstep_se
          dsimp only [acc'] at hveq; rw [hveq, htrunc]; rfl
        · have hb64 : ((b0 &&& (64 : U8)) != (0 : U8)) = true := by
            have h := i64_bit6_eq vr; rw [hbit6] at h; change ((b0 &&& (64 : U8)) == (0 : U8)) = false at h; simp [bne, h]
          have hsh_i2 : (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt = (7 * (i + 1) : Int) := by
            rw [u32ToI64]; have : (UInt32.ofNat (7 * (i + 1))).toNat = 7 * (i + 1) := by
              rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            rw [this]; exact i64_ofNat_toInt_of_lt (by omega)
          have hshl2 : i64Shl (~~~(0 : I64)) (u32ToI64 (UInt32.ofNat (7 * (i + 1)))) =
              Result.ok ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt) :=
            i64Shl_ok (by rw [hsh_i2]; omega) (by rw [hsh_i2]; omega)
          simp only [hb64, ↓reduceIte, hshl2, result_bind_ok, result_pure] at hstep_se ⊢
          have hveq : acc' ||| ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt) = v := Result.ok.inj hstep_se
          dsimp only [acc'] at hveq; rw [hveq, htrunc]

/-- Theorem 16 (Exact Universal Round-Trip Bijection for `i32` SLEB128):
    For ALL `v : I32`, `write_sleb32` emits `1..5` canonical bytes (`fuel ≥ 5`) and
    `read_sleb32` recovers `v` with `.None` and exact cursor advancement. -/
theorem read_sleb32_write_sleb32_roundtrip (fuel : Nat) (hfuel : 5 ≤ fuel)
    (pre suf : OdinSlice U8) (v : I32)
    (hsize : ((pre ++ encodeSleb32 v ++ suf).size : Int) ≤ i64MaxInt) :
    ∃ buf : OdinSlice U8,
      write_sleb32 fuel (some pre) v = Result.ok (some buf) ∧
      buf = pre ++ encodeSleb32 v ∧
      1 ≤ (encodeSleb32 v).size ∧
      (encodeSleb32 v).size ≤ 5 ∧
      hasLebFraming (encodeSleb32 v) ∧
      read_sleb32 (some { data := buf ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
        Result.ok ((v, Error.None),
          some { data := buf ++ suf, pos := Int64.ofInt ((pre.size + (encodeSleb32 v).size : Nat) : Int) }) := by
  have hfit5 : slebFits 5 (i32ToI64 v) := slebFits5_of_i32 v
  have heq5 : encodeSleb32 v = (encodeSleb64Aux 5 (i32ToI64 v)).toArray := by
    unfold encodeSleb32 encodeSleb64
    rw [encodeSleb64Aux_eq_of_fits 5 10 (i32ToI64 v) (by omega) hfit5]
  obtain ⟨hge, hle, hfr⟩ := encodeSleb64Aux_len_and_framing 5 (i32ToI64 v) hfit5
  have hw : write_sleb32 fuel (some pre) v = Result.ok (some (pre ++ encodeSleb32 v)) := by
    unfold write_sleb32 write_sleb64
    have hlp := write_sleb64_loop 5 fuel pre (i32ToI64 v) hfuel hfit5
    rw [heq5]; dsimp only
    rw [show whileLoop fuel _ _ (some pre, i32ToI64 v) = Result.ok (LoopOut.done (some (pre ++ (encodeSleb64Aux 5 (i32ToI64 v)).toArray), if (i32ToI64 v).toBitVec.getLsbD 63 then (-((1 : I64))) else (0 : I64))) from hlp]
    rfl
  refine ⟨pre ++ encodeSleb32 v, hw, rfl,
    by rw [heq5]; simp; omega, by rw [heq5]; simp; omega, by rw [heq5]; exact hfr, ?_⟩
  unfold read_sleb32 rangeLoop
  have h05 : (0 : I64).toInt < (5 : I64).toInt := by decide
  have hdiff : ((5 : I64).toInt - (0 : I64).toInt).toNat = 5 := by decide
  have h0i : (0 : I64).toInt = (0 : Int) := by decide
  simp only [h05, ↓reduceIte, hdiff]
  rw [h0i]
  have hshr0 : (i32ToI64 v) >>> Int64.ofInt ((7 * 0 : Nat) : Int) = i32ToI64 v := by
    apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [i64_shr_getLsbD (i32ToI64 v) 0 (by omega) j hj]; simp [hj]
  have hacc0 : ∀ j < 64, (0 : I64).toBitVec.getLsbD j = (decide (j < 7 * 0) && (i32ToI64 v).toBitVec.getLsbD j) := by
    intro j _; simp
  have haux := read_sleb32_roundtrip_aux 5 0 pre suf v (0 : I64) rfl (by omega)
    (by rw [hshr0]; exact hfit5)
    (by simpa [heq5, hshr0] using hsize) hacc0
  have haux' : rangeLoopNat (0 : Int) 5
      (some { data := pre ++ encodeSleb32 v ++ suf, pos := Int64.ofInt (pre.size : Int) }, (0 : I64), (0 : U32))
      readSleb32Body =
      Result.ok (LoopOut.ret ((v, Error.None),
        some { data := pre ++ encodeSleb32 v ++ suf,
               pos := Int64.ofInt ((pre.size + (encodeSleb32 v).size : Nat) : Int) })) := by
    simpa [heq5, hshr0] using haux
  rw [haux']; rfl

private theorem read_sleb32_loop_ub_free :
    ∀ (rem i : Nat) (r : Reader) (acc : I64),
      i + rem = 5 →
      validReader r →
      ∃ out : LoopOut (Option Reader × I64 × U32) ((I32 × Error) × Option Reader),
        rangeLoopNat (i : Int) rem (some r, acc, UInt32.ofNat (7 * i)) readSleb32Body = Result.ok out ∧
        (match out with
         | .ret ((_, _), ro) => ∃ r', ro = some r' ∧ validReader r'
         | .done (ro, _, _) => ∃ r', ro = some r' ∧ validReader r')
  | 0, _, r, acc, _, hv => ⟨LoopOut.done (some r, acc, _), rfl, r, rfl, hv⟩
  | rem + 1, i, r, acc, hsum, hv => by
    unfold rangeLoopNat readSleb32Body
    by_cases hlt : r.pos.toInt < (r.data.size : Int)
    · obtain ⟨b, r', hrb, hv', _, _, _⟩ := (read_byte_exact_and_eof r hv).2.1 hlt
      have hsh_i : (u32ToI64 (UInt32.ofNat (7 * i))).toInt = (7 * i : Int) := by
        rw [u32ToI64]
        have : (UInt32.ofNat (7 * i)).toNat = 7 * i := by
          rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        rw [this]; exact i64_ofNat_toInt_of_lt (by omega)
      have hshl : i64Shl (u8ToI64 (b &&& (127 : U8))) (u32ToI64 (UInt32.ofNat (7 * i))) =
          Result.ok (u8ToI64 (b &&& (127 : U8)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * i))).toInt) :=
        i64Shl_ok (by rw [hsh_i]; omega) (by rw [hsh_i]; omega)
      have hsh7 : UInt32.ofNat (7 * i) + (7 : U32) = UInt32.ofNat (7 * (i + 1)) := by
        apply UInt32.toNat_inj.mp
        simp [UInt32.toNat_add, UInt32.toNat_ofNat']; omega
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hshl, hsh7]
      by_cases hterm : ((b &&& (128 : U8)) == (0 : U8)) = true
      · simp only [hterm, ↓reduceIte]
        have hsh_i2 : (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt = (7 * (i + 1) : Int) := by
          rw [u32ToI64]
          have : (UInt32.ofNat (7 * (i + 1))).toNat = 7 * (i + 1) := by
            rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          rw [this]; exact i64_ofNat_toInt_of_lt (by omega)
        have hshl2 : i64Shl (~~~(0 : I64)) (u32ToI64 (UInt32.ofNat (7 * (i + 1)))) =
            Result.ok ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt) :=
          i64Shl_ok (by rw [hsh_i2]; omega) (by rw [hsh_i2]; omega)
        by_cases hi4 : (Int64.ofInt (i : Int) == (4 : I64)) = true
        · simp only [hi4, ↓reduceIte]
          by_cases hsb : (((b &&& (120 : U8)) != (0 : U8)) && ((b &&& (120 : U8)) != (120 : U8))) = true
          · simp only [hsb, ↓reduceIte, result_pure]; exact ⟨_, rfl, r', rfl, hv'⟩
          · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
            by_cases hse : (decide (UInt32.ofNat (7 * (i + 1)) < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8))) = true
            · simp only [hse, ↓reduceIte, hshl2, result_bind_ok, result_pure]; exact ⟨_, rfl, r', rfl, hv'⟩
            · simp only [hse, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]; exact ⟨_, rfl, r', rfl, hv'⟩
        · simp only [hi4, Bool.false_eq_true, ↓reduceIte]
          by_cases hse : (decide (UInt32.ofNat (7 * (i + 1)) < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8))) = true
          · simp only [hse, ↓reduceIte, hshl2, result_bind_ok, result_pure]; exact ⟨_, rfl, r', rfl, hv'⟩
          · simp only [hse, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]; exact ⟨_, rfl, r', rfl, hv'⟩
      · simp only [hterm, Bool.false_eq_true, ↓reduceIte, result_pure]
        rw [show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega]
        exact read_sleb32_loop_ub_free rem (i + 1) r' _ (by omega) hv'
    · have heof : r.pos.toInt = (r.data.size : Int) := by have ⟨_, _, hle⟩ := hv; omega
      dsimp only
      rw [read_byte_some_eof hv heof]
      simp only [result_bind_ok, show (Error.Unexpected_EOF != Error.None) = true from rfl,
        ↓reduceIte, result_pure]
      exact ⟨_, rfl, r, rfl, hv⟩

/-- Theorem 17: `read_sleb32` is universally UB-free on all valid readers and fails closed on
    truncated, overlong >5-byte, and non-canonical 5th-byte sign-extension bits (`b4 & 0x78 ∉ {0x00, 0x78}`). -/
theorem read_sleb32_ub_free_and_fail_closed (r : Reader) (hv : validReader r) :
    (∃ v : I32, ∃ err : Error, ∃ r' : Reader,
      read_sleb32 (some r) = Result.ok ((v, err), some r') ∧ validReader r') ∧
    (read_sleb32 (some { data := #[], pos := (0 : I64) }) =
      Result.ok (((0 : I32), Error.Unexpected_EOF), some { data := #[], pos := (0 : I64) })) ∧
    (∀ b4 : U8,
      ((b4 &&& (128 : U8)) ≠ (0 : U8) ∨ ((b4 &&& (120 : U8)) ≠ (0 : U8) ∧ (b4 &&& (120 : U8)) ≠ (120 : U8))) →
      read_sleb32 (some { data := #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), b4], pos := (0 : I64) }) =
        Result.ok (((0 : I32), Error.LEB_Overflow),
          some { data := #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), b4], pos := (5 : I64) })) := by
  refine ⟨?_, by decide, ?_⟩
  · unfold read_sleb32 rangeLoop
    have h05 : (0 : I64).toInt < (5 : I64).toInt := by decide
    have hdiff : ((5 : I64).toInt - (0 : I64).toInt).toNat = 5 := by decide
    have h0i : (0 : I64).toInt = (0 : Int) := by decide
    simp only [h05, ↓reduceIte, hdiff]
    rw [h0i]
    obtain ⟨out, hout, hval⟩ := read_sleb32_loop_ub_free 5 0 r (0 : I64) rfl hv
    have hout' : rangeLoopNat (0 : Int) 5 (some r, (0 : I64), (0 : U32)) readSleb32Body = Result.ok out := hout
    rw [hout']
    cases out with
    | ret p =>
      obtain ⟨⟨v, err⟩, ro⟩ := p; obtain ⟨r', rfl, hv'⟩ := hval
      exact ⟨v, err, r', rfl, hv'⟩
    | done s =>
      obtain ⟨ro, _, _⟩ := s; obtain ⟨r', rfl, hv'⟩ := hval
      exact ⟨(0 : I32), Error.LEB_Overflow, r', rfl, hv'⟩
  · intro b4 hbad
    let d : OdinSlice U8 := #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), b4]
    have r0 : read_byte (some { data := d, pos := (0 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (1 : I64) }) := read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have r1 : read_byte (some { data := d, pos := (1 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (2 : I64) }) := read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have r2 : read_byte (some { data := d, pos := (2 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (3 : I64) }) := read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have r3 : read_byte (some { data := d, pos := (3 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (4 : I64) }) := read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have r4 : read_byte (some { data := d, pos := (4 : I64) }) = Result.ok ((b4, Error.None), some { data := d, pos := (5 : I64) }) := read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have hsh28 : i64Shl (u8ToI64 (b4 &&& (127 : U8))) (u32ToI64 (28 : U32)) =
        Result.ok (u8ToI64 (b4 &&& (127 : U8)) <<< Int64.ofInt (u32ToI64 (28 : U32)).toInt) :=
      i64Shl_ok (by decide) (by decide)
    change read_sleb32 (some { data := d, pos := (0 : I64) }) = Result.ok (((0 : I32), Error.LEB_Overflow), some { data := d, pos := (5 : I64) })
    unfold read_sleb32 rangeLoop
    simp only [show (0 : I64).toInt < (5 : I64).toInt by decide, ↓reduceIte,
      show ((5 : I64).toInt - (0 : I64).toInt).toNat = 5 by decide]
    rw [show (0 : I64).toInt = (0 : Int) by decide]
    by_cases hmsb : ((b4 &&& (128 : U8)) == (0 : U8)) = true
    · rcases hbad with hcont | ⟨h0, h120⟩
      · exact absurd (beq_iff_eq.mp hmsb) hcont
      · have h0' : ((b4 &&& (120 : U8)) != (0 : U8)) = true := by simp [bne, beq_false_of_ne h0]
        have h120' : ((b4 &&& (120 : U8)) != (120 : U8)) = true := by simp [bne, beq_false_of_ne h120]
        simp only [rangeLoopNat, r0, r1, r2, r3, r4, result_bind_ok, result_pure, hsh28, hmsb, h0', h120',
          show (Error.None != Error.None) = false from rfl,
          show (((128 : U8) &&& (128 : U8)) == (0 : U8)) = false by decide,
          show (((128 : U8) &&& (127 : U8))) = (0 : U8) by decide,
          show (Int64.ofInt (0 + 1 + 1 + 1 + 1) == (4 : I64)) = true by decide,
          show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (0 : U32)) = Result.ok (0 : I64) by decide,
          show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (7 : U32)) = Result.ok (0 : I64) by decide,
          show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (14 : U32)) = Result.ok (0 : I64) by decide,
          show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (21 : U32)) = Result.ok (0 : I64) by decide,
          show ((0 : I64) ||| (0 : I64)) = (0 : I64) by decide,
          show ((0 : U32) + (7 : U32)) = (7 : U32) by decide,
          show ((7 : U32) + (7 : U32)) = (14 : U32) by decide,
          show ((14 : U32) + (7 : U32)) = (21 : U32) by decide,
          show ((21 : U32) + (7 : U32)) = (28 : U32) by decide,
          Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    · have hmsb' : ((b4 &&& (128 : U8)) == (0 : U8)) = false := Bool.eq_false_iff.mpr hmsb
      simp only [rangeLoopNat, r0, r1, r2, r3, r4, result_bind_ok, result_pure, hsh28, hmsb',
        show (Error.None != Error.None) = false from rfl,
        show (((128 : U8) &&& (128 : U8)) == (0 : U8)) = false by decide,
        show (((128 : U8) &&& (127 : U8))) = (0 : U8) by decide,
        show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (0 : U32)) = Result.ok (0 : I64) by decide,
        show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (7 : U32)) = Result.ok (0 : I64) by decide,
        show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (14 : U32)) = Result.ok (0 : I64) by decide,
        show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (21 : U32)) = Result.ok (0 : I64) by decide,
        show ((0 : I64) ||| (0 : I64)) = (0 : I64) by decide,
        show ((0 : U32) + (7 : U32)) = (7 : U32) by decide,
        show ((7 : U32) + (7 : U32)) = (14 : U32) by decide,
        show ((14 : U32) + (7 : U32)) = (21 : U32) by decide,
        show ((21 : U32) + (7 : U32)) = (28 : U32) by decide,
        Bool.false_eq_true, ↓reduceIte]

/-- Theorem 18 (Exact Universal Round-Trip Bijection for WebAssembly `s33` blocktypes +
    Notorious `typeidx = 127` / `0xFF 0x00` vs `0xFF 0x7F` / `0x40` boundaries):
    For ALL valid WebAssembly `s33` values `v : I64` (`-2^32 ≤ v < 2^32`), `write_sleb33`
    emits `1..5` canonical bytes (`fuel ≥ 5`) and `read_sleb33` recovers `v` with `.None`.
    Also verifies the exact WebAssembly blocktype boundary vectors (`typeidx = 127 -> #[0xFF, 0x00]`,
    `#[0xFF, 0x7F] -> -1`, `0x40 -> -64`, `typeidx = 64 -> #[0xC0, 0x00]`, `2^32 - 1`, `-2^32`)
    and that out-of-s33 values (`2^32`, `-2^32 - 1`) are rejected by `read_sleb33` with `LEB_Overflow`. -/
theorem read_sleb33_write_sleb33_roundtrip (fuel : Nat) (hfuel : 5 ≤ fuel)
    (pre suf : OdinSlice U8) (v : I64) (hv : isValidS33 v)
    (hsize : ((pre ++ encodeSleb33 v ++ suf).size : Int) ≤ i64MaxInt) :
    (∃ buf : OdinSlice U8,
      write_sleb33 fuel (some pre) v = Result.ok (some buf) ∧
      buf = pre ++ encodeSleb33 v ∧
      1 ≤ (encodeSleb33 v).size ∧
      (encodeSleb33 v).size ≤ 5 ∧
      hasLebFraming (encodeSleb33 v) ∧
      read_sleb33 (some { data := buf ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
        Result.ok ((v, Error.None),
          some { data := buf ++ suf, pos := Int64.ofInt ((pre.size + (encodeSleb33 v).size : Nat) : Int) })) ∧
    (encodeSleb33 (127 : I64) = #[(255 : U8), (0 : U8)] ∧
     read_sleb33 (some { data := #[(255 : U8), (0 : U8)], pos := (0 : I64) }) =
       Result.ok (((127 : I64), Error.None), some { data := #[(255 : U8), (0 : U8)], pos := (2 : I64) }) ∧
     read_sleb33 (some { data := #[(255 : U8), (127 : U8)], pos := (0 : I64) }) =
       Result.ok (((-((1 : I64)), Error.None), some { data := #[(255 : U8), (127 : U8)], pos := (2 : I64) })) ∧
     encodeSleb33 (-((64 : I64))) = #[(64 : U8)] ∧
     encodeSleb33 (64 : I64) = #[(192 : U8), (0 : U8)] ∧
     encodeSleb33 (Int64.ofInt (2 ^ 32 - 1)) = #[(255 : U8), (255 : U8), (255 : U8), (255 : U8), (15 : U8)] ∧
     encodeSleb33 (Int64.ofInt (-(2 ^ 32))) = #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), (112 : U8)] ∧
     read_sleb33 (some { data := encodeSleb33 (Int64.ofInt (2 ^ 32)), pos := (0 : I64) }) =
       Result.ok (((0 : I64), Error.LEB_Overflow), some { data := encodeSleb33 (Int64.ofInt (2 ^ 32)), pos := (5 : I64) }) ∧
     read_sleb33 (some { data := encodeSleb33 (Int64.ofInt (-(2 ^ 32) - 1)), pos := (0 : I64) }) =
       Result.ok (((0 : I64), Error.LEB_Overflow), some { data := encodeSleb33 (Int64.ofInt (-(2 ^ 32) - 1)), pos := (5 : I64) })) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hfit5 : slebFits 5 v := slebFits5_of_s33 v hv
  have heq5 : encodeSleb33 v = (encodeSleb64Aux 5 v).toArray := by
    unfold encodeSleb33 encodeSleb64
    rw [encodeSleb64Aux_eq_of_fits 5 10 v (by omega) hfit5]
  obtain ⟨hge, hle, hfr⟩ := encodeSleb64Aux_len_and_framing 5 v hfit5
  have hw : write_sleb33 fuel (some pre) v = Result.ok (some (pre ++ encodeSleb33 v)) := by
    unfold write_sleb33 write_sleb64
    have hlp := write_sleb64_loop 5 fuel pre v hfuel hfit5
    rw [heq5]; dsimp only
    rw [show whileLoop fuel _ _ (some pre, v) = Result.ok (LoopOut.done (some (pre ++ (encodeSleb64Aux 5 v).toArray), if v.toBitVec.getLsbD 63 then (-((1 : I64))) else (0 : I64))) from hlp]
    rfl
  refine ⟨pre ++ encodeSleb33 v, hw, rfl,
    by rw [heq5]; simp; omega, by rw [heq5]; simp; omega, by rw [heq5]; exact hfr, ?_⟩
  unfold read_sleb33 rangeLoop
  have h05 : (0 : I64).toInt < (5 : I64).toInt := by decide
  have hdiff : ((5 : I64).toInt - (0 : I64).toInt).toNat = 5 := by decide
  have h0i : (0 : I64).toInt = (0 : Int) := by decide
  simp only [h05, ↓reduceIte, hdiff]
  rw [h0i]
  have hshr0 : v >>> Int64.ofInt ((7 * 0 : Nat) : Int) = v := by
    apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [i64_shr_getLsbD v 0 (by omega) j hj]; simp [hj]
  have hacc0 : ∀ j < 64, (0 : I64).toBitVec.getLsbD j = (decide (j < 7 * 0) && v.toBitVec.getLsbD j) := by
    intro j _; simp
  have haux := read_sleb33_roundtrip_aux 5 0 pre suf v (0 : I64) rfl (by omega) hv
    (by rw [hshr0]; exact hfit5)
    (by simpa [heq5, hshr0] using hsize) hacc0
  have haux' : rangeLoopNat (0 : Int) 5
      (some { data := pre ++ encodeSleb33 v ++ suf, pos := Int64.ofInt (pre.size : Int) }, (0 : I64), (0 : U32))
      readSleb33Body =
      Result.ok (LoopOut.ret ((v, Error.None),
        some { data := pre ++ encodeSleb33 v ++ suf,
               pos := Int64.ofInt ((pre.size + (encodeSleb33 v).size : Nat) : Int) })) := by
    simpa [heq5, hshr0] using haux
  rw [haux']; rfl

private theorem read_sleb33_loop_ub_free :
    ∀ (rem i : Nat) (r : Reader) (acc : I64),
      i + rem = 5 →
      validReader r →
      ∃ out : LoopOut (Option Reader × I64 × U32) ((I64 × Error) × Option Reader),
        rangeLoopNat (i : Int) rem (some r, acc, UInt32.ofNat (7 * i)) readSleb33Body = Result.ok out ∧
        (match out with
         | .ret ((_, _), ro) => ∃ r', ro = some r' ∧ validReader r'
         | .done (ro, _, _) => ∃ r', ro = some r' ∧ validReader r')
  | 0, _, r, acc, _, hv => ⟨LoopOut.done (some r, acc, _), rfl, r, rfl, hv⟩
  | rem + 1, i, r, acc, hsum, hv => by
    unfold rangeLoopNat readSleb33Body
    by_cases hlt : r.pos.toInt < (r.data.size : Int)
    · obtain ⟨b, r', hrb, hv', _, _, _⟩ := (read_byte_exact_and_eof r hv).2.1 hlt
      have hsh_i : (u32ToI64 (UInt32.ofNat (7 * i))).toInt = (7 * i : Int) := by
        rw [u32ToI64]
        have : (UInt32.ofNat (7 * i)).toNat = 7 * i := by
          rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        rw [this]; exact i64_ofNat_toInt_of_lt (by omega)
      have hshl : i64Shl (u8ToI64 (b &&& (127 : U8))) (u32ToI64 (UInt32.ofNat (7 * i))) =
          Result.ok (u8ToI64 (b &&& (127 : U8)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * i))).toInt) :=
        i64Shl_ok (by rw [hsh_i]; omega) (by rw [hsh_i]; omega)
      have hsh7 : UInt32.ofNat (7 * i) + (7 : U32) = UInt32.ofNat (7 * (i + 1)) := by
        apply UInt32.toNat_inj.mp
        simp [UInt32.toNat_add, UInt32.toNat_ofNat']; omega
      simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hshl, hsh7]
      by_cases hterm : ((b &&& (128 : U8)) == (0 : U8)) = true
      · simp only [hterm, ↓reduceIte]
        have hsh_i2 : (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt = (7 * (i + 1) : Int) := by
          rw [u32ToI64]
          have : (UInt32.ofNat (7 * (i + 1))).toNat = 7 * (i + 1) := by
            rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          rw [this]; exact i64_ofNat_toInt_of_lt (by omega)
        have hshl2 : i64Shl (~~~(0 : I64)) (u32ToI64 (UInt32.ofNat (7 * (i + 1)))) =
            Result.ok ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (UInt32.ofNat (7 * (i + 1)))).toInt) :=
          i64Shl_ok (by rw [hsh_i2]; omega) (by rw [hsh_i2]; omega)
        by_cases hi4 : (Int64.ofInt (i : Int) == (4 : I64)) = true
        · simp only [hi4, ↓reduceIte]
          by_cases hsb : (((b &&& (112 : U8)) != (0 : U8)) && ((b &&& (112 : U8)) != (112 : U8))) = true
          · simp only [hsb, ↓reduceIte, result_pure]; exact ⟨_, rfl, r', rfl, hv'⟩
          · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
            by_cases hse : (decide (UInt32.ofNat (7 * (i + 1)) < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8))) = true
            · simp only [hse, ↓reduceIte, hshl2, result_bind_ok, result_pure]; exact ⟨_, rfl, r', rfl, hv'⟩
            · simp only [hse, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]; exact ⟨_, rfl, r', rfl, hv'⟩
        · simp only [hi4, Bool.false_eq_true, ↓reduceIte]
          by_cases hse : (decide (UInt32.ofNat (7 * (i + 1)) < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8))) = true
          · simp only [hse, ↓reduceIte, hshl2, result_bind_ok, result_pure]; exact ⟨_, rfl, r', rfl, hv'⟩
          · simp only [hse, Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]; exact ⟨_, rfl, r', rfl, hv'⟩
      · simp only [hterm, Bool.false_eq_true, ↓reduceIte, result_pure]
        rw [show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega]
        exact read_sleb33_loop_ub_free rem (i + 1) r' _ (by omega) hv'
    · have heof : r.pos.toInt = (r.data.size : Int) := by have ⟨_, _, hle⟩ := hv; omega
      dsimp only
      rw [read_byte_some_eof hv heof]
      simp only [result_bind_ok, show (Error.Unexpected_EOF != Error.None) = true from rfl,
        ↓reduceIte, result_pure]
      exact ⟨_, rfl, r, rfl, hv⟩

/-- Theorem 19: `read_sleb33` is universally UB-free on all valid readers and fails closed on
    truncated, overlong >5-byte, and non-canonical 5th-byte sign bits (`b4 & 0x70 ∉ {0x00, 0x70}`). -/
theorem read_sleb33_ub_free_and_fail_closed (r : Reader) (hv : validReader r) :
    (∃ v : I64, ∃ err : Error, ∃ r' : Reader,
      read_sleb33 (some r) = Result.ok ((v, err), some r') ∧ validReader r') ∧
    (read_sleb33 (some { data := #[], pos := (0 : I64) }) =
      Result.ok (((0 : I64), Error.Unexpected_EOF), some { data := #[], pos := (0 : I64) })) ∧
    (∀ b4 : U8,
      ((b4 &&& (128 : U8)) ≠ (0 : U8) ∨ ((b4 &&& (112 : U8)) ≠ (0 : U8) ∧ (b4 &&& (112 : U8)) ≠ (112 : U8))) →
      read_sleb33 (some { data := #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), b4], pos := (0 : I64) }) =
        Result.ok (((0 : I64), Error.LEB_Overflow),
          some { data := #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), b4], pos := (5 : I64) })) := by
  refine ⟨?_, by decide, ?_⟩
  · unfold read_sleb33 rangeLoop
    have h05 : (0 : I64).toInt < (5 : I64).toInt := by decide
    have hdiff : ((5 : I64).toInt - (0 : I64).toInt).toNat = 5 := by decide
    have h0i : (0 : I64).toInt = (0 : Int) := by decide
    simp only [h05, ↓reduceIte, hdiff]
    rw [h0i]
    obtain ⟨out, hout, hval⟩ := read_sleb33_loop_ub_free 5 0 r (0 : I64) rfl hv
    have hout' : rangeLoopNat (0 : Int) 5 (some r, (0 : I64), (0 : U32)) readSleb33Body = Result.ok out := hout
    rw [hout']
    cases out with
    | ret p =>
      obtain ⟨⟨v, err⟩, ro⟩ := p; obtain ⟨r', rfl, hv'⟩ := hval
      exact ⟨v, err, r', rfl, hv'⟩
    | done s =>
      obtain ⟨ro, _, _⟩ := s; obtain ⟨r', rfl, hv'⟩ := hval
      exact ⟨(0 : I64), Error.LEB_Overflow, r', rfl, hv'⟩
  · intro b4 hbad
    let d : OdinSlice U8 := #[(128 : U8), (128 : U8), (128 : U8), (128 : U8), b4]
    have r0 : read_byte (some { data := d, pos := (0 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (1 : I64) }) := read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have r1 : read_byte (some { data := d, pos := (1 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (2 : I64) }) := read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have r2 : read_byte (some { data := d, pos := (2 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (3 : I64) }) := read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have r3 : read_byte (some { data := d, pos := (3 : I64) }) = Result.ok (((128 : U8), Error.None), some { data := d, pos := (4 : I64) }) := read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have r4 : read_byte (some { data := d, pos := (4 : I64) }) = Result.ok ((b4, Error.None), some { data := d, pos := (5 : I64) }) := read_byte_at (n := 5) rfl (by decide) (by decide) (by decide) rfl
    have hsh28 : i64Shl (u8ToI64 (b4 &&& (127 : U8))) (u32ToI64 (28 : U32)) =
        Result.ok (u8ToI64 (b4 &&& (127 : U8)) <<< Int64.ofInt (u32ToI64 (28 : U32)).toInt) :=
      i64Shl_ok (by decide) (by decide)
    change read_sleb33 (some { data := d, pos := (0 : I64) }) = Result.ok (((0 : I64), Error.LEB_Overflow), some { data := d, pos := (5 : I64) })
    unfold read_sleb33 rangeLoop
    simp only [show (0 : I64).toInt < (5 : I64).toInt by decide, ↓reduceIte,
      show ((5 : I64).toInt - (0 : I64).toInt).toNat = 5 by decide]
    rw [show (0 : I64).toInt = (0 : Int) by decide]
    by_cases hmsb : ((b4 &&& (128 : U8)) == (0 : U8)) = true
    · rcases hbad with hcont | ⟨h0, h112⟩
      · exact absurd (beq_iff_eq.mp hmsb) hcont
      · have h0' : ((b4 &&& (112 : U8)) != (0 : U8)) = true := by simp [bne, beq_false_of_ne h0]
        have h112' : ((b4 &&& (112 : U8)) != (112 : U8)) = true := by simp [bne, beq_false_of_ne h112]
        simp only [rangeLoopNat, r0, r1, r2, r3, r4, result_bind_ok, result_pure, hsh28, hmsb, h0', h112',
          show (Error.None != Error.None) = false from rfl,
          show (((128 : U8) &&& (128 : U8)) == (0 : U8)) = false by decide,
          show (((128 : U8) &&& (127 : U8))) = (0 : U8) by decide,
          show (Int64.ofInt (0 + 1 + 1 + 1 + 1) == (4 : I64)) = true by decide,
          show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (0 : U32)) = Result.ok (0 : I64) by decide,
          show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (7 : U32)) = Result.ok (0 : I64) by decide,
          show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (14 : U32)) = Result.ok (0 : I64) by decide,
          show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (21 : U32)) = Result.ok (0 : I64) by decide,
          show ((0 : I64) ||| (0 : I64)) = (0 : I64) by decide,
          show ((0 : U32) + (7 : U32)) = (7 : U32) by decide,
          show ((7 : U32) + (7 : U32)) = (14 : U32) by decide,
          show ((14 : U32) + (7 : U32)) = (21 : U32) by decide,
          show ((21 : U32) + (7 : U32)) = (28 : U32) by decide,
          Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    · have hmsb' : ((b4 &&& (128 : U8)) == (0 : U8)) = false := Bool.eq_false_iff.mpr hmsb
      simp only [rangeLoopNat, r0, r1, r2, r3, r4, result_bind_ok, result_pure, hsh28, hmsb',
        show (Error.None != Error.None) = false from rfl,
        show (((128 : U8) &&& (128 : U8)) == (0 : U8)) = false by decide,
        show (((128 : U8) &&& (127 : U8))) = (0 : U8) by decide,
        show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (0 : U32)) = Result.ok (0 : I64) by decide,
        show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (7 : U32)) = Result.ok (0 : I64) by decide,
        show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (14 : U32)) = Result.ok (0 : I64) by decide,
        show i64Shl (u8ToI64 (0 : U8)) (u32ToI64 (21 : U32)) = Result.ok (0 : I64) by decide,
        show ((0 : I64) ||| (0 : I64)) = (0 : I64) by decide,
        show ((0 : U32) + (7 : U32)) = (7 : U32) by decide,
        show ((7 : U32) + (7 : U32)) = (14 : U32) by decide,
        show ((14 : U32) + (7 : U32)) = (21 : U32) by decide,
        show ((21 : U32) + (7 : U32)) = (28 : U32) by decide,
        Bool.false_eq_true, ↓reduceIte]

/-! ### Part 5: WebAssembly Names & Section Framing (`write_name` ↔ `read_name`, `write_section`) -/

private theorem i64ToU32_ofInt_nat {n : Nat} (hn : n < 2 ^ 32) :
    i64ToU32 (Int64.ofInt (n : Int)) = UInt32.ofNat n := by
  apply UInt32.toNat_inj.mp
  have h1 : (Int64.ofInt (n : Int)).toInt = (n : Int) :=
    i64_ofInt_toInt_of_range (by omega) (Int.ofNat_lt.mpr (Nat.lt_trans hn (by decide)))
  have h2 : (Int64.ofInt (n : Int)).toUInt64.toNat = n := by
    have : (Int64.ofInt (n : Int)).toInt = (Int64.ofInt (n : Int)).toBitVec.toInt := rfl
    rw [h1, BitVec.toInt_eq_toNat_cond] at this
    by_cases hlt : 2 * (Int64.ofInt (n : Int)).toBitVec.toNat < 2 ^ 64
    · simp only [hlt, ↓reduceIte] at this
      change (Int64.ofInt (n : Int)).toBitVec.toNat = n; omega
    · simp only [hlt, ↓reduceIte] at this
      have := (Int64.ofInt (n : Int)).toBitVec.isLt; omega
  rw [i64ToU32, UInt64.toNat_toUInt32, h2, UInt32.toNat_ofNat']

/-- Theorem 20 (Exact Universal Round-Trip Bijection for WebAssembly `name`s):
    For ALL `s : OdinString` with `s.size < 2^32`, `write_name` followed by `read_name`
    recovers `s` with `.None` and exact cursor advancement; truncated payloads fail closed. -/
theorem read_name_write_name_roundtrip (fuel : Nat) (hfuel : 5 ≤ fuel)
    (pre suf : OdinSlice U8) (s : OdinString)
    (hs_u32 : s.size < 2 ^ 32)
    (hsize : ((pre ++ encodeName s ++ suf).size : Int) ≤ i64MaxInt) :
    (∃ buf : OdinSlice U8,
      write_name fuel (some pre) s = Result.ok (some buf) ∧
      buf = pre ++ encodeName s ∧
      read_name (some { data := buf ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
        Result.ok ((s, Error.None),
          some { data := buf ++ suf, pos := Int64.ofInt ((pre.size + (encodeName s).size : Nat) : Int) })) ∧
    (read_name (some { data := #[(3 : U8), (65 : U8), (66 : U8)], pos := (0 : I64) }) =
      Result.ok ((#[], Error.Unexpected_EOF), some { data := #[(3 : U8), (65 : U8), (66 : U8)], pos := (1 : I64) })) := by
  refine ⟨?_, by decide⟩
  have hs_i64 : (s.size : Int) ≤ i64MaxInt := by unfold i64MaxInt; omega
  have hcast := i64ToU32_ofInt_nat hs_u32
  have hw_len := (write_uleb32_exact_and_len fuel hfuel pre (UInt32.ofNat s.size)).1
  have hw : write_name fuel (some pre) s = Result.ok (some (pre ++ encodeName s)) := by
    unfold write_name encodeName write_bytes
    simp only [sliceLen_eq hs_i64, result_bind_ok, hcast, hw_len, derefMut_some, result_pure,
      Array.append_assoc]
  refine ⟨pre ++ encodeName s, hw, rfl, ?_⟩
  let u := UInt32.ofNat s.size
  have hdata_assoc : pre ++ encodeName s ++ suf = pre ++ encodeUleb32 u ++ (s ++ suf) := by
    unfold encodeName; apply Array.toList_inj.mp; simp [List.append_assoc, u]
  obtain ⟨_, _, rfl, hrt_u⟩ := read_uleb32_write_uleb32_roundtrip fuel hfuel pre (s ++ suf) u
    (by rw [← hdata_assoc]; exact hsize)
  rw [← hdata_assoc] at hrt_u
  unfold read_name
  simp only [hrt_u, result_bind_ok, show (Error.None != Error.None) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  let p1 : Nat := pre.size + (encodeUleb32 u).size
  have hp1_int : (Int64.ofInt (p1 : Int)).toInt = (p1 : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by
      have : p1 ≤ (pre ++ encodeName s ++ suf).size := by simp [encodeName, p1, u]
      unfold i64MaxInt at hsize; omega)
  have hu_int : (u32ToI64 u).toInt = (s.size : Int) := by
    rw [u32ToI64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hs_u32]
    exact i64_ofNat_toInt_of_lt (Nat.lt_trans (by assumption) (by decide))
  have hvr1 : validReader { data := pre ++ encodeName s ++ suf, pos := Int64.ofInt (p1 : Int) } :=
    ⟨hsize, by show 0 ≤ (Int64.ofInt (p1 : Int)).toInt; rw [hp1_int]; omega,
      by show (Int64.ofInt (p1 : Int)).toInt ≤ ((pre ++ encodeName s ++ suf).size : Int)
         rw [hp1_int]; have : p1 ≤ (pre ++ encodeName s ++ suf).size := by simp [encodeName, p1, u]
         exact Int.ofNat_le.mpr this⟩
  have hle_tot : (Int64.ofInt (p1 : Int)).toInt + (u32ToI64 u).toInt ≤ ((pre ++ encodeName s ++ suf).size : Int) := by
    rw [hp1_int, hu_int]; simp [encodeName, p1, u]; omega
  obtain ⟨bs, r2, hrb, _, hdata2, hpos2, hbs_eq⟩ :=
    (read_bytes_exact_and_bounds _ hvr1 (u32ToI64 u)).2.2.1 (by rw [hu_int]; omega) hle_tot
  have hbs_s : bs = s := by
    rw [hbs_eq, hp1_int, hu_int]
    have hdata_mid : pre ++ encodeName s ++ suf = (pre ++ encodeUleb32 u) ++ s ++ suf := by
      unfold encodeName; apply Array.toList_inj.mp; simp [List.append_assoc, u]
    have hp1_eq : (pre ++ encodeUleb32 u).size = p1 := by simp [p1]
    have hto1 : (p1 : Int).toNat = (pre ++ encodeUleb32 u).size := by rw [hp1_eq]; omega
    have hto2 : ((p1 : Int) + (s.size : Int)).toNat = (pre ++ encodeUleb32 u).size + s.size := by
      rw [hp1_eq]; omega
    rw [hdata_mid, hto1, hto2]
    exact array_extract_middle (pre ++ encodeUleb32 u) s suf
  have hr2_eq : r2 = { data := pre ++ encodeName s ++ suf,
                       pos := Int64.ofInt ((pre.size + (encodeName s).size : Nat) : Int) } := by
    cases r2 with
    | mk d p =>
      simp only at hdata2 hpos2
      subst hdata2
      congr 1
      apply Int64.toInt_inj.mp
      rw [hpos2, hp1_int, hu_int, i64_ofInt_toInt_of_range (by omega)
        (by have : pre.size + (encodeName s).size ≤ (pre ++ encodeName s ++ suf).size := by simp
            unfold i64MaxInt at hsize; omega)]
      simp [encodeName, p1, u]; omega
  dsimp only [p1] at hrb
  simp only [hrb, result_bind_ok, show (Error.None != Error.None) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, result_pure, hbs_s, hr2_eq]

/-- Theorem 21 (Exact WebAssembly Section Framing & Parse-Back):
    For ALL `id : U8` and `payload : OdinSlice U8` with `payload.size < 2^32`, `write_section`
    emits exact `#[id] ++ encodeUleb32 payload.size ++ payload`, and reading back `read_byte` +
    `read_uleb32` + `read_bytes` recovers `(id, payload)` at exact EOF. -/
theorem write_section_exact_and_roundtrip (fuel : Nat) (hfuel : 5 ≤ fuel)
    (pre suf : OdinSlice U8) (id : U8) (payload : OdinSlice U8)
    (hpl_u32 : payload.size < 2 ^ 32)
    (hsize : ((pre ++ encodeSection id payload ++ suf).size : Int) ≤ i64MaxInt) :
    ∃ buf : OdinSlice U8,
      write_section fuel (some pre) id payload = Result.ok (some buf) ∧
      buf = pre ++ encodeSection id payload ∧
      parseSection (some { data := buf ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
      Result.ok (id, Error.None, UInt32.ofNat payload.size, Error.None, payload, Error.None,
        some { data := buf ++ suf,
               pos := Int64.ofInt ((pre.size + (encodeSection id payload).size : Nat) : Int) }) := by
  have hpl_i64 : (payload.size : Int) ≤ i64MaxInt := by unfold i64MaxInt; omega
  have hcast := i64ToU32_ofInt_nat hpl_u32
  have hw_len := (write_uleb32_exact_and_len fuel hfuel (pre.push id) (UInt32.ofNat payload.size)).1
  have hw : write_section fuel (some pre) id payload = Result.ok (some (pre ++ encodeSection id payload)) := by
    unfold write_section encodeSection write_byte write_bytes
    simp only [derefMut_some, result_bind_ok, sliceLen_eq hpl_i64, hcast, hw_len, result_pure]
    congr 2
    apply Array.toList_inj.mp; simp [List.append_assoc]
  refine ⟨pre ++ encodeSection id payload, hw, rfl, ?_⟩
  let u := UInt32.ofNat payload.size
  let data := pre ++ encodeSection id payload ++ suf
  have hsize_d : (data.size : Int) ≤ i64MaxInt := hsize
  have hpre_int : (Int64.ofInt (pre.size : Int)).toInt = (pre.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by
      have : pre.size ≤ data.size := by simp [data]
      unfold i64MaxInt at hsize_d; omega)
  have hvr0 : validReader { data := data, pos := Int64.ofInt (pre.size : Int) } :=
    ⟨hsize_d, by show 0 ≤ (Int64.ofInt (pre.size : Int)).toInt; rw [hpre_int]; omega,
      by show (Int64.ofInt (pre.size : Int)).toInt ≤ (data.size : Int); rw [hpre_int]; have : pre.size ≤ data.size := by simp [data]
         exact Int.ofNat_le.mpr this⟩
  have hlt0 : (Int64.ofInt (pre.size : Int)).toInt < (data.size : Int) := by
    rw [hpre_int]; simp [data, encodeSection]; omega
  have hrb0 := read_byte_some_lt hvr0 hlt0
  have hid_eq : data[(Int64.ofInt (pre.size : Int)).toInt.toNat]'(by omega) = id := by
    have hidx : (Int64.ofInt (pre.size : Int)).toInt.toNat = pre.size := by rw [hpre_int]; omega
    have hmid : data = pre ++ #[id] ++ (encodeUleb32 u ++ payload ++ suf) := by
      simp only [data, encodeSection, u]; apply Array.toList_inj.mp; simp [List.append_assoc]
    have h1 := array_getElem_middle pre #[id] (encodeUleb32 u ++ payload ++ suf) 0 (by simp)
    simp only [Nat.add_zero] at h1
    have h2 : ∀ (a b : OdinSlice U8) (hab : a = b) (k : Nat) (hk : k < a.size), a[k]'hk = b[k]'(hab ▸ hk) := fun _ _ hab _ _ => by cases hab; rfl
    have h3 : ∀ (a : OdinSlice U8) (i j : Nat) (hij : i = j) (hi : i < a.size), a[i]'hi = a[j]'(hij ▸ hi) := fun _ _ _ hij _ => by cases hij; rfl
    exact (h3 data _ _ hidx (by omega)).trans ((h2 data _ hmid pre.size _).trans h1)
  have hpos1 : Int64.ofInt (pre.size : Int) + (1 : I64) = Int64.ofInt ((pre.size + 1 : Nat) : Int) := by
    apply Int64.toInt_inj.mp
    have h1 : (1 : I64).toInt = 1 := by decide
    have hdsz : data.size = pre.size + (1 + (encodeUleb32 u).size + payload.size) + suf.size := by simp [data, encodeSection, u]; omega
    have hlt_max : (pre.size : Int) + 1 < 2 ^ 63 := by unfold i64MaxInt at hsize_d; omega
    rw [i64_add_toInt_of_range (by rw [hpre_int, h1]; omega) (by rw [hpre_int, h1]; omega),
        hpre_int, h1, i64_ofInt_toInt_of_range (by omega) (by omega)]
    omega
  rw [hid_eq, hpos1] at hrb0
  have hdata_u : data = (pre.push id) ++ encodeUleb32 u ++ (payload ++ suf) := by
    simp only [data, encodeSection, u]; apply Array.toList_inj.mp; simp [List.append_assoc]
  obtain ⟨_, _, rfl, hrt_u⟩ := read_uleb32_write_uleb32_roundtrip fuel hfuel (pre.push id) (payload ++ suf) u
    (by rw [← hdata_u]; exact hsize)
  have hpush_sz : (pre.push id).size = pre.size + 1 := by simp
  rw [← hdata_u, hpush_sz] at hrt_u
  let p2 : Nat := pre.size + 1 + (encodeUleb32 u).size
  have hp2_int : (Int64.ofInt (p2 : Int)).toInt = (p2 : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by
      have : p2 ≤ data.size := by simp [data, encodeSection, p2, u]
      unfold i64MaxInt at hsize_d; omega)
  have hu_int : (u32ToI64 u).toInt = (payload.size : Int) := by
    rw [u32ToI64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hpl_u32]
    exact i64_ofNat_toInt_of_lt (Nat.lt_trans (by assumption) (by decide))
  have hvr2 : validReader { data := data, pos := Int64.ofInt (p2 : Int) } :=
    ⟨hsize_d, by show 0 ≤ (Int64.ofInt (p2 : Int)).toInt; rw [hp2_int]; omega,
      by show (Int64.ofInt (p2 : Int)).toInt ≤ (data.size : Int); rw [hp2_int]
         have : p2 ≤ data.size := by simp [data, encodeSection, p2, u]
         exact Int.ofNat_le.mpr this⟩
  have hle_tot : (Int64.ofInt (p2 : Int)).toInt + (u32ToI64 u).toInt ≤ (data.size : Int) := by
    rw [hp2_int, hu_int]; simp [data, encodeSection, p2, u]; omega
  obtain ⟨bs, r3, hrb3, _, hdata3, hpos3, hbs_eq⟩ :=
    (read_bytes_exact_and_bounds _ hvr2 (u32ToI64 u)).2.2.1 (by rw [hu_int]; omega) hle_tot
  have hbs_pl : bs = payload := by
    rw [hbs_eq, hp2_int, hu_int]
    have hdata_mid : data = (pre.push id ++ encodeUleb32 u) ++ payload ++ suf := by
      simp only [data, encodeSection, u]; apply Array.toList_inj.mp; simp [List.append_assoc]
    have hp2_eq : (pre.push id ++ encodeUleb32 u).size = p2 := by simp [p2]
    have hto1 : (p2 : Int).toNat = (pre.push id ++ encodeUleb32 u).size := by rw [hp2_eq]; omega
    have hto2 : ((p2 : Int) + (payload.size : Int)).toNat = (pre.push id ++ encodeUleb32 u).size + payload.size := by
      rw [hp2_eq]; omega
    rw [hdata_mid, hto1, hto2]
    exact array_extract_middle (pre.push id ++ encodeUleb32 u) payload suf
  have hr3_eq : r3 = { data := data,
                       pos := Int64.ofInt ((pre.size + (encodeSection id payload).size : Nat) : Int) } := by
    cases r3 with
    | mk d p =>
      simp only at hdata3 hpos3
      subst hdata3
      congr 1
      apply Int64.toInt_inj.mp
      rw [hpos3, hp2_int, hu_int, i64_ofInt_toInt_of_range (by omega)
        (by have : pre.size + (encodeSection id payload).size ≤ data.size := by simp [data]
            unfold i64MaxInt at hsize_d; omega)]
      simp [encodeSection, p2, u]; omega
  unfold parseSection
  dsimp only [p2, data, u] at hrb3
  dsimp only [data, u] at hrb0 hrt_u hr3_eq
  simp only [hrb0, hrt_u, hrb3, result_bind_ok, result_pure, hbs_pl, hr3_eq]

end TinyQueryVerified.Stage32WasmShakeLebProof
