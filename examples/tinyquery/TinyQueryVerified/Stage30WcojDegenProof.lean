import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import TinyQueryVerified.Stage30WcojDegenCaptured
import TinyQueryVerified.Stage30WcojDegenSpec

/-!
# Stage 30 Track 4 Proofs — `uop/extras/wcoj_degen.odin`

Machine-checked proofs for unmodified `/Users/cyberistic/Documents/tinyquery/tinyquery/uop/extras/wcoj_degen.odin`:
1. `degen_chk_add` & `degen_chk_mul`: exact arithmetic, sticky overflow flag, heap framing, dangling-ptr UB.
2. `degen_cols_match`:
   - **Machine-proven BUG W1 (`degen_cols_match_alias_diff_len_bug`)**: returns `true` when `raw_data(a) == raw_data(b)` even if `len(a) ≠ len(b)`!
   - Universal iff correctness on equal-length valid `SepHeap` `[]i64` slices + nil semantics.
3. `degen_extract_self_join`:
   - **Machine-proven BUG W2 (`degen_extract_self_join_empty_atoms_oob_bug`)**: OOB panic on empty `atoms`.
   - **Machine-proven BUG W3 (`degen_extract_self_join_short_col_oob_bug`)**: OOB panic when `len(cols[k]) < n_rows`.
   - **Machine-proven BUG W4a (`degen_extract_self_join_alias_corrupts_deg_bug`)**: aliasing `tot_deg = out_deg` corrupts degree counts.
   - **Machine-proven BUG W4b (`degen_extract_self_join_stale_deg_bug`)**: stale non-zero output buffers accumulate garbage.
   - **Universal soundness (`degen_extract_self_join_soundness`)**: UB-freedom, heap framing, anti-symmetric simple oriented graph on `0..<n_vars`, exact `tot_deg`/`out_deg`, handshaking `∑ tot_deg = 2|E|`, `∑ out_deg = |E|`, `|E| ≤ 28`.
4. Mathematical exactness of Chiba–Nishizeki triangle (dir & FF with self-loops), degree-2 wing absorption + max-anchored weighted C4, and K4 24-permutation factorization, PLUS machine-checked overflow counterexamples (**BUG W5** & **BUG W6**).
-/

namespace TinyQueryVerified.Stage30WcojDegenProof

open LeadinTrusted
open TinyQueryVerified.Stage30WcojDegenCaptured
open TinyQueryVerified.Stage30WcojDegenSpec

-- ============================================================
-- Section 0: Small reusable Result, Int64, SepHeap & sum lemmas
-- ============================================================

private theorem bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

private theorem pure_ok {α : Type} (x : α) :
    (pure x : Result α) = .ok x := rfl

private theorem int64_ofInt_nat_toInt {k : Nat} (hk : (k : Int) ≤ i64MaxInt) :
    (Int64.ofInt (k : Int)).toInt = (k : Int) :=
  int64_toInt_ofInt_of_range (by unfold i64MaxInt at hk; omega) (by unfold i64MaxInt at hk; omega)

private theorem i64_ofInt_toInt (x : I64) : Int64.ofInt x.toInt = x :=
  Int64.ofInt_toInt x

private theorem i8_toUInt8_toInt8 (v : I8) : v.toUInt8.toInt8 = v := by
  cases v with | ofUInt8 b => rfl

private theorem i64_toUInt64_toInt64 (x : I64) : x.toUInt64.toInt64 = x := by
  cases x with | ofUInt64 b => rfl

private theorem i64_le_iff (a b : I64) : a ≤ b ↔ a.toInt ≤ b.toInt :=
  Int64.le_iff_toInt_le

private theorem i64_lt_iff (a b : I64) : a < b ↔ a.toInt < b.toInt :=
  Int64.lt_iff_toInt_lt

private theorem i64_sub_one_eq (n : I64) :
    Int64.ofInt (n.toInt - 1) = n - (1 : I64) := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_ofInt, Int64.toBitVec_sub]
  have h1 : n.toInt - 1 = n.toInt + (-1 : Int) := by omega
  rw [h1, BitVec.ofInt_add, ← Int64.toBitVec_ofInt, Int64.ofInt_toInt]
  rw [BitVec.sub_eq_add_neg]; rfl

private theorem ptrAdd_alloc {p q : Ptr} {d : I64} (h : ptrAdd p d = .ok q) :
    q.alloc = p.alloc := by
  unfold ptrAdd at h
  dsimp only at h
  split at h
  · cases h
  · cases h; rfl

private theorem indexHeapArr2DI8_eq {p : Ptr} {x : Nat}
    (hnn : 0 ≤ p.offset.toInt) (hmax : p.offset.toInt + 64 ≤ i64MaxInt) (hx : x < 8) :
    indexHeapArr2DI8 p 8 8 (Int64.ofInt (x : Int)) =
      .ok { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (x : Int) * 8) } := by
  have hx8 : (Int64.ofInt (x : Int)).toInt = (x : Int) :=
    int64_ofInt_nat_toInt (by unfold i64MaxInt; omega)
  have hxmul : (Int64.ofInt ((x : Int) * 8)).toInt = (x : Int) * 8 :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  unfold indexHeapArr2DI8
  have hcond1 : ((Int64.ofInt (x : Int)).toInt < 0 || (Int64.ofInt (x : Int)).toInt ≥ ((8 : Nat) : Int)) = false := by
    rw [hx8]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hcond2 : ¬ ((x : Int) * ((8 : Nat) : Int) > i64MaxInt) := by
    unfold i64MaxInt; omega
  rw [hcond1]
  simp only [Bool.false_eq_true, ↓reduceIte, hx8, hcond2]
  have hpa := ptrAdd_of_in_range (p := p) (delta := Int64.ofInt ((x : Int) * 8))
    (by rw [hxmul]; unfold i64MinInt; omega)
    (by rw [hxmul]; unfold i64MaxInt at hmax ⊢; omega)
  rw [hxmul] at hpa
  exact hpa

private theorem validBuf64_cell_ptr {p : Ptr} {x y : Nat}
    (hnn : 0 ≤ p.offset.toInt) (hmax : p.offset.toInt + 64 ≤ i64MaxInt) (hx : x < 8) (hy : y < 8) :
    ptrAdd { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (x : Int) * 8) }
      (Int64.ofInt (y : Int)) =
      .ok { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (x : Int) * 8 + (y : Int)) } := by
  have hy8 : (Int64.ofInt (y : Int)).toInt = (y : Int) :=
    int64_ofInt_nat_toInt (by unfold i64MaxInt; omega)
  have hoff1 : (Int64.ofInt (p.offset.toInt + (x : Int) * 8)).toInt = p.offset.toInt + (x : Int) * 8 :=
    int64_toInt_ofInt_of_range (by unfold i64MaxInt at hmax; omega) (by unfold i64MaxInt at hmax; omega)
  have h1 := ptrAdd_of_in_range
    (p := { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (x : Int) * 8) })
    (delta := Int64.ofInt (y : Int))
    (by rw [hoff1, hy8]; unfold i64MinInt; omega)
    (by rw [hoff1, hy8]; unfold i64MaxInt at hmax ⊢; omega)
  rw [hoff1, hy8] at h1
  exact h1

private theorem validBuf64_writeEdgeDir {h : SepHeap} {p : Ptr} {x y : Nat} (v : I8)
    (hb : validBuf64 h p) (hx : x < 8) (hy : y < 8) :
    ∃ h', writeEdgeDir h p x y v = .ok h' ∧
      validBuf64 h' p ∧
      readEdgeDir h' p x y = .ok v ∧
      (∀ x' y', x' < 8 → y' < 8 → (x' ≠ x ∨ y' ≠ y) →
        readEdgeDir h' p x' y' = readEdgeDir h p x' y') ∧
      (∀ k, k ≠ p.alloc → h' k = h k) := by
  rcases hb with ⟨hnn, hmax, blk, hblk, hsz⟩
  have hy8 : (Int64.ofInt (y : Int)).toInt = (y : Int) :=
    int64_ofInt_nat_toInt (by unfold i64MaxInt; omega)
  have hrow := indexHeapArr2DI8_eq hnn hmax hx
  let q : Ptr := { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (x : Int) * 8 + (y : Int)) }
  have hcell : ptrAdd { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (x : Int) * 8) }
      (Int64.ofInt (y : Int)) = .ok q := validBuf64_cell_ptr hnn hmax hx hy
  have hqoff : q.offset.toInt = p.offset.toInt + (x : Int) * 8 + (y : Int) :=
    int64_toInt_ofInt_of_range (by unfold i64MaxInt at hmax; omega) (by unfold i64MaxInt at hmax; omega)
  have hlt : q.offset.toInt.toNat < blk.size := by omega
  have hwb := writeByte_of_lookup (h := h) (p := q) (v := v.toUInt8) hblk (by omega) hlt
  let blk' := blk.set q.offset.toInt.toNat v.toUInt8 hlt
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  have hwb' : writeByte h q v.toUInt8 = .ok h' := hwb
  have hyc : ((Int64.ofInt (y : Int)).toInt < 0 || (Int64.ofInt (y : Int)).toInt ≥ ((8 : Nat) : Int)) = false := by
    rw [hy8]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  refine ⟨h', ?_, ?_, ?_, ?_, ?_⟩
  · unfold writeEdgeDir writeArrI8 writeI8
    rw [hrow, bind_ok, hyc]
    simp only [Bool.false_eq_true, ↓reduceIte, hcell, bind_ok]
    exact hwb'
  · refine ⟨hnn, hmax, blk', by simp [h'], ?_⟩
    simpa [blk'] using hsz
  · unfold readEdgeDir readArrI8 readI8
    rw [hrow, bind_ok, hyc]
    simp only [Bool.false_eq_true, ↓reduceIte, hcell, bind_ok]
    rw [readByte_writeByte_self hwb', bind_ok, pure_ok, i8_toUInt8_toInt8]
  · intro x' y' hx' hy' hne
    have hy'8 : (Int64.ofInt (y' : Int)).toInt = (y' : Int) :=
      int64_ofInt_nat_toInt (by unfold i64MaxInt; omega)
    have hrow' := indexHeapArr2DI8_eq hnn hmax hx'
    let q' : Ptr := { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (x' : Int) * 8 + (y' : Int)) }
    have hcell' : ptrAdd { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (x' : Int) * 8) }
        (Int64.ofInt (y' : Int)) = .ok q' := validBuf64_cell_ptr hnn hmax hx' hy'
    have hq'off : q'.offset.toInt = p.offset.toInt + (x' : Int) * 8 + (y' : Int) :=
      int64_toInt_ofInt_of_range (by unfold i64MaxInt at hmax; omega) (by unfold i64MaxInt at hmax; omega)
    have hqne : q'.offset.toInt ≠ q.offset.toInt := by omega
    have hy'c : ((Int64.ofInt (y' : Int)).toInt < 0 || (Int64.ofInt (y' : Int)).toInt ≥ ((8 : Nat) : Int)) = false := by
      rw [hy'8]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    unfold readEdgeDir readArrI8 readI8
    rw [hrow', bind_ok, hy'c]
    simp only [Bool.false_eq_true, ↓reduceIte, hcell', bind_ok]
    rw [readByte_writeByte_other_off (q := q') hwb' rfl hqne]
  · intro k hk
    simp [h', hk]

private theorem validBuf64_writeArrI64LE {h : SepHeap} {p : Ptr} {v : Nat} (val : I64)
    (hb : validBuf64 h p) (hv : v < 8) :
    ∃ h', writeArrI64LE h p 8 (Int64.ofInt (v : Int)) val = .ok h' ∧
      validBuf64 h' p ∧
      readArrI64LE h' p 8 (Int64.ofInt (v : Int)) = .ok val ∧
      (∀ v', v' < 8 → v' ≠ v →
        readArrI64LE h' p 8 (Int64.ofInt (v' : Int)) = readArrI64LE h p 8 (Int64.ofInt (v' : Int))) ∧
      (∀ k, k ≠ p.alloc → h' k = h k) := by
  rcases hb with ⟨hnn, hmax, blk, hblk, hsz⟩
  have hv8 : (Int64.ofInt (v : Int)).toInt = (v : Int) :=
    int64_ofInt_nat_toInt (by unfold i64MaxInt; omega)
  have hvmul : (Int64.ofInt ((v : Int) * 8)).toInt = (v : Int) * 8 :=
    int64_toInt_ofInt_of_range (by omega) (by omega)
  let q : Ptr := { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (v : Int) * 8) }
  have hptr : ptrAdd p (Int64.ofInt ((v : Int) * 8)) = .ok q := by
    have h1 := ptrAdd_of_in_range (p := p) (delta := Int64.ofInt ((v : Int) * 8))
      (by rw [hvmul]; unfold i64MinInt; omega)
      (by rw [hvmul]; unfold i64MaxInt at hmax ⊢; omega)
    rw [hvmul] at h1
    exact h1
  have hqoff : q.offset.toInt = p.offset.toInt + (v : Int) * 8 :=
    int64_toInt_ofInt_of_range (by unfold i64MaxInt at hmax; omega) (by unfold i64MaxInt at hmax; omega)
  have hwu := writeU64LE_of_lookup (h := h) (p := q) (v := val.toUInt64) hblk (by omega) (by omega)
  let blk' := writeU64Block blk q.offset.toInt.toNat val.toUInt64
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  have hwu' : writeU64LE h q val.toUInt64 = .ok h' := hwu
  have hcond1 : ((Int64.ofInt (v : Int)).toInt < 0 || (Int64.ofInt (v : Int)).toInt ≥ ((8 : Nat) : Int)) = false := by
    rw [hv8]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hcond2 : ¬ ((v : Int) * 8 > i64MaxInt) := by
    unfold i64MaxInt; omega
  refine ⟨h', ?_, ?_, ?_, ?_, ?_⟩
  · unfold writeArrI64LE writeI64LE
    rw [hcond1]
    simp only [Bool.false_eq_true, ↓reduceIte, hv8, hcond2, hptr, bind_ok]
    exact hwu'
  · refine ⟨hnn, hmax, blk', by simp [h'], ?_⟩
    rw [writeU64Block_size]; exact hsz
  · unfold readArrI64LE readI64LE
    rw [hcond1]
    simp only [Bool.false_eq_true, ↓reduceIte, hv8, hcond2, hptr, bind_ok]
    rw [readU64LE_writeU64LE hwu', bind_ok, pure_ok, i64_toUInt64_toInt64]
  · intro v' hv' hne
    have hv'8 : (Int64.ofInt (v' : Int)).toInt = (v' : Int) :=
      int64_ofInt_nat_toInt (by unfold i64MaxInt; omega)
    have hv'mul : (Int64.ofInt ((v' : Int) * 8)).toInt = (v' : Int) * 8 :=
      int64_toInt_ofInt_of_range (by omega) (by omega)
    let q' : Ptr := { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + (v' : Int) * 8) }
    have hptr' : ptrAdd p (Int64.ofInt ((v' : Int) * 8)) = .ok q' := by
      have h1 := ptrAdd_of_in_range (p := p) (delta := Int64.ofInt ((v' : Int) * 8))
        (by rw [hv'mul]; unfold i64MinInt; omega)
        (by rw [hv'mul]; unfold i64MaxInt at hmax ⊢; omega)
      rw [hv'mul] at h1
      exact h1
    have hq'off : q'.offset.toInt = p.offset.toInt + (v' : Int) * 8 :=
      int64_toInt_ofInt_of_range (by unfold i64MaxInt at hmax; omega) (by unfold i64MaxInt at hmax; omega)
    have hq0 : 0 ≤ q.offset.toInt := by rw [hqoff]; omega
    have hq'0 : 0 ≤ q'.offset.toInt := by rw [hq'off]; omega
    have hqnat : (q.offset.toInt.toNat : Int) = p.offset.toInt + (v : Int) * 8 := by
      rw [Int.toNat_of_nonneg hq0, hqoff]
    have hq'nat : (q'.offset.toInt.toNat : Int) = p.offset.toInt + (v' : Int) * 8 := by
      rw [Int.toNat_of_nonneg hq'0, hq'off]
    have hbyte_eq : ∀ j (hj : j < 8),
        blk'[q'.offset.toInt.toNat + j]'(by rw [writeU64Block_size]; omega) =
        blk[q'.offset.toInt.toNat + j]'(by omega) := by
      intro j hj
      exact writeU64Block_getElem_outside (by omega) (by omega)
    have hbyte0 : blk'[q'.offset.toInt.toNat]'(by rw [writeU64Block_size]; omega) =
        blk[q'.offset.toInt.toNat]'(by omega) := hbyte_eq 0 (by omega)
    have hru1 := readU64LE_of_lookup (h := h') (p := q') (blk := blk') (by simp [h', q']) hq'0
      (by rw [writeU64Block_size]; omega)
    have hru2 := readU64LE_of_lookup (h := h) (p := q') hblk hq'0 (by omega)
    have hcond1' : ((Int64.ofInt (v' : Int)).toInt < 0 || (Int64.ofInt (v' : Int)).toInt ≥ ((8 : Nat) : Int)) = false := by
      rw [hv'8]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hcond2' : ¬ ((v' : Int) * 8 > i64MaxInt) := by
      unfold i64MaxInt; omega
    unfold readArrI64LE readI64LE
    rw [hcond1']
    simp only [Bool.false_eq_true, ↓reduceIte, hv'8, hcond2', hptr', bind_ok]
    rw [hru1, hru2]
    simp only [bind_ok, pure_ok]
    congr 1; congr 1
    rw [hbyte0, hbyte_eq 1 (by omega), hbyte_eq 2 (by omega), hbyte_eq 3 (by omega),
        hbyte_eq 4 (by omega), hbyte_eq 5 (by omega), hbyte_eq 6 (by omega), hbyte_eq 7 (by omega)]
  · intro k hk
    simp [h', hk]

private theorem readEdgeDir_congr {h1 h2 : SepHeap} {p : Ptr} {x y : Nat}
    (heq : h1 p.alloc = h2 p.alloc) :
    readEdgeDir h1 p x y = readEdgeDir h2 p x y := by
  unfold readEdgeDir
  cases hrow : indexHeapArr2DI8 p 8 8 (Int64.ofInt (x : Int)) with
  | ub m => rfl
  | ok r =>
    have hralloc : r.alloc = p.alloc := by
      unfold indexHeapArr2DI8 at hrow
      split at hrow
      · cases hrow
      · split at hrow
        · cases hrow
        · exact ptrAdd_alloc hrow
    rw [bind_ok, bind_ok]
    unfold readArrI8 readI8
    split
    · rfl
    · cases hq : ptrAdd r (Int64.ofInt (y : Int)) with
      | ub m => rfl
      | ok q =>
        rw [bind_ok, bind_ok]
        have hqalloc : q.alloc = p.alloc := by rw [ptrAdd_alloc hq, hralloc]
        have hrb := readByte_congr (h1 := h1) (h2 := h2) (p := q) (by rw [hqalloc]; exact heq)
        rw [hrb]

private theorem readArrI64LE_congr {h1 h2 : SepHeap} {p : Ptr} {n : Nat} {idx : I64}
    (heq : h1 p.alloc = h2 p.alloc) :
    readArrI64LE h1 p n idx = readArrI64LE h2 p n idx := by
  unfold readArrI64LE readI64LE
  split
  · rfl
  · split
    · rfl
    · cases hq : ptrAdd p (Int64.ofInt (idx.toInt * 8)) with
      | ub m => rfl
      | ok q =>
        rw [bind_ok, bind_ok]
        have hru := readU64LE_congr (h1 := h1) (h2 := h2) (p := q) (by rw [ptrAdd_alloc hq]; exact heq)
        rw [hru]

private theorem readSliceI64LE_valid {h : SepHeap} {p : Ptr} {n idx : I64}
    (hs : validI64Slice h p n) (hi0 : 0 ≤ idx.toInt) (hin : idx.toInt < n.toInt) :
    ∃ v, readSliceI64LE h p n idx = .ok v := by
  rcases hs with ⟨hn, hoff, hmax, blk, hblk, hsz⟩
  have himul : (Int64.ofInt (idx.toInt * 8)).toInt = idx.toInt * 8 :=
    int64_toInt_ofInt_of_range (by omega) (by unfold i64MaxInt at hmax; omega)
  let q : Ptr := { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + idx.toInt * 8) }
  have hptr : ptrAdd p (Int64.ofInt (idx.toInt * 8)) = .ok q := by
    have h1 := ptrAdd_of_in_range (p := p) (delta := Int64.ofInt (idx.toInt * 8))
      (by rw [himul]; unfold i64MinInt; omega)
      (by rw [himul]; unfold i64MaxInt at hmax ⊢; omega)
    rw [himul] at h1
    exact h1
  have hqoff : q.offset.toInt = p.offset.toInt + idx.toInt * 8 :=
    int64_toInt_ofInt_of_range (by omega) (by unfold i64MaxInt at hmax; omega)
  have hru := readU64LE_of_lookup (h := h) (p := q) hblk (by omega) (by omega)
  have hcond1 : (idx.toInt < 0 || idx.toInt ≥ n.toInt) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hcond2 : ¬ (idx.toInt * 8 > i64MaxInt) := by
    unfold i64MaxInt at hmax ⊢; omega
  unfold readSliceI64LE readI64LE
  rw [hcond1]
  simp only [Bool.false_eq_true, ↓reduceIte, hcond2, hptr, bind_ok]
  rw [hru, bind_ok, pure_ok]
  exact ⟨_, rfl⟩

private theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumNat_add {n : Nat} (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; omega

private theorem sumNat_zero {n : Nat} : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumNat, ih]

private theorem sumNat_mul_left {n : Nat} (c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.mul_add]

private theorem sumNat_mul_right {n : Nat} (f : Nat → Nat) (c : Nat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.add_mul]

private theorem sumNat_swap {m n : Nat} (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumNat, sumNat_zero]
  | succ k ih =>
    simp only [sumNat, ih]
    rw [← sumNat_add]

private theorem sumNat_indicator_eq {n k : Nat} (hk : k < n) (v : Nat) :
    sumNat n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases hkm : k = m
    · subst hkm
      have h0 : sumNat k (fun i => if i = k then v else 0) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun i hi => by simp [Nat.ne_of_lt hi]), sumNat_zero]
      simp [h0]
    · have hlt : k < m := by omega
      simp [Ne.symm hkm, ih hlt]

private theorem sumNat_update {n k : Nat} (hk : k < n) (f : Nat → Nat) (v : Nat) :
    sumNat n (fun i => if i = k then v else f i) + f k = sumNat n f + v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases hkm : k = m
    · subst hkm
      have hrest : sumNat k (fun i => if i = k then v else f i) = sumNat k f :=
        sumNat_congr (fun i hi => by simp [Nat.ne_of_lt hi])
      rw [hrest]; simp; omega
    · have hlt : k < m := by omega
      have h1 := ih hlt
      simp [Ne.symm hkm]; omega

private theorem sumNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))

private theorem sumNat_const {n c : Nat} : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.succ_mul]

private theorem sumNat_split {a b : Nat} (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega]
    simp only [sumNat, ih]
    omega

-- ============================================================
-- Section 1: `degen_chk_add` & `degen_chk_mul`
-- ============================================================

/-- Exact specification of captured `degen_chk_add`:
- When `a + b ∈ [i64MinInt, i64MaxInt]`, returns exact sum with heap completely unchanged.
- When `a + b` overflows and `ov` is a live writable bool cell, returns wrapping sum,
  sets `ov^ = true`, and frames all other heap allocations. -/
theorem degen_chk_add_exact (h : SepHeap) (a b : I64) (ov : Ptr) :
    let s := a.toInt + b.toInt
    (i64MinInt ≤ s ∧ s ≤ i64MaxInt →
      degen_chk_add h a b ov = .ok (Int64.ofInt s, h)) ∧
    ((s > i64MaxInt ∨ s < i64MinInt) → validBoolPtr h ov →
      ∃ h', degen_chk_add h a b ov = .ok (Int64.ofInt s, h') ∧
        readBoolByte h' ov = .ok true ∧
        ∀ k, k ≠ ov.alloc → h' k = h k) := by
  dsimp only
  constructor
  · intro ⟨hlo, hhi⟩
    unfold degen_chk_add i64OverflowAdd
    have hover : (a.toInt + b.toInt > i64MaxInt || a.toInt + b.toInt < i64MinInt) = false := by
      simp; omega
    simp [hover, bind_ok, pure_ok]
  · intro hov ⟨hnn, _, blk, hblk, hsz⟩
    unfold degen_chk_add i64OverflowAdd
    have hover : (a.toInt + b.toInt > i64MaxInt || a.toInt + b.toInt < i64MinInt) = true := by
      simp; omega
    have hlt : ov.offset.toInt.toNat < blk.size := by omega
    have hwb := writeByte_of_lookup (h := h) (p := ov) (v := (1 : UInt8)) hblk hnn hlt
    let h' : SepHeap := fun k => if k = ov.alloc then some (blk.set ov.offset.toInt.toNat (1 : UInt8) hlt) else h k
    have hwb' : writeByte h ov (1 : UInt8) = .ok h' := hwb
    have hbool : writeBoolByte h ov true = .ok h' := hwb'
    refine ⟨h', ?_, ?_, ?_⟩
    · simp only [hover, ↓reduceIte, bind_ok, pure_ok]
      rw [hbool, bind_ok]
    · unfold readBoolByte
      rw [readByte_writeByte_self hwb', bind_ok, pure_ok]; rfl
    · intro k hk; simp [h', hk]

/-- Exact specification of captured `degen_chk_mul`:
- When `a * b ∈ [i64MinInt, i64MaxInt]`, returns exact product with heap completely unchanged.
- When `a * b` overflows and `ov` is a live writable bool cell, returns wrapping product,
  sets `ov^ = true`, and frames all other heap allocations. -/
theorem degen_chk_mul_exact (h : SepHeap) (a b : I64) (ov : Ptr) :
    let p := a.toInt * b.toInt
    (i64MinInt ≤ p ∧ p ≤ i64MaxInt →
      degen_chk_mul h a b ov = .ok (Int64.ofInt p, h)) ∧
    ((p > i64MaxInt ∨ p < i64MinInt) → validBoolPtr h ov →
      ∃ h', degen_chk_mul h a b ov = .ok (Int64.ofInt p, h') ∧
        readBoolByte h' ov = .ok true ∧
        ∀ k, k ≠ ov.alloc → h' k = h k) := by
  dsimp only
  constructor
  · intro ⟨hlo, hhi⟩
    unfold degen_chk_mul i64OverflowMul
    have hover : (a.toInt * b.toInt > i64MaxInt || a.toInt * b.toInt < i64MinInt) = false := by
      simp; omega
    simp [hover, bind_ok, pure_ok]
  · intro hov ⟨hnn, _, blk, hblk, hsz⟩
    unfold degen_chk_mul i64OverflowMul
    have hover : (a.toInt * b.toInt > i64MaxInt || a.toInt * b.toInt < i64MinInt) = true := by
      simp; omega
    have hlt : ov.offset.toInt.toNat < blk.size := by omega
    have hwb := writeByte_of_lookup (h := h) (p := ov) (v := (1 : UInt8)) hblk hnn hlt
    let h' : SepHeap := fun k => if k = ov.alloc then some (blk.set ov.offset.toInt.toNat (1 : UInt8) hlt) else h k
    have hwb' : writeByte h ov (1 : UInt8) = .ok h' := hwb
    have hbool : writeBoolByte h ov true = .ok h' := hwb'
    refine ⟨h', ?_, ?_, ?_⟩
    · simp only [hover, ↓reduceIte, bind_ok, pure_ok]
      rw [hbool, bind_ok]
    · unfold readBoolByte
      rw [readByte_writeByte_self hwb', bind_ok, pure_ok]; rfl
    · intro k hk; simp [h', hk]

/-- Overflow flag stickiness: if `ov^` is already `true` in `h`, neither `degen_chk_add`
nor `degen_chk_mul` can ever clear it back to `false`. -/
theorem degen_chk_add_mul_sticky (h : SepHeap) (a b : I64) (ov : Ptr)
    (hv : validBoolPtr h ov) (htrue : readBoolByte h ov = .ok true) :
    (∃ r h', degen_chk_add h a b ov = .ok (r, h') ∧ readBoolByte h' ov = .ok true) ∧
    (∃ r h', degen_chk_mul h a b ov = .ok (r, h') ∧ readBoolByte h' ov = .ok true) := by
  constructor
  · by_cases hrange : i64MinInt ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt ≤ i64MaxInt
    · exact ⟨Int64.ofInt (a.toInt + b.toInt), h, (degen_chk_add_exact h a b ov).1 hrange, htrue⟩
    · have hov : a.toInt + b.toInt > i64MaxInt ∨ a.toInt + b.toInt < i64MinInt := by omega
      rcases (degen_chk_add_exact h a b ov).2 hov hv with ⟨h', hrun, hrb, _⟩
      exact ⟨Int64.ofInt (a.toInt + b.toInt), h', hrun, hrb⟩
  · by_cases hrange : i64MinInt ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ i64MaxInt
    · exact ⟨Int64.ofInt (a.toInt * b.toInt), h, (degen_chk_mul_exact h a b ov).1 hrange, htrue⟩
    · have hov : a.toInt * b.toInt > i64MaxInt ∨ a.toInt * b.toInt < i64MinInt := by omega
      rcases (degen_chk_mul_exact h a b ov).2 hov hv with ⟨h', hrun, hrb, _⟩
      exact ⟨Int64.ofInt (a.toInt * b.toInt), h', hrun, hrb⟩

/-- Dangling-pointer trap: when `a + b` overflows and `ov` is dangling (`h ov.alloc = none`),
`degen_chk_add` fails cleanly with `.ub` rather than silently succeeding. -/
theorem degen_chk_add_dangling_ub (h : SepHeap) (ov : Ptr) (hdang : h ov.alloc = none) :
    ∃ msg, degen_chk_add h (Int64.ofInt i64MaxInt) (1 : I64) ov = .ub msg := by
  unfold degen_chk_add i64OverflowAdd writeBoolByte writeByte
  have hmax : (Int64.ofInt i64MaxInt).toInt = i64MaxInt :=
    int64_toInt_ofInt_of_range (by unfold i64MaxInt; omega) (by unfold i64MaxInt; omega)
  have h1 : (1 : I64).toInt = 1 := rfl
  have hover : ((Int64.ofInt i64MaxInt).toInt + (1 : I64).toInt > i64MaxInt ||
      (Int64.ofInt i64MaxInt).toInt + (1 : I64).toInt < i64MinInt) = true := by
    rw [hmax, h1]; decide
  refine ⟨"dangling pointer dereference", ?_⟩
  simp only [hover, ↓reduceIte, hdang, bind_ok]
  rfl

-- ============================================================
-- Section 2: `degen_cols_match` — BUG W1 & Universal Soundness
-- ============================================================

/-- **Machine-proven BUG W1 (`wcoj_degen.odin:359`)**:
`degen_cols_match` checks `if raw_data(a) == raw_data(b) { return true }` BEFORE
`if len(a) != len(b) { return false }`! Consequently, ANY two slices sharing the same
base pointer with DIFFERENT lengths (e.g. `s[:1]` vs `s[:2]`, or `s[:0]` vs `s[:5]`)
are falsely reported as matching (`true`), even on an empty/dangling heap! -/
theorem degen_cols_match_alias_diff_len_bug (h : SepHeap) (p : Ptr) (n1 n2 : I64)
    (_hne : n1 ≠ n2) :
    degen_cols_match h (some p, n1) (some p, n2) = .ok true := by
  unfold degen_cols_match
  simp [pure_ok]

/-- Whenever base pointers differ and lengths differ, `degen_cols_match` immediately
returns `.ok false` without touching the heap. -/
theorem degen_cols_match_diff_ptr_diff_len (h : SepHeap) (a b : Option Ptr × I64)
    (hp : a.1 ≠ b.1) (hl : a.2 ≠ b.2) :
    degen_cols_match h a b = .ok false := by
  unfold degen_cols_match
  have h1 : (a.1 == b.1) = false := beq_false_of_ne hp
  have h2 : (a.2 != b.2) = true := bne_iff_ne.mpr hl
  simp [h1, h2, pure_ok]

/-- Exact `nil` slice semantics of `degen_cols_match`:
`nil` matches `nil`, `nil` matches any zero-length slice `(some p, 0)`, and `nil` never
matches any non-empty live slice `(some p, n)` (`n ≠ 0`). -/
theorem degen_cols_match_nil_semantics (h : SepHeap) (p : Ptr) (n : I64) :
    degen_cols_match h (none, (0 : I64)) (none, (0 : I64)) = .ok true ∧
    degen_cols_match h (none, (0 : I64)) (some p, (0 : I64)) = .ok true ∧
    (n ≠ (0 : I64) → degen_cols_match h (none, (0 : I64)) (some p, n) = .ok false) := by
  refine ⟨by unfold degen_cols_match; simp [pure_ok],
          by unfold degen_cols_match; simp [pure_ok],
          fun hn => degen_cols_match_diff_ptr_diff_len h (none, (0 : I64)) (some p, n) (by simp) (Ne.symm hn)⟩

private theorem sliceEqualI64Aux_valid {h : SepHeap} {pa pb : Ptr} {n : I64}
    (ha : validI64Slice h pa n) (hb : validI64Slice h pb n) :
    ∀ (fuel i : Nat), i + fuel = n.toInt.toNat →
      (∃ res, sliceEqualI64Aux h pa pb n i fuel = .ok res ∧
        (res = true ↔ ∀ j, i ≤ j → j < n.toInt.toNat →
          readSliceI64LE h pa n (Int64.ofInt (j : Int)) =
          readSliceI64LE h pb n (Int64.ofInt (j : Int)))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi
    refine ⟨true, rfl, ?_⟩
    constructor
    · intro _ j hj1 hj2; omega
    · intro _; rfl
  | succ f ih =>
    intro i hi
    have hi_lt : (i : Int) < n.toInt := by have := ha.1; omega
    have hi_i64 : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
      int64_ofInt_nat_toInt (by have := ha.2.2.1; have := ha.2.1; unfold i64MaxInt at *; omega)
    rcases readSliceI64LE_valid ha (idx := Int64.ofInt (i : Int)) (by omega) (by omega) with ⟨va, hva⟩
    rcases readSliceI64LE_valid hb (idx := Int64.ofInt (i : Int)) (by omega) (by omega) with ⟨vb, hvb⟩
    unfold sliceEqualI64Aux
    rw [hva, bind_ok, hvb, bind_ok]
    by_cases heq : va = vb
    · subst heq
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rcases ih (i + 1) (by omega) with ⟨res, hres, hiff⟩
      refine ⟨res, hres, ?_⟩
      constructor
      · intro hrt j hj1 hj2
        by_cases hji : j = i
        · subst hji; rw [hva, hvb]
        · exact (hiff.mp hrt) j (by omega) hj2
      · intro hall
        exact hiff.mpr (fun j hj1 hj2 => hall j (by omega) hj2)
    · have hne : (va != vb) = true := bne_iff_ne.mpr heq
      simp only [hne, ↓reduceIte]
      refine ⟨false, rfl, ?_⟩
      constructor
      · intro hf; cases hf
      · intro hall
        have hEq := hall i (Nat.le_refl i) (by omega)
        rw [hva, hvb] at hEq
        exact absurd (Result.ok.inj hEq) heq

/-- Universal correctness & UB-freedom of `degen_cols_match` on equal-length valid `[]i64` slices
(which is the invariant maintained at its call sites inside `degen_extract_self_join`):
returns `.ok res` (never `.ub`), and `res = true` iff the two slices are elementwise identical. -/
theorem degen_cols_match_valid_iff {h : SepHeap} {pa pb : Ptr} {n : I64}
    (ha : validI64Slice h pa n) (hb : validI64Slice h pb n) :
    ∃ res, degen_cols_match h (some pa, n) (some pb, n) = .ok res ∧
      (res = true ↔ ∀ i : Nat, i < n.toInt.toNat →
        readSliceI64LE h pa n (Int64.ofInt (i : Int)) =
        readSliceI64LE h pb n (Int64.ofInt (i : Int))) := by
  unfold degen_cols_match
  by_cases hp : pa = pb
  · subst hp
    refine ⟨true, by simp [pure_ok], by simp⟩
  · have hp_beq : ((some pa : Option Ptr) == some pb) = false := beq_false_of_ne (by simp [hp])
    simp only [hp_beq, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
    by_cases hn0 : n = (0 : I64)
    · subst hn0
      refine ⟨true, by simp [pure_ok], ?_⟩
      constructor
      · intro _ i hi; simp at hi
      · intro _; rfl
    · have hn0_beq : (n == (0 : I64)) = false := beq_false_of_ne hn0
      have hn_pos : 0 < n.toInt := by
        have := ha.1
        have : n.toInt ≠ 0 := fun h0 => hn0 (by rw [← i64_ofInt_toInt n, h0]; rfl)
        omega
      have h0_i64 : (0 : I64).toInt = 0 := rfl
      have hlast_nat : Int64.ofInt (((n.toInt.toNat - 1 : Nat) : Int)) = n - (1 : I64) := by
        have h1 : ((n.toInt.toNat - 1 : Nat) : Int) = n.toInt - 1 := by omega
        rw [h1, i64_sub_one_eq]
      have hlast_eq : (n - (1 : I64)).toInt = n.toInt - 1 := by
        rw [← hlast_nat]
        have h1 : ((n.toInt.toNat - 1 : Nat) : Int) = n.toInt - 1 := by omega
        rw [h1]
        exact int64_toInt_ofInt_of_range (by omega)
          (by have := ha.2.2.1; have := ha.2.1; unfold i64MaxInt at *; omega)
      rcases readSliceI64LE_valid ha (idx := (0 : I64)) (by omega) (by omega) with ⟨va0, hva0⟩
      rcases readSliceI64LE_valid hb (idx := (0 : I64)) (by omega) (by omega) with ⟨vb0, hvb0⟩
      rcases readSliceI64LE_valid ha (idx := n - (1 : I64)) (by omega) (by omega) with ⟨vaL, hvaL⟩
      rcases readSliceI64LE_valid hb (idx := n - (1 : I64)) (by omega) (by omega) with ⟨vbL, hvbL⟩
      have hva0_opt : readSliceI64LEOpt h (some pa) n (0 : I64) = .ok va0 := by
        unfold readSliceI64LEOpt
        have c1 : ¬ (n.toInt < 0) := by omega
        have c2 : ((0 : I64).toInt < 0 || (0 : I64).toInt ≥ n.toInt) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [c1, ↓reduceIte, c2, Bool.false_eq_true, hva0]
      have hvb0_opt : readSliceI64LEOpt h (some pb) n (0 : I64) = .ok vb0 := by
        unfold readSliceI64LEOpt
        have c1 : ¬ (n.toInt < 0) := by omega
        have c2 : ((0 : I64).toInt < 0 || (0 : I64).toInt ≥ n.toInt) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [c1, ↓reduceIte, c2, Bool.false_eq_true, hvb0]
      have hvaL_opt : readSliceI64LEOpt h (some pa) n (n - (1 : I64)) = .ok vaL := by
        unfold readSliceI64LEOpt
        have c1 : ¬ (n.toInt < 0) := by omega
        have c2 : ((n - (1 : I64)).toInt < 0 || (n - (1 : I64)).toInt ≥ n.toInt) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [c1, ↓reduceIte, c2, Bool.false_eq_true, hvaL]
      have hvbL_opt : readSliceI64LEOpt h (some pb) n (n - (1 : I64)) = .ok vbL := by
        unfold readSliceI64LEOpt
        have c1 : ¬ (n.toInt < 0) := by omega
        have c2 : ((n - (1 : I64)).toInt < 0 || (n - (1 : I64)).toInt ≥ n.toInt) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [c1, ↓reduceIte, c2, Bool.false_eq_true, hvbL]
      simp only [hn0_beq, Bool.false_eq_true, ↓reduceIte, hva0_opt, hvb0_opt, bind_ok]
      by_cases h0eq : va0 = vb0
      · subst h0eq
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hvaL_opt, hvbL_opt, bind_ok, pure_ok]
        by_cases hLeq : vaL = vbL
        · subst hLeq
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          unfold sliceEqualI64Opt
          have cneg : (n.toInt < 0 || n.toInt < 0) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
          have cnz : (n.toInt.toNat == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
          have cmul : ¬ (n.toInt * 8 > i64MaxInt) := by
            have := ha.2.1; have := ha.2.2.1; omega
          rw [cneg, bne_self_eq_false]
          simp only [Bool.false_eq_true, ↓reduceIte, cnz, cmul, hva0, hvb0, hlast_nat, hvaL, hvbL, bind_ok]
          rcases sliceEqualI64Aux_valid ha hb n.toInt.toNat 0 (by omega) with ⟨res, hres, hiff⟩
          exact ⟨res, hres, ⟨fun hrt i hi => (hiff.mp hrt) i (Nat.zero_le i) hi,
            fun hall => hiff.mpr (fun j _ hj => hall j hj)⟩⟩
        · have hLne : (vaL != vbL) = true := bne_iff_ne.mpr hLeq
          simp only [hLne, ↓reduceIte]
          refine ⟨false, rfl, ?_⟩
          constructor
          · intro hf; cases hf
          · intro hall
            have hEq := hall (n.toInt.toNat - 1) (by omega)
            rw [hlast_nat, hvaL, hvbL] at hEq
            exact absurd (Result.ok.inj hEq) hLeq
      · have h0ne : (va0 != vb0) = true := bne_iff_ne.mpr h0eq
        simp only [h0ne, ↓reduceIte]
        refine ⟨false, rfl, ?_⟩
        constructor
        · intro hf; cases hf
        · intro hall
          have hEq := hall 0 (by omega)
          change readSliceI64LE h pa n (0 : I64) = readSliceI64LE h pb n (0 : I64) at hEq
          rw [hva0, hvb0] at hEq
          exact absurd (Result.ok.inj hEq) h0eq

-- ============================================================
-- Section 3: `degen_extract_self_join` — BUGS W2, W3, W4a, W4b
-- ============================================================

/-- Out-of-range `n_vars` (`≤ 0` or `> 8`) cleanly returns `ok = false` without modifying `h`. -/
theorem degen_extract_self_join_invalid_nvars (h : SepHeap) (n_vars : I64)
    (atoms : OdinSlice Free_Join_Atom) (edge_dir tot_deg out_deg : Ptr)
    (hbad : n_vars.toInt ≤ 0 ∨ n_vars.toInt > 8) :
    degen_extract_self_join h n_vars atoms edge_dir tot_deg out_deg =
      .ok ((((none : Option Ptr), (0 : I64)), ((none : Option Ptr), (0 : I64)), false), h) := by
  unfold degen_extract_self_join
  rcases hbad with hle | hgt
  · have h1 : n_vars ≤ (0 : I64) := (i64_le_iff _ _).mpr hle
    simp [h1, pure_ok]
  · have h2 : n_vars > (8 : I64) := (i64_lt_iff _ _).mpr hgt
    simp [h2, pure_ok]

/-- **Machine-proven BUG W2 (`wcoj_degen.odin:376`)**:
`degen_extract_self_join` reads `atoms[0].n_rows` without checking `len(atoms) > 0`!
On ANY empty `atoms = #[]` with valid `1 ≤ n_vars ≤ 8`, it traps `.ub` (OOB panic). -/
theorem degen_extract_self_join_empty_atoms_oob_bug (h : SepHeap) (n_vars : I64)
    (edge_dir tot_deg out_deg : Ptr)
    (hlo : 1 ≤ n_vars.toInt) (hhi : n_vars.toInt ≤ 8) :
    degen_extract_self_join h n_vars #[] edge_dir tot_deg out_deg =
      .ub "slice index out of bounds" := by
  unfold degen_extract_self_join
  have hc1 : ¬ (n_vars ≤ (0 : I64)) := by rw [i64_le_iff]; change ¬ (n_vars.toInt ≤ 0); omega
  have hc2 : ¬ (n_vars > (8 : I64)) := by rw [GT.gt, i64_lt_iff]; change ¬ (8 < n_vars.toInt); omega
  have hc : ((n_vars <= (0 : I64)) || (n_vars > (8 : I64))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨hc1, hc2⟩
  rw [hc]
  have hc0 : ¬ ((0 : I64).toInt < 0) := by decide
  have hlt : ¬ ((0 : I64).toInt.toNat < (#[] : OdinSlice Free_Join_Atom).size) := by decide
  simp only [Bool.false_eq_true, ↓reduceIte, sliceGet, hc0, hlt, ↓reduceDIte]
  rfl

/-- **Machine-proven BUG W3 (`wcoj_degen.odin:378`)**:
`degen_extract_self_join` slices `atoms[0].cols[0][:n_rows]` without checking
`len(atoms[0].cols[0]) >= n_rows`! When `n_rows = 2` but `len(cols[0]) = 1`, it traps `.ub`
(OOB sub-slice panic). -/
theorem degen_extract_self_join_short_col_oob_bug (h : SepHeap) (edge_dir tot_deg out_deg p0 p1 : Ptr) :
    let badAtom : Free_Join_Atom := {
      vars := #[(0 : I64), (1 : I64)],
      cols := #[(some p0, (1 : I64)), (some p1, (2 : I64))],
      n_rows := (2 : I64)
    }
    degen_extract_self_join h (2 : I64) #[badAtom] edge_dir tot_deg out_deg =
      .ub "slice high index out of bounds" := by
  rfl

private theorem read_writeU64Block_zero (v : I64) (h : SepHeap) (id : AllocId)
    (hlook : h id = some (writeU64Block (Array.replicate 64 (0 : U8)) 0 v.toUInt64)) :
    readArrI64LE h ⟨id, (0 : I64)⟩ 8 (0 : I64) = .ok v ∧
    readArrI64LE h ⟨id, (0 : I64)⟩ 8 (1 : I64) = .ok (0 : I64) := by
  let zblk := Array.replicate 64 (0 : U8)
  let blk := writeU64Block zblk 0 v.toUInt64
  have hsz : blk.size = 64 := by rw [writeU64Block_size]; rfl
  constructor
  · have hb_j : ∀ j (hj : j < 8), blk[0 + j]'(by omega) = unpackU64LEByte v.toUInt64 j := by
      intro j hj
      exact writeU64Block_getElem_in_range hj (by simp [zblk]; omega)
    have hru := readU64LE_of_lookup (h := h) (p := ⟨id, (0 : I64)⟩) (blk := blk) hlook
      (by show (0 : Int) ≤ (0 : I64).toInt; decide)
      (by show (0 : I64).toInt.toNat + 8 ≤ blk.size; rw [hsz]; decide)
    have hptr : ptrAdd ⟨id, (0 : I64)⟩ (Int64.ofInt ((0 : I64).toInt * 8)) = .ok ⟨id, (0 : I64)⟩ := by
      have h1 := ptrAdd_of_in_range (p := ⟨id, (0 : I64)⟩) (delta := Int64.ofInt ((0 : I64).toInt * 8))
        (by unfold i64MinInt; show -(2 ^ 63 : Int) ≤ (0 : I64).toInt + (Int64.ofInt ((0 : I64).toInt * 8)).toInt; decide)
        (by unfold i64MaxInt; show (0 : I64).toInt + (Int64.ofInt ((0 : I64).toInt * 8)).toInt ≤ 2 ^ 63 - 1; decide)
      simpa using h1
    have hc1 : ((0 : I64).toInt < 0 || (0 : I64).toInt ≥ ((8 : Nat) : Int)) = false := by decide
    have hc2 : ¬ ((0 : I64).toInt * 8 > i64MaxInt) := by decide
    unfold readArrI64LE readI64LE
    rw [hc1]
    simp only [Bool.false_eq_true, ↓reduceIte, hc2, hptr, bind_ok]
    rw [hru, bind_ok, pure_ok]
    change Result.ok (packU64LE (blk[0 + 0]'(by omega)) (blk[0 + 1]'(by omega)) (blk[0 + 2]'(by omega))
      (blk[0 + 3]'(by omega)) (blk[0 + 4]'(by omega)) (blk[0 + 5]'(by omega)) (blk[0 + 6]'(by omega))
      (blk[0 + 7]'(by omega))).toInt64 = .ok v
    rw [hb_j 0 (by omega), hb_j 1 (by omega), hb_j 2 (by omega), hb_j 3 (by omega),
        hb_j 4 (by omega), hb_j 5 (by omega), hb_j 6 (by omega), hb_j 7 (by omega),
        packU64LE_unpackU64LEByte, i64_toUInt64_toInt64]
  · have hb_j : ∀ j (hj : j < 8), blk[8 + j]'(by omega) = (0 : U8) := by
      intro j hj
      have h1 : blk[8 + j]'(by omega) = zblk[8 + j]'(by simp [zblk]; omega) :=
        writeU64Block_getElem_outside (by simp [zblk]; omega) (by omega)
      rw [h1]; simp [zblk]
    have hru := readU64LE_of_lookup (h := h) (p := ⟨id, (8 : I64)⟩) (blk := blk) hlook
      (by show (0 : Int) ≤ (8 : I64).toInt; decide)
      (by show (8 : I64).toInt.toNat + 8 ≤ blk.size; rw [hsz]; decide)
    have hptr : ptrAdd ⟨id, (0 : I64)⟩ (Int64.ofInt ((1 : I64).toInt * 8)) = .ok ⟨id, (8 : I64)⟩ := by
      have h1 := ptrAdd_of_in_range (p := ⟨id, (0 : I64)⟩) (delta := Int64.ofInt ((1 : I64).toInt * 8))
        (by unfold i64MinInt; show -(2 ^ 63 : Int) ≤ (0 : I64).toInt + (Int64.ofInt ((1 : I64).toInt * 8)).toInt; decide)
        (by unfold i64MaxInt; show (0 : I64).toInt + (Int64.ofInt ((1 : I64).toInt * 8)).toInt ≤ 2 ^ 63 - 1; decide)
      simpa using h1
    have hc1 : ((1 : I64).toInt < 0 || (1 : I64).toInt ≥ ((8 : Nat) : Int)) = false := by decide
    have hc2 : ¬ ((1 : I64).toInt * 8 > i64MaxInt) := by decide
    unfold readArrI64LE readI64LE
    rw [hc1]
    simp only [Bool.false_eq_true, ↓reduceIte, hc2, hptr, bind_ok]
    rw [hru, bind_ok, pure_ok]
    change Result.ok (packU64LE (blk[8 + 0]'(by omega)) (blk[8 + 1]'(by omega)) (blk[8 + 2]'(by omega))
      (blk[8 + 3]'(by omega)) (blk[8 + 4]'(by omega)) (blk[8 + 5]'(by omega)) (blk[8 + 6]'(by omega))
      (blk[8 + 7]'(by omega))).toInt64 = .ok (0 : I64)
    rw [hb_j 0 (by omega), hb_j 1 (by omega), hb_j 2 (by omega), hb_j 3 (by omega),
        hb_j 4 (by omega), hb_j 5 (by omega), hb_j 6 (by omega), hb_j 7 (by omega)]
    rfl

private theorem fixedGetI64_vec8 {α : Type} (v : Vector α 8) {k : Nat} (hk : k < 8) :
    fixedGetI64 v (Int64.ofInt (k : Int)) = .ok (v[k]'hk) := by
  unfold fixedGetI64
  have hk8 : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
    int64_ofInt_nat_toInt (by unfold i64MaxInt; omega)
  have h1 : ¬ ((Int64.ofInt (k : Int)).toInt < 0) := by omega
  have h2 : (Int64.ofInt (k : Int)).toInt.toNat < 8 := by omega
  have h3 : (Int64.ofInt (k : Int)).toInt.toNat = k := by omega
  simp only [h1, h2, ↓reduceDIte]
  have hsub : (⟨(Int64.ofInt (k : Int)).toInt.toNat, h2⟩ : {n : Nat // n < 8}) = ⟨k, hk⟩ :=
    Subtype.ext h3
  exact congrArg Result.ok (congrArg (fun idx : {n : Nat // n < 8} => v[idx.1]'idx.2) hsub)

private theorem fixedSetI64_vec8 {α : Type} (v : Vector α 8) {k : Nat} (hk : k < 8) (x : α) :
    fixedSetI64 v (Int64.ofInt (k : Int)) x = .ok (v.set k x hk) := by
  unfold fixedSetI64
  have hk8 : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
    int64_ofInt_nat_toInt (by unfold i64MaxInt; omega)
  have h1 : ¬ ((Int64.ofInt (k : Int)).toInt < 0) := by omega
  have h2 : (Int64.ofInt (k : Int)).toInt.toNat < 8 := by omega
  have h3 : (Int64.ofInt (k : Int)).toInt.toNat = k := by omega
  simp only [h1, h2, ↓reduceDIte]
  have hsub : (⟨(Int64.ofInt (k : Int)).toInt.toNat, h2⟩ : {n : Nat // n < 8}) = ⟨k, hk⟩ :=
    Subtype.ext h3
  exact congrArg Result.ok (congrArg (fun idx : {n : Nat // n < 8} => v.set idx.1 x idx.2) hsub)

private theorem zero_le_i64_64 : (0 : I64).toInt + 64 ≤ i64MaxInt := by
  change (0 : Int) + 64 ≤ i64MaxInt; unfold i64MaxInt; omega

private theorem degen_extract_witness01_eval
    {h0 h1 h2 h3 h4 h5 : SepHeap} {ed td od : Ptr} {r0 r1 r2 : I64}
    (hrow0 : indexHeapArr2DI8 ed 8 8 (0 : I64) = .ok ⟨ed.alloc, (0 : I64)⟩)
    (hrow1 : indexHeapArr2DI8 ed 8 8 (1 : I64) = .ok ⟨ed.alloc, (8 : I64)⟩)
    (heval1 : writeArrI8 h0 ⟨ed.alloc, (0 : I64)⟩ 8 (1 : I64) (1 : I8) = .ok h1)
    (heval2 : writeArrI8 h1 ⟨ed.alloc, (8 : I64)⟩ 8 (0 : I64) (-(1 : I8)) = .ok h2)
    (hr0 : readArrI64LE h2 td 8 (0 : I64) = .ok r0)
    (hw3 : writeArrI64LE h2 td 8 (0 : I64) (r0 + (1 : I64)) = .ok h3)
    (hr1 : readArrI64LE h3 td 8 (1 : I64) = .ok r1)
    (hw4 : writeArrI64LE h3 td 8 (1 : I64) (r1 + (1 : I64)) = .ok h4)
    (hr2 : readArrI64LE h4 od 8 (0 : I64) = .ok r2)
    (hw5 : writeArrI64LE h4 od 8 (0 : I64) (r2 + (1 : I64)) = .ok h5) :
    degen_extract_self_join h0 (2 : I64) #[witnessAtom01] ed td od =
      .ok (((some ⟨10, (0 : I64)⟩, (1 : I64)), (some ⟨11, (0 : I64)⟩, (1 : I64)), true), h5) := by
  have hg_a0 : sliceGet #[witnessAtom01] (0 : I64) = .ok witnessAtom01 := by
    unfold sliceGet
    have c1 : ¬ ((0 : I64).toInt < 0) := by change ¬ ((0 : Int) < 0); omega
    have c2 : (0 : I64).toInt.toNat < #[witnessAtom01].size := by change 0 < 1; omega
    simp only [c1, c2, ↓reduceDIte]; rfl
  have hl_v : sliceLen witnessAtom01.vars = .ok (2 : I64) := by
    unfold sliceLen
    have c : ¬ ((witnessAtom01.vars.size : Int) > i64MaxInt) := by
      change ¬ ((2 : Int) > i64MaxInt); unfold i64MaxInt; omega
    simp only [c, ↓reduceIte]; rfl
  have hl_c : sliceLen witnessAtom01.cols = .ok (2 : I64) := by
    unfold sliceLen
    have c : ¬ ((witnessAtom01.cols.size : Int) > i64MaxInt) := by
      change ¬ ((2 : Int) > i64MaxInt); unfold i64MaxInt; omega
    simp only [c, ↓reduceIte]; rfl
  have hg_c0 : sliceGet witnessAtom01.cols (0 : I64) = .ok (some ⟨10, (0 : I64)⟩, (1 : I64)) := by
    unfold sliceGet
    have c1 : ¬ ((0 : I64).toInt < 0) := by change ¬ ((0 : Int) < 0); omega
    have c2 : (0 : I64).toInt.toNat < witnessAtom01.cols.size := by change 0 < 2; omega
    simp only [c1, c2, ↓reduceDIte]; rfl
  have hg_c1 : sliceGet witnessAtom01.cols (1 : I64) = .ok (some ⟨11, (0 : I64)⟩, (1 : I64)) := by
    unfold sliceGet
    have c1 : ¬ ((1 : I64).toInt < 0) := by change ¬ ((1 : Int) < 0); omega
    have c2 : (1 : I64).toInt.toNat < witnessAtom01.cols.size := by change 1 < 2; omega
    simp only [c1, c2, ↓reduceDIte]; rfl
  have hg_v0 : sliceGet witnessAtom01.vars (0 : I64) = .ok (0 : I64) := by
    unfold sliceGet
    have c1 : ¬ ((0 : I64).toInt < 0) := by change ¬ ((0 : Int) < 0); omega
    have c2 : (0 : I64).toInt.toNat < witnessAtom01.vars.size := by change 0 < 2; omega
    simp only [c1, c2, ↓reduceDIte]; rfl
  have hg_v1 : sliceGet witnessAtom01.vars (1 : I64) = .ok (1 : I64) := by
    unfold sliceGet
    have c1 : ¬ ((1 : I64).toInt < 0) := by change ¬ ((1 : Int) < 0); omega
    have c2 : (1 : I64).toInt.toNat < witnessAtom01.vars.size := by change 1 < 2; omega
    simp only [c1, c2, ↓reduceDIte]; rfl
  have hsubu : subSliceI64Opt (some ⟨10, (0 : I64)⟩, (1 : I64)) (0 : I64) (1 : I64) =
      .ok (some ⟨10, (0 : I64)⟩, (1 : I64)) := by
    unfold subSliceI64Opt ptrAdd
    have h1 : ¬ ((1 : I64).toInt < 0) := by change ¬ ((1 : Int) < 0); omega
    have h2 : ¬ ((0 : I64).toInt < 0) := by change ¬ ((0 : Int) < 0); omega
    have h3 : ¬ ((0 : I64).toInt > (1 : I64).toInt) := by change ¬ ((0 : Int) > 1); omega
    have h4 : ¬ ((1 : I64).toInt > (1 : I64).toInt) := by change ¬ ((1 : Int) > 1); omega
    have h5 : ¬ ((0 : I64).toInt * 8 > i64MaxInt) := by change ¬ ((0 : Int) * 8 > i64MaxInt); unfold i64MaxInt; omega
    have h6 : ((0 : I64).toInt + (Int64.ofInt ((0 : I64).toInt * 8)).toInt < i64MinInt ||
               (0 : I64).toInt + (Int64.ofInt ((0 : I64).toInt * 8)).toInt > i64MaxInt) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      change ¬ ((0 : Int) + 0 < i64MinInt) ∧ ¬ ((0 : Int) + 0 > i64MaxInt)
      unfold i64MinInt i64MaxInt; omega
    simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte]; rfl
  have hsubv : subSliceI64Opt (some ⟨11, (0 : I64)⟩, (1 : I64)) (0 : I64) (1 : I64) =
      .ok (some ⟨11, (0 : I64)⟩, (1 : I64)) := by
    unfold subSliceI64Opt ptrAdd
    have h1 : ¬ ((1 : I64).toInt < 0) := by change ¬ ((1 : Int) < 0); omega
    have h2 : ¬ ((0 : I64).toInt < 0) := by change ¬ ((0 : Int) < 0); omega
    have h3 : ¬ ((0 : I64).toInt > (1 : I64).toInt) := by change ¬ ((0 : Int) > 1); omega
    have h4 : ¬ ((1 : I64).toInt > (1 : I64).toInt) := by change ¬ ((1 : Int) > 1); omega
    have h5 : ¬ ((0 : I64).toInt * 8 > i64MaxInt) := by change ¬ ((0 : Int) * 8 > i64MaxInt); unfold i64MaxInt; omega
    have h6 : ((0 : I64).toInt + (Int64.ofInt ((0 : I64).toInt * 8)).toInt < i64MinInt ||
               (0 : I64).toInt + (Int64.ofInt ((0 : I64).toInt * 8)).toInt > i64MaxInt) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      change ¬ ((0 : Int) + 0 < i64MinInt) ∧ ¬ ((0 : Int) + 0 > i64MaxInt)
      unfold i64MinInt i64MaxInt; omega
    simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte]; rfl
  have hcmu : degen_cols_match h0 (some ⟨10, (0 : I64)⟩, (1 : I64)) (some ⟨10, (0 : I64)⟩, (1 : I64)) = .ok true := by
    unfold degen_cols_match; simp [pure_ok]
  have hcmv : degen_cols_match h0 (some ⟨11, (0 : I64)⟩, (1 : I64)) (some ⟨11, (0 : I64)⟩, (1 : I64)) = .ok true := by
    unfold degen_cols_match; simp [pure_ok]
  have hfg0 : fixedGetI64 (Vector.replicate 8 (Vector.replicate 8 false)) (0 : I64) =
      .ok (Vector.replicate 8 false) := by
    simpa using fixedGetI64_vec8 (Vector.replicate 8 (Vector.replicate 8 false)) (k := 0) (by omega)
  have hfg1 : fixedGetI64 (Vector.replicate 8 false) (1 : I64) = .ok false := by
    simpa using fixedGetI64_vec8 (Vector.replicate 8 false) (k := 1) (by omega)
  have hfs1 : fixedSetI64 (Vector.replicate 8 false) (1 : I64) true =
      .ok ((Vector.replicate 8 false).set 1 true (by omega)) :=
    fixedSetI64_vec8 (Vector.replicate 8 false) (k := 1) (by omega) true
  have hfs0 : fixedSetI64 (Vector.replicate 8 (Vector.replicate 8 false)) (0 : I64)
      ((Vector.replicate 8 false).set 1 true (by omega)) =
      .ok ((Vector.replicate 8 (Vector.replicate 8 false)).set 0
        ((Vector.replicate 8 false).set 1 true (by omega)) (by omega)) :=
    fixedSetI64_vec8 (Vector.replicate 8 (Vector.replicate 8 false)) (k := 0) (by omega) _
  have hsz1 : ¬ ((#[witnessAtom01].size : Int) > i64MaxInt) := by
    change ¬ ((1 : Int) > i64MaxInt); unfold i64MaxInt; omega
  have hlt1 : 0 < #[witnessAtom01].size := by change 0 < 1; omega
  have hnlt1 : ¬ (1 < #[witnessAtom01].size) := by change ¬ (1 < 1); omega
  have hnv_f : ((2 : I64) <= (0 : I64) || (2 : I64) > (8 : I64)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, i64_le_iff, GT.gt, i64_lt_iff]
    change ¬ ((2 : Int) ≤ 0) ∧ ¬ (8 < (2 : Int)); omega
  have hnr_f : ¬ ((1 : I64) ≤ (0 : I64)) := by
    rw [i64_le_iff]; change ¬ ((1 : Int) ≤ 0); omega
  have hxy_f : ((((((0 : I64) < (0 : I64)) || ((0 : I64) >= (2 : I64))) || ((1 : I64) < (0 : I64))) || ((1 : I64) >= (2 : I64))) || ((0 : I64) == (1 : I64))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, i64_lt_iff, GE.ge, i64_le_iff]
    refine ⟨⟨⟨⟨by change ¬ ((0 : Int) < 0); omega, by change ¬ ((2 : Int) ≤ 0); omega⟩,
              by change ¬ ((1 : Int) < 0); omega⟩, by change ¬ ((2 : Int) ≤ 1); omega⟩, rfl⟩
  have h01_lt : (0 : I64) < (1 : I64) := by
    rw [i64_lt_iff]; change (0 : Int) < 1; omega
  unfold degen_extract_self_join sliceLoop
  simp only [hnv_f, Bool.false_eq_true, ↓reduceIte, hg_a0, bind_ok]
  have hnr1 : witnessAtom01.n_rows = (1 : I64) := rfl
  rw [hnr1]
  simp only [hnr_f, ↓reduceIte, hl_v, hl_c,
    show ((2 : I64) != (2 : I64)) = false from rfl, Bool.false_eq_true,
    hg_c0, hg_c1, hsubu, hsubv, hsz1, bind_ok, pure_ok]
  unfold sliceLoopAux
  simp only [hlt1, ↓reduceDIte, show #[witnessAtom01][0]'hlt1 = witnessAtom01 from rfl]
  simp only [hl_v, hl_c, hnr1, show ((2 : I64) != (2 : I64)) = false from rfl,
    show ((1 : I64) != (1 : I64)) = false from rfl, Bool.false_eq_true, Bool.or_self, ↓reduceIte,
    hg_c0, hg_c1, hsubu, hsubv, hg_v0, hg_v1, hcmu, hcmv,
    hxy_f, h01_lt, hfg0, hfg1, hfs1, hfs0, hrow0, hrow1, heval1, heval2, hr0, hr1, hr2, hw3, hw4, hw5,
    bind_ok]
  unfold sliceLoopAux
  simp only [hnlt1, ↓reduceDIte, bind_ok]

/-- **Machine-proven BUG W4a (`wcoj_degen.odin:373,398-399`)**:
`tot_deg` and `out_deg` share identical type `^[8]int` with no aliasing check.
When a caller passes `tot_deg = out_deg` on a valid 1-edge query `E(0, 1)`,
`degen_extract_self_join` returns `ok = true` yet corrupts slot `0` to `2` (instead of `1`)! -/
theorem degen_extract_self_join_alias_corrupts_deg_bug :
    let h0 := witnessHeap1Edge (0 : I64)
    let ed : Ptr := ⟨1, (0 : I64)⟩
    let shared : Ptr := ⟨2, (0 : I64)⟩
    ∃ u v h',
      degen_extract_self_join h0 (2 : I64) #[witnessAtom01] ed shared shared =
        .ok ((u, v, true), h') ∧
      readArrI64LE h' shared 8 (0 : I64) = .ok (2 : I64) := by
  let h0 := witnessHeap1Edge (0 : I64)
  let ed : Ptr := ⟨1, (0 : I64)⟩
  let shared : Ptr := ⟨2, (0 : I64)⟩
  have h0_nn : (0 : Int) ≤ (0 : I64).toInt := by change (0 : Int) ≤ 0; omega
  have hsz64 : (0 : I64).toInt + 64 ≤ ((Array.replicate 64 (0 : U8)).size : Int) := by
    simp only [Array.size_replicate]; change (0 : Int) + 64 ≤ 64; omega
  have hved : validBuf64 h0 ed := ⟨h0_nn, zero_le_i64_64, Array.replicate 64 (0 : U8), rfl, hsz64⟩
  have hvsh : validBuf64 h0 shared := ⟨h0_nn, zero_le_i64_64,
    writeU64Block (Array.replicate 64 (0 : U8)) 0 (0 : I64).toUInt64, rfl,
    by rw [writeU64Block_size]; exact hsz64⟩
  rcases validBuf64_writeEdgeDir (1 : I8) hved (x := 0) (y := 1) (by omega) (by omega) with ⟨h1, hw1, hved1, _, _, hf1⟩
  rcases validBuf64_writeEdgeDir (-(1 : I8)) hved1 (x := 1) (y := 0) (by omega) (by omega) with ⟨h2, hw2, _, _, _, hf2⟩
  have hne21 : (2 : AllocId) ≠ 1 := by decide
  have hvsh2 : validBuf64 h2 shared := by
    rcases hvsh with ⟨a1, a2, blk, hblk, hsz⟩
    exact ⟨a1, a2, blk, by rw [hf2 2 hne21, hf1 2 hne21]; exact hblk, hsz⟩
  have hsh01 := read_writeU64Block_zero (0 : I64) h0 2 rfl
  have hr0 : readArrI64LE h2 shared 8 (0 : I64) = .ok (0 : I64) := by
    rw [readArrI64LE_congr (by rw [hf2 2 hne21, hf1 2 hne21])]; exact hsh01.1
  rcases validBuf64_writeArrI64LE (1 : I64) hvsh2 (v := 0) (by omega) with ⟨h3, hw3, hvsh3, hr3_0, hr3_oth, _⟩
  have hr1 : readArrI64LE h3 shared 8 (1 : I64) = .ok (0 : I64) := by
    change readArrI64LE h3 shared 8 (Int64.ofInt ((1 : Nat) : Int)) = .ok (0 : I64)
    rw [hr3_oth 1 (by omega) (by omega), readArrI64LE_congr (by rw [hf2 2 hne21, hf1 2 hne21])]
    exact hsh01.2
  rcases validBuf64_writeArrI64LE (1 : I64) hvsh3 (v := 1) (by omega) with ⟨h4, hw4, hvsh4, _, hr4_oth, _⟩
  have hr0_h4 : readArrI64LE h4 shared 8 (0 : I64) = .ok (1 : I64) := by
    change readArrI64LE h4 shared 8 (Int64.ofInt ((0 : Nat) : Int)) = .ok (1 : I64)
    rw [hr4_oth 0 (by omega) (by omega)]; exact hr3_0
  rcases validBuf64_writeArrI64LE (2 : I64) hvsh4 (v := 0) (by omega) with ⟨h5, hw5, _, hr5_0, _, _⟩
  have hrow0 : indexHeapArr2DI8 ed 8 8 (0 : I64) = .ok ⟨1, (0 : I64)⟩ := by
    simpa [ed] using indexHeapArr2DI8_eq (p := ed) (x := 0) h0_nn zero_le_i64_64 (by omega)
  have hrow1 : indexHeapArr2DI8 ed 8 8 (1 : I64) = .ok ⟨1, (8 : I64)⟩ := by
    simpa [ed] using indexHeapArr2DI8_eq (p := ed) (x := 1) h0_nn zero_le_i64_64 (by omega)
  have heval1 : writeArrI8 h0 ⟨1, (0 : I64)⟩ 8 (1 : I64) (1 : I8) = .ok h1 := by
    unfold writeEdgeDir at hw1
    change (indexHeapArr2DI8 ed 8 8 (0 : I64) >>= fun r => writeArrI8 h0 r 8 (1 : I64) (1 : I8)) = .ok h1 at hw1
    rw [hrow0, bind_ok] at hw1; exact hw1
  have heval2 : writeArrI8 h1 ⟨1, (8 : I64)⟩ 8 (0 : I64) (-(1 : I8)) = .ok h2 := by
    unfold writeEdgeDir at hw2
    change (indexHeapArr2DI8 ed 8 8 (1 : I64) >>= fun r => writeArrI8 h1 r 8 (0 : I64) (-(1 : I8))) = .ok h2 at hw2
    rw [hrow1, bind_ok] at hw2; exact hw2
  refine ⟨(some ⟨10, (0 : I64)⟩, (1 : I64)), (some ⟨11, (0 : I64)⟩, (1 : I64)), h5,
    degen_extract_witness01_eval hrow0 hrow1 heval1 heval2 hr0 hw3 hr1 hw4 hr0_h4 hw5, hr5_0⟩

/-- **Machine-proven BUG W4b (`wcoj_degen.odin:398-399`)**:
`degen_extract_self_join` accumulates `+= 1` into `tot_deg` and `out_deg` without zeroing
caller-supplied buffers. Pre-populated stale value `99` yields `tot_deg[0] = 100` and
`out_deg[0] = 100` on a single-edge query! -/
theorem degen_extract_self_join_stale_deg_bug :
    let h0 := witnessHeap1Edge (99 : I64)
    let ed : Ptr := ⟨1, (0 : I64)⟩
    let td : Ptr := ⟨2, (0 : I64)⟩
    let od : Ptr := ⟨3, (0 : I64)⟩
    ∃ u v h',
      degen_extract_self_join h0 (2 : I64) #[witnessAtom01] ed td od =
        .ok ((u, v, true), h') ∧
      readArrI64LE h' td 8 (0 : I64) = .ok (100 : I64) ∧
      readArrI64LE h' od 8 (0 : I64) = .ok (100 : I64) := by
  let h0 := witnessHeap1Edge (99 : I64)
  let ed : Ptr := ⟨1, (0 : I64)⟩
  let td : Ptr := ⟨2, (0 : I64)⟩
  let od : Ptr := ⟨3, (0 : I64)⟩
  have h0_nn : (0 : Int) ≤ (0 : I64).toInt := by change (0 : Int) ≤ 0; omega
  have hsz64 : (0 : I64).toInt + 64 ≤ ((Array.replicate 64 (0 : U8)).size : Int) := by
    simp only [Array.size_replicate]; change (0 : Int) + 64 ≤ 64; omega
  have hved : validBuf64 h0 ed := ⟨h0_nn, zero_le_i64_64, Array.replicate 64 (0 : U8), rfl, hsz64⟩
  have hvtd : validBuf64 h0 td := ⟨h0_nn, zero_le_i64_64,
    writeU64Block (Array.replicate 64 (0 : U8)) 0 (99 : I64).toUInt64, rfl,
    by rw [writeU64Block_size]; exact hsz64⟩
  have hvod : validBuf64 h0 od := ⟨h0_nn, zero_le_i64_64,
    writeU64Block (Array.replicate 64 (0 : U8)) 0 (99 : I64).toUInt64, rfl,
    by rw [writeU64Block_size]; exact hsz64⟩
  rcases validBuf64_writeEdgeDir (1 : I8) hved (x := 0) (y := 1) (by omega) (by omega) with ⟨h1, hw1, hved1, _, _, hf1⟩
  rcases validBuf64_writeEdgeDir (-(1 : I8)) hved1 (x := 1) (y := 0) (by omega) (by omega) with ⟨h2, hw2, _, _, _, hf2⟩
  have hne21 : (2 : AllocId) ≠ 1 := by decide
  have hne31 : (3 : AllocId) ≠ 1 := by decide
  have hne32 : (3 : AllocId) ≠ 2 := by decide
  have hne23 : (2 : AllocId) ≠ 3 := by decide
  have hvtd2 : validBuf64 h2 td := by
    rcases hvtd with ⟨a1, a2, blk, hblk, hsz⟩
    exact ⟨a1, a2, blk, by rw [hf2 2 hne21, hf1 2 hne21]; exact hblk, hsz⟩
  have htd01 := read_writeU64Block_zero (99 : I64) h0 2 rfl
  have hod01 := read_writeU64Block_zero (99 : I64) h0 3 rfl
  have hr0 : readArrI64LE h2 td 8 (0 : I64) = .ok (99 : I64) := by
    rw [readArrI64LE_congr (by rw [hf2 2 hne21, hf1 2 hne21])]; exact htd01.1
  rcases validBuf64_writeArrI64LE (100 : I64) hvtd2 (v := 0) (by omega) with ⟨h3, hw3, hvtd3, hr3_0, hr3_oth, hf3⟩
  have hr1 : readArrI64LE h3 td 8 (1 : I64) = .ok (0 : I64) := by
    change readArrI64LE h3 td 8 (Int64.ofInt ((1 : Nat) : Int)) = .ok (0 : I64)
    rw [hr3_oth 1 (by omega) (by omega), readArrI64LE_congr (by rw [hf2 2 hne21, hf1 2 hne21])]
    exact htd01.2
  rcases validBuf64_writeArrI64LE (1 : I64) hvtd3 (v := 1) (by omega) with ⟨h4, hw4, _, _, hr4_oth, hf4⟩
  have hvod4 : validBuf64 h4 od := by
    rcases hvod with ⟨a1, a2, blk, hblk, hsz⟩
    exact ⟨a1, a2, blk, by rw [hf4 3 hne32, hf3 3 hne32, hf2 3 hne31, hf1 3 hne31]; exact hblk, hsz⟩
  have hrod0 : readArrI64LE h4 od 8 (0 : I64) = .ok (99 : I64) := by
    rw [readArrI64LE_congr (by rw [hf4 3 hne32, hf3 3 hne32, hf2 3 hne31, hf1 3 hne31])]
    exact hod01.1
  rcases validBuf64_writeArrI64LE (100 : I64) hvod4 (v := 0) (by omega) with ⟨h5, hw5, _, hr5_od, _, hf5⟩
  have hr5_td : readArrI64LE h5 td 8 (0 : I64) = .ok (100 : I64) := by
    change readArrI64LE h5 td 8 (Int64.ofInt ((0 : Nat) : Int)) = .ok (100 : I64)
    rw [readArrI64LE_congr (hf5 2 hne23), hr4_oth 0 (by omega) (by omega)]; exact hr3_0
  have hrow0 : indexHeapArr2DI8 ed 8 8 (0 : I64) = .ok ⟨1, (0 : I64)⟩ := by
    simpa [ed] using indexHeapArr2DI8_eq (p := ed) (x := 0) h0_nn zero_le_i64_64 (by omega)
  have hrow1 : indexHeapArr2DI8 ed 8 8 (1 : I64) = .ok ⟨1, (8 : I64)⟩ := by
    simpa [ed] using indexHeapArr2DI8_eq (p := ed) (x := 1) h0_nn zero_le_i64_64 (by omega)
  have heval1 : writeArrI8 h0 ⟨1, (0 : I64)⟩ 8 (1 : I64) (1 : I8) = .ok h1 := by
    unfold writeEdgeDir at hw1
    change (indexHeapArr2DI8 ed 8 8 (0 : I64) >>= fun r => writeArrI8 h0 r 8 (1 : I64) (1 : I8)) = .ok h1 at hw1
    rw [hrow0, bind_ok] at hw1; exact hw1
  have heval2 : writeArrI8 h1 ⟨1, (8 : I64)⟩ 8 (0 : I64) (-(1 : I8)) = .ok h2 := by
    unfold writeEdgeDir at hw2
    change (indexHeapArr2DI8 ed 8 8 (1 : I64) >>= fun r => writeArrI8 h1 r 8 (0 : I64) (-(1 : I8))) = .ok h2 at hw2
    rw [hrow1, bind_ok] at hw2; exact hw2
  refine ⟨(some ⟨10, (0 : I64)⟩, (1 : I64)), (some ⟨11, (0 : I64)⟩, (1 : I64)), h5,
    degen_extract_witness01_eval hrow0 hrow1 heval1 heval2 hr0 hw3 hr1 hw4 hrod0 hw5, hr5_td, hr5_od⟩

-- ============================================================
-- Section 4: Universal Soundness of `degen_extract_self_join`
-- ============================================================

/-- Loop invariant maintained across `sliceLoop` iterations `0..k` of `degen_extract_self_join`. -/
private def extractLoopInv (h0 h : SepHeap) (n_vars k : Nat)
    (edge_dir tot_deg out_deg : Ptr)
    (pair_seen : Vector (Vector OdinBool 8) 8) : Prop :=
  validBuf64 h edge_dir ∧ validBuf64 h tot_deg ∧ validBuf64 h out_deg ∧
  (∀ alloc, alloc ≠ edge_dir.alloc → alloc ≠ tot_deg.alloc → alloc ≠ out_deg.alloc → h alloc = h0 alloc) ∧
  (∀ (x y : Nat) (hx : x < 8) (hy : y < 8),
    ∃ d : I8,
      readEdgeDir h edge_dir x y = .ok d ∧
      (d = (0 : I8) ∨ d = (1 : I8) ∨ d = (-1 : I8)) ∧
      readEdgeDir h edge_dir y x = .ok (-d) ∧
      (x = y → d = (0 : I8)) ∧
      ((x ≥ n_vars ∨ y ≥ n_vars) → d = (0 : I8)) ∧
      (x < y → ((pair_seen[x]'hx)[y]'hy = true ↔ d ≠ (0 : I8)))) ∧
  (∀ v, v < 8 →
    let td := sumNat 8 (fun u => edgePresent h edge_dir v u)
    let od := sumNat 8 (fun u => edgeOut h edge_dir v u)
    readArrI64LE h tot_deg 8 (Int64.ofInt (v : Int)) = .ok (Int64.ofInt (td : Int)) ∧
    readArrI64LE h out_deg 8 (Int64.ofInt (v : Int)) = .ok (Int64.ofInt (od : Int))) ∧
  sumNat 8 (fun v => sumNat 8 (fun u => edgeOut h edge_dir v u)) = k ∧
  sumNat 8 (fun v => sumNat 8 (fun u => edgePresent h edge_dir v u)) = 2 * k

private theorem extractLoopInv_implies_post {h0 h : SepHeap} {n_vars k : Nat}
    {edge_dir tot_deg out_deg : Ptr} {ps : Vector (Vector OdinBool 8) 8}
    (hn : 1 ≤ n_vars) (hn8 : n_vars ≤ 8)
    (hinv : extractLoopInv h0 h n_vars k edge_dir tot_deg out_deg ps) :
    extractGraphPost h n_vars k edge_dir tot_deg out_deg := by
  rcases hinv with ⟨_, _, _, _, hed, hdeg, hout, htot⟩
  have hbound : ∀ v, v < 8 →
      let td := sumNat 8 (fun u => edgePresent h edge_dir v u)
      let od := sumNat 8 (fun u => edgeOut h edge_dir v u)
      od ≤ td ∧ (v < n_vars → td < n_vars) ∧ (v ≥ n_vars → td = 0) := by
    intro v hv
    refine ⟨?_, ?_, ?_⟩
    · apply sumNat_le
      intro u hu
      rcases hed v u hv hu with ⟨d, hd, hvals, _, _, _, _⟩
      unfold edgeOut edgePresent
      rw [hd]
      rcases hvals with rfl | rfl | rfl <;> decide
    · intro hvn
      have hsplit : sumNat 8 (fun u => edgePresent h edge_dir v u) =
          sumNat n_vars (fun u => edgePresent h edge_dir v u) := by
        rw [show (8 : Nat) = n_vars + (8 - n_vars) by omega, sumNat_split]
        have htail : sumNat (8 - n_vars) (fun i => edgePresent h edge_dir v (n_vars + i)) = 0 := by
          rw [sumNat_congr (g := fun _ => 0) (fun i hi => by
            rcases hed v (n_vars + i) hv (by omega) with ⟨d, hd, _, _, _, hge, _⟩
            have hd0 := hge (Or.inr (by omega))
            unfold edgePresent; rw [hd, hd0]; rfl), sumNat_zero]
        omega
      rw [hsplit]
      have hself : edgePresent h edge_dir v v = 0 := by
        rcases hed v v hv hv with ⟨d, hd, _, _, hirr, _, _⟩
        unfold edgePresent; rw [hd, hirr rfl]; rfl
      have hle_ind : sumNat n_vars (fun u => edgePresent h edge_dir v u) ≤
          sumNat n_vars (fun u => if u = v then 0 else 1) := by
        apply sumNat_le
        intro u hu
        by_cases huv : u = v
        · subst huv; simp [hself]
        · simp only [huv, ↓reduceIte]
          unfold edgePresent
          cases readEdgeDir h edge_dir v u with
          | ub _ => exact Nat.zero_le 1
          | ok d => by_cases h0 : (d != (0 : I8)) <;> simp [h0]
      have hsum_ind : sumNat n_vars (fun u => if u = v then 0 else 1) + 1 = n_vars := by
        have hupd := sumNat_update (n := n_vars) (k := v) hvn (fun _ => 1) 0
        rw [sumNat_const] at hupd; omega
      omega
    · intro hvge
      rw [sumNat_congr (g := fun _ => 0) (fun u hu => by
        rcases hed v u hv hu with ⟨d, hd, _, _, _, hge, _⟩
        have hd0 := hge (Or.inl hvge)
        unfold edgePresent; rw [hd, hd0]; rfl), sumNat_zero]
  have hk28 : k ≤ 28 := by
    have hsum_le : sumNat 8 (fun v => sumNat 8 (fun u => edgePresent h edge_dir v u)) ≤ 56 := by
      have hrow : ∀ v, v < 8 → sumNat 8 (fun u => edgePresent h edge_dir v u) ≤ 7 := by
        intro v hv
        by_cases hvn : v < n_vars
        · have := (hbound v hv).2.1 hvn; omega
        · have := (hbound v hv).2.2 (by omega); omega
      calc sumNat 8 (fun v => sumNat 8 (fun u => edgePresent h edge_dir v u))
          ≤ sumNat 8 (fun _ => 7) := sumNat_le hrow
        _ = 56 := by rw [sumNat_const]
    omega
  refine ⟨?_, ?_, hout, htot, hk28⟩
  · intro x y hx hy
    rcases hed x y hx hy with ⟨d, hd, hvals, hanti, hirr, hge, _⟩
    exact ⟨d, hd, hvals, hanti, hirr, hge⟩
  · intro v hv
    rcases hdeg v hv with ⟨ht, ho⟩
    rcases hbound v hv with ⟨h1, h2, h3⟩
    exact ⟨ht, ho, h1, h2, h3⟩

private theorem subSliceI64Opt_zero_valid {h : SepHeap} {c : Option Ptr × I64} {n_rows : I64}
    (hc : validOptI64Slice h c) (hpos : 0 < n_rows.toInt) (hlen : n_rows.toInt ≤ c.2.toInt) :
    ∃ p, c.1 = some p ∧
      subSliceI64Opt c (0 : I64) n_rows = .ok (some p, n_rows) ∧
      validI64Slice h p n_rows := by
  cases hp : c.1 with
  | none =>
    unfold validOptI64Slice at hc
    rw [hp] at hc
    omega
  | some p =>
    unfold validOptI64Slice at hc
    rw [hp] at hc
    rcases hc with ⟨hc2, hoff, hmax, blk, hblk, hsz⟩
    have hsub : subSliceI64Opt c (0 : I64) n_rows = .ok (some p, n_rows) := by
      unfold subSliceI64Opt
      have c1 : ¬ (c.2.toInt < 0) := by omega
      have c2 : ¬ ((0 : I64).toInt < 0) := by decide
      have c3 : ¬ ((0 : I64).toInt > n_rows.toInt) := by change ¬ (0 > n_rows.toInt); omega
      have c4 : ¬ (n_rows.toInt > c.2.toInt) := by omega
      have c5 : ¬ ((0 : I64).toInt * 8 > i64MaxInt) := by decide
      have hptr0 : ptrAdd p (Int64.ofInt ((0 : I64).toInt * 8)) = .ok p := by
        have h0 : (Int64.ofInt ((0 : I64).toInt * 8)).toInt = 0 := rfl
        have hpa := ptrAdd_of_in_range (p := p) (delta := Int64.ofInt ((0 : I64).toInt * 8))
          (by rw [h0]; unfold i64MinInt; omega)
          (by rw [h0]; unfold i64MaxInt at hmax ⊢; omega)
        have hoff_eq : Int64.ofInt (p.offset.toInt + (Int64.ofInt ((0 : I64).toInt * 8)).toInt) = p.offset := by
          rw [h0, Int.add_zero, i64_ofInt_toInt]
        rw [hoff_eq] at hpa
        exact hpa
      have hlen_eq : Int64.ofInt (n_rows.toInt - (0 : I64).toInt) = n_rows := by
        have : (0 : I64).toInt = 0 := rfl
        rw [this, Int.sub_zero, i64_ofInt_toInt]
      simp only [c1, c2, c3, c4, c5, ↓reduceIte, hp, hptr0, hlen_eq, bind_ok]
    refine ⟨p, rfl, hsub, by omega, hoff, by omega, blk, hblk, by omega⟩

private theorem extract_edge_update_step
    {h0 h : SepHeap} {n_vars n_rows : I64} {k : Nat}
    {edge_dir tot_deg out_deg pu pv : Ptr} {ok : OdinBool}
    {ps : Vector (Vector OdinBool 8) 8}
    (hnv1 : 1 ≤ n_vars.toInt) (hnv8 : n_vars.toInt ≤ 8)
    (hd12 : edge_dir.alloc ≠ tot_deg.alloc)
    (hd13 : edge_dir.alloc ≠ out_deg.alloc)
    (hd23 : tot_deg.alloc ≠ out_deg.alloc)
    (hinv : extractLoopInv h0 h n_vars.toInt.toNat k edge_dir tot_deg out_deg ps)
    (x y : I64) :
    ∃ step, (do
      if (((((x < (0 : I64)) || (x >= n_vars)) || (y < (0 : I64))) || (y >= n_vars)) || (x == y)) then do
        return LoopStep.ret (((((none : Option Ptr), (0 : I64)), ((none : Option Ptr), (0 : I64)), false), h))
      let lo : I64 := (if (x < y) then x else y)
      let hi : I64 := (if (x < y) then y else x)
      if (← fixedGetI64 ((← fixedGetI64 (ps) (lo))) (hi)) then do
        return LoopStep.ret (((((none : Option Ptr), (0 : I64)), ((none : Option Ptr), (0 : I64)), false), h))
      let __get_23 : (Vector OdinBool 8) := (← fixedGetI64 (ps) (lo))
      let __set_25 : (Vector OdinBool 8) := (← fixedSetI64 (__get_23) (hi) true)
      let __set_26 : (Vector (Vector OdinBool 8) 8) := (← fixedSetI64 (ps) (lo) (__set_25))
      let __hst_28 : SepHeap := (← writeArrI8 h ((← indexHeapArr2DI8 (edge_dir) 8 8 (x))) 8 (y) (1 : I8))
      let __hst_30 : SepHeap := (← writeArrI8 __hst_28 ((← indexHeapArr2DI8 (edge_dir) 8 8 (y))) 8 (x) (-(1 : I8)))
      let __hold_32 : I64 := (← readArrI64LE __hst_30 (tot_deg) 8 (x))
      let __hst_33 : SepHeap := (← writeArrI64LE __hst_30 (tot_deg) 8 (x) ((__hold_32 + (1 : I64))))
      let __hold_35 : I64 := (← readArrI64LE __hst_33 (tot_deg) 8 (y))
      let __hst_36 : SepHeap := (← writeArrI64LE __hst_33 (tot_deg) 8 (y) ((__hold_35 + (1 : I64))))
      let __hold_38 : I64 := (← readArrI64LE __hst_36 (out_deg) 8 (x))
      let __hst_39 : SepHeap := (← writeArrI64LE __hst_36 (out_deg) 8 (x) ((__hold_38 + (1 : I64))))
      return LoopStep.cont (__hst_39, n_rows, ok, __set_26, (some pu, n_rows), (some pv, n_rows))) = .ok step ∧
    match step with
    | .ret ((_, _, ret_ok), h') =>
      ret_ok = false ∧
      (∀ alloc, alloc ≠ edge_dir.alloc → alloc ≠ tot_deg.alloc → alloc ≠ out_deg.alloc → h' alloc = h0 alloc)
    | .brk _ => False
    | .cont (h', nr', _ok', ps', ub', vb') =>
      nr' = n_rows ∧ ub' = (some pu, n_rows) ∧ vb' = (some pv, n_rows) ∧
      extractLoopInv h0 h' n_vars.toInt.toNat (k + 1) edge_dir tot_deg out_deg ps' := by
  rcases hinv with ⟨hved, hvtd, hvod, hframe, hed, hdeg, hout, htot⟩
  by_cases hxy_ok : 0 ≤ x.toInt ∧ x.toInt < n_vars.toInt ∧ 0 ≤ y.toInt ∧ y.toInt < n_vars.toInt ∧ x ≠ y
  · rcases hxy_ok with ⟨hx0, hxn, hy0, hyn, hxy_ne⟩
    have hc1 : ¬ (x < (0 : I64)) := by rw [i64_lt_iff]; change ¬ (x.toInt < 0); omega
    have hc2 : ¬ (x ≥ n_vars) := by rw [GE.ge, i64_le_iff]; omega
    have hc3 : ¬ (y < (0 : I64)) := by rw [i64_lt_iff]; change ¬ (y.toInt < 0); omega
    have hc4 : ¬ (y ≥ n_vars) := by rw [GE.ge, i64_le_iff]; omega
    have hc5 : (x == y) = false := beq_false_of_ne hxy_ne
    simp only [hc1, hc2, hc3, hc4, hc5, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    let xn := x.toInt.toNat
    let yn := y.toInt.toNat
    have hxn8 : xn < 8 := by omega
    have hyn8 : yn < 8 := by omega
    have hxn_nv : xn < n_vars.toInt.toNat := by omega
    have hyn_nv : yn < n_vars.toInt.toNat := by omega
    have hx_eq : Int64.ofInt (xn : Int) = x := by
      have : (xn : Int) = x.toInt := by omega
      rw [this, i64_ofInt_toInt]
    have hy_eq : Int64.ofInt (yn : Int) = y := by
      have : (yn : Int) = y.toInt := by omega
      rw [this, i64_ofInt_toInt]
    have hne_nat : xn ≠ yn := by
      intro heq; apply hxy_ne
      rw [← hx_eq, ← hy_eq, heq]
    let lon := if xn < yn then xn else yn
    let hin := if xn < yn then yn else xn
    have hlon8 : lon < 8 := by dsimp [lon]; split <;> omega
    have hhin8 : hin < 8 := by dsimp [hin]; split <;> omega
    have hlo_lt_hi : lon < hin := by dsimp [lon, hin]; split <;> omega
    have hcmp_xy : x < y ↔ xn < yn := by rw [i64_lt_iff]; omega
    have hlo_eq : (if x < y then x else y) = Int64.ofInt (lon : Int) := by
      by_cases hlt' : xn < yn
      · have hlti : x < y := hcmp_xy.mpr hlt'
        simp [hlti, lon, hlt', hx_eq]
      · have hlti : ¬ (x < y) := fun h => hlt' (hcmp_xy.mp h)
        simp [hlti, lon, hlt', hy_eq]
    have hhi_eq : (if x < y then y else x) = Int64.ofInt (hin : Int) := by
      by_cases hlt' : xn < yn
      · have hlti : x < y := hcmp_xy.mpr hlt'
        simp [hlti, hin, hlt', hy_eq]
      · have hlti : ¬ (x < y) := fun h => hlt' (hcmp_xy.mp h)
        simp [hlti, hin, hlt', hx_eq]
    rw [hlo_eq, hhi_eq, fixedGetI64_vec8 ps hlon8, bind_ok, fixedGetI64_vec8 (ps[lon]'hlon8) hhin8, bind_ok]
    by_cases hseen : (ps[lon]'hlon8)[hin]'hhin8 = true
    · simp only [hseen, ↓reduceIte]
      exact ⟨_, rfl, rfl, hframe⟩
    · have hseen_f : (ps[lon]'hlon8)[hin]'hhin8 = false := by
        cases hval : (ps[lon]'hlon8)[hin]'hhin8
        · rfl
        · exact absurd hval hseen
      simp only [hseen_f, Bool.false_eq_true, ↓reduceIte]
      rw [bind_ok, fixedSetI64_vec8 (ps[lon]'hlon8) hhin8 true, bind_ok,
          fixedSetI64_vec8 ps hlon8 ((ps[lon]'hlon8).set hin true hhin8), bind_ok]
      have hold_xy0 : readEdgeDir h edge_dir xn yn = .ok (0 : I8) := by
        rcases hed lon hin hlon8 hhin8 with ⟨dlh, hdlh, _, hanti_lh, _, _, hiff_lh⟩
        have hdlh0 : dlh = (0 : I8) := by
          by_cases h0 : dlh = (0 : I8)
          · exact h0
          · have := (hiff_lh hlo_lt_hi).mpr h0
            rw [hseen_f] at this; cases this
        by_cases hxy_lt : xn < yn
        · have hlon_x : lon = xn := by dsimp [lon]; simp [hxy_lt]
          have hhin_y : hin = yn := by dsimp [hin]; simp [hxy_lt]
          rw [hlon_x, hhin_y] at hdlh
          rw [hdlh, hdlh0]
        · have hlon_y : lon = yn := by dsimp [lon]; simp [hxy_lt]
          have hhin_x : hin = xn := by dsimp [hin]; simp [hxy_lt]
          rw [hlon_y, hhin_x] at hanti_lh
          rw [hanti_lh, hdlh0]; rfl
      have hold_yx0 : readEdgeDir h edge_dir yn xn = .ok (0 : I8) := by
        rcases hed xn yn hxn8 hyn8 with ⟨d, hd, _, hanti, _, _, _⟩
        rw [hold_xy0] at hd; cases hd
        simpa using hanti
      rcases validBuf64_writeEdgeDir (1 : I8) hved hxn8 hyn8 with ⟨h1, hw1, hved1, hr1_self, hr1_oth, hf1⟩
      rcases validBuf64_writeEdgeDir (-(1 : I8)) hved1 hyn8 hxn8 with ⟨h2, hw2, hved2, hr2_self, hr2_oth, hf2⟩
      have hvtd2 : validBuf64 h2 tot_deg := by
        rcases hvtd with ⟨a1, a2, blk, hblk, hsz⟩
        exact ⟨a1, a2, blk, by rw [hf2 _ (Ne.symm hd12), hf1 _ (Ne.symm hd12)]; exact hblk, hsz⟩
      have hvod2 : validBuf64 h2 out_deg := by
        rcases hvod with ⟨a1, a2, blk, hblk, hsz⟩
        exact ⟨a1, a2, blk, by rw [hf2 _ (Ne.symm hd13), hf1 _ (Ne.symm hd13)]; exact hblk, hsz⟩
      have htd_x_old : readArrI64LE h2 tot_deg 8 x =
          .ok (Int64.ofInt ((sumNat 8 (fun u => edgePresent h edge_dir xn u)) : Int)) := by
        rw [← hx_eq, readArrI64LE_congr (by rw [hf2 _ (Ne.symm hd12), hf1 _ (Ne.symm hd12)])]
        exact (hdeg xn hxn8).1
      have htd_y_old : readArrI64LE h2 tot_deg 8 y =
          .ok (Int64.ofInt ((sumNat 8 (fun u => edgePresent h edge_dir yn u)) : Int)) := by
        rw [← hy_eq, readArrI64LE_congr (by rw [hf2 _ (Ne.symm hd12), hf1 _ (Ne.symm hd12)])]
        exact (hdeg yn hyn8).1
      have hod_x_old : readArrI64LE h2 out_deg 8 x =
          .ok (Int64.ofInt ((sumNat 8 (fun u => edgeOut h edge_dir xn u)) : Int)) := by
        rw [← hx_eq, readArrI64LE_congr (by rw [hf2 _ (Ne.symm hd13), hf1 _ (Ne.symm hd13)])]
        exact (hdeg xn hxn8).2
      rcases validBuf64_writeArrI64LE
        (Int64.ofInt ((sumNat 8 (fun u => edgePresent h edge_dir xn u)) : Int) + (1 : I64))
        hvtd2 hxn8 with ⟨h3, hw3, hvtd3, hr3_self, hr3_oth, hf3⟩
      have htd_y_h3 : readArrI64LE h3 tot_deg 8 y =
          .ok (Int64.ofInt ((sumNat 8 (fun u => edgePresent h edge_dir yn u)) : Int)) := by
        rw [← hy_eq, hr3_oth yn hyn8 (Ne.symm hne_nat), hy_eq]; exact htd_y_old
      rcases validBuf64_writeArrI64LE
        (Int64.ofInt ((sumNat 8 (fun u => edgePresent h edge_dir yn u)) : Int) + (1 : I64))
        hvtd3 hyn8 with ⟨h4, hw4, hvtd4, hr4_self, hr4_oth, hf4⟩
      have hvod4 : validBuf64 h4 out_deg := by
        rcases hvod2 with ⟨a1, a2, blk, hblk, hsz⟩
        exact ⟨a1, a2, blk, by rw [hf4 _ (Ne.symm hd23), hf3 _ (Ne.symm hd23)]; exact hblk, hsz⟩
      have hod_x_h4 : readArrI64LE h4 out_deg 8 x =
          .ok (Int64.ofInt ((sumNat 8 (fun u => edgeOut h edge_dir xn u)) : Int)) := by
        rw [readArrI64LE_congr (by rw [hf4 _ (Ne.symm hd23), hf3 _ (Ne.symm hd23)])]; exact hod_x_old
      rcases validBuf64_writeArrI64LE
        (Int64.ofInt ((sumNat 8 (fun u => edgeOut h edge_dir xn u)) : Int) + (1 : I64))
        hvod4 hxn8 with ⟨h5, hw5, hvod5, hr5_self, hr5_oth, hf5⟩
      have hw1' : (indexHeapArr2DI8 edge_dir 8 8 x >>= fun r => writeArrI8 h r 8 y (1 : I8)) = .ok h1 := by
        rw [← hx_eq, ← hy_eq]; exact hw1
      have hw2' : (indexHeapArr2DI8 edge_dir 8 8 y >>= fun r => writeArrI8 h1 r 8 x (-(1 : I8))) = .ok h2 := by
        rw [← hx_eq, ← hy_eq]; exact hw2
      have hw3' : writeArrI64LE h2 tot_deg 8 x
          (Int64.ofInt ((sumNat 8 (fun u => edgePresent h edge_dir xn u)) : Int) + (1 : I64)) = .ok h3 := by
        rw [← hx_eq]; exact hw3
      have hw4' : writeArrI64LE h3 tot_deg 8 y
          (Int64.ofInt ((sumNat 8 (fun u => edgePresent h edge_dir yn u)) : Int) + (1 : I64)) = .ok h4 := by
        rw [← hy_eq]; exact hw4
      have hw5' : writeArrI64LE h4 out_deg 8 x
          (Int64.ofInt ((sumNat 8 (fun u => edgeOut h edge_dir xn u)) : Int) + (1 : I64)) = .ok h5 := by
        rw [← hx_eq]; exact hw5
      have hstep_run : (do
        let __hst_28 : SepHeap := (← writeArrI8 h ((← indexHeapArr2DI8 (edge_dir) 8 8 (x))) 8 (y) (1 : I8))
        let __hst_30 : SepHeap := (← writeArrI8 __hst_28 ((← indexHeapArr2DI8 (edge_dir) 8 8 (y))) 8 (x) (-(1 : I8)))
        let __hold_32 : I64 := (← readArrI64LE __hst_30 (tot_deg) 8 (x))
        let __hst_33 : SepHeap := (← writeArrI64LE __hst_30 (tot_deg) 8 (x) ((__hold_32 + (1 : I64))))
        let __hold_35 : I64 := (← readArrI64LE __hst_33 (tot_deg) 8 (y))
        let __hst_36 : SepHeap := (← writeArrI64LE __hst_33 (tot_deg) 8 (y) ((__hold_35 + (1 : I64))))
        let __hold_38 : I64 := (← readArrI64LE __hst_36 (out_deg) 8 (x))
        let __hst_39 : SepHeap := (← writeArrI64LE __hst_36 (out_deg) 8 (x) ((__hold_38 + (1 : I64))))
        return (LoopStep.cont (__hst_39, n_rows, ok, ps.set lon ((ps[lon]'hlon8).set hin true hhin8) hlon8, (some pu, n_rows), (some pv, n_rows)) :
          LoopStep _ (((Option Ptr × I64) × (Option Ptr × I64) × OdinBool) × SepHeap))) =
        .ok (LoopStep.cont (h5, n_rows, ok, ps.set lon ((ps[lon]'hlon8).set hin true hhin8) hlon8, (some pu, n_rows), (some pv, n_rows))) := by
        cases hr_x : indexHeapArr2DI8 edge_dir 8 8 x with
        | ub m => rw [hr_x] at hw1'; cases hw1'
        | ok rx =>
          rw [hr_x, bind_ok] at hw1'
          simp only [bind_ok, hw1']
          cases hr_y : indexHeapArr2DI8 edge_dir 8 8 y with
          | ub m => rw [hr_y] at hw2'; cases hw2'
          | ok ry =>
            rw [hr_y, bind_ok] at hw2'
            simp only [bind_ok, hw2', htd_x_old, hw3', htd_y_h3, hw4', hod_x_h4, hw5', pure_ok]
      refine ⟨_, hstep_run, rfl, rfl, rfl, ?_⟩
      have h5_ed_eq : h5 edge_dir.alloc = h2 edge_dir.alloc := by
        rw [hf5 _ hd13, hf4 _ hd12, hf3 _ hd12]
      have h5_td_eq : h5 tot_deg.alloc = h4 tot_deg.alloc := hf5 _ hd23
      have hved5 : validBuf64 h5 edge_dir := by
        rcases hved2 with ⟨a1, a2, blk, hblk, hsz⟩
        exact ⟨a1, a2, blk, by rw [h5_ed_eq]; exact hblk, hsz⟩
      have hvtd5 : validBuf64 h5 tot_deg := by
        rcases hvtd4 with ⟨a1, a2, blk, hblk, hsz⟩
        exact ⟨a1, a2, blk, by rw [h5_td_eq]; exact hblk, hsz⟩
      have hframe5 : ∀ alloc, alloc ≠ edge_dir.alloc → alloc ≠ tot_deg.alloc → alloc ≠ out_deg.alloc → h5 alloc = h0 alloc := by
        intro alloc ha1 ha2 ha3
        rw [hf5 _ ha3, hf4 _ ha2, hf3 _ ha2, hf2 _ ha1, hf1 _ ha1, hframe _ ha1 ha2 ha3]
      have hred5 : ∀ i j, i < 8 → j < 8 →
          readEdgeDir h5 edge_dir i j =
            if i = xn ∧ j = yn then .ok (1 : I8)
            else if i = yn ∧ j = xn then .ok (-(1 : I8))
            else readEdgeDir h edge_dir i j := by
        intro i j hi hj
        rw [readEdgeDir_congr h5_ed_eq]
        by_cases h1c : i = xn ∧ j = yn
        · rcases h1c with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [hr2_oth xn yn hxn8 hyn8 (Or.inl hne_nat), hr1_self]
        · by_cases h2c : i = yn ∧ j = xn
          · rcases h2c with ⟨rfl, rfl⟩
            simp only [h1c, and_self, ↓reduceIte]
            exact hr2_self
          · simp only [h1c, h2c, ↓reduceIte]
            have hne2 : i ≠ yn ∨ j ≠ xn := by omega
            have hne1 : i ≠ xn ∨ j ≠ yn := by omega
            rw [hr2_oth i j hi hj hne2, hr1_oth i j hi hj hne1]
      let ps' := ps.set lon ((ps[lon]'hlon8).set hin true hhin8) hlon8
      have hps'_get : ∀ i j (hi : i < 8) (hj : j < 8),
          (ps'[i]'hi)[j]'hj = if i = lon ∧ j = hin then true else (ps[i]'hi)[j]'hj := by
        intro i j hi hj
        by_cases hil : i = lon
        · subst hil
          simp only [ps', Vector.getElem_set_self]
          by_cases hjh : j = hin
          · subst hjh; simp
          · rw [Vector.getElem_set_ne _ _ (Ne.symm hjh)]; simp [hjh]
        · simp only [ps', hil, false_and, ↓reduceIte]
          rw [Vector.getElem_set_ne _ _ (Ne.symm hil)]
      have hep_upd : ∀ v, v < 8 →
          sumNat 8 (fun u => edgePresent h5 edge_dir v u) =
            sumNat 8 (fun u => edgePresent h edge_dir v u) +
            (if v = xn then 1 else 0) + (if v = yn then 1 else 0) := by
        intro v hv
        by_cases hvx : v = xn
        · subst hvx
          simp only [↓reduceIte, hne_nat, Nat.add_zero]
          have hcongr : sumNat 8 (fun u => edgePresent h5 edge_dir xn u) =
              sumNat 8 (fun u => if u = yn then 1 else edgePresent h edge_dir xn u) := by
            apply sumNat_congr; intro u hu
            unfold edgePresent; rw [hred5 xn u hxn8 hu]
            by_cases huy : u = yn
            · subst huy; simp
            · simp [huy, hne_nat]
          rw [hcongr]
          have hup := sumNat_update (n := 8) (k := yn) hyn8 (fun u => edgePresent h edge_dir xn u) 1
          have h0xy : edgePresent h edge_dir xn yn = 0 := by unfold edgePresent; rw [hold_xy0]; rfl
          omega
        · by_cases hvy : v = yn
          · subst hvy
            simp only [hvx, ↓reduceIte, Nat.add_zero]
            have hcongr : sumNat 8 (fun u => edgePresent h5 edge_dir yn u) =
                sumNat 8 (fun u => if u = xn then 1 else edgePresent h edge_dir yn u) := by
              apply sumNat_congr; intro u hu
              unfold edgePresent; rw [hred5 yn u hyn8 hu]
              by_cases hux : u = xn
              · subst hux; simp [Ne.symm hne_nat]
              · simp [hux, Ne.symm hne_nat]
            rw [hcongr]
            have hup := sumNat_update (n := 8) (k := xn) hxn8 (fun u => edgePresent h edge_dir yn u) 1
            have h0yx : edgePresent h edge_dir yn xn = 0 := by unfold edgePresent; rw [hold_yx0]; rfl
            omega
          · simp only [hvx, hvy, ↓reduceIte, Nat.add_zero]
            apply sumNat_congr; intro u hu
            unfold edgePresent; rw [hred5 v u hv hu]; simp [hvx, hvy]
      have heo_upd : ∀ v, v < 8 →
          sumNat 8 (fun u => edgeOut h5 edge_dir v u) =
            sumNat 8 (fun u => edgeOut h edge_dir v u) + (if v = xn then 1 else 0) := by
        intro v hv
        by_cases hvx : v = xn
        · subst hvx
          simp only [↓reduceIte]
          have hcongr : sumNat 8 (fun u => edgeOut h5 edge_dir xn u) =
              sumNat 8 (fun u => if u = yn then 1 else edgeOut h edge_dir xn u) := by
            apply sumNat_congr; intro u hu
            unfold edgeOut; rw [hred5 xn u hxn8 hu]
            by_cases huy : u = yn
            · subst huy; simp
            · simp [huy, hne_nat]
          rw [hcongr]
          have hup := sumNat_update (n := 8) (k := yn) hyn8 (fun u => edgeOut h edge_dir xn u) 1
          have h0xy : edgeOut h edge_dir xn yn = 0 := by unfold edgeOut; rw [hold_xy0]; rfl
          omega
        · simp only [hvx, ↓reduceIte, Nat.add_zero]
          apply sumNat_congr; intro u hu
          unfold edgeOut; rw [hred5 v u hv hu]
          by_cases hvy : v = yn ∧ u = xn
          · rcases hvy with ⟨rfl, rfl⟩
            simp only [hvx, false_and, and_self, ↓reduceIte]
            rw [hold_yx0]; rfl
          · simp [hvx, hvy]
      have hi64_succ : ∀ (m : Nat), Int64.ofInt (m : Int) + (1 : I64) = Int64.ofInt ((m + 1 : Nat) : Int) := by
        intro m
        show Int64.ofInt (m : Int) + Int64.ofInt 1 = Int64.ofInt ((m : Int) + 1)
        simp [Int64.ofInt, BitVec.ofInt_add]
        rfl
      refine ⟨hved5, hvtd5, hvod5, hframe5, ?_, ?_, ?_, ?_⟩
      · intro i j hi hj
        by_cases h1c : i = xn ∧ j = yn
        · rcases h1c with ⟨rfl, rfl⟩
          refine ⟨(1 : I8), by rw [hred5 xn yn hxn8 hyn8]; simp, Or.inr (Or.inl rfl),
            by rw [hred5 yn xn hyn8 hxn8]; simp [Ne.symm hne_nat],
            fun h => absurd h hne_nat, fun h => by omega, ?_⟩
          intro hlt_xy
          have hlon_x : lon = xn := by dsimp [lon]; simp [hlt_xy]
          have hhin_y : hin = yn := by dsimp [hin]; simp [hlt_xy]
          rw [hps'_get xn yn hxn8 hyn8, hlon_x, hhin_y]; simp
        · by_cases h2c : i = yn ∧ j = xn
          · rcases h2c with ⟨rfl, rfl⟩
            refine ⟨(-(1 : I8)), by rw [hred5 yn xn hyn8 hxn8]; simp [h1c], Or.inr (Or.inr rfl),
              by rw [hred5 xn yn hxn8 hyn8]; simp,
              fun h => absurd h (Ne.symm hne_nat), fun h => by omega, ?_⟩
            intro hlt_yx
            have hnot : ¬ (xn < yn) := by omega
            have hlon_y : lon = yn := by dsimp [lon]; simp [hnot]
            have hhin_x : hin = xn := by dsimp [hin]; simp [hnot]
            rw [hps'_get yn xn hyn8 hxn8, hlon_y, hhin_x]; simp
          · rcases hed i j hi hj with ⟨d, hd, hvals, hanti, hirr, hge, hiff⟩
            refine ⟨d, by rw [hred5 i j hi hj]; simp [h1c, h2c, hd], hvals,
              by rw [hred5 j i hj hi]; simp [show ¬(j = xn ∧ i = yn) by omega, show ¬(j = yn ∧ i = xn) by omega, hanti],
              hirr, hge, ?_⟩
            intro hlt_ij
            have hne_lh : ¬(i = lon ∧ j = hin) := by dsimp [lon, hin]; split <;> omega
            rw [hps'_get i j hi hj]; simp [hne_lh, hiff hlt_ij]
      · intro v hv
        constructor
        · rw [hep_upd v hv, readArrI64LE_congr h5_td_eq]
          by_cases hvy : v = yn
          · subst hvy
            simp only [Ne.symm hne_nat, ↓reduceIte, Nat.add_zero]
            rw [hr4_self, hi64_succ]
          · by_cases hvx : v = xn
            · subst hvx
              simp only [hvy, ↓reduceIte, Nat.add_zero]
              rw [hr4_oth xn hxn8 hne_nat, hr3_self, hi64_succ]
            · simp only [hvx, hvy, ↓reduceIte, Nat.add_zero]
              rw [hr4_oth v hv hvy, hr3_oth v hv hvx,
                  readArrI64LE_congr (by rw [hf2 _ (Ne.symm hd12), hf1 _ (Ne.symm hd12)])]
              exact (hdeg v hv).1
        · rw [heo_upd v hv]
          by_cases hvx : v = xn
          · subst hvx
            simp only [↓reduceIte]
            rw [hr5_self, hi64_succ]
          · simp only [hvx, ↓reduceIte, Nat.add_zero]
            rw [hr5_oth v hv hvx,
                readArrI64LE_congr (by rw [hf4 _ (Ne.symm hd23), hf3 _ (Ne.symm hd23),
                  hf2 _ (Ne.symm hd13), hf1 _ (Ne.symm hd13)])]
            exact (hdeg v hv).2
      · rw [sumNat_congr (fun v hv => heo_upd v hv), sumNat_add, hout, sumNat_indicator_eq hxn8 1]
      · rw [sumNat_congr (fun v hv => hep_upd v hv), sumNat_add, sumNat_add, htot,
            sumNat_indicator_eq hxn8 1, sumNat_indicator_eq hyn8 1]; omega
  · -- Invalid x or y -> early return false
    by_cases c1 : x.toInt < 0
    · have h1 : x < (0 : I64) := (i64_lt_iff _ _).mpr c1
      simp only [h1, decide_true, Bool.true_or, ↓reduceIte]; exact ⟨_, rfl, rfl, hframe⟩
    · by_cases c2 : n_vars.toInt ≤ x.toInt
      · have h2 : x ≥ n_vars := (i64_le_iff _ _).mpr c2
        simp only [h2, decide_true, Bool.or_true, Bool.true_or, ↓reduceIte]; exact ⟨_, rfl, rfl, hframe⟩
      · by_cases c3 : y.toInt < 0
        · have h3 : y < (0 : I64) := (i64_lt_iff _ _).mpr c3
          simp only [h3, decide_true, Bool.or_true, Bool.true_or, ↓reduceIte]; exact ⟨_, rfl, rfl, hframe⟩
        · by_cases c4 : n_vars.toInt ≤ y.toInt
          · have h4 : y ≥ n_vars := (i64_le_iff _ _).mpr c4
            simp only [h4, decide_true, Bool.or_true, Bool.true_or, ↓reduceIte]; exact ⟨_, rfl, rfl, hframe⟩
          · have h5 : x = y := by
              by_cases hxy : x = y
              · exact hxy
              · exact absurd ⟨by omega, by omega, by omega, by omega, hxy⟩ hxy_ok
            subst h5
            simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]; exact ⟨_, rfl, rfl, hframe⟩

private theorem sliceLoopAux_extract_step
    {h0 : SepHeap} {n_vars : I64} {atoms : OdinSlice Free_Join_Atom}
    {edge_dir tot_deg out_deg : Ptr} {n_rows : I64} {pu pv : Ptr}
    (hpre : extractPrecond h0 n_vars atoms edge_dir tot_deg out_deg)
    (hnr : n_rows = (atoms[0]'(hpre.2.2.1)).n_rows)
    (hnr_pos : 0 < n_rows.toInt)
    (hpu : validI64Slice h0 pu n_rows) (hpv : validI64Slice h0 pv n_rows)
    (hpu_disj : pu.alloc ≠ edge_dir.alloc ∧ pu.alloc ≠ tot_deg.alloc ∧ pu.alloc ≠ out_deg.alloc)
    (hpv_disj : pv.alloc ≠ edge_dir.alloc ∧ pv.alloc ≠ tot_deg.alloc ∧ pv.alloc ≠ out_deg.alloc) :
    ∀ (rem k : Nat), k + rem = atoms.size →
      ∀ (h : SepHeap) (ok : OdinBool) (ps : Vector (Vector OdinBool 8) 8),
        extractLoopInv h0 h n_vars.toInt.toNat k edge_dir tot_deg out_deg ps →
        ∃ res, sliceLoopAux atoms k (h, n_rows, ok, ps, (some pu, n_rows), (some pv, n_rows))
          (fun (a : Free_Join_Atom) (__idx_11 : I64)
            (__bst_12 : (SepHeap × I64 × OdinBool × (Vector (Vector OdinBool 8) 8) × (Option Ptr × I64) × (Option Ptr × I64))) => do
            let (__bst_12_h, __bst_12_n_rows, __bst_12_ok, __bst_12_pair_seen, __bst_12_u_base, __bst_12_v_base) := __bst_12
            let mut h : SepHeap := __bst_12_h
            let mut n_rows : I64 := __bst_12_n_rows
            let mut ok : OdinBool := __bst_12_ok
            let mut pair_seen : (Vector (Vector OdinBool 8) 8) := __bst_12_pair_seen
            let mut u_base : (Option Ptr × I64) := __bst_12_u_base
            let mut v_base : (Option Ptr × I64) := __bst_12_v_base
            if ((← (if ((← sliceLen ((a).vars)) != (2 : I64)) then pure true else (do pure (((← sliceLen ((a).cols)) != (2 : I64)))))) || ((a).n_rows != n_rows)) then do
              return LoopStep.ret (((((none : Option Ptr), (0 : I64)), ((none : Option Ptr), (0 : I64)), false), h))
            let __init_13 : (Option Ptr × I64) := (← subSliceI64Opt ((← sliceGet ((a).cols) ((0 : I64)))) ((0 : I64)) (n_rows))
            let __init_14 : (Option Ptr × I64) := (← subSliceI64Opt ((← sliceGet ((a).cols) ((1 : I64)))) ((0 : I64)) (n_rows))
            let mut c0 : (Option Ptr × I64) := __init_13
            let mut c1 : (Option Ptr × I64) := __init_14
            let __init_15 : I64 := (← sliceGet ((a).vars) ((0 : I64)))
            let __init_16 : I64 := (← sliceGet ((a).vars) ((1 : I64)))
            let mut x : I64 := __init_15
            let mut y : I64 := __init_16
            if (← (if (← degen_cols_match h (c0) (u_base)) then (do pure ((← degen_cols_match h (c1) (v_base)))) else pure false)) then do
              pure ()
            else do
              if (← (if (← degen_cols_match h (c0) (v_base)) then (do pure ((← degen_cols_match h (c1) (u_base)))) else pure false)) then do
                let __asgn_17 : I64 := y
                let __asgn_18 : I64 := x
                x := __asgn_17
                y := __asgn_18
              else do
                return LoopStep.ret (((((none : Option Ptr), (0 : I64)), ((none : Option Ptr), (0 : I64)), false), h))
            if (((((x < (0 : I64)) || (x >= n_vars)) || (y < (0 : I64))) || (y >= n_vars)) || (x == y)) then do
              return LoopStep.ret (((((none : Option Ptr), (0 : I64)), ((none : Option Ptr), (0 : I64)), false), h))
            let __init_19 : I64 := (if (x < y) then x else y)
            let __init_20 : I64 := (if (x < y) then y else x)
            let mut lo : I64 := __init_19
            let mut hi : I64 := __init_20
            if (← fixedGetI64 ((← fixedGetI64 (pair_seen) (lo))) (hi)) then do
              return LoopStep.ret (((((none : Option Ptr), (0 : I64)), ((none : Option Ptr), (0 : I64)), false), h))
            let __asgn_21 : OdinBool := true
            let __idx_22 : I64 := lo
            let __get_23 : (Vector OdinBool 8) := (← fixedGetI64 (pair_seen) (__idx_22))
            let __idx_24 : I64 := hi
            let __set_25 : (Vector OdinBool 8) := (← fixedSetI64 (__get_23) (__idx_24) (__asgn_21))
            let __set_26 : (Vector (Vector OdinBool 8) 8) := (← fixedSetI64 (pair_seen) (__idx_22) (__set_25))
            pair_seen := __set_26
            let __asgn_27 : I8 := (1 : I8)
            let __hst_28 : SepHeap := (← writeArrI8 h ((← indexHeapArr2DI8 (edge_dir) 8 8 (x))) 8 (y) (__asgn_27))
            h := __hst_28
            let __asgn_29 : I8 := (-((1 : I8)))
            let __hst_30 : SepHeap := (← writeArrI8 h ((← indexHeapArr2DI8 (edge_dir) 8 8 (y))) 8 (x) (__asgn_29))
            h := __hst_30
            let __asgn_31 : I64 := (1 : I64)
            let __hold_32 : I64 := (← readArrI64LE h (tot_deg) 8 (x))
            let __hst_33 : SepHeap := (← writeArrI64LE h (tot_deg) 8 (x) ((__hold_32 + __asgn_31)))
            h := __hst_33
            let __asgn_34 : I64 := (1 : I64)
            let __hold_35 : I64 := (← readArrI64LE h (tot_deg) 8 (y))
            let __hst_36 : SepHeap := (← writeArrI64LE h (tot_deg) 8 (y) ((__hold_35 + __asgn_34)))
            h := __hst_36
            let __asgn_37 : I64 := (1 : I64)
            let __hold_38 : I64 := (← readArrI64LE h (out_deg) 8 (x))
            let __hst_39 : SepHeap := (← writeArrI64LE h (out_deg) 8 (x) ((__hold_38 + __asgn_37)))
            h := __hst_39
            return LoopStep.cont (h, n_rows, ok, pair_seen, u_base, v_base)) = .ok res ∧
          match res with
          | .ret ((_, _, ret_ok), h') =>
            ret_ok = false ∧
            (∀ alloc, alloc ≠ edge_dir.alloc → alloc ≠ tot_deg.alloc → alloc ≠ out_deg.alloc → h' alloc = h0 alloc)
          | .done (h', _, _, ps', ub', vb') =>
            ub' = (some pu, n_rows) ∧ vb' = (some pv, n_rows) ∧
            extractLoopInv h0 h' n_vars.toInt.toNat atoms.size edge_dir tot_deg out_deg ps' := by
  intro rem
  induction rem with
  | zero =>
    intro k hk h ok ps hinv
    have hkeq : k = atoms.size := by omega
    subst hkeq
    unfold sliceLoopAux
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨.done (h, n_rows, ok, ps, (some pu, n_rows), (some pv, n_rows)), rfl, rfl, rfl, hinv⟩
  | succ r ih =>
    intro k hk h ok ps hinv
    have hlt : k < atoms.size := by omega
    rcases hpre with ⟨hnv1, hnv8, hat0, hatmax, _, _, _, hd12, hd13, hd23, _, _, _, hatoms⟩
    rcases hinv with ⟨hved, hvtd, hvod, hframe, hed, hdeg, hout, htot⟩
    rcases hatoms k hlt with ⟨hvsz, hcsz, hcols⟩
    unfold sliceLoopAux
    simp only [hlt, ↓reduceDIte]
    have ha_ex : ∃ a, a = atoms[k]'hlt := ⟨atoms[k]'hlt, rfl⟩
    rcases ha_ex with ⟨a, ha_def⟩
    rw [← ha_def] at hvsz hcsz hcols ⊢
    have hvsz' : (a.vars.size : Int) ≤ i64MaxInt := hvsz
    have hcsz' : (a.cols.size : Int) ≤ i64MaxInt := hcsz
    have hvlen : sliceLen a.vars = .ok (Int64.ofInt (a.vars.size : Int)) := by
      unfold sliceLen
      have hle : ¬ ((a.vars.size : Int) > i64MaxInt) := by omega
      simp [hle]
    have hclen : sliceLen a.cols = .ok (Int64.ofInt (a.cols.size : Int)) := by
      unfold sliceLen
      have hle : ¬ ((a.cols.size : Int) > i64MaxInt) := by omega
      simp [hle]
    simp only [hvlen, hclen, bind_ok, pure_ok]
    by_cases hshape : a.vars.size = 2 ∧ a.cols.size = 2 ∧ a.n_rows = n_rows
    · rcases hshape with ⟨hv2, hc2, hnr_eq⟩
      have hvc : (Int64.ofInt (a.vars.size : Int) != (2 : I64)) = false := by rw [hv2]; rfl
      have hcc : (Int64.ofInt (a.cols.size : Int) != (2 : I64)) = false := by rw [hc2]; rfl
      have hnc : (a.n_rows != n_rows) = false := by rw [hnr_eq]; simp
      simp only [hvc, hcc, hnc, Bool.false_eq_true, Bool.or_false, ↓reduceIte, bind_ok]
      have hg_c0 : sliceGet a.cols (0 : I64) = .ok (a.cols[0]'(by omega)) := by
        unfold sliceGet; simp [hc2]
      have hg_c1 : sliceGet a.cols (1 : I64) = .ok (a.cols[1]'(by omega)) := by
        unfold sliceGet; simp [hc2]
      have hg_v0 : sliceGet a.vars (0 : I64) = .ok (a.vars[0]'(by omega)) := by
        unfold sliceGet; simp [hv2]
      have hg_v1 : sliceGet a.vars (1 : I64) = .ok (a.vars[1]'(by omega)) := by
        unfold sliceGet; simp [hv2]
      rcases hcols 0 (by omega) with ⟨hc0v0, hc0d, hc0len⟩
      rcases hcols 1 (by omega) with ⟨hc1v0, hc1d, hc1len⟩
      have hc0v : validOptI64Slice h (a.cols[0]'(by omega)) := by
        cases hopt : (a.cols[0]'(by omega)).1 with
        | none => unfold validOptI64Slice at hc0v0 ⊢; rw [hopt] at hc0v0 ⊢; exact hc0v0
        | some p =>
          unfold validOptI64Slice at hc0v0 ⊢; rw [hopt] at hc0v0 ⊢
          rcases hc0v0 with ⟨a1, a2, a3, blk, hblk, hsz⟩
          rcases hc0d p hopt with ⟨d1, d2, d3⟩
          exact ⟨a1, a2, a3, blk, by rw [hframe p.alloc d1 d2 d3]; exact hblk, hsz⟩
      have hc1v : validOptI64Slice h (a.cols[1]'(by omega)) := by
        cases hopt : (a.cols[1]'(by omega)).1 with
        | none => unfold validOptI64Slice at hc1v0 ⊢; rw [hopt] at hc1v0 ⊢; exact hc1v0
        | some p =>
          unfold validOptI64Slice at hc1v0 ⊢; rw [hopt] at hc1v0 ⊢
          rcases hc1v0 with ⟨a1, a2, a3, blk, hblk, hsz⟩
          rcases hc1d p hopt with ⟨d1, d2, d3⟩
          exact ⟨a1, a2, a3, blk, by rw [hframe p.alloc d1 d2 d3]; exact hblk, hsz⟩
      rcases subSliceI64Opt_zero_valid hc0v hnr_pos
        (by rw [hnr]; exact hc0len hat0 (by rw [← hnr]; exact hnr_pos) (by rw [← hnr]; exact hnr_eq) hc2)
        with ⟨pc0, _, hsub0, hpc0_val⟩
      rcases subSliceI64Opt_zero_valid hc1v hnr_pos
        (by rw [hnr]; exact hc1len hat0 (by rw [← hnr]; exact hnr_pos) (by rw [← hnr]; exact hnr_eq) hc2)
        with ⟨pc1, _, hsub1, hpc1_val⟩
      have hpu_h : validI64Slice h pu n_rows := by
        rcases hpu with ⟨a1, a2, a3, blk, hblk, hsz⟩
        exact ⟨a1, a2, a3, blk, by rw [hframe pu.alloc hpu_disj.1 hpu_disj.2.1 hpu_disj.2.2]; exact hblk, hsz⟩
      have hpv_h : validI64Slice h pv n_rows := by
        rcases hpv with ⟨a1, a2, a3, blk, hblk, hsz⟩
        exact ⟨a1, a2, a3, blk, by rw [hframe pv.alloc hpv_disj.1 hpv_disj.2.1 hpv_disj.2.2]; exact hblk, hsz⟩
      rcases degen_cols_match_valid_iff hpc0_val hpu_h with ⟨m0u, hm0u, _⟩
      rcases degen_cols_match_valid_iff hpc1_val hpv_h with ⟨m1v, hm1v, _⟩
      rcases degen_cols_match_valid_iff hpc0_val hpv_h with ⟨m0v, hm0v, _⟩
      rcases degen_cols_match_valid_iff hpc1_val hpu_h with ⟨m1u, hm1u, _⟩
      simp only [hg_c0, hg_c1, hsub0, hsub1, hg_v0, hg_v1, hm0u, bind_ok]
      have hbranch := extract_edge_update_step (n_rows := n_rows) (ok := ok) (pu := pu) (pv := pv)
        hnv1 hnv8 hd12 hd13 hd23 ⟨hved, hvtd, hvod, hframe, hed, hdeg, hout, htot⟩
      -- Dispatch on column matching branches
      by_cases hm1 : m0u = true ∧ m1v = true
      · rcases hm1 with ⟨rfl, rfl⟩
        simp only [↓reduceIte, hm1v, bind_ok]
        rcases hbranch (a.vars[0]'(by omega)) (a.vars[1]'(by omega)) with ⟨step, hstep, hspec⟩
        dsimp only at hstep
        simp only [pure_ok] at hstep ⊢
        rw [hstep, bind_ok]
        cases step with
        | ret r => exact ⟨.ret r, rfl, hspec⟩
        | brk _ => exact False.elim hspec
        | cont st =>
          rcases st with ⟨h', nr', ok', ps', ub', vb'⟩
          rcases hspec with ⟨rfl, rfl, rfl, hinv'⟩
          exact ih (k + 1) (by omega) h' ok' ps' hinv'
      · have hcond1 : (if m0u = true then degen_cols_match h (some pc1, n_rows) (some pv, n_rows) else Result.ok false) = .ok false := by
          cases hm0 : m0u
          · rfl
          · have hm1f : m1v = false := by
              cases hm1' : m1v
              · rfl
              · exact absurd ⟨hm0, hm1'⟩ hm1
            rw [hm1v, hm1f]; rfl
        rw [hcond1, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte, hm0v, bind_ok]
        by_cases hm2 : m0v = true ∧ m1u = true
        · rcases hm2 with ⟨rfl, rfl⟩
          simp only [↓reduceIte, hm1u, bind_ok]
          rcases hbranch (a.vars[1]'(by omega)) (a.vars[0]'(by omega)) with ⟨step, hstep, hspec⟩
          dsimp only at hstep
          simp only [pure_ok] at hstep ⊢
          rw [hstep, bind_ok]
          cases step with
          | ret r => exact ⟨.ret r, rfl, hspec⟩
          | brk _ => exact False.elim hspec
          | cont st =>
            rcases st with ⟨h', nr', ok', ps', ub', vb'⟩
            rcases hspec with ⟨rfl, rfl, rfl, hinv'⟩
            exact ih (k + 1) (by omega) h' ok' ps' hinv'
        · have hcond2 : (if m0v = true then degen_cols_match h (some pc1, n_rows) (some pu, n_rows) else Result.ok false) = .ok false := by
            cases hm0 : m0v
            · rfl
            · have hm1f : m1u = false := by
                cases hm1' : m1u
                · rfl
                · exact absurd ⟨hm0, hm1'⟩ hm2
              rw [hm1u, hm1f]; rfl
          rw [hcond2, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, rfl, hframe⟩
    · have h2i : (2 : I64).toInt = 2 := rfl
      have hbad_c : ((if (Int64.ofInt (a.vars.size : Int) != (2 : I64)) then true else (Int64.ofInt (a.cols.size : Int) != (2 : I64))) || (a.n_rows != n_rows)) = true := by
        by_cases hv2 : a.vars.size = 2
        · by_cases hc2 : a.cols.size = 2
          · have hne : a.n_rows ≠ n_rows := fun heq => hshape ⟨hv2, hc2, heq⟩
            simp [bne_iff_ne.mpr hne]
          · have hne : Int64.ofInt (a.cols.size : Int) ≠ (2 : I64) := by
              intro heq
              have := congrArg Int64.toInt heq
              rw [int64_ofInt_nat_toInt hcsz', h2i] at this
              exact hc2 (by omega)
            simp [bne_iff_ne.mpr hne]
        · have hne : Int64.ofInt (a.vars.size : Int) ≠ (2 : I64) := by
            intro heq
            have := congrArg Int64.toInt heq
            rw [int64_ofInt_nat_toInt hvsz', h2i] at this
            exact hv2 (by omega)
          simp [bne_iff_ne.mpr hne]
      by_cases hvne : (Int64.ofInt (a.vars.size : Int) != (2 : I64)) = true
      · simp only [hvne, ↓reduceIte, bind_ok, Bool.true_or]
        exact ⟨_, rfl, rfl, hframe⟩
      · simp only [hvne, Bool.false_eq_true, ↓reduceIte, bind_ok] at hbad_c ⊢
        simp only [hbad_c, ↓reduceIte]
        exact ⟨_, rfl, rfl, hframe⟩

/-- **Universal Soundness, UB-Freedom, Heap Framing & Graph Invariants of `degen_extract_self_join`**:
Under well-formed preconditions `extractPrecond`, `degen_extract_self_join` NEVER triggers UB,
frames every allocation outside `{edge_dir, tot_deg, out_deg}`, and whenever `ok = true` produces
an anti-symmetric simple oriented graph on `0..<n_vars` with exact `tot_deg`/`out_deg`,
handshaking `∑ tot_deg = 2|E|`, `∑ out_deg = |E|`, and `|E| ≤ 28`. -/
theorem degen_extract_self_join_soundness
    (h : SepHeap) (n_vars : I64) (atoms : OdinSlice Free_Join_Atom)
    (edge_dir tot_deg out_deg : Ptr)
    (hpre : extractPrecond h n_vars atoms edge_dir tot_deg out_deg) :
    ∃ u_base v_base ok h',
      degen_extract_self_join h n_vars atoms edge_dir tot_deg out_deg =
        .ok ((u_base, v_base, ok), h') ∧
      (∀ alloc, alloc ≠ edge_dir.alloc → alloc ≠ tot_deg.alloc → alloc ≠ out_deg.alloc →
        h' alloc = h alloc) ∧
      (ok = true → extractGraphPost h' n_vars.toInt.toNat atoms.size edge_dir tot_deg out_deg) := by
  rcases hpre with ⟨hnv1, hnv8, hat0, hatmax, hved, hvtd, hvod, hd12, hd13, hd23, hzed, hztd, hzod, hatoms⟩
  have hpre_full : extractPrecond h n_vars atoms edge_dir tot_deg out_deg :=
    ⟨hnv1, hnv8, hat0, hatmax, hved, hvtd, hvod, hd12, hd13, hd23, hzed, hztd, hzod, hatoms⟩
  unfold degen_extract_self_join
  have hnv_c1 : ¬ (n_vars ≤ (0 : I64)) := by rw [i64_le_iff]; change ¬ (n_vars.toInt ≤ 0); omega
  have hnv_c2 : ¬ (n_vars > (8 : I64)) := by rw [GT.gt, i64_lt_iff]; change ¬ (8 < n_vars.toInt); omega
  have hg0 : sliceGet atoms (0 : I64) = .ok (atoms[0]'hat0) := by
    unfold sliceGet; simp [hat0]
  rcases hatoms 0 hat0 with ⟨hv0sz, hc0sz, hcols0⟩
  have hv0len : sliceLen (atoms[0]'hat0).vars = .ok (Int64.ofInt ((atoms[0]'hat0).vars.size : Int)) := by
    unfold sliceLen
    have : ¬ (((atoms[0]'hat0).vars.size : Int) > i64MaxInt) := by omega
    simp [this]
  have hc0len : sliceLen (atoms[0]'hat0).cols = .ok (Int64.ofInt ((atoms[0]'hat0).cols.size : Int)) := by
    unfold sliceLen
    have : ¬ (((atoms[0]'hat0).cols.size : Int) > i64MaxInt) := by omega
    simp [this]
  have hnv_c : ((n_vars <= (0 : I64)) || (n_vars > (8 : I64))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨hnv_c1, hnv_c2⟩
  rw [hnv_c, ite_eq_right (fun h => by cases h), hg0, bind_ok]
  dsimp only
  by_cases hfirst : 0 < (atoms[0]'hat0).n_rows.toInt ∧ (atoms[0]'hat0).vars.size = 2 ∧ (atoms[0]'hat0).cols.size = 2
  · rcases hfirst with ⟨hnr_pos, hv0_2, hc0_2⟩
    have hc_nr : ¬ ((atoms[0]'hat0).n_rows ≤ (0 : I64)) := by
      rw [i64_le_iff]; change ¬ ((atoms[0]'hat0).n_rows.toInt ≤ 0); omega
    have hc_v : (Int64.ofInt ((atoms[0]'hat0).vars.size : Int) != (2 : I64)) = false := by rw [hv0_2]; rfl
    have hc_c : (Int64.ofInt ((atoms[0]'hat0).cols.size : Int) != (2 : I64)) = false := by rw [hc0_2]; rfl
    rw [ite_eq_right (fun h => absurd h hc_nr), bind_ok, hv0len, bind_ok, hc_v, pure_ok, bind_ok,
        ite_eq_right (fun h => by cases h), bind_ok, hc0len, bind_ok, hc_c, pure_ok, bind_ok,
        ite_eq_right (fun h => by cases h)]
    have hg_u : sliceGet (atoms[0]'hat0).cols (0 : I64) = .ok ((atoms[0]'hat0).cols[0]'(by omega)) := by
      unfold sliceGet; simp [hc0_2]
    have hg_v : sliceGet (atoms[0]'hat0).cols (1 : I64) = .ok ((atoms[0]'hat0).cols[1]'(by omega)) := by
      unfold sliceGet; simp [hc0_2]
    rcases hcols0 0 (by omega) with ⟨huv, hud, hulen⟩
    rcases hcols0 1 (by omega) with ⟨hvv, hvd, hvlen⟩
    rcases subSliceI64Opt_zero_valid huv hnr_pos (hulen hat0 hnr_pos rfl hc0_2) with ⟨pu, hpu_eq, hsubu, hpu_val⟩
    rcases subSliceI64Opt_zero_valid hvv hnr_pos (hvlen hat0 hnr_pos rfl hc0_2) with ⟨pv, hpv_eq, hsubv, hpv_val⟩
    rw [bind_ok, hg_u, bind_ok, hsubu, bind_ok, bind_ok, hg_v, bind_ok, hsubv, bind_ok]
    have hinit : extractLoopInv h h n_vars.toInt.toNat 0 edge_dir tot_deg out_deg
        (Vector.replicate 8 (Vector.replicate 8 false)) := by
      refine ⟨hved, hvtd, hvod, fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro x y hx hy
        refine ⟨(0 : I8), hzed x y hx hy, Or.inl rfl, hzed y x hy hx, fun _ => rfl, fun _ => rfl, ?_⟩
        intro _; simp
      · intro v hv
        have hsum_p : sumNat 8 (fun u => edgePresent h edge_dir v u) = 0 := by
          rw [sumNat_congr (g := fun _ => 0) (fun u hu => by unfold edgePresent; rw [hzed v u hv hu]; rfl), sumNat_zero]
        have hsum_o : sumNat 8 (fun u => edgeOut h edge_dir v u) = 0 := by
          rw [sumNat_congr (g := fun _ => 0) (fun u hu => by unfold edgeOut; rw [hzed v u hv hu]; rfl), sumNat_zero]
        rw [hsum_p, hsum_o]
        exact ⟨by simpa using hztd v hv, by simpa using hzod v hv⟩
      · rw [sumNat_congr (g := fun _ => 0) (fun v hv => by
          rw [sumNat_congr (g := fun _ => 0) (fun u hu => by unfold edgeOut; rw [hzed v u hv hu]; rfl), sumNat_zero]), sumNat_zero]
      · rw [sumNat_congr (g := fun _ => 0) (fun v hv => by
          rw [sumNat_congr (g := fun _ => 0) (fun u hu => by unfold edgePresent; rw [hzed v u hv hu]; rfl), sumNat_zero]), sumNat_zero]
    unfold sliceLoop
    have hatmax' : ¬ ((atoms.size : Int) > i64MaxInt) := by omega
    rw [ite_eq_right (fun h => absurd h hatmax')]
    rcases sliceLoopAux_extract_step hpre_full rfl hnr_pos hpu_val hpv_val
        (hud pu hpu_eq) (hvd pv hpv_eq) atoms.size 0 (by omega) h false
        (Vector.replicate 8 (Vector.replicate 8 false)) hinit with ⟨res, hres, hspec⟩
    dsimp only at hres
    simp only [pure_ok] at hres ⊢
    rw [hres, bind_ok]
    cases res with
    | ret r =>
      rcases r with ⟨⟨ub, vb, rok⟩, h'⟩
      rcases hspec with ⟨rfl, hfr⟩
      exact ⟨ub, vb, false, h', rfl, hfr, fun hc => by cases hc⟩
    | done st =>
      rcases st with ⟨h', nr', ok', ps', ub', vb'⟩
      rcases hspec with ⟨rfl, rfl, hinv_end⟩
      have hfr := hinv_end.2.2.2.1
      have hpost := extractLoopInv_implies_post (by omega) (by omega) hinv_end
      exact ⟨(some pu, (atoms[0]'hat0).n_rows), (some pv, (atoms[0]'hat0).n_rows), true, h', rfl, hfr, fun _ => hpost⟩
  · by_cases hnr_le : (atoms[0]'hat0).n_rows.toInt ≤ 0
    · have hc_nr : (atoms[0]'hat0).n_rows ≤ (0 : I64) := (i64_le_iff _ _).mpr hnr_le
      simp only [hc_nr, ↓reduceIte, pure_ok, bind_ok]
      exact ⟨_, _, false, h, rfl, fun _ _ _ _ => rfl, fun hc => by cases hc⟩
    · have hc_nr : ¬ ((atoms[0]'hat0).n_rows ≤ (0 : I64)) := by
        rw [i64_le_iff]; change ¬ ((atoms[0]'hat0).n_rows.toInt ≤ 0); omega
      rw [ite_eq_right (fun h => absurd h hc_nr), bind_ok, hv0len, bind_ok]
      have h2i : (2 : I64).toInt = 2 := rfl
      by_cases hv0_2 : (atoms[0]'hat0).vars.size = 2
      · have hc_v : (Int64.ofInt ((atoms[0]'hat0).vars.size : Int) != (2 : I64)) = false := by rw [hv0_2]; rfl
        have hc0_ne : (atoms[0]'hat0).cols.size ≠ 2 := fun h => hfirst ⟨by omega, hv0_2, h⟩
        have hc_c : (Int64.ofInt ((atoms[0]'hat0).cols.size : Int) != (2 : I64)) = true := by
          apply bne_iff_ne.mpr
          intro heq
          have := congrArg Int64.toInt heq
          rw [int64_ofInt_nat_toInt hc0sz, h2i] at this
          exact hc0_ne (by omega)
        simp only [hc_v, Bool.false_eq_true, ↓reduceIte, hc0len, hc_c, pure_ok, bind_ok]
        exact ⟨_, _, false, h, rfl, fun _ _ _ _ => rfl, fun hc => by cases hc⟩
      · have hc_v : (Int64.ofInt ((atoms[0]'hat0).vars.size : Int) != (2 : I64)) = true := by
          apply bne_iff_ne.mpr
          intro heq
          have := congrArg Int64.toInt heq
          rw [int64_ofInt_nat_toInt hv0sz, h2i] at this
          exact hv0_2 (by omega)
        simp only [hc_v, ↓reduceIte, pure_ok, bind_ok]
        exact ⟨_, _, false, h, rfl, fun _ _ _ _ => rfl, fun hc => by cases hc⟩

-- ============================================================
-- Section 5: Mathematical Exactness of Chiba–Nishizeki, Winged-C4 & K4
-- ============================================================

private theorem sum2_pair_split (k : Nat) (P : Nat → Nat → Nat) :
    (sumNat k fun a => sumNat k fun b => P a b) =
    (sumNat k fun a => P a a) +
    (sumNat k fun a => sumNat k fun b => if a < b then P a b + P b a else 0) := by
  induction k with
  | zero => simp [sumNat]
  | succ m ihm =>
    have h1 : (sumNat (m + 1) fun a => sumNat (m + 1) fun b => P a b) =
        (sumNat m fun a => sumNat m fun b => P a b) +
        (sumNat m fun a => P a m + P m a) + P m m := by
      have hpm : (sumNat m fun a => P a m + P m a) =
          (sumNat m fun a => P a m) + (sumNat m fun a => P m a) := sumNat_add (n := m) _ _
      rw [hpm]
      simp only [sumNat, sumNat_add]; omega
    have h2 : (sumNat (m + 1) fun a => sumNat (m + 1) fun b => if a < b then P a b + P b a else 0) =
        (sumNat m fun a => sumNat m fun b => if a < b then P a b + P b a else 0) +
        (sumNat m fun a => P a m + P m a) := by
      simp only [sumNat]
      have hlt_m : sumNat m (fun a => if a < m then P a m + P m a else 0) =
          sumNat m (fun a => P a m + P m a) := sumNat_congr (fun a ha => by simp [ha])
      have hge_m : sumNat m (fun b => if m < b then P m b + P b m else 0) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun b hb => by simp [Nat.not_lt.mpr (Nat.le_of_lt hb)]), sumNat_zero]
      rw [sumNat_add, hlt_m, hge_m]; simp [Nat.lt_irrefl]
    rw [h1, ihm, h2]; simp only [sumNat]; omega

private theorem sum3_trichotomy (n : Nat) (g : Nat → Nat → Nat → Nat) :
    (sumNat n fun x => sumNat n fun y => sumNat n fun z => g x y z) =
    (sumNat n fun a => g a a a) +
    (sumNat n fun a => sumNat n fun b =>
      if a < b then
        g a a b + g a b a + g b a a + g b b a + g b a b + g a b b
      else 0) +
    (sumNat n fun a => sumNat n fun b =>
      if a < b then
        sumNat n fun c =>
          if b < c then
            g a b c + g a c b + g b a c + g b c a + g c a b + g c b a
          else 0
      else 0) := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    have hs1 : (sumNat (k + 1) fun x => sumNat (k + 1) fun y => sumNat (k + 1) fun z => g x y z) =
        (sumNat k fun x => sumNat k fun y => sumNat k fun z => g x y z) +
        (sumNat k fun x => sumNat k fun y => g x y k + g x k y + g k x y) +
        (sumNat k fun x => g x k k + g k x k + g k k x) + g k k k := by
      have hmid : (sumNat k fun x => sumNat k fun y => g x y k + g x k y + g k x y) =
          (sumNat k fun x => sumNat k fun y => g x y k) +
          (sumNat k fun x => sumNat k fun y => g x k y) +
          (sumNat k fun x => sumNat k fun y => g k x y) := by
        rw [← sumNat_add, ← sumNat_add]
        apply sumNat_congr; intro x _
        rw [← sumNat_add, ← sumNat_add]
      have hline : (sumNat k fun x => g x k k + g k x k + g k k x) =
          (sumNat k fun x => g x k k) + (sumNat k fun x => g k x k) + (sumNat k fun x => g k k x) := by
        rw [← sumNat_add, ← sumNat_add]
      rw [hmid, hline]
      simp only [sumNat, sumNat_add]
      omega
    have hcomm_pair : (sumNat k fun a => g a a k + g a k a + g k a a) +
        (sumNat k fun x => g x k k + g k x k + g k k x) =
        (sumNat k fun a => g a a k + g a k a + g k a a + g k k a + g k a k + g a k k) := by
      rw [← sumNat_add]
      exact sumNat_congr (fun a _ => by omega)
    have hcomm_tri : (sumNat k fun a => sumNat k fun b =>
          if a < b then (g a b k + g a k b + g k a b) + (g b a k + g b k a + g k b a) else 0) =
        (sumNat k fun a => sumNat k fun b =>
          if a < b then g a b k + g a k b + g b a k + g b k a + g k a b + g k b a else 0) := by
      apply sumNat_congr; intro a _
      apply sumNat_congr; intro b _
      split <;> omega
    have hexp : (sumNat (k + 1) fun x => sumNat (k + 1) fun y => sumNat (k + 1) fun z => g x y z) =
        (sumNat k fun x => sumNat k fun y => sumNat k fun z => g x y z) +
        g k k k +
        (sumNat k fun a => g a a k + g a k a + g k a a + g k k a + g k a k + g a k k) +
        (sumNat k fun a => sumNat k fun b =>
          if a < b then g a b k + g a k b + g b a k + g b k a + g k a b + g k b a else 0) := by
      rw [hs1, sum2_pair_split k (fun x y => g x y k + g x k y + g k x y), hcomm_tri]
      omega
    have hr1 : (sumNat (k + 1) fun a => g a a a) = (sumNat k fun a => g a a a) + g k k k := rfl
    have hr2 : (sumNat (k + 1) fun a => sumNat (k + 1) fun b =>
          if a < b then g a a b + g a b a + g b a a + g b b a + g b a b + g a b b else 0) =
        (sumNat k fun a => sumNat k fun b =>
          if a < b then g a a b + g a b a + g b a a + g b b a + g b a b + g a b b else 0) +
        (sumNat k fun a => g a a k + g a k a + g k a a + g k k a + g k a k + g a k k) := by
      simp only [sumNat]
      have hlt : sumNat k (fun a => if a < k then g a a k + g a k a + g k a a + g k k a + g k a k + g a k k else 0) =
          sumNat k (fun a => g a a k + g a k a + g k a a + g k k a + g k a k + g a k k) :=
        sumNat_congr (fun a ha => by simp [ha])
      have h0 : sumNat k (fun b => if k < b then g k k b + g k b k + g b k k + g b b k + g b k b + g k b b else 0) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun b hb => by simp [Nat.not_lt.mpr (Nat.le_of_lt hb)]), sumNat_zero]
      rw [sumNat_add, hlt, h0]; simp
    have hr3 : (sumNat (k + 1) fun a => sumNat (k + 1) fun b =>
          if a < b then sumNat (k + 1) fun c =>
            if b < c then g a b c + g a c b + g b a c + g b c a + g c a b + g c b a else 0
          else 0) =
        (sumNat k fun a => sumNat k fun b =>
          if a < b then sumNat k fun c =>
            if b < c then g a b c + g a c b + g b a c + g b c a + g c a b + g c b a else 0
          else 0) +
        (sumNat k fun a => sumNat k fun b =>
          if a < b then g a b k + g a k b + g b a k + g b k a + g k a b + g k b a else 0) := by
      simp only [sumNat]
      have houter_k : sumNat k (fun b => if k < b then (sumNat k (fun c => if b < c then g k b c + g k c b + g b k c + g b c k + g c k b + g c b k else 0)) + (if b < k then g k b k + g k k b + g b k k + g b k k + g k k b + g k b k else 0) else 0) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun b hb => by simp [Nat.not_lt.mpr (Nat.le_of_lt hb)]), sumNat_zero]
      have hmid_k : sumNat k (fun a => if a < k then (sumNat k (fun c => if k < c then g a k c + g a c k + g k a c + g k c a + g c a k + g c k a else 0)) + (if k < k then g a k k + g a k k + g k a k + g k k a + g k a k + g k k a else 0) else 0) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun a _ => by
          have hz : sumNat k (fun c => if k < c then g a k c + g a c k + g k a c + g k c a + g c a k + g c k a else 0) = 0 := by
            rw [sumNat_congr (g := fun _ => 0) (fun c hc => by simp [Nat.not_lt.mpr (Nat.le_of_lt hc)]), sumNat_zero]
          simp [hz]), sumNat_zero]
      have hinner : (sumNat k fun a => sumNat k fun b =>
            if a < b then
              (sumNat k fun c => if b < c then g a b c + g a c b + g b a c + g b c a + g c a b + g c b a else 0) +
              (if b < k then g a b k + g a k b + g b a k + g b k a + g k a b + g k b a else 0)
            else 0) =
          (sumNat k fun a => sumNat k fun b =>
            if a < b then sumNat k fun c => if b < c then g a b c + g a c b + g b a c + g b c a + g c a b + g c b a else 0 else 0) +
          (sumNat k fun a => sumNat k fun b =>
            if a < b then g a b k + g a k b + g b a k + g b k a + g k a b + g k b a else 0) := by
        rw [← sumNat_add]
        apply sumNat_congr; intro a _
        rw [← sumNat_add]
        apply sumNat_congr; intro b hb
        by_cases hab : a < b <;> simp [hab, hb]
      rw [sumNat_add, hinner, hmid_k, houter_k]; simp [Nat.lt_irrefl]
    rw [hexp, ih, hr1, hr2, hr3]; omega

/-- **Exactness of Chiba–Nishizeki directed 3-cycle counting (`wcoj_degen.odin:997-1038`)**:
For ANY directed multigraph `f : Nat → Nat → Nat` (including arbitrary self-loops and
reciprocal edges), the upward-oriented triangle counter equals the exact SQL bag count. -/
theorem chiba_nishizeki_triangle_dir_exact (n : Nat) (f : Nat → Nat → Nat) :
    degenTriDir n f = exactTriDir n f := by
  unfold degenTriDir exactTriDir
  rw [sum3_trichotomy n (fun x y z => f x y * f y z * f z x)]
  rw [sumNat_add, sumNat_add]
  congr 1
  · congr 1
    apply sumNat_congr; intro a _
    apply sumNat_congr; intro b _
    split
    · dsimp only
      have ha1 : f a b * f b a * f a a = f a a * f a b * f b a := by
        rw [Nat.mul_comm (f a b * f b a) (f a a), Nat.mul_assoc]
      have ha2 : f b a * f a a * f a b = f a a * f a b * f b a := by
        rw [Nat.mul_comm (f b a) (f a a), Nat.mul_assoc, Nat.mul_comm (f b a) (f a b), ← Nat.mul_assoc]
      have hb1 : f b a * f a b * f b b = f b b * f a b * f b a := by
        rw [Nat.mul_comm (f b a) (f a b), Nat.mul_comm (f a b * f b a) (f b b), Nat.mul_assoc]
      have hb2 : f a b * f b b * f b a = f b b * f a b * f b a := by
        rw [Nat.mul_comm (f a b) (f b b)]
      have hb3 : f b b * f b a * f a b = f b b * f a b * f b a := by
        rw [Nat.mul_assoc, Nat.mul_comm (f b a) (f a b), ← Nat.mul_assoc]
      have h3a : 3 * f a a * f a b * f b a = 3 * (f a a * f a b * f b a) := by
        rw [Nat.mul_assoc 3, Nat.mul_assoc 3]
      have h3b : 3 * f b b * f a b * f b a = 3 * (f b b * f a b * f b a) := by
        rw [Nat.mul_assoc 3, Nat.mul_assoc 3]
      omega
    · rfl
  · apply sumNat_congr; intro a _
    apply sumNat_congr; intro b _
    split
    · apply sumNat_congr; intro c _
      split
      · have h1 : f a b * f b c * f c a = f b c * f c a * f a b := by
          rw [Nat.mul_assoc, Nat.mul_comm (f a b), Nat.mul_assoc]
        have h2 : f a b * f b c * f c a = f c a * f a b * f b c := by
          rw [Nat.mul_comm (f a b * f b c), Nat.mul_assoc]
        have h3 : f b a * f c b * f a c = f a c * f c b * f b a := by
          rw [Nat.mul_assoc, Nat.mul_comm (f b a), Nat.mul_comm (f c b), Nat.mul_assoc]
        have h4 : f b a * f c b * f a c = f c b * f b a * f a c := by
          rw [Nat.mul_comm (f b a)]
        have h5 : f b a * f c b * f a c = f b a * f a c * f c b := by
          rw [Nat.mul_assoc, Nat.mul_comm (f c b) (f a c), ← Nat.mul_assoc]
        omega
      · rfl
    · rfl

/-- **Exactness of Chiba–Nishizeki transitive (FF) triangle counting (`wcoj_degen.odin:997-1038`)**:
For ANY directed multigraph `f : Nat → Nat → Nat` (including arbitrary self-loops and
reciprocal edges), the upward-oriented FF triangle counter equals the exact SQL bag count. -/
theorem chiba_nishizeki_triangle_ff_exact (n : Nat) (f : Nat → Nat → Nat) :
    degenTriFF n f = exactTriFF n f := by
  unfold degenTriFF exactTriFF
  rw [sum3_trichotomy n (fun x y z => f x y * f x z * f y z)]
  rw [sumNat_add, sumNat_add]
  congr 1
  · congr 1
    apply sumNat_congr; intro a _
    apply sumNat_congr; intro b _
    split
    · dsimp only
      have h1 : f a a * (f a b * f a b + f a b * f b a + f b a * f b a) =
          f a a * f a b * f a b + f a b * f a a * f b a + f b a * f b a * f a a := by
        rw [Nat.mul_add, Nat.mul_add]
        have e1 : f a a * (f a b * f a b) = f a a * f a b * f a b := (Nat.mul_assoc _ _ _).symm
        have e2 : f a a * (f a b * f b a) = f a b * f a a * f b a := by
          rw [← Nat.mul_assoc, Nat.mul_comm (f a a) (f a b)]
        have e3 : f a a * (f b a * f b a) = f b a * f b a * f a a := Nat.mul_comm _ _
        omega
      have h2 : f b b * (f b a * f b a + f b a * f a b + f a b * f a b) =
          f b b * f b a * f b a + f b a * f b b * f a b + f a b * f a b * f b b := by
        rw [Nat.mul_add, Nat.mul_add]
        have e1 : f b b * (f b a * f b a) = f b b * f b a * f b a := (Nat.mul_assoc _ _ _).symm
        have e2 : f b b * (f b a * f a b) = f b a * f b b * f a b := by
          rw [← Nat.mul_assoc, Nat.mul_comm (f b b) (f b a)]
        have e3 : f b b * (f a b * f a b) = f a b * f a b * f b b := Nat.mul_comm _ _
        omega
      have hswap : f a a * f a b * f a b + f a b * f a a * f b a + f b a * f b a * f a a +
          (f b b * f b a * f b a + f b a * f b b * f a b + f a b * f a b * f b b) =
          f a a * f a b * f a b + f a b * f a a * f b a + f b a * f b a * f a a +
          f b b * f b a * f b a + f b a * f b b * f a b + f a b * f a b * f b b := by omega
      have ha_eq : f a a * f a b * f a b = f a a * f a b * f a b := rfl
      have hb_eq : f a b * f a a * f b a = f a b * f a a * f b a := rfl
      have hc_eq : f b a * f a a * f a b = f b a * f a a * f a b := rfl
      -- Match the 6 terms of sum3_trichotomy: aab, aba, baa, bba, bab, abb
      have t_baa : f b a * f b a * f a a = f b a * f b a * f a a := rfl
      have t_abb : f a b * f a b * f b b = f a b * f a b * f b b := rfl
      rw [h1, h2]
      have s1 : f a a * f a b * f a b = f a a * f a b * f a b := rfl
      -- Notice g a b a = f a b * f a a * f b a, g b a a = f b a * f b a * f a a,
      -- g b b a = f b b * f b a * f b a, g b a b = f b a * f b b * f a b, g a b b = f a b * f a b * f b b
      omega
    · rfl
  · apply sumNat_congr; intro a _
    apply sumNat_congr; intro b _
    split
    · apply sumNat_congr; intro c _
      split
      · dsimp only
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have e1 : f a b * f a c * f c b = f a c * f a b * f c b := by
          rw [Nat.mul_comm (f a b) (f a c)]
        have e2 : f b a * f b c * f c a = f b c * f b a * f c a := by
          rw [Nat.mul_comm (f b a) (f b c)]
        have e3 : f c a * f c b * f b a = f c b * f c a * f b a := by
          rw [Nat.mul_comm (f c a) (f c b)]
        omega
      · rfl
    · rfl

/-- **Exactness of max-anchored 2-hop wedge weighted 4-cycle counting (`wcoj_degen.odin:592-662`)**:
For ANY loopless weight matrices `W0..W3` (`∀ a, Wk a a = 0`), the max-anchored 2-hop wedge
formula equals the exact 4-cycle homomorphism sum `exactWeightedC4`. -/
theorem degen_weighted_c4_exact (n : Nat) (W0 W1 W2 W3 : Nat → Nat → Nat)
    (h0 : ∀ a, W0 a a = 0) (h1 : ∀ a, W1 a a = 0)
    (h2 : ∀ a, W2 a a = 0) (h3 : ∀ a, W3 a a = 0) :
    degenWeightedC4 n W0 W1 W2 W3 = exactWeightedC4 n W0 W1 W2 W3 := by
  unfold degenWeightedC4 exactWeightedC4
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    have hexp :
        (sumNat (k + 1) fun v0 => sumNat (k + 1) fun v1 => sumNat (k + 1) fun v2 => sumNat (k + 1) fun v3 =>
          W0 v0 v1 * W1 v1 v2 * W2 v2 v3 * W3 v3 v0) =
        (sumNat k fun v0 => sumNat k fun v1 => sumNat k fun v2 => sumNat k fun v3 =>
          W0 v0 v1 * W1 v1 v2 * W2 v2 v3 * W3 v3 v0) +
        (sumNat k fun v1 => sumNat k fun v2 => sumNat k fun v3 => W0 k v1 * W1 v1 v2 * W2 v2 v3 * W3 v3 k) +
        (sumNat k fun v0 => sumNat k fun v2 => sumNat k fun v3 => W0 v0 k * W1 k v2 * W2 v2 v3 * W3 v3 v0) +
        (sumNat k fun v0 => sumNat k fun v1 => sumNat k fun v3 => W0 v0 v1 * W1 v1 k * W2 k v3 * W3 v3 v0) +
        (sumNat k fun v0 => sumNat k fun v1 => sumNat k fun v2 => W0 v0 v1 * W1 v1 v2 * W2 v2 k * W3 k v0) +
        (sumNat k fun v1 => sumNat k fun v3 => W0 k v1 * W1 v1 k * W2 k v3 * W3 v3 k) +
        (sumNat k fun v0 => sumNat k fun v2 => W0 v0 k * W1 k v2 * W2 v2 k * W3 k v0) := by
      simp only [sumNat, sumNat_add, h0, h1, h2, h3, Nat.zero_mul, Nat.mul_zero, sumNat_zero]
      omega
    have hr0 :
        (sumNat k fun c => (sumNat k fun b => W0 k b * W1 b c) * (sumNat k fun d => W3 d k * W2 c d)) =
        (sumNat k fun v1 => sumNat k fun v2 => sumNat k fun v3 => W0 k v1 * W1 v1 v2 * W2 v2 v3 * W3 v3 k) := by
      calc (sumNat k fun c => (sumNat k fun b => W0 k b * W1 b c) * (sumNat k fun d => W3 d k * W2 c d))
          = (sumNat k fun c => sumNat k fun b => sumNat k fun d => (W0 k b * W1 b c) * (W3 d k * W2 c d)) := by
              apply sumNat_congr; intro c _
              rw [← sumNat_mul_right]
              apply sumNat_congr; intro b _
              rw [← sumNat_mul_left]
        _ = (sumNat k fun b => sumNat k fun c => sumNat k fun d => W0 k b * W1 b c * W2 c d * W3 d k) := by
              rw [sumNat_swap]
              apply sumNat_congr; intro b _
              apply sumNat_congr; intro c _
              apply sumNat_congr; intro d _
              rw [Nat.mul_comm (W3 d k) (W2 c d), ← Nat.mul_assoc]
    have hr1 :
        (sumNat k fun c => (sumNat k fun b => W1 k b * W2 b c) * (sumNat k fun d => W0 d k * W3 c d)) =
        (sumNat k fun v0 => sumNat k fun v2 => sumNat k fun v3 => W0 v0 k * W1 k v2 * W2 v2 v3 * W3 v3 v0) := by
      calc (sumNat k fun c => (sumNat k fun b => W1 k b * W2 b c) * (sumNat k fun d => W0 d k * W3 c d))
          = (sumNat k fun c => sumNat k fun d => sumNat k fun b => (W1 k b * W2 b c) * (W0 d k * W3 c d)) := by
              apply sumNat_congr; intro c _
              rw [← sumNat_mul_left]
              apply sumNat_congr; intro d _
              rw [← sumNat_mul_right]
        _ = (sumNat k fun d => sumNat k fun c => sumNat k fun b => (W1 k b * W2 b c) * (W0 d k * W3 c d)) :=
              sumNat_swap _
        _ = (sumNat k fun d => sumNat k fun b => sumNat k fun c => W0 d k * W1 k b * W2 b c * W3 c d) := by
              apply sumNat_congr; intro d _
              rw [sumNat_swap]
              apply sumNat_congr; intro b _
              apply sumNat_congr; intro c _
              rw [Nat.mul_comm (W1 k b * W2 b c), Nat.mul_assoc (W0 d k),
                  Nat.mul_comm (W3 c d), ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hr2 :
        (sumNat k fun c => (sumNat k fun b => W2 k b * W3 b c) * (sumNat k fun d => W1 d k * W0 c d)) =
        (sumNat k fun v0 => sumNat k fun v1 => sumNat k fun v3 => W0 v0 v1 * W1 v1 k * W2 k v3 * W3 v3 v0) := by
      calc (sumNat k fun c => (sumNat k fun b => W2 k b * W3 b c) * (sumNat k fun d => W1 d k * W0 c d))
          = (sumNat k fun c => sumNat k fun d => sumNat k fun b => W0 c d * W1 d k * W2 k b * W3 b c) := by
              apply sumNat_congr; intro c _
              rw [← sumNat_mul_left]
              apply sumNat_congr; intro d _
              rw [← sumNat_mul_right]
              apply sumNat_congr; intro b _
              rw [Nat.mul_comm (W2 k b * W3 b c), Nat.mul_comm (W1 d k) (W0 c d), ← Nat.mul_assoc]
        _ = (sumNat k fun v0 => sumNat k fun v1 => sumNat k fun v3 => W0 v0 v1 * W1 v1 k * W2 k v3 * W3 v3 v0) := rfl
    have hr3 :
        (sumNat k fun c => (sumNat k fun b => W3 k b * W0 b c) * (sumNat k fun d => W2 d k * W1 c d)) =
        (sumNat k fun v0 => sumNat k fun v1 => sumNat k fun v2 => W0 v0 v1 * W1 v1 v2 * W2 v2 k * W3 k v0) := by
      calc (sumNat k fun c => (sumNat k fun b => W3 k b * W0 b c) * (sumNat k fun d => W2 d k * W1 c d))
          = (sumNat k fun c => sumNat k fun b => sumNat k fun d => (W3 k b * W0 b c) * (W2 d k * W1 c d)) := by
              apply sumNat_congr; intro c _
              rw [← sumNat_mul_right]
              apply sumNat_congr; intro b _
              rw [← sumNat_mul_left]
        _ = (sumNat k fun b => sumNat k fun c => sumNat k fun d => W0 b c * W1 c d * W2 d k * W3 k b) := by
              rw [sumNat_swap]
              apply sumNat_congr; intro b _
              apply sumNat_congr; intro c _
              apply sumNat_congr; intro d _
              rw [Nat.mul_comm (W3 k b) (W0 b c), Nat.mul_comm (W2 d k) (W1 c d),
                  Nat.mul_assoc (W0 b c), Nat.mul_comm (W3 k b),
                  ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hopp02 :
        (sumNat k fun b => W0 k b * W1 b k) * (sumNat k fun d => W2 k d * W3 d k) =
        (sumNat k fun v1 => sumNat k fun v3 => W0 k v1 * W1 v1 k * W2 k v3 * W3 v3 k) := by
      rw [← sumNat_mul_right]
      apply sumNat_congr; intro b _
      rw [← sumNat_mul_left]
      apply sumNat_congr; intro d _
      rw [← Nat.mul_assoc]
    have hopp13 :
        (sumNat k fun b => W1 k b * W2 b k) * (sumNat k fun d => W3 k d * W0 d k) =
        (sumNat k fun v0 => sumNat k fun v2 => W0 v0 k * W1 k v2 * W2 v2 k * W3 k v0) := by
      rw [← sumNat_mul_left]
      apply sumNat_congr; intro d _
      rw [← sumNat_mul_right]
      apply sumNat_congr; intro b _
      rw [Nat.mul_comm (W3 k d) (W0 d k), Nat.mul_comm (W1 k b * W2 b k),
          Nat.mul_assoc (W0 d k), Nat.mul_comm (W3 k d), ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [hexp]
    rw [show (sumNat (k + 1) fun a =>
        (sumNat a fun c =>
          (sumNat a fun b => W0 a b * W1 b c) * (sumNat a fun d => W3 d a * W2 c d) +
          (sumNat a fun b => W1 a b * W2 b c) * (sumNat a fun d => W0 d a * W3 c d) +
          (sumNat a fun b => W2 a b * W3 b c) * (sumNat a fun d => W1 d a * W0 c d) +
          (sumNat a fun b => W3 a b * W0 b c) * (sumNat a fun d => W2 d a * W1 c d)) +
        (sumNat a fun b => W0 a b * W1 b a) * (sumNat a fun d => W2 a d * W3 d a) +
        (sumNat a fun b => W1 a b * W2 b a) * (sumNat a fun d => W3 a d * W0 d a)) =
      (sumNat k fun a =>
        (sumNat a fun c =>
          (sumNat a fun b => W0 a b * W1 b c) * (sumNat a fun d => W3 d a * W2 c d) +
          (sumNat a fun b => W1 a b * W2 b c) * (sumNat a fun d => W0 d a * W3 c d) +
          (sumNat a fun b => W2 a b * W3 b c) * (sumNat a fun d => W1 d a * W0 c d) +
          (sumNat a fun b => W3 a b * W0 b c) * (sumNat a fun d => W2 d a * W1 c d)) +
        (sumNat a fun b => W0 a b * W1 b a) * (sumNat a fun d => W2 a d * W3 d a) +
        (sumNat a fun b => W1 a b * W2 b a) * (sumNat a fun d => W3 a d * W0 d a)) +
      ((sumNat k fun c =>
          (sumNat k fun b => W0 k b * W1 b c) * (sumNat k fun d => W3 d k * W2 c d) +
          (sumNat k fun b => W1 k b * W2 b c) * (sumNat k fun d => W0 d k * W3 c d) +
          (sumNat k fun b => W2 k b * W3 b c) * (sumNat k fun d => W1 d k * W0 c d) +
          (sumNat k fun b => W3 k b * W0 b c) * (sumNat k fun d => W2 d k * W1 c d)) +
        (sumNat k fun b => W0 k b * W1 b k) * (sumNat k fun d => W2 k d * W3 d k) +
        (sumNat k fun b => W1 k b * W2 b k) * (sumNat k fun d => W3 k d * W0 d k)) from rfl]
    rw [ih, sumNat_add, sumNat_add, sumNat_add, hr0, hr1, hr2, hr3, hopp02, hopp13]
    omega

/-- **Exactness of degree-2 wing absorption into weighted C4 (`degen_count_winged_c4`)**:
For ANY loopless directed multigraph `f` and arbitrary orientations `(s0..s3, d0, d1)`,
absorbing a degree-2 triangle wing `w` into `W0(u, v) = f_{s0}(u, v) * T_w(u, v)` and
running the max-anchored 2-hop wedge counter equals the exact 5-variable House bag count. -/
theorem winged_c4_house_absorption_exact (n : Nat) (f : Nat → Nat → Nat)
    (hloopless : ∀ a, f a a = 0) (s0 s1 s2 s3 d0 d1 : Bool) :
    let W0 := fun u v => dirEdge f s0 u v * wingWeight n f d0 d1 u v
    let W1 := dirEdge f s1
    let W2 := dirEdge f s2
    let W3 := dirEdge f s3
    degenWeightedC4 n W0 W1 W2 W3 = exactHouse n f s0 s1 s2 s3 d0 d1 := by
  dsimp only
  have hde0 : ∀ s a, dirEdge f s a a = 0 := fun s a => by unfold dirEdge; split <;> exact hloopless a
  rw [degen_weighted_c4_exact n _ _ _ _
    (fun a => by rw [hde0 s0 a]; simp) (hde0 s1) (hde0 s2) (hde0 s3)]
  unfold exactWeightedC4 exactHouse wingWeight
  apply sumNat_congr; intro v0 _
  apply sumNat_congr; intro v1 _
  apply sumNat_congr; intro v2 _
  apply sumNat_congr; intro v3 _
  dsimp only
  rw [← sumNat_mul_left, ← sumNat_mul_right, ← sumNat_mul_right, ← sumNat_mul_right]
  apply sumNat_congr; intro w _
  let a := dirEdge f s0 v0 v1
  let b := dirEdge f s1 v1 v2
  let c := dirEdge f s2 v2 v3
  let d := dirEdge f s3 v3 v0
  let e := dirEdge f d0 v0 w
  let g := dirEdge f d1 v1 w
  show a * (e * g) * b * c * d = a * b * c * d * e * g
  calc a * (e * g) * b * c * d
      = a * ((e * g) * b) * c * d := by rw [Nat.mul_assoc a (e * g) b]
    _ = a * (b * (e * g)) * c * d := by rw [Nat.mul_comm (e * g) b]
    _ = a * b * (e * g) * c * d := by rw [← Nat.mul_assoc a b (e * g)]
    _ = a * b * ((e * g) * c) * d := by rw [Nat.mul_assoc (a * b) (e * g) c]
    _ = a * b * (c * (e * g)) * d := by rw [Nat.mul_comm (e * g) c]
    _ = a * b * c * (e * g) * d := by rw [← Nat.mul_assoc (a * b) c (e * g)]
    _ = a * b * c * ((e * g) * d) := by rw [Nat.mul_assoc (a * b * c) (e * g) d]
    _ = a * b * c * (d * (e * g)) := by rw [Nat.mul_comm (e * g) d]
    _ = a * b * c * d * (e * g) := by rw [← Nat.mul_assoc (a * b * c) d (e * g)]
    _ = a * b * c * d * e * g := by rw [← Nat.mul_assoc]

/-- **Exactness of transitive `K4` 24-permutation factorization (`wcoj_degen.odin:1123-1145`)**:
For ANY 4x4 directed multiplicity matrix `M`, the factored `x0 -> x1 -> (z0, z1)` formula
equals the exact sum over all 24 permutations of `{0, 1, 2, 3}`. -/
theorem k4_factorization_exact (M : Nat → Nat → Nat) :
    factoredK4Matrix M = exactK4Matrix M := by
  unfold factoredK4Matrix exactK4Matrix perms4
  simp only [sumNat, List.map, List.foldl, List.filter, ne_eq,
    Nat.zero_add, Nat.add_zero, Nat.one_mul, Nat.mul_one, ↓reduceIte, not_true_eq_false,
    show (0 ≠ 1) from by decide, show (0 ≠ 2) from by decide, show (0 ≠ 3) from by decide,
    show (1 ≠ 0) from by decide, show (1 ≠ 2) from by decide, show (1 ≠ 3) from by decide,
    show (2 ≠ 0) from by decide, show (2 ≠ 1) from by decide, show (2 ≠ 3) from by decide,
    show (3 ≠ 0) from by decide, show (3 ≠ 1) from by decide, show (3 ≠ 2) from by decide,
    not_false_eq_true, decide_true, decide_false, Bool.and_true, Bool.and_false]
  simp only [Nat.mul_add, Nat.mul_assoc]
  have c_ab : ∀ x y z : Nat, x * (y * z) = y * (x * z) := fun x y z => by
    rw [← Nat.mul_assoc, Nat.mul_comm x y, Nat.mul_assoc]
  have b1 : M 1 0 * (M 1 2 * (M 1 3 * (M 2 0 * (M 2 3 * M 0 3)))) =
      M 1 2 * (M 1 0 * (M 1 3 * (M 2 0 * (M 2 3 * M 0 3)))) := by rw [c_ab (M 1 0) (M 1 2)]
  have b2 : M 1 0 * (M 1 2 * (M 1 3 * (M 2 0 * (M 2 3 * M 3 0)))) =
      M 1 2 * (M 1 3 * (M 1 0 * (M 2 3 * (M 2 0 * M 3 0)))) := by
    rw [c_ab (M 1 0) (M 1 2), c_ab (M 1 0) (M 1 3), c_ab (M 2 0) (M 2 3)]
  have b3 : M 1 0 * (M 1 2 * (M 1 3 * (M 3 0 * (M 3 2 * M 0 2)))) =
      M 1 3 * (M 1 0 * (M 1 2 * (M 3 0 * (M 3 2 * M 0 2)))) := by
    rw [c_ab (M 1 2) (M 1 3), c_ab (M 1 0) (M 1 3)]
  have b4 : M 1 0 * (M 1 2 * (M 1 3 * (M 3 0 * (M 3 2 * M 2 0)))) =
      M 1 3 * (M 1 2 * (M 1 0 * (M 3 2 * (M 3 0 * M 2 0)))) := by
    rw [c_ab (M 1 2) (M 1 3), c_ab (M 1 0) (M 1 3), c_ab (M 1 0) (M 1 2), c_ab (M 3 0) (M 3 2)]
  have b5 : M 0 1 * (M 0 2 * (M 0 3 * (M 1 2 * (M 1 3 * M 3 2)))) =
      M 0 1 * (M 0 3 * (M 0 2 * (M 1 3 * (M 1 2 * M 3 2)))) := by
    rw [c_ab (M 0 2) (M 0 3), c_ab (M 1 2) (M 1 3)]
  have b6 : M 0 1 * (M 0 2 * (M 0 3 * (M 2 1 * (M 2 3 * M 1 3)))) =
      M 0 2 * (M 0 1 * (M 0 3 * (M 2 1 * (M 2 3 * M 1 3)))) := by rw [c_ab (M 0 1) (M 0 2)]
  have b7 : M 0 1 * (M 0 2 * (M 0 3 * (M 2 1 * (M 2 3 * M 3 1)))) =
      M 0 2 * (M 0 3 * (M 0 1 * (M 2 3 * (M 2 1 * M 3 1)))) := by
    rw [c_ab (M 0 1) (M 0 2), c_ab (M 0 1) (M 0 3), c_ab (M 2 1) (M 2 3)]
  have b8 : M 0 1 * (M 0 2 * (M 0 3 * (M 3 1 * (M 3 2 * M 1 2)))) =
      M 0 3 * (M 0 1 * (M 0 2 * (M 3 1 * (M 3 2 * M 1 2)))) := by
    rw [c_ab (M 0 2) (M 0 3), c_ab (M 0 1) (M 0 3)]
  have b9 : M 0 1 * (M 0 2 * (M 0 3 * (M 3 1 * (M 3 2 * M 2 1)))) =
      M 0 3 * (M 0 2 * (M 0 1 * (M 3 2 * (M 3 1 * M 2 1)))) := by
    rw [c_ab (M 0 2) (M 0 3), c_ab (M 0 1) (M 0 3), c_ab (M 0 1) (M 0 2), c_ab (M 3 1) (M 3 2)]
  have b10 : M 1 0 * (M 1 2 * (M 1 3 * (M 0 2 * (M 0 3 * M 3 2)))) =
      M 1 0 * (M 1 3 * (M 1 2 * (M 0 3 * (M 0 2 * M 3 2)))) := by
    rw [c_ab (M 1 2) (M 1 3), c_ab (M 0 2) (M 0 3)]
  have b11 : M 2 0 * (M 2 1 * (M 2 3 * (M 0 1 * (M 0 3 * M 3 1)))) =
      M 2 0 * (M 2 3 * (M 2 1 * (M 0 3 * (M 0 1 * M 3 1)))) := by
    rw [c_ab (M 2 1) (M 2 3), c_ab (M 0 1) (M 0 3)]
  have b12 : M 2 0 * (M 2 1 * (M 2 3 * (M 1 0 * (M 1 3 * M 0 3)))) =
      M 2 1 * (M 2 0 * (M 2 3 * (M 1 0 * (M 1 3 * M 0 3)))) := by rw [c_ab (M 2 0) (M 2 1)]
  have b13 : M 2 0 * (M 2 1 * (M 2 3 * (M 1 0 * (M 1 3 * M 3 0)))) =
      M 2 1 * (M 2 3 * (M 2 0 * (M 1 3 * (M 1 0 * M 3 0)))) := by
    rw [c_ab (M 2 0) (M 2 1), c_ab (M 2 0) (M 2 3), c_ab (M 1 0) (M 1 3)]
  have b14 : M 2 0 * (M 2 1 * (M 2 3 * (M 3 0 * (M 3 1 * M 0 1)))) =
      M 2 3 * (M 2 0 * (M 2 1 * (M 3 0 * (M 3 1 * M 0 1)))) := by
    rw [c_ab (M 2 1) (M 2 3), c_ab (M 2 0) (M 2 3)]
  have b15 : M 2 0 * (M 2 1 * (M 2 3 * (M 3 0 * (M 3 1 * M 1 0)))) =
      M 2 3 * (M 2 1 * (M 2 0 * (M 3 1 * (M 3 0 * M 1 0)))) := by
    rw [c_ab (M 2 1) (M 2 3), c_ab (M 2 0) (M 2 3), c_ab (M 2 0) (M 2 1), c_ab (M 3 0) (M 3 1)]
  have b16 : M 3 0 * (M 3 1 * (M 3 2 * (M 0 1 * (M 0 2 * M 2 1)))) =
      M 3 0 * (M 3 2 * (M 3 1 * (M 0 2 * (M 0 1 * M 2 1)))) := by
    rw [c_ab (M 3 1) (M 3 2), c_ab (M 0 1) (M 0 2)]
  have b17 : M 3 0 * (M 3 1 * (M 3 2 * (M 1 0 * (M 1 2 * M 0 2)))) =
      M 3 1 * (M 3 0 * (M 3 2 * (M 1 0 * (M 1 2 * M 0 2)))) := by rw [c_ab (M 3 0) (M 3 1)]
  have b18 : M 3 0 * (M 3 1 * (M 3 2 * (M 1 0 * (M 1 2 * M 2 0)))) =
      M 3 1 * (M 3 2 * (M 3 0 * (M 1 2 * (M 1 0 * M 2 0)))) := by
    rw [c_ab (M 3 0) (M 3 1), c_ab (M 3 0) (M 3 2), c_ab (M 1 0) (M 1 2)]
  have b19 : M 3 0 * (M 3 1 * (M 3 2 * (M 2 0 * (M 2 1 * M 0 1)))) =
      M 3 2 * (M 3 0 * (M 3 1 * (M 2 0 * (M 2 1 * M 0 1)))) := by
    rw [c_ab (M 3 1) (M 3 2), c_ab (M 3 0) (M 3 2)]
  have b20 : M 3 0 * (M 3 1 * (M 3 2 * (M 2 0 * (M 2 1 * M 1 0)))) =
      M 3 2 * (M 3 1 * (M 3 0 * (M 2 1 * (M 2 0 * M 1 0)))) := by
    rw [c_ab (M 3 1) (M 3 2), c_ab (M 3 0) (M 3 2), c_ab (M 3 0) (M 3 1), c_ab (M 2 0) (M 2 1)]
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20]
  omega

-- ============================================================
-- Section 6: Machine-Checked Overflow Counterexamples (BUGS W5 & W6)
-- ============================================================

/-- **Machine-checked BUG W5 (`wcoj_degen.odin:1555-1583`)**:
In `free_join_degen_triangle_faq`, each worker accumulates `loc_tot` via `degen_chk_add`
(so `0 ≤ loc_tot ≤ i64MaxInt`), then flushes into `w.tot_cnt` via **raw wrapping**
`sync.atomic_add(&w.tot_cnt, loc_tot)`. With 3 workers each holding `loc_tot = 6_148_914_691_236_517_206`
(`< i64MaxInt`), the wrapping `i64` sum equals `2` (`≥ 0`), so BOTH `tot128 ≥ 0` AND
`tot128 * max_abs_w < max(i64)` (e.g. `max_abs_w = 10^9`) **PASS**, completely defeating the
overflow certificate while the true triangle count `2^64 + 2` wrapped modulo `2^64`! -/
theorem bug_w5_faq_overflow_cert_bypass :
    let loc : I64 := Int64.ofInt 6148914691236517206
    let wrappedTot : I64 := loc + loc + loc
    let maxAbsW : Int := 1000000000
    0 < loc.toInt ∧
    loc.toInt ≤ i64MaxInt ∧
    3 * loc.toInt = 2 ^ 64 + 2 ∧
    wrappedTot = (2 : I64) ∧
    0 ≤ wrappedTot.toInt ∧
    wrappedTot.toInt * maxAbsW < i64MaxInt := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Machine-checked BUG W6 (`wcoj_degen.odin:608-622,1000,1123-1145`)**:
Raw wrapping `i64` products inside the counting kernels wrap to NEGATIVE on realistic inputs:
1. Self-loop triangle cube (`L1000`): `sa = 2^21` (~2.1M rows) -> `sa * sa * sa = i64MinInt < 0`.
2. Transitive `K4` 6-way product (`L1123-1145`): `f = 1400` (only 8,400 rows!) -> `2 * f^6` wraps negative (`-3_387_672_073_709_551_616`).
3. Winged-C4 wedge product (`L608-622`): `ab = bc = 3_037_000_500` (`< i64MaxInt`, valid `uop.sat_mul`
   outputs) -> `ab * bc < 0` (wraps negative despite `uop.sat_mul` on `edge_w` and `local`). -/
theorem bug_w6_raw_i64_count_overflows :
    let sa : I64 := Int64.ofInt 2097152
    let fK4 : I64 := Int64.ofInt 1400
    let ab : I64 := Int64.ofInt 3037000500
    (sa * sa * sa).toInt < 0 ∧
    (sa * sa * sa).toInt = i64MinInt ∧
    ((fK4 * fK4 * fK4) * (fK4 * fK4 * (fK4 + fK4))).toInt < 0 ∧
    (ab * ab).toInt < 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end TinyQueryVerified.Stage30WcojDegenProof
