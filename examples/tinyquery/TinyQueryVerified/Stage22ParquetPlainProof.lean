import LeadinTrusted.Semantics
import TinyQueryVerified.Stage22ParquetPlainCaptured
import TinyQueryVerified.Stage22ParquetPlainSpec

open LeadinTrusted
open TinyQueryVerified.Stage22ParquetPlainCaptured
open TinyQueryVerified.Stage22ParquetPlainSpec

namespace TinyQueryVerified.Stage22ParquetPlainProof

/-! ### Common Int64 / slice / BitVec arithmetic helpers -/

private theorem i64_toInt_bounds (x : I64) : i64MinInt ≤ x.toInt ∧ x.toInt ≤ i64MaxInt := by
  have h1 := x.toBitVec.le_toInt
  have h2 := x.toBitVec.toInt_lt
  change -(2 ^ 63 : Int) ≤ x.toBitVec.toInt ∧ x.toBitVec.toInt ≤ 2 ^ 63 - 1
  omega

private theorem i64_toInt_ofInt_eq {z : Int} (hlo : i64MinInt ≤ z) (hhi : z ≤ i64MaxInt) :
    (Int64.ofInt z).toInt = z := by
  rw [Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 2 ^ 64 := rfl
  unfold i64MinInt at hlo
  unfold i64MaxInt at hhi
  rw [Int.bmod_eq_of_le] <;> omega

private theorem i64_add_toInt {a b : I64}
    (hlo : i64MinInt ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt ≤ i64MaxInt) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  unfold i64MinInt at hlo
  unfold i64MaxInt at hhi
  rw [Int.bmod_eq_of_le] <;> omega

private theorem i64_sub_toInt {a b : I64}
    (hlo : i64MinInt ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt ≤ i64MaxInt) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  unfold i64MinInt at hlo
  unfold i64MaxInt at hhi
  rw [Int.bmod_eq_of_le] <;> omega

private theorem i64_eq_of_toInt_eq {a b : I64} (h : a.toInt = b.toInt) : a = b := by
  cases a with | ofUInt64 ua =>
  cases b with | ofUInt64 ub =>
  have hbv : ua.toBitVec = ub.toBitVec := BitVec.eq_of_toInt_eq h
  exact congrArg Int64.ofUInt64 (UInt64.eq_of_toBitVec_eq hbv)

private theorem rangeLoopNat_succ_cont {σ ρ : Type} {cur : Int} {k : Nat} {s s' : σ}
    {body : I64 → σ → Result (LoopStep σ ρ)}
    (h : body (Int64.ofInt cur) s = .ok (.cont s')) :
    rangeLoopNat cur (k + 1) s body = rangeLoopNat (cur + 1) k s' body := by
  change (do
    match ← body (Int64.ofInt cur) s with
    | .cont st => rangeLoopNat (cur + 1) k st body
    | .brk st => .ok (.done st)
    | .ret r => .ok (.ret r)) = _
  rw [h]; rfl

private theorem rangeLoopNat_succ_ret {σ ρ : Type} {cur : Int} {k : Nat} {s : σ} {r : ρ}
    {body : I64 → σ → Result (LoopStep σ ρ)}
    (h : body (Int64.ofInt cur) s = .ok (.ret r)) :
    rangeLoopNat cur (k + 1) s body = .ok (.ret r) := by
  change (do
    match ← body (Int64.ofInt cur) s with
    | .cont st => rangeLoopNat (cur + 1) k st body
    | .brk st => .ok (.done st)
    | .ret r => .ok (.ret r)) = _
  rw [h]; rfl

private theorem whileLoop_succ_false {σ ρ : Type} {f : Nat} {s : σ}
    {cond : σ → Result Bool} {body : σ → Result (LoopStep σ ρ)}
    (hc : cond s = .ok false) :
    whileLoop (f + 1) cond body s = .ok (.done s) := by
  change (do
    if !(← cond s) then Result.ok (LoopOut.done s)
    else match ← body s with
      | .cont s' => whileLoop f cond body s'
      | .brk s' => Result.ok (LoopOut.done s')
      | .ret r => Result.ok (LoopOut.ret r)) = _
  rw [hc]; rfl

private theorem whileLoop_succ_cont {σ ρ : Type} {f : Nat} {s s' : σ}
    {cond : σ → Result Bool} {body : σ → Result (LoopStep σ ρ)}
    (hc : cond s = .ok true) (hb : body s = .ok (.cont s')) :
    whileLoop (f + 1) cond body s = whileLoop f cond body s' := by
  change (do
    if !(← cond s) then Result.ok (LoopOut.done s)
    else match ← body s with
      | .cont s' => whileLoop f cond body s'
      | .brk s' => Result.ok (LoopOut.done s')
      | .ret r => Result.ok (LoopOut.ret r)) = _
  rw [hc, hb]; rfl

private theorem whileLoop_succ_brk {σ ρ : Type} {f : Nat} {s s' : σ}
    {cond : σ → Result Bool} {body : σ → Result (LoopStep σ ρ)}
    (hc : cond s = .ok true) (hb : body s = .ok (.brk s')) :
    whileLoop (f + 1) cond body s = .ok (.done s') := by
  change (do
    if !(← cond s) then Result.ok (LoopOut.done s)
    else match ← body s with
      | .cont s' => whileLoop f cond body s'
      | .brk s' => Result.ok (LoopOut.done s')
      | .ret r => Result.ok (LoopOut.ret r)) = _
  rw [hc, hb]; rfl

private theorem whileLoop_succ_ret {σ ρ : Type} {f : Nat} {s : σ} {r : ρ}
    {cond : σ → Result Bool} {body : σ → Result (LoopStep σ ρ)}
    (hc : cond s = .ok true) (hb : body s = .ok (.ret r)) :
    whileLoop (f + 1) cond body s = .ok (.ret r) := by
  change (do
    if !(← cond s) then Result.ok (LoopOut.done s)
    else match ← body s with
      | .cont s' => whileLoop f cond body s'
      | .brk s' => Result.ok (LoopOut.done s')
      | .ret r => Result.ok (LoopOut.ret r)) = _
  rw [hc, hb]; rfl

private theorem i64_toInt_ofNat_small {n : Nat} (hn : (n : Int) ≤ i64MaxInt) :
    (Int64.ofNat n).toInt = (n : Int) := by
  have heq : Int64.ofNat n = Int64.ofInt (n : Int) := by
    have hbv : (Int64.ofNat n).toBitVec = (Int64.ofInt (n : Int)).toBitVec := by
      change BitVec.ofNat 64 n = BitVec.ofInt 64 (n : Int)
      rw [BitVec.ofInt_natCast]
    exact i64_eq_of_toInt_eq (congrArg BitVec.toInt hbv)
  rw [heq]
  exact i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hn

private theorem sliceLen_ok {α : Type} (s : OdinSlice α) (hsz : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt s.size) := by
  unfold sliceLen
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]

private theorem sliceGet_ok {α : Type} (s : OdinSlice α) (idx : I64)
    (h0 : 0 ≤ idx.toInt) (hlt : idx.toInt.toNat < s.size) :
    sliceGet s idx = .ok (s[idx.toInt.toNat]'hlt) := by
  unfold sliceGet
  have hnn : ¬ (idx.toInt < 0) := by omega
  simp only [hnn, ↓reduceDIte, hlt]

private theorem sliceSub_tail_ok {α : Type} (s : OdinSlice α) (off : I64)
    (hsz : (s.size : Int) ≤ i64MaxInt)
    (h0 : 0 ≤ off.toInt) (hle : off.toInt.toNat ≤ s.size) :
    sliceSub s off (Int64.ofInt s.size) = .ok (s.extract off.toInt.toNat s.size) := by
  unfold sliceSub
  have hnn : ¬ (off.toInt < 0) := by omega
  have hhi : (Int64.ofInt s.size).toInt = (s.size : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz
  have hgt1 : ¬ (off.toInt > (Int64.ofInt s.size).toInt) := by rw [hhi]; omega
  have hgt2 : ¬ ((Int64.ofInt s.size).toInt.toNat > s.size) := by rw [hhi]; omega
  simp only [hnn, hgt1, hgt2, ↓reduceIte]
  congr 2
  rw [hhi]
  omega

private theorem array_extract_size_tail {α : Type} (s : Array α) (lo : Nat) (hlo : lo ≤ s.size) :
    (s.extract lo s.size).size = s.size - lo := by
  simp [Array.size_extract, Nat.min_eq_left (Nat.le_refl _)]

private theorem sliceLoadU32LE_tail_ok (b : OdinSlice U8) (off : I64)
    (hsz : (b.size : Int) ≤ i64MaxInt)
    (h0 : 0 ≤ off.toInt) (h4 : off.toInt.toNat + 4 ≤ b.size) :
    sliceLoadU32LE (b.extract off.toInt.toNat b.size) (0 : I64) =
      .ok (leU32At b off.toInt.toNat h4) := by
  unfold sliceLoadU32LE
  have h0lt : ¬ ((0 : I64).toInt < 0) := by decide
  have hsz_sub : (b.extract off.toInt.toNat b.size).size = b.size - off.toInt.toNat :=
    array_extract_size_tail b off.toInt.toNat (by omega)
  have hz : (0 : I64).toInt.toNat = 0 := rfl
  have h4sub : (0 : I64).toInt.toNat + 4 ≤ (b.extract off.toInt.toNat b.size).size := by
    rw [hsz_sub, hz]; omega
  simp only [h0lt, ↓reduceIte, h4sub, ↓reduceDIte]
  unfold leU32At
  congr 2
  simp only [hz, Nat.zero_add, Array.getElem_extract, Nat.add_zero]

private theorem sliceLoadU64LE_tail_ok (b : OdinSlice U8) (off : I64)
    (hsz : (b.size : Int) ≤ i64MaxInt)
    (h0 : 0 ≤ off.toInt) (h8 : off.toInt.toNat + 8 ≤ b.size) :
    sliceLoadU64LE (b.extract off.toInt.toNat b.size) (0 : I64) =
      .ok (leU64At b off.toInt.toNat h8) := by
  unfold sliceLoadU64LE
  have h0lt : ¬ ((0 : I64).toInt < 0) := by decide
  have hsz_sub : (b.extract off.toInt.toNat b.size).size = b.size - off.toInt.toNat :=
    array_extract_size_tail b off.toInt.toNat (by omega)
  have hz : (0 : I64).toInt.toNat = 0 := rfl
  have h8sub : (0 : I64).toInt.toNat + 8 ≤ (b.extract off.toInt.toNat b.size).size := by
    rw [hsz_sub, hz]; omega
  simp only [h0lt, ↓reduceIte, h8sub, ↓reduceDIte]
  unfold leU64At
  congr 2
  simp only [hz, Nat.zero_add, Array.getElem_extract, Nat.add_zero]

/-! ### Part 1: `chunk_has_nulls`, `vector_rows`, `vector_kind`, `supported_codec`, `data_page_info` -/

theorem chunk_has_nulls_exact (leaf : Leaf) (meta_ : Column_Meta) :
    chunk_has_nulls leaf meta_ = .ok (chunkHasNullsSpec leaf meta_) := by
  unfold chunk_has_nulls chunkHasNullsSpec
  cases hopt : leaf.optional <;>
    cases hst : meta_.has_stats <;>
    cases hnc : meta_.stats.has_null_count <;>
    cases hz : (meta_.stats.null_count == (0 : I64)) <;>
    simp [bind, pure]

theorem chunk_has_nulls_iff (leaf : Leaf) (meta_ : Column_Meta) :
    chunk_has_nulls leaf meta_ = .ok true ↔
      leaf.optional = true ∧
      ¬ (meta_.has_stats = true ∧ meta_.stats.has_null_count = true ∧ meta_.stats.null_count = 0) := by
  rw [chunk_has_nulls_exact]
  unfold chunkHasNullsSpec
  cases leaf.optional <;>
    cases meta_.has_stats <;>
    cases meta_.stats.has_null_count <;>
    by_cases hz : meta_.stats.null_count = 0 <;>
    simp [hz]

theorem vector_rows_exact (v : Vector)
    (hsz : (vectorRowsSpec v : Int) ≤ i64MaxInt) :
    vector_rows v = .ok (Int64.ofInt (vectorRowsSpec v)) := by
  unfold vector_rows vectorRowsSpec at *
  cases hk : v.kind <;> simp only [hk] at hsz ⊢ <;>
    simp [sliceLen_ok _ hsz, bind, pure]

theorem vector_kind_exact (leaf : Leaf) :
    vector_kind leaf = .ok (vectorKindSpec leaf) := by
  unfold vector_kind vectorKindSpec
  by_cases h5 : leaf.converted == (5 : I32)
  · simp [h5, pure]
  · by_cases h6 : leaf.converted == (6 : I32)
    · simp [h5, h6, pure]
    · by_cases h9 : leaf.converted == (9 : I32)
      · simp [h5, h6, h9, pure]
      · by_cases h10 : leaf.converted == (10 : I32)
        · simp [h5, h6, h9, h10, pure]
        · cases leaf.typ <;> simp [h5, h6, h9, h10, bind, pure]

/-- `vector_kind` never returns `.NULL` for any `Leaf` (dead-code elimination proof for line 85). -/
theorem vector_kind_never_null (leaf : Leaf) :
    vector_kind leaf ≠ .ok eval_Kind.NULL := by
  rw [vector_kind_exact]
  unfold vectorKindSpec
  by_cases h5 : leaf.converted == (5 : I32)
  · simp [h5]
  · by_cases h6 : leaf.converted == (6 : I32)
    · simp [h5, h6]
    · by_cases h910 : (leaf.converted == (9 : I32)) || (leaf.converted == (10 : I32))
      · simp [h5, h6, h910]
      · cases leaf.typ <;> simp [h5, h6, h910]

theorem supported_codec_exact (codec : I32) :
    supported_codec codec = .ok (supportedCodecSpec codec) := by
  rfl

theorem data_page_info_exact (ph : Page_Header) :
    data_page_info ph = .ok (dataPageInfoSpec ph) := by
  unfold data_page_info dataPageInfoSpec
  by_cases h0 : ph.typ == (0 : I32)
  · simp [h0, pure]
  · by_cases h3 : ph.typ == (3 : I32)
    · simp [h0, h3, pure]
    · simp [h0, h3, pure]

/-! ### Part 2: `chunk_span` & `chunk_range` universal overflow-free exactness + fix theorem -/

private theorem chunk_span_tail (start n fileSize : I64) :
    (do
      if ((((start < (0 : I64)) || (n <= (0 : I64))) || (start > fileSize)) || (n > (fileSize - start))) then do
        return ((0 : I64), (0 : I64), false)
      return (start, (start + n), true)) =
    Result.ok (if 0 ≤ start.toInt && 0 < n.toInt && start.toInt ≤ fileSize.toInt && n.toInt ≤ fileSize.toInt - start.toInt then
           (start, Int64.ofInt (start.toInt + n.toInt), true)
         else
           ((0 : I64), (0 : I64), false)) := by
  have hstart_neg : (decide (start < (0 : I64))) = decide (start.toInt < 0) := by
    change decide (start < (0 : I64)) = _
    simp [Int64.lt_iff_toInt_lt]
  have hn_le0 : (decide (n ≤ (0 : I64))) = decide (n.toInt ≤ 0) := by
    simp [Int64.le_iff_toInt_le]
  have hs_gt : (decide (start > fileSize)) = decide (fileSize.toInt < start.toInt) := by
    change decide (fileSize < start) = _
    simp [Int64.lt_iff_toInt_lt]
  by_cases h1 : 0 ≤ start.toInt ∧ 0 < n.toInt ∧ start.toInt ≤ fileSize.toInt
  · rcases h1 with ⟨hs0, hn0, hsfs⟩
    have h1a : ¬ (start < (0 : I64)) := by rw [Int64.lt_iff_toInt_lt]; have : (0 : I64).toInt = 0 := rfl; omega
    have h1b : ¬ (n ≤ (0 : I64)) := by rw [Int64.le_iff_toInt_le]; have : (0 : I64).toInt = 0 := rfl; omega
    have h1c : ¬ (start > fileSize) := by change ¬ (fileSize < start); rw [Int64.lt_iff_toInt_lt]; omega
    have hfs_max := (i64_toInt_bounds fileSize).2
    have hsub : (fileSize - start).toInt = fileSize.toInt - start.toInt :=
      i64_sub_toInt (by unfold i64MinInt; omega) (by omega)
    by_cases h2 : n.toInt ≤ fileSize.toInt - start.toInt
    · have h2f : ¬ (n > fileSize - start) := by
        change ¬ (fileSize - start < n); rw [Int64.lt_iff_toInt_lt, hsub]; omega
      have hcond_ok : (decide (0 ≤ start.toInt) && decide (0 < n.toInt) &&
          decide (start.toInt ≤ fileSize.toInt) && decide (n.toInt ≤ fileSize.toInt - start.toInt)) = true := by
        simp [hs0, hn0, hsfs, h2]
      have hsum_eq : start + n = Int64.ofInt (start.toInt + n.toInt) := by
        apply i64_eq_of_toInt_eq
        rw [i64_add_toInt (by unfold i64MinInt; omega) (by omega),
            i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)]
      simp only [h1a, h1b, h1c, h2f, hcond_ok, decide_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, bind, pure, hsum_eq]
    · have h2t : n > fileSize - start := by
        change fileSize - start < n; rw [Int64.lt_iff_toInt_lt, hsub]; omega
      have hcond_no : (decide (0 ≤ start.toInt) && decide (0 < n.toInt) &&
          decide (start.toInt ≤ fileSize.toInt) && decide (n.toInt ≤ fileSize.toInt - start.toInt)) = false := by
        simp [h2]
      simp only [h1a, h1b, h1c, h2t, hcond_no, decide_true, decide_false, Bool.or_true, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, bind, pure]
  · have hbad_i : (decide (start < (0 : I64)) || decide (n ≤ (0 : I64)) || decide (start > fileSize)) = true := by
      rw [hstart_neg, hn_le0, hs_gt]
      by_cases ha : start.toInt < 0
      · simp [ha]
      · by_cases hb : n.toInt ≤ 0
        · simp [hb]
        · have hc : fileSize.toInt < start.toInt := by omega
          simp [hc]
    have hcond_no : (decide (0 ≤ start.toInt) && decide (0 < n.toInt) &&
        decide (start.toInt ≤ fileSize.toInt) && decide (n.toInt ≤ fileSize.toInt - start.toInt)) = false := by
      by_cases ha : 0 ≤ start.toInt
      · by_cases hb : 0 < n.toInt
        · have hc : ¬ (start.toInt ≤ fileSize.toInt) := fun h => h1 ⟨ha, hb, h⟩
          simp [hc]
        · simp [hb]
      · simp [ha]
    simp only [hbad_i, Bool.true_or, hcond_no, Bool.false_eq_true, ↓reduceIte, bind, pure]

/-- Universal overflow-free exactness of `batch.odin:chunk_span` for ALL `Column_Meta` and `fileSize : I64`. -/
theorem chunk_span_exact_all (meta_ : Column_Meta) (fileSize : I64) :
    chunk_span meta_ fileSize =
      .ok (Int64.ofInt (chunkSpanSpec meta_ fileSize.toInt).1,
           Int64.ofInt (chunkSpanSpec meta_ fileSize.toInt).2.1,
           (chunkSpanSpec meta_ fileSize.toInt).2.2) := by
  unfold chunk_span chunkSpanSpec chunkSpanStart
  have hd_pos : (meta_.dictionary_page_offset > (0 : I64)) ↔ 0 < meta_.dictionary_page_offset.toInt := by
    change (0 : I64) < meta_.dictionary_page_offset ↔ _
    rw [Int64.lt_iff_toInt_lt]; rfl
  have hd_lt : (meta_.dictionary_page_offset < meta_.data_page_offset) ↔
      meta_.dictionary_page_offset.toInt < meta_.data_page_offset.toInt :=
    Int64.lt_iff_toInt_lt
  by_cases hcond : 0 < meta_.dictionary_page_offset.toInt ∧
      meta_.dictionary_page_offset.toInt < meta_.data_page_offset.toInt
  · have hcondB : (decide (meta_.dictionary_page_offset > (0 : I64)) &&
        decide (meta_.dictionary_page_offset < meta_.data_page_offset)) = true := by
      simp [hd_pos, hd_lt, hcond]
    have hcondSpec : (decide (0 < meta_.dictionary_page_offset.toInt) &&
        decide (meta_.dictionary_page_offset.toInt < meta_.data_page_offset.toInt)) = true := by
      simp [hcond]
    simp only [hcondSpec, hcondB, ↓reduceIte]
    rw [chunk_span_tail meta_.dictionary_page_offset meta_.total_compressed fileSize]
    have hs_eq : meta_.dictionary_page_offset = Int64.ofInt meta_.dictionary_page_offset.toInt :=
      i64_eq_of_toInt_eq (i64_toInt_ofInt_eq (i64_toInt_bounds _).1 (i64_toInt_bounds _).2).symm
    cases (decide (0 ≤ meta_.dictionary_page_offset.toInt) && decide (0 < meta_.total_compressed.toInt) &&
           decide (meta_.dictionary_page_offset.toInt ≤ fileSize.toInt) &&
           decide (meta_.total_compressed.toInt ≤ fileSize.toInt - meta_.dictionary_page_offset.toInt))
    · rfl
    · simp only [↓reduceIte, ← hs_eq]
  · have hcondB : (decide (meta_.dictionary_page_offset > (0 : I64)) &&
        decide (meta_.dictionary_page_offset < meta_.data_page_offset)) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases h1 : 0 < meta_.dictionary_page_offset.toInt
      · right; have h2 : ¬ (meta_.dictionary_page_offset.toInt < meta_.data_page_offset.toInt) := fun h => hcond ⟨h1, h⟩
        simp [hd_lt, h2]
      · left; simp [hd_pos, h1]
    have hcondSpec : (decide (0 < meta_.dictionary_page_offset.toInt) &&
        decide (meta_.dictionary_page_offset.toInt < meta_.data_page_offset.toInt)) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases h1 : 0 < meta_.dictionary_page_offset.toInt
      · right; have h2 : ¬ (meta_.dictionary_page_offset.toInt < meta_.data_page_offset.toInt) := fun h => hcond ⟨h1, h⟩
        simp [h2]
      · left; simp [h1]
    simp only [hcondSpec, hcondB, Bool.false_eq_true, ↓reduceIte]
    rw [chunk_span_tail meta_.data_page_offset meta_.total_compressed fileSize]
    have hs_eq : meta_.data_page_offset = Int64.ofInt meta_.data_page_offset.toInt :=
      i64_eq_of_toInt_eq (i64_toInt_ofInt_eq (i64_toInt_bounds _).1 (i64_toInt_bounds _).2).symm
    cases (decide (0 ≤ meta_.data_page_offset.toInt) && decide (0 < meta_.total_compressed.toInt) &&
           decide (meta_.data_page_offset.toInt ≤ fileSize.toInt) &&
           decide (meta_.total_compressed.toInt ≤ fileSize.toInt - meta_.data_page_offset.toInt))
    · rfl
    · simp only [↓reduceIte, ← hs_eq]

/-- Universal overflow-free exactness of `batch.odin:chunk_range` for ALL `data` and `Column_Meta`. -/
theorem chunk_range_exact_all (data : OdinSlice U8) (meta_ : Column_Meta)
    (hsz : (data.size : Int) ≤ i64MaxInt) :
    chunk_range data meta_ =
      .ok (Int64.ofInt (chunkSpanSpec meta_ data.size).1,
           Int64.ofInt (chunkSpanSpec meta_ data.size).2.1,
           (chunkSpanSpec meta_ data.size).2.2) := by
  unfold chunk_range
  rw [sliceLen_ok data hsz]
  simp only [bind, pure]
  have hfs : (Int64.ofInt data.size).toInt = (data.size : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz
  rw [chunk_span_exact_all meta_ (Int64.ofInt data.size), hfs]

/-- Machine-checked fix theorem for patched `batch.odin:chunk_span`:
    overflowing spans (`start = i64Max, n = 1, file_size = 100`) are cleanly rejected as `(0, 0, false)`,
    and every `ok = true` span universally satisfies `0 ≤ start < end ≤ file_size`. -/
theorem chunk_span_signed_overflow_fixed :
    (let meta_ : Column_Meta := {
      data_page_offset := Int64.ofInt i64MaxInt,
      total_compressed := (1 : I64)
    }
    chunk_span meta_ (100 : I64) = .ok ((0 : I64), (0 : I64), false)) ∧
    (∀ (meta_ : Column_Meta) (fileSize s e : I64),
      chunk_span meta_ fileSize = .ok (s, e, true) →
      0 ≤ s.toInt ∧ s.toInt < e.toInt ∧ e.toInt ≤ fileSize.toInt) := by
  refine ⟨by unfold chunk_span; decide, ?_⟩
  intro meta_ fileSize s e hok
  rw [chunk_span_exact_all meta_ fileSize] at hok
  have hp := Result.ok.inj hok
  unfold chunkSpanSpec at hp
  dsimp only at hp
  by_cases h : (decide (0 ≤ chunkSpanStart meta_) && decide (0 < meta_.total_compressed.toInt) &&
      decide (chunkSpanStart meta_ ≤ fileSize.toInt) &&
      decide (meta_.total_compressed.toInt ≤ fileSize.toInt - chunkSpanStart meta_)) = true
  · simp only [h, ↓reduceIte] at hp
    have h1 : 0 ≤ chunkSpanStart meta_ := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1
    have h2 : 0 < meta_.total_compressed.toInt := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).2
    have h3 : chunkSpanStart meta_ ≤ fileSize.toInt := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2
    have h4 : meta_.total_compressed.toInt ≤ fileSize.toInt - chunkSpanStart meta_ := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    have hfs_max := (i64_toInt_bounds fileSize).2
    have hs_eq : s = Int64.ofInt (chunkSpanStart meta_) := (Prod.mk.inj hp).1.symm
    have he_eq : e = Int64.ofInt (chunkSpanStart meta_ + meta_.total_compressed.toInt) := (Prod.mk.inj (Prod.mk.inj hp).2).1.symm
    rw [hs_eq, he_eq,
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega),
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)]
    omega
  · have hf : (decide (0 ≤ chunkSpanStart meta_) && decide (0 < meta_.total_compressed.toInt) &&
        decide (chunkSpanStart meta_ ≤ fileSize.toInt) &&
        decide (meta_.total_compressed.toInt ≤ fileSize.toInt - chunkSpanStart meta_)) = false :=
      Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hp
    cases (Prod.mk.inj (Prod.mk.inj hp).2).2

/-! ### Part 3: Parquet PLAIN fixed-width little-endian decoders (`u32le`, `i32le`, `u64le`, `i64le`) -/

theorem u32le_exact (b : OdinSlice U8) (off : I64)
    (hsz : (b.size : Int) ≤ i64MaxInt)
    (h0 : 0 ≤ off.toInt) (h4 : off.toInt.toNat + 4 ≤ b.size) :
    u32le b off = .ok (leU32At b off.toInt.toNat h4) := by
  unfold u32le
  rw [sliceLen_ok b hsz]
  simp only [bind, pure]
  rw [sliceSub_tail_ok b off hsz h0 (by omega)]
  exact sliceLoadU32LE_tail_ok b off hsz h0 h4

theorem i32le_exact (b : OdinSlice U8) (off : I64)
    (hsz : (b.size : Int) ≤ i64MaxInt)
    (h0 : 0 ≤ off.toInt) (h4 : off.toInt.toNat + 4 ≤ b.size) :
    i32le b off = .ok (u32ToI32 (leU32At b off.toInt.toNat h4)) := by
  unfold i32le
  rw [sliceLen_ok b hsz]
  simp only [bind, pure]
  rw [sliceSub_tail_ok b off hsz h0 (by omega)]
  simp only [bind, pure]
  rw [sliceLoadU32LE_tail_ok b off hsz h0 h4]

theorem u64le_exact (b : OdinSlice U8) (off : I64)
    (hsz : (b.size : Int) ≤ i64MaxInt)
    (h0 : 0 ≤ off.toInt) (h8 : off.toInt.toNat + 8 ≤ b.size) :
    u64le b off = .ok (leU64At b off.toInt.toNat h8) := by
  unfold u64le
  rw [sliceLen_ok b hsz]
  simp only [bind, pure]
  rw [sliceSub_tail_ok b off hsz h0 (by omega)]
  exact sliceLoadU64LE_tail_ok b off hsz h0 h8

theorem i64le_exact (b : OdinSlice U8) (off : I64)
    (hsz : (b.size : Int) ≤ i64MaxInt)
    (h0 : 0 ≤ off.toInt) (h8 : off.toInt.toNat + 8 ≤ b.size) :
    i64le b off = .ok (u64ToI64 (leU64At b off.toInt.toNat h8)) := by
  unfold i64le
  rw [sliceLen_ok b hsz]
  simp only [bind, pure]
  rw [sliceSub_tail_ok b off hsz h0 (by omega)]
  simp only [bind, pure]
  rw [sliceLoadU64LE_tail_ok b off hsz h0 h8]

theorem u32le_rejects_truncated_and_negative (b : OdinSlice U8) (off : I64)
    (hsz : (b.size : Int) ≤ i64MaxInt)
    (hbad : off.toInt < 0 ∨ b.size < off.toInt.toNat + 4) :
    ∃ msg : String, u32le b off = .ub msg := by
  unfold u32le
  rw [sliceLen_ok b hsz]
  simp only [bind, pure]
  rcases hbad with hneg | hshort
  · unfold sliceSub
    simp only [hneg, ↓reduceIte]
    exact ⟨_, rfl⟩
  · by_cases hneg : off.toInt < 0
    · unfold sliceSub; simp only [hneg, ↓reduceIte]; exact ⟨_, rfl⟩
    · by_cases hgt : off.toInt.toNat > b.size
      · unfold sliceSub
        have hhi : (Int64.ofInt b.size).toInt = (b.size : Int) :=
          i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz
        have h1 : off.toInt > (Int64.ofInt b.size).toInt := by rw [hhi]; omega
        simp only [hneg, h1, ↓reduceIte]
        exact ⟨_, rfl⟩
      · rw [sliceSub_tail_ok b off hsz (by omega) (by omega)]
        unfold sliceLoadU32LE
        have h0lt : ¬ ((0 : I64).toInt < 0) := by decide
        have hsz_sub : (b.extract off.toInt.toNat b.size).size = b.size - off.toInt.toNat :=
          array_extract_size_tail b off.toInt.toNat (by omega)
        have h4no : ¬ ((0 : I64).toInt.toNat + 4 ≤ (b.extract off.toInt.toNat b.size).size) := by
          rw [hsz_sub]; have : (0 : I64).toInt.toNat = 0 := rfl; omega
        simp only [h0lt, ↓reduceIte, h4no, ↓reduceDIte]
        exact ⟨_, rfl⟩

theorem u64le_rejects_truncated_and_negative (b : OdinSlice U8) (off : I64)
    (hsz : (b.size : Int) ≤ i64MaxInt)
    (hbad : off.toInt < 0 ∨ b.size < off.toInt.toNat + 8) :
    ∃ msg : String, u64le b off = .ub msg := by
  unfold u64le
  rw [sliceLen_ok b hsz]
  simp only [bind, pure]
  rcases hbad with hneg | hshort
  · unfold sliceSub
    simp only [hneg, ↓reduceIte]
    exact ⟨_, rfl⟩
  · by_cases hneg : off.toInt < 0
    · unfold sliceSub; simp only [hneg, ↓reduceIte]; exact ⟨_, rfl⟩
    · by_cases hgt : off.toInt.toNat > b.size
      · unfold sliceSub
        have hhi : (Int64.ofInt b.size).toInt = (b.size : Int) :=
          i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz
        have h1 : off.toInt > (Int64.ofInt b.size).toInt := by rw [hhi]; omega
        simp only [hneg, h1, ↓reduceIte]
        exact ⟨_, rfl⟩
      · rw [sliceSub_tail_ok b off hsz (by omega) (by omega)]
        unfold sliceLoadU64LE
        have h0lt : ¬ ((0 : I64).toInt < 0) := by decide
        have hsz_sub : (b.extract off.toInt.toNat b.size).size = b.size - off.toInt.toNat :=
          array_extract_size_tail b off.toInt.toNat (by omega)
        have h8no : ¬ ((0 : I64).toInt.toNat + 8 ≤ (b.extract off.toInt.toNat b.size).size) := by
          rw [hsz_sub]; have : (0 : I64).toInt.toNat = 0 := rfl; omega
        simp only [h0lt, ↓reduceIte, h8no, ↓reduceDIte]
        exact ⟨_, rfl⟩

/-! ### Part 4: `big_endian_i128` exactness + universal 16-byte negative shift UB bug -/

private theorem list_drop_eq_cons_of_lt {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    xs.drop i = xs[i] :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a tl ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih j (by simpa using h)

private theorem nat_or_two_pow_mul_add (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_mul_two_pow]
  have hcomm : a * 2 ^ k = 2 ^ k * a := Nat.mul_comm a (2 ^ k)
  rw [hcomm, Nat.testBit_two_pow_mul_add a hb i]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by omega
    simp [hi, hge]
  · have hge : k ≤ i := by omega
    have hb0 : Nat.testBit b i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge))
    simp [hi, hge, hb0]

private theorem pow2_120_mul_256 : 2 ^ 120 * 256 = 2 ^ 128 := by
  have : (256 : Nat) = 2 ^ 8 := rfl
  rw [this, ← Nat.pow_add]

private theorem pow2_120_lt_128 : 2 ^ 120 < 2 ^ 128 :=
  Nat.pow_lt_pow_right (by omega) (by omega)

private theorem nat_lt_pow2_128_of_le_256 {n : Nat} (hn : n ≤ 256) : n < 2 ^ 128 := by
  have h1 : 256 = 2 ^ 8 := rfl
  have h2 : 2 ^ 8 < 2 ^ 128 := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

private theorem i128_ofNat_toInt_small {n : Nat} (hn : n ≤ 256) :
    (I128.ofNat n).toInt = (n : Int) := by
  unfold I128.ofNat I128.toInt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have h1 : n < 2 ^ 128 := nat_lt_pow2_128_of_le_256 hn
  have h2 : 2 * n < 2 ^ 128 := by
    have : 512 = 2 ^ 9 := rfl
    have : 2 ^ 9 < 2 ^ 128 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  rw [Nat.mod_eq_of_lt h1]
  simp only [h2, ↓reduceIte]

private theorem i128_shl8_or_u8 (acc : Nat) (byte : U8) (hacc : acc < 2 ^ 120) :
    (do
      let s ← i128Shl (I128.ofNat acc) (8 : I128)
      pure (s ||| u8ToI128 byte)) = .ok (I128.ofNat (acc * 256 + byte.toNat)) := by
  unfold i128Shl
  have h8t : (8 : I128).toInt = 8 := i128_ofNat_toInt_small (n := 8) (by decide)
  have h8 : (decide ((8 : I128).toInt < 0) || decide ((8 : I128).toInt ≥ 128)) = false := by
    rw [h8t]; decide
  have h8n : (8 : I128).toInt.toNat = 8 := by rw [h8t]; rfl
  simp only [h8, Bool.false_eq_true, ↓reduceIte, h8n, bind, pure]
  congr 1
  change I128.mk ((BitVec.ofNat 128 acc <<< 8) ||| BitVec.ofNat 128 byte.toNat) =
    I128.mk (BitVec.ofNat 128 (acc * 256 + byte.toNat))
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hpow128 : 2 ^ 120 * 256 = 2 ^ 128 := pow2_120_mul_256
  have hacc128 : acc < 2 ^ 128 := Nat.lt_trans hacc pow2_120_lt_128
  have hmul_le : (acc + 1) * 256 ≤ 2 ^ 128 := by
    rw [← hpow128]
    exact Nat.mul_le_mul_right 256 hacc
  have hbyte_lt : byte.toNat < 256 := byte.toNat_lt
  have hsum_lt : acc * 256 + byte.toNat < 2 ^ 128 := by
    have hadd : acc * 256 + 256 = (acc + 1) * 256 := by rw [Nat.add_mul, Nat.one_mul]
    rw [← hadd] at hmul_le
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hbyte_lt (acc * 256)) hmul_le
  have hmul_lt : acc * 256 < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum_lt
  have hbyte_128 : byte.toNat < 2 ^ 128 := nat_lt_pow2_128_of_le_256 (Nat.le_of_lt hbyte_lt)
  have hshl_nat : (BitVec.ofNat 128 acc <<< 8).toNat = acc * 256 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc128,
      Nat.shiftLeft_eq]
    change acc * 256 % 2 ^ 128 = acc * 256
    exact Nat.mod_eq_of_lt hmul_lt
  rw [BitVec.toNat_or, hshl_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbyte_128,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt]
  exact nat_or_two_pow_mul_add acc byte.toNat 8 hbyte_lt

private theorem big_endian_loop (b : OdinSlice U8) (idx : Nat) (acc : Nat)
    (hlen : b.size ≤ 16) (hacc : acc < 2 ^ (8 * idx)) :
    sliceLoopAux (ρ := I128 × OdinBool) b idx (I128.ofNat acc)
      (fun (byte : U8) (__idx_55 : I64) (__bst_56 : I128) => do
        let mut v : I128 := __bst_56
        let __asgn_57 : I128 := (((← i128Shl v (8 : I128))) ||| (u8ToI128 byte))
        v := __asgn_57
        return LoopStep.cont v) =
    .ok (.done (I128.ofNat ((b.toList.drop idx).foldl (fun a byte => a * 256 + byte.toNat) acc))) := by
  unfold sliceLoopAux
  split
  · rename_i hlt
    have hdrop : b.toList.drop idx = b[idx] :: b.toList.drop (idx + 1) := by
      have h1 := list_drop_eq_cons_of_lt b.toList idx (by simpa using hlt)
      rw [Array.getElem_toList] at h1
      exact h1
    rw [hdrop, List.foldl_cons]
    have hpow_le : 2 ^ (8 * idx) ≤ 2 ^ 120 := Nat.pow_le_pow_right (by omega) (by omega)
    have hstep := i128_shl8_or_u8 acc b[idx] (Nat.lt_of_lt_of_le hacc hpow_le)
    have hstep' : (do
        let mut v : I128 := I128.ofNat acc
        let __asgn_57 : I128 := (((← i128Shl v (8 : I128))) ||| (u8ToI128 b[idx]))
        v := __asgn_57
        return LoopStep.cont (ρ := I128 × OdinBool) v) =
      .ok (LoopStep.cont (I128.ofNat (acc * 256 + b[idx].toNat))) := by
      unfold i128Shl at hstep ⊢
      have h8t : (8 : I128).toInt = 8 := i128_ofNat_toInt_small (n := 8) (by decide)
      have h8 : (decide ((8 : I128).toInt < 0) || decide ((8 : I128).toInt ≥ 128)) = false := by
        rw [h8t]; decide
      simp only [h8, Bool.false_eq_true, ↓reduceIte, bind, pure] at hstep ⊢
      injection hstep with heq
      exact congrArg (fun x => Result.ok (LoopStep.cont x)) heq
    rw [hstep']
    simp only [bind, pure]
    have hnext_lt : acc * 256 + b[idx].toNat < 2 ^ (8 * (idx + 1)) := by
      have hb := b[idx].toNat_lt
      have hpow : 2 ^ (8 * (idx + 1)) = 2 ^ (8 * idx) * 256 := by
        rw [show 8 * (idx + 1) = 8 * idx + 8 by omega, Nat.pow_add]
      rw [hpow]
      have hle : (acc + 1) * 256 ≤ 2 ^ (8 * idx) * 256 := Nat.mul_le_mul_right 256 hacc
      have hadd : acc * 256 + 256 = (acc + 1) * 256 := by rw [Nat.add_mul, Nat.one_mul]
      rw [← hadd] at hle
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb (acc * 256)) hle
    exact big_endian_loop b (idx + 1) (acc * 256 + b[idx].toNat) hlen hnext_lt
  · rename_i hge
    have hnil : b.toList.drop idx = [] := by
      rw [List.drop_eq_nil_iff]; exact Nat.le_of_not_lt (by rw [Array.length_toList]; exact hge)
    rw [hnil]
    rfl
termination_by b.size - idx

theorem big_endian_i128_rejects_empty_and_overlong (b : OdinSlice U8)
    (hsz : (b.size : Int) ≤ i64MaxInt)
    (hbad : b.size = 0 ∨ 16 < b.size) :
    big_endian_i128 b = .ok ((0 : I128), false) := by
  unfold big_endian_i128
  rw [sliceLen_ok b hsz]
  have hlen_toInt : (Int64.ofInt b.size).toInt = (b.size : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz
  rcases hbad with hz | hgt
  · have heq : (Int64.ofInt b.size == (0 : I64)) = true := by
      rw [beq_iff_eq]; apply i64_eq_of_toInt_eq; rw [hlen_toInt, hz]; rfl
    simp [heq, bind, pure]
  · have hne : (Int64.ofInt b.size == (0 : I64)) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := congrArg Int64.toInt h; rw [hlen_toInt] at this; have : (0 : I64).toInt = 0 := rfl; omega
    have hgt16 : Int64.ofInt b.size > (16 : I64) := by
      change (16 : I64) < Int64.ofInt b.size
      rw [Int64.lt_iff_toInt_lt, hlen_toInt]; have : (16 : I64).toInt = 16 := rfl; omega
    simp [hne, hgt16, bind, pure]

/-- Universal exact big-endian signed two's-complement `i128` decoding spec on ALL valid widths
    `1 ≤ b.size ≤ 16` (both positive and negative, including all 16-byte negative decimals!). -/
theorem big_endian_i128_exact_all (b : OdinSlice U8)
    (hpos : 0 < b.size) (hle16 : b.size ≤ 16) :
    big_endian_i128 b = .ok (I128.ofInt (beSignedInt b.toList), true) := by
  unfold big_endian_i128
  have hsz : (b.size : Int) ≤ i64MaxInt := by unfold i64MaxInt; omega
  rw [sliceLen_ok b hsz]
  have hlen_toInt : (Int64.ofInt b.size).toInt = (b.size : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz
  have hne0 : (Int64.ofInt b.size == (0 : I64)) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg Int64.toInt h; rw [hlen_toInt] at this; have : (0 : I64).toInt = 0 := rfl; omega
  have hngt16 : ¬ (Int64.ofInt b.size > (16 : I64)) := by
    change ¬ ((16 : I64) < Int64.ofInt b.size)
    rw [Int64.lt_iff_toInt_lt, hlen_toInt]; have : (16 : I64).toInt = 16 := rfl; omega
  have hgt_max : ¬ ((b.size : Int) > i64MaxInt) := by omega
  have hloop : sliceLoop (ρ := I128 × OdinBool) b (0 : I128)
      (fun (byte : U8) (__idx_55 : I64) (__bst_56 : I128) => do
        let mut v : I128 := __bst_56
        let __asgn_57 : I128 := (((← i128Shl v (8 : I128))) ||| (u8ToI128 byte))
        v := __asgn_57
        return LoopStep.cont v) =
      .ok (.done (I128.ofNat (b.toList.foldl (fun a byte => a * 256 + byte.toNat) 0))) := by
    unfold sliceLoop
    simp only [hgt_max, ↓reduceIte]
    exact big_endian_loop b 0 0 hle16 (by decide)
  dsimp only
  rw [hloop]
  have hcons : ∃ tl, b.toList = b[0]'(by omega) :: tl := by
    cases htl : b.toList with
    | nil =>
      have : b.size = 0 := by simpa [Array.length_toList] using congrArg List.length htl
      omega
    | cons a rest =>
      refine ⟨rest, ?_⟩
      have ha : a = b[0]'(by omega) := by
        have h0' : b.toList[0]'(by simp; omega) = b[0]'(by omega) := rfl
        simp [htl] at h0'
        exact h0'
      rw [ha]
  rcases hcons with ⟨tl, hbl⟩
  have hbe_eq : beUnsignedNat b.toList = b.toList.foldl (fun a byte => a * 256 + byte.toNat) 0 := by
    rw [hbl]; rfl
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, hngt16, decide_false, bind, pure]
  by_cases hlt16 : b.size < 16
  · have hlt16_i : Int64.ofInt b.size < (16 : I64) := by
      rw [Int64.lt_iff_toInt_lt, hlen_toInt]; have : (16 : I64).toInt = 16 := rfl; omega
    have hget0 : sliceGet b (0 : I64) = .ok (b[0]'(by omega)) :=
      sliceGet_ok b (0 : I64) (by decide) (by have : (0 : I64).toInt = 0 := rfl; omega)
    simp only [hlt16_i, ↓reduceIte, hget0, bind, pure]
    by_cases hsign : (b[0]'(by omega) &&& (128 : U8)) = (0 : U8)
    · have hne : ((b[0]'(by omega) &&& (128 : U8)) != (0 : U8)) = false := by rw [hsign]; simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      congr 2
      unfold beSignedInt
      rw [hbl]
      simp only [show (0x80 : U8) = (128 : U8) from rfl, hne, Bool.false_eq_true, ↓reduceIte]
      rw [← hbl, hbe_eq]
      rfl
    · have hne : ((b[0]'(by omega) &&& (128 : U8)) != (0 : U8)) = true := by
        rw [bne_iff_ne]; exact hsign
      simp only [hne, ↓reduceIte]
      have h8len_i64 : ((8 : I64) * Int64.ofInt b.size).toInt = (8 * b.size : Int) := by
        rw [Int64.toInt_mul, hlen_toInt]
        have h8i : (8 : I64).toInt = 8 := rfl
        rw [h8i, Int.bmod_eq_of_le] <;> omega
      have h8len_u64 : (i64ToU64 ((8 : I64) * Int64.ofInt b.size)).toNat = 8 * b.size := by
        change ((8 : I64) * Int64.ofInt b.size).toBitVec.toNat = 8 * b.size
        have hti : ((8 : I64) * Int64.ofInt b.size).toBitVec.toInt = (8 * b.size : Int) := h8len_i64
        have hlt := ((8 : I64) * Int64.ofInt b.size).toBitVec.toInt_eq_toNat_cond
        omega
      have h8len_i128 : (u64ToI128 (i64ToU64 ((8 : I64) * Int64.ofInt b.size))).toInt = (8 * b.size : Int) := by
        unfold u64ToI128
        rw [h8len_u64]
        exact i128_ofNat_toInt_small (by omega)
      have hshl : i128Shl (1 : I128) (u64ToI128 (i64ToU64 ((8 : I64) * Int64.ofInt b.size))) =
          .ok (I128.ofNat (2 ^ (8 * b.size))) := by
        unfold i128Shl
        rw [h8len_i128]
        have hcond : (decide ((8 * b.size : Int) < 0) || decide ((8 * b.size : Int) ≥ 128)) = false := by
          have h1 : ¬ ((8 * b.size : Int) < 0) := by omega
          have h2 : ¬ ((8 * b.size : Int) ≥ 128) := by omega
          simp [h1, h2]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        congr 1
        change I128.mk (BitVec.ofNat 128 1 <<< (8 * b.size : Int).toNat) =
          I128.mk (BitVec.ofNat 128 (2 ^ (8 * b.size)))
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have htn : (8 * b.size : Int).toNat = 8 * b.size := by omega
        have h1lt : 1 < 2 ^ 128 := nat_lt_pow2_128_of_le_256 (by omega)
        rw [htn, Nat.mod_eq_of_lt h1lt, Nat.shiftLeft_eq, Nat.one_mul]
      rw [hshl]
      apply congrArg (fun x => Result.ok (x, true))
      unfold beSignedInt
      rw [hbl]
      simp only [show (0x80 : U8) = (128 : U8) from rfl, hne, ↓reduceIte]
      rw [← hbl, hbe_eq, Array.length_toList]
      change I128.mk (BitVec.ofNat 128 (b.toList.foldl (fun a byte => a * 256 + byte.toNat) 0) -
          BitVec.ofNat 128 (2 ^ (8 * b.size))) =
        I128.mk (BitVec.ofInt 128
          (((b.toList.foldl (fun a byte => a * 256 + byte.toNat) 0 : Nat) : Int) - ((2 ^ (8 * b.size) : Nat) : Int)))
      congr 1
      rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
        BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
  · have h16 : b.size = 16 := by omega
    have hnlt16_i : ¬ (Int64.ofInt b.size < (16 : I64)) := by
      rw [Int64.lt_iff_toInt_lt, hlen_toInt]; have : (16 : I64).toInt = 16 := rfl; omega
    simp only [hnlt16_i, ↓reduceIte, Bool.false_eq_true]
    apply congrArg (fun x => Result.ok (x, true))
    unfold beSignedInt
    rw [hbl]
    by_cases hsign : (b[0]'(by omega) &&& (128 : U8)) = (0 : U8)
    · have hne : ((b[0]'(by omega) &&& (0x80 : U8)) != (0 : U8)) = false := by
        change ((b[0]'(by omega) &&& (128 : U8)) != (0 : U8)) = false; rw [hsign]; simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [← hbl, hbe_eq]; rfl
    · have hne : ((b[0]'(by omega) &&& (0x80 : U8)) != (0 : U8)) = true := by
        change ((b[0]'(by omega) &&& (128 : U8)) != (0 : U8)) = true; rw [bne_iff_ne]; exact hsign
      simp only [hne, ↓reduceIte]
      rw [← hbl, hbe_eq, Array.length_toList, h16]
      change I128.mk (BitVec.ofNat 128 (b.toList.foldl (fun a byte => a * 256 + byte.toNat) 0)) =
        I128.mk (BitVec.ofInt 128
          (((b.toList.foldl (fun a byte => a * 256 + byte.toNat) 0 : Nat) : Int) - ((2 ^ (8 * 16) : Nat) : Int)))
      congr 1
      rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
        BitVec.ofInt_natCast, BitVec.ofInt_natCast]
      have hpow0 : BitVec.ofNat 128 (2 ^ (8 * 16)) = (0 : BitVec 128) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat]
        change (2 ^ 128) % 2 ^ 128 = 0
        exact Nat.mod_self _
      rw [hpow0]
      simp

/-- Machine-checked fix theorem for patched `parquet.odin:big_endian_i128`:
    for EVERY 16-byte negative decimal, `big_endian_i128` now succeeds with zero shift-UB and returns
    the exact two's-complement `i128` value (verified universally + concrete `-1` and `i128Min` witnesses). -/
theorem big_endian_i128_16byte_negative_fixed :
    (∀ b : OdinSlice U8, b.size = 16 →
      big_endian_i128 b = .ok (I128.ofInt (beSignedInt b.toList), true)) ∧
    big_endian_i128 #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = .ok (I128.ofInt (-1), true) ∧
    big_endian_i128 #[0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] = .ok (I128.ofInt (-(2 ^ 127 : Int)), true) := by
  refine ⟨fun b h16 => big_endian_i128_exact_all b (by omega) (by omega), ?_, ?_⟩
  · rw [big_endian_i128_exact_all _ (by decide) (by decide)]; decide +kernel
  · rw [big_endian_i128_exact_all _ (by decide) (by decide)]; decide +kernel

/-! ### Part 5: `scan_plain_strs` universal UB-freedom, exactness, & fix theorem -/

private def scanPlainStrsBody (page : OdinSlice U8) :
    I64 → (I64 × OdinBool × I64) → Result (LoopStep (I64 × OdinBool × I64) (I64 × OdinBool)) :=
  fun (__idx_8 : I64) (__bst_9 : I64 × OdinBool × I64) => do
    let (__bst_9_end_, __bst_9_ok, __bst_9_p) := __bst_9
    let mut end_ : I64 := __bst_9_end_
    let mut ok : OdinBool := __bst_9_ok
    let mut p : I64 := __bst_9_p
    if (((← sliceLen page) - p) < (4 : I64)) then do
      return LoopStep.ret ((0 : I64), false)
    let __init_10 : I64 := (u32ToI64 (← u32le page p))
    let mut slen : I64 := __init_10
    let __asgn_11 : I64 := (4 : I64)
    let __upd_12 : I64 := (p + __asgn_11)
    p := __upd_12
    if (← (if (slen < (0 : I64)) then pure true else (do pure (slen > ((← sliceLen page) - p))))) then do
      return LoopStep.ret ((0 : I64), false)
    let __asgn_13 : I64 := slen
    let __upd_14 : I64 := (p + __asgn_13)
    p := __upd_14
    return LoopStep.cont (end_, ok, p)

private theorem scan_plain_strs_step_hdr_trunc (page : OdinSlice U8)
    (hsz : (page.size : Int) ≤ i64MaxInt)
    (idxI : I64) (e0 : I64) (ok0 : OdinBool) (pos : Nat) (hpos : pos ≤ page.size)
    (h4 : ¬ (pos + 4 ≤ page.size)) :
    scanPlainStrsBody page idxI (e0, ok0, Int64.ofInt pos) =
      .ok (LoopStep.ret ((0 : I64), false)) := by
  unfold scanPlainStrsBody
  have hlen := sliceLen_ok page hsz
  have hpos_toInt : (Int64.ofInt pos).toInt = (pos : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)
  have hlen_toInt : (Int64.ofInt page.size).toInt = (page.size : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz
  have hrem_toInt : (Int64.ofInt page.size - Int64.ofInt pos).toInt = (page.size : Int) - (pos : Int) := by
    rw [i64_sub_toInt, hlen_toInt, hpos_toInt]
    · unfold i64MinInt; rw [hlen_toInt, hpos_toInt]; omega
    · rw [hlen_toInt, hpos_toInt]; omega
  have hlt4 : Int64.ofInt page.size - Int64.ofInt pos < (4 : I64) := by
    rw [Int64.lt_iff_toInt_lt, hrem_toInt]; have : (4 : I64).toInt = 4 := rfl; omega
  dsimp only
  simp only [hlen, hlt4, ↓reduceIte, bind, pure]

private theorem scan_plain_strs_step_of_u32_cont (page : OdinSlice U8)
    (hsz : (page.size : Int) ≤ i64MaxInt)
    (idxI : I64) (e0 : I64) (ok0 : OdinBool) (pos : Nat) (hpos : pos ≤ page.size)
    (h4 : pos + 4 ≤ page.size) (slU : U32)
    (hu32 : u32le page (Int64.ofInt pos) = .ok slU)
    (hfit : pos + 4 + slU.toNat ≤ page.size) :
    scanPlainStrsBody page idxI (e0, ok0, Int64.ofInt pos) =
      .ok (LoopStep.cont (e0, ok0, Int64.ofInt ((pos + 4 + slU.toNat : Nat) : Int))) := by
  unfold scanPlainStrsBody
  have hlen := sliceLen_ok page hsz
  have hpos_toInt : (Int64.ofInt pos).toInt = (pos : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)
  have hlen_toInt : (Int64.ofInt page.size).toInt = (page.size : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz
  have hrem_toInt : (Int64.ofInt page.size - Int64.ofInt pos).toInt = (page.size : Int) - (pos : Int) := by
    rw [i64_sub_toInt, hlen_toInt, hpos_toInt]
    · unfold i64MinInt; rw [hlen_toInt, hpos_toInt]; omega
    · rw [hlen_toInt, hpos_toInt]; omega
  have hnlt4 : ¬ (Int64.ofInt page.size - Int64.ofInt pos < (4 : I64)) := by
    rw [Int64.lt_iff_toInt_lt, hrem_toInt]; have : (4 : I64).toInt = 4 := rfl; omega
  have hsl_lt : slU.toNat < 2 ^ 32 := slU.toNat_lt
  have hsl_toInt : (u32ToI64 slU).toInt = (slU.toNat : Int) := by
    unfold u32ToI64; exact i64_toInt_ofNat_small (by unfold i64MaxInt; omega)
  have hsl_nneg : ¬ (u32ToI64 slU < (0 : I64)) := by
    rw [Int64.lt_iff_toInt_lt, hsl_toInt]; have : (0 : I64).toInt = 0 := rfl; omega
  have hp4_toInt : (Int64.ofInt pos + (4 : I64)).toInt = (pos : Int) + 4 := by
    have h4i : (4 : I64).toInt = 4 := rfl
    rw [i64_add_toInt, hpos_toInt, h4i]
    · unfold i64MinInt; rw [hpos_toInt, h4i]; omega
    · rw [hpos_toInt, h4i]; omega
  have hrem2_toInt : (Int64.ofInt page.size - (Int64.ofInt pos + (4 : I64))).toInt =
      (page.size : Int) - ((pos : Int) + 4) := by
    rw [i64_sub_toInt, hlen_toInt, hp4_toInt]
    · unfold i64MinInt; rw [hlen_toInt, hp4_toInt]; omega
    · rw [hlen_toInt, hp4_toInt]; omega
  have hngt_fit : ¬ (u32ToI64 slU > Int64.ofInt page.size - (Int64.ofInt pos + (4 : I64))) := by
    change ¬ (Int64.ofInt page.size - (Int64.ofInt pos + (4 : I64)) < u32ToI64 slU)
    rw [Int64.lt_iff_toInt_lt, hrem2_toInt, hsl_toInt]; omega
  have hp_next : (Int64.ofInt pos + (4 : I64)) + u32ToI64 slU =
      Int64.ofInt ((pos + 4 + slU.toNat : Nat) : Int) := by
    apply i64_eq_of_toInt_eq
    have hsum_eq := i64_add_toInt (a := Int64.ofInt pos + (4 : I64)) (b := u32ToI64 slU)
      (by unfold i64MinInt; rw [hp4_toInt, hsl_toInt]; omega)
      (by rw [hp4_toInt, hsl_toInt]; omega)
    rw [hsum_eq, hp4_toInt, hsl_toInt, i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)]
    omega
  dsimp only
  simp only [hlen, hnlt4, hu32, hsl_nneg, hngt_fit, decide_false, Bool.false_eq_true, ↓reduceIte, bind, pure]
  rw [hp_next]

private theorem scan_plain_strs_step_of_u32_trunc (page : OdinSlice U8)
    (hsz : (page.size : Int) ≤ i64MaxInt)
    (idxI : I64) (e0 : I64) (ok0 : OdinBool) (pos : Nat) (hpos : pos ≤ page.size)
    (h4 : pos + 4 ≤ page.size) (slU : U32)
    (hu32 : u32le page (Int64.ofInt pos) = .ok slU)
    (hfit : ¬ (pos + 4 + slU.toNat ≤ page.size)) :
    scanPlainStrsBody page idxI (e0, ok0, Int64.ofInt pos) =
      .ok (LoopStep.ret ((0 : I64), false)) := by
  unfold scanPlainStrsBody
  have hlen := sliceLen_ok page hsz
  have hpos_toInt : (Int64.ofInt pos).toInt = (pos : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)
  have hlen_toInt : (Int64.ofInt page.size).toInt = (page.size : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz
  have hrem_toInt : (Int64.ofInt page.size - Int64.ofInt pos).toInt = (page.size : Int) - (pos : Int) := by
    rw [i64_sub_toInt, hlen_toInt, hpos_toInt]
    · unfold i64MinInt; rw [hlen_toInt, hpos_toInt]; omega
    · rw [hlen_toInt, hpos_toInt]; omega
  have hnlt4 : ¬ (Int64.ofInt page.size - Int64.ofInt pos < (4 : I64)) := by
    rw [Int64.lt_iff_toInt_lt, hrem_toInt]; have : (4 : I64).toInt = 4 := rfl; omega
  have hsl_lt : slU.toNat < 2 ^ 32 := slU.toNat_lt
  have hsl_toInt : (u32ToI64 slU).toInt = (slU.toNat : Int) := by
    unfold u32ToI64; exact i64_toInt_ofNat_small (by unfold i64MaxInt; omega)
  have hsl_nneg : ¬ (u32ToI64 slU < (0 : I64)) := by
    rw [Int64.lt_iff_toInt_lt, hsl_toInt]; have : (0 : I64).toInt = 0 := rfl; omega
  have hp4_toInt : (Int64.ofInt pos + (4 : I64)).toInt = (pos : Int) + 4 := by
    have h4i : (4 : I64).toInt = 4 := rfl
    rw [i64_add_toInt, hpos_toInt, h4i]
    · unfold i64MinInt; rw [hpos_toInt, h4i]; omega
    · rw [hpos_toInt, h4i]; omega
  have hrem2_toInt : (Int64.ofInt page.size - (Int64.ofInt pos + (4 : I64))).toInt =
      (page.size : Int) - ((pos : Int) + 4) := by
    rw [i64_sub_toInt, hlen_toInt, hp4_toInt]
    · unfold i64MinInt; rw [hlen_toInt, hp4_toInt]; omega
    · rw [hlen_toInt, hp4_toInt]; omega
  have hgt_fit : u32ToI64 slU > Int64.ofInt page.size - (Int64.ofInt pos + (4 : I64)) := by
    change Int64.ofInt page.size - (Int64.ofInt pos + (4 : I64)) < u32ToI64 slU
    rw [Int64.lt_iff_toInt_lt, hrem2_toInt, hsl_toInt]; omega
  dsimp only
  simp only [hlen, hnlt4, hu32, hsl_nneg, hgt_fit, decide_true, ↓reduceIte, bind, pure]

private theorem scanPlainStrsSpec_succ_cont (page : OdinSlice U8) (pos k : Nat)
    (h4 : pos + 4 ≤ page.size)
    (hfit : pos + 4 + (leU32At page pos h4).toNat ≤ page.size) :
    scanPlainStrsSpec page pos (k + 1) =
      scanPlainStrsSpec page (pos + 4 + (leU32At page pos h4).toNat) k := by
  rw [scanPlainStrsSpec.eq_2, dif_pos h4]; exact if_pos hfit

private theorem scanPlainStrsSpec_succ_trunc_len (page : OdinSlice U8) (pos k : Nat)
    (h4 : pos + 4 ≤ page.size)
    (hfit : ¬ (pos + 4 + (leU32At page pos h4).toNat ≤ page.size)) :
    scanPlainStrsSpec page pos (k + 1) = none := by
  rw [scanPlainStrsSpec.eq_2, dif_pos h4]; exact if_neg hfit

private theorem scanPlainStrsSpec_succ_trunc_hdr (page : OdinSlice U8) (pos k : Nat)
    (h4 : ¬ (pos + 4 ≤ page.size)) :
    scanPlainStrsSpec page pos (k + 1) = none := by
  rw [scanPlainStrsSpec.eq_2, dif_neg h4]

private theorem scan_plain_strs_loop (page : OdinSlice U8)
    (hsz : (page.size : Int) ≤ i64MaxInt)
    (cur : Int) (rem : Nat) (e0 : I64) (ok0 : OdinBool) (pos : Nat) (hpos : pos ≤ page.size) :
    rangeLoopNat cur rem (e0, ok0, Int64.ofInt pos) (scanPlainStrsBody page) =
    match scanPlainStrsSpec page pos rem with
    | some endPos => .ok (.done (e0, ok0, Int64.ofInt endPos))
    | none        => .ok (.ret ((0 : I64), false)) := by
  induction rem generalizing cur pos with
  | zero => rfl
  | succ k ih =>
    by_cases h4 : pos + 4 ≤ page.size
    · have hpos_toInt : (Int64.ofInt pos).toInt = (pos : Int) :=
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)
      have htn_pos : (Int64.ofInt pos).toInt.toNat = pos := by rw [hpos_toInt]; omega
      have hu32 := u32le_exact page (Int64.ofInt pos) hsz (by rw [hpos_toInt]; omega)
        (by rw [htn_pos]; exact h4)
      have hu32' : u32le page (Int64.ofInt pos) = .ok (leU32At page pos h4) := by
        simp only [htn_pos] at hu32; exact hu32
      by_cases hfit : pos + 4 + (leU32At page pos h4).toNat ≤ page.size
      · rw [scanPlainStrsSpec_succ_cont page pos k h4 hfit]
        have hstep := scan_plain_strs_step_of_u32_cont page hsz (Int64.ofInt cur) e0 ok0 pos hpos h4
          (leU32At page pos h4) hu32' hfit
        rw [@rangeLoopNat_succ_cont _ _ cur k _ _ (scanPlainStrsBody page) hstep]
        exact ih (cur + 1) (pos + 4 + (leU32At page pos h4).toNat) hfit
      · rw [scanPlainStrsSpec_succ_trunc_len page pos k h4 hfit]
        have hstep := scan_plain_strs_step_of_u32_trunc page hsz (Int64.ofInt cur) e0 ok0 pos hpos h4
          (leU32At page pos h4) hu32' hfit
        rw [@rangeLoopNat_succ_ret _ _ cur k _ _ (scanPlainStrsBody page) hstep]
    · rw [scanPlainStrsSpec_succ_trunc_hdr page pos k h4]
      have hstep := scan_plain_strs_step_hdr_trunc page hsz (Int64.ofInt cur) e0 ok0 pos hpos h4
      rw [@rangeLoopNat_succ_ret _ _ cur k _ _ (scanPlainStrsBody page) hstep]

/-- Universal UB-freedom and exact specification of `batch.odin:scan_plain_strs` for ALL
    `page` (`page.size ≤ i64MaxInt`), ALL `start : I64`, and ALL `count : I64`! -/
theorem scan_plain_strs_exact_all (page : OdinSlice U8) (start count : I64)
    (hsz : (page.size : Int) ≤ i64MaxInt) :
    scan_plain_strs page start count =
      if 0 ≤ start.toInt && start.toInt ≤ (page.size : Int) && 0 ≤ count.toInt then
        scanPlainStrsResult page start.toInt.toNat count.toInt.toNat
      else
        .ok ((0 : I64), false) := by
  unfold scan_plain_strs
  have hlen := sliceLen_ok page hsz
  have hlen_toInt : (Int64.ofInt page.size).toInt = (page.size : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz
  by_cases hvalid : 0 ≤ start.toInt ∧ start.toInt ≤ (page.size : Int) ∧ 0 ≤ count.toInt
  · rcases hvalid with ⟨hstart0, hstart_le_i, hcount0⟩
    have hstart_le : start.toInt.toNat ≤ page.size := by omega
    have hns_lt0 : ¬ (start < (0 : I64)) := by
      rw [Int64.lt_iff_toInt_lt]; have : (0 : I64).toInt = 0 := rfl; omega
    have hns_gt : ¬ (start > Int64.ofInt page.size) := by
      change ¬ (Int64.ofInt page.size < start); rw [Int64.lt_iff_toInt_lt, hlen_toInt]; omega
    have hnc_lt0 : ¬ (count < (0 : I64)) := by
      rw [Int64.lt_iff_toInt_lt]; have : (0 : I64).toInt = 0 := rfl; omega
    have hcond_ok : (decide (0 ≤ start.toInt) && decide (start.toInt ≤ (page.size : Int)) &&
        decide (0 ≤ count.toInt)) = true := by simp [hstart0, hstart_le_i, hcount0]
    simp only [hns_lt0, hlen, hns_gt, hnc_lt0, hcond_ok, decide_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, bind, pure]
    unfold scanPlainStrsResult rangeLoop
    have hstart_eq : start = Int64.ofInt start.toInt.toNat := by
      apply i64_eq_of_toInt_eq
      rw [i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)]
      omega
    by_cases hpos : (0 : I64).toInt < count.toInt
    · simp only [hpos, ↓reduceIte]
      have hrem : (count.toInt - (0 : I64).toInt).toNat = count.toInt.toNat := by simp
      have hloop := scan_plain_strs_loop page hsz (0 : I64).toInt count.toInt.toNat
        (0 : I64) false start.toInt.toNat hstart_le
      unfold scanPlainStrsBody at hloop
      simp only [hlen, bind, pure] at hloop
      have hst_pair : ((0 : I64), false, start) = ((0 : I64), false, Int64.ofInt start.toInt.toNat) := by
        rw [← hstart_eq]
      rw [hrem, hst_pair, hloop]
      cases scanPlainStrsSpec page start.toInt.toNat count.toInt.toNat <;> rfl
    · simp only [hpos, ↓reduceIte]
      have hcz : count.toInt.toNat = 0 := by have : (0 : I64).toInt = 0 := rfl; omega
      rw [hcz, scanPlainStrsSpec]
      simp only [← hstart_eq, bind, pure]
  · have hcond_no : (decide (0 ≤ start.toInt) && decide (start.toInt ≤ (page.size : Int)) &&
        decide (0 ≤ count.toInt)) = false := by
      by_cases ha : 0 ≤ start.toInt
      · by_cases hb : start.toInt ≤ (page.size : Int)
        · have hc : ¬ (0 ≤ count.toInt) := fun h => hvalid ⟨ha, hb, h⟩
          simp [hc]
        · simp [hb]
      · simp [ha]
    simp only [hcond_no, Bool.false_eq_true, ↓reduceIte]
    by_cases hs_lt0 : start.toInt < 0
    · have h1 : start < (0 : I64) := by rw [Int64.lt_iff_toInt_lt]; have : (0 : I64).toInt = 0 := rfl; omega
      simp only [h1, ↓reduceIte, Bool.true_or, bind, pure]
    · have h1 : ¬ (start < (0 : I64)) := by rw [Int64.lt_iff_toInt_lt]; have : (0 : I64).toInt = 0 := rfl; omega
      simp only [h1, ↓reduceIte, hlen, bind, pure]
      by_cases hs_gt : (page.size : Int) < start.toInt
      · have h2 : start > Int64.ofInt page.size := by
          change Int64.ofInt page.size < start; rw [Int64.lt_iff_toInt_lt, hlen_toInt]; omega
        simp only [h2, decide_true, Bool.true_or, ↓reduceIte]
      · have h3 : count < (0 : I64) := by
          rw [Int64.lt_iff_toInt_lt]; have : (0 : I64).toInt = 0 := rfl; omega
        simp only [h3, decide_true, Bool.or_true, ↓reduceIte]

private theorem scanPlainStrsSpec_cursor_monotone (page : OdinSlice U8) (pos count endPos : Nat)
    (hpos : pos ≤ page.size)
    (hok : scanPlainStrsSpec page pos count = some endPos) :
    pos ≤ endPos ∧ endPos ≤ page.size := by
  induction count generalizing pos with
  | zero =>
    simp only [scanPlainStrsSpec, Option.some.injEq] at hok
    omega
  | succ k ih =>
    unfold scanPlainStrsSpec at hok
    by_cases h4 : pos + 4 ≤ page.size
    · simp only [h4, ↓reduceDIte] at hok
      by_cases hfit : pos + 4 + (leU32At page pos h4).toNat ≤ page.size
      · simp only [hfit, ↓reduceIte] at hok
        have ⟨h1, h2⟩ := ih (pos + 4 + (leU32At page pos h4).toNat) hfit hok
        omega
      · simp only [hfit, ↓reduceIte, reduceCtorEq] at hok
    · simp only [h4, ↓reduceDIte, reduceCtorEq] at hok

private theorem scanPlainStrsSpec_compose (page : OdinSlice U8) (pos c1 c2 : Nat) :
    scanPlainStrsSpec page pos (c1 + c2) =
      match scanPlainStrsSpec page pos c1 with
      | some mid => scanPlainStrsSpec page mid c2
      | none     => none := by
  induction c1 generalizing pos with
  | zero =>
    simp only [Nat.zero_add, scanPlainStrsSpec]
  | succ k ih =>
    rw [show k + 1 + c2 = (k + c2) + 1 by omega]
    by_cases h4 : pos + 4 ≤ page.size
    · by_cases hfit : pos + 4 + (leU32At page pos h4).toNat ≤ page.size
      · rw [scanPlainStrsSpec_succ_cont page pos (k + c2) h4 hfit,
            scanPlainStrsSpec_succ_cont page pos k h4 hfit]
        exact ih (pos + 4 + (leU32At page pos h4).toNat)
      · rw [scanPlainStrsSpec_succ_trunc_len page pos (k + c2) h4 hfit,
            scanPlainStrsSpec_succ_trunc_len page pos k h4 hfit]
    · rw [scanPlainStrsSpec_succ_trunc_hdr page pos (k + c2) h4,
          scanPlainStrsSpec_succ_trunc_hdr page pos k h4]

/-- Cursor monotonicity directly on the captured `scan_plain_strs` (no `u32MaxNat` headroom needed):
    every successful scan satisfies `0 ≤ start ≤ endPos ≤ page.size`. -/
theorem scan_plain_strs_cursor_monotone (page : OdinSlice U8) (start count endI : I64)
    (hsz : (page.size : Int) ≤ i64MaxInt)
    (hok : scan_plain_strs page start count = .ok (endI, true)) :
    0 ≤ start.toInt ∧ start.toInt ≤ endI.toInt ∧ endI.toInt ≤ (page.size : Int) := by
  rw [scan_plain_strs_exact_all page start count hsz] at hok
  by_cases hvalid : (decide (0 ≤ start.toInt) && decide (start.toInt ≤ (page.size : Int)) &&
      decide (0 ≤ count.toInt)) = true
  · simp only [hvalid, ↓reduceIte] at hok
    have hstart0 : 0 ≤ start.toInt := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hvalid).1).1
    have hstart_le_i : start.toInt ≤ (page.size : Int) := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hvalid).1).2
    have hstart_le : start.toInt.toNat ≤ page.size := by omega
    unfold scanPlainStrsResult at hok
    cases hsp : scanPlainStrsSpec page start.toInt.toNat count.toInt.toNat with
    | none => rw [hsp] at hok; simp at hok
    | some endPos =>
      rw [hsp] at hok
      injection hok with hpair
      have heq : Int64.ofInt endPos = endI := congrArg Prod.fst hpair
      have ⟨h1, h2⟩ := scanPlainStrsSpec_cursor_monotone page start.toInt.toNat count.toInt.toNat endPos hstart_le hsp
      rw [← heq, i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)]
      omega
  · have hf : (decide (0 ≤ start.toInt) && decide (start.toInt ≤ (page.size : Int)) &&
        decide (0 ≤ count.toInt)) = false := Bool.eq_false_iff.mpr hvalid
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok
    cases (Prod.mk.inj (Result.ok.inj hok)).2

/-- Compositional cursor progression directly on the captured `scan_plain_strs`:
    scanning `c1 + c2` strings equals scanning `c1` then scanning `c2` from the midpoint. -/
theorem scan_plain_strs_compose (page : OdinSlice U8) (start c1 c2 : I64)
    (hsz : (page.size : Int) ≤ i64MaxInt)
    (hstart0 : 0 ≤ start.toInt) (hstart_le : start.toInt.toNat ≤ page.size)
    (hc1 : 0 ≤ c1.toInt) (hc2 : 0 ≤ c2.toInt)
    (hsum_no_ov : c1.toInt + c2.toInt ≤ i64MaxInt) :
    scan_plain_strs page start (c1 + c2) =
      bind (scan_plain_strs page start c1)
        (fun r => if r.2 then scan_plain_strs page r.1 c2 else .ok ((0 : I64), false)) := by
  have hsum_toInt : (c1 + c2).toInt = c1.toInt + c2.toInt :=
    i64_add_toInt (by unfold i64MinInt; omega) hsum_no_ov
  have hst_i : start.toInt ≤ (page.size : Int) := by omega
  rw [scan_plain_strs_exact_all page start (c1 + c2) hsz,
      scan_plain_strs_exact_all page start c1 hsz]
  have hv1 : (decide (0 ≤ start.toInt) && decide (start.toInt ≤ (page.size : Int)) &&
      decide (0 ≤ (c1 + c2).toInt)) = true := by simp [hstart0, hst_i, hsum_toInt]; omega
  have hv2 : (decide (0 ≤ start.toInt) && decide (start.toInt ≤ (page.size : Int)) &&
      decide (0 ≤ c1.toInt)) = true := by simp [hstart0, hst_i, hc1]
  simp only [hv1, hv2, ↓reduceIte]
  unfold scanPlainStrsResult
  have hsum_nat : (c1 + c2).toInt.toNat = c1.toInt.toNat + c2.toInt.toNat := by omega
  rw [hsum_nat, scanPlainStrsSpec_compose]
  cases hsp1 : scanPlainStrsSpec page start.toInt.toNat c1.toInt.toNat with
  | none => rfl
  | some mid =>
    have ⟨_, hmid_le⟩ := scanPlainStrsSpec_cursor_monotone page start.toInt.toNat c1.toInt.toNat mid hstart_le hsp1
    have hmid_toInt : (Int64.ofInt mid).toInt = (mid : Int) :=
      i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)
    have hmid_tn : (Int64.ofInt mid).toInt.toNat = mid := by rw [hmid_toInt]; omega
    simp only [bind, ↓reduceIte]
    rw [scan_plain_strs_exact_all page (Int64.ofInt mid) c2 hsz]
    have hv3 : (decide (0 ≤ (Int64.ofInt mid).toInt) && decide ((Int64.ofInt mid).toInt ≤ (page.size : Int)) &&
        decide (0 ≤ c2.toInt)) = true := by rw [hmid_toInt]; simp [hc2]; omega
    simp only [hv3, ↓reduceIte, hmid_tn]
    rfl

/-- Machine-checked fix theorem for patched `batch.odin:scan_plain_strs`:
    both former UB witnesses (negative `start = -1` and signed-overflow `start = i64Max - 3`)
    now return `.ok (0, false)` cleanly, and out-of-range `start`/`count` is universally UB-free. -/
theorem scan_plain_strs_oob_and_overflow_fixed :
    scan_plain_strs #[0, 0, 0, 0] (-1 : I64) (1 : I64) = .ok ((0 : I64), false) ∧
    scan_plain_strs #[] (Int64.ofInt (i64MaxInt - 3)) (1 : I64) = .ok ((0 : I64), false) ∧
    (∀ (page : OdinSlice U8) (start count : I64),
      (page.size : Int) ≤ i64MaxInt →
      (start.toInt < 0 ∨ (page.size : Int) < start.toInt ∨ count.toInt < 0) →
      scan_plain_strs page start count = .ok ((0 : I64), false)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro page start count hsz hbad
  rw [scan_plain_strs_exact_all page start count hsz]
  have hf : (decide (0 ≤ start.toInt) && decide (start.toInt ≤ (page.size : Int)) &&
      decide (0 ≤ count.toInt)) = false := by
    rcases hbad with h | h | h
    · have : ¬ (0 ≤ start.toInt) := by omega
      simp [this]
    · have : ¬ (start.toInt ≤ (page.size : Int)) := by omega
      simp [this]
    · have : ¬ (0 ≤ count.toInt) := by omega
      simp [this]
  simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-! ### Part 6: `safe_pack_groups` universal UB-freedom, exactness, & 8-byte load safety -/

/-- Universal UB-freedom and exact specification of patched `batch.odin:safe_pack_groups`
    across ALL 5 `I64` inputs (including `bw ≤ 0`, negative `pos`/`data_len`, etc.). -/
theorem safe_pack_groups_exact_all (dataLen pos bw groups remVals : I64) :
    safe_pack_groups dataLen pos bw groups remVals =
      .ok (Int64.ofInt (safePackGroupsSpec dataLen.toInt pos.toInt bw.toInt groups.toInt remVals.toInt)) := by
  unfold safe_pack_groups safePackGroupsSpec
  have hbw_le : decide (bw ≤ (0 : I64)) = decide (bw.toInt ≤ 0) := by simp [Int64.le_iff_toInt_le]
  have hgrp_le : decide (groups ≤ (0 : I64)) = decide (groups.toInt ≤ 0) := by simp [Int64.le_iff_toInt_le]
  have hrem_lt : decide (remVals < (8 : I64)) = decide (remVals.toInt < 8) := by
    have h8 : (8 : I64).toInt = 8 := rfl
    simp [Int64.lt_iff_toInt_lt, h8]
  have hpos_lt : decide (pos < (0 : I64)) = decide (pos.toInt < 0) := by simp [Int64.lt_iff_toInt_lt]
  have hdl_lt : decide (dataLen < pos) = decide (dataLen.toInt < pos.toInt) := by simp [Int64.lt_iff_toInt_lt]
  by_cases hok : 0 < bw.toInt ∧ 0 < groups.toInt ∧ 8 ≤ remVals.toInt ∧
      0 ≤ pos.toInt ∧ pos.toInt ≤ dataLen.toInt ∧ 8 ≤ dataLen.toInt - pos.toInt
  · rcases hok with ⟨hbw1, hgrp1, hrem8, hpos0, hpos_le, hgap8⟩
    have hdl_max := (i64_toInt_bounds dataLen).2
    have hgrp_max := (i64_toInt_bounds groups).2
    have hrem_max := (i64_toInt_bounds remVals).2
    have hdl_sub : (dataLen - pos).toInt = dataLen.toInt - pos.toInt :=
      i64_sub_toInt (by unfold i64MinInt; omega) (by omega)
    have hgap_lt : decide (dataLen - pos < (8 : I64)) = false := by
      rw [decide_eq_false_iff_not, Int64.lt_iff_toInt_lt, hdl_sub]
      have : (8 : I64).toInt = 8 := rfl; omega
    have hspec_guard : (decide (bw.toInt ≤ 0) || decide (groups.toInt ≤ 0) || decide (remVals.toInt < 8) ||
        decide (pos.toInt < 0) || decide (dataLen.toInt < pos.toInt) || decide (dataLen.toInt - pos.toInt < 8)) = false := by
      have h1 : ¬ (bw.toInt ≤ 0) := by omega
      have h2 : ¬ (groups.toInt ≤ 0) := by omega
      have h3 : ¬ (remVals.toInt < 8) := by omega
      have h4 : ¬ (pos.toInt < 0) := by omega
      have h5 : ¬ (dataLen.toInt < pos.toInt) := by omega
      have h6 : ¬ (dataLen.toInt - pos.toInt < 8) := by omega
      simp [h1, h2, h3, h4, h5, h6]
    have hcode_guard : (decide (bw ≤ (0 : I64)) || decide (groups ≤ (0 : I64)) || decide (remVals < (8 : I64)) ||
        decide (pos < (0 : I64)) || decide (dataLen < pos) || decide (dataLen - pos < (8 : I64))) = false := by
      rw [hbw_le, hgrp_le, hrem_lt, hpos_lt, hdl_lt, hgap_lt]
      have h1 : ¬ (bw.toInt ≤ 0) := by omega
      have h2 : ¬ (groups.toInt ≤ 0) := by omega
      have h3 : ¬ (remVals.toInt < 8) := by omega
      have h4 : ¬ (pos.toInt < 0) := by omega
      have h5 : ¬ (dataLen.toInt < pos.toInt) := by omega
      simp [h1, h2, h3, h4, h5]
    have h8i : (8 : I64).toInt = 8 := rfl
    have hnum_toInt : ((dataLen - pos) - (8 : I64)).toInt = dataLen.toInt - pos.toInt - 8 := by
      rw [i64_sub_toInt, hdl_sub, h8i]
      · unfold i64MinInt; rw [hdl_sub, h8i]; omega
      · rw [hdl_sub, h8i]; omega
    have hdiv_bw : i64Div ((dataLen - pos) - (8 : I64)) bw =
        .ok (Int64.ofInt ((dataLen.toInt - pos.toInt - 8).tdiv bw.toInt)) := by
      unfold i64Div
      have hbw_ne0 : (bw == (0 : I64)) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        have := congrArg Int64.toInt h; have : (0 : I64).toInt = 0 := rfl; omega
      have hbw_nem1 : (bw.toInt == -1) = false := by rw [beq_eq_false_iff_ne]; omega
      simp [hbw_ne0, hbw_nem1, hnum_toInt]
    have hrem_div : i64Div remVals (8 : I64) = .ok (Int64.ofInt (remVals.toInt.tdiv 8)) := by
      unfold i64Div
      have h80 : ((8 : I64) == (0 : I64)) = false := by decide
      have h8m : ((8 : I64).toInt == -1) = false := by decide
      simp [h80, h8m]
    have hq_tdiv_eq : (dataLen.toInt - pos.toInt - 8).tdiv bw.toInt =
        (dataLen.toInt - pos.toInt - 8) / bw.toInt :=
      Int.tdiv_eq_ediv_of_nonneg (by omega)
    have hq_nn : 0 ≤ (dataLen.toInt - pos.toInt - 8).tdiv bw.toInt :=
      Int.tdiv_nonneg (by omega) (by omega)
    have hq_le : (dataLen.toInt - pos.toInt - 8).tdiv bw.toInt ≤ dataLen.toInt - pos.toInt - 8 := by
      rw [hq_tdiv_eq]; exact Int.ediv_le_self bw.toInt (by omega)
    have hq_toInt : (Int64.ofInt ((dataLen.toInt - pos.toInt - 8).tdiv bw.toInt)).toInt =
        (dataLen.toInt - pos.toInt - 8).tdiv bw.toInt :=
      i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)
    have hq1_toInt : (Int64.ofInt ((dataLen.toInt - pos.toInt - 8).tdiv bw.toInt) + (1 : I64)).toInt =
        (dataLen.toInt - pos.toInt - 8).tdiv bw.toInt + 1 := by
      have h1i : (1 : I64).toInt = 1 := rfl
      rw [i64_add_toInt, hq_toInt, h1i]
      · unfold i64MinInt; rw [hq_toInt, h1i]; omega
      · rw [hq_toInt, h1i]; omega
    have hrem_tdiv_eq : remVals.toInt.tdiv 8 = remVals.toInt / 8 :=
      Int.tdiv_eq_ediv_of_nonneg (by omega)
    have hrem_div_toInt : (Int64.ofInt (remVals.toInt.tdiv 8)).toInt = remVals.toInt.tdiv 8 := by
      rw [hrem_tdiv_eq]; exact i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)
    simp only [hcode_guard, hspec_guard, Bool.false_eq_true, ↓reduceIte, hdiv_bw, hrem_div, bind, pure]
    congr 1
    apply i64_eq_of_toInt_eq
    let capG := Int64.ofInt ((dataLen.toInt - pos.toInt - 8).tdiv bw.toInt) + (1 : I64)
    let g1 := odinMinI64 groups capG
    have hg1_toInt : g1.toInt = min groups.toInt ((dataLen.toInt - pos.toInt - 8).tdiv bw.toInt + 1) := by
      show (if groups ≤ capG then groups else capG).toInt = _
      have hcapG : capG.toInt = (dataLen.toInt - pos.toInt - 8).tdiv bw.toInt + 1 := hq1_toInt
      by_cases h : groups ≤ capG
      · have hi : groups.toInt ≤ capG.toInt := Int64.le_iff_toInt_le.mp h
        simp only [h, ↓reduceIte]; rw [hcapG] at hi; omega
      · have hi : capG.toInt < groups.toInt := by have := mt Int64.le_iff_toInt_le.mpr h; omega
        simp only [h, ↓reduceIte, hcapG]; rw [hcapG] at hi; omega
    have hg2_toInt : (odinMinI64 g1 (Int64.ofInt (remVals.toInt.tdiv 8))).toInt =
        min (min groups.toInt ((dataLen.toInt - pos.toInt - 8).tdiv bw.toInt + 1)) (remVals.toInt.tdiv 8) := by
      show (if g1 ≤ Int64.ofInt (remVals.toInt.tdiv 8) then g1 else Int64.ofInt (remVals.toInt.tdiv 8)).toInt = _
      by_cases h : g1 ≤ Int64.ofInt (remVals.toInt.tdiv 8)
      · have hi : g1.toInt ≤ (Int64.ofInt (remVals.toInt.tdiv 8)).toInt := Int64.le_iff_toInt_le.mp h
        simp only [h, ↓reduceIte, hg1_toInt]; rw [hg1_toInt, hrem_div_toInt] at hi; omega
      · have hi : (Int64.ofInt (remVals.toInt.tdiv 8)).toInt < g1.toInt := by
          have := mt Int64.le_iff_toInt_le.mpr h; omega
        simp only [h, ↓reduceIte, hrem_div_toInt]; rw [hg1_toInt, hrem_div_toInt] at hi; omega
    rw [hg2_toInt, i64_toInt_ofInt_eq (by unfold i64MinInt; rw [hrem_tdiv_eq]; omega) (by rw [hrem_tdiv_eq]; omega)]
  · have hspec_guard : (decide (bw.toInt ≤ 0) || decide (groups.toInt ≤ 0) || decide (remVals.toInt < 8) ||
        decide (pos.toInt < 0) || decide (dataLen.toInt < pos.toInt) || decide (dataLen.toInt - pos.toInt < 8)) = true := by
      by_cases h1 : bw.toInt ≤ 0
      · simp [h1]
      · by_cases h2 : groups.toInt ≤ 0
        · simp [h2]
        · by_cases h3 : remVals.toInt < 8
          · simp [h3]
          · by_cases h4 : pos.toInt < 0
            · simp [h4]
            · by_cases h5 : dataLen.toInt < pos.toInt
              · simp [h5]
              · have h6 : dataLen.toInt - pos.toInt < 8 := by omega
                simp [h6]
    have hcode_guard : (decide (bw ≤ (0 : I64)) || decide (groups ≤ (0 : I64)) || decide (remVals < (8 : I64)) ||
        decide (pos < (0 : I64)) || decide (dataLen < pos) || decide (dataLen - pos < (8 : I64))) = true := by
      rw [hbw_le, hgrp_le, hrem_lt, hpos_lt, hdl_lt]
      by_cases h1 : bw.toInt ≤ 0
      · simp [h1]
      · by_cases h2 : groups.toInt ≤ 0
        · simp [h2]
        · by_cases h3 : remVals.toInt < 8
          · simp [h3]
          · by_cases h4 : pos.toInt < 0
            · simp [h4]
            · by_cases h5 : dataLen.toInt < pos.toInt
              · simp [h5]
              · have hdl_max := (i64_toInt_bounds dataLen).2
                have hdl_sub : (dataLen - pos).toInt = dataLen.toInt - pos.toInt :=
                  i64_sub_toInt (by unfold i64MinInt; omega) (by omega)
                have h6 : dataLen - pos < (8 : I64) := by
                  rw [Int64.lt_iff_toInt_lt, hdl_sub]; have : (8 : I64).toInt = 8 := rfl; omega
                simp [h6]
    simp only [hcode_guard, hspec_guard, ↓reduceIte, bind, pure]
    rfl

theorem safe_pack_groups_exact_and_load_bounds
    (dataLen pos bw groups remVals : I64)
    (hpos0 : 0 ≤ pos.toInt) (hpos_le : pos.toInt ≤ dataLen.toInt)
    (hbw1 : 1 ≤ bw.toInt)
    (hgrp0 : 0 ≤ groups.toInt) (hrem0 : 0 ≤ remVals.toInt) :
    ∃ g : I64,
      safe_pack_groups dataLen pos bw groups remVals = .ok g ∧
      g.toInt = safePackGroupsSpec dataLen.toInt pos.toInt bw.toInt groups.toInt remVals.toInt ∧
      0 ≤ g.toInt ∧
      g.toInt ≤ groups.toInt ∧
      8 * g.toInt ≤ remVals.toInt ∧
      (∀ i : Int, 0 ≤ i → i < g.toInt → pos.toInt + i * bw.toInt + 8 ≤ dataLen.toInt) := by
  refine ⟨Int64.ofInt (safePackGroupsSpec dataLen.toInt pos.toInt bw.toInt groups.toInt remVals.toInt),
          safe_pack_groups_exact_all dataLen pos bw groups remVals, ?_⟩
  unfold safePackGroupsSpec
  have hgrp_max := (i64_toInt_bounds groups).2
  have hrem_max := (i64_toInt_bounds remVals).2
  have hdl_max := (i64_toInt_bounds dataLen).2
  by_cases hguard : (decide (bw.toInt ≤ 0) || decide (groups.toInt ≤ 0) || decide (remVals.toInt < 8) ||
      decide (pos.toInt < 0) || decide (dataLen.toInt < pos.toInt) || decide (dataLen.toInt - pos.toInt < 8)) = true
  · simp only [hguard, ↓reduceIte]
    have h0 : (Int64.ofInt 0).toInt = 0 := rfl
    refine ⟨h0, by omega, by omega, by omega, fun i hi1 hi2 => by omega⟩
  · have hguardF : (decide (bw.toInt ≤ 0) || decide (groups.toInt ≤ 0) || decide (remVals.toInt < 8) ||
        decide (pos.toInt < 0) || decide (dataLen.toInt < pos.toInt) || decide (dataLen.toInt - pos.toInt < 8)) = false :=
      Bool.eq_false_iff.mpr hguard
    have hgap : 8 ≤ dataLen.toInt - pos.toInt := by
      by_cases h : 8 ≤ dataLen.toInt - pos.toInt
      · exact h
      · exfalso
        have hlt : dataLen.toInt - pos.toInt < 8 := by omega
        simp [hlt] at hguardF
    have hrem_tdiv_eq : remVals.toInt.tdiv 8 = remVals.toInt / 8 :=
      Int.tdiv_eq_ediv_of_nonneg hrem0
    have hq_tdiv_eq : (dataLen.toInt - pos.toInt - 8).tdiv bw.toInt =
        (dataLen.toInt - pos.toInt - 8) / bw.toInt :=
      Int.tdiv_eq_ediv_of_nonneg (by omega)
    have hq_nn : 0 ≤ (dataLen.toInt - pos.toInt - 8).tdiv bw.toInt :=
      Int.tdiv_nonneg (by omega) (by omega)
    simp only [hguardF, Bool.false_eq_true, ↓reduceIte]
    have hg_toInt : (Int64.ofInt (min (min groups.toInt ((dataLen.toInt - pos.toInt - 8).tdiv bw.toInt + 1)) (remVals.toInt.tdiv 8))).toInt =
        min (min groups.toInt ((dataLen.toInt - pos.toInt - 8).tdiv bw.toInt + 1)) (remVals.toInt.tdiv 8) :=
      i64_toInt_ofInt_eq (by unfold i64MinInt; rw [hrem_tdiv_eq]; omega) (by rw [hrem_tdiv_eq]; omega)
    refine ⟨hg_toInt, ?_, ?_, ?_, ?_⟩
    · rw [hg_toInt, hrem_tdiv_eq]; omega
    · rw [hg_toInt]; omega
    · rw [hg_toInt, hrem_tdiv_eq]; omega
    · intro i hi0 hilt
      rw [hg_toInt] at hilt
      have hi_le_q : i ≤ (dataLen.toInt - pos.toInt - 8).tdiv bw.toInt := by omega
      have hmul_le : i * bw.toInt ≤ ((dataLen.toInt - pos.toInt - 8).tdiv bw.toInt) * bw.toInt :=
        Int.mul_le_mul_of_nonneg_right hi_le_q (by omega)
      have hdiv_mul : ((dataLen.toInt - pos.toInt - 8).tdiv bw.toInt) * bw.toInt ≤
          dataLen.toInt - pos.toInt - 8 := by
        rw [hq_tdiv_eq]
        have := Int.ediv_mul_add_emod (dataLen.toInt - pos.toInt - 8) bw.toInt
        have hmod_nn : 0 ≤ (dataLen.toInt - pos.toInt - 8) % bw.toInt :=
          Int.emod_nonneg _ (by omega)
        omega
      omega

/-- Machine-checked fix theorem for patched `batch.odin:safe_pack_groups`:
    every `bw ≤ 0` input (including the former div-by-zero witness `bw = 0`) cleanly returns `.ok 0`. -/
theorem safe_pack_groups_bw_nonpos_fixed :
    (∀ dataLen pos bw groups remVals : I64,
      bw.toInt ≤ 0 → safe_pack_groups dataLen pos bw groups remVals = .ok (0 : I64)) ∧
    safe_pack_groups (16 : I64) (0 : I64) (0 : I64) (1 : I64) (8 : I64) = .ok (0 : I64) := by
  refine ⟨?_, by decide⟩
  intro dataLen pos bw groups remVals hbw
  rw [safe_pack_groups_exact_all]
  unfold safePackGroupsSpec
  simp [hbw]

/-! ### Part 7: `sel_upper_bound` (`#no_bounds_check` binary search safety + exact lower bound + OOB bug) -/

private theorem i64_shr_one_nonneg {d : I64} (hd0 : 0 ≤ d.toInt) :
    i64Shr d (1 : I64) = .ok (Int64.ofInt (d.toInt / 2)) := by
  unfold i64Shr
  have h1 : (1 : I64).toInt = 1 := rfl
  simp only [h1]
  have hcond : (decide ((1 : Int) < 0) || decide ((1 : Int) ≥ 64)) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply i64_eq_of_toInt_eq
  have h1of : Int64.ofInt 1 = (1 : I64) := rfl
  rw [h1of]
  have hmax := (i64_toInt_bounds d).2
  rw [i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)]
  change (d.toBitVec.sshiftRight 1).toInt = d.toInt / 2
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  rfl

private theorem sel_upper_bound_loop (sel : OdinSlice I32) (lo : Nat) (limit : I64)
    (hsz : (sel.size : Int) ≤ i64MaxInt) (hsort : IsSortedFrom sel lo) :
    ∀ (k fuel : Nat) (l h : Nat),
      lo ≤ l → l ≤ h → h ≤ sel.size →
      h - l < 2 ^ k →
      k + 1 ≤ fuel →
      (∀ i : Nat, lo ≤ i → i < l → ∀ (hi : i < sel.size), (sel[i]'hi).toInt < limit.toInt) →
      (∀ i : Nat, h ≤ i → ∀ (hi : i < sel.size), limit.toInt ≤ (sel[i]'hi).toInt) →
      ∃ idx : Nat,
        whileLoop (ρ := I64) fuel
          (fun (__cst_21 : I64 × I64) => do
            let (__cst_21_h, __cst_21_l) := __cst_21
            let h : I64 := __cst_21_h
            let l : I64 := __cst_21_l
            pure (l < h))
          (fun (__bst_22 : I64 × I64) => do
            let (__bst_22_h, __bst_22_l) := __bst_22
            let mut h : I64 := __bst_22_h
            let mut l : I64 := __bst_22_l
            let __init_23 : I64 := (l + (← i64Shr (h - l) (1 : I64)))
            let mut mid : I64 := __init_23
            if ((i32ToI64 (← sliceGet sel mid)) < limit) then do
              let __asgn_24 : I64 := (mid + (1 : I64))
              l := __asgn_24
            else do
              let __asgn_25 : I64 := mid
              h := __asgn_25
            return LoopStep.cont (h, l))
          (Int64.ofInt h, Int64.ofInt l) =
          .ok (.done (Int64.ofInt idx, Int64.ofInt idx)) ∧
        IsLowerBound sel lo limit.toInt idx := by
  intro k
  induction k with
  | zero =>
    intro fuel l h hlo hlh hh hdiff hfuel hL hR
    have heq : l = h := by simp at hdiff; omega
    subst heq
    cases fuel with
    | zero => omega
    | succ f =>
      unfold whileLoop
      have hnlt : ¬ (Int64.ofInt l < Int64.ofInt l) := by
        intro h; rw [Int64.lt_iff_toInt_lt] at h; omega
      simp only [hnlt, decide_false, Bool.not_false, ↓reduceIte, bind, pure]
      exact ⟨l, rfl, hlo, hh, hL, hR⟩
  | succ k' ih =>
    intro fuel l h hlo hlh hh hdiff hfuel hL hR
    cases fuel with
    | zero => omega
    | succ f =>
      have hl_toInt : (Int64.ofInt l).toInt = (l : Int) :=
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)
      have hh_toInt : (Int64.ofInt h).toInt = (h : Int) :=
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)
      by_cases hlt : l < h
      · unfold whileLoop
        have hlt_i : Int64.ofInt l < Int64.ofInt h := by
          rw [Int64.lt_iff_toInt_lt, hl_toInt, hh_toInt]; omega
        have hsub : (Int64.ofInt h - Int64.ofInt l).toInt = (h : Int) - (l : Int) := by
          rw [i64_sub_toInt, hh_toInt, hl_toInt]
          · unfold i64MinInt; rw [hh_toInt, hl_toInt]; omega
          · rw [hh_toInt, hl_toInt]; omega
        have hshr := i64_shr_one_nonneg (d := Int64.ofInt h - Int64.ofInt l) (by rw [hsub]; omega)
        rw [hsub] at hshr
        let midNat : Nat := l + (h - l) / 2
        have hmid_lt_h : midNat < h := by omega
        have hmid_lt_sz : midNat < sel.size := by omega
        have hmid_eq : Int64.ofInt l + Int64.ofInt (((h : Int) - (l : Int)) / 2) =
            Int64.ofInt midNat := by
          apply i64_eq_of_toInt_eq
          have hd_toInt : (Int64.ofInt (((h : Int) - (l : Int)) / 2)).toInt =
              ((h : Int) - (l : Int)) / 2 :=
            i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)
          have hsum := i64_add_toInt (a := Int64.ofInt l) (b := Int64.ofInt (((h : Int) - (l : Int)) / 2))
            (by unfold i64MinInt; rw [hl_toInt, hd_toInt]; omega)
            (by rw [hl_toInt, hd_toInt]; omega)
          rw [hsum, hl_toInt, hd_toInt, i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)]
          omega
        have hmid_toInt : (Int64.ofInt midNat).toInt = (midNat : Int) :=
          i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)
        have htn_mid : (Int64.ofInt midNat).toInt.toNat = midNat := by rw [hmid_toInt]; omega
        have hget : sliceGet sel (Int64.ofInt midNat) = .ok (sel[midNat]'hmid_lt_sz) := by
          have hg := sliceGet_ok sel (Int64.ofInt midNat) (by rw [hmid_toInt]; omega)
            (by rw [htn_mid]; exact hmid_lt_sz)
          simp only [htn_mid] at hg; exact hg
        have hi32_toInt : (i32ToI64 (sel[midNat]'hmid_lt_sz)).toInt = (sel[midNat]'hmid_lt_sz).toInt := by
          unfold i32ToI64
          rw [Int32.toInt_toInt64]
        simp only [hlt_i, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hshr, hmid_eq, hget, bind, pure]
        by_cases hcmp : (sel[midNat]'hmid_lt_sz).toInt < limit.toInt
        · have hcmp_i : i32ToI64 (sel[midNat]'hmid_lt_sz) < limit := by
            rw [Int64.lt_iff_toInt_lt, hi32_toInt]; exact hcmp
          simp only [hcmp_i, ↓reduceIte]
          have hm1 : Int64.ofInt midNat + (1 : I64) = Int64.ofInt (midNat + 1 : Nat) := by
            apply i64_eq_of_toInt_eq
            have h1i : (1 : I64).toInt = 1 := rfl
            have hsum := i64_add_toInt (a := Int64.ofInt midNat) (b := (1 : I64))
              (by unfold i64MinInt; rw [hmid_toInt, h1i]; omega)
              (by rw [hmid_toInt, h1i]; omega)
            rw [hsum, hmid_toInt, h1i, i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)]
            omega
          rw [hm1]
          have hL' : ∀ i : Nat, lo ≤ i → i < midNat + 1 → ∀ (hi : i < sel.size),
              (sel[i]'hi).toInt < limit.toInt := by
            intro i hloi hil hi
            have hle := hsort i midNat hloi (by omega) hmid_lt_sz
            omega
          have hdiff' : h - (midNat + 1) < 2 ^ k' := by
            have : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ]; omega
            omega
          exact ih f (midNat + 1) h (by omega) (by omega) hh hdiff' (by omega) hL' hR
        · have hcmp_i : ¬ (i32ToI64 (sel[midNat]'hmid_lt_sz) < limit) := by
            rw [Int64.lt_iff_toInt_lt, hi32_toInt]; exact hcmp
          simp only [hcmp_i, ↓reduceIte]
          have hR' : ∀ i : Nat, midNat ≤ i → ∀ (hi : i < sel.size),
              limit.toInt ≤ (sel[i]'hi).toInt := by
            intro i hmi hi
            have hle := hsort midNat i (by omega) hmi hi
            omega
          have hdiff' : midNat - l < 2 ^ k' := by
            have : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ]; omega
            omega
          exact ih f l midNat hlo (by omega) (by omega) hdiff' (by omega) hL hR'
      · unfold whileLoop
        have heq : l = h := by omega
        subst heq
        have hnlt : ¬ (Int64.ofInt l < Int64.ofInt l) := by
          intro h; rw [Int64.lt_iff_toInt_lt] at h; omega
        simp only [hnlt, decide_false, Bool.not_false, ↓reduceIte, bind, pure]
        exact ⟨l, rfl, hlo, hh, hL, hR⟩

/-- `#no_bounds_check` memory-safety + exact lower-bound binary search theorem for `sel_upper_bound`. -/
theorem sel_upper_bound_safe_and_exact (fuel : Nat) (sel : OdinSlice I32) (lo limit : I64)
    (hsz : (sel.size : Int) ≤ i64MaxInt)
    (hlo0 : 0 ≤ lo.toInt) (hlo_le : lo.toInt.toNat ≤ sel.size)
    (hsort : IsSortedFrom sel lo.toInt.toNat)
    (hfuel : fuel ≥ 64) :
    ∃ idx : Nat,
      sel_upper_bound fuel sel lo limit = .ok (Int64.ofInt idx) ∧
      IsLowerBound sel lo.toInt.toNat limit.toInt idx := by
  unfold sel_upper_bound
  rw [sliceLen_ok sel hsz]
  have hlo_nneg : ¬ (lo < (0 : I64)) := by
    rw [Int64.lt_iff_toInt_lt]; have : (0 : I64).toInt = 0 := rfl; omega
  have hlen_toInt : (Int64.ofInt sel.size).toInt = (sel.size : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz
  by_cases hge : lo.toInt.toNat = sel.size
  · have hge_i : lo ≥ Int64.ofInt sel.size := by
      change Int64.ofInt sel.size ≤ lo; rw [Int64.le_iff_toInt_le, hlen_toInt]; omega
    simp only [hlo_nneg, hge_i, ↓reduceIte, bind, pure]
    refine ⟨sel.size, rfl, ?_, Nat.le_refl _, ?_, ?_⟩
    · omega
    · intro i h1 h2; omega
    · intro i h1 hi; omega
  · have hnge_i : ¬ (lo ≥ Int64.ofInt sel.size) := by
      change ¬ (Int64.ofInt sel.size ≤ lo); rw [Int64.le_iff_toInt_le, hlen_toInt]; omega
    have hlo_eq : lo = Int64.ofInt lo.toInt.toNat := by
      apply i64_eq_of_toInt_eq
      rw [i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)]
      omega
    have hdiff : sel.size - lo.toInt.toNat < 2 ^ 63 := by
      unfold i64MaxInt at hsz; omega
    rcases sel_upper_bound_loop sel lo.toInt.toNat limit hsz hsort 63 fuel
        lo.toInt.toNat sel.size (Nat.le_refl _) hlo_le (Nat.le_refl _) hdiff hfuel
        (fun i h1 h2 => by omega) (fun i h1 hi => by omega) with ⟨idx, hloop, hlb⟩
    refine ⟨idx, ?_, hlb⟩
    simp only [hlo_nneg, hnge_i, ↓reduceIte, bind, pure]
    simp only [bind, pure] at hloop
    rw [hlo_eq, hloop]

/-- Machine-checked fix theorem for patched `#no_bounds_check` `batch.odin:sel_upper_bound`:
    negative `lo < 0` cleanly returns `.ok 0`, `lo ≥ len(sel)` cleanly returns `.ok len(sel)`
    (eliminating the negative-`lo` OOB UB on `sel_upper_bound 4 #[0] (-2) 0`). -/
theorem sel_upper_bound_bounds_guarded_fixed :
    (∀ (fuel : Nat) (sel : OdinSlice I32) (lo limit : I64),
      (sel.size : Int) ≤ i64MaxInt →
      (lo.toInt < 0 → sel_upper_bound fuel sel lo limit = .ok (0 : I64)) ∧
      ((sel.size : Int) ≤ lo.toInt → sel_upper_bound fuel sel lo limit = .ok (Int64.ofInt sel.size))) ∧
    sel_upper_bound 4 #[0] (-2 : I64) (0 : I64) = .ok (0 : I64) := by
  refine ⟨?_, by decide⟩
  intro fuel sel lo limit hsz
  constructor
  · intro hneg
    unfold sel_upper_bound
    have hlt : lo < (0 : I64) := by rw [Int64.lt_iff_toInt_lt]; have : (0 : I64).toInt = 0 := rfl; omega
    simp only [hlt, ↓reduceIte, pure]
  · intro hge
    unfold sel_upper_bound
    have hnn : ¬ (lo < (0 : I64)) := by rw [Int64.lt_iff_toInt_lt]; have : (0 : I64).toInt = 0 := rfl; omega
    have hlen_toInt : (Int64.ofInt sel.size).toInt = (sel.size : Int) :=
      i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz
    have hge_i : lo ≥ Int64.ofInt sel.size := by
      change Int64.ofInt sel.size ≤ lo; rw [Int64.le_iff_toInt_le, hlen_toInt]; omega
    simp only [hnn, sliceLen_ok sel hsz, hge_i, ↓reduceIte, bind, pure]

/-! ### Part 8: `snappy_peek_u32` universal UB-freedom & exact binary decoding spec -/

private def snappyVarintCond (src : OdinSlice U8) : I64 → Result Bool :=
  fun (__cst_29 : I64) => do
    let p : I64 := __cst_29
    pure (decide (p < (← sliceLen src)))

private def snappyVarintBody (src : OdinSlice U8) :
    I64 → Result (LoopStep I64 (U32 × OdinBool)) :=
  fun (__bst_30 : I64) => do
    let mut p : I64 := __bst_30
    let __init_31 : U8 := (← sliceGet src p)
    let mut b : U8 := __init_31
    let __asgn_32 : I64 := (1 : I64)
    let __upd_33 : I64 := (p + __asgn_32)
    p := __upd_33
    if ((b &&& (128 : U8)) == (0 : U8)) then do
      return LoopStep.brk p
    if (p >= (10 : I64)) then do
      return LoopStep.ret ((0 : U32), false)
    return LoopStep.cont p

private theorem snappy_varint_loop (src : OdinSlice U8)
    (hsz : (src.size : Int) ≤ i64MaxInt - 16) :
    ∀ (rem fuel p : Nat),
      p < 10 →
      p + rem = 10 →
      rem + 1 ≤ fuel →
      whileLoop (ρ := U32 × OdinBool) fuel (snappyVarintCond src) (snappyVarintBody src) (Int64.ofInt p) =
      match snappySkipVarintAux src p rem with
      | some pEnd => .ok (.done (Int64.ofInt pEnd))
      | none      => .ok (.ret ((0 : U32), false)) := by
  intro rem
  induction rem with
  | zero =>
    intro fuel p hp10 hsum _
    omega
  | succ r ih =>
    intro fuel p hp10 hsum hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      unfold snappySkipVarintAux
      have hsz_le : (src.size : Int) ≤ i64MaxInt := by omega
      have hlen_ok := sliceLen_ok src hsz_le
      have hp_toInt : (Int64.ofInt p).toInt = (p : Int) :=
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
      have hlen_toInt : (Int64.ofInt src.size).toInt = (src.size : Int) :=
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz_le
      by_cases hlt : p < src.size
      · have hlt_i : Int64.ofInt p < Int64.ofInt src.size := by
          rw [Int64.lt_iff_toInt_lt, hp_toInt, hlen_toInt]; omega
        have hcond_t : snappyVarintCond src (Int64.ofInt p) = .ok true := by
          unfold snappyVarintCond; dsimp only; rw [hlen_ok]; simp only [hlt_i, decide_true, bind, pure]
        have htn_p : (Int64.ofInt p).toInt.toNat = p := by rw [hp_toInt]; omega
        have hget : sliceGet src (Int64.ofInt p) = .ok (src[p]'hlt) := by
          have hg := sliceGet_ok src (Int64.ofInt p) (by rw [hp_toInt]; omega)
            (by rw [htn_p]; exact hlt)
          simp only [htn_p] at hg; exact hg
        have hp1 : Int64.ofInt p + (1 : I64) = Int64.ofInt (p + 1 : Nat) := by
          apply i64_eq_of_toInt_eq
          have h1i : (1 : I64).toInt = 1 := rfl
          have hsum' := i64_add_toInt (a := Int64.ofInt p) (b := (1 : I64))
            (by unfold i64MinInt; rw [hp_toInt, h1i]; omega)
            (by unfold i64MaxInt; rw [hp_toInt, h1i]; omega)
          rw [hsum', hp_toInt, h1i, i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
          omega
        simp only [hlt, ↓reduceDIte]
        by_cases hterm : (src[p]'hlt &&& (128 : U8)) = (0 : U8)
        · have htermB : ((src[p]'hlt &&& (128 : U8)) == (0 : U8)) = true := by
            rw [beq_iff_eq]; exact hterm
          have hbody_brk : snappyVarintBody src (Int64.ofInt p) = .ok (.brk (Int64.ofInt (p + 1 : Nat))) := by
            unfold snappyVarintBody; dsimp only; rw [hget]; simp only [hp1, htermB, ↓reduceIte, bind, pure]
          have htermB2 : ((src[p]'hlt &&& (0x80 : U8)) == (0 : U8)) = true := htermB
          simp only [htermB2, ↓reduceIte]
          exact whileLoop_succ_brk hcond_t hbody_brk
        · have htermB : ((src[p]'hlt &&& (128 : U8)) == (0 : U8)) = false := by
            rw [beq_eq_false_iff_ne]; exact hterm
          have htermB2 : ((src[p]'hlt &&& (0x80 : U8)) == (0 : U8)) = false := htermB
          simp only [htermB2, Bool.false_eq_true, ↓reduceIte]
          have hp1_toInt : (Int64.ofInt (p + 1 : Nat)).toInt = ((p + 1 : Nat) : Int) :=
            i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
          by_cases h10 : p + 1 ≥ 10
          · have h10_i : Int64.ofInt (p + 1 : Nat) ≥ (10 : I64) := by
              change (10 : I64) ≤ Int64.ofInt (p + 1 : Nat)
              rw [Int64.le_iff_toInt_le, hp1_toInt]; have : (10 : I64).toInt = 10 := rfl; omega
            have hbody_ret : snappyVarintBody src (Int64.ofInt p) = .ok (.ret ((0 : U32), false)) := by
              unfold snappyVarintBody; dsimp only; rw [hget]; simp only [hp1, htermB, Bool.false_eq_true, h10_i, ↓reduceIte, bind, pure]
            simp only [h10, ↓reduceIte]
            exact whileLoop_succ_ret hcond_t hbody_ret
          · have h10_i : ¬ (Int64.ofInt (p + 1 : Nat) ≥ (10 : I64)) := by
              change ¬ ((10 : I64) ≤ Int64.ofInt (p + 1 : Nat))
              rw [Int64.le_iff_toInt_le, hp1_toInt]; have : (10 : I64).toInt = 10 := rfl; omega
            have hbody_cont : snappyVarintBody src (Int64.ofInt p) = .ok (.cont (Int64.ofInt (p + 1 : Nat))) := by
              unfold snappyVarintBody; dsimp only; rw [hget]; simp only [hp1, htermB, Bool.false_eq_true, h10_i, ↓reduceIte, bind, pure]
            simp only [h10, ↓reduceIte]
            rw [whileLoop_succ_cont hcond_t hbody_cont]
            exact ih f (p + 1) (by omega) (by omega) (by omega)
      · have hnlt_i : ¬ (Int64.ofInt p < Int64.ofInt src.size) := by
          rw [Int64.lt_iff_toInt_lt, hp_toInt, hlen_toInt]; omega
        have hcond_f : snappyVarintCond src (Int64.ofInt p) = .ok false := by
          unfold snappyVarintCond; dsimp only; rw [hlen_ok]; simp only [hnlt_i, decide_false, bind, pure]
        simp only [hlt, ↓reduceDIte]
        exact whileLoop_succ_false hcond_f

private theorem snappy_varint_le_10 (src : OdinSlice U8) (p rem pEnd : Nat)
    (hsum : p + rem ≤ 10) (h : snappySkipVarintAux src p rem = some pEnd) :
    pEnd ≤ 10 := by
  induction rem generalizing p with
  | zero => simp [snappySkipVarintAux] at h
  | succ r ih =>
    unfold snappySkipVarintAux at h
    by_cases hlt : p < src.size
    · simp only [hlt, ↓reduceDIte] at h
      by_cases ht : ((src[p]'hlt &&& (0x80 : U8)) == (0 : U8)) = true
      · simp only [ht, ↓reduceIte] at h; injection h with heq; omega
      · simp only [ht, ↓reduceIte] at h
        by_cases h10 : p + 1 ≥ 10
        · simp [h10] at h
        · simp only [h10, ↓reduceIte] at h
          exact ih (p + 1) (by omega) h
    · simp only [hlt, ↓reduceDIte] at h; injection h with heq; omega

private theorem snappy_extra_len_lt (src : OdinSlice U8) (p k : Nat) :
    snappyExtraLenAux src p k < 2 ^ (8 * k) := by
  induction k with
  | zero => simp [snappyExtraLenAux]
  | succ j ih =>
    unfold snappyExtraLenAux
    have hpow : 2 ^ (8 * (j + 1)) = 2 ^ (8 * j) * 256 := by
      rw [show 8 * (j + 1) = 8 * j + 8 by omega, Nat.pow_add]
    have hb : (if h : p + j < src.size then (src[p + j]'h).toNat else 0) < 256 := by
      split
      · exact UInt8.toNat_lt _
      · omega
    rw [hpow]
    have hle1 : (if h : p + j < src.size then (src[p + j]'h).toNat else 0) + 1 ≤ 256 := hb
    have hle2 : ((if h : p + j < src.size then (src[p + j]'h).toNat else 0) + 1) * 2 ^ (8 * j) ≤
        256 * 2 ^ (8 * j) := Nat.mul_le_mul_right _ hle1
    have hcomm : 256 * 2 ^ (8 * j) = 2 ^ (8 * j) * 256 := Nat.mul_comm _ _
    have hadd : (if h : p + j < src.size then (src[p + j]'h).toNat else 0) * 2 ^ (8 * j) + 2 ^ (8 * j) =
        ((if h : p + j < src.size then (src[p + j]'h).toNat else 0) + 1) * 2 ^ (8 * j) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hlt1 : snappyExtraLenAux src p j +
        (if h : p + j < src.size then (src[p + j]'h).toNat else 0) * 2 ^ (8 * j) <
        2 ^ (8 * j) + (if h : p + j < src.size then (src[p + j]'h).toNat else 0) * 2 ^ (8 * j) :=
      Nat.add_lt_add_right ih _
    have hlt2 : 2 ^ (8 * j) + (if h : p + j < src.size then (src[p + j]'h).toNat else 0) * 2 ^ (8 * j) ≤
        2 ^ (8 * j) * 256 := by
      have : 2 ^ (8 * j) + (if h : p + j < src.size then (src[p + j]'h).toNat else 0) * 2 ^ (8 * j) =
          ((if h : p + j < src.size then (src[p + j]'h).toNat else 0) + 1) * 2 ^ (8 * j) := by
        rw [Nat.add_comm, hadd]
      rw [this, ← hcomm]
      exact hle2
    exact Nat.lt_of_lt_of_le hlt1 hlt2

private theorem i64_or_shl_u8 (acc : Nat) (k : Nat) (byte : U8)
    (hk : k < 4) (hacc : acc < 2 ^ (8 * k)) :
    (Int64.ofInt (acc : Nat) ||| Int64.ofInt ((byte.toNat * 2 ^ (8 * k) : Nat) : Int)) =
      Int64.ofInt ((acc + byte.toNat * 2 ^ (8 * k) : Nat) : Int) := by
  apply i64_eq_of_toInt_eq
  have hb := byte.toNat_lt
  have hpow_le : 2 ^ (8 * k) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul_lt : byte.toNat * 2 ^ (8 * k) < 2 ^ 32 := by
    have h1 : byte.toNat * 2 ^ (8 * k) ≤ byte.toNat * 2 ^ 24 := Nat.mul_le_mul_left _ hpow_le
    have h2 : byte.toNat * 2 ^ 24 < 256 * 2 ^ 24 := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos 24)
    have h3 : 256 * 2 ^ 24 = 2 ^ 32 := by
      have : (256 : Nat) = 2 ^ 8 := rfl
      rw [this, ← Nat.pow_add]
    omega
  have hsum_lt : acc + byte.toNat * 2 ^ (8 * k) < 2 ^ 33 := by
    have h1 : 2 ^ 24 < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 2 ^ 32 + 2 ^ 32 = 2 ^ 33 := by
      have : 2 ^ 33 = 2 ^ 32 * 2 := Nat.pow_succ 2 32
      omega
    omega
  have hnat_or : acc ||| (byte.toNat * 2 ^ (8 * k)) = acc + byte.toNat * 2 ^ (8 * k) := by
    rw [Nat.or_comm, Nat.add_comm]
    exact nat_or_two_pow_mul_add byte.toNat acc (8 * k) hacc
  have hbv : (Int64.ofInt (acc : Nat) ||| Int64.ofInt ((byte.toNat * 2 ^ (8 * k) : Nat) : Int)).toBitVec =
      (Int64.ofInt ((acc + byte.toNat * 2 ^ (8 * k) : Nat) : Int)).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 64 (acc : Nat) ||| BitVec.ofInt 64 ((byte.toNat * 2 ^ (8 * k) : Nat) : Int)).toNat =
      (BitVec.ofInt 64 ((acc + byte.toNat * 2 ^ (8 * k) : Nat) : Int)).toNat
    have hlt64_1 : acc < 2 ^ 64 :=
      Nat.lt_of_lt_of_le hacc (Nat.le_trans hpow_le (Nat.pow_le_pow_right (by omega) (by omega)))
    have hlt64_2 : byte.toNat * 2 ^ (8 * k) < 2 ^ 64 :=
      Nat.lt_trans hmul_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    have hlt64_3 : acc + byte.toNat * 2 ^ (8 * k) < 2 ^ 64 :=
      Nat.lt_trans hsum_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    rw [BitVec.toNat_or, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt64_1, Nat.mod_eq_of_lt hlt64_2, Nat.mod_eq_of_lt hlt64_3]
    exact hnat_or
  exact congrArg BitVec.toInt hbv

private def snappyExtraBody (src : OdinSlice U8) :
    I64 → (I64 × I64 × I64 × I64 × U8) → Result (LoopStep (I64 × I64 × I64 × I64 × U8) (U32 × OdinBool)) :=
  fun (k : I64) (__bst_44 : I64 × I64 × I64 × I64 × U8) => do
    let (__bst_44_code, __bst_44_extra, __bst_44_lit_len, __bst_44_p, __bst_44_tag) := __bst_44
    let mut code : I64 := __bst_44_code
    let mut extra : I64 := __bst_44_extra
    let mut lit_len : I64 := __bst_44_lit_len
    let mut p : I64 := __bst_44_p
    let mut tag : U8 := __bst_44_tag
    let __asgn_45 : I64 := (← i64Shl (u8ToI64 (← sliceGet src (p + k))) (u64ToI64 (i64ToU64 ((8 : I64) * k))))
    let __upd_46 : I64 := (lit_len ||| __asgn_45)
    lit_len := __upd_46
    return LoopStep.cont (code, extra, lit_len, p, tag)

private theorem snappy_extra_loop (src : OdinSlice U8) (codeI extraI : I64) (tag : U8)
    (p1 : Nat) (extra : Nat)
    (hp1_le11 : p1 ≤ 11) (hextra : extra ≤ 4) (hfit : p1 + extra ≤ src.size)
    (cur rem : Nat) (hcur_rem : cur + rem = extra) :
    rangeLoopNat (ρ := U32 × OdinBool) (cur : Int) rem
      (codeI, extraI, Int64.ofInt (snappyExtraLenAux src p1 cur), Int64.ofInt p1, tag)
      (snappyExtraBody src) =
    .ok (.done (codeI, extraI, Int64.ofInt (snappyExtraLenAux src p1 extra), Int64.ofInt p1, tag)) := by
  induction rem generalizing cur with
  | zero =>
    have heq : cur = extra := by omega
    subst heq; rfl
  | succ r ih =>
    have hcur_lt4 : cur < 4 := by omega
    have hcur_toInt : (Int64.ofInt (cur : Int)).toInt = (cur : Int) :=
      i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    have hp1_toInt : (Int64.ofInt p1).toInt = (p1 : Int) :=
      i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    have hpk_toInt : (Int64.ofInt p1 + Int64.ofInt (cur : Int)).toInt = (p1 + cur : Nat) := by
      have hsum := i64_add_toInt (a := Int64.ofInt p1) (b := Int64.ofInt (cur : Int))
        (by unfold i64MinInt; rw [hp1_toInt, hcur_toInt]; omega)
        (by unfold i64MaxInt; rw [hp1_toInt, hcur_toInt]; omega)
      rw [hsum, hp1_toInt, hcur_toInt]; omega
    have hpk_lt : p1 + cur < src.size := by omega
    have htn_pk : (Int64.ofInt p1 + Int64.ofInt (cur : Int)).toInt.toNat = p1 + cur := by
      rw [hpk_toInt]; omega
    have hget : sliceGet src (Int64.ofInt p1 + Int64.ofInt (cur : Int)) = .ok (src[p1 + cur]'hpk_lt) := by
      have hg := sliceGet_ok src (Int64.ofInt p1 + Int64.ofInt (cur : Int)) (by rw [hpk_toInt]; omega)
        (by rw [htn_pk]; exact hpk_lt)
      simp only [htn_pk] at hg; exact hg
    have hsh_arg : u64ToI64 (i64ToU64 ((8 : I64) * Int64.ofInt (cur : Int))) =
        Int64.ofInt ((8 * cur : Nat) : Int) := by
      have h8k : ((8 : I64) * Int64.ofInt (cur : Int)).toInt = (8 * cur : Nat) := by
        rw [Int64.toInt_mul, hcur_toInt]
        have h8i : (8 : I64).toInt = 8 := rfl
        rw [h8i, Int.bmod_eq_of_le] <;> omega
      have hid : u64ToI64 (i64ToU64 ((8 : I64) * Int64.ofInt (cur : Int))) =
          (8 : I64) * Int64.ofInt (cur : Int) := by
        cases ((8 : I64) * Int64.ofInt (cur : Int)); rfl
      rw [hid]
      apply i64_eq_of_toInt_eq
      rw [h8k, i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
    have hshl : i64Shl (u8ToI64 (src[p1 + cur]'hpk_lt)) (Int64.ofInt ((8 * cur : Nat) : Int)) =
        .ok (Int64.ofInt (((src[p1 + cur]'hpk_lt).toNat * 2 ^ (8 * cur) : Nat) : Int)) := by
      unfold i64Shl
      have hsh_toInt : (Int64.ofInt ((8 * cur : Nat) : Int)).toInt = (8 * cur : Nat) :=
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
      rw [hsh_toInt]
      have hcond : (decide (((8 * cur : Nat) : Int) < 0) || decide (((8 * cur : Nat) : Int) ≥ 64)) = false := by
        have h1 : ¬ (((8 * cur : Nat) : Int) < 0) := by omega
        have h2 : ¬ (((8 * cur : Nat) : Int) ≥ 64) := by omega
        simp only [h1, h2, decide_false, Bool.or_false]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply i64_eq_of_toInt_eq
      have hbv : (u8ToI64 (src[p1 + cur]'hpk_lt) <<< Int64.ofInt ((8 * cur : Nat) : Int)).toBitVec =
          (Int64.ofInt (((src[p1 + cur]'hpk_lt).toNat * 2 ^ (8 * cur) : Nat) : Int)).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        have hb := (src[p1 + cur]'hpk_lt).toNat_lt
        have hpow_le : 2 ^ (8 * cur) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul_lt64 : (src[p1 + cur]'hpk_lt).toNat * 2 ^ (8 * cur) < 2 ^ 64 := by
          have h1 : (src[p1 + cur]'hpk_lt).toNat * 2 ^ (8 * cur) ≤ 256 * 2 ^ 24 :=
            Nat.mul_le_mul (by omega) hpow_le
          have h2 : 256 * 2 ^ 24 = 2 ^ 32 := by
            have : (256 : Nat) = 2 ^ 8 := rfl
            rw [this, ← Nat.pow_add]
          have h3 : 2 ^ 32 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        rw [Int64.toBitVec_shiftLeft]
        have hsmod : (Int64.ofInt ((8 * cur : Nat) : Int)).toBitVec.smod 64 =
            BitVec.ofNat 64 (8 * cur) := by
          rcases (by omega : cur = 0 ∨ cur = 1 ∨ cur = 2 ∨ cur = 3) with rfl | rfl | rfl | rfl <;> rfl
        rw [hsmod]
        have hsh_nat : (BitVec.ofNat 64 (src[p1 + cur]'hpk_lt).toNat <<< BitVec.ofNat 64 (8 * cur)).toNat =
            (BitVec.ofNat 64 (src[p1 + cur]'hpk_lt).toNat <<< (8 * cur : Nat)).toNat := by
          rcases (by omega : cur = 0 ∨ cur = 1 ∨ cur = 2 ∨ cur = 3) with rfl | rfl | rfl | rfl <;> rfl
        change (BitVec.ofNat 64 (src[p1 + cur]'hpk_lt).toNat <<< BitVec.ofNat 64 (8 * cur)).toNat =
          (BitVec.ofInt 64 (((src[p1 + cur]'hpk_lt).toNat * 2 ^ (8 * cur) : Nat) : Int)).toNat
        have hb64 : (src[p1 + cur]'hpk_lt).toNat < 2 ^ 64 :=
          Nat.lt_trans hb (by decide : 256 < 2 ^ 64)
        rw [hsh_nat, BitVec.ofInt_natCast, BitVec.toNat_shiftLeft,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hb64, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt hmul_lt64]
      exact congrArg BitVec.toInt hbv
    have hor := i64_or_shl_u8 (snappyExtraLenAux src p1 cur) cur (src[p1 + cur]'hpk_lt)
      hcur_lt4 (snappy_extra_len_lt src p1 cur)
    have hstep_aux : snappyExtraLenAux src p1 cur + (src[p1 + cur]'hpk_lt).toNat * 2 ^ (8 * cur) =
        snappyExtraLenAux src p1 (cur + 1) := by
      rw [snappyExtraLenAux.eq_2]
      simp only [hpk_lt, ↓reduceDIte]
    have hbody_step : snappyExtraBody src (Int64.ofInt (cur : Int))
      (codeI, extraI, Int64.ofInt (snappyExtraLenAux src p1 cur), Int64.ofInt p1, tag) =
      .ok (.cont (codeI, extraI, Int64.ofInt (snappyExtraLenAux src p1 (cur + 1)), Int64.ofInt p1, tag)) := by
      unfold snappyExtraBody
      dsimp only
      rw [hget]
      simp only [hsh_arg, hshl, bind, pure]
      rw [hor, hstep_aux]
    rw [rangeLoopNat_succ_cont hbody_step]
    have hcast : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
    rw [hcast]
    exact ih (cur + 1) (by omega)

/-- Universal UB-freedom & exact binary decoding theorem for `snappy_peek_u32`:
    for EVERY byte slice `src` (`src.size ≤ i64Max - 16`) and `fuel ≥ 11`,
    `snappy_peek_u32` never panics/UBs and agrees exactly with `snappyPeekU32Spec`. -/
theorem snappy_peek_u32_exact (fuel : Nat) (src : OdinSlice U8)
    (hsz : (src.size : Int) ≤ i64MaxInt - 16) (hfuel : fuel ≥ 11) :
    snappy_peek_u32 fuel src = snappyPeekU32Result src := by
  unfold snappy_peek_u32 snappyPeekU32Result snappyPeekU32Spec
  have hsz_le : (src.size : Int) ≤ i64MaxInt := by omega
  have hvar := snappy_varint_loop src hsz 10 fuel 0 (by omega) rfl hfuel
  have h0eq : (0 : I64) = Int64.ofInt (0 : Nat) := rfl
  simp only [h0eq] at *
  have hvar_eq : whileLoop (ρ := U32 × OdinBool) fuel
      (fun (__cst_29 : I64) => do
        let p : I64 := __cst_29
        pure (p < (← sliceLen src)))
      (fun (__bst_30 : I64) => do
        let mut p : I64 := __bst_30
        let __init_31 : U8 := (← sliceGet src p)
        let mut b : U8 := __init_31
        let __asgn_32 : I64 := (1 : I64)
        let __upd_33 : I64 := (p + __asgn_32)
        p := __upd_33
        if ((b &&& (128 : U8)) == (0 : U8)) then do
          return LoopStep.brk p
        if (p >= (10 : I64)) then do
          return LoopStep.ret ((0 : U32), false)
        return LoopStep.cont p)
      (Int64.ofInt (0 : Nat)) =
      whileLoop (ρ := U32 × OdinBool) fuel (snappyVarintCond src) (snappyVarintBody src) (Int64.ofInt (0 : Nat)) := rfl
  rw [hvar_eq, hvar]
  cases hv : snappySkipVarintAux src 0 10 with
  | none => rfl
  | some p0 =>
    have hp0_le10 : p0 ≤ 10 := snappy_varint_le_10 src 0 10 p0 (by omega) hv
    have hp0_toInt : (Int64.ofInt p0).toInt = (p0 : Int) :=
      i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    have hlen_toInt : (Int64.ofInt src.size).toInt = (src.size : Int) :=
      i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hsz_le
    have hbody_extra_eq : (fun (k : I64) (__bst_44 : I64 × I64 × I64 × I64 × U8) => do
        let (__bst_44_code, __bst_44_extra, __bst_44_lit_len, __bst_44_p, __bst_44_tag) := __bst_44
        let mut code : I64 := __bst_44_code
        let mut extra : I64 := __bst_44_extra
        let mut lit_len : I64 := __bst_44_lit_len
        let mut p : I64 := __bst_44_p
        let mut tag : U8 := __bst_44_tag
        let __asgn_45 : I64 := (← i64Shl (u8ToI64 (← sliceGet src (p + k))) (u64ToI64 (i64ToU64 ((8 : I64) * k))))
        let __upd_46 : I64 := (lit_len ||| __asgn_45)
        lit_len := __upd_46
        return LoopStep.cont (ρ := U32 × OdinBool) (code, extra, lit_len, p, tag)) =
        snappyExtraBody src := rfl
    rw [hbody_extra_eq]
    simp only [sliceLen_ok src hsz_le, bind, pure]
    by_cases htag : p0 < src.size
    · have hnge : ¬ (Int64.ofInt p0 ≥ Int64.ofInt src.size) := by
        change ¬ (Int64.ofInt src.size ≤ Int64.ofInt p0)
        rw [Int64.le_iff_toInt_le, hp0_toInt, hlen_toInt]; omega
      have htn_p0 : (Int64.ofInt p0).toInt.toNat = p0 := by rw [hp0_toInt]; omega
      have hget_tag : sliceGet src (Int64.ofInt p0) = .ok (src[p0]'htag) := by
        have hg := sliceGet_ok src (Int64.ofInt p0) (by rw [hp0_toInt]; omega)
          (by rw [htn_p0]; exact htag)
        simp only [htn_p0] at hg; exact hg
      have hp1_eq : Int64.ofInt p0 + (1 : I64) = Int64.ofInt (p0 + 1 : Nat) := by
        apply i64_eq_of_toInt_eq
        have h1i : (1 : I64).toInt = 1 := rfl
        have hsum := i64_add_toInt (a := Int64.ofInt p0) (b := (1 : I64))
          (by unfold i64MinInt; rw [hp0_toInt, h1i]; omega)
          (by unfold i64MaxInt; rw [hp0_toInt, h1i]; omega)
        rw [hsum, hp0_toInt, h1i, i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
        omega
      rw [dif_pos htag]
      simp only [hnge, ↓reduceIte, hget_tag, hp1_eq]
      by_cases hlit : ((src[p0]'htag &&& (3 : U8)) != (0 : U8)) = true
      · simp only [hlit, ↓reduceIte]
      · have hlit_f : ((src[p0]'htag &&& (3 : U8)) != (0 : U8)) = false :=
          Bool.eq_false_iff.mpr hlit
        simp only [hlit_f, Bool.false_eq_true, ↓reduceIte]
        have hshr2 : u8Shr (src[p0]'htag) (2 : U8) = .ok ((src[p0]'htag) >>> (2 : U8)) := by
          unfold u8Shr
          have h2 : ¬ ((2 : U8).toNat ≥ 8) := by decide
          simp [h2]
        rw [hshr2]
        simp only [bind, pure]
        have hcode_lt64 : ((src[p0]'htag) >>> (2 : U8)).toNat < 64 := by
          change ((src[p0]'htag).toBitVec >>> (2 : Nat)).toNat < 64
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          have : (src[p0]'htag).toBitVec.toNat < 256 := (src[p0]'htag).toNat_lt
          omega
        have hcode_toInt : (u8ToI64 ((src[p0]'htag) >>> (2 : U8))).toInt = (((src[p0]'htag) >>> (2 : U8)).toNat : Int) := by
          unfold u8ToI64
          exact i64_toInt_ofNat_small (by unfold i64MaxInt; omega)
        have hp1_toInt : (Int64.ofInt (p0 + 1 : Nat)).toInt = ((p0 + 1 : Nat) : Int) :=
          i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
        by_cases hc60 : ((src[p0]'htag) >>> (2 : U8)).toNat < 60
        · have hc60_i : u8ToI64 ((src[p0]'htag) >>> (2 : U8)) < (60 : I64) := by
            rw [Int64.lt_iff_toInt_lt, hcode_toInt]; have : (60 : I64).toInt = 60 := rfl; omega
          simp only [hc60, hc60_i, ↓reduceIte]
          have hll_toInt : (u8ToI64 ((src[p0]'htag) >>> (2 : U8)) + (1 : I64)).toInt =
              (((src[p0]'htag) >>> (2 : U8)).toNat + 1 : Nat) := by
            have h1i : (1 : I64).toInt = 1 := rfl
            have hsum := i64_add_toInt (a := u8ToI64 ((src[p0]'htag) >>> (2 : U8))) (b := (1 : I64))
              (by unfold i64MinInt; rw [hcode_toInt, h1i]; omega)
              (by unfold i64MaxInt; rw [hcode_toInt, h1i]; omega)
            rw [hsum, hcode_toInt, h1i]; omega
          have hp1_4_toInt : (Int64.ofInt (p0 + 1 : Nat) + (4 : I64)).toInt = (p0 + 1 + 4 : Nat) := by
            have h4i : (4 : I64).toInt = 4 := rfl
            have hsum := i64_add_toInt (a := Int64.ofInt (p0 + 1 : Nat)) (b := (4 : I64))
              (by unfold i64MinInt; rw [hp1_toInt, h4i]; omega)
              (by unfold i64MaxInt; rw [hp1_toInt, h4i]; omega)
            rw [hsum, hp1_toInt, h4i]; omega
          by_cases hll4 : ((src[p0]'htag) >>> (2 : U8)).toNat + 1 ≥ 4
          · have hnll4 : ¬ (u8ToI64 ((src[p0]'htag) >>> (2 : U8)) + (1 : I64) < (4 : I64)) := by
              rw [Int64.lt_iff_toInt_lt, hll_toInt]; have : (4 : I64).toInt = 4 := rfl; omega
            simp only [hnll4, ↓reduceIte]
            by_cases h4fit : p0 + 1 + 4 ≤ src.size
            · have hngt4 : ¬ (Int64.ofInt (p0 + 1 : Nat) + (4 : I64) > Int64.ofInt src.size) := by
                change ¬ (Int64.ofInt src.size < _)
                rw [Int64.lt_iff_toInt_lt, hlen_toInt, hp1_4_toInt]; omega
              have hboth : ((src[p0]'htag) >>> (2 : U8)).toNat + 1 ≥ 4 ∧ p0 + 1 + 4 ≤ src.size := ⟨hll4, h4fit⟩
              have htn_p1 : (Int64.ofInt (p0 + 1 : Nat)).toInt.toNat = p0 + 1 := by rw [hp1_toInt]; omega
              have hu32 := u32le_exact src (Int64.ofInt (p0 + 1 : Nat)) hsz_le
                (by rw [hp1_toInt]; omega) (by rw [htn_p1]; exact h4fit)
              have hu32' : u32le src (Int64.ofInt (p0 + 1 : Nat)) = .ok (leU32At src (p0 + 1) h4fit) := by
                simp only [htn_p1] at hu32; exact hu32
              simp only [hboth, ↓reduceDIte, hngt4, decide_false, Bool.false_eq_true, ↓reduceIte, hu32', bind, pure]
              rfl
            · have hgt4 : Int64.ofInt (p0 + 1 : Nat) + (4 : I64) > Int64.ofInt src.size := by
                change Int64.ofInt src.size < _
                rw [Int64.lt_iff_toInt_lt, hlen_toInt, hp1_4_toInt]; omega
              have hnboth : ¬ (((src[p0]'htag) >>> (2 : U8)).toNat + 1 ≥ 4 ∧ p0 + 1 + 4 ≤ src.size) := fun h => h4fit h.2
              simp only [hnboth, ↓reduceDIte, hgt4, decide_true, ↓reduceIte, bind, pure]
          · have hll4_i : u8ToI64 ((src[p0]'htag) >>> (2 : U8)) + (1 : I64) < (4 : I64) := by
              rw [Int64.lt_iff_toInt_lt, hll_toInt]; have : (4 : I64).toInt = 4 := rfl; omega
            have hnboth : ¬ (((src[p0]'htag) >>> (2 : U8)).toNat + 1 ≥ 4 ∧ p0 + 1 + 4 ≤ src.size) := fun h => hll4 h.1
            simp only [hnboth, ↓reduceDIte, hll4_i, ↓reduceIte, bind, pure]
        · have hnc60_i : ¬ (u8ToI64 ((src[p0]'htag) >>> (2 : U8)) < (60 : I64)) := by
            rw [Int64.lt_iff_toInt_lt, hcode_toInt]; have : (60 : I64).toInt = 60 := rfl; omega
          simp only [hc60, hnc60_i, ↓reduceIte]
          have hex_pos : 1 ≤ ((src[p0]'htag) >>> (2 : U8)).toNat - 59 := by omega
          have hex_le4 : ((src[p0]'htag) >>> (2 : U8)).toNat - 59 ≤ 4 := by omega
          have hex_toInt : (u8ToI64 ((src[p0]'htag) >>> (2 : U8)) - (59 : I64)).toInt =
              ((((src[p0]'htag) >>> (2 : U8)).toNat - 59 : Nat) : Int) := by
            have h59 : (59 : I64).toInt = 59 := rfl
            have hsub := i64_sub_toInt (a := u8ToI64 ((src[p0]'htag) >>> (2 : U8))) (b := (59 : I64))
              (by unfold i64MinInt; rw [hcode_toInt, h59]; omega)
              (by unfold i64MaxInt; rw [hcode_toInt, h59]; omega)
            rw [hsub, hcode_toInt, h59]; omega
          have hp1ex_toInt : (Int64.ofInt (p0 + 1 : Nat) + (u8ToI64 ((src[p0]'htag) >>> (2 : U8)) - (59 : I64))).toInt =
              (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) : Nat) := by
            have hsum := i64_add_toInt (a := Int64.ofInt (p0 + 1 : Nat))
              (b := u8ToI64 ((src[p0]'htag) >>> (2 : U8)) - (59 : I64))
              (by unfold i64MinInt; rw [hp1_toInt, hex_toInt]; omega)
              (by unfold i64MaxInt; rw [hp1_toInt, hex_toInt]; omega)
            rw [hsum, hp1_toInt, hex_toInt]; omega
          by_cases hex_gt : p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) > src.size
          · have hex_gt_i : Int64.ofInt (p0 + 1 : Nat) + (u8ToI64 ((src[p0]'htag) >>> (2 : U8)) - (59 : I64)) >
                Int64.ofInt src.size := by
              change Int64.ofInt src.size < _
              rw [Int64.lt_iff_toInt_lt, hlen_toInt, hp1ex_toInt]; omega
            simp only [hex_gt, hex_gt_i, ↓reduceIte, bind, pure]
          · have hex_ngt_i : ¬ (Int64.ofInt (p0 + 1 : Nat) + (u8ToI64 ((src[p0]'htag) >>> (2 : U8)) - (59 : I64)) >
                Int64.ofInt src.size) := by
              change ¬ (Int64.ofInt src.size < _)
              rw [Int64.lt_iff_toInt_lt, hlen_toInt, hp1ex_toInt]; omega
            simp only [hex_gt, hex_ngt_i, ↓reduceIte, rangeLoop]
            have h0lt_ex : ((0 : Nat) : Int) < (u8ToI64 ((src[p0]'htag) >>> (2 : U8)) - (59 : I64)).toInt := by
              rw [hex_toInt]; omega
            have hrem_ex : ((u8ToI64 ((src[p0]'htag) >>> (2 : U8)) - (59 : I64)).toInt - ((0 : Nat) : Int)).toNat =
                ((src[p0]'htag) >>> (2 : U8)).toNat - 59 := by
              rw [hex_toInt]; omega
            have hzero_int : (Int64.ofInt (0 : Nat)).toInt = ((0 : Nat) : Int) := rfl
            have hzero_aux : Int64.ofInt (0 : Nat) = Int64.ofInt (snappyExtraLenAux src (p0 + 1) 0) := rfl
            simp only [hzero_int, h0lt_ex, ↓reduceIte, hrem_ex]
            have hexloop := snappy_extra_loop src (u8ToI64 ((src[p0]'htag) >>> (2 : U8)))
              (u8ToI64 ((src[p0]'htag) >>> (2 : U8)) - (59 : I64)) (src[p0]'htag) (p0 + 1)
              (((src[p0]'htag) >>> (2 : U8)).toNat - 59)
              (by omega) hex_le4 (by omega) 0 (((src[p0]'htag) >>> (2 : U8)).toNat - 59) (by omega)
            rw [hzero_aux, hexloop]
            dsimp only
            have hll_lt : snappyExtraLenAux src (p0 + 1) (((src[p0]'htag) >>> (2 : U8)).toNat - 59) < 2 ^ 32 := by
              have h1 := snappy_extra_len_lt src (p0 + 1) (((src[p0]'htag) >>> (2 : U8)).toNat - 59)
              have h2 : 2 ^ (8 * (((src[p0]'htag) >>> (2 : U8)).toNat - 59)) ≤ 2 ^ 32 :=
                Nat.pow_le_pow_right (by omega) (by omega)
              omega
            have hll_toInt : (Int64.ofInt (snappyExtraLenAux src (p0 + 1) (((src[p0]'htag) >>> (2 : U8)).toNat - 59)) + (1 : I64)).toInt =
                (snappyExtraLenAux src (p0 + 1) (((src[p0]'htag) >>> (2 : U8)).toNat - 59) + 1 : Nat) := by
              have h1i : (1 : I64).toInt = 1 := rfl
              have ha := i64_toInt_ofInt_eq (z := snappyExtraLenAux src (p0 + 1) (((src[p0]'htag) >>> (2 : U8)).toNat - 59))
                (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
              have hsum := i64_add_toInt (a := Int64.ofInt (snappyExtraLenAux src (p0 + 1) (((src[p0]'htag) >>> (2 : U8)).toNat - 59))) (b := (1 : I64))
                (by unfold i64MinInt; rw [ha, h1i]; omega)
                (by unfold i64MaxInt; rw [ha, h1i]; omega)
              rw [hsum, ha, h1i]; omega
            have hp2_eq : Int64.ofInt (p0 + 1 : Nat) + (u8ToI64 ((src[p0]'htag) >>> (2 : U8)) - (59 : I64)) =
                Int64.ofInt (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) : Nat) := by
              apply i64_eq_of_toInt_eq
              rw [hp1ex_toInt, i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)]
            rw [hp2_eq]
            have hp2_toInt : (Int64.ofInt (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) : Nat)).toInt =
                (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) : Nat) :=
              i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
            have hp2_4_toInt : (Int64.ofInt (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) : Nat) + (4 : I64)).toInt =
                (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) + 4 : Nat) := by
              have h4i : (4 : I64).toInt = 4 := rfl
              have hsum := i64_add_toInt (a := Int64.ofInt (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) : Nat)) (b := (4 : I64))
                (by unfold i64MinInt; rw [hp2_toInt, h4i]; omega)
                (by unfold i64MaxInt; rw [hp2_toInt, h4i]; omega)
              rw [hsum, hp2_toInt, h4i]; omega
            by_cases hll4 : snappyExtraLenAux src (p0 + 1) (((src[p0]'htag) >>> (2 : U8)).toNat - 59) + 1 ≥ 4
            · have hnll4 : ¬ (Int64.ofInt (snappyExtraLenAux src (p0 + 1) (((src[p0]'htag) >>> (2 : U8)).toNat - 59)) + (1 : I64) < (4 : I64)) := by
                rw [Int64.lt_iff_toInt_lt, hll_toInt]; have : (4 : I64).toInt = 4 := rfl; omega
              simp only [hnll4, ↓reduceIte]
              by_cases h4fit : p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) + 4 ≤ src.size
              · have hngt4 : ¬ (Int64.ofInt (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) : Nat) + (4 : I64) > Int64.ofInt src.size) := by
                  change ¬ (Int64.ofInt src.size < _)
                  rw [Int64.lt_iff_toInt_lt, hlen_toInt, hp2_4_toInt]; omega
                have hboth : snappyExtraLenAux src (p0 + 1) (((src[p0]'htag) >>> (2 : U8)).toNat - 59) + 1 ≥ 4 ∧
                    p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) + 4 ≤ src.size := ⟨hll4, h4fit⟩
                have htn_p2 : (Int64.ofInt (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) : Nat)).toInt.toNat =
                    p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) := by
                  rw [hp2_toInt]; omega
                have hu32 := u32le_exact src (Int64.ofInt (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) : Nat)) hsz_le
                  (by rw [hp2_toInt]; omega) (by rw [htn_p2]; exact h4fit)
                have hu32' : u32le src (Int64.ofInt (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) : Nat)) =
                    .ok (leU32At src (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59)) h4fit) := by
                  simp only [htn_p2] at hu32; exact hu32
                simp only [hboth, ↓reduceDIte, hngt4, decide_false, Bool.false_eq_true, ↓reduceIte, hu32', bind, pure]
                rfl
              · have hgt4 : Int64.ofInt (p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) : Nat) + (4 : I64) > Int64.ofInt src.size := by
                  change Int64.ofInt src.size < _
                  rw [Int64.lt_iff_toInt_lt, hlen_toInt, hp2_4_toInt]; omega
                have hnboth : ¬ (snappyExtraLenAux src (p0 + 1) (((src[p0]'htag) >>> (2 : U8)).toNat - 59) + 1 ≥ 4 ∧
                    p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) + 4 ≤ src.size) := fun h => h4fit h.2
                simp only [hnboth, ↓reduceDIte, hgt4, decide_true, ↓reduceIte, bind, pure]
            · have hll4_i : Int64.ofInt (snappyExtraLenAux src (p0 + 1) (((src[p0]'htag) >>> (2 : U8)).toNat - 59)) + (1 : I64) < (4 : I64) := by
                rw [Int64.lt_iff_toInt_lt, hll_toInt]; have : (4 : I64).toInt = 4 := rfl; omega
              have hnboth : ¬ (snappyExtraLenAux src (p0 + 1) (((src[p0]'htag) >>> (2 : U8)).toNat - 59) + 1 ≥ 4 ∧
                  p0 + 1 + (((src[p0]'htag) >>> (2 : U8)).toNat - 59) + 4 ≤ src.size) := fun h => hll4 h.1
              simp only [hnboth, ↓reduceDIte, hll4_i, ↓reduceIte, bind, pure]
    · have hge : Int64.ofInt p0 ≥ Int64.ofInt src.size := by
        change Int64.ofInt src.size ≤ Int64.ofInt p0
        rw [Int64.le_iff_toInt_le, hp0_toInt, hlen_toInt]; omega
      simp only [htag, ↓reduceDIte, hge, ↓reduceIte]

theorem snappy_peek_u32_golden_vectors :
    snappy_peek_u32 11 #[4, 12, 0x78, 0x56, 0x34, 0x12] = .ok (0x12345678, true) ∧
    snappy_peek_u32 11 #[64, 0xf0, 63, 0xef, 0xbe, 0xad, 0xde] = .ok (0xdeadbeef, true) ∧
    snappy_peek_u32 11 #[4, 13, 0x78, 0x56, 0x34, 0x12] = .ok (0, false) ∧
    snappy_peek_u32 11 #[3, 8, 1, 2, 3] = .ok (0, false) ∧
    snappy_peek_u32 11 #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0] = .ok (0, false) := by
  decide

end TinyQueryVerified.Stage22ParquetPlainProof
