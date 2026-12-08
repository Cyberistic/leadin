import TinyQueryVerified.Stage2.StridedColCaptured
import TinyQueryVerified.Stage2.StridedColSpec
import LeadinTheory

namespace TinyQueryVerified.Stage2.StridedColProof

open LeadinTrusted
open TinyQueryVerified.Stage2.StridedColCaptured
open TinyQueryVerified.Stage2.StridedColSpec

private theorem int64_nonneg_of_not_lt {x : I64} (h : ¬(x < 0)) : 0 ≤ x.toInt := by
  have h0 : (0 : I64).toInt = 0 := rfl
  have hnot : ¬(x.toInt < (0 : I64).toInt) := fun hlt => h (Int64.lt_iff_toInt_lt.mpr hlt)
  omega

private theorem int64_lt_size_of_not_ge {x : I64} {n : Nat}
    (hx : 0 ≤ x.toInt) (hn : (n : Int) ≤ i64MaxInt) (hge : ¬(x ≥ Int64.ofInt n)) :
    x.toInt.toNat < n := by
  have hmax : i64MaxInt = 2 ^ 63 - 1 := rfl
  have hnot : ¬((Int64.ofInt n).toInt ≤ x.toInt) := fun hle => hge (Int64.le_iff_toInt_le.mpr hle)
  have hof : (Int64.ofInt n).toInt = n := Int64.toInt_ofInt_of_le (by omega) (by omega)
  omega

theorem read_strided_slot_neg_null (buf : OdinSlice I64) (stride : I64)
    (valid : OdinSlice OdinBool) (has_valid : OdinBool) (p : I64) (hp : p < 0) :
    read_strided_slot buf stride valid has_valid p = .ok (0, false) := by
  unfold read_strided_slot
  simp [hp]

theorem read_strided_slot_no_ub (buf : OdinSlice I64) (stride : I64)
    (valid : OdinSlice OdinBool) (has_valid : OdinBool) (p : I64)
    (hbuf : (buf.size : Int) ≤ i64MaxInt)
    (hvalid : (valid.size : Int) ≤ i64MaxInt) :
    ∃ res, read_strided_slot buf stride valid has_valid p = .ok res := by
  unfold read_strided_slot sliceLen sliceGet
  by_cases hp : p < 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    have hp_nonneg := int64_nonneg_of_not_lt hp
    have hnot_v : ¬((valid.size : Int) > i64MaxInt) := by omega
    have hnot_b : ¬((buf.size : Int) > i64MaxInt) := by omega
    by_cases hv : has_valid = true
    · simp only [hv, ↓reduceIte, hnot_v, LeadinTheory.result_bind_ok]
      by_cases hge : p ≥ Int64.ofInt valid.size
      · simp [hge]
      · have hpv := int64_lt_size_of_not_ge hp_nonneg hvalid hge
        have hp_nlt : ¬(p.toInt < 0) := Int.not_lt.mpr hp_nonneg
        simp only [hge, ↓reduceIte, hp_nlt, ↓reduceDIte, hpv, LeadinTheory.result_bind_ok]
        by_cases hval : valid[p.toInt.toNat] = true
        · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hst : stride < 0
          · simp [hst]
          · simp only [hst, ↓reduceIte]
            by_cases hneg : p * stride < 0
            · simp [hneg]
            · simp only [hneg, ↓reduceIte, hnot_b, LeadinTheory.result_bind_ok]
              have hidx_nonneg := int64_nonneg_of_not_lt hneg
              by_cases hib : p * stride ≥ Int64.ofInt buf.size
              · simp [hib]
              · have hpb := int64_lt_size_of_not_ge hidx_nonneg hbuf hib
                have hidx_nlt : ¬((p * stride).toInt < 0) := Int.not_lt.mpr hidx_nonneg
                simp only [hib, hidx_nlt, ↓reduceDIte, hpb, LeadinTheory.result_bind_ok]
                exact ⟨_, rfl⟩
        · have hval_f : valid[p.toInt.toNat] = false := Bool.eq_false_iff.mpr hval
          simp only [hval_f, Bool.not_false, ↓reduceIte]
          exact ⟨_, rfl⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      by_cases hst : stride < 0
      · simp [hst]
      · simp only [hst, ↓reduceIte]
        by_cases hneg : p * stride < 0
        · simp [hneg]
        · simp only [hneg, ↓reduceIte, hnot_b, LeadinTheory.result_bind_ok]
          have hidx_nonneg := int64_nonneg_of_not_lt hneg
          by_cases hib : p * stride ≥ Int64.ofInt buf.size
          · simp [hib]
          · have hpb := int64_lt_size_of_not_ge hidx_nonneg hbuf hib
            have hidx_nlt : ¬((p * stride).toInt < 0) := Int.not_lt.mpr hidx_nonneg
            simp only [hib, hidx_nlt, ↓reduceDIte, hpb, LeadinTheory.result_bind_ok]
            exact ⟨_, rfl⟩

theorem compose_sel_at_no_ub (pi_sel rho : OdinSlice I64) (i : I64)
    (hpi : (pi_sel.size : Int) ≤ i64MaxInt)
    (hrho : (rho.size : Int) ≤ i64MaxInt) :
    ∃ p, compose_sel_at pi_sel rho i = .ok p := by
  unfold compose_sel_at sliceLen sliceGet
  have hnot_rho : ¬((rho.size : Int) > i64MaxInt) := by omega
  have hnot_pi : ¬((pi_sel.size : Int) > i64MaxInt) := by omega
  by_cases hi0 : i < 0
  · simp [hi0]
  · simp only [hi0, ↓reduceIte, hnot_rho, LeadinTheory.result_bind_ok]
    have hi_nonneg := int64_nonneg_of_not_lt hi0
    by_cases hir : i ≥ Int64.ofInt rho.size
    · simp [hir]
    · have hir' := int64_lt_size_of_not_ge hi_nonneg hrho hir
      have hi_nlt : ¬(i.toInt < 0) := Int.not_lt.mpr hi_nonneg
      simp only [hir, ↓reduceIte, hi_nlt, ↓reduceDIte, hir', decide_false,
        LeadinTheory.result_pure_eq, LeadinTheory.result_bind_ok, Bool.false_eq_true]
      by_cases hr0 : rho[i.toInt.toNat] < 0
      · simp only [hr0, ↓reduceIte, LeadinTheory.result_bind_ok]
        exact ⟨_, rfl⟩
      · simp only [hr0, ↓reduceIte, hnot_pi, LeadinTheory.result_bind_ok]
        have hr_nonneg := int64_nonneg_of_not_lt hr0
        by_cases hrpi : rho[i.toInt.toNat] ≥ Int64.ofInt pi_sel.size
        · simp only [hrpi, ↓reduceIte]
          exact ⟨_, rfl⟩
        · have hrpi' := int64_lt_size_of_not_ge hr_nonneg hpi hrpi
          have hr_nlt : ¬(rho[i.toInt.toNat].toInt < 0) := Int.not_lt.mpr hr_nonneg
          simp only [hrpi, ↓reduceIte, hr_nlt, ↓reduceDIte, hrpi', decide_false,
            Bool.false_eq_true]
          exact ⟨_, rfl⟩

theorem reindex_read_slot_no_ub (col : Strided_Col_I64) (rho : OdinSlice I64) (i : I64)
    (hbuf : (col.buf.size : Int) ≤ i64MaxInt)
    (hvalid : (col.valid.size : Int) ≤ i64MaxInt)
    (hsel : (col.sel.size : Int) ≤ i64MaxInt)
    (hrho : (rho.size : Int) ≤ i64MaxInt) :
    ∃ res, reindex_read_slot col rho i = .ok res := by
  obtain ⟨p, hp⟩ := compose_sel_at_no_ub col.sel rho i hsel hrho
  obtain ⟨res, hres⟩ := read_strided_slot_no_ub col.buf col.stride col.valid col.has_valid p hbuf hvalid
  unfold reindex_read_slot
  simp [hp, hres]

theorem eval_reindex_slot_equiv (col : Strided_Col_I64) (rho : OdinSlice I64) (i : I64)
    (hsel : (col.sel.size : Int) ≤ i64MaxInt)
    (hrho : (rho.size : Int) ≤ i64MaxInt) :
    reindex_read_slot col rho i =
      (if i < 0 || i.toInt ≥ rho.size then
        .ok (0, false)
      else
        let r := rho[i.toInt.toNat]!
        if r < 0 || r.toInt ≥ col.sel.size then .ok (0, false)
        else read_strided_slot col.buf col.stride col.valid col.has_valid col.sel[r.toInt.toNat]!) := by
  unfold reindex_read_slot compose_sel_at sliceLen sliceGet
  have hnot_rho : ¬((rho.size : Int) > i64MaxInt) := by omega
  have hnot_sel : ¬((col.sel.size : Int) > i64MaxInt) := by omega
  have hmax : i64MaxInt = 2 ^ 63 - 1 := rfl
  by_cases hi0 : i < 0
  · simp only [hi0, ↓reduceIte]
    exact read_strided_slot_neg_null col.buf col.stride col.valid col.has_valid (-1) (by decide)
  · have hi_nonneg := int64_nonneg_of_not_lt hi0
    have hrho_eq : (Int64.ofInt rho.size).toInt = rho.size :=
      Int64.toInt_ofInt_of_le (by omega) (by omega)
    by_cases hige : i.toInt ≥ rho.size
    · have hige_i64 : i ≥ Int64.ofInt rho.size := Int64.le_iff_toInt_le.mpr (by omega)
      simp only [hi0, ↓reduceIte, hnot_rho, hige_i64, LeadinTheory.result_bind_ok, hige,
        decide_true, Bool.or_true]
      exact read_strided_slot_neg_null col.buf col.stride col.valid col.has_valid (-1) (by decide)
    · have hilt : i.toInt.toNat < rho.size := by omega
      have hige_i64 : ¬(i ≥ Int64.ofInt rho.size) := by
        intro h; have := Int64.le_iff_toInt_le.mp h; omega
      have hi_nlt : ¬(i.toInt < 0) := Int.not_lt.mpr hi_nonneg
      simp only [hi0, ↓reduceIte, hnot_rho, hige_i64, hi_nlt, ↓reduceDIte, hilt,
        LeadinTheory.result_pure_eq, LeadinTheory.result_bind_ok, Bool.false_eq_true,
        hige, decide_false, Bool.or_self]
      have hr_bang : rho[i.toInt.toNat]! = rho[i.toInt.toNat] := getElem!_pos rho i.toInt.toNat hilt
      rw [hr_bang]
      by_cases hr0 : rho[i.toInt.toNat] < 0
      · simp only [hr0, ↓reduceIte, LeadinTheory.result_bind_ok]
        exact read_strided_slot_neg_null col.buf col.stride col.valid col.has_valid (-1) (by decide)
      · have hr_nonneg := int64_nonneg_of_not_lt hr0
        have hsel_eq : (Int64.ofInt col.sel.size).toInt = col.sel.size :=
          Int64.toInt_ofInt_of_le (by omega) (by omega)
        by_cases hrge : rho[i.toInt.toNat].toInt ≥ col.sel.size
        · have hrge_i64 : rho[i.toInt.toNat] ≥ Int64.ofInt col.sel.size :=
            Int64.le_iff_toInt_le.mpr (by omega)
          simp only [hr0, ↓reduceIte, hnot_sel, hrge_i64, LeadinTheory.result_bind_ok,
            hrge, decide_true, Bool.or_true]
          exact read_strided_slot_neg_null col.buf col.stride col.valid col.has_valid (-1) (by decide)
        · have hrlt : rho[i.toInt.toNat].toInt.toNat < col.sel.size := by omega
          have hrge_i64 : ¬(rho[i.toInt.toNat] ≥ Int64.ofInt col.sel.size) := by
            intro h; have := Int64.le_iff_toInt_le.mp h; omega
          have hr_nlt : ¬(rho[i.toInt.toNat].toInt < 0) := Int.not_lt.mpr hr_nonneg
          have hsel_bang : col.sel[rho[i.toInt.toNat].toInt.toNat]! =
              col.sel[rho[i.toInt.toNat].toInt.toNat] :=
            getElem!_pos col.sel rho[i.toInt.toNat].toInt.toNat hrlt
          simp only [hr0, ↓reduceIte, hnot_sel, hrge_i64, hr_nlt, ↓reduceDIte, hrlt,
            LeadinTheory.result_bind_ok, Bool.false_eq_true, hrge, decide_false, Bool.or_self, hsel_bang]

theorem sum_strided_col_no_ub (col : Strided_Col_I64)
    (hbuf : (col.buf.size : Int) ≤ i64MaxInt)
    (hvalid : (col.valid.size : Int) ≤ i64MaxInt)
    (hsel : (col.sel.size : Int) ≤ i64MaxInt) :
    ∃ total, sum_strided_col col = .ok total := by
  unfold sum_strided_col sliceLen rangeLoop
  have hnot_sel : ¬((col.sel.size : Int) > i64MaxInt) := by omega
  have hmax : i64MaxInt = 2 ^ 63 - 1 := rfl
  have hsel_eq : (Int64.ofInt col.sel.size).toInt = col.sel.size :=
    Int64.toInt_ofInt_of_le (by omega) (by omega)
  have h0 : (0 : I64).toInt = 0 := rfl
  simp only [hnot_sel, ↓reduceIte, LeadinTheory.result_bind_ok, h0, hsel_eq]
  by_cases hpos : (0 : Int) < col.sel.size
  · simp only [hpos, ↓reduceIte]
    have hrem : (col.sel.size - (0 : Int)).toNat = col.sel.size := by omega
    rw [hrem]
    apply LeadinTheory.rangeLoopNat_bind_no_ub
    · intro k hk s
      have hk_eq : (Int64.ofInt (0 + ↑k)).toInt = k := by
        rw [Int64.toInt_ofInt_of_le (by omega) (by omega)]
        omega
      have hget : sliceGet col.sel (Int64.ofInt (0 + ↑k)) = .ok col.sel[k] := by
        unfold sliceGet
        rw [hk_eq]
        simp [hk]
      obtain ⟨⟨v, ok⟩, hread⟩ := read_strided_slot_no_ub col.buf col.stride col.valid col.has_valid
        col.sel[k] hbuf hvalid
      simp only [hget, hread, LeadinTheory.result_bind_ok]
      cases ok <;> exact ⟨_, rfl⟩
    · intro out
      cases out <;> exact ⟨_, rfl⟩
  · simp only [hpos, ↓reduceIte, LeadinTheory.result_bind_ok]
    exact ⟨_, rfl⟩

end TinyQueryVerified.Stage2.StridedColProof
