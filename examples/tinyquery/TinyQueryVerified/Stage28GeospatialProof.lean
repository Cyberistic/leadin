import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28GeospatialCaptured
import TinyQueryVerified.Stage28GeospatialSpec

open LeadinTrusted
open TinyQueryVerified.Stage28GeospatialCaptured
open TinyQueryVerified.Stage28GeospatialSpec

namespace TinyQueryVerified.Stage28GeospatialProof

private theorem int64_toInt_ofInt_nat (n : Nat) (hn : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 2 ^ 64 := by decide
  rw [Int.bmod_eq_of_le]
  · unfold i64MaxInt at hn; omega
  · unfold i64MaxInt at hn; omega

private theorem sliceLen_ok {α : Type} (s : Array α) (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt s.size) := by
  unfold sliceLen
  have hnot : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp [hnot]

private theorem sliceGet_ofInt_ok {α : Type} (s : Array α) (i : Nat)
    (hi : i < s.size) (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt (i : Int)) = .ok (s[i]'hi) := by
  unfold sliceGet
  rw [int64_toInt_ofInt_nat i (by omega)]
  have hneg : ¬ ((i : Int) < 0) := by omega
  simp [hneg, hi]

private theorem pointInRing_range_eq (ring : OdinSlice Geo_Point) (lon lat : OdinFloat64)
    (nI : I64)
    (body : I64 → (OdinBool × I64 × I64) → Result (LoopStep (OdinBool × I64 × I64) OdinBool))
    (hstep : ∀ i j (hi : i < ring.size) (hj : j < ring.size) (ins : Bool),
      body (Int64.ofInt (i : Int)) (ins, Int64.ofInt (j : Int), nI) =
      .ok (.cont (if rayEdgeCrosses (ring[i]'hi) (ring[j]'hj) lon lat then !ins else ins,
        Int64.ofInt (i : Int), nI))) :
    ∀ rem i j (inside : Bool),
      i + rem = ring.size → j < ring.size →
      rangeLoopNat (i : Int) rem (inside, Int64.ofInt (j : Int), nI) body =
      .ok (.done (pointInRingLoop ring lon lat i j inside rem,
        Int64.ofInt (if rem = 0 then (j : Int) else ((i + rem - 1 : Nat) : Int)), nI)) := by
  intro rem
  induction rem with
  | zero =>
    intro i j inside _ _
    simp [rangeLoopNat, pointInRingLoop]
  | succ k ih =>
    intro i j inside hsum hj
    have hi : i < ring.size := by omega
    unfold rangeLoopNat pointInRingLoop
    simp only [hi, hj, ↓reduceDIte]
    rw [hstep i j hi hj inside]
    have hcast : ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by omega
    show rangeLoopNat ((i : Int) + 1) k
        (if rayEdgeCrosses (ring[i]'hi) (ring[j]'hj) lon lat then !inside else inside,
          Int64.ofInt (i : Int), nI) body = _
    rw [hcast]
    have hnext := ih (i + 1) i
      (if rayEdgeCrosses (ring[i]'hi) (ring[j]'hj) lon lat then !inside else inside)
      (by omega) hi
    have hidx : (if k = 0 then (i : Int) else ((i + 1 + k - 1 : Nat) : Int)) =
        (if k + 1 = 0 then (j : Int) else ((i + (k + 1) - 1 : Nat) : Int)) := by
      cases k with
      | zero => simp
      | succ m =>
        have : i + 1 + (m + 1) - 1 = i + (m + 1 + 1) - 1 := by omega
        simp [this]
    rw [hidx] at hnext
    exact hnext

/-- `#no_bounds_check` soundness & exact specification for `geospatial.odin:st_point_in_ring`:
despite `#no_bounds_check` at line 121, every slice read `ring[i]` and `ring[j]` is
provably in-bounds (zero UB) for every ring of valid `i64` length, and the return value
equals `pointInRingSpec ring lon lat`. -/
theorem st_point_in_ring_exact_and_bounds_safe (ring : OdinSlice Geo_Point)
    (lon lat : OdinFloat64) (hsz : (ring.size : Int) ≤ i64MaxInt) :
    st_point_in_ring ring lon lat = .ok (pointInRingSpec ring lon lat) := by
  unfold st_point_in_ring pointInRingSpec
  rw [sliceLen_ok ring hsz]
  simp only [bind, pure]
  have hto := int64_toInt_ofInt_nat ring.size hsz
  have hlt3 : (Int64.ofInt (ring.size : Int) < (3 : I64)) ↔ ring.size < 3 := by
    have h3 : (3 : I64).toInt = 3 := by decide
    simp only [Int64.lt_iff_toInt_lt, hto, h3]
    omega
  by_cases h3 : ring.size < 3
  · have h3i : Int64.ofInt (ring.size : Int) < (3 : I64) := hlt3.mpr h3
    simp [h3, h3i]
  · have h3n : ¬ (Int64.ofInt (ring.size : Int) < (3 : I64)) := fun h => h3 (hlt3.mp h)
    simp only [h3, h3n, ↓reduceIte]
    unfold rangeLoop
    have h0to : (0 : I64).toInt = ((0 : Nat) : Int) := by decide
    have h0lt : ((0 : Nat) : Int) < (Int64.ofInt (ring.size : Int)).toInt := by omega
    have hdiff : ((Int64.ofInt (ring.size : Int)).toInt - ((0 : Nat) : Int)).toNat = ring.size := by omega
    have hsub : Int64.ofInt (ring.size : Int) - (1 : I64) = Int64.ofInt ((ring.size - 1 : Nat) : Int) := by
      have h1 : (1 : I64).toInt = 1 := by decide
      have hl : (Int64.ofInt (ring.size : Int) - (1 : I64)).toInt = ((ring.size - 1 : Nat) : Int) := by
        rw [Int64.toInt_sub, hto, h1]
        have hsz64 : (Int64.size : Int) = 2 ^ 64 := by decide
        rw [Int.bmod_eq_of_le] <;> (unfold i64MaxInt at hsz; omega)
      have hr : (Int64.ofInt ((ring.size - 1 : Nat) : Int)).toInt = ((ring.size - 1 : Nat) : Int) :=
        int64_toInt_ofInt_nat (ring.size - 1) (by omega)
      exact Int64.toInt_inj.mp (hl.trans hr.symm)
    rw [h0to, hsub]
    simp only [h0lt, ↓reduceIte, hdiff]
    rw [pointInRing_range_eq ring lon lat (Int64.ofInt (ring.size : Int)) _ _ ring.size 0 (ring.size - 1) false (by omega) (by omega)]
    intro i j hi hj ins
    dsimp only
    rw [sliceGet_ofInt_ok ring i hi hsz, sliceGet_ofInt_ok ring j hj hsz]
    unfold rayEdgeCrosses
    by_cases hc : ((((ring[i]'hi).lat > lat) != ((ring[j]'hj).lat > lat)) &&
        (lon < ((((ring[j]'hj).lon - (ring[i]'hi).lon) * (lat - (ring[i]'hi).lat)) /
          ((ring[j]'hj).lat - (ring[i]'hi).lat) + (ring[i]'hi).lon))) = true
    · simp [hc]
    · simp [hc]

private theorem pointInRingLoop_const_side (ring : OdinSlice Geo_Point) (lon lat : OdinFloat64)
    (side : Bool) (hside : ∀ k (hk : k < ring.size), decide ((ring[k]'hk).lat > lat) = side) :
    ∀ rem i j inside, pointInRingLoop ring lon lat i j inside rem = inside := by
  intro rem
  induction rem with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro i j inside
    unfold pointInRingLoop
    by_cases hi : i < ring.size
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j < ring.size
      · simp only [hj, ↓reduceDIte]
        have hnc : rayEdgeCrosses (ring[i]'hi) (ring[j]'hj) lon lat = false := by
          unfold rayEdgeCrosses
          rw [hside i hi, hside j hj]
          simp
        simp only [hnc, Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) i inside
      · simp [hj]
    · simp [hi]

/-- Geometric & degenerate-ring invariants of `st_point_in_ring`:
1. Any ring with `< 3` vertices (empty, point, segment) returns `.ok false`.
2. If all vertices lie on the same side of `lat` (e.g. `lat` is above/below the
   entire polygon's vertical span, or all vertices are collinear at one latitude),
   no ray crossing occurs and `st_point_in_ring` returns `.ok false`. -/
theorem st_point_in_ring_degenerate_and_band_exclusion (ring : OdinSlice Geo_Point)
    (lon lat : OdinFloat64) (hsz : (ring.size : Int) ≤ i64MaxInt) :
    (ring.size < 3 → st_point_in_ring ring lon lat = .ok false) ∧
    (∀ side : Bool, (∀ k (hk : k < ring.size), decide ((ring[k]'hk).lat > lat) = side) →
      st_point_in_ring ring lon lat = .ok false) := by
  refine ⟨?_, ?_⟩
  · intro hlt
    rw [st_point_in_ring_exact_and_bounds_safe ring lon lat hsz]
    simp [pointInRingSpec, hlt]
  · intro side hside
    rw [st_point_in_ring_exact_and_bounds_safe ring lon lat hsz]
    unfold pointInRingSpec
    by_cases hlt : ring.size < 3
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      rw [pointInRingLoop_const_side ring lon lat side hside]

private def bboxBody (p : Geo_Point) (_ : I64) (st : Geo_BBox) : Result (LoopStep Geo_BBox Geo_BBox) :=
  .ok (.cont (bboxExtend st p))

private theorem ringBBox_sliceLoop_eq (ring : OdinSlice Geo_Point) (hpos : 0 < ring.size) :
    ∀ rem idx (bb : Geo_BBox), idx + rem = ring.size - 1 →
      sliceLoopAux (ring.extract 1 ring.size) idx bb bboxBody =
      .ok (.done (ringBBoxAux ring (idx + 1) bb rem)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx bb hsum
    rw [sliceLoopAux]
    have hge : ¬ (idx < (ring.extract 1 ring.size).size) := by
      simp [Array.size_extract]; omega
    simp only [hge, ↓reduceDIte, ringBBoxAux]
  | succ k ih =>
    intro idx bb hsum
    have hlt_sub : idx < (ring.extract 1 ring.size).size := by
      simp [Array.size_extract]; omega
    have hlt_ring : idx + 1 < ring.size := by omega
    rw [sliceLoopAux]
    simp only [hlt_sub, ↓reduceDIte]
    have hget : (ring.extract 1 ring.size)[idx]'hlt_sub = ring[idx + 1]'hlt_ring := by
      rw [Array.getElem_extract]
      congr 1
      omega
    rw [hget]
    unfold ringBBoxAux
    simp only [hlt_ring, ↓reduceDIte]
    show sliceLoopAux (ring.extract 1 ring.size) (idx + 1) (bboxExtend bb (ring[idx + 1]'hlt_ring)) bboxBody = _
    exact ih (idx + 1) (bboxExtend bb (ring[idx + 1]'hlt_ring)) (by omega)

/-- `geospatial.odin:ring_bbox` total UB-freedom, exactness, empty-ring safety, and singleton identity:
1. Calling `ring_bbox #[]` is UB-free and returns the zero `Geo_BBox` `{}`.
2. For any ring with `ring.size ≤ i64MaxInt` (empty or non-empty), `ring_bbox ring` is UB-free
   and equals `.ok (ringBBoxTotalSpec ring)` (and `.ok (ringBBoxSpec ring hpos)` when non-empty).
3. For a singleton ring `#[p]`, `ring_bbox #[p]` returns `{ p.lon, p.lon, p.lat, p.lat }`. -/
theorem ring_bbox_exact_and_empty_safe (ring : OdinSlice Geo_Point) (p : Geo_Point) :
    (ring_bbox #[] = .ok ({} : Geo_BBox)) ∧
    ((ring.size : Int) ≤ i64MaxInt → ring_bbox ring = .ok (ringBBoxTotalSpec ring)) ∧
    (∀ (hpos : 0 < ring.size), (ring.size : Int) ≤ i64MaxInt →
      ring_bbox ring = .ok (ringBBoxSpec ring hpos)) ∧
    (ring_bbox #[p] = .ok { min_x := p.lon, max_x := p.lon, min_y := p.lat, max_y := p.lat }) := by
  have hempty : ring_bbox #[] = .ok ({} : Geo_BBox) := by
    unfold ring_bbox sliceLen
    simp [bind, i64MaxInt]
    rfl
  have hnonempty : ∀ (hpos : 0 < ring.size), (ring.size : Int) ≤ i64MaxInt →
      ring_bbox ring = .ok (ringBBoxSpec ring hpos) := by
    intro hpos hsz
    unfold ring_bbox ringBBoxSpec
    rw [sliceLen_ok ring hsz]
    simp only [bind, pure]
    have hne0 : (Int64.ofInt (ring.size : Int) == (0 : I64)) = false := by
      rw [beq_eq_false_iff_ne]
      intro hc
      have := congrArg Int64.toInt hc
      rw [int64_toInt_ofInt_nat ring.size hsz] at this
      have hz : (0 : I64).toInt = 0 := by decide
      omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    have h0 : sliceGet ring (0 : I64) = .ok (ring[0]'hpos) := by
      unfold sliceGet; simp [hpos]
    rw [h0]
    have hsub : sliceSub ring (1 : I64) (Int64.ofInt (ring.size : Int)) = .ok (ring.extract 1 ring.size) := by
      unfold sliceSub
      rw [int64_toInt_ofInt_nat ring.size hsz]
      have h1to : (1 : I64).toInt = 1 := by decide
      rw [h1to]
      have h1n : ¬ ((1 : Int) < 0) := by omega
      have h2n : ¬ ((ring.size : Int) < 1) := by omega
      simp [h1n, h2n]
    rw [hsub]
    unfold sliceLoop
    have hnot : ¬ (((ring.extract 1 ring.size).size : Int) > i64MaxInt) := by
      simp [Array.size_extract]; omega
    simp only [hnot, ↓reduceIte]
    have hbody :
        (fun (p : Geo_Point) (_ : I64) (st : Geo_BBox) =>
          Result.ok (LoopStep.cont
            { min_x := odinMinF64 st.min_x p.lon, max_x := odinMaxF64 st.max_x p.lon,
              min_y := odinMinF64 st.min_y p.lat, max_y := odinMaxF64 st.max_y p.lat })) = bboxBody := by
      funext p i st
      rfl
    rw [hbody, ringBBox_sliceLoop_eq ring hpos (ring.size - 1) 0
      { min_x := (ring[0]'hpos).lon, max_x := (ring[0]'hpos).lon,
        min_y := (ring[0]'hpos).lat, max_y := (ring[0]'hpos).lat } (by omega)]
  refine ⟨hempty, ?_, hnonempty, ?_⟩
  · intro hsz
    unfold ringBBoxTotalSpec
    by_cases hpos : 0 < ring.size
    · simp only [hpos, ↓reduceDIte]
      exact hnonempty hpos hsz
    · simp only [hpos, ↓reduceDIte]
      have hring0 : ring = #[] := Array.eq_empty_of_size_eq_zero (by omega)
      rw [hring0]
      exact hempty
  · unfold ring_bbox
    have hl : sliceLen #[p] = .ok (1 : I64) := by unfold sliceLen; simp [i64MaxInt]
    have h0 : sliceGet #[p] (0 : I64) = .ok p := by unfold sliceGet; simp
    rw [hl]
    simp only [bind, pure]
    have h1ne0 : ((1 : I64) == (0 : I64)) = false := by decide
    simp only [h1ne0, Bool.false_eq_true, ↓reduceIte]
    rw [h0]
    have hsub : sliceSub #[p] (1 : I64) (1 : I64) = .ok (#[] : OdinSlice Geo_Point) := by
      unfold sliceSub; simp
    rw [hsub]
    unfold sliceLoop
    have hnot : ¬ (((#[] : OdinSlice Geo_Point).size : Int) > i64MaxInt) := by simp [i64MaxInt]
    simp only [hnot, ↓reduceIte]
    rw [sliceLoopAux]
    simp

private theorem ringBBoxAux_push (ring : OdinSlice Geo_Point) (p : Geo_Point) :
    ∀ rem idx bb, idx + rem = ring.size →
      ringBBoxAux (ring.push p) idx bb (rem + 1) =
        bboxExtend (ringBBoxAux ring idx bb rem) p := by
  intro rem
  induction rem with
  | zero =>
    intro idx bb hsum
    have hidx : idx = ring.size := by omega
    subst hidx
    unfold ringBBoxAux
    have hlt : ring.size < (ring.push p).size := by simp
    simp only [hlt, ↓reduceDIte, Array.getElem_push_eq]
    unfold ringBBoxAux
    rfl
  | succ k ih =>
    intro idx bb hsum
    have hlt : idx < ring.size := by omega
    have hltp : idx < (ring.push p).size := by simp; omega
    simp only [ringBBoxAux, hlt, hltp, ↓reduceDIte, Array.getElem_push_lt hlt]
    exact ih (idx + 1) (bboxExtend bb (ring[idx]'hlt)) (by omega)

/-- Inductive extension law for `ring_bbox`: appending a vertex `p` to any
non-empty ring extends its bounding box by `bboxExtend _ p`. -/
theorem ring_bbox_push_extend (ring : OdinSlice Geo_Point) (p : Geo_Point)
    (hpos : 0 < ring.size) (hsz : ((ring.size + 1 : Nat) : Int) ≤ i64MaxInt) :
    ring_bbox (ring.push p) = .ok (bboxExtend (ringBBoxSpec ring hpos) p) := by
  have hposp : 0 < (ring.push p).size := by simp
  have hszp : ((ring.push p).size : Int) ≤ i64MaxInt := by simpa using hsz
  rw [(ring_bbox_exact_and_empty_safe (ring.push p) p).2.2.1 hposp hszp]
  congr 1
  unfold ringBBoxSpec
  have h0 : (ring.push p)[0]'hposp = ring[0]'hpos := Array.getElem_push_lt hpos
  simp only [h0, Array.size_push]
  have hrem : ring.size + 1 - 1 = (ring.size - 1) + 1 := by omega
  rw [hrem]
  exact ringBBoxAux_push ring p (ring.size - 1) 1
    { min_x := (ring[0]'hpos).lon, max_x := (ring[0]'hpos).lon,
      min_y := (ring[0]'hpos).lat, max_y := (ring[0]'hpos).lat } (by omega)

end TinyQueryVerified.Stage28GeospatialProof
