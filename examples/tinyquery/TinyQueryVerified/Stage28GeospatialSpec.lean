import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28GeospatialCaptured

open LeadinTrusted
open TinyQueryVerified.Stage28GeospatialCaptured

namespace TinyQueryVerified.Stage28GeospatialSpec

/-- Single ray-casting edge test for edge `(pi, pj)` against query `(lon, lat)`. -/
def rayEdgeCrosses (pi pj : Geo_Point) (lon lat : OdinFloat64) : Bool :=
  ((pi.lat > lat) != (pj.lat > lat)) &&
  (lon < ((pj.lon - pi.lon) * (lat - pi.lat) / (pj.lat - pi.lat) + pi.lon))

/-- Exact functional fold of `st_point_in_ring` across edges `(i, prev)`. -/
def pointInRingLoop (ring : OdinSlice Geo_Point) (lon lat : OdinFloat64)
    (i j : Nat) (inside : Bool) : Nat → Bool
  | 0 => inside
  | rem + 1 =>
    if hi : i < ring.size then
      if hj : j < ring.size then
        let inside' :=
          if rayEdgeCrosses (ring[i]'hi) (ring[j]'hj) lon lat then !inside else inside
        pointInRingLoop ring lon lat (i + 1) i inside' rem
      else inside
    else inside

/-- Reference specification of `geospatial.odin:st_point_in_ring`. -/
def pointInRingSpec (ring : OdinSlice Geo_Point) (lon lat : OdinFloat64) : Bool :=
  if ring.size < 3 then false
  else pointInRingLoop ring lon lat 0 (ring.size - 1) false ring.size

/-- Extend a bounding box by a single `Geo_Point` using Odin's IEEE-754 `minNum`/`maxNum`. -/
def bboxExtend (bb : Geo_BBox) (p : Geo_Point) : Geo_BBox :=
  { min_x := odinMinF64 bb.min_x p.lon
    max_x := odinMaxF64 bb.max_x p.lon
    min_y := odinMinF64 bb.min_y p.lat
    max_y := odinMaxF64 bb.max_y p.lat }

/-- Fold `bboxExtend` over indices `idx ..< ring.size`. -/
def ringBBoxAux (ring : OdinSlice Geo_Point) (idx : Nat) (bb : Geo_BBox) : Nat → Geo_BBox
  | 0 => bb
  | rem + 1 =>
    if h : idx < ring.size then
      ringBBoxAux ring (idx + 1) (bboxExtend bb (ring[idx]'h)) rem
    else bb

/-- Reference specification of `geospatial.odin:ring_bbox` on non-empty rings. -/
def ringBBoxSpec (ring : OdinSlice Geo_Point) (h : 0 < ring.size) : Geo_BBox :=
  let p0 := ring[0]'h
  let bb0 : Geo_BBox := { min_x := p0.lon, max_x := p0.lon, min_y := p0.lat, max_y := p0.lat }
  ringBBoxAux ring 1 bb0 (ring.size - 1)

/-- Total reference specification of `geospatial.odin:ring_bbox` (returns zero `Geo_BBox` on empty ring). -/
def ringBBoxTotalSpec (ring : OdinSlice Geo_Point) : Geo_BBox :=
  if h : 0 < ring.size then ringBBoxSpec ring h else {}

end TinyQueryVerified.Stage28GeospatialSpec
